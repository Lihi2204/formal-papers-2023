module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2306_04016.Defs

import PaperLib.Optimization.Combinatorial.Hungarian
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Permutation Polytope Hull and GLAP-to-LAP Reduction

This module proves the polyhedral and linear assignment lemmas of Meng, Lou, Lin, Lyzinski, and
Fishkind (`arXiv:2306.04016v2`) under standard Lean axioms:

- **Convex hull of partial permutation matrices (Lemma 1)**: `convexHull_partialPermMatrices`,
  showing `conv(Π_{c,d,e}) = 𝒟_{c,d,e}` using Mathlib's Birkhoff–von Neumann theorem
  (`exists_eq_sum_perm_of_mem_doublyStochastic`), together with nonemptiness and the equivalence
  between discrete and continuous GLAP maximization.
- **Reduction of GLAP to square LAP (Lemma 2 & Algorithm 2)**:
  `upperLeft_isMaxOn_glapObj_of_augmented_isMaxOn` via the 2×2 exchange argument on the
  augmented `(c + d - e) × (d + c - e)` assignment matrix `[[M, u E], [u E, l E]]`, plus
  existence and optimality of `glapSolve` deduced from
  `Optimization.exists_isMaxOn_fullAssignment_weight`.

## Main declarations

- `Papers.arxiv_2306_04016.convexHull_partialPermMatrices`: Lemma 1
  (`conv(Π_{c,d,e}) = 𝒟_{c,d,e}`).
- `Papers.arxiv_2306_04016.convex_doublySubstochasticFixedSum`: convexity of `𝒟_{c,d,e}`.
- `Papers.arxiv_2306_04016.partialPermMatrices_nonempty`,
  `Papers.arxiv_2306_04016.doublySubstochasticFixedSum_nonempty`: nonemptiness for `e ≤ min c d`.
- `Papers.arxiv_2306_04016.isMaxOn_glapObj_doublySubstochasticFixedSum_iff`: GLAP relaxation
  equivalence over `𝒟_{c,d,e}` and `Π_{c,d,e}`.
- `Papers.arxiv_2306_04016.upperLeft_isMaxOn_glapObj_of_augmented_isMaxOn`: Lemma 2 reducing
  GLAP on `Π_{c,d,e}` to square LAP on `Π_{c+d-e,d+c-e,c+d-e}`.
- `Papers.arxiv_2306_04016.exists_isMaxOn_glapObj_partialPermMatrices`,
  `Papers.arxiv_2306_04016.glapSolve_mem_partialPermMatrices`,
  `Papers.arxiv_2306_04016.isMaxOn_glapObj_glapSolve`,
  `Papers.arxiv_2306_04016.isMaxOn_glapObj_doublySubstochasticFixedSum_glapSolve`: existence,
  feasibility, and global optimality of `glapSolve` over `Π_{c,d,e}` and `𝒟_{c,d,e}`.

## Source correspondence

- `ssSGM.tex`, Section 3 (`\label{lemma:hull}`, lines 272–298), Algorithm 2 (`\label{alg:glap}`,
  lines 394–419), and
  Appendix B (`\label{app:pfs}`, lines 1106–1128): `convexHull_partialPermMatrices`,
  `isMaxOn_glapObj_doublySubstochasticFixedSum_iff`,
  `upperLeft_isMaxOn_glapObj_of_augmented_isMaxOn`, `glapSolve_mem_partialPermMatrices`,
  `isMaxOn_glapObj_glapSolve`.

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2306_04016

section BlockPermHelpers

private def blockPermMatrices (c d e : ℕ) :
    Set (Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ) :=
  {XX | (∀ p q, XX p q = 0 ∨ XX p q = 1) ∧
    (∀ p, ∑ q, XX p q ≤ 1) ∧
    (∀ q, ∑ p, XX p q ≤ 1) ∧
    ∑ p, ∑ q, XX p q = ((c + (d - e) : ℕ) : ℝ)}

private lemma blockPerm_row_sum_eq_one {c d e : ℕ}
    {XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ}
    (hXX : XX ∈ blockPermMatrices c d e) (p : Fin c ⊕ Fin (d - e)) :
    ∑ q, XX p q = 1 := by
  rcases hXX with ⟨_, hrow, _, hsum⟩
  have hcard : (Fintype.card (Fin c ⊕ Fin (d - e)) : ℝ) = ((c + (d - e) : ℕ) : ℝ) := by simp
  have hsum_one : ∑ p' : Fin c ⊕ Fin (d - e), ∑ q, XX p' q =
      ∑ _p' : Fin c ⊕ Fin (d - e), (1 : ℝ) := by
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  exact (Finset.sum_eq_sum_iff_of_le fun p' _ ↦ hrow p').mp hsum_one p (Finset.mem_univ p)

private lemma blockPerm_col_sum_eq_one {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d)
    {XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ}
    (hXX : XX ∈ blockPermMatrices c d e) (q : Fin d ⊕ Fin (c - e)) :
    ∑ p, XX p q = 1 := by
  rcases hXX with ⟨_, _, hcol, hsum⟩
  have heq_dim : c + (d - e) = d + (c - e) := by omega
  have hcard : (Fintype.card (Fin d ⊕ Fin (c - e)) : ℝ) = ((c + (d - e) : ℕ) : ℝ) := by
    simp [heq_dim]
  have hsum_one : ∑ q' : Fin d ⊕ Fin (c - e), ∑ p, XX p q' =
      ∑ _q' : Fin d ⊕ Fin (c - e), (1 : ℝ) := by
    rw [Finset.sum_comm, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  exact (Finset.sum_eq_sum_iff_of_le fun q' _ ↦ hcol q').mp hsum_one q (Finset.mem_univ q)

private lemma blockPerm_upperLeft_mem_of_blocks22_zero {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d)
    {XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ}
    (hXX : XX ∈ blockPermMatrices c d e)
    (h22 : ∀ (i : Fin (d - e)) (j : Fin (c - e)), XX (Sum.inr i) (Sum.inr j) = 0) :
    XX.toBlocks₁₁ ∈ partialPermMatrices c d e ∧
      (∑ i : Fin c, ∑ j : Fin (c - e), XX (Sum.inl i) (Sum.inr j)) = ((c - e : ℕ) : ℝ) ∧
      (∑ i : Fin (d - e), ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j)) = ((d - e : ℕ) : ℝ) := by
  have hnonneg : ∀ p q, 0 ≤ XX p q := fun p q ↦
    (hXX.1 p q).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have h12_col : ∀ j : Fin (c - e), ∑ i : Fin c, XX (Sum.inl i) (Sum.inr j) = 1 := by
    intro j
    have hcol1 := blockPerm_col_sum_eq_one hec hed hXX (Sum.inr j)
    rw [Fintype.sum_sum_type] at hcol1
    have hbot0 : ∑ i : Fin (d - e), XX (Sum.inr i) (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ h22 i j
    linarith
  have h21_row : ∀ i : Fin (d - e), ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j) = 1 := by
    intro i
    have hrow1 := blockPerm_row_sum_eq_one hXX (Sum.inr i)
    rw [Fintype.sum_sum_type] at hrow1
    have hright0 : ∑ j : Fin (c - e), XX (Sum.inr i) (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ h22 i j
    linarith
  have hsum12 :
      ∑ i : Fin c, ∑ j : Fin (c - e), XX (Sum.inl i) (Sum.inr j) = ((c - e : ℕ) : ℝ) := by
    rw [Finset.sum_comm]; simp [h12_col]
  have hsum21 :
      ∑ i : Fin (d - e), ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j) = ((d - e : ℕ) : ℝ) := by
    simp [h21_row]
  have htot := hXX.2.2.2
  rw [Fintype.sum_sum_type] at htot
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib] at htot
  have hsum22 : ∑ i : Fin (d - e), ∑ j : Fin (c - e), XX (Sum.inr i) (Sum.inr j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ h22 i j
  have hsum11 : ∑ i : Fin c, ∑ j : Fin d, XX (Sum.inl i) (Sum.inl j) = (e : ℝ) := by
    have hcast_c : ((c - e : ℕ) : ℝ) = (c : ℝ) - (e : ℝ) := Nat.cast_sub hec
    have hcast_d : ((d - e : ℕ) : ℝ) = (d : ℝ) - (e : ℝ) := Nat.cast_sub hed
    push_cast at htot
    linarith
  refine ⟨mem_partialPermMatrices_iff.mpr ⟨fun i j ↦ hXX.1 (Sum.inl i) (Sum.inl j),
    fun i ↦ ?_, fun j ↦ ?_, hsum11⟩, hsum12, hsum21⟩
  · have hr := hXX.2.1 (Sum.inl i)
    rw [Fintype.sum_sum_type] at hr
    have hnonneg_r : 0 ≤ ∑ j : Fin (c - e), XX (Sum.inl i) (Sum.inr j) :=
      Finset.sum_nonneg fun j _ ↦ hnonneg (Sum.inl i) (Sum.inr j)
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    linarith
  · have hc := hXX.2.2.1 (Sum.inl j)
    rw [Fintype.sum_sum_type] at hc
    have hnonneg_b : 0 ≤ ∑ i : Fin (d - e), XX (Sum.inr i) (Sum.inl j) :=
      Finset.sum_nonneg fun i _ ↦ hnonneg (Sum.inr i) (Sum.inl j)
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    linarith

end BlockPermHelpers

/-! ### Lemma 1: Convex Hull of `Π_{c,d,e}` and GLAP Relaxation Equivalence -/

section ConvexHullPolytope

/-- The doubly substochastic fixed-sum set `𝒟_{c,d,e}` is convex. -/
theorem convex_doublySubstochasticFixedSum (c d e : ℕ) :
    Convex ℝ (doublySubstochasticFixedSum c d e) := by
  intro x hx y hy a b ha hb hab
  rcases mem_doublySubstochasticFixedSum_iff.mp hx with ⟨hx0, hxr, hxc, hxs⟩
  rcases mem_doublySubstochasticFixedSum_iff.mp hy with ⟨hy0, hyr, hyc, hys⟩
  refine mem_doublySubstochasticFixedSum_iff.mpr
    ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hx0 i j)) (mul_nonneg hb (hy0 i j)),
      fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * ∑ j, x i j + b * ∑ j, y i j ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxr i) ha)
          (mul_le_mul_of_nonneg_left (hyr i) hb)
      _ = 1 := by linarith
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * ∑ i, x i j + b * ∑ i, y i j ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxc j) ha)
          (mul_le_mul_of_nonneg_left (hyc j) hb)
      _ = 1 := by linarith
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hxs, hys]
    rw [← add_mul, hab, one_mul]

/-- **Lemma 1**: the convex hull of `Π_{c,d,e}` equals `𝒟_{c,d,e}`. -/
theorem convexHull_partialPermMatrices (c d e : ℕ) :
    convexHull ℝ (partialPermMatrices c d e) = doublySubstochasticFixedSum c d e := by
  classical
  refine Set.Subset.antisymm
    (convexHull_min (partialPermMatrices_subset_doublySubstochasticFixedSum c d e)
      (convex_doublySubstochasticFixedSum c d e)) fun X hX ↦ ?_
  rcases mem_doublySubstochasticFixedSum_iff.mp hX with ⟨hX0, hXrow, hXcol, hXsum⟩
  have hec : e ≤ c := by
    have hle : (e : ℝ) ≤ (c : ℝ) := by
      calc
        (e : ℝ) = ∑ i : Fin c, ∑ j : Fin d, X i j := hXsum.symm
        _ ≤ ∑ _i : Fin c, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hXrow i
        _ = (c : ℝ) := by simp
    exact_mod_cast hle
  have hed : e ≤ d := by
    have hle : (e : ℝ) ≤ (d : ℝ) := by
      calc
        (e : ℝ) = ∑ i : Fin c, ∑ j : Fin d, X i j := hXsum.symm
        _ = ∑ j : Fin d, ∑ i : Fin c, X i j := Finset.sum_comm
        _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hXcol j
        _ = (d : ℝ) := by simp
    exact_mod_cast hle
  let U : Matrix (Fin c) (Fin (c - e)) ℝ :=
    Matrix.of fun i _ ↦ (1 - ∑ j : Fin d, X i j) / ((c - e : ℕ) : ℝ)
  let V : Matrix (Fin (d - e)) (Fin d) ℝ :=
    Matrix.of fun _ j ↦ (1 - ∑ i : Fin c, X i j) / ((d - e : ℕ) : ℝ)
  let Y : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ :=
    Matrix.fromBlocks X U V 0
  have hY0 : ∀ p q, 0 ≤ Y p q := by
    rintro (i | i') (j | j')
    · exact hX0 i j
    · exact div_nonneg (sub_nonneg.mpr (hXrow i)) (Nat.cast_nonneg _)
    · exact div_nonneg (sub_nonneg.mpr (hXcol j)) (Nat.cast_nonneg _)
    · simp [Y]
  have hYrow : ∀ p, ∑ q, Y p q = 1 := by
    rintro (i | i')
    · rw [Fintype.sum_sum_type]
      simp only [Y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, U, Matrix.of_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hce : c = e
      · subst hce
        have hsum_one : ∑ i' : Fin c, ∑ j : Fin d, X i' j = ∑ _i' : Fin c, (1 : ℝ) := by
          simp [hXsum]
        have hrow_eq := (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hXrow i').mp hsum_one i
          (Finset.mem_univ i)
        simp [hrow_eq]
      · have hne : ((c - e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : c - e ≠ 0)
        rw [mul_div_cancel₀ _ hne]
        ring
    · rw [Fintype.sum_sum_type]
      simp only [Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, V, Matrix.of_apply,
        Matrix.zero_apply, Finset.sum_const_zero, add_zero, ← Finset.sum_div]
      have hne : ((d - e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i').ne'
      have hnum : ∑ j : Fin d, (1 - ∑ i : Fin c, X i j) = ((d - e : ℕ) : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_comm, hXsum, Nat.cast_sub hed]
      rw [hnum, div_self hne]
  have hYcol : ∀ q, ∑ p, Y p q = 1 := by
    rintro (j | j')
    · rw [Fintype.sum_sum_type]
      simp only [Y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, V, Matrix.of_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hde : d = e
      · subst hde
        have hsum_one : ∑ j' : Fin d, ∑ i : Fin c, X i j' = ∑ _j' : Fin d, (1 : ℝ) := by
          rw [Finset.sum_comm (f := fun j' i ↦ X i j'), hXsum]
          simp
        have hcol_eq := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ hXcol j').mp hsum_one j
          (Finset.mem_univ j)
        simp [hcol_eq]
      · have hne : ((d - e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - e ≠ 0)
        rw [mul_div_cancel₀ _ hne]
        ring
    · rw [Fintype.sum_sum_type]
      simp only [Y, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, U, Matrix.of_apply,
        Matrix.zero_apply, Finset.sum_const_zero, add_zero, ← Finset.sum_div]
      have hne : ((c - e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos j').ne'
      have hnum : ∑ i : Fin c, (1 - ∑ j : Fin d, X i j) = ((c - e : ℕ) : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hXsum, Nat.cast_sub hec]
      rw [hnum, div_self hne]
  let N := c + (d - e)
  have hdim : d + (c - e) = N := by omega
  let eL : Fin c ⊕ Fin (d - e) ≃ Fin N := finSumFinEquiv
  let eR : Fin d ⊕ Fin (c - e) ≃ Fin N := finSumFinEquiv.trans (finCongr hdim)
  have hY_ds : Y.reindex eL eR ∈ doublyStochastic ℝ (Fin N) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ hY0 (eL.symm i) (eR.symm j), fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [eR.symm.sum_comp]
      exact hYrow (eL.symm i)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [eL.symm.sum_comp fun p ↦ Y p (eR.symm j)]
      exact hYcol (eR.symm j)
  obtain ⟨w, hw_nonneg, hw_sum, hw_mat⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hY_ds
  let P : Equiv.Perm (Fin N) → Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ :=
    fun σ ↦ (σ.permMatrix ℝ).submatrix eL eR
  have hP_mem : ∀ σ, P σ ∈ blockPermMatrices c d e := by
    intro σ
    have hds : σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin N) := permMatrix_mem_doublyStochastic
    have hrow1 : ∀ p, ∑ q, P σ p q = 1 := fun p ↦ by
      simp only [P, Matrix.submatrix_apply]
      rw [eR.sum_comp]
      exact sum_row_of_mem_doublyStochastic hds (eL p)
    refine ⟨fun p q ↦ ?_, fun p ↦ (hrow1 p).le, fun q ↦ ?_, by simp [hrow1]⟩
    · simp only [P, Matrix.submatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      split_ifs <;> simp
    · simp only [P, Matrix.submatrix_apply]
      rw [eL.sum_comp fun i ↦ σ.permMatrix ℝ i (eR q)]
      exact (sum_col_of_mem_doublyStochastic hds (eR q)).le
  have hP_sum : ∀ p q, ∑ σ : Equiv.Perm (Fin N), w σ * P σ p q = Y p q := by
    intro p q
    have h := congrFun (congrFun hw_mat (eL p)) (eR q)
    simpa [P, Matrix.submatrix_apply, Matrix.reindex_apply, Finset.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using h
  have hP_22_zero : ∀ σ, 0 < w σ →
      ∀ (l : Fin (d - e)) (k : Fin (c - e)), P σ (Sum.inr l) (Sum.inr k) = 0 := by
    intro σ hσ l k
    have hsum0 : ∑ τ : Equiv.Perm (Fin N), w τ * P τ (Sum.inr l) (Sum.inr k) = 0 := by
      simpa [Y] using hP_sum (Sum.inr l) (Sum.inr k)
    have hterm_nn : ∀ τ : Equiv.Perm (Fin N), τ ∈ Finset.univ →
        0 ≤ w τ * P τ (Sum.inr l) (Sum.inr k) := fun τ _ ↦ by
      refine mul_nonneg (hw_nonneg τ) ?_
      exact ((hP_mem τ).1 (Sum.inr l) (Sum.inr k)).elim
        (fun h ↦ by rw [h]) (fun h ↦ by linarith)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 σ (Finset.mem_univ σ)
    exact (mul_eq_zero.mp hzero).resolve_left hσ.ne'
  let z : Equiv.Perm (Fin N) → Matrix (Fin c) (Fin d) ℝ :=
    fun σ ↦ if 0 < w σ then (P σ).toBlocks₁₁ else canonicalCoreMatrix c d e
  have hz_mem : ∀ σ, z σ ∈ partialPermMatrices c d e := by
    intro σ
    by_cases hσ : 0 < w σ
    · simp only [z, hσ, ↓reduceIte]
      exact (blockPerm_upperLeft_mem_of_blocks22_zero hec hed (hP_mem σ)
        (hP_22_zero σ hσ)).1
    · simp only [z, hσ, ↓reduceIte]
      exact canonicalCoreMatrix_mem_partialPermMatrices hec hed
  have hz_sum : ∑ σ : Equiv.Perm (Fin N), w σ • z σ = X := by
    ext i j
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        w σ * z σ i j = w σ * P σ (Sum.inl i) (Sum.inl j) := by
      intro σ
      by_cases hσ : 0 < w σ
      · simp [z, hσ, Matrix.toBlocks₁₁]
      · have hw0 : w σ = 0 := le_antisymm (not_lt.mp hσ) (hw_nonneg σ)
        simp [hw0]
    calc
      (∑ σ : Equiv.Perm (Fin N), w σ • z σ) i j
          = ∑ σ : Equiv.Perm (Fin N), w σ * z σ i j := by
        simp [Matrix.smul_apply, smul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), w σ * P σ (Sum.inl i) (Sum.inl j) :=
        Finset.sum_congr rfl fun σ _ ↦ hterm σ
      _ = Y (Sum.inl i) (Sum.inl j) := hP_sum (Sum.inl i) (Sum.inl j)
      _ = X i j := by simp [Y]
  exact mem_convexHull_of_exists_fintype w z hw_nonneg hw_sum hz_mem hz_sum

/-- For `e ≤ min c d`, the set `Π_{c,d,e}` is nonempty (witnessed by `canonicalCoreMatrix`). -/
theorem partialPermMatrices_nonempty {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d) :
    (partialPermMatrices c d e).Nonempty :=
  ⟨canonicalCoreMatrix c d e, canonicalCoreMatrix_mem_partialPermMatrices hec hed⟩

/-- For `e ≤ min c d`, the polytope `𝒟_{c,d,e}` is nonempty. -/
theorem doublySubstochasticFixedSum_nonempty {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d) :
    (doublySubstochasticFixedSum c d e).Nonempty :=
  (partialPermMatrices_nonempty hec hed).mono
    (partialPermMatrices_subset_doublySubstochasticFixedSum c d e)

private lemma glapObj_smul_add {c d : ℕ} (M X Y : Matrix (Fin c) (Fin d) ℝ) (a b : ℝ) :
    glapObj M (a • X + b • Y) = a * glapObj M X + b * glapObj M Y := by
  simp only [glapObj_eq_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **GLAP relaxation equivalence (Section 3.1)**: any matrix `X` maximizes `glapObj M` over
`𝒟_{c,d,e}` if and only if it maximizes `glapObj M` over `Π_{c,d,e}`. -/
theorem isMaxOn_glapObj_doublySubstochasticFixedSum_iff {c d e : ℕ}
    (M : Matrix (Fin c) (Fin d) ℝ) (X : Matrix (Fin c) (Fin d) ℝ) :
    IsMaxOn (glapObj M) (doublySubstochasticFixedSum c d e) X ↔
      IsMaxOn (glapObj M) (partialPermMatrices c d e) X := by
  constructor
  · exact fun hmax Y hY ↦ hmax (partialPermMatrices_subset_doublySubstochasticFixedSum c d e hY)
  · intro hmax
    let H : Set (Matrix (Fin c) (Fin d) ℝ) := {Y | glapObj M Y ≤ glapObj M X}
    have hH_conv : Convex ℝ H := by
      intro Y₁ hY₁ Y₂ hY₂ a b ha hb hab
      change glapObj M (a • Y₁ + b • Y₂) ≤ glapObj M X
      change glapObj M Y₁ ≤ glapObj M X at hY₁
      change glapObj M Y₂ ≤ glapObj M X at hY₂
      rw [glapObj_smul_add]
      have ha_le : a * glapObj M Y₁ ≤ a * glapObj M X := mul_le_mul_of_nonneg_left hY₁ ha
      have hb_le : b * glapObj M Y₂ ≤ b * glapObj M X := mul_le_mul_of_nonneg_left hY₂ hb
      calc
        a * glapObj M Y₁ + b * glapObj M Y₂
            ≤ a * glapObj M X + b * glapObj M X := add_le_add ha_le hb_le
        _ = (a + b) * glapObj M X := by ring
        _ = glapObj M X := by rw [hab, one_mul]
    have hsub : partialPermMatrices c d e ⊆ H := fun Y hY ↦ hmax hY
    have hhull : convexHull ℝ (partialPermMatrices c d e) ⊆ H := convexHull_min hsub hH_conv
    rw [convexHull_partialPermMatrices] at hhull
    exact fun Y hY ↦ hhull hY

end ConvexHullPolytope

/-! ### Lemma 2: Reduction of GLAP to Square Linear Assignment -/

section GlapReduction

private def blockGlapObj {c d e : ℕ}
    (A : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ)
    (XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ) : ℝ :=
  ∑ p, ∑ q, A p q * XX p q

private lemma reindex_mem_partialPerm_iff {c d e : ℕ}
    (XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv XX ∈
        partialPermMatrices (c + (d - e)) (d + (c - e)) (c + (d - e)) ↔
      XX ∈ blockPermMatrices c d e := by
  rw [mem_partialPermMatrices_iff]
  refine ⟨fun ⟨h01, hrow, hcol, hsum⟩ ↦ ⟨fun p q ↦ ?_, fun p ↦ ?_, fun q ↦ ?_, ?_⟩,
    fun ⟨h01, hrow, hcol, hsum⟩ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩⟩
  · simpa using h01 (finSumFinEquiv p) (finSumFinEquiv q)
  · have h := hrow (finSumFinEquiv p)
    rw [← finSumFinEquiv.sum_comp] at h
    simpa using h
  · have h := hcol (finSumFinEquiv q)
    rw [← finSumFinEquiv.sum_comp] at h
    simpa using h
  · rw [← finSumFinEquiv.sum_comp] at hsum
    simp only [← finSumFinEquiv.sum_comp, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at hsum
    exact hsum
  · simpa using h01 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  · rw [← finSumFinEquiv.sum_comp]
    simpa using hrow (finSumFinEquiv.symm i)
  · rw [← finSumFinEquiv.sum_comp]
    simpa using hcol (finSumFinEquiv.symm j)
  · rw [← finSumFinEquiv.sum_comp]
    simp only [← finSumFinEquiv.sum_comp, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    exact hsum

private lemma glapObj_reindex_eq_blockGlapObj {c d e : ℕ}
    (A XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ) :
    glapObj (Matrix.reindex finSumFinEquiv finSumFinEquiv A)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv XX) =
      blockGlapObj A XX := by
  rw [glapObj_eq_sum, blockGlapObj, ← finSumFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← finSumFinEquiv.sum_comp]
  simp

private lemma blockPerm_row_unique {c d e : ℕ}
    {XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ}
    (hXX : XX ∈ blockPermMatrices c d e) {p : Fin c ⊕ Fin (d - e)}
    {q₁ q₂ : Fin d ⊕ Fin (c - e)} (h1 : XX p q₁ = 1) (h2 : XX p q₂ = 1) : q₁ = q₂ := by
  rcases hXX with ⟨h01, hrow, _, _⟩
  by_contra hne
  have hnonneg : ∀ q, 0 ≤ XX p q := fun q ↦ (h01 p q).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hle : ∑ q ∈ ({q₁, q₂} : Finset (Fin d ⊕ Fin (c - e))), XX p q ≤ ∑ q, XX p q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ hnonneg q
  rw [Finset.sum_pair hne, h1, h2] at hle
  linarith [hrow p]

private lemma blockPerm_col_unique {c d e : ℕ}
    {XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ}
    (hXX : XX ∈ blockPermMatrices c d e) {q : Fin d ⊕ Fin (c - e)}
    {p₁ p₂ : Fin c ⊕ Fin (d - e)} (h1 : XX p₁ q = 1) (h2 : XX p₂ q = 1) : p₁ = p₂ := by
  rcases hXX with ⟨h01, _, hcol, _⟩
  by_contra hne
  have hnonneg : ∀ p, 0 ≤ XX p q := fun p ↦ (h01 p q).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hle : ∑ p ∈ ({p₁, p₂} : Finset (Fin c ⊕ Fin (d - e))), XX p q ≤ ∑ p, XX p q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hnonneg p
  rw [Finset.sum_pair hne, h1, h2] at hle
  linarith [hcol q]

private lemma blockGlapObj_decompose {c d e : ℕ} (M : Matrix (Fin c) (Fin d) ℝ)
    (lb ub : ℝ) (XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ) :
    blockGlapObj (augmentedAssignmentMatrix M e lb ub) XX =
      glapObj M XX.toBlocks₁₁ +
        ub * (∑ i : Fin c, ∑ j : Fin (c - e), XX (Sum.inl i) (Sum.inr j)) +
        ub * (∑ i : Fin (d - e), ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j)) +
        lb * (∑ i : Fin (d - e), ∑ j : Fin (c - e), XX (Sum.inr i) (Sum.inr j)) := by
  simp only [blockGlapObj, glapObj_eq_sum, Matrix.toBlocks₁₁, Matrix.of_apply,
    Fintype.sum_sum_type, augmentedAssignmentMatrix_inl_inl,
    augmentedAssignmentMatrix_inl_inr, augmentedAssignmentMatrix_inr_inl,
    augmentedAssignmentMatrix_inr_inr, Finset.mul_sum, Finset.sum_add_distrib]
  ring

private lemma augmented_maximizer_blocks22_zero {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d)
    (M : Matrix (Fin c) (Fin d) ℝ) {lb ub : ℝ}
    (hlb : ∀ i j, lb < M i j) (hub : ∀ i j, M i j < ub)
    {XX : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ}
    (hXX : XX ∈ blockPermMatrices c d e)
    (hmax : ∀ YY ∈ blockPermMatrices c d e,
      blockGlapObj (augmentedAssignmentMatrix M e lb ub) YY ≤
        blockGlapObj (augmentedAssignmentMatrix M e lb ub) XX) :
    ∀ (i : Fin (d - e)) (j : Fin (c - e)), XX (Sum.inr i) (Sum.inr j) = 0 := by
  classical
  intro i₀ j₀
  refine (hXX.1 (Sum.inr i₀) (Sum.inr j₀)).elim id fun h1 ↦ False.elim ?_
  have hnonneg : ∀ p q, 0 ≤ XX p q := fun p q ↦
    (hXX.1 p q).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hbot_row_le : ∀ i : Fin (d - e),
      ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j) ≤ if i = i₀ then 0 else 1 := by
    intro i
    have hrow1 := blockPerm_row_sum_eq_one hXX (Sum.inr i)
    rw [Fintype.sum_sum_type] at hrow1
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      have hge1 : 1 ≤ ∑ j : Fin (c - e), XX (Sum.inr i) (Sum.inr j) := by
        simpa [h1] using Finset.single_le_sum (fun j _ ↦ hnonneg (Sum.inr i) (Sum.inr j))
          (Finset.mem_univ j₀)
      have hnonneg_l : 0 ≤ ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j) :=
        Finset.sum_nonneg fun j _ ↦ hnonneg (Sum.inr i) (Sum.inl j)
      linarith
    · simp only [hi, ↓reduceIte]
      have hnonneg_r : 0 ≤ ∑ j : Fin (c - e), XX (Sum.inr i) (Sum.inr j) :=
        Finset.sum_nonneg fun j _ ↦ hnonneg (Sum.inr i) (Sum.inr j)
      linarith
  have hex_j₁ : ∃ j₁ : Fin d, ∀ i : Fin (d - e), XX (Sum.inr i) (Sum.inl j₁) = 0 := by
    by_contra hall
    push Not at hall
    have hcol_ge1 : ∀ j : Fin d, 1 ≤ ∑ i : Fin (d - e), XX (Sum.inr i) (Sum.inl j) := by
      intro j
      obtain ⟨i, hi⟩ := hall j
      have hi1 : XX (Sum.inr i) (Sum.inl j) = 1 :=
        (hXX.1 (Sum.inr i) (Sum.inl j)).elim (fun h ↦ False.elim (hi h)) id
      simpa [hi1] using Finset.single_le_sum (fun i' _ ↦ hnonneg (Sum.inr i') (Sum.inl j))
        (Finset.mem_univ i)
    have hsum_ge : (d : ℝ) ≤ ∑ j : Fin d, ∑ i : Fin (d - e), XX (Sum.inr i) (Sum.inl j) := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦ hcol_ge1 j
      simpa using hle
    have hsum_le : ∑ i : Fin (d - e), ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j) ≤
        ((d - e : ℕ) : ℝ) - 1 := by
      calc
        ∑ i : Fin (d - e), ∑ j : Fin d, XX (Sum.inr i) (Sum.inl j)
            ≤ ∑ i : Fin (d - e), (if i = i₀ then (0 : ℝ) else 1) :=
          Finset.sum_le_sum fun i _ ↦ hbot_row_le i
        _ = ((d - e : ℕ) : ℝ) - 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte, zero_add]
          have herase : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then (0 : ℝ) else 1) =
              ∑ _x ∈ Finset.univ.erase i₀, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
          have hpos : 1 ≤ d - e := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
          rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hpos,
            Nat.cast_one]
    rw [Finset.sum_comm] at hsum_ge
    have hde_le : ((d - e : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d e)
    linarith
  obtain ⟨j₁, hj₁⟩ := hex_j₁
  have hex_i₁ : ∃ i₁ : Fin c, XX (Sum.inl i₁) (Sum.inl j₁) = 1 := by
    by_contra hno
    push Not at hno
    have hcol1 := blockPerm_col_sum_eq_one hec hed hXX (Sum.inl j₁)
    rw [Fintype.sum_sum_type] at hcol1
    have htop0 : ∑ i : Fin c, XX (Sum.inl i) (Sum.inl j₁) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        (hXX.1 (Sum.inl i) (Sum.inl j₁)).elim id fun h ↦ False.elim (hno i h)
    have hbot0 : ∑ i : Fin (d - e), XX (Sum.inr i) (Sum.inl j₁) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hj₁ i
    linarith
  obtain ⟨i₁, hi₁⟩ := hex_i₁
  let p₁ : Fin c ⊕ Fin (d - e) := Sum.inl i₁
  let p₂ : Fin c ⊕ Fin (d - e) := Sum.inr i₀
  let q₁ : Fin d ⊕ Fin (c - e) := Sum.inl j₁
  let q₂ : Fin d ⊕ Fin (c - e) := Sum.inr j₀
  have hp12 : p₁ ≠ p₂ := Sum.inl_ne_inr
  have hq12 : q₁ ≠ q₂ := Sum.inl_ne_inr
  have hXX_p1q2 : XX p₁ q₂ = 0 :=
    (hXX.1 p₁ q₂).elim id fun h ↦ False.elim (hp12 (blockPerm_col_unique hXX h h1))
  have hXX_p2q1 : XX p₂ q₁ = 0 := hj₁ i₀
  let YY : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ :=
    Matrix.of fun p q ↦
      if (p = p₁ ∧ q = q₁) ∨ (p = p₂ ∧ q = q₂) then 0
      else if (p = p₁ ∧ q = q₂) ∨ (p = p₂ ∧ q = q₁) then 1
      else XX p q
  have hrow_eq_all : ∀ p, ∑ q, YY p q = ∑ q, XX p q := fun p ↦ by
    have hsub : ({q₁, q₂} : Finset (Fin d ⊕ Fin (c - e))) ⊆ Finset.univ := Finset.subset_univ _
    have hrest : ∀ hp : p ≠ p₁ ∧ p ≠ p₂, ∑ q, YY p q = ∑ q, XX p q := fun ⟨h1, h2⟩ ↦
      Finset.sum_congr rfl fun q _ ↦ by simp [YY, h1, h2]
    by_cases hp1 : p = p₁
    · subst hp1; rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hq12,
        Finset.sum_pair hq12]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq ↦ ?_) ?_
      · have hne : q ≠ q₁ ∧ q ≠ q₂ := by simpa using (Finset.mem_sdiff.mp hq).2
        simp [YY, hne.1, hne.2]
      · simp [YY, hp12, hq12, hi₁, hXX_p1q2, p₁, q₁, q₂]
    · by_cases hp2 : p = p₂
      · subst hp2; rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hq12,
          Finset.sum_pair hq12]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq ↦ ?_) ?_
        · have hne : q ≠ q₁ ∧ q ≠ q₂ := by simpa using (Finset.mem_sdiff.mp hq).2
          simp [YY, hne.1, hne.2]
        · simp [YY, hp12.symm, hq12, h1, hXX_p2q1, p₂, q₁, q₂]
      · exact hrest ⟨hp1, hp2⟩
  have hYY_mem : YY ∈ blockPermMatrices c d e := by
    refine ⟨fun p q ↦ ?_, fun p ↦ (hrow_eq_all p).symm ▸ hXX.2.1 p, fun q ↦ ?_, ?_⟩
    · simp only [YY, Matrix.of_apply]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact hXX.1 p q]
    · have hcol_eq : ∑ p, YY p q = ∑ p, XX p q := by
        have hsub : ({p₁, p₂} : Finset (Fin c ⊕ Fin (d - e))) ⊆ Finset.univ := Finset.subset_univ _
        by_cases hq1 : q = q₁
        · subst hq1; rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hp12,
            Finset.sum_pair hp12]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp ↦ ?_) ?_
          · have hne : p ≠ p₁ ∧ p ≠ p₂ := by simpa using (Finset.mem_sdiff.mp hp).2
            simp [YY, hne.1, hne.2]
          · simp [YY, hp12, hq12, hi₁, hXX_p2q1, p₁, p₂, q₁]
        · by_cases hq2 : q = q₂
          · subst hq2; rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hp12,
              Finset.sum_pair hp12]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp ↦ ?_) ?_
            · have hne : p ≠ p₁ ∧ p ≠ p₂ := by simpa using (Finset.mem_sdiff.mp hp).2
              simp [YY, hne.1, hne.2]
            · simp [YY, hp12, hq12.symm, h1, hXX_p1q2, p₁, p₂, q₂]
          · exact Finset.sum_congr rfl fun p _ ↦ by simp [YY, hq1, hq2]
      rw [hcol_eq]; exact hXX.2.2.1 q
    · rw [Finset.sum_congr rfl fun p _ ↦ hrow_eq_all p]; exact hXX.2.2.2
  let M_aug := augmentedAssignmentMatrix M e lb ub
  have hobj_diff : blockGlapObj M_aug YY - blockGlapObj M_aug XX = (ub - M i₁ j₁) + (ub - lb) := by
    let P4 : Finset ((Fin c ⊕ Fin (d - e)) × (Fin d ⊕ Fin (c - e))) :=
      {(p₁, q₁), (p₂, q₂), (p₁, q₂), (p₂, q₁)}
    have hsplit_sum : ∀ Z : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ,
        blockGlapObj M_aug Z =
          ∑ z ∈ Finset.univ \ P4, M_aug z.1 z.2 * Z z.1 z.2 +
            ∑ z ∈ P4, M_aug z.1 z.2 * Z z.1 z.2 := fun Z ↦ by
      rw [blockGlapObj, ← Fintype.sum_prod_type (f := fun z :
        (Fin c ⊕ Fin (d - e)) × (Fin d ⊕ Fin (c - e)) ↦ M_aug z.1 z.2 * Z z.1 z.2),
        ← Finset.sum_sdiff (Finset.subset_univ P4), add_comm]
    have hrest_eq : ∑ z ∈ Finset.univ \ P4, M_aug z.1 z.2 * YY z.1 z.2 =
        ∑ z ∈ Finset.univ \ P4, M_aug z.1 z.2 * XX z.1 z.2 := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hnot := (Finset.mem_sdiff.mp hz).2
      simp only [P4, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hnot
      have hc1 : ¬((z.1 = p₁ ∧ z.2 = q₁) ∨ (z.1 = p₂ ∧ z.2 = q₂)) :=
        fun h ↦ h.elim (fun h' ↦ hnot (Or.inl h')) (fun h' ↦ hnot (Or.inr (Or.inl h')))
      have hc2 : ¬((z.1 = p₁ ∧ z.2 = q₂) ∨ (z.1 = p₂ ∧ z.2 = q₁)) :=
        fun h ↦ h.elim (fun h' ↦ hnot (Or.inr (Or.inr (Or.inl h'))))
          (fun h' ↦ hnot (Or.inr (Or.inr (Or.inr h'))))
      have hYYz : YY z.1 z.2 = XX z.1 z.2 := by
        dsimp only [YY, Matrix.of_apply]; simp only [hc1, hc2, ↓reduceIte]
      rw [hYYz]
    have hmem1 : (p₁, q₁) ∉ ({(p₂, q₂), (p₁, q₂), (p₂, q₁)} : Finset _) := by simp [hp12, hq12]
    have hmem2 : (p₂, q₂) ∉ ({(p₁, q₂), (p₂, q₁)} : Finset _) := by simp [hp12.symm, hq12.symm]
    have hmem3 : (p₁, q₂) ∉ ({(p₂, q₁)} : Finset _) := by simp [hp12]
    have hP4_YY : ∑ z ∈ P4, M_aug z.1 z.2 * YY z.1 z.2 = ub + ub := by
      simp only [P4]; rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2,
        Finset.sum_insert hmem3, Finset.sum_singleton]
      simp [YY, M_aug, p₁, p₂, q₁, q₂, hp12, hq12]
    have hP4_XX : ∑ z ∈ P4, M_aug z.1 z.2 * XX z.1 z.2 = M i₁ j₁ + lb := by
      simp only [P4]; rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2,
        Finset.sum_insert hmem3, Finset.sum_singleton]
      simp [M_aug, p₁, p₂, q₁, q₂, hi₁, h1, hXX_p1q2, hXX_p2q1]
    rw [hsplit_sum YY, hsplit_sum XX, hrest_eq, hP4_YY, hP4_XX]; ring
  have hgt : blockGlapObj M_aug XX < blockGlapObj M_aug YY := by linarith [hlb i₁ j₁, hub i₁ j₁]
  exact not_lt.mpr (hmax YY hYY_mem) hgt

private lemma partialPerm_row_unique {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) {i : Fin m} {j₁ j₂ : Fin n}
    (h1 : X i j₁ = 1) (h2 : X i j₂ = 1) : j₁ = j₂ := by
  rcases mem_partialPermMatrices_iff.mp hX with ⟨h01, hrow, _, _⟩; by_contra hne
  have hnn : ∀ j, 0 ≤ X i j := fun j ↦ (h01 i j).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hle : ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), X i j ≤ ∑ j : Fin n, X i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnn j
  rw [Finset.sum_pair hne, h1, h2] at hle; linarith [hrow i]

private lemma partialPerm_col_unique {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) {j : Fin n} {i₁ i₂ : Fin m}
    (h1 : X i₁ j = 1) (h2 : X i₂ j = 1) : i₁ = i₂ := by
  rcases mem_partialPermMatrices_iff.mp hX with ⟨h01, _, hcol, _⟩; by_contra hne
  have hnn : ∀ i, 0 ≤ X i j := fun i ↦ (h01 i j).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hle : ∑ i ∈ ({i₁, i₂} : Finset (Fin m)), X i j ≤ ∑ i : Fin m, X i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hnn i
  rw [Finset.sum_pair hne, h1, h2] at hle; linarith [hcol j]

private lemma exists_blockPerm_extending {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d)
    {Y : Matrix (Fin c) (Fin d) ℝ} (hY : Y ∈ partialPermMatrices c d e) :
    ∃ YY ∈ blockPermMatrices c d e,
      YY.toBlocks₁₁ = Y ∧
      (∀ (i : Fin (d - e)) (j : Fin (c - e)), YY (Sum.inr i) (Sum.inr j) = 0) := by
  classical
  rcases mem_partialPermMatrices_iff.mp hY with ⟨h01, hrow, hcol, hsum⟩
  let R : Finset (Fin c) := Finset.univ.filter fun i ↦ ∀ j : Fin d, Y i j = 0
  let C : Finset (Fin d) := Finset.univ.filter fun j ↦ ∀ i : Fin c, Y i j = 0
  have hRc : R.card = c - e := by
    have hcompl : (Finset.univ \ R).card = e := by
      have hrow_eq : ∀ i : Fin c, (∑ j : Fin d, Y i j) = if i ∈ Finset.univ \ R then 1 else 0 := by
        intro i; by_cases hi : i ∈ Finset.univ \ R
        · simp only [hi, ↓reduceIte]
          have hnotR : i ∉ R := (Finset.mem_sdiff.mp hi).2
          have hex : ∃ j : Fin d, Y i j = 1 := by
            by_contra hno; push Not at hno
            exact hnotR (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦
              (h01 i j).elim id fun h ↦ False.elim (hno j h)⟩)
          obtain ⟨j₀, hj₀⟩ := hex; rw [Finset.sum_eq_single j₀]
          · exact hj₀
          · intro j _ hj
            exact (h01 i j).elim id fun h ↦ False.elim (hj (partialPerm_row_unique hY h hj₀))
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ j₀))
        · simp only [hi, ↓reduceIte]
          have hiR : i ∈ R := by
            by_contra hnotR; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotR⟩)
          exact Finset.sum_eq_zero fun j _ ↦ (Finset.mem_filter.mp hiR).2 j
      have hsum' := hsum; simp_rw [hrow_eq, ← Finset.sum_filter] at hsum'
      simp only [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
        nsmul_eq_mul, mul_one] at hsum'
      exact Nat.cast_injective hsum'
    have hle_R : R.card ≤ c := by simpa using Finset.card_le_univ R
    have hcard_sdiff := Finset.card_sdiff_of_subset (Finset.subset_univ R)
    rw [hcompl, Finset.card_univ, Fintype.card_fin] at hcard_sdiff; omega
  have hCc : C.card = d - e := by
    have hcompl : (Finset.univ \ C).card = e := by
      have hcol_eq : ∀ j : Fin d, (∑ i : Fin c, Y i j) = if j ∈ Finset.univ \ C then 1 else 0 := by
        intro j; by_cases hj : j ∈ Finset.univ \ C
        · simp only [hj, ↓reduceIte]
          have hnotC : j ∉ C := (Finset.mem_sdiff.mp hj).2
          have hex : ∃ i : Fin c, Y i j = 1 := by
            by_contra hno; push Not at hno
            exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i ↦
              (h01 i j).elim id fun h ↦ False.elim (hno i h)⟩)
          obtain ⟨i₀, hi₀⟩ := hex; rw [Finset.sum_eq_single i₀]
          · exact hi₀
          · intro i _ hi
            exact (h01 i j).elim id fun h ↦ False.elim (hi (partialPerm_col_unique hY h hi₀))
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ i₀))
        · simp only [hj, ↓reduceIte]
          have hjC : j ∈ C := by
            by_contra hnotC; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotC⟩)
          exact Finset.sum_eq_zero fun i _ ↦ (Finset.mem_filter.mp hjC).2 i
      have hsum' : ∑ j : Fin d, ∑ i : Fin c, Y i j = (e : ℝ) := by
        rw [Finset.sum_comm (f := fun j i ↦ Y i j)]; exact hsum
      simp_rw [hcol_eq, ← Finset.sum_filter] at hsum'
      simp only [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
        nsmul_eq_mul, mul_one] at hsum'
      exact Nat.cast_injective hsum'
    have hle_C : C.card ≤ d := by simpa using Finset.card_le_univ C
    have hcard_sdiff := Finset.card_sdiff_of_subset (Finset.subset_univ C)
    rw [hcompl, Finset.card_univ, Fintype.card_fin] at hcard_sdiff; omega
  let eR : R ≃ Fin (c - e) := Fintype.equivFinOfCardEq (by simp [hRc])
  let eC : C ≃ Fin (d - e) := Fintype.equivFinOfCardEq (by simp [hCc])
  let YY : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ := Matrix.fromBlocks Y
    (Matrix.of fun i j' ↦ if hi : i ∈ R then if eR ⟨i, hi⟩ = j' then 1 else 0 else 0)
    (Matrix.of fun i' j ↦ if hj : j ∈ C then if eC ⟨j, hj⟩ = i' then 1 else 0 else 0) 0
  have h12_col : ∀ j' : Fin (c - e), ∑ i : Fin c, YY (Sum.inl i) (Sum.inr j') = 1 := fun j' ↦ by
    rw [Finset.sum_eq_single (eR.symm j').1]
    · simp [YY, (eR.symm j').2]
    · intro i _ hi; by_cases hiR : i ∈ R
      · have hne : eR ⟨i, hiR⟩ ≠ j' := fun h ↦
          hi (congrArg Subtype.val (eR.injective (h.trans (eR.apply_symm_apply j').symm)))
        simp [YY, hiR, hne]
      · simp [YY, hiR]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have h21_row : ∀ i' : Fin (d - e), ∑ j : Fin d, YY (Sum.inr i') (Sum.inl j) = 1 := fun i' ↦ by
    rw [Finset.sum_eq_single (eC.symm i').1]
    · simp [YY, (eC.symm i').2]
    · intro j _ hj; by_cases hjC : j ∈ C
      · have hne : eC ⟨j, hjC⟩ ≠ i' := fun h ↦
          hj (congrArg Subtype.val (eC.injective (h.trans (eC.apply_symm_apply i').symm)))
        simp [YY, hjC, hne]
      · simp [YY, hjC]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  refine ⟨YY, ⟨fun p q ↦ ?_, fun p ↦ ?_, fun q ↦ ?_, ?_⟩, ?_, fun i j ↦ ?_⟩
  · rcases p with i | i' <;> rcases q with j | j'
    · exact h01 i j
    · simp only [YY, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]; split_ifs <;> simp
    · simp only [YY, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]; split_ifs <;> simp
    · simp [YY]
  · rcases p with i | i'
    · rw [Fintype.sum_sum_type]; by_cases hi : i ∈ R
      · have h1 : ∑ j : Fin d, YY (Sum.inl i) (Sum.inl j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ (Finset.mem_filter.mp hi).2 j
        have h2 : ∑ j' : Fin (c - e), YY (Sum.inl i) (Sum.inr j') = 1 := by
          rw [Finset.sum_eq_single (eR ⟨i, hi⟩)]
          · simp [YY, hi]
          · intro j' _ hj'; simp [YY, hi, hj'.symm]
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        linarith
      · have h2 : ∑ j' : Fin (c - e), YY (Sum.inl i) (Sum.inr j') = 0 :=
          Finset.sum_eq_zero fun j' _ ↦ by simp [YY, hi]
        rw [h2, add_zero]; exact hrow i
    · rw [Fintype.sum_sum_type, h21_row i']; simp [YY]
  · rcases q with j | j'
    · rw [Fintype.sum_sum_type]; by_cases hj : j ∈ C
      · have h1 : ∑ i : Fin c, YY (Sum.inl i) (Sum.inl j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ (Finset.mem_filter.mp hj).2 i
        have h2 : ∑ i' : Fin (d - e), YY (Sum.inr i') (Sum.inl j) = 1 := by
          rw [Finset.sum_eq_single (eC ⟨j, hj⟩)]
          · simp [YY, hj]
          · intro i' _ hi'; simp [YY, hj, hi'.symm]
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        linarith
      · have h2 : ∑ i' : Fin (d - e), YY (Sum.inr i') (Sum.inl j) = 0 :=
          Finset.sum_eq_zero fun i' _ ↦ by simp [YY, hj]
        rw [h2, add_zero]; exact hcol j
    · rw [Fintype.sum_sum_type, h12_col j']; simp [YY]
  · rw [Fintype.sum_sum_type]; simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have h12 :
        ∑ i : Fin c, ∑ j' : Fin (c - e), YY (Sum.inl i) (Sum.inr j') = ((c - e : ℕ) : ℝ) := by
      rw [Finset.sum_comm]; simp [h12_col]
    have h21 :
        ∑ i' : Fin (d - e), ∑ j : Fin d, YY (Sum.inr i') (Sum.inl j) = ((d - e : ℕ) : ℝ) := by
      simp [h21_row]
    have hcast_c : ((c - e : ℕ) : ℝ) = (c : ℝ) - (e : ℝ) := Nat.cast_sub hec
    simp only [YY, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Finset.sum_const_zero] at hsum ⊢
    rw [hsum, h12, h21, hcast_c]; push_cast; ring
  · ext i j; simp [YY]
  · simp [YY]

/-- **Lemma 2**: for `e ≤ min c d`, `lb < M i j < ub` for all `i, j`, and
any maximizer `XX* ∈ Π_{c+(d-e), d+(c-e), c+(d-e)}` of the augmented linear assignment problem
with cost matrix `[[M, ub E], [ub E, lb E]]`, its `c × d` upper-left corner submatrix belongs to
`Π_{c,d,e}` and maximizes `glapObj M` over `Π_{c,d,e}`. -/
theorem upperLeft_isMaxOn_glapObj_of_augmented_isMaxOn {c d e : ℕ}
    (hec : e ≤ c) (hed : e ≤ d) (M : Matrix (Fin c) (Fin d) ℝ)
    {lb ub : ℝ} (hlb : ∀ i j, lb < M i j) (hub : ∀ i j, M i j < ub)
    {XX : Matrix (Fin (c + (d - e))) (Fin (d + (c - e))) ℝ}
    (hXX : XX ∈ partialPermMatrices (c + (d - e)) (d + (c - e)) (c + (d - e)))
    (hmax : IsMaxOn
      (glapObj (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (augmentedAssignmentMatrix M e lb ub)))
      (partialPermMatrices (c + (d - e)) (d + (c - e)) (c + (d - e))) XX) :
    let Xstar : Matrix (Fin c) (Fin d) ℝ :=
      (Matrix.submatrix XX finSumFinEquiv finSumFinEquiv).toBlocks₁₁
    Xstar ∈ partialPermMatrices c d e ∧
      IsMaxOn (glapObj M) (partialPermMatrices c d e) Xstar := by
  let XXb : Matrix (Fin c ⊕ Fin (d - e)) (Fin d ⊕ Fin (c - e)) ℝ :=
    Matrix.submatrix XX finSumFinEquiv finSumFinEquiv
  have hreidx : Matrix.reindex finSumFinEquiv finSumFinEquiv XXb = XX := by ext i j; simp [XXb]
  have hXXb : XXb ∈ blockPermMatrices c d e :=
    (reindex_mem_partialPerm_iff XXb).mp (hreidx ▸ hXX)
  have hmax_b : ∀ YYb ∈ blockPermMatrices c d e,
      blockGlapObj (augmentedAssignmentMatrix M e lb ub) YYb ≤
        blockGlapObj (augmentedAssignmentMatrix M e lb ub) XXb := by
    intro YYb hYYb
    have hYY : Matrix.reindex finSumFinEquiv finSumFinEquiv YYb ∈
        partialPermMatrices (c + (d - e)) (d + (c - e)) (c + (d - e)) :=
      (reindex_mem_partialPerm_iff YYb).mpr hYYb
    have hle : glapObj (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (augmentedAssignmentMatrix M e lb ub))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv YYb) ≤
      glapObj (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (augmentedAssignmentMatrix M e lb ub)) XX := hmax hYY
    rw [glapObj_reindex_eq_blockGlapObj, ← hreidx, glapObj_reindex_eq_blockGlapObj] at hle
    exact hle
  have h22 := augmented_maximizer_blocks22_zero hec hed M hlb hub hXXb hmax_b
  obtain ⟨hXstar_mem, hsum12, hsum21⟩ :=
    blockPerm_upperLeft_mem_of_blocks22_zero hec hed hXXb h22
  refine ⟨hXstar_mem, fun Y hY ↦ ?_⟩
  change glapObj M Y ≤ glapObj M XXb.toBlocks₁₁
  obtain ⟨YYb, hYYb, hYY11, hYY22⟩ := exists_blockPerm_extending hec hed hY
  obtain ⟨_, hYsum12, hYsum21⟩ :=
    blockPerm_upperLeft_mem_of_blocks22_zero hec hed hYYb hYY22
  have hle := hmax_b YYb hYYb
  rw [blockGlapObj_decompose, blockGlapObj_decompose, hYY11, hYsum12, hYsum21,
    hsum12, hsum21] at hle
  have hY22_zero : ∑ i : Fin (d - e), ∑ j : Fin (c - e), YYb (Sum.inr i) (Sum.inr j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hYY22 i j
  have hX22_zero : ∑ i : Fin (d - e), ∑ j : Fin (c - e), XXb (Sum.inr i) (Sum.inr j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ h22 i j
  rw [hY22_zero, hX22_zero] at hle
  linarith

/-- Existence of an exact GLAP maximizer in `Π_{c,d,e}` for `e ≤ min c d`, proved via Lemma 2 and
Hungarian strong duality (`Optimization.exists_isMaxOn_fullAssignment_weight`). -/
theorem exists_isMaxOn_glapObj_partialPermMatrices {c d e : ℕ}
    (M : Matrix (Fin c) (Fin d) ℝ) (hec : e ≤ c) (hed : e ≤ d) :
    ∃ X ∈ partialPermMatrices c d e,
      ∀ Y ∈ partialPermMatrices c d e, glapObj M Y ≤ glapObj M X := by
  classical
  let lb : ℝ := if h : (Finset.univ : Finset (Fin c × Fin d)).Nonempty then
    (Finset.univ.inf' h fun p : Fin c × Fin d ↦ M p.1 p.2) - 1 else -1
  let ub : ℝ := if h : (Finset.univ : Finset (Fin c × Fin d)).Nonempty then
    (Finset.univ.sup' h fun p : Fin c × Fin d ↦ M p.1 p.2) + 1 else 1
  have hlb : ∀ i j, lb < M i j := by
    intro i j
    have hne : (Finset.univ : Finset (Fin c × Fin d)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
    simp only [lb, hne, ↓reduceDIte]
    linarith [Finset.inf'_le (fun p : Fin c × Fin d ↦ M p.1 p.2) (Finset.mem_univ (i, j))]
  have hub : ∀ i j, M i j < ub := by
    intro i j
    have hne : (Finset.univ : Finset (Fin c × Fin d)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
    simp only [ub, hne, ↓reduceDIte]
    linarith [Finset.le_sup' (fun p : Fin c × Fin d ↦ M p.1 p.2) (Finset.mem_univ (i, j))]
  let N := c + (d - e)
  let N' := d + (c - e)
  have hNN' : N = N' := by omega
  let M_aug : Matrix (Fin N) (Fin N') ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (augmentedAssignmentMatrix M e lb ub)
  obtain ⟨σ, hfull, hopt⟩ :=
    Optimization.exists_isMaxOn_fullAssignment_weight (fun i j ↦ M_aug i j) (by simp [hNN'])
  let XX : Matrix (Fin N) (Fin N') ℝ := Matrix.of (Optimization.assignmentMatrix σ)
  have hXX_mem : XX ∈ partialPermMatrices N N' N := by
    refine mem_partialPermMatrices_iff.mpr ⟨fun i j ↦ hfull.1 i j, fun i ↦ (hfull.2.2 i).le,
      fun j ↦ hfull.2.1 j, ?_⟩
    simp only [XX, Matrix.of_apply, hfull.2.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hXX_max : IsMaxOn (glapObj M_aug) (partialPermMatrices N N' N) XX := by
    intro YY hYY
    change glapObj M_aug YY ≤ glapObj M_aug XX
    rcases mem_partialPermMatrices_iff.mp hYY with ⟨h01, hrow, hcol, hsum⟩
    have hYY_full : Optimization.IsFullAssignment (fun i j ↦ YY i j) := by
      refine ⟨h01, hcol, fun i ↦ ?_⟩
      have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
      have hsum_one : ∑ i' : Fin N, ∑ j : Fin N', YY i' j = ∑ _i' : Fin N, (1 : ℝ) := by
        rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      exact (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hrow i').mp hsum_one i (Finset.mem_univ i)
    have hle := hopt (fun i j ↦ YY i j) hYY_full
    rw [glapObj_eq_sum, glapObj_eq_sum]
    simp_rw [mul_comm (M_aug _ _)]
    exact hle
  obtain ⟨hXstar_mem, hXstar_max⟩ :=
    upperLeft_isMaxOn_glapObj_of_augmented_isMaxOn hec hed M hlb hub hXX_mem hXX_max
  exact ⟨_, hXstar_mem, fun Y hY ↦ hXstar_max hY⟩

/-- For `e ≤ min c d`, `glapSolve M e` belongs to `Π_{c,d,e}`. -/
theorem glapSolve_mem_partialPermMatrices {c d e : ℕ}
    (M : Matrix (Fin c) (Fin d) ℝ) (hec : e ≤ c) (hed : e ≤ d) :
    glapSolve M e ∈ partialPermMatrices c d e := by
  classical
  have hex := exists_isMaxOn_glapObj_partialPermMatrices M hec hed
  rw [glapSolve_def]; split_ifs
  exact (Classical.choose_spec hex).1

/-- For `e ≤ min c d`, `glapSolve M e` maximizes `glapObj M` over `Π_{c,d,e}`. -/
theorem isMaxOn_glapObj_glapSolve {c d e : ℕ}
    (M : Matrix (Fin c) (Fin d) ℝ) (hec : e ≤ c) (hed : e ≤ d) :
    IsMaxOn (glapObj M) (partialPermMatrices c d e) (glapSolve M e) := by
  classical
  have hex := exists_isMaxOn_glapObj_partialPermMatrices M hec hed
  rw [glapSolve_def]; split_ifs
  exact (Classical.choose_spec hex).2

/-- For `e ≤ min c d`, `glapSolve M e` maximizes `glapObj M` over the relaxed polytope
`𝒟_{c,d,e}`. -/
theorem isMaxOn_glapObj_doublySubstochasticFixedSum_glapSolve {c d e : ℕ}
    (M : Matrix (Fin c) (Fin d) ℝ) (hec : e ≤ c) (hed : e ≤ d) :
    IsMaxOn (glapObj M) (doublySubstochasticFixedSum c d e) (glapSolve M e) :=
  (isMaxOn_glapObj_doublySubstochasticFixedSum_iff M (glapSolve M e)).mpr
    (isMaxOn_glapObj_glapSolve M hec hed)

end GlapReduction

end Papers.arxiv_2306_04016
