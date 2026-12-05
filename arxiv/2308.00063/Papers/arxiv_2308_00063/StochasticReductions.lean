module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Baraviera, Pedro Duarte, Longmei
   Shu, Maria Joana Torres, "Isospectral Reductions of Non-negative Matrices", arXiv:2308.00063,
   https://arxiv.org/abs/2308.00063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00063.IsospectralReductionCore
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import «Papers».arxiv_2308_00063.ColumnDiameterAndBurr
public import «Papers».arxiv_2308_00063.SpectralMeasurements

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Isospectral Reductions of Stochastic and Doubly-Stochastic Matrices

Formalizes Section 6 of Baraviera, Duarte, Shu, and Torres, *Isospectral Reductions of Non-negative
Matrices* (`arXiv:2308.00063`), under standard Lean axioms.

## Main declarations

* **Example 6.1 (`elsarticle-template-num.tex`, lines 964–976)**:
  `Papers.arxiv_2308_00063.example61Matrix`, `Papers.arxiv_2308_00063.example61Reduced`,
  `Papers.arxiv_2308_00063.innerSpectralRadius`,
  `Papers.arxiv_2308_00063.example61_stochastic_and_dobrushin`,
  `Papers.arxiv_2308_00063.isospectralReductionEval_example61Matrix`,
  `Papers.arxiv_2308_00063.example61_innerSpectralRadius_lt`.
* **Subsection 6.1 — Theorem 6.1 (`\label{semi-norm}`, lines 979–1021)**:
  - `Papers.arxiv_2308_00063.isospectralReductionEval_compl_singleton_mem_colStochastic`,
  - `Papers.arxiv_2308_00063.dobrushinCoeff_isospectralReductionEval_compl_singleton_le`,
  - `Papers.arxiv_2308_00063.isospectralReductionEval_trans`,
  - Theorem 6.1: `thm61_isospectralReductionEval_mem_colStochastic_and_dobrushinCoeff_le`.
* **Subsection 6.1 — Lemma 6.2 & Remark 6.1 (lines 1023–1055)**:
  `Papers.arxiv_2308_00063.minEntry`,
  `Papers.arxiv_2308_00063.lem62_minEntry_isospectralReductionEval_ge`,
  `Papers.arxiv_2308_00063.remark61_minEntry_lt_minEntry_isospectralReductionEval`.
* **Subsection 6.2 — Gershgorin estimate on doubly-stochastic matrices (lines 1056–1085)**:
  `Papers.arxiv_2308_00063.gershgorin_spectrum_subset_iUnion`,
  `Papers.arxiv_2308_00063.gershgorin_isRoot_charpoly_mem_iUnion`,
  `Papers.arxiv_2308_00063.doublyStochastic_pos_compl_singleton_reduction_properties`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Polynomial
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_00063

/-! ### 1. Example 6.1 (`elsarticle-template-num.tex`, lines 964–976) -/

section Example61

/-- The `3 × 3` column-stochastic matrix `A` from Example 6.1 (`arXiv:2308.00063`, Section 6). -/
noncomputable def example61Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 9 / 10, 0], ![1 / 2, 0, 1], ![1 / 2, 1 / 10, 0]]

/-- The `2 × 2` reduced column-stochastic matrix `R` from Example 6.1. -/
noncomputable def example61Reduced : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 9 / 10], ![1, 1 / 10]]

/-- Column-stochasticity and Dobrushin coefficients (`τ(A) = 1`, `τ(R) = 9/10 < 1`) in
Example 6.1. -/
theorem example61_stochastic_and_dobrushin :
    example61Matrix ∈ Matrix.colStochastic ℝ (Fin 3) ∧
      example61Reduced ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      Matrix.dobrushinCoeff example61Matrixᵀ = 1 ∧
      Matrix.dobrushinCoeff example61Reducedᵀ = 9 / 10 ∧
      Matrix.dobrushinCoeff example61Reducedᵀ < Matrix.dobrushinCoeff example61Matrixᵀ := by
  have hcolA : example61Matrix ∈ Matrix.colStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [example61Matrix],
      fun j ↦ by
      fin_cases j <;> norm_num [example61Matrix, Fin.sum_univ_three]⟩
  have hcolR : example61Reduced ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [example61Reduced],
      fun j ↦ by
      fin_cases j <;> norm_num [example61Reduced, Fin.sum_univ_two]⟩
  have hdobA : Matrix.dobrushinCoeff example61Matrixᵀ = 1 := by
    rw [Matrix.dobrushinCoeff_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
      rcases xy with ⟨x, y⟩
      fin_cases x <;> fin_cases y <;>
        simp [Matrix.transpose_apply, example61Matrix, Fin.sum_univ_three] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup'
        (f := fun xy : Fin 3 × Fin 3 ↦
          1 - ∑ z : Fin 3, min (example61Matrixᵀ xy.1 z) (example61Matrixᵀ xy.2 z))
        (Finset.mem_univ (1, 2)))
      simp [Matrix.transpose_apply, example61Matrix, Fin.sum_univ_three]
  have hdobR : Matrix.dobrushinCoeff example61Reducedᵀ = 9 / 10 := by
    rw [Matrix.dobrushinCoeff_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
      rcases xy with ⟨x, y⟩
      fin_cases x <;> fin_cases y <;>
        (simp only [Matrix.transpose_apply, example61Reduced, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]; norm_num)
    · refine le_trans ?_ (Finset.le_sup'
        (f := fun xy : Fin 2 × Fin 2 ↦
          1 - ∑ z : Fin 2, min (example61Reducedᵀ xy.1 z) (example61Reducedᵀ xy.2 z))
        (Finset.mem_univ (0, 1)))
      simp [Matrix.transpose_apply, example61Reduced, Fin.sum_univ_two]; norm_num
  rw [hdobA, hdobR]
  exact ⟨hcolA, hcolR, rfl, rfl, by norm_num⟩

/-- Reducing `example61Matrix` onto `S = {0, 1}` at `ζ = 1` yields `example61Reduced`. -/
theorem isospectralReductionEval_example61Matrix :
    let S : Set (Fin 3) := {0, 1}
    let e : Fin 2 ≃ ↥S :=
      { toFun := fun i ↦ match i with
          | ⟨0, _⟩ => ⟨0, Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨1, Or.inr rfl⟩
        invFun := fun x ↦ match x with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 1
          | ⟨2, hx⟩ => False.elim (by simp [S] at hx)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩; fin_cases i <;> simp [S] at hi ⊢ }
    (example61Matrix.isospectralReductionEval S 1).reindex e.symm e.symm = example61Reduced := by
  intro S e
  let w₀ : ↥Sᶜ := ⟨2, by simp [S]⟩
  have huniq : ∀ w : ↥Sᶜ, w = w₀ := fun ⟨w, hw⟩ ↦ by
    fin_cases w <;> simp [S, w₀] at hw ⊢
  have huniv : (Finset.univ : Finset ↥Sᶜ) = {w₀} := by ext w; simp [huniq w]
  have hsub22 : example61Matrix.submatrix (Subtype.val : ↥Sᶜ → Fin 3) (Subtype.val : ↥Sᶜ → Fin 3) =
      (0 : Matrix ↥Sᶜ ↥Sᶜ ℝ) := by
    ext u v; rw [huniq u, huniq v]; norm_num [example61Matrix, w₀]
  have hP1 : ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
      example61Matrix.submatrix (Subtype.val : ↥Sᶜ → Fin 3) (Subtype.val : ↥Sᶜ → Fin 3)) = 1 := by
    rw [hsub22, sub_zero]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.isospectralReductionEval_apply,
    one_smul, hP1, inv_one, Matrix.mul_apply, huniv, Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;> norm_num [example61Matrix, example61Reduced, e, w₀]

/-- In Example 6.1, `ρ_i(example61Matrix) = √(9/20) < 9/10 = ρ_i(example61Reduced)`. -/
theorem example61_innerSpectralRadius_lt :
    innerSpectralRadius example61Matrix = Real.sqrt (9 / 20) ∧
      innerSpectralRadius example61Reduced = 9 / 10 ∧
      innerSpectralRadius example61Matrix < innerSpectralRadius example61Reduced := by
  have hR_poly : (example61Reduced.map Complex.ofReal).charpoly =
      (X - 1) * (X - C (-(9 / 10 : ℂ))) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.map_apply, example61Reduced, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    rw [show (9 / 10 : ℂ) = 1 - 1 / 10 by norm_num, map_sub, C_1]
    ring
  have hR_roots : (example61Reduced.map Complex.ofReal).charpoly.roots =
      {1, -(9 / 10 : ℂ)} := by
    have hne : (X - 1) * (X - C (-(9 / 10 : ℂ))) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero _)
    rw [hR_poly, Polynomial.roots_mul hne, ← C_1, Polynomial.roots_X_sub_C]
    simp
  have hR_rad : innerSpectralRadius example61Reduced = 9 / 10 := by
    rw [← (innerSpectralRadius_eq_max_roots_erase_one
      example61_stochastic_and_dobrushin.2.1).2.2, hR_roots]
    have herase : ({1, -(9 / 10 : ℂ)} : Multiset ℂ).erase 1 = {-(9 / 10 : ℂ)} := by
      rw [Multiset.insert_eq_cons, Multiset.erase_cons_head]
    rw [herase, Multiset.map_singleton, Multiset.fold_singleton, norm_neg]
    norm_num
  let s : ℝ := Real.sqrt (4 / 5) / 2
  have hs_sq : s ^ 2 = 1 / 5 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let α₁ : ℂ := -(1 / 2 : ℂ) + (s : ℂ) * Complex.I
  let α₂ : ℂ := -(1 / 2 : ℂ) - (s : ℂ) * Complex.I
  have hquad : (X - C α₁) * (X - C α₂) = X ^ 2 + X + C (9 / 20 : ℂ) := by
    have hsum : α₁ + α₂ = -1 := by dsimp only [α₁, α₂]; ring
    have hprod : α₁ * α₂ = (9 / 20 : ℂ) := by
      have hsq_c : (s : ℂ) ^ 2 = (1 / 5 : ℂ) := by
        rw [← Complex.ofReal_pow, hs_sq]; norm_num
      calc α₁ * α₂
          = (-(1 / 2 : ℂ) + (s : ℂ) * Complex.I) * (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) := rfl
        _ = (1 / 4 : ℂ) - (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (1 / 4 : ℂ) - (1 / 5 : ℂ) * (-1) := by rw [hsq_c, Complex.I_sq]
        _ = (9 / 20 : ℂ) := by norm_num
    calc (X - C α₁) * (X - C α₂) = X ^ 2 - C (α₁ + α₂) * X + C (α₁ * α₂) := by
          simp only [map_add, map_mul]; ring
      _ = X ^ 2 + X + C (9 / 20 : ℂ) := by rw [hsum, hprod, map_neg, map_one]; ring
  have hA_poly : (example61Matrix.map Complex.ofReal).charpoly =
      (X - 1) * ((X - C α₁) * (X - C α₂)) := by
    have hrhs : (X - 1) * (X ^ 2 + X + C (9 / 20 : ℂ)) =
        X ^ 3 - X + C (9 / 20 : ℂ) * X - C (9 / 20 : ℂ) := by ring
    rw [hquad, hrhs, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.map_apply, example61Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp; norm_num
    · simp; norm_num
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X]
  have hA_roots : (example61Matrix.map Complex.ofReal).charpoly.roots = {1, α₁, α₂} := by
    have hne1 : (X - 1) * ((X - C α₁) * (X - C α₂)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero α₁) (Polynomial.X_sub_C_ne_zero α₂))
    have hne2 : (X - C α₁) * (X - C α₂) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero α₁) (Polynomial.X_sub_C_ne_zero α₂)
    rw [hA_poly, Polynomial.roots_mul hne1, Polynomial.roots_mul hne2,
      ← C_1, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  have hnorm1 : ‖α₁‖ = Real.sqrt (9 / 20) := by
    have hnsq : Complex.normSq α₁ = 9 / 20 := by
      have hre : α₁.re = -1 / 2 := by simp [α₁]; norm_num
      have him : α₁.im = s := by simp [α₁]
      rw [Complex.normSq_apply, hre, him, ← sq, ← sq, hs_sq]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg α₁), ← Complex.normSq_eq_norm_sq, hnsq]
  have hnorm2 : ‖α₂‖ = Real.sqrt (9 / 20) := by
    have hnsq : Complex.normSq α₂ = 9 / 20 := by
      have hre : α₂.re = -1 / 2 := by simp [α₂]; norm_num
      have him : α₂.im = -s := by simp [α₂]
      rw [Complex.normSq_apply, hre, him, ← sq, ← sq, neg_sq, hs_sq]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg α₂), ← Complex.normSq_eq_norm_sq, hnsq]
  have hA_rad : innerSpectralRadius example61Matrix = Real.sqrt (9 / 20) := by
    rw [← (innerSpectralRadius_eq_max_roots_erase_one
      example61_stochastic_and_dobrushin.1).2.2, hA_roots]
    have herase : ({1, α₁, α₂} : Multiset ℂ).erase 1 = {α₁, α₂} := by
      rw [Multiset.insert_eq_cons, Multiset.erase_cons_head]
    rw [herase]
    have hfold : (({α₁, α₂} : Multiset ℂ).map (fun μ : ℂ ↦ ‖μ‖)).fold max 0 =
        max ‖α₁‖ (max ‖α₂‖ 0) := by
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.fold_cons_left, Multiset.fold_singleton]
    rw [hfold, hnorm1, hnorm2, max_eq_left (Real.sqrt_nonneg _), max_self]
  have hlt : Real.sqrt (9 / 20) < 9 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hA_rad, hR_rad, by rw [hA_rad, hR_rad]; exact hlt⟩

end Example61

/-! ### 2. Subsection 6.1: Decrease of Dobrushin's Semi-Norm (Theorem 6.1) -/

section Theorem61

private lemma dobrushinCoeff_transpose_eq_half_sup_sum_abs {κ : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq κ] {P : Matrix κ κ ℝ} (hP : P ∈ Matrix.colStochastic ℝ κ) :
    Matrix.dobrushinCoeff Pᵀ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : κ × κ ↦ (1 / 2) * ∑ l : κ, |P l ij.1 - P l ij.2|) := by
  rw [Matrix.dobrushinCoeff_eq_sup']
  congr 1; ext ⟨i, j⟩
  have hmin (l : κ) : min (Pᵀ i l) (Pᵀ j l) = (P l i + P l j - |P l i - P l j|) / 2 := by
    simp only [Matrix.transpose_apply, min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  simp_rw [hmin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Matrix.sum_col_of_mem_colStochastic hP i, Matrix.sum_col_of_mem_colStochastic hP j]
  ring

private lemma isUnit_and_isospectralReductionEval_compl_singleton_real {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ι) (hr : A r r ≠ 1) :
    IsUnit ((1 : Matrix ↥({r}ᶜ : Set ι)ᶜ ↥({r}ᶜ : Set ι)ᶜ ℝ) -
        A.submatrix Subtype.val Subtype.val) ∧
      ∀ i j : ↥({r}ᶜ : Set ι),
        A.isospectralReductionEval ({r}ᶜ : Set ι) 1 i j =
          A i.1 j.1 + A i.1 r * A r j.1 / (1 - A r r) := by
  let r₀ : ↥({r}ᶜ : Set ι)ᶜ := ⟨r, by simp⟩
  have huniq : ∀ w : ↥({r}ᶜ : Set ι)ᶜ, w = r₀ := fun w ↦ by
    ext; simpa using w.2
  have huniv : (Finset.univ : Finset ↥({r}ᶜ : Set ι)ᶜ) = {r₀} := by ext w; simp [huniq w]
  set P : Matrix ↥({r}ᶜ : Set ι)ᶜ ↥({r}ᶜ : Set ι)ᶜ ℝ :=
    (1 : Matrix ↥({r}ᶜ : Set ι)ᶜ ↥({r}ᶜ : Set ι)ᶜ ℝ) - A.submatrix Subtype.val Subtype.val
  set Q : Matrix ↥({r}ᶜ : Set ι)ᶜ ↥({r}ᶜ : Set ι)ᶜ ℝ :=
    Matrix.of fun _ _ ↦ (1 - A r r)⁻¹
  have hsub : 1 - A r r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hmul : P * Q = 1 := by
    ext u v; rw [huniq u, huniq v, Matrix.mul_apply, huniv, Finset.sum_singleton]
    simp [P, Q, r₀, mul_inv_cancel₀ hsub]
  have hdet : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hmul
  have hinv : P⁻¹ = Q := by
    rw [← Matrix.mul_one P⁻¹, ← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  refine ⟨(Matrix.isUnit_iff_isUnit_det P).mpr hdet, fun i j ↦ ?_⟩
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  simp only [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.submatrix_apply]
  rw [hinv]
  simp only [Q, Matrix.of_apply, div_eq_mul_inv]
  ring

/-- Single-vertex reduction `R_r(A) = A.isospectralReductionEval {r}ᶜ 1` of a column-stochastic
matrix with `A r r < 1` is column-stochastic (`arXiv:2308.00063`, lines 989–996). -/
theorem isospectralReductionEval_compl_singleton_mem_colStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (r : ι)
    (hr : A r r < 1) :
    A.isospectralReductionEval ({r}ᶜ : Set ι) 1 ∈ Matrix.colStochastic ℝ ↥({r}ᶜ : Set ι) := by
  have hsub_pos : 0 < 1 - A r r := sub_pos.mpr hr
  obtain ⟨_, hentry⟩ := isUnit_and_isospectralReductionEval_compl_singleton_real A r hr.ne
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [hentry]
    exact add_nonneg (Matrix.nonneg_of_mem_colStochastic hA)
      (div_nonneg (mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA)
        (Matrix.nonneg_of_mem_colStochastic hA)) hsub_pos.le)
  · simp_rw [hentry, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hsplit (k : ι) :
        ∑ i : ↥({r}ᶜ : Set ι), A i.1 k = 1 - A r k := by
      have hmap : ∑ i : ↥({r}ᶜ : Set ι), A i.1 k =
          ∑ i ∈ (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map ⟨Subtype.val, Subtype.coe_injective⟩,
            A i k := by rw [Finset.sum_map]; rfl
      have hset : (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map ⟨Subtype.val, Subtype.coe_injective⟩ =
          Finset.univ.erase r := by
        ext x; simp [eq_comm]
      rw [hmap, hset]
      linarith [Finset.add_sum_erase Finset.univ (fun i ↦ A i k) (Finset.mem_univ r),
        Matrix.sum_col_of_mem_colStochastic hA k]
    rw [hsplit j.1, hsplit r]
    field_simp [hsub_pos.ne']; ring

/-- Single-vertex reduction `R_r(A)` does not increase Dobrushin's ergodicity coefficient
(`arXiv:2308.00063`, lines 1005–1020). -/
theorem dobrushinCoeff_isospectralReductionEval_compl_singleton_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (r : ι)
    [Nonempty ↥({r}ᶜ : Set ι)] (hr : A r r < 1) :
    Matrix.dobrushinCoeff (A.isospectralReductionEval ({r}ᶜ : Set ι) 1)ᵀ ≤
      Matrix.dobrushinCoeff Aᵀ := by
  have hsub_pos : 0 < 1 - A r r := sub_pos.mpr hr
  obtain ⟨_, hentry⟩ := isUnit_and_isospectralReductionEval_compl_singleton_real A r hr.ne
  have hR_col := isospectralReductionEval_compl_singleton_mem_colStochastic hA r hr
  have hsum_r : ∑ l : ↥({r}ᶜ : Set ι), A l.1 r = 1 - A r r := by
    have hmap : ∑ l : ↥({r}ᶜ : Set ι), A l.1 r =
        ∑ l ∈ (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map ⟨Subtype.val, Subtype.coe_injective⟩,
          A l r := by rw [Finset.sum_map]; rfl
    have hset : (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map
        ⟨Subtype.val, Subtype.coe_injective⟩ = Finset.univ.erase r := by
      ext x; simp [eq_comm]
    rw [hmap, hset]
    linarith [Finset.add_sum_erase Finset.univ (fun l ↦ A l r) (Finset.mem_univ r),
      Matrix.sum_col_of_mem_colStochastic hA r]
  rw [dobrushinCoeff_transpose_eq_half_sup_sum_abs hR_col,
    dobrushinCoeff_transpose_eq_half_sup_sum_abs hA]
  refine Finset.sup'_le _ _ fun ij _ ↦ ?_
  rcases ij with ⟨i, j⟩
  have hbound : ∑ l : ↥({r}ᶜ : Set ι),
      |A.isospectralReductionEval ({r}ᶜ : Set ι) 1 l i -
       A.isospectralReductionEval ({r}ᶜ : Set ι) 1 l j| ≤
      ∑ l : ι, |A l i.1 - A l j.1| := by
    have hterm (l : ↥({r}ᶜ : Set ι)) :
        |A.isospectralReductionEval ({r}ᶜ : Set ι) 1 l i -
         A.isospectralReductionEval ({r}ᶜ : Set ι) 1 l j| ≤
        |A l.1 i.1 - A l.1 j.1| + A l.1 r * (1 - A r r)⁻¹ * |A r i.1 - A r j.1| := by
      rw [hentry l i, hentry l j]
      have hrew : (A l.1 i.1 + A l.1 r * A r i.1 / (1 - A r r)) -
          (A l.1 j.1 + A l.1 r * A r j.1 / (1 - A r r)) =
          (A l.1 i.1 - A l.1 j.1) + (A l.1 r * (1 - A r r)⁻¹) * (A r i.1 - A r j.1) := by
        simp only [div_eq_mul_inv]; ring
      rw [hrew]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA)
        (inv_nonneg.mpr hsub_pos.le))]
    calc ∑ l : ↥({r}ᶜ : Set ι),
          |A.isospectralReductionEval ({r}ᶜ : Set ι) 1 l i -
           A.isospectralReductionEval ({r}ᶜ : Set ι) 1 l j|
        ≤ ∑ l : ↥({r}ᶜ : Set ι),
            (|A l.1 i.1 - A l.1 j.1| + A l.1 r * (1 - A r r)⁻¹ * |A r i.1 - A r j.1|) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (∑ l : ↥({r}ᶜ : Set ι), |A l.1 i.1 - A l.1 j.1|) +
            (∑ l : ↥({r}ᶜ : Set ι), A l.1 r) * (1 - A r r)⁻¹ * |A r i.1 - A r j.1| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (∑ l : ↥({r}ᶜ : Set ι), |A l.1 i.1 - A l.1 j.1|) + |A r i.1 - A r j.1| := by
          rw [hsum_r, mul_inv_cancel₀ hsub_pos.ne', one_mul]
      _ = ∑ l : ι, |A l i.1 - A l j.1| := by
          have hmap : ∑ l : ↥({r}ᶜ : Set ι), |A l.1 i.1 - A l.1 j.1| =
              ∑ l ∈ (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map
                ⟨Subtype.val, Subtype.coe_injective⟩,
                |A l i.1 - A l j.1| := by rw [Finset.sum_map]; rfl
          have hset : (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map
              ⟨Subtype.val, Subtype.coe_injective⟩ = Finset.univ.erase r := by
            ext x; simp [eq_comm]
          rw [hmap, hset, add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans
    (Finset.le_sup' (f := fun uv : ι × ι ↦ (1 / 2) * ∑ l : ι, |A l uv.1 - A l uv.2|)
      (Finset.mem_univ (i.1, j.1)))

/-- **Transitivity of scalar isospectral reductions** along `U ⊆ S` over any commutative ring
(`arXiv:2308.00063`, Section 1.3 & Section 6.1). -/
theorem isospectralReductionEval_trans {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) {U S : Set ι} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ U)]
    [DecidablePred (· ∈ (Subtype.val ⁻¹' U : Set ↥S))] (hUS : U ⊆ S) (ζ : R)
    (hWW_S : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)))
    (hWW_U : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι))) :
    IsUnit (ζ • 1 - (A.isospectralReductionEval S ζ).submatrix
        (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S)ᶜ → ↥S)
        (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S)ᶜ → ↥S)) ∧
      ((A.isospectralReductionEval S ζ).isospectralReductionEval
          (Subtype.val ⁻¹' U) ζ).reindex
        (Matrix.nestedSubtypeEquiv hUS) (Matrix.nestedSubtypeEquiv hUS) =
        A.isospectralReductionEval U ζ := by
  let W₁ := ↥Sᶜ
  let W₂ := ↥(Subtype.val ⁻¹' U : Set ↥S)ᶜ
  let eW : W₂ ⊕ W₁ ≃ ↥Uᶜ :=
    { toFun := fun x ↦ match x with
        | Sum.inl y => ⟨y.1.1, y.2⟩
        | Sum.inr z => ⟨z.1, fun hzU ↦ z.2 (hUS hzU)⟩
      invFun := fun w ↦ if hw : w.1 ∈ S then Sum.inl ⟨⟨w.1, hw⟩, w.2⟩ else Sum.inr ⟨w.1, hw⟩
      left_inv := fun x ↦ by
        rcases x with y | z
        · simp [y.1.2]
        · have hzS : z.1 ∉ S := z.2
          simp [hzS]
      right_inv := fun w ↦ by
        by_cases hw : w.1 ∈ S <;> simp [hw] }
  set B₁₁ : Matrix W₂ W₂ R :=
    ζ • 1 - A.submatrix (fun y : W₂ ↦ y.1.1) (fun y : W₂ ↦ y.1.1)
  set B₁₂ : Matrix W₂ W₁ R :=
    -A.submatrix (fun y : W₂ ↦ y.1.1) (Subtype.val : W₁ → ι)
  set B₂₁ : Matrix W₁ W₂ R :=
    -A.submatrix (Subtype.val : W₁ → ι) (fun y : W₂ ↦ y.1.1)
  set B₂₂ : Matrix W₁ W₁ R :=
    ζ • 1 - A.submatrix (Subtype.val : W₁ → ι) (Subtype.val : W₁ → ι)
  have hPU_sub : (ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι)).submatrix
      eW eW = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext (y | z) (y' | z')
    · by_cases hy : y = y'
      · subst hy; simp [B₁₁, eW]
      · have hne : y.1.1 ≠ y'.1.1 := fun h ↦ hy (Subtype.ext (Subtype.ext h))
        simp [B₁₁, eW, hy, hne]
    · have hne : (⟨y.1.1, y.2⟩ : ↥Uᶜ) ≠ ⟨z'.1, fun hzU ↦ z'.2 (hUS hzU)⟩ :=
        fun h ↦ z'.2 ((congrArg Subtype.val h) ▸ y.1.2)
      simp [B₁₂, eW, Matrix.smul_apply, Matrix.one_apply_ne hne]
    · have hne : (⟨z.1, fun hzU ↦ z.2 (hUS hzU)⟩ : ↥Uᶜ) ≠ ⟨y'.1.1, y'.2⟩ :=
        fun h ↦ z.2 ((congrArg Subtype.val h) ▸ y'.1.2)
      simp [B₂₁, eW, Matrix.smul_apply, Matrix.one_apply_ne hne]
    · by_cases hz : z = z'
      · subst hz; simp [B₂₂, eW]
      · simp [B₂₂, eW, hz, Subtype.val_injective.ne hz]
  have hfbUnit : IsUnit (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) :=
    hPU_sub ▸ (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.det_submatrix_equiv_self eW
        (ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) (Subtype.val : ↥Uᶜ → ι))).symm ▸
        (Matrix.isUnit_iff_isUnit_det _).mp hWW_U)
  cases hWW_S.nonempty_invertible
  cases hfbUnit.nonempty_invertible
  let _ := Matrix.invertibleOfFromBlocks₂₂Invertible B₁₁ B₁₂ B₂₁ B₂₂
  have hSchur_eq : B₁₁ - B₁₂ * ⅟B₂₂ * B₂₁ =
      ζ • 1 - (A.isospectralReductionEval S ζ).submatrix
        (Subtype.val : W₂ → ↥S) (Subtype.val : W₂ → ↥S) := by
    ext y y'
    simp only [B₁₁, B₁₂, B₂₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.submatrix_apply, Matrix.isospectralReductionEval_apply,
      Matrix.invOf_eq_nonsing_inv]
    by_cases hy : y = y'
    · subst hy
      simp only [sub_sub]
      congr 1
    · simp only [Matrix.one_apply_ne hy, smul_zero, zero_sub]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, B₂₂]
      ring
  have hSchurUnit : IsUnit (ζ • 1 - (A.isospectralReductionEval S ζ).submatrix
      (Subtype.val : W₂ → ↥S) (Subtype.val : W₂ → ↥S)) :=
    hSchur_eq ▸ isUnit_of_invertible _
  refine ⟨hSchurUnit, ?_⟩
  let eU := Matrix.nestedSubtypeEquiv hUS
  have hinv_fb := Matrix.invOf_fromBlocks₂₂_eq B₁₁ B₁₂ B₂₁ B₂₂
  have hPU_inv : ((ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) Subtype.val)⁻¹).reindex
      eW.symm eW.symm = (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)⁻¹ := by
    rw [Matrix.reindex_apply, ← hPU_sub, Matrix.inv_submatrix_equiv]
    ext a b; simp
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.isospectralReductionEval_apply]
  have heU_u : ((eU.symm u : ↥(Subtype.val ⁻¹' U : Set ↥S)) : ↥S).1 = u.1 := rfl
  have heU_v : ((eU.symm v : ↥(Subtype.val ⁻¹' U : Set ↥S)) : ↥S).1 = v.1 := rfl
  rw [heU_u, heU_v, add_assoc]
  congr 1
  set S_mat := B₁₁ - B₁₂ * ⅟B₂₂ * B₂₁
  have hS_inv : (ζ • 1 - (A.isospectralReductionEval S ζ).submatrix
      (Subtype.val : W₂ → ↥S) (Subtype.val : W₂ → ↥S))⁻¹ = ⅟S_mat := by
    rw [← hSchur_eq, Matrix.invOf_eq_nonsing_inv]
  have hB22_inv : B₂₂⁻¹ = ⅟B₂₂ := (Matrix.invOf_eq_nonsing_inv B₂₂).symm
  rw [hS_inv]
  set L_U : Matrix ↥U ↥Uᶜ R := A.submatrix Subtype.val Subtype.val
  set P_U : Matrix ↥Uᶜ ↥Uᶜ R := ζ • 1 - A.submatrix (Subtype.val : ↥Uᶜ → ι) Subtype.val
  set R_U : Matrix ↥Uᶜ ↥U R := A.submatrix Subtype.val Subtype.val
  have hRHS_sum : (L_U * P_U⁻¹ * R_U) u v =
      ∑ a : W₂ ⊕ W₁, ∑ b : W₂ ⊕ W₁,
        A u.1 (eW b).1 * ((Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)⁻¹ b a) * A (eW a).1 v.1 := by
    dsimp only [L_U, R_U]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
    rw [← eW.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← eW.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinv_ba : P_U⁻¹ (eW b) (eW a) =
        (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)⁻¹ b a := by
      have h0 := congrFun (congrFun hPU_inv b) a
      simpa [P_U] using h0
    rw [hinv_ba]
  let A_UC : Matrix ↥U W₁ R := A.submatrix Subtype.val Subtype.val
  let A_CU : Matrix W₁ ↥U R := A.submatrix Subtype.val Subtype.val
  let A_UW : Matrix ↥U W₂ R := A.submatrix Subtype.val (fun y ↦ y.1.1)
  let A_WU : Matrix W₂ ↥U R := A.submatrix (fun y ↦ y.1.1) Subtype.val
  let A_WC : Matrix W₂ W₁ R := A.submatrix (fun y ↦ y.1.1) Subtype.val
  let A_CW : Matrix W₁ W₂ R := A.submatrix Subtype.val (fun y ↦ y.1.1)
  have hB12_eq : B₁₂ = -A_WC := rfl
  have hB21_eq : B₂₁ = -A_CW := rfl
  have hS_inv' : (B₁₁ - B₁₂ * B₂₂⁻¹ * B₂₁)⁻¹ = ⅟S_mat := by
    rw [hB22_inv]; exact (Matrix.invOf_eq_nonsing_inv S_mat).symm
  have hRHS_split : (L_U * P_U⁻¹ * R_U) u v =
      (A_UW * ⅟S_mat * A_WU + A_UW * (⅟S_mat * A_WC * ⅟B₂₂) * A_CU +
        A_UC * (⅟B₂₂ * A_CW * ⅟S_mat) * A_WU +
        A_UC * (⅟B₂₂ + ⅟B₂₂ * A_CW * ⅟S_mat * A_WC * ⅟B₂₂) * A_CU) u v := by
    rw [hRHS_sum]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [Matrix.invOf_eq_nonsing_inv] at hinv_fb
    rw [hinv_fb, hS_inv']
    dsimp only [eW]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_mk, hB12_eq, hB21_eq, hB22_inv, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Finset.sum_mul, Finset.mul_sum, A_UW, A_WU, A_UC, A_CU, A_WC, A_CW]
    ring
  have hLHS_eq :
      (A.submatrix (Subtype.val : ↥U → ι) (Subtype.val : ↥Sᶜ → ι) *
          ((ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)⁻¹ : Matrix ↥Sᶜ ↥Sᶜ R) *
          A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥U → ι)) u v +
        ((A.isospectralReductionEval S ζ).submatrix
            (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S) (Subtype.val : W₂ → ↥S) *
          ⅟S_mat *
          (A.isospectralReductionEval S ζ).submatrix (Subtype.val : W₂ → ↥S)
            (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S)) (eU.symm u) (eU.symm v) =
      (A_UC * ⅟B₂₂ * A_CU +
        (A_UW + A_UC * ⅟B₂₂ * A_CW) * ⅟S_mat * (A_WU + A_WC * ⅟B₂₂ * A_CU)) u v := by
    have h1 : (A.submatrix (Subtype.val : ↥U → ι) (Subtype.val : ↥Sᶜ → ι) *
        ((ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)⁻¹ : Matrix ↥Sᶜ ↥Sᶜ R) *
        A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥U → ι)) =
        A_UC * ⅟B₂₂ * A_CU := by
      change A_UC * B₂₂⁻¹ * A_CU = _; rw [hB22_inv]
    have h2 : ((A.isospectralReductionEval S ζ).submatrix
          (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S) (Subtype.val : W₂ → ↥S) *
        ⅟S_mat *
        (A.isospectralReductionEval S ζ).submatrix (Subtype.val : W₂ → ↥S)
          (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S)) (eU.symm u) (eU.symm v) =
        ((A_UW + A_UC * ⅟B₂₂ * A_CW) * ⅟S_mat * (A_WU + A_WC * ⅟B₂₂ * A_CU)) u v := by
      change ((A_UW + A_UC * B₂₂⁻¹ * A_CW) * ⅟S_mat * (A_WU + A_WC * B₂₂⁻¹ * A_CU)) u v = _
      rw [hB22_inv]
    rw [h1, h2]; rfl
  have hmat_id :
      A_UC * ⅟B₂₂ * A_CU +
        (A_UW + A_UC * ⅟B₂₂ * A_CW) * ⅟S_mat * (A_WU + A_WC * ⅟B₂₂ * A_CU) =
      A_UW * ⅟S_mat * A_WU + A_UW * (⅟S_mat * A_WC * ⅟B₂₂) * A_CU +
        A_UC * (⅟B₂₂ * A_CW * ⅟S_mat) * A_WU +
        A_UC * (⅟B₂₂ + ⅟B₂₂ * A_CW * ⅟S_mat * A_WC * ⅟B₂₂) * A_CU := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  exact hLHS_eq.trans ((congrFun (congrFun hmat_id u) v).trans hRHS_split.symm)

/-- **Theorem 6.1 (`arXiv:2308.00063`, Section 6.1)**: for any
column-stochastic matrix `A` and nonempty subset `S` such that `1 - A_{Sᶜ Sᶜ}` is invertible, the
reduced matrix `R_S(A)` at `ζ = 1` is column-stochastic and satisfies `τ(R_S(A)) ≤ τ(A)`. -/
theorem thm61_isospectralReductionEval_mem_colStochastic_and_dobrushinCoeff_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)] [Nonempty ↥S]
    (hUnit : IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)) :
    A.isospectralReductionEval S 1 ∈ Matrix.colStochastic ℝ ↥S ∧
      Matrix.dobrushinCoeff (A.isospectralReductionEval S 1)ᵀ ≤ Matrix.dobrushinCoeff Aᵀ := by
  suffices h : ∀ (k : ℕ) {κ : Type _} [Fintype κ] [DecidableEq κ] [Nonempty κ]
      {M : Matrix κ κ ℝ} (hM : M ∈ Matrix.colStochastic ℝ κ)
      (T : Set κ) [DecidablePred (· ∈ T)] [Nonempty ↥T],
      Fintype.card ↥Tᶜ = k →
      IsUnit ((1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) - M.submatrix (Subtype.val : ↥Tᶜ → κ) Subtype.val) →
      M.isospectralReductionEval T 1 ∈ Matrix.colStochastic ℝ ↥T ∧
        Matrix.dobrushinCoeff (M.isospectralReductionEval T 1)ᵀ ≤ Matrix.dobrushinCoeff Mᵀ from
    h (Fintype.card ↥Sᶜ) (κ := ι) hA S rfl hUnit
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro κ _ _ _ M hM T _ _ hk hUnitT
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hemp : IsEmpty ↥Tᶜ := Fintype.card_eq_zero_iff.mp hk
      have hT_univ : T = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]; by_contra hx; exact hemp.false ⟨x, hx⟩
      let eT : ↥T ≃ κ :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, hT_univ ▸ Set.mem_univ x⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
      have hR_eq : (M.isospectralReductionEval T 1).reindex eT eT = M := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.isospectralReductionEval_apply, one_smul, Matrix.mul_apply,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        rfl
      have hR_orig : M.isospectralReductionEval T 1 = M.reindex eT.symm eT.symm := by
        ext a b
        have h0 := congrFun (congrFun hR_eq (eT a)) (eT b)
        simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_symm] using h0
      rw [hR_orig]
      refine ⟨Matrix.reindex_mem_colStochastic hM, ?_⟩
      rw [dobrushinCoeff_transpose_eq_half_sup_sum_abs (Matrix.reindex_mem_colStochastic hM),
        dobrushinCoeff_transpose_eq_half_sup_sum_abs hM]
      refine Finset.sup'_le _ _ fun ij _ ↦ ?_
      rw [← eT.symm.sum_comp]
      refine le_of_eq_of_le ?_ (Finset.le_sup'
        (f := fun uv : κ × κ ↦ (1 / 2) * ∑ l : κ, |M l uv.1 - M l uv.2|)
        (Finset.mem_univ (eT ij.1, eT ij.2)))
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Equiv.symm_symm]
    · classical
      obtain ⟨r⟩ := Fintype.card_pos_iff.mp (hk ▸ hk_pos)
      let T₁ : Set κ := ({r.1}ᶜ : Set κ)
      have hTT₁ : T ⊆ T₁ := fun x hxT hxr ↦ r.2 ((Set.mem_singleton_iff.mp hxr) ▸ hxT)
      have hM_rr_lt : M r.1 r.1 < 1 := by
        set B : Matrix ↥Tᶜ ↥Tᶜ ℝ := M.submatrix Subtype.val Subtype.val
        have hB_nn : ∀ u v : ↥Tᶜ, 0 ≤ B u v := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hM
        have hB_col : ∀ v : ↥Tᶜ, ∑ u : ↥Tᶜ, B u v ≤ 1 := fun v ↦ by
          calc ∑ u : ↥Tᶜ, M u.1 v.1
              = ∑ u ∈ (Finset.univ : Finset ↥Tᶜ).map ⟨Subtype.val, Subtype.coe_injective⟩,
                  M u v.1 := by rw [Finset.sum_map]; rfl
            _ ≤ ∑ u : κ, M u v.1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Matrix.nonneg_of_mem_colStochastic hM
            _ = 1 := Matrix.sum_col_of_mem_colStochastic hM v.1
        have hρ_lt : B.perronRoot < 1 := by
          let _ : Nonempty ↥Tᶜ := ⟨r⟩
          obtain ⟨ρ, hρ0, hρ_def, v, hv_nn, hv0, hBv⟩ :=
            Matrix.exists_mulVec_eq_smul_of_nonneg hB_nn
          have hρ_eq : ρ = B.perronRoot := by
            rw [Matrix.perronRoot_def, hρ_def, ENNReal.toReal_ofReal hρ0]
          have hρ_le : ρ ≤ 1 := by
            have hv_sum_pos : 0 < ∑ u : ↥Tᶜ, v u := by
              obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv0
              exact Finset.sum_pos' (fun u _ ↦ hv_nn u) ⟨u₀, Finset.mem_univ u₀,
                lt_of_le_of_ne (hv_nn u₀) (Ne.symm hu₀)⟩
            have hmul_le : ρ * ∑ u : ↥Tᶜ, v u ≤ ∑ u : ↥Tᶜ, v u := by
              calc ρ * ∑ u : ↥Tᶜ, v u
                  = ∑ u : ↥Tᶜ, (ρ • v) u := by simp [Finset.mul_sum]
                _ = ∑ u : ↥Tᶜ, (B *ᵥ v) u := by rw [hBv]
                _ = ∑ u : ↥Tᶜ, ∑ w : ↥Tᶜ, B u w * v w := rfl
                _ = ∑ w : ↥Tᶜ, (∑ u : ↥Tᶜ, B u w) * v w := by
                    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
                _ ≤ ∑ w : ↥Tᶜ, 1 * v w :=
                    Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hB_col w) (hv_nn w)
                _ = ∑ w : ↥Tᶜ, v w := by simp
            exact (mul_le_iff_le_one_left hv_sum_pos).mp hmul_le
          refine lt_of_le_of_ne (hρ_eq ▸ hρ_le) fun heq ↦ ?_
          rw [hρ_eq, heq, one_smul] at hBv
          have hker : ((1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) - B) *ᵥ v = 0 := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBv, sub_self]
          have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnitT
          have hv_zero : v = 0 := by
            calc v = (1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
              _ = (((1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) - B)⁻¹ * ((1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) - B)) *ᵥ v := by
                  rw [Matrix.nonsing_inv_mul _ hdet]
              _ = ((1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) - B)⁻¹ *ᵥ (((1 : Matrix ↥Tᶜ ↥Tᶜ ℝ) - B) *ᵥ v) := by
                  rw [Matrix.mulVec_mulVec]
              _ = 0 := by rw [hker, Matrix.mulVec_zero]
          exact hv0 hv_zero
        by_contra! hge
        have hpow_ge (m : ℕ) : (1 : ℝ) ≤ (B ^ m) r r := by
          refine (one_le_pow₀ hge (n := m)).trans ?_
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, pow_succ, Matrix.mul_apply]
            exact (mul_le_mul_of_nonneg_right ihm (hB_nn r r)).trans
              (Finset.single_le_sum (fun u _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hB_nn m r u)
                (hB_nn u r)) (Finset.mem_univ r))
        have htend : Tendsto (fun m : ℕ ↦ (B ^ m) r r) atTop (𝓝 0) :=
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
            (Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ_lt) r) r
        have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend hpow_ge
        linarith
      obtain ⟨hUnitT₁, _⟩ :=
        isUnit_and_isospectralReductionEval_compl_singleton_real M r.1 hM_rr_lt.ne
      have hT₁_ne : Nonempty ↥T₁ := by
        obtain ⟨t₀⟩ := ‹Nonempty ↥T›
        exact ⟨⟨t₀.1, hTT₁ t₀.2⟩⟩
      set R₁ : Matrix ↥T₁ ↥T₁ ℝ := M.isospectralReductionEval T₁ 1
      have hR₁_col : R₁ ∈ Matrix.colStochastic ℝ ↥T₁ :=
        isospectralReductionEval_compl_singleton_mem_colStochastic hM r.1 hM_rr_lt
      have hR₁_dob : Matrix.dobrushinCoeff R₁ᵀ ≤ Matrix.dobrushinCoeff Mᵀ :=
        dobrushinCoeff_isospectralReductionEval_compl_singleton_le hM r.1 hM_rr_lt
      let U : Set ↥T₁ := Subtype.val ⁻¹' T
      let eU := Matrix.nestedSubtypeEquiv hTT₁
      have hU_ne : Nonempty ↥U := by
        obtain ⟨t₀⟩ := ‹Nonempty ↥T›
        exact ⟨eU.symm t₀⟩
      obtain ⟨hUnitU, htrans⟩ :=
        isospectralReductionEval_trans M hTT₁ 1 (by simpa using hUnitT₁) (by simpa using hUnitT)
      have hUc_card : Fintype.card ↥Uᶜ < k := by
        have hcard_T₁c : Fintype.card ↥T₁ᶜ = 1 :=
          Fintype.card_eq_one_iff.mpr
            ⟨⟨r.1, Set.notMem_compl_iff.mpr (Set.mem_singleton r.1)⟩,
              fun ⟨x, hx⟩ ↦ Subtype.ext (by simpa [T₁] using hx)⟩
        let eSplit : ↥Uᶜ ⊕ ↥T₁ᶜ ≃ ↥Tᶜ :=
          { toFun := fun x ↦ match x with
              | Sum.inl y => ⟨y.1.1, y.2⟩
              | Sum.inr z => ⟨z.1, fun hzT ↦ z.2 (hTT₁ hzT)⟩
            invFun := fun w ↦ if hw : w.1 ∈ T₁ then Sum.inl ⟨⟨w.1, hw⟩, w.2⟩ else Sum.inr ⟨w.1, hw⟩
            left_inv := fun x ↦ by
              rcases x with y | z
              · simp [y.1.2]
              · have hz : z.1 ∉ T₁ := z.2
                simp [hz]
            right_inv := fun w ↦ by
              by_cases hw : w.1 ∈ T₁ <;> simp [hw] }
        have hsum_card : Fintype.card ↥Uᶜ + Fintype.card ↥T₁ᶜ = Fintype.card ↥Tᶜ := by
          simpa using Fintype.card_congr eSplit
        omega
      obtain ⟨hRU_col, hRU_dob⟩ :=
        ih (Fintype.card ↥Uᶜ) hUc_card hR₁_col U rfl (by simpa using hUnitU)
      refine ⟨?_, ?_⟩
      · rw [← htrans]
        exact Matrix.reindex_mem_colStochastic hRU_col
      · rw [← htrans]
        have hdob_re : Matrix.dobrushinCoeff
            ((R₁.isospectralReductionEval U 1).reindex eU eU)ᵀ =
            Matrix.dobrushinCoeff (R₁.isospectralReductionEval U 1)ᵀ := by
          rw [dobrushinCoeff_transpose_eq_half_sup_sum_abs
              (Matrix.reindex_mem_colStochastic hRU_col),
            dobrushinCoeff_transpose_eq_half_sup_sum_abs hRU_col]
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun ij _ ↦ ?_
            rw [← eU.sum_comp]
            refine le_of_eq_of_le ?_ (Finset.le_sup'
              (f := fun uv : ↥U × ↥U ↦
                (1 / 2) * ∑ l : ↥U,
                  |R₁.isospectralReductionEval U 1 l uv.1 - R₁.isospectralReductionEval U 1 l uv.2|)
              (Finset.mem_univ (eU.symm ij.1, eU.symm ij.2)))
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
            rfl
          · refine Finset.sup'_le _ _ fun uv _ ↦ ?_
            have hsum_eq : ∑ l : ↥U,
                |R₁.isospectralReductionEval U 1 l uv.1 - R₁.isospectralReductionEval U 1 l uv.2| =
                ∑ l : ↥T,
                  |((R₁.isospectralReductionEval U 1).reindex eU eU) l (eU uv.1) -
                   ((R₁.isospectralReductionEval U 1).reindex eU eU) l (eU uv.2)| := by
              rw [← eU.sum_comp]
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
              rfl
            rw [hsum_eq]
            exact Finset.le_sup'
              (f := fun ij : ↥T × ↥T ↦
                (1 / 2) * ∑ l : ↥T,
                  |((R₁.isospectralReductionEval U 1).reindex eU eU) l ij.1 -
                   ((R₁.isospectralReductionEval U 1).reindex eU eU) l ij.2|)
              (Finset.mem_univ (eU uv.1, eU uv.2))
        rw [hdob_re]
        exact hRU_dob.trans hR₁_dob

end Theorem61

/-! ### 3. Lemma 6.2 & Remark 6.1: Minimum Entry Amplification
(`elsarticle-template-num.tex`, lines 1023–1055) -/

section Lemma62

theorem le_minEntry_of_forall {ι : Type*} [Nonempty ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hc : ∀ i j : ι, c ≤ A i j) :
    c ≤ minEntry A := by
  have hne : ((fun p : ι × ι ↦ A p.1 p.2) '' Set.univ).Nonempty :=
    Set.Nonempty.image _ Set.univ_nonempty
  refine le_csInf hne ?_
  rintro _ ⟨⟨i, j⟩, _, rfl⟩
  exact hc i j

theorem minEntry_nonneg_of_mem_colStochastic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) :
    0 ≤ minEntry A :=
  le_minEntry_of_forall fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA

private lemma pow_succ_submatrix_compl_entry_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (k : ℕ) (u v : ↥Sᶜ) :
    (Fintype.card ↥Sᶜ : ℝ) ^ k * minEntry A ^ (k + 1) ≤
      (((A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val : Matrix ↥Sᶜ ↥Sᶜ ℝ)) ^ (k + 1)) u v := by
  let _ : Nonempty ι := ⟨u.1⟩
  have hm0 : 0 ≤ minEntry A := minEntry_nonneg_of_mem_colStochastic hA
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  change (Fintype.card ↥Sᶜ : ℝ) ^ k * minEntry A ^ (k + 1) ≤ (B ^ (k + 1)) u v
  induction k generalizing u v with
  | zero =>
    rw [pow_zero, one_mul, pow_one, pow_one]
    exact minEntry_le A u.1 v.1
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    calc (Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * minEntry A ^ (k + 1 + 1)
        = ∑ _w : ↥Sᶜ, ((Fintype.card ↥Sᶜ : ℝ) ^ k * minEntry A ^ (k + 1)) * minEntry A := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ w : ↥Sᶜ, (B ^ (k + 1)) u w * B w v := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            exact mul_le_mul (ih u w) (minEntry_le A w.1 v.1) hm0
              ((mul_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hm0 (k + 1))).trans
                (ih u w))

private lemma neumann_term_entry_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (m : ℕ) (i j : ↥S) :
    minEntry A * ((Fintype.card ↥Sᶜ : ℝ) * minEntry A) ^ (m + 1) ≤
      ((A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) : Matrix ↥S ↥Sᶜ ℝ) *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val : Matrix ↥Sᶜ ↥Sᶜ ℝ) ^ m *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) : Matrix ↥Sᶜ ↥S ℝ)) i j := by
  let _ : Nonempty ι := ⟨i.1⟩
  have hm0 : 0 ≤ minEntry A := minEntry_nonneg_of_mem_colStochastic hA
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
  cases m with
  | zero =>
    rw [pow_zero]
    calc minEntry A * ((Fintype.card ↥Sᶜ : ℝ) * minEntry A) ^ 1
        = ∑ _v : ↥Sᶜ, minEntry A * minEntry A := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ v : ↥Sᶜ, ∑ u : ↥Sᶜ, A i.1 u.1 * (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) u v * A v.1 j.1 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hsum_v : ∑ u : ↥Sᶜ, A i.1 u.1 * (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) u v * A v.1 j.1 =
                A i.1 v.1 * A v.1 j.1 := by
              rw [Finset.sum_eq_single v]
              · simp
              · intro u _ huv; simp [Matrix.one_apply_ne huv]
              · intro hv; exact absurd (Finset.mem_univ v) hv
            rw [hsum_v]
            exact mul_le_mul (minEntry_le A i.1 v.1) (minEntry_le A v.1 j.1) hm0
              (Matrix.nonneg_of_mem_colStochastic hA)
  | succ k =>
    have hmid (v : ↥Sᶜ) :
        (Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * minEntry A ^ (k + 2) ≤
          ∑ u : ↥Sᶜ, A i.1 u.1 * (B ^ (k + 1)) u v := by
      calc (Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * minEntry A ^ (k + 2)
          = ∑ _u : ↥Sᶜ, minEntry A * ((Fintype.card ↥Sᶜ : ℝ) ^ k * minEntry A ^ (k + 1)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ∑ u : ↥Sᶜ, A i.1 u.1 * (B ^ (k + 1)) u v := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              exact mul_le_mul (minEntry_le A i.1 u.1)
                (pow_succ_submatrix_compl_entry_ge hA S k u v)
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hm0 (k + 1)))
                (Matrix.nonneg_of_mem_colStochastic hA)
    calc minEntry A * ((Fintype.card ↥Sᶜ : ℝ) * minEntry A) ^ (k + 2)
        = ∑ _v : ↥Sᶜ, ((Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * minEntry A ^ (k + 2)) * minEntry A := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ v : ↥Sᶜ, ∑ u : ↥Sᶜ, A i.1 u.1 * (B ^ (k + 1)) u v * A v.1 j.1 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [← Finset.sum_mul]
            exact mul_le_mul (hmid v) (minEntry_le A v.1 j.1) hm0
              (Finset.sum_nonneg fun u _ ↦ mul_nonneg
                (Matrix.nonneg_of_mem_colStochastic hA)
                (Matrix.pow_apply_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA)
                  (k + 1) u v))

/-- **Lemma 6.2 (`arXiv:2308.00063`, Section 6.1, lines 1023–1051)**: for any column-stochastic
matrix `A`, nonempty `S : Set ι`, and `perronRoot A_{Sᶜ Sᶜ} < 1`, we have `|Sᶜ| * m(A) < 1` and
`m(R_S(A)) ≥ m(A) / (1 - |Sᶜ| * m(A))`. -/
theorem lem62_minEntry_isospectralReductionEval_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    (hS : S.Nonempty)
    (hρ : (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).perronRoot < 1) :
    (Fintype.card ↥Sᶜ : ℝ) * minEntry A < 1 ∧
      minEntry A / (1 - (Fintype.card ↥Sᶜ : ℝ) * minEntry A) ≤
        minEntry (A.isospectralReductionEval S 1) := by
  let _ : Nonempty ↥S := hS.to_subtype
  obtain ⟨s₀, hs₀⟩ := hS
  let _ : Nonempty ι := ⟨s₀⟩
  have hm0 : 0 ≤ minEntry A := minEntry_nonneg_of_mem_colStochastic hA
  have hcard_lt : Fintype.card ↥Sᶜ < Fintype.card ι := by
    refine Fintype.card_lt_of_injective_not_surjective
      Subtype.val Subtype.val_injective fun hsurj ↦ ?_
    obtain ⟨w, hw⟩ := hsurj s₀
    exact w.2 (hw ▸ hs₀)
  have hm_le_inv : (Fintype.card ι : ℝ) * minEntry A ≤ 1 := by
    calc (Fintype.card ι : ℝ) * minEntry A
        = ∑ _i : ι, minEntry A := by simp
      _ ≤ ∑ i : ι, A i s₀ := Finset.sum_le_sum fun i _ ↦ minEntry_le A i s₀
      _ = 1 := Matrix.sum_col_of_mem_colStochastic hA s₀
  have hSc_lt : (Fintype.card ↥Sᶜ : ℝ) * minEntry A < 1 := by
    have hcard_cast : (Fintype.card ↥Sᶜ : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_lt.mpr hcard_lt
    rcases eq_or_lt_of_le hm0 with h0 | hpos
    · rw [← h0, mul_zero]; exact zero_lt_one
    · exact (mul_lt_mul_of_pos_right hcard_cast hpos).trans_le hm_le_inv
  refine ⟨hSc_lt, le_minEntry_of_forall fun i j ↦ ?_⟩
  set L : Matrix ↥S ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set R : Matrix ↥Sᶜ ↥S ℝ := A.submatrix Subtype.val Subtype.val
  let φ : Matrix ↥Sᶜ ↥Sᶜ ℝ →+ ℝ :=
    { toFun := fun X ↦ (L * X * R) i j
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] }
  have hcont : Continuous φ :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  have hsum_term : HasSum (fun m : ℕ ↦ (L * B ^ m * R) i j)
      ((L * ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ * R) i j) :=
    (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).map φ hcont
  set r : ℝ := (Fintype.card ↥Sᶜ : ℝ) * minEntry A
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) hm0
  have hgeom0 : HasSum (fun m : ℕ ↦ r ^ m) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hSc_lt
  have hgeom : HasSum (fun m : ℕ ↦ minEntry A * r ^ (m + 1)) ((minEntry A * r) * (1 - r)⁻¹) := by
    have hmul := hgeom0.mul_left (minEntry A * r)
    convert hmul using 1
    ext m; ring
  have htsum_ge : (minEntry A * r) * (1 - r)⁻¹ ≤ (L * ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ * R) i j :=
    hasSum_le (fun m ↦ neumann_term_entry_ge hA S m i j) hgeom hsum_term
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hSc_lt).ne'
  calc minEntry A / (1 - r)
      = minEntry A + (minEntry A * r) * (1 - r)⁻¹ := by field_simp [h1r_ne]; ring
    _ ≤ A i.1 j.1 + (L * ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ * R) i j :=
        add_le_add (minEntry_le A i.1 j.1) htsum_ge

/-- **Remark 6.1 (`arXiv:2308.00063`, Section 6.1, lines 1052–1055)**: when `m(A) > 0` and
`Sᶜ.Nonempty`, `m(R_S(A)) > m(A)`. -/
theorem remark61_minEntry_lt_minEntry_isospectralReductionEval {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι)
    [DecidablePred (· ∈ S)] (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hρ : (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).perronRoot < 1)
    (hm_pos : 0 < minEntry A) :
    minEntry A < minEntry (A.isospectralReductionEval S 1) := by
  let _ : Nonempty ↥Sᶜ := hSc.to_subtype
  obtain ⟨hSc_lt, hge⟩ := lem62_minEntry_isospectralReductionEval_ge hA S hS hρ
  have hr_pos : 0 < (Fintype.card ↥Sᶜ : ℝ) * minEntry A :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hm_pos
  have hdenom_pos : 0 < 1 - (Fintype.card ↥Sᶜ : ℝ) * minEntry A := sub_pos.mpr hSc_lt
  have hlt : minEntry A < minEntry A / (1 - (Fintype.card ↥Sᶜ : ℝ) * minEntry A) := by
    rw [lt_div_iff₀ hdenom_pos]
    nlinarith
  exact hlt.trans_le hge

end Lemma62

/-! ### 4. Subsection 6.2: Gershgorin Estimate on Doubly-Stochastic Matrices
(`elsarticle-template-num.tex`, lines 1056–1085) -/

section GershgorinEstimate

/-- **Gershgorin's circle theorem (spectrum form, `arXiv:2308.00063`, Section 6.2,
lines 1060–1063)**: every element of `spectrum ℂ A` belongs to `⋃ i, A.gershgorinDisc i`. -/
theorem gershgorin_spectrum_subset_iUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    spectrum ℂ A ⊆ ⋃ i : ι, A.gershgorinDisc i :=
  A.spectrum_subset_iUnion_gershgorinDisc

/-- **Gershgorin's circle theorem (characteristic-root form)**: every complex root of `A.charpoly`
belongs to `⋃ i, A.gershgorinDisc i`. -/
theorem gershgorin_isRoot_charpoly_mem_iUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {μ : ℂ} (hμ : A.charpoly.IsRoot μ) :
    μ ∈ ⋃ i : ι, A.gershgorinDisc i :=
  A.isRoot_charpoly_mem_iUnion_gershgorinDisc hμ

/-- **Section 6.2 Gershgorin shrinkage on positive doubly-stochastic matrices
(`arXiv:2308.00063`, lines 1065–1085)**: if `3 ≤ Fintype.card ι` and `A` is entrywise strictly
positive and doubly stochastic (both column- and row-stochastic), then eliminating any vertex `r`
at `ζ = 1` produces a strictly positive doubly-stochastic matrix
`R = A.isospectralReductionEval {r}ᶜ 1` whose row Gershgorin disc radii strictly shrink at every
remaining vertex (`R.offDiagRowSum i < A.offDiagRowSum i.1`). -/
theorem doublyStochastic_pos_compl_singleton_reduction_properties {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι) {A : Matrix ι ι ℝ}
    (hcol : A ∈ Matrix.colStochastic ℝ ι) (hrow : A ∈ Matrix.rowStochastic ℝ ι)
    (hpos : ∀ i j : ι, 0 < A i j) (r : ι) :
    let R := A.isospectralReductionEval ({r}ᶜ : Set ι) 1
    (∀ i j : ↥({r}ᶜ : Set ι), 0 < R i j) ∧
      R ∈ Matrix.colStochastic ℝ ↥({r}ᶜ : Set ι) ∧
      R ∈ Matrix.rowStochastic ℝ ↥({r}ᶜ : Set ι) ∧
      ∀ i : ↥({r}ᶜ : Set ι), R.offDiagRowSum i < A.offDiagRowSum i.1 := by
  dsimp only
  set R := A.isospectralReductionEval ({r}ᶜ : Set ι) 1
  have hex_ne : ∃ j : ι, j ≠ r := by
    by_contra! hall
    have hle1 : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
      (hall a).trans (hall b).symm
    omega
  obtain ⟨j₀, hj₀⟩ := hex_ne
  have hArr_lt : A r r < 1 := by
    have hsum := Matrix.sum_row_of_mem_rowStochastic hrow r
    have hpair : A r r + A r j₀ ≤ ∑ j : ι, A r j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩)]
      have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase r).erase j₀, A r j :=
        Finset.sum_nonneg fun j _ ↦ (hpos r j).le
      linarith
    linarith [hpos r j₀]
  have hsub_pos : 0 < 1 - A r r := sub_pos.mpr hArr_lt
  obtain ⟨_, hentry⟩ := isUnit_and_isospectralReductionEval_compl_singleton_real A r hArr_lt.ne
  have hR_pos : ∀ i j : ↥({r}ᶜ : Set ι), 0 < R i j := fun i j ↦ by
    dsimp only [R]
    rw [hentry]
    exact add_pos (hpos i.1 j.1) (div_pos (mul_pos (hpos i.1 r) (hpos r j.1)) hsub_pos)
  have hR_col : R ∈ Matrix.colStochastic ℝ ↥({r}ᶜ : Set ι) :=
    isospectralReductionEval_compl_singleton_mem_colStochastic hcol r hArr_lt
  have hrow_split (k : ι) :
      ∑ j : ↥({r}ᶜ : Set ι), A k j.1 = 1 - A k r := by
    have hmap : ∑ j : ↥({r}ᶜ : Set ι), A k j.1 =
        ∑ j ∈ (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map ⟨Subtype.val, Subtype.coe_injective⟩,
          A k j := by rw [Finset.sum_map]; rfl
    have hset : (Finset.univ : Finset ↥({r}ᶜ : Set ι)).map ⟨Subtype.val, Subtype.coe_injective⟩ =
        Finset.univ.erase r := by ext x; simp [eq_comm]
    rw [hmap, hset]
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A k j) (Finset.mem_univ r),
      Matrix.sum_row_of_mem_rowStochastic hrow k]
  have hR_row : R ∈ Matrix.rowStochastic ℝ ↥({r}ᶜ : Set ι) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hR_pos i j).le, fun i ↦ ?_⟩
    dsimp only [R]
    simp_rw [hentry, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hrow_split i.1, hrow_split r, mul_div_cancel_right₀ _ hsub_pos.ne']
    ring
  have hR_offDiag (i : ↥({r}ᶜ : Set ι)) : R.offDiagRowSum i < A.offDiagRowSum i.1 := by
    rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
    have hR_abs : ∑ j ∈ Finset.univ.erase i, ‖R i j‖ = ∑ j ∈ Finset.univ.erase i, R i j :=
      Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (hR_pos i j).le
    have hA_abs : ∑ j ∈ Finset.univ.erase i.1, ‖A i.1 j‖ = ∑ j ∈ Finset.univ.erase i.1, A i.1 j :=
      Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (hpos i.1 j).le
    rw [hR_abs, hA_abs]
    have hR_sum : ∑ j ∈ Finset.univ.erase i, R i j =
        (∑ j ∈ Finset.univ.erase i, A i.1 j.1) +
          A i.1 r * (∑ j ∈ Finset.univ.erase i, A r j.1) / (1 - A r r) := by
      dsimp only [R]
      simp_rw [hentry, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hr_erase : ∑ j ∈ Finset.univ.erase i, A r j.1 = 1 - A r r - A r i.1 := by
      linarith [Finset.add_sum_erase Finset.univ (fun j : ↥({r}ᶜ : Set ι) ↦ A r j.1)
        (Finset.mem_univ i), hrow_split r]
    have hA_split : ∑ j ∈ Finset.univ.erase i.1, A i.1 j =
        (∑ j ∈ Finset.univ.erase i, A i.1 j.1) + A i.1 r := by
      have hmap : ∑ j ∈ Finset.univ.erase i, A i.1 j.1 =
          ∑ j ∈ (Finset.univ.erase i).map ⟨Subtype.val, Subtype.coe_injective⟩, A i.1 j := by
        rw [Finset.sum_map]; rfl
      have hr_mem : r ∈ Finset.univ.erase i.1 :=
        Finset.mem_erase.mpr ⟨Ne.symm i.2, Finset.mem_univ r⟩
      have hset : insert r ((Finset.univ.erase i).map ⟨Subtype.val, Subtype.coe_injective⟩) =
          Finset.univ.erase i.1 := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_erase, ne_eq,
          Function.Embedding.coeFn_mk, Finset.mem_univ, and_true, Subtype.exists,
          Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨a, ha, hai, rfl⟩)
          · exact Ne.symm i.2
          · exact fun h ↦ hai (Subtype.ext h)
        · intro hxi
          by_cases hxr : x = r
          · exact Or.inl hxr
          · exact Or.inr ⟨x, hxr, fun h ↦ hxi (congrArg Subtype.val h), rfl⟩
      have hr_notmem : r ∉ (Finset.univ.erase i).map ⟨Subtype.val, Subtype.coe_injective⟩ := by
        simp
      rw [hmap, ← hset, Finset.sum_insert hr_notmem, add_comm]
    rw [hR_sum, hr_erase, hA_split]
    have hfrac_lt : A i.1 r * (1 - A r r - A r i.1) / (1 - A r r) < A i.1 r := by
      rw [div_lt_iff₀ hsub_pos]
      nlinarith [hpos i.1 r, hpos r i.1]
    linarith
  exact ⟨hR_pos, hR_col, hR_row, hR_offDiag⟩

end GershgorinEstimate

end Papers.arxiv_2308_00063
