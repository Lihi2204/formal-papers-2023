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
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Positive Isospectral Reductions: Concrete Families and Averaging-Matrix Bounds

Formalizes Subsection 5.3 (Examples 5.1–5.5 and Remarks 5.3–5.4) and Subsection 5.4
(entrywise bounds near the averaging matrix and Proposition 5.4) of Baraviera, Duarte, Shu, and
Torres, *Isospectral Reductions of Non-negative Matrices* (`arXiv:2308.00063`), in Lean with
standard axioms.

## Main declarations

* **Example 5.1 (`elsarticle-template-num.tex`, lines 696–765)**: `example51Matrix`,
  `example51Reduced`, `example51Matrix_mem_colStochastic`,
  `dobrushinCoeff_example51Matrix_transpose`, `isospectralReductionEval_example51Matrix`,
  `example51Reduced_properties`, `charpoly_example51Matrix_one`, `charpoly_example51Matrix_two`.
* **Example 5.2 (`elsarticle-template-num.tex`, lines 769–797)**: `example52Matrix`,
  `example52Reduced`, `example52Matrix_mem_colStochastic`,
  `dobrushinCoeff_example52Matrix_transpose_ge`, `isospectralReductionEval_example52Matrix`,
  `example52Reduced_properties`.
* **Example 5.3 & Remarks 5.3–5.4 (`elsarticle-template-num.tex`, lines 799–858)**:
  `rowAverageVec`, `example53Matrix`, `example53Reduced`, `example53Matrix_mem_colStochastic`,
  `dobrushinCoeff_example53Matrix_transpose_ge`, `isospectralReductionEval_example53Matrix`,
  `example53Reduced_properties`, `remark53_rankOne_rowAverage_properties`,
  `remark54_googleMatrix_eq`.
* **Example 5.4 (`elsarticle-template-num.tex`, lines 861–890)**: `example54Matrix`,
  `example54Reduced`, `example54Matrix_mem_colStochastic`,
  `dobrushinCoeff_example54Matrix_transpose`, `isospectralReductionEval_example54Matrix`,
  `example54Reduced_properties`.
* **Example 5.5 (`elsarticle-template-num.tex`, lines 892–900)**: `bandedSubmatrix_pos`,
  `isospectralReductionEval_banded_pos`.
* **Subsection 5.4 (`elsarticle-template-num.tex`, lines 902–958)**:
  `isospectralReductionEval_one_apply_le_of_entry_le`, `averagingBound`,
  `prop54_isospectralReductionEval_averagingBound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Polynomial
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_00063

/-! ### 1. Shared Block-Reduction & Rank-One Dobrushin Helpers -/

section SharedHelpers

/-- Canonical retained index set `Set.range Sum.inr` in `Fin k ⊕ Fin n`. -/
def inrSet (k n : ℕ) : Set (Fin k ⊕ Fin n) := Set.range Sum.inr
@[simp, grind =] theorem mem_inrSet_iff {k n : ℕ} (x : Fin k ⊕ Fin n) :
    x ∈ inrSet k n ↔ ∃ j : Fin n, Sum.inr j = x := Iff.rfl

/-- Canonical equivalence `Fin n ≃ ↥(inrSet k n)`. -/
def inrSetEquiv (k n : ℕ) : Fin n ≃ ↥(inrSet k n) where
  toFun j := ⟨Sum.inr j, ⟨j, rfl⟩⟩
  invFun | ⟨Sum.inl _, hx⟩ => False.elim (by obtain ⟨_, h⟩ := hx; cases h) | ⟨Sum.inr j, _⟩ => j
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, hx⟩ => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
    | ⟨Sum.inr _, _⟩ => rfl
@[simp, grind =] theorem inrSetEquiv_apply_coe (k n : ℕ) (j : Fin n) :
    ((inrSetEquiv k n j : ↥(inrSet k n)) : Fin k ⊕ Fin n) = Sum.inr j := rfl
@[simp, grind =] theorem inrSetEquiv_symm_inr (k n : ℕ) (j : Fin n) :
    (inrSetEquiv k n).symm ⟨Sum.inr j, ⟨j, rfl⟩⟩ = j := rfl

/-- Canonical equivalence `Fin k ≃ ↥(inrSet k n)ᶜ`. -/
def complInrSetEquiv (k n : ℕ) : Fin k ≃ ↥(inrSet k n)ᶜ where
  toFun i := ⟨Sum.inl i, by rintro ⟨j, h⟩; cases h⟩
  invFun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr j, hx⟩ => False.elim (hx ⟨j, rfl⟩)
  left_inv _ := rfl
  right_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr j, hx⟩ => False.elim (hx ⟨j, rfl⟩)
@[simp, grind =] theorem complInrSetEquiv_apply_coe (k n : ℕ) (i : Fin k) :
    ((complInrSetEquiv k n i : ↥(inrSet k n)ᶜ) : Fin k ⊕ Fin n) = Sum.inl i := rfl
@[simp, grind =] theorem complInrSetEquiv_symm_inl (k n : ℕ) (i : Fin k) :
    (complInrSetEquiv k n).symm ⟨Sum.inl i, by rintro ⟨j, h⟩; cases h⟩ = i := rfl

private lemma finTwoAllA_inv_eq {a : ℝ} (ha : 2 * a ≠ 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, a], ![a, a]]
    let invM : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - 2 * a)⁻¹ • Matrix.of ![![1 - a, a], ![a, 1 - a]]
    IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M)⁻¹ = invM := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, a], ![a, a]]
  set invM : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 - 2 * a)⁻¹ • Matrix.of ![![1 - a, a], ![a, 1 - a]]
  have h12' : 1 - a * 2 ≠ 0 := fun h ↦ ha (by linarith)
  have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) * invM = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, M, invM, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      · field_simp [h12']; ring
  have hdet : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M).det :=
    Matrix.isUnit_det_of_right_inverse hmul
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet, ?_⟩
  calc ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M)⁻¹
      = ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M)⁻¹ *
          (((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) * invM) := by rw [hmul, Matrix.mul_one]
    _ = 1 * invM := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
    _ = invM := Matrix.one_mul invM

private lemma fromBlocks_isospectralReductionEval_inrSet {k n : ℕ}
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin n) ℝ)
    (A₂₁ : Matrix (Fin n) (Fin k) ℝ) (A₂₂ : Matrix (Fin n) (Fin n) ℝ)
    [DecidablePred (· ∈ inrSet k n)] :
    ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).isospectralReductionEval (inrSet k n) 1).reindex
        (inrSetEquiv k n).symm (inrSetEquiv k n).symm =
      A₂₂ + A₂₁ * ((1 : Matrix (Fin k) (Fin k) ℝ) - A₁₁)⁻¹ * A₁₂ := by
  set M := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
  let eS := inrSetEquiv k n
  let eC := complInrSetEquiv k n
  have hsub11 : M.submatrix (Subtype.val : ↥(inrSet k n)ᶜ → Fin k ⊕ Fin n) Subtype.val =
      A₁₁.submatrix eC.symm eC.symm := by
    ext u v; rcases u with ⟨i | j, hu⟩ <;> rcases v with ⟨i' | j', hv⟩
    · rfl
    · exact False.elim (hv ⟨j', rfl⟩)
    · exact False.elim (hu ⟨j, rfl⟩)
    · exact False.elim (hu ⟨j, rfl⟩)
  have hP : ((1 : Matrix ↥(inrSet k n)ᶜ ↥(inrSet k n)ᶜ ℝ) -
      M.submatrix (Subtype.val : ↥(inrSet k n)ᶜ → Fin k ⊕ Fin n) Subtype.val) =
      ((1 : Matrix (Fin k) (Fin k) ℝ) - A₁₁).submatrix eC.symm eC.symm := by
    rw [hsub11]; ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, eC.symm.injective.ne huv]
  have hPinv : (((1 : Matrix ↥(inrSet k n)ᶜ ↥(inrSet k n)ᶜ ℝ) -
      M.submatrix (Subtype.val : ↥(inrSet k n)ᶜ → Fin k ⊕ Fin n) Subtype.val)⁻¹).reindex
      eC.symm eC.symm = ((1 : Matrix (Fin k) (Fin k) ℝ) - A₁₁)⁻¹ := by
    rw [hP, Matrix.inv_submatrix_equiv]
    ext i j; simp
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.isospectralReductionEval_apply,
    one_smul, Matrix.add_apply, Equiv.symm_symm]
  have h22 : M (eS i).1 (eS j).1 = A₂₂ i j := by simp [M, eS]
  rw [h22]
  congr 1
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  set Pinv : Matrix ↥(inrSet k n)ᶜ ↥(inrSet k n)ᶜ ℝ :=
    ((1 : Matrix ↥(inrSet k n)ᶜ ↥(inrSet k n)ᶜ ℝ) -
      M.submatrix (Subtype.val : ↥(inrSet k n)ᶜ → Fin k ⊕ Fin n) Subtype.val)⁻¹
  rw [← Fintype.sum_equiv eC
    (fun u : Fin k ↦ (∑ v : ↥(inrSet k n)ᶜ, M (eS i).1 v.1 * Pinv v (eC u)) * M (eC u).1 (eS j).1)
    (fun u : ↥(inrSet k n)ᶜ ↦ (∑ v : ↥(inrSet k n)ᶜ, M (eS i).1 v.1 * Pinv v u) * M u.1 (eS j).1)
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h12 : M (eC u).1 (eS j).1 = A₁₂ u j := by simp [M, eS, eC]
  rw [h12]
  congr 1
  rw [← Fintype.sum_equiv eC
    (fun v : Fin k ↦ M (eS i).1 (eC v).1 * Pinv (eC v) (eC u))
    (fun v : ↥(inrSet k n)ᶜ ↦ M (eS i).1 v.1 * Pinv v (eC u))
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h21 : M (eS i).1 (eC v).1 = A₂₁ i v := by simp [M, eS, eC]
  have hinv_uv : Pinv (eC v) (eC u) = ((1 : Matrix (Fin k) (Fin k) ℝ) - A₁₁)⁻¹ v u := by
    have h0 := congrFun (congrFun hPinv v) u
    simpa [Pinv] using h0
  rw [h21, hinv_uv]

private lemma sum_ite_val_zero {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.1 = 0 then f i else 0) = f ⟨0, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hz : ∑ x ∈ Finset.univ.erase i₀, (if x.1 = 0 then f x else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hx).1 (Fin.ext h))
  simp [i₀, hz]

private lemma dobrushinCoeff_transpose_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    Matrix.dobrushinCoeff Aᵀ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun xy : ι × ι ↦ 1 - ∑ z : ι, min (A z xy.1) (A z xy.2)) := by
  simp [Matrix.dobrushinCoeff_eq_sup']

private lemma dobrushinCoeff_transpose_smul_add_vecMulVec_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {q p : ℝ} (hq : 0 ≤ q) (_hp : 0 ≤ p) (hqp : q + p = 1)
    {B : Matrix ι ι ℝ} {v : ι → ℝ} (hv_sum : ∑ i, v i = 1) :
    Matrix.dobrushinCoeff (q • B + p • Matrix.vecMulVec v 1)ᵀ =
      q * Matrix.dobrushinCoeff Bᵀ := by
  set R := q • B + p • Matrix.vecMulVec v 1
  have hmin_term (x y z : ι) :
      min (R z x) (R z y) = q * min (B z x) (B z y) + p * v z := by
    simp only [R, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      mul_one, smul_eq_mul]
    rw [min_add_add_right, mul_min_of_nonneg _ _ hq]
  have hsum (x y : ι) :
      1 - ∑ z : ι, min (R z x) (R z y) = q * (1 - ∑ z : ι, min (B z x) (B z y)) := by
    simp_rw [hmin_term, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_one]
    calc 1 - (q * ∑ z : ι, min (B z x) (B z y) + p)
        = (q + p) - (q * ∑ z : ι, min (B z x) (B z y) + p) := by rw [hqp]
      _ = q * (1 - ∑ z : ι, min (B z x) (B z y)) := by ring
  rw [dobrushinCoeff_transpose_eq_sup', dobrushinCoeff_transpose_eq_sup']
  simp_rw [hsum]
  obtain ⟨xy₀, _, hxy₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι × ι))
    (fun xy : ι × ι ↦ 1 - ∑ z : ι, min (B z xy.1) (B z xy.2))
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun xy _ ↦ mul_le_mul_of_nonneg_left ?_ hq
    exact Finset.le_sup'
      (f := fun uv : ι × ι ↦ 1 - ∑ z : ι, min (B z uv.1) (B z uv.2)) (Finset.mem_univ xy)
  · rw [hxy₀]
    exact Finset.le_sup'
      (f := fun uv : ι × ι ↦ q * (1 - ∑ z : ι, min (B z uv.1) (B z uv.2))) (Finset.mem_univ xy₀)

/-- Shared `(2 + m) × (2 + m)` block template for Examples 5.1, 5.2, and 5.3. -/
noncomputable def twoByTwoTopBlockMatrix (a p : ℝ) {m : ℕ}
    (u v : Fin m → ℝ) (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of ![![a, a], ![a, a]])
    (Matrix.of fun i _ ↦ if i = 0 then p else 0)
    (Matrix.of fun i j ↦ if j = 0 then u i else v i) D

private lemma twoByTwoTopBlockMatrix_mem_colStochastic {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : 0 ≤ p) {m : ℕ} {u v : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu_sum : ∑ i : Fin m, u i = 1 - 2 * a) (hv_sum : ∑ i : Fin m, v i = 1 - 2 * a)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD_nn : ∀ i j, 0 ≤ D i j)
    (hD_col : ∀ j : Fin m, ∑ i : Fin m, D i j = 1 - p) :
    twoByTwoTopBlockMatrix a p u v D ∈ Matrix.colStochastic ℝ (Fin 2 ⊕ Fin m) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [twoByTwoTopBlockMatrix, ha.1.le]
    · fin_cases i <;> simp [twoByTwoTopBlockMatrix, hp]
    · fin_cases j <;> simp [twoByTwoTopBlockMatrix, hu i, hv i]
    · exact hD_nn i j
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
    rcases j with j | j
    · fin_cases j
      · simp [twoByTwoTopBlockMatrix, hu_sum]; ring
      · simp [twoByTwoTopBlockMatrix, hv_sum]; ring
    · simp [twoByTwoTopBlockMatrix, hD_col j]

private lemma isospectralReductionEval_twoByTwoTopBlockMatrix {a p : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {m : ℕ} (u v : Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) [DecidablePred (· ∈ inrSet 2 m)] :
    ((twoByTwoTopBlockMatrix a p u v D).isospectralReductionEval (inrSet 2 m) 1).reindex
        (inrSetEquiv 2 m).symm (inrSetEquiv 2 m).symm =
      D + p • Matrix.vecMulVec (fun i : Fin m ↦ ((1 - a) * u i + a * v i) / (1 - 2 * a)) 1 := by
  have ha_ne : 2 * a ≠ 1 := by linarith [ha.2]
  have h12a_ne : 1 - 2 * a ≠ 0 := sub_ne_zero.mpr ha_ne.symm
  obtain ⟨_, hinv⟩ := finTwoAllA_inv_eq ha_ne
  rw [twoByTwoTopBlockMatrix, fromBlocks_isospectralReductionEval_inrSet, hinv]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, mul_zero,
    add_zero, Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  field_simp [h12a_ne]

private lemma dobrushinCoeff_twoByTwoTopBlockMatrix_ge_scaled {a p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} [Nonempty (Fin m)] (u v : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    (1 - p) * Matrix.dobrushinCoeff Bᵀ ≤
      Matrix.dobrushinCoeff (twoByTwoTopBlockMatrix a p u v ((1 - p) • B))ᵀ := by
  have hq : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  rw [dobrushinCoeff_transpose_eq_sup', dobrushinCoeff_transpose_eq_sup']
  obtain ⟨uv, _, huv⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m × Fin m))
    (fun xy : Fin m × Fin m ↦ 1 - ∑ z : Fin m, min (B z xy.1) (B z xy.2))
  rw [huv]
  refine le_trans ?_ (Finset.le_sup'
    (f := fun xy : (Fin 2 ⊕ Fin m) × (Fin 2 ⊕ Fin m) ↦
      1 - ∑ z : Fin 2 ⊕ Fin m,
        min (twoByTwoTopBlockMatrix a p u v ((1 - p) • B) z xy.1)
          (twoByTwoTopBlockMatrix a p u v ((1 - p) • B) z xy.2))
    (Finset.mem_univ (Sum.inr uv.1, Sum.inr uv.2)))
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, twoByTwoTopBlockMatrix,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, ↓reduceIte, one_ne_zero, min_self, add_zero, ← mul_min_of_nonneg _ _ hq,
    ← Finset.mul_sum]
  ring_nf; exact le_rfl

private lemma charpoly_vecMulVec_one {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℂ} (hv : ∑ i, v i = 1) :
    (Matrix.vecMulVec v (1 : Fin n → ℂ)).charpoly = (X - 1) * X ^ (n - 1) := by
  set M : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec v (1 : Fin n → ℂ)
  let j₀ : Fin n := ⟨0, by omega⟩
  let P0 : Matrix (Fin n) (Fin n) ℂ[X] := scalar (Fin n) X - M.map C
  let P1 : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j ↦ if j = j₀ then P0 i j₀ else P0 i j - P0 i j₀
  have hP1_det : P1.det = P0.det := by
    let step (k : ℕ) : Matrix (Fin n) (Fin n) ℂ[X] :=
      Matrix.of fun i j ↦ if j = j₀ ∨ k ≤ j.1 then P0 i j else P0 i j - P0 i j₀
    have hstep0 : step 0 = P0 := by
      refine Matrix.ext fun i j ↦ ?_; by_cases hj : j = j₀
      · subst hj; simp [step]
      · simp [step, hj]
    have hstepn : step n = P1 := by
      refine Matrix.ext fun i j ↦ ?_; by_cases hj : j = j₀
      · subst hj; simp [step, P1]
      · simp [step, P1, hj, not_le.mpr j.2]
    have hstep_succ (k : ℕ) (hk : k < n) : (step (k + 1)).det = (step k).det := by
      let jk : Fin n := ⟨k, hk⟩
      by_cases hjk0 : jk = j₀
      · congr 1; refine Matrix.ext fun i j ↦ ?_
        have hk0 : k = 0 := congrArg Fin.val hjk0
        subst hk0
        by_cases hj : j = j₀
        · subst hj; simp [step]
        · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hj (Fin.ext h))
          simp [step, hj, hj1]
      · have heq : step (k + 1) = (step k).updateCol jk
            (fun i ↦ step k i jk + (-1 : ℂ[X]) • step k i j₀) := by
          refine Matrix.ext fun i j ↦ ?_
          by_cases hj : j = jk
          · subst hj; simp [step, hjk0, jk, sub_eq_add_neg]
          · simp only [step, Matrix.of_apply, Matrix.updateCol_apply, hj, ↓reduceIte]
            by_cases hj0 : j = j₀
            · simp [hj0]
            · have hjk_val : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
              have hiff : k + 1 ≤ j.1 ↔ k ≤ j.1 := by omega
              simp [hj0, hiff]
        rw [heq, Matrix.det_updateCol_add_smul_self _ hjk0]
    have hall : ∀ k ≤ n, (step k).det = P0.det := by
      intro k hk; induction k with
      | zero => rw [hstep0]
      | succ k ih => rw [hstep_succ k (by omega), ih (by omega)]
    rw [← hstepn, hall n le_rfl]
  let P2 : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j ↦ if i = j₀ then ∑ l : Fin n, P1 l j else P1 i j
  have hP2_det : P2.det = P1.det := by
    let rstep (k : ℕ) : Matrix (Fin n) (Fin n) ℂ[X] :=
      Matrix.of fun i j ↦
        if i = j₀ then P1 j₀ j +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ j₀ ∧ l.1 < k), P1 l j
        else P1 i j
    have hrstep0 : rstep 0 = P1 := by
      refine Matrix.ext fun i j ↦ ?_; by_cases hi : i = j₀ <;> simp [rstep, hi]
    have hrstepn : rstep n = P2 := by
      refine Matrix.ext fun i j ↦ ?_; by_cases hi : i = j₀
      · subst hi
        simp only [rstep, P2, Matrix.of_apply, ↓reduceIte]
        have hfilt : Finset.univ.filter (fun l : Fin n ↦ l ≠ j₀ ∧ l.1 < n) =
            Finset.univ.erase j₀ := by ext l; simp
        rw [hfilt, Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ P1 l j) (Finset.mem_univ j₀)]
      · simp [rstep, P2, hi]
    have hrstep_succ (k : ℕ) (hk : k < n) : (rstep (k + 1)).det = (rstep k).det := by
      let ik : Fin n := ⟨k, hk⟩
      by_cases hik0 : ik = j₀
      · congr 1; refine Matrix.ext fun i j ↦ ?_
        have hk0 : k = 0 := congrArg Fin.val hik0
        subst hk0
        by_cases hi : i = j₀
        · subst hi
          simp only [rstep, Matrix.of_apply, ↓reduceIte]
          congr 2; ext l; simp [j₀, Fin.ext_iff]
        · simp [rstep, hi]
      · have heq : rstep (k + 1) = (rstep k).updateRow j₀
            (rstep k j₀ + (1 : ℂ[X]) • rstep k ik) := by
          refine Matrix.ext fun i j ↦ ?_
          by_cases hi : i = j₀
          · subst hi
            simp only [rstep, Matrix.of_apply, Matrix.updateRow_apply, ↓reduceIte, hik0,
              Pi.add_apply, one_smul]
            have hsplit : Finset.univ.filter (fun l : Fin n ↦ l ≠ j₀ ∧ l.1 < k + 1) =
                insert ik (Finset.univ.filter (fun l : Fin n ↦ l ≠ j₀ ∧ l.1 < k)) := by
              have hik_val : ik.1 = k := rfl
              have hj₀_val : j₀.1 = 0 := rfl
              ext l
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            have hnotmem : ik ∉ Finset.univ.filter (fun l : Fin n ↦ l ≠ j₀ ∧ l.1 < k) := by
              simp [ik]
            rw [hsplit, Finset.sum_insert hnotmem]; ring
          · simp [rstep, hi]
        rw [heq, Matrix.det_updateRow_add_smul_self _ (Ne.symm hik0)]
    have hrall : ∀ k ≤ n, (rstep k).det = P1.det := by
      intro k hk; induction k with
      | zero => rw [hrstep0]
      | succ k ih => rw [hrstep_succ k (by omega), ih (by omega)]
    rw [← hrstepn, hrall n le_rfl]
  have hP2_tri : P2.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    have hj_ne : j ≠ j₀ := fun h ↦ by simp [h, j₀] at hlt
    have hi_ne : i ≠ j := Fin.ne_of_lt hlt
    by_cases hi0 : i = j₀
    · subst hi0
      simp only [P2, Matrix.of_apply, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ P1 l j) (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) (fun l : Fin n ↦ P1 l j)
          (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)]
      have hrest : ∑ l ∈ (Finset.univ.erase j₀).erase j, P1 l j = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hlj0 : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [P1, hj_ne, hlj, hlj0, P0, M, scalar_apply]
      rw [hrest, add_zero]
      simp [P1, hj_ne, hj_ne.symm, P0, M, scalar_apply]
    · simp [P2, hi0, P1, hj_ne, hi_ne, P0, M, scalar_apply]
  have hprod : ∏ i : Fin n, P2 i i = (X - 1) * X ^ (n - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    have hj₀_diag : P2 j₀ j₀ = X - 1 := by
      simp only [P2, Matrix.of_apply, ↓reduceIte, P1, P0, Matrix.sub_apply, Matrix.map_apply,
        M, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, scalar_apply, Matrix.diagonal_apply]
      rw [← Finset.add_sum_erase Finset.univ
        (fun x : Fin n ↦ (if x = j₀ then X else 0) - C (v x)) (Finset.mem_univ j₀)]
      have hzero : ∑ x ∈ Finset.univ.erase j₀, (if x = j₀ then (X : ℂ[X]) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hx).1 h)
      simp only [↓reduceIte, Finset.sum_sub_distrib, hzero, zero_sub]
      have hsum_v : ∑ l : Fin n, C (v l) = 1 := by rw [← map_sum, hv, map_one]
      calc X - C (v j₀) + -∑ x ∈ Finset.univ.erase j₀, C (v x)
          = X - (C (v j₀) + ∑ x ∈ Finset.univ.erase j₀, C (v x)) := by ring
        _ = X - ∑ l : Fin n, C (v l) := by
            rw [Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ C (v l)) (Finset.mem_univ j₀)]
        _ = X - 1 := by rw [hsum_v]
    have hother_diag (i : Fin n) (hi : i ∈ Finset.univ.erase j₀) : P2 i i = X := by
      have hi0 : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      simp [P2, hi0, P1, P0, scalar_apply, M]
    rw [hj₀_diag, Finset.prod_congr rfl hother_diag, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hdet2 : P2.det = ∏ i : Fin n, P2 i i := Matrix.det_of_isLowerTriangular P2 hP2_tri
  change P0.det = (X - 1) * X ^ (n - 1)
  rw [← hP1_det, ← hP2_det, hdet2, hprod]

end SharedHelpers

/-! ### 2. Example 5.1 (`elsarticle-template-num.tex`, lines 696–765) -/

section Example51

/-- The `(2 + n) × (2 + n)` block matrix `A` from Example 5.1 (`arXiv:2308.00063`, Section 5.3). -/
noncomputable def example51Matrix (a : ℝ) (n : ℕ) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  twoByTwoTopBlockMatrix a 1
    (fun _ ↦ (1 - 2 * a) / (n : ℝ))
    (fun i ↦ if i.1 = 0 then 1 - 2 * a else 0)
    0

/-- The reduced `n × n` positive rank-1 stochastic matrix `R(A)` from Example 5.1. -/
noncomputable def example51Reduced (a : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then (1 - a) / (n : ℝ) + a else (1 - a) / (n : ℝ)

/-- `example51Matrix a n` is column-stochastic for `a ∈ (0, 1/2)` and `n ≥ 1`. -/
theorem example51Matrix_mem_colStochastic {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    example51Matrix a n ∈ Matrix.colStochastic ℝ (Fin 2 ⊕ Fin n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  refine twoByTwoTopBlockMatrix_mem_colStochastic ha zero_le_one
    (fun _ ↦ div_nonneg h12a.le hn_pos.le)
    (fun i ↦ by split_ifs <;> [exact h12a.le; exact le_rfl]) ?_ ?_
    (fun _ _ ↦ le_rfl) (fun _ ↦ by simp)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  · simpa using sum_ite_val_zero hn (fun _ : Fin n ↦ 1 - 2 * a)

/-- In Example 5.1, `dobrushinCoeff (example51Matrix a n)ᵀ = 1 - a`. -/
theorem dobrushinCoeff_example51Matrix_transpose {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    Matrix.dobrushinCoeff (example51Matrix a n)ᵀ = 1 - a := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  have hcol := example51Matrix_mem_colStochastic ha hn
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [dobrushinCoeff_transpose_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
    rcases xy with ⟨x, y⟩
    have hdiag (z : Fin 2 ⊕ Fin n) :
        1 - ∑ w : Fin 2 ⊕ Fin n, min (example51Matrix a n w z) (example51Matrix a n w z) = 0 := by
      simp [min_self, Matrix.sum_col_of_mem_colStochastic hcol z]
    have hcross (x : Fin 2) (y : Fin n) :
        1 - ∑ z : Fin 2 ⊕ Fin n,
          min (example51Matrix a n z (Sum.inl x)) (example51Matrix a n z (Sum.inr y)) ≤ 1 - a := by
      fin_cases x
      · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example51Matrix, twoByTwoTopBlockMatrix,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Fin.zero_eta,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, ↓reduceIte, one_ne_zero]
        have hm0 : min a 1 = a := min_eq_left (by linarith [ha.2])
        have hm1 : min a 0 = 0 := min_eq_right ha.1.le
        have hs0 : ∑ i : Fin n, min ((1 - 2 * a) / (n : ℝ)) (0 : ℝ) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ min_eq_right (div_nonneg h12a.le hn_pos.le)
        linarith
      · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example51Matrix, twoByTwoTopBlockMatrix,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, ↓reduceIte, one_ne_zero]
        have hm0 : min a 1 = a := min_eq_left (by linarith [ha.2])
        have hm1 : min a 0 = 0 := min_eq_right ha.1.le
        have hs0 : ∑ i : Fin n, min (if i.1 = 0 then 1 - 2 * a else 0) (0 : ℝ) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ min_eq_right (by split_ifs <;> linarith)
        linarith
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y
      · rw [hdiag]; linarith [ha.2]
      · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example51Matrix, twoByTwoTopBlockMatrix,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
          one_ne_zero, min_self]
        have hsum : ∑ i : Fin n,
            min ((1 - 2 * a) / (n : ℝ)) (if i.1 = 0 then 1 - 2 * a else (0 : ℝ)) =
            (1 - 2 * a) / (n : ℝ) := by
          have hmin (i : Fin n) :
              min ((1 - 2 * a) / (n : ℝ)) (if i.1 = 0 then 1 - 2 * a else (0 : ℝ)) =
              if i.1 = 0 then (1 - 2 * a) / (n : ℝ) else 0 := by
            split_ifs
            · exact min_eq_left (div_le_self h12a.le (Nat.one_le_cast.mpr hn))
            · exact min_eq_right (div_nonneg h12a.le hn_pos.le)
          simp_rw [hmin]; exact sum_ite_val_zero hn _
        rw [hsum]; linarith [ha.1, div_pos h12a hn_pos]
      · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example51Matrix, twoByTwoTopBlockMatrix,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
          one_ne_zero, min_self]
        have hsum : ∑ i : Fin n,
            min (if i.1 = 0 then 1 - 2 * a else (0 : ℝ)) ((1 - 2 * a) / (n : ℝ)) =
            (1 - 2 * a) / (n : ℝ) := by
          have hmin (i : Fin n) :
              min (if i.1 = 0 then 1 - 2 * a else (0 : ℝ)) ((1 - 2 * a) / (n : ℝ)) =
              if i.1 = 0 then (1 - 2 * a) / (n : ℝ) else 0 := by
            split_ifs
            · exact min_eq_right (div_le_self h12a.le (Nat.one_le_cast.mpr hn))
            · exact min_eq_left (div_nonneg h12a.le hn_pos.le)
          simp_rw [hmin]; exact sum_ite_val_zero hn _
        rw [hsum]; linarith [ha.1, div_pos h12a hn_pos]
      · rw [hdiag]; linarith [ha.2]
    · exact hcross x y
    · simp_rw [min_comm (example51Matrix a n _ (Sum.inr x))]; exact hcross y x
    · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example51Matrix, twoByTwoTopBlockMatrix,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
        min_self, ↓reduceIte, one_ne_zero, Finset.sum_const_zero, add_zero]
      linarith [ha.2]
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun uv : (Fin 2 ⊕ Fin n) × (Fin 2 ⊕ Fin n) ↦
        1 - ∑ z : Fin 2 ⊕ Fin n, min (example51Matrix a n z uv.1) (example51Matrix a n z uv.2))
      (Finset.mem_univ (Sum.inl 0, Sum.inr i₀)))
    simp [example51Matrix, twoByTwoTopBlockMatrix, Fintype.sum_sum_type, Fin.sum_univ_two,
      min_eq_left (show a ≤ 1 by linarith [ha.2]),
      min_eq_right (div_nonneg h12a.le hn_pos.le), min_eq_right ha.1.le]

/-- Reducing `example51Matrix a n` over `S = inrSet 2 n` at `ζ = 1` yields
`example51Reduced a n`. -/
theorem isospectralReductionEval_example51Matrix {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) [DecidablePred (· ∈ inrSet 2 n)] :
    ((example51Matrix a n).isospectralReductionEval (inrSet 2 n) 1).reindex
        (inrSetEquiv 2 n).symm (inrSetEquiv 2 n).symm =
      example51Reduced a n := by
  have h12a_ne : 1 - a * 2 ≠ 0 := by linarith [ha.2]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [example51Matrix, isospectralReductionEval_twoByTwoTopBlockMatrix ha]
  ext i j
  simp only [zero_add, one_smul, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
    example51Reduced, Matrix.of_apply]
  by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte] <;> field_simp [h12a_ne, hn_ne]; ring

/-- `example51Reduced a n` is strictly positive, column-stochastic, has `dobrushinCoeff = 0`, and
has complex characteristic polynomial `(X - 1) * X ^ (n - 1)`. -/
theorem example51Reduced_properties {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) [Nonempty (Fin n)] :
    (∀ i j : Fin n, 0 < example51Reduced a n i j) ∧
      example51Reduced a n ∈ Matrix.colStochastic ℝ (Fin n) ∧
      Matrix.dobrushinCoeff (example51Reduced a n)ᵀ = 0 ∧
      ((example51Reduced a n).map Complex.ofReal).charpoly = (X - 1) * X ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1a : 0 < 1 - a := by linarith [ha.2]
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpos : ∀ i j : Fin n, 0 < example51Reduced a n i j := fun i j ↦ by
    simp only [example51Reduced, Matrix.of_apply]
    split_ifs
    · exact add_pos (div_pos h1a hn_pos) ha.1
    · exact div_pos h1a hn_pos
  have hsum_col (j : Fin n) : ∑ i : Fin n, example51Reduced a n i j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∑ x ∈ Finset.univ.erase i₀, example51Reduced a n x j =
        ((n - 1 : ℕ) : ℝ) * ((1 - a) / (n : ℝ)) := by
      have hconst : ∀ x ∈ Finset.univ.erase i₀, example51Reduced a n x j = (1 - a) / (n : ℝ) := by
        intro x hx
        have hne : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
        simp [example51Reduced, hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [herase, Nat.cast_sub hn]
    simp only [example51Reduced, Matrix.of_apply, i₀, ↓reduceIte]
    field_simp [hn_ne]; ring
  have hcol : example51Reduced a n ∈ Matrix.colStochastic ℝ (Fin n) :=
    (Matrix.mem_colStochastic_iff_sum).mpr ⟨fun i j ↦ (hpos i j).le, hsum_col⟩
  have hdob : Matrix.dobrushinCoeff (example51Reduced a n)ᵀ = 0 := by
    rw [dobrushinCoeff_transpose_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun xy _ ↦ ?_) ?_
    · have hid (z : Fin n) : example51Reduced a n z xy.1 = example51Reduced a n z xy.2 := rfl
      simp_rw [hid, min_self, hsum_col, sub_self, le_rfl]
    · refine le_trans ?_ (Finset.le_sup'
        (f := fun uv : Fin n × Fin n ↦
          1 - ∑ z : Fin n, min (example51Reduced a n z uv.1) (example51Reduced a n z uv.2))
        (Finset.mem_univ (i₀, i₀)))
      simp [min_self, hsum_col]
  have hvec : (example51Reduced a n).map Complex.ofReal =
      Matrix.vecMulVec (fun i : Fin n ↦ Complex.ofReal (example51Reduced a n i i₀)) 1 := by
    ext i j; simp [example51Reduced, Matrix.vecMulVec_apply]
  have hv_sum : ∑ i : Fin n, Complex.ofReal (example51Reduced a n i i₀) = 1 := by
    rw [← Complex.ofReal_sum, hsum_col i₀, Complex.ofReal_one]
  refine ⟨hpos, hcol, hdob, ?_⟩
  rw [hvec, charpoly_vecMulVec_one hn hv_sum]

/-- Explicit `3 × 3` characteristic polynomial in Example 5.1 (`n = 1`). -/
theorem charpoly_example51Matrix_one (a : ℝ) :
    (example51Matrix a 1).charpoly = (X - 1) * X * (X - C (2 * a - 1)) := by
  let e : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inl 1 | ⟨2, _⟩ => Sum.inr 0
      invFun := fun x ↦ match x with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i <;> rfl
        · fin_cases j; rfl }
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![a, a, 1], ![a, a, 0], ![1 - 2 * a, 1 - 2 * a, 0]]
  have hM₃ : (example51Matrix a 1).reindex e.symm e.symm = M₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M₃, example51Matrix, twoByTwoTopBlockMatrix, e]
  rw [← Matrix.charpoly_reindex e.symm (example51Matrix a 1), hM₃, Matrix.charpoly,
    Matrix.det_fin_three]
  simp [M₃]
  simp only [← C_1, ← C_mul, C_ofNat]
  norm_num; ring

/-- Explicit `4 × 4` characteristic polynomial in Example 5.1 (`n = 2`). -/
theorem charpoly_example51Matrix_two (a : ℝ) :
    (example51Matrix a 2).charpoly = (X - 1) * X ^ 2 * (X - C (2 * a - 1)) := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inl 1
        | ⟨2, _⟩ => Sum.inr 0 | ⟨3, _⟩ => Sum.inr 1
      invFun := fun x ↦ match x with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl }
  let M₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![a, a, 1, 1], ![a, a, 0, 0],
      ![(1 - 2 * a) / 2, 1 - 2 * a, 0, 0], ![(1 - 2 * a) / 2, 0, 0, 0]]
  have hM₄ : (example51Matrix a 2).reindex e.symm e.symm = M₄ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M₄, example51Matrix, twoByTwoTopBlockMatrix, e]
  have htwo : C (1 / 2 : ℝ) * 2 = 1 := by rw [← C_ofNat, ← Polynomial.C_mul]; norm_num
  have hhalf : (1 - 2 * a) / 2 = 1 / 2 - a := by ring
  rw [← Matrix.charpoly_reindex e.symm (example51Matrix a 2), hM₄, Matrix.charpoly,
    Matrix.det_succ_row_zero]
  have htmp :
      (X - C a) * ((X - C a) * X * X) + -(C a * (C a * X * X)) +
          ((X - C a) * (C a - C (1 / 2)) * X + C a * (2 * C a - 1) * X) +
        -((-1) ^ 3 * ((X - C a) * X * (C a - C (1 / 2)))) =
      (X - 1) * X ^ 2 * (X - (2 * C a - 1)) := by
    calc _ = -(X * C a) + X * C a * (C (1 / 2) - C a) * 2 + X * C a ^ 2 * 2 -
            X ^ 2 * (C (1 / 2) - C a) * 2 - X ^ 3 * C a * 2 + X ^ 4 := by ring
      _ = -(X * C a) + X * C a * (C (1 / 2) * 2) - X * C a ^ 2 * 2 + X * C a ^ 2 * 2 -
            X ^ 2 * (C (1 / 2) * 2) + X ^ 2 * C a * 2 - X ^ 3 * C a * 2 + X ^ 4 := by ring
      _ = -X ^ 2 + X ^ 2 * C a * 2 - X ^ 3 * C a * 2 + X ^ 4 := by rw [htwo]; ring
      _ = (X - 1) * X ^ 2 * (X - (2 * C a - 1)) := by ring
  simpa [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three, M₄, hhalf, Polynomial.C_sub,
    C_ofNat] using htmp

end Example51

/-! ### 3. Example 5.2 (`elsarticle-template-num.tex`, lines 769–797) -/
section Example52

/-- The `(2 + m) × (2 + m)` block matrix `A` from Example 5.2 (`arXiv:2308.00063`, Section 5.3). -/
noncomputable def example52Matrix (a p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  twoByTwoTopBlockMatrix a p
    (fun _ ↦ (1 - 2 * a) / (m : ℝ))
    (fun i ↦ if i.1 = 0 then 1 - 2 * a else 0)
    ((1 - p) • B)

/-- The reduced `m × m` positive stochastic matrix `q B + p R₀` from Example 5.2. -/
noncomputable def example52Reduced (a p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - p) • B + p • example51Reduced a m

/-- `example52Matrix a p B` is column-stochastic for `a ∈ (0, 1/2)`, `p ∈ (0, 1)`, `m ≥ 1`, and
`B ∈ Matrix.colStochastic ℝ (Fin m)`. -/
theorem example52Matrix_mem_colStochastic {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) :
    example52Matrix a p B ∈ Matrix.colStochastic ℝ (Fin 2 ⊕ Fin m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  refine twoByTwoTopBlockMatrix_mem_colStochastic ha hp.1.le
    (fun _ ↦ div_nonneg h12a.le hm_pos.le)
    (fun i ↦ by split_ifs <;> [exact h12a.le; exact le_rfl]) ?_ ?_
    (fun _ _ ↦ mul_nonneg hq.le (Matrix.nonneg_of_mem_colStochastic hB))
    (fun j ↦ by
      simp [← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hB j])
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  · simpa using sum_ite_val_zero hm (fun _ : Fin m ↦ 1 - 2 * a)

/-- Dobrushin lower bound in Example 5.2:
`τ(A) ≥ max ((1 - p) * τ(B)) ((1 - 1 / m) * (1 - 2 * a))`. -/
theorem dobrushinCoeff_example52Matrix_transpose_ge {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin m)]
    {B : Matrix (Fin m) (Fin m) ℝ} (_hB : B ∈ Matrix.colStochastic ℝ (Fin m)) :
    max ((1 - p) * Matrix.dobrushinCoeff Bᵀ) ((1 - 1 / (m : ℝ)) * (1 - 2 * a)) ≤
      Matrix.dobrushinCoeff (example52Matrix a p B)ᵀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  refine max_le (dobrushinCoeff_twoByTwoTopBlockMatrix_ge_scaled hp _ _ B) ?_
  rw [dobrushinCoeff_transpose_eq_sup']
  refine le_trans ?_ (Finset.le_sup'
    (f := fun xy : (Fin 2 ⊕ Fin m) × (Fin 2 ⊕ Fin m) ↦
      1 - ∑ z : Fin 2 ⊕ Fin m,
        min (example52Matrix a p B z xy.1) (example52Matrix a p B z xy.2))
    (Finset.mem_univ (Sum.inl 0, Sum.inl 1)))
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example52Matrix, twoByTwoTopBlockMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, min_self]
  have hsum : ∑ i : Fin m,
      min ((1 - 2 * a) / (m : ℝ)) (if i.1 = 0 then 1 - 2 * a else (0 : ℝ)) =
      (1 - 2 * a) / (m : ℝ) := by
    have hmin (i : Fin m) :
        min ((1 - 2 * a) / (m : ℝ)) (if i.1 = 0 then 1 - 2 * a else (0 : ℝ)) =
        if i.1 = 0 then (1 - 2 * a) / (m : ℝ) else 0 := by
      split_ifs
      · exact min_eq_left (div_le_self h12a.le (Nat.one_le_cast.mpr hm))
      · exact min_eq_right (div_nonneg h12a.le hm_pos.le)
    simp_rw [hmin]; exact sum_ite_val_zero hm _
  rw [hsum]
  have hring : (1 - 1 / (m : ℝ)) * (1 - 2 * a) = 1 - (a + a + (1 - 2 * a) / (m : ℝ)) := by
    field_simp [hm_ne]; ring
  exact hring.le

/-- Reducing `example52Matrix a p B` over `S = inrSet 2 m` at `ζ = 1` yields
`example52Reduced a p B`. -/
theorem isospectralReductionEval_example52Matrix {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} (hm : 1 ≤ m) (B : Matrix (Fin m) (Fin m) ℝ) [DecidablePred (· ∈ inrSet 2 m)] :
    ((example52Matrix a p B).isospectralReductionEval (inrSet 2 m) 1).reindex
        (inrSetEquiv 2 m).symm (inrSetEquiv 2 m).symm =
      example52Reduced a p B := by
  have h12a_ne : 1 - a * 2 ≠ 0 := by linarith [ha.2]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [example52Matrix, isospectralReductionEval_twoByTwoTopBlockMatrix ha]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.one_apply, mul_one, example52Reduced, example51Reduced, Matrix.of_apply]
  by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte] <;> field_simp [h12a_ne, hm_ne]; ring

/-- `example52Reduced a p B` is strictly positive, column-stochastic, and satisfies
`dobrushinCoeff Rᵀ = (1 - p) * dobrushinCoeff Bᵀ ≤ dobrushinCoeff Aᵀ`. -/
theorem example52Reduced_properties {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin m)]
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) :
    (∀ i j : Fin m, 0 < example52Reduced a p B i j) ∧
      example52Reduced a p B ∈ Matrix.colStochastic ℝ (Fin m) ∧
      Matrix.dobrushinCoeff (example52Reduced a p B)ᵀ = (1 - p) * Matrix.dobrushinCoeff Bᵀ ∧
      Matrix.dobrushinCoeff (example52Reduced a p B)ᵀ ≤
        Matrix.dobrushinCoeff (example52Matrix a p B)ᵀ := by
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  obtain ⟨hR0_pos, hR0_col, _, _⟩ := example51Reduced_properties ha hm
  have hpos : ∀ i j : Fin m, 0 < example52Reduced a p B i j := fun i j ↦ by
    simp only [example52Reduced, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hq.le (Matrix.nonneg_of_mem_colStochastic hB))
      (mul_pos hp.1 (hR0_pos i j))
  have hcol : example52Reduced a p B ∈ Matrix.colStochastic ℝ (Fin m) :=
    Matrix.convex_colStochastic hB hR0_col hq.le hp.1.le (sub_add_cancel 1 p)
  have hR0_vec : example51Reduced a m =
      Matrix.vecMulVec (fun i : Fin m ↦ example51Reduced a m i ⟨0, by omega⟩) 1 := by
    ext i j; simp [example51Reduced, Matrix.vecMulVec_apply]
  have hdob : Matrix.dobrushinCoeff (example52Reduced a p B)ᵀ =
      (1 - p) * Matrix.dobrushinCoeff Bᵀ := by
    rw [example52Reduced, hR0_vec]
    exact dobrushinCoeff_transpose_smul_add_vecMulVec_one hq.le hp.1.le (sub_add_cancel 1 p)
      (Matrix.sum_col_of_mem_colStochastic hR0_col ⟨0, by omega⟩)
  refine ⟨hpos, hcol, hdob, ?_⟩
  rw [hdob]
  exact (le_max_left _ _).trans (dobrushinCoeff_example52Matrix_transpose_ge ha hp hm hB)

end Example52

/-! ### 4. Example 5.3 and Remarks 5.3–5.4 (`elsarticle-template-num.tex`, lines 799–858) -/

section Example53

/-- The `i`-th row average `L_i = (1 / m) * ∑ j, B i j` of an `m × m` real matrix `B`. -/
noncomputable def rowAverageVec {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, B i j

@[simp, grind =]
theorem rowAverageVec_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    rowAverageVec B i = (1 / (m : ℝ)) * ∑ j : Fin m, B i j := rfl

theorem sum_rowAverageVec_eq_one {m : ℕ} (hm : 1 ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) :
    ∑ i : Fin m, rowAverageVec B i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  simp only [rowAverageVec_apply, ← Finset.mul_sum]
  have hcomm : (∑ i : Fin m, ∑ j : Fin m, B i j) = (∑ j : Fin m, ∑ i : Fin m, B i j) :=
    Finset.sum_comm
  rw [hcomm]
  simp_rw [Matrix.sum_col_of_mem_colStochastic hB]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

/-- The `(2 + m) × (2 + m)` block matrix `A` from Example 5.3 (`arXiv:2308.00063`, Section 5.3). -/
noncomputable def example53Matrix (a p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℝ :=
  twoByTwoTopBlockMatrix a p
    (fun i ↦ ((1 - 2 * a) / (1 - a)) * (rowAverageVec B i - a / (m : ℝ)))
    (fun _ ↦ (1 - 2 * a) / (m : ℝ))
    ((1 - p) • B)

/-- The reduced `m × m` positive stochastic matrix `q B + p L` from Example 5.3. -/
noncomputable def example53Reduced (p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - p) • B + p • Matrix.vecMulVec (rowAverageVec B) 1

/-- `example53Matrix a p B` is column-stochastic when `a ∈ (0, 1/2)`, `p ∈ (0, 1)`, `m ≥ 1`,
`B ∈ Matrix.colStochastic ℝ (Fin m)`, and `∀ k, a / m < rowAverageVec B k`. -/
theorem example53Matrix_mem_colStochastic {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) (hL : ∀ k : Fin m, a / (m : ℝ) < rowAverageVec B k) :
    example53Matrix a p B ∈ Matrix.colStochastic ℝ (Fin 2 ⊕ Fin m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1a_ne : 1 - a ≠ 0 := h1a.ne'
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  refine twoByTwoTopBlockMatrix_mem_colStochastic ha hp.1.le
    (fun i ↦ mul_nonneg (div_nonneg h12a.le h1a.le) (sub_nonneg.mpr (hL i).le))
    (fun _ ↦ div_nonneg h12a.le hm_pos.le) ?_ ?_
    (fun _ _ ↦ mul_nonneg hq.le (Matrix.nonneg_of_mem_colStochastic hB))
    (fun j ↦ by simp [← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hB j])
  · simp only [← Finset.mul_sum, Finset.sum_sub_distrib, sum_rowAverageVec_eq_one hm hB,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [h1a_ne, hm_ne]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]

/-- Dobrushin lower bound in Example 5.3:
`τ(A) ≥ max ((1 - p) * τ(B)) (((1 - 2 * a) / (2 * (1 - a))) * ∑ i, |L_i - 1 / m|)`. -/
theorem dobrushinCoeff_example53Matrix_transpose_ge {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin m)]
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) :
    max ((1 - p) * Matrix.dobrushinCoeff Bᵀ)
        (((1 - 2 * a) / (2 * (1 - a))) * ∑ i : Fin m, |rowAverageVec B i - 1 / (m : ℝ)|) ≤
      Matrix.dobrushinCoeff (example53Matrix a p B)ᵀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1a_ne : 1 - a ≠ 0 := h1a.ne'
  refine max_le (dobrushinCoeff_twoByTwoTopBlockMatrix_ge_scaled hp _ _ B) ?_
  rw [dobrushinCoeff_transpose_eq_sup']
  refine le_trans ?_ (Finset.le_sup'
    (f := fun xy : (Fin 2 ⊕ Fin m) × (Fin 2 ⊕ Fin m) ↦
      1 - ∑ z : Fin 2 ⊕ Fin m,
        min (example53Matrix a p B z xy.1) (example53Matrix a p B z xy.2))
    (Finset.mem_univ (Sum.inl 0, Sum.inl 1)))
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, example53Matrix, twoByTwoTopBlockMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, min_self]
  have hmin_eq (i : Fin m) :
      min (((1 - 2 * a) / (1 - a)) * (rowAverageVec B i - a / (m : ℝ)))
        ((1 - 2 * a) / (m : ℝ)) =
      (((1 - 2 * a) / (1 - a)) * (rowAverageVec B i - a / (m : ℝ)) +
        (1 - 2 * a) / (m : ℝ) -
        ((1 - 2 * a) / (1 - a)) * |rowAverageVec B i - 1 / (m : ℝ)|) / 2 := by
    rw [min_def]
    have hdiff : ((1 - 2 * a) / (1 - a)) * (rowAverageVec B i - a / (m : ℝ)) -
        (1 - 2 * a) / (m : ℝ) =
        ((1 - 2 * a) / (1 - a)) * (rowAverageVec B i - 1 / (m : ℝ)) := by
      field_simp [h1a_ne, hm_ne]; ring
    have hratio_pos : 0 < (1 - 2 * a) / (1 - a) := div_pos h12a h1a
    split_ifs with hle
    · rw [abs_of_nonpos (nonpos_of_mul_nonpos_right (by linarith [hdiff]) hratio_pos)]
      field_simp [h1a_ne, hm_ne]; ring
    · have hgt' : 0 < rowAverageVec B i - 1 / (m : ℝ) := by
        have hnot : ¬(((1 - 2 * a) / (1 - a)) * (rowAverageVec B i - 1 / (m : ℝ)) ≤ 0) := by
          linarith [hdiff]
        exact lt_of_not_ge fun hle0 ↦ hnot (mul_nonpos_of_nonneg_of_nonpos hratio_pos.le hle0)
      rw [abs_of_pos hgt']
      field_simp [h1a_ne, hm_ne]; ring
  simp_rw [hmin_eq, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, sum_rowAverageVec_eq_one hm hB,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfinal : ((1 - 2 * a) / (2 * (1 - a))) * ∑ i : Fin m, |rowAverageVec B i - 1 / (m : ℝ)| =
      1 - (a + a + (((1 - 2 * a) / (1 - a)) * (1 - (m : ℝ) * (a / (m : ℝ))) +
        (m : ℝ) * ((1 - 2 * a) / (m : ℝ)) -
        ((1 - 2 * a) / (1 - a)) * ∑ i : Fin m, |rowAverageVec B i - 1 / (m : ℝ)|) / 2) := by
    field_simp [h1a_ne, hm_ne]
    have hsum_abs :
        (∑ x : Fin m, |(rowAverageVec B x * (m : ℝ) - 1) / (m : ℝ)|) =
        ∑ x : Fin m, |((m : ℝ) * rowAverageVec B x - 1) / (m : ℝ)| :=
      Finset.sum_congr rfl fun x _ ↦ by congr 2; ring
    rw [hsum_abs]; ring
  exact hfinal.le

/-- Reducing `example53Matrix a p B` over `S = inrSet 2 m` at `ζ = 1` yields `example53Reduced p B`.
-/
theorem isospectralReductionEval_example53Matrix {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} (hm : 1 ≤ m) (B : Matrix (Fin m) (Fin m) ℝ) [DecidablePred (· ∈ inrSet 2 m)] :
    ((example53Matrix a p B).isospectralReductionEval (inrSet 2 m) 1).reindex
        (inrSetEquiv 2 m).symm (inrSetEquiv 2 m).symm =
      example53Reduced p B := by
  have h12a_ne : 1 - a * 2 ≠ 0 := by linarith [ha.2]
  have h1a_ne : 1 - a ≠ 0 := by linarith [ha.2]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [example53Matrix, isospectralReductionEval_twoByTwoTopBlockMatrix ha]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.one_apply, mul_one, example53Reduced]
  field_simp [h12a_ne, h1a_ne, hm_ne]; ring

/-- Remark 5.3: the rank-1 matrix `L = vecMulVec (rowAverageVec B) 1` is column-stochastic,
fixes `rowAverageVec B` (`L *ᵥ L_vec = L_vec`), and annihilates `{x | ∑ i, x i = 0}`. -/
theorem remark53_rankOne_rowAverage_properties {m : ℕ} (hm : 1 ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) :
    let L : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec (rowAverageVec B) 1
    L ∈ Matrix.colStochastic ℝ (Fin m) ∧
      L *ᵥ rowAverageVec B = rowAverageVec B ∧
      ∀ x : Fin m → ℝ, ∑ i : Fin m, x i = 0 → L *ᵥ x = 0 := by
  dsimp only
  set L : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec (rowAverageVec B) 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_nn : ∀ i : Fin m, 0 ≤ rowAverageVec B i := fun i ↦
    mul_nonneg (one_div_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun j _ ↦ Matrix.nonneg_of_mem_colStochastic hB)
  have hL_sum : ∑ i : Fin m, rowAverageVec B i = 1 := sum_rowAverageVec_eq_one hm hB
  refine ⟨(Matrix.mem_colStochastic_iff_sum).mpr
    ⟨fun i _ ↦ by simpa [L, Matrix.vecMulVec_apply] using hL_nn i,
     fun j ↦ by simpa [L, Matrix.vecMulVec_apply] using hL_sum⟩, ?_, ?_⟩
  · ext i
    simp only [L, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
      ← Finset.mul_sum, hL_sum]
  · intro x hx
    ext i
    simp only [L, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
      ← Finset.mul_sum, hx, mul_zero, Pi.zero_apply]

/-- `example53Reduced p B` is strictly positive, column-stochastic, and satisfies
`dobrushinCoeff Rᵀ = (1 - p) * dobrushinCoeff Bᵀ ≤ dobrushinCoeff Aᵀ`. -/
theorem example53Reduced_properties {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin m)]
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B ∈ Matrix.colStochastic ℝ (Fin m))
    (hL : ∀ k : Fin m, a / (m : ℝ) < rowAverageVec B k) :
    (∀ i j : Fin m, 0 < example53Reduced p B i j) ∧
      example53Reduced p B ∈ Matrix.colStochastic ℝ (Fin m) ∧
      Matrix.dobrushinCoeff (example53Reduced p B)ᵀ = (1 - p) * Matrix.dobrushinCoeff Bᵀ ∧
      Matrix.dobrushinCoeff (example53Reduced p B)ᵀ ≤
        Matrix.dobrushinCoeff (example53Matrix a p B)ᵀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hL_pos : ∀ k : Fin m, 0 < rowAverageVec B k := fun k ↦
    lt_trans (div_pos ha.1 hm_pos) (hL k)
  obtain ⟨hL_col, _, _⟩ := remark53_rankOne_rowAverage_properties hm hB
  have hpos : ∀ i j : Fin m, 0 < example53Reduced p B i j := fun i j ↦ by
    simp only [example53Reduced, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, mul_one, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hq.le (Matrix.nonneg_of_mem_colStochastic hB))
      (mul_pos hp.1 (hL_pos i))
  have hcol : example53Reduced p B ∈ Matrix.colStochastic ℝ (Fin m) :=
    Matrix.convex_colStochastic hB hL_col hq.le hp.1.le (sub_add_cancel 1 p)
  have hdob : Matrix.dobrushinCoeff (example53Reduced p B)ᵀ =
      (1 - p) * Matrix.dobrushinCoeff Bᵀ :=
    dobrushinCoeff_transpose_smul_add_vecMulVec_one hq.le hp.1.le (sub_add_cancel 1 p)
      (sum_rowAverageVec_eq_one hm hB)
  refine ⟨hpos, hcol, hdob, ?_⟩
  rw [hdob]
  exact (le_max_left _ _).trans (dobrushinCoeff_example53Matrix_transpose_ge ha hp hm hB)

/-- Remark 5.4: when `∀ i, rowAverageVec B i = 1 / m`, `example53Reduced p B` is the Google matrix
`q B + (1 - q) Matrix.completeConsensus (Fin m)` with damping factor `q = 1 - p`. -/
theorem remark54_googleMatrix_eq (p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hL : ∀ i : Fin m, rowAverageVec B i = 1 / (m : ℝ)) :
    let q := 1 - p
    example53Reduced p B = q • B + (1 - q) • Matrix.completeConsensus (Fin m) := by
  dsimp only
  have h1q : 1 - (1 - p) = p := sub_sub_cancel 1 p
  rw [h1q, example53Reduced]
  congr 2
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, Matrix.completeConsensus_apply,
    Fintype.card_fin]
  rw [hL i, one_div]

end Example53

/-! ### 5. Example 5.4 (`elsarticle-template-num.tex`, lines 861–890) -/

section Example54

/-- The `(1 + m) × (1 + m)` block matrix `A` from Example 5.4 (`arXiv:2308.00063`, Section 5.3)
with singleton `Sᶜ`. -/
noncomputable def example54Matrix (a p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of ![![a]]) (Matrix.of fun _ _ ↦ p)
    (Matrix.of fun i _ ↦ rowAverageVec B i - a / (m : ℝ)) ((1 - p) • B)

/-- The reduced `m × m` positive stochastic matrix `q B + (p / (1 - a)) rankOne (L - a/m)`
from Example 5.4. -/
noncomputable def example54Reduced (a p : ℝ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - p) • B +
    (p / (1 - a)) • Matrix.vecMulVec (fun i : Fin m ↦ rowAverageVec B i - a / (m : ℝ)) 1

/-- `example54Matrix a p B` is column-stochastic when `a ∈ (0, 1/2)`, `p ∈ (0, 1)`, `m ≥ 1`,
`B ∈ Matrix.colStochastic ℝ (Fin m)`, and `∀ k, a / m < rowAverageVec B k`. -/
theorem example54Matrix_mem_colStochastic {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B ∈ Matrix.colStochastic ℝ (Fin m)) (hL : ∀ k : Fin m, a / (m : ℝ) < rowAverageVec B k) :
    example54Matrix a p B ∈ Matrix.colStochastic ℝ (Fin 1 ⊕ Fin m) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · fin_cases i; fin_cases j; simp [example54Matrix, ha.1.le]
    · fin_cases i; simp [example54Matrix, hp.1.le]
    · fin_cases j
      simp only [example54Matrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      exact sub_nonneg.mpr (hL i).le
    · simp only [example54Matrix, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hq.le (Matrix.nonneg_of_mem_colStochastic hB)
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_one]
    rcases j with j | j
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [example54Matrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Matrix.cons_val_zero, Finset.sum_sub_distrib,
        sum_rowAverageVec_eq_one hm hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hm_ne]; ring
    · simp only [example54Matrix, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        Matrix.sum_col_of_mem_colStochastic hB j, mul_one]
      ring

/-- Exact Dobrushin coefficient formula in Example 5.4 (`arXiv:2308.00063`, line 875). -/
theorem dobrushinCoeff_example54Matrix_transpose {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin m)]
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B ∈ Matrix.colStochastic ℝ (Fin m))
    (hL : ∀ k : Fin m, a / (m : ℝ) < rowAverageVec B k) :
    Matrix.dobrushinCoeff (example54Matrix a p B)ᵀ =
      max ((1 - p) * Matrix.dobrushinCoeff Bᵀ)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
          (1 / 2) * (|a - p| +
            ∑ i : Fin m, |(rowAverageVec B i - a / (m : ℝ)) - (1 - p) * B i j|)) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hq : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  have hcol := example54Matrix_mem_colStochastic ha hp hm hB hL
  have hcol0_j (j : Fin m) :
      1 - ∑ z : Fin 1 ⊕ Fin m,
        min (example54Matrix a p B z (Sum.inl 0)) (example54Matrix a p B z (Sum.inr j)) =
      (1 / 2) * (|a - p| +
        ∑ i : Fin m, |(rowAverageVec B i - a / (m : ℝ)) - (1 - p) * B i j|) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, example54Matrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul]
    have hsum0 : a + ∑ i : Fin m, (rowAverageVec B i - a / (m : ℝ)) = 1 := by
      rw [Finset.sum_sub_distrib, sum_rowAverageVec_eq_one hm hB, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]; ring
    have hsumj : p + ∑ i : Fin m, (1 - p) * B i j = 1 := by
      rw [← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hB j, mul_one]; ring
    have hmin_id (u v : ℝ) : (if u ≤ v then u else v) = (u + v - |u - v|) / 2 := by
      split_ifs with h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
    simp_rw [min_def, hmin_id, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  rw [dobrushinCoeff_transpose_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun xy _ ↦ ?_
    rcases xy with ⟨x, y⟩
    rcases x with x | x <;> rcases y with y | y
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      obtain rfl : y = 0 := Subsingleton.elim _ _
      have h0 : 1 - ∑ z : Fin 1 ⊕ Fin m,
          min (example54Matrix a p B z (Sum.inl 0)) (example54Matrix a p B z (Sum.inl 0)) = 0 := by
        simp [min_self, Matrix.sum_col_of_mem_colStochastic hcol (Sum.inl 0)]
      rw [h0]
      exact le_max_of_le_left (mul_nonneg hq (Matrix.dobrushinCoeff_nonneg
        (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hB)))
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      rw [hcol0_j y]
      exact le_max_of_le_right (Finset.le_sup'
        (f := fun j : Fin m ↦ (1 / 2) * (|a - p| +
          ∑ i : Fin m, |(rowAverageVec B i - a / (m : ℝ)) - (1 - p) * B i j|))
        (Finset.mem_univ y))
    · obtain rfl : y = 0 := Subsingleton.elim _ _
      simp_rw [min_comm (example54Matrix a p B _ (Sum.inr x))]
      rw [hcol0_j x]
      exact le_max_of_le_right (Finset.le_sup'
        (f := fun j : Fin m ↦ (1 / 2) * (|a - p| +
          ∑ i : Fin m, |(rowAverageVec B i - a / (m : ℝ)) - (1 - p) * B i j|))
        (Finset.mem_univ x))
    · rw [dobrushinCoeff_transpose_eq_sup']
      refine le_max_of_le_left ?_
      have hB_eq : 1 - ∑ z : Fin 1 ⊕ Fin m,
          min (example54Matrix a p B z (Sum.inr x)) (example54Matrix a p B z (Sum.inr y)) =
          (1 - p) * (1 - ∑ i : Fin m, min (B i x) (B i y)) := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, example54Matrix,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, min_self, ← mul_min_of_nonneg _ _ hq, ← Finset.mul_sum]; ring
      rw [hB_eq]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup'
        (f := fun uv : Fin m × Fin m ↦ 1 - ∑ i : Fin m, min (B i uv.1) (B i uv.2))
        (Finset.mem_univ (x, y))) hq
  · refine max_le ?_ ?_
    · rw [dobrushinCoeff_transpose_eq_sup']
      obtain ⟨uv, _, huv⟩ :=
        Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m × Fin m))
          (fun xy : Fin m × Fin m ↦ 1 - ∑ i : Fin m, min (B i xy.1) (B i xy.2))
      rw [huv]
      refine le_trans ?_ (Finset.le_sup'
        (f := fun xy : (Fin 1 ⊕ Fin m) × (Fin 1 ⊕ Fin m) ↦
          1 - ∑ z : Fin 1 ⊕ Fin m,
            min (example54Matrix a p B z xy.1) (example54Matrix a p B z xy.2))
        (Finset.mem_univ (Sum.inr uv.1, Sum.inr uv.2)))
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, example54Matrix,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, min_self, ← mul_min_of_nonneg _ _ hq, ← Finset.mul_sum]
      ring_nf; exact le_rfl
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [← hcol0_j j]
      exact Finset.le_sup'
        (f := fun xy : (Fin 1 ⊕ Fin m) × (Fin 1 ⊕ Fin m) ↦
          1 - ∑ z : Fin 1 ⊕ Fin m,
            min (example54Matrix a p B z xy.1) (example54Matrix a p B z xy.2))
        (Finset.mem_univ (Sum.inl 0, Sum.inr j))

/-- Reducing `example54Matrix a p B` over `S = inrSet 1 m` at `ζ = 1` yields
`example54Reduced a p B`. -/
theorem isospectralReductionEval_example54Matrix {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) [DecidablePred (· ∈ inrSet 1 m)] :
    ((example54Matrix a p B).isospectralReductionEval (inrSet 1 m) 1).reindex
        (inrSetEquiv 1 m).symm (inrSetEquiv 1 m).symm =
      example54Reduced a p B := by
  have h1a_ne : 1 - a ≠ 0 := by linarith [ha.2]
  set P1 : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ) - Matrix.of ![![a]]
  set Q1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 - a)⁻¹]]
  have hmul : P1 * Q1 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P1, Q1, Matrix.mul_apply, h1a_ne]
  have hdet : IsUnit P1.det := Matrix.isUnit_det_of_right_inverse hmul
  have hinv : P1⁻¹ = Q1 := by
    rw [← Matrix.mul_one P1⁻¹, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [example54Matrix, fromBlocks_isospectralReductionEval_inrSet, hinv]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
    Q1, Matrix.of_apply, Matrix.cons_val_zero, example54Reduced, Matrix.vecMulVec_apply,
    Pi.one_apply, mul_one, div_eq_mul_inv]
  ring

/-- `example54Reduced a p B` is strictly positive, column-stochastic, and satisfies
`dobrushinCoeff Rᵀ = (1 - p) * dobrushinCoeff Bᵀ ≤ dobrushinCoeff Aᵀ`. -/
theorem example54Reduced_properties {a p : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin m)]
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B ∈ Matrix.colStochastic ℝ (Fin m))
    (hL : ∀ k : Fin m, a / (m : ℝ) < rowAverageVec B k) :
    (∀ i j : Fin m, 0 < example54Reduced a p B i j) ∧
      example54Reduced a p B ∈ Matrix.colStochastic ℝ (Fin m) ∧
      Matrix.dobrushinCoeff (example54Reduced a p B)ᵀ = (1 - p) * Matrix.dobrushinCoeff Bᵀ ∧
      Matrix.dobrushinCoeff (example54Reduced a p B)ᵀ ≤
        Matrix.dobrushinCoeff (example54Matrix a p B)ᵀ := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1a_ne : 1 - a ≠ 0 := h1a.ne'
  let u : Fin m → ℝ := fun i ↦ (1 - a)⁻¹ * (rowAverageVec B i - a / (m : ℝ))
  have hu_pos : ∀ i : Fin m, 0 < u i := fun i ↦ mul_pos (inv_pos.mpr h1a) (sub_pos.mpr (hL i))
  have hu_sum : ∑ i : Fin m, u i = 1 := by
    simp only [u, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_rowAverageVec_eq_one hm hB,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [h1a_ne, hm_ne]
  have hU_col : Matrix.vecMulVec u (1 : Fin m → ℝ) ∈ Matrix.colStochastic ℝ (Fin m) :=
    (Matrix.mem_colStochastic_iff_sum).mpr
      ⟨fun i _ ↦ by simpa [Matrix.vecMulVec_apply] using (hu_pos i).le,
       fun j ↦ by simpa [Matrix.vecMulVec_apply] using hu_sum⟩
  have hR_eq : example54Reduced a p B = (1 - p) • B + p • Matrix.vecMulVec u 1 := by
    ext i j
    simp only [example54Reduced, u, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, mul_one, smul_eq_mul, div_eq_mul_inv]; ring
  have hpos : ∀ i j : Fin m, 0 < example54Reduced a p B i j := fun i j ↦ by
    rw [hR_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
      smul_eq_mul]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hq.le (Matrix.nonneg_of_mem_colStochastic hB)) (mul_pos hp.1 (hu_pos i))
  have hcol : example54Reduced a p B ∈ Matrix.colStochastic ℝ (Fin m) := by
    rw [hR_eq]; exact Matrix.convex_colStochastic hB hU_col hq.le hp.1.le (sub_add_cancel 1 p)
  have hdob : Matrix.dobrushinCoeff (example54Reduced a p B)ᵀ =
      (1 - p) * Matrix.dobrushinCoeff Bᵀ := by
    rw [hR_eq]
    exact dobrushinCoeff_transpose_smul_add_vecMulVec_one hq.le hp.1.le (sub_add_cancel 1 p) hu_sum
  refine ⟨hpos, hcol, hdob, ?_⟩
  rw [hdob, dobrushinCoeff_example54Matrix_transpose ha hp hm hB hL]
  exact le_max_left _ _

end Example54

/-! ### 6. Example 5.5 (`elsarticle-template-num.tex`, lines 892–900) -/

section Example55

/-- In a banded matrix on `Fin n` with bandwidth `m - 1`, the principal submatrix `A_{S S}` on
`S = {i : Fin n | (i : ℕ) < m}` is strictly positive. -/
theorem bandedSubmatrix_pos {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hband : ∀ i k : Fin n, 0 < A i k ↔ |(i : ℤ) - (k : ℤ)| ≤ (m : ℤ) - 1) :
    let S : Set (Fin n) := {i : Fin n | (i : ℕ) < m}
    ∀ i j : ↥S, 0 < A i.1 j.1 := by
  intro S i j
  rw [hband, abs_le]
  have hi0 : (0 : ℤ) ≤ (i.1 : ℤ) := Nat.cast_nonneg _
  have hj0 : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg _
  have him : (i.1 : ℤ) ≤ (m : ℤ) - 1 := by have : (i.1 : ℕ) < m := i.2; omega
  have hjm : (j.1 : ℤ) ≤ (m : ℤ) - 1 := by have : (j.1 : ℕ) < m := j.2; omega
  constructor <;> omega

/-- Example 5.5: for a banded column-stochastic matrix on `Fin n` with `0 < A i k ↔ |i - k| ≤ m - 1`
and `S = {i : Fin n | (i : ℕ) < m}`, `A.isospectralReductionEval S 1` is strictly positive
whenever `1 - A_{Sᶜ Sᶜ}` is invertible with entrywise nonnegative inverse. -/
theorem isospectralReductionEval_banded_pos {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ (Fin n))
    (hband : ∀ i k : Fin n, 0 < A i k ↔ |(i : ℤ) - (k : ℤ)| ≤ (m : ℤ) - 1) :
    let S : Set (Fin n) := {i : Fin n | (i : ℕ) < m}
    ∀ [DecidablePred (· ∈ S)],
      IsUnit ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → Fin n) Subtype.val) →
      (∀ u v : ↥Sᶜ, 0 ≤ (((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) -
        A.submatrix (Subtype.val : ↥Sᶜ → Fin n) Subtype.val)⁻¹ : Matrix ↥Sᶜ ↥Sᶜ ℝ) u v) →
      ∀ i j : ↥S, 0 < A.isospectralReductionEval S 1 i j := by
  intro S _ _ hinv_nn i j
  have hSS_pos : 0 < A i.1 j.1 := bandedSubmatrix_pos hband i j
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  set L : Matrix ↥S ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set P : Matrix ↥Sᶜ ↥Sᶜ ℝ :=
    (1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - A.submatrix (Subtype.val : ↥Sᶜ → Fin n) Subtype.val
  set R : Matrix ↥Sᶜ ↥S ℝ := A.submatrix Subtype.val Subtype.val
  change 0 < A i.1 j.1 + (L * P⁻¹ * R) i j
  have hterm_nn : 0 ≤ (L * P⁻¹ * R) i j := by
    dsimp only [L, P, R, Matrix.mul_apply, Matrix.submatrix_apply]
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (Finset.sum_nonneg fun u _ ↦ ?_) ?_
    · exact mul_nonneg (Matrix.nonneg_of_mem_colStochastic hA) (hinv_nn u v)
    · exact Matrix.nonneg_of_mem_colStochastic hA
  exact add_pos_of_pos_of_nonneg hSS_pos hterm_nn

end Example55

/-! ### 7. Section 5.4: Close to Averaging Matrix & Proposition 5.4
(`elsarticle-template-num.tex`, lines 902–958) -/

section CloseToAveraging

private lemma pow_succ_submatrix_compl_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    {d : ℝ} (hd0 : 0 ≤ d) (hAd : ∀ i j, A i j ≤ d) (k : ℕ) (u v : ↥Sᶜ) :
    0 ≤ (((A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val : Matrix ↥Sᶜ ↥Sᶜ ℝ)) ^ (k + 1)) u v ∧
      (((A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val : Matrix ↥Sᶜ ↥Sᶜ ℝ)) ^ (k + 1)) u v ≤
        (Fintype.card ↥Sᶜ : ℝ) ^ k * d ^ (k + 1) := by
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hB_nn : ∀ x y : ↥Sᶜ, 0 ≤ B x y := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA
  induction k generalizing u v with
  | zero =>
    rw [pow_one, pow_zero, one_mul, pow_one]
    exact ⟨hB_nn u v, hAd u.1 v.1⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w).1 (hB_nn w v), ?_⟩
    calc ∑ w : ↥Sᶜ, (B ^ (k + 1)) u w * B w v
        ≤ ∑ _w : ↥Sᶜ, ((Fintype.card ↥Sᶜ : ℝ) ^ k * d ^ (k + 1)) * d :=
            Finset.sum_le_sum fun w _ ↦ mul_le_mul (ih u w).2 (hAd w.1 v.1) (hB_nn w v)
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hd0 (k + 1)))
      _ = (Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * d ^ (k + 1 + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma neumann_term_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    {d : ℝ} (hd0 : 0 ≤ d) (hAd : ∀ i j, A i j ≤ d) (m : ℕ) (i j : ↥S) :
    0 ≤ ((A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) : Matrix ↥S ↥Sᶜ ℝ) *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val : Matrix ↥Sᶜ ↥Sᶜ ℝ) ^ m *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) : Matrix ↥Sᶜ ↥S ℝ)) i j ∧
      ((A.submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥Sᶜ → ι) : Matrix ↥S ↥Sᶜ ℝ) *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val : Matrix ↥Sᶜ ↥Sᶜ ℝ) ^ m *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) : Matrix ↥Sᶜ ↥S ℝ)) i j ≤
        d * ((Fintype.card ↥Sᶜ : ℝ) * d) ^ (m + 1) := by
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hnn : ∀ x y, 0 ≤ A x y := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA
  cases m with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, Matrix.mul_apply, Matrix.submatrix_apply,
      zero_add, pow_one]
    refine ⟨Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn i.1 v.1) (hnn v.1 j.1), ?_⟩
    calc ∑ v : ↥Sᶜ, A i.1 v.1 * A v.1 j.1
        ≤ ∑ _v : ↥Sᶜ, d * d :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul (hAd i.1 v.1) (hAd v.1 j.1) (hnn v.1 j.1) hd0
      _ = d * ((Fintype.card ↥Sᶜ : ℝ) * d) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  | succ k =>
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
    refine ⟨Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦
        mul_nonneg (mul_nonneg (hnn i.1 u.1)
          (pow_succ_submatrix_compl_entry_bounds hA S hd0 hAd k u v).1) (hnn v.1 j.1), ?_⟩
    have hmid (v : ↥Sᶜ) :
        ∑ u : ↥Sᶜ, A i.1 u.1 * (B ^ (k + 1)) u v ≤
          (Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * d ^ (k + 2) := by
      calc ∑ u : ↥Sᶜ, A i.1 u.1 * (B ^ (k + 1)) u v
          ≤ ∑ _u : ↥Sᶜ, d * ((Fintype.card ↥Sᶜ : ℝ) ^ k * d ^ (k + 1)) :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul (hAd i.1 u.1)
                (pow_succ_submatrix_compl_entry_bounds hA S hd0 hAd k u v).2
                (pow_succ_submatrix_compl_entry_bounds hA S hd0 hAd k u v).1 hd0
        _ = (Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * d ^ (k + 2) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc ∑ v : ↥Sᶜ, ∑ u : ↥Sᶜ, A i.1 u.1 * (B ^ (k + 1)) u v * A v.1 j.1
        ≤ ∑ _v : ↥Sᶜ, ((Fintype.card ↥Sᶜ : ℝ) ^ (k + 1) * d ^ (k + 2)) * d := by
            refine Finset.sum_le_sum fun v _ ↦ ?_; rw [← Finset.sum_mul]
            exact mul_le_mul (hmid v) (hAd v.1 j.1) (hnn v.1 j.1)
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) (k + 1)) (pow_nonneg hd0 (k + 2)))
      _ = d * ((Fintype.card ↥Sᶜ : ℝ) * d) ^ (k + 1 + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Entrywise upper bound on `A.isospectralReductionEval S 1` (`arXiv:2308.00063`, Section 5.4,
line 925): if `0 ≤ A i j ≤ d` and `|Sᶜ| * d < 1`, then
`(R_S(A))_{ij} ≤ d / (1 - |Sᶜ| * d)`. -/
theorem isospectralReductionEval_one_apply_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (S : Set ι) [DecidablePred (· ∈ S)]
    {d : ℝ} (hd0 : 0 ≤ d) (hAd : ∀ i j, A i j ≤ d)
    (hSd : (Fintype.card ↥Sᶜ : ℝ) * d < 1)
    (hρ : (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).perronRoot < 1) (i j : ↥S) :
    A.isospectralReductionEval S 1 i j ≤ d / (1 - (Fintype.card ↥Sᶜ : ℝ) * d) := by
  set L : Matrix ↥S ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  set R : Matrix ↥Sᶜ ↥S ℝ := A.submatrix Subtype.val Subtype.val
  let φ : Matrix ↥Sᶜ ↥Sᶜ ℝ →+ ℝ :=
    { toFun := fun X ↦ (L * X * R) i j, map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] }
  have hcont : Continuous φ :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  have hsum_term : HasSum (fun m : ℕ ↦ (L * B ^ m * R) i j)
      ((L * ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ * R) i j) :=
    (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).map φ hcont
  set r : ℝ := (Fintype.card ↥Sᶜ : ℝ) * d
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) hd0
  have hgeom0 : HasSum (fun m : ℕ ↦ r ^ m) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hSd
  have hgeom : HasSum (fun m : ℕ ↦ d * r ^ (m + 1)) ((d * r) * (1 - r)⁻¹) := by
    convert hgeom0.mul_left (d * r) using 1; ext m; ring
  have htsum_le : (L * ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ * R) i j ≤ (d * r) * (1 - r)⁻¹ :=
    hasSum_le (fun m ↦ (neumann_term_entry_bounds hA S hd0 hAd m i j).2) hsum_term hgeom
  rw [Matrix.isospectralReductionEval_apply, one_smul]
  have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hSd).ne'
  calc A i.1 j.1 + (L * ((1 : Matrix ↥Sᶜ ↥Sᶜ ℝ) - B)⁻¹ * R) i j
      ≤ d + (d * r) * (1 - r)⁻¹ := add_le_add (hAd i.1 j.1) htsum_le
    _ = d / (1 - r) := by field_simp [h1r_ne]; ring

/-- The upper bound `d_c(n) = 1 / n + exp(-c * n)` from Proposition 5.4. -/
noncomputable def averagingBound (c : ℝ) (n : ℕ) : ℝ :=
  1 / (n : ℝ) + Real.exp (-c * (n : ℝ))

@[simp, grind =]
theorem averagingBound_apply (c : ℝ) (n : ℕ) :
    averagingBound c n = 1 / (n : ℝ) + Real.exp (-c * (n : ℝ)) := rfl

/-- **Proposition 5.4 (`arXiv:2308.00063`, Section 5.4, lines 927–958)**: for every `c > 0`, there
exists `N : ℕ` such that for all `k ≥ N` (`n = 4 * k`, `|Sᶜ| = 3 * k`, `|S| = k`), if `A` is a
column-stochastic `4k × 4k` matrix with `A i j ≤ d_c(4k)` for all `i, j`, then every entry of
`R_S(A)` satisfies `(R_S(A))_{ij} ≤ d_{2c}(k)`. -/
theorem prop54_isospectralReductionEval_averagingBound {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ (S : Set (Fin (4 * k))) [DecidablePred (· ∈ S)],
      Fintype.card ↥Sᶜ = 3 * k → Fintype.card ↥S = k →
      ∀ A ∈ Matrix.colStochastic ℝ (Fin (4 * k)),
        (∀ i j, A i j ≤ averagingBound c (4 * k)) →
        ∀ i j : ↥S, A.isospectralReductionEval S 1 i j ≤ averagingBound (2 * c) k := by
  have ht1 : Tendsto (fun k : ℕ ↦ Real.exp (-(2 * c) * (k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
  have ht2 : Tendsto (fun k : ℕ ↦ 12 * (k : ℝ) * Real.exp (-(4 * c) * (k : ℝ))) atTop (𝓝 0) := by
    have hscale : Tendsto (fun k : ℕ ↦ (4 * c) * (k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by linarith)
    have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale).const_mul (3 / c)
    rw [mul_zero] at hcomp
    refine hcomp.congr fun k ↦ ?_
    simp only [Function.comp_apply, pow_one]
    have hc_ne : c ≠ 0 := hc.ne'
    have hexp : -(4 * c * (k : ℝ)) = -(4 * c) * (k : ℝ) := by ring
    rw [hexp]; field_simp [hc_ne]; ring
  have ht_sum : Tendsto (fun k : ℕ ↦
      16 * Real.exp (-(2 * c) * (k : ℝ)) + 12 * (k : ℝ) * Real.exp (-(4 * c) * (k : ℝ)))
      atTop (𝓝 0) := by simpa using (ht1.const_mul 16).add ht2
  rw [Metric.tendsto_atTop] at ht_sum
  obtain ⟨N₀, hN₀⟩ := ht_sum 1 zero_lt_one
  refine ⟨max N₀ 1, fun k hk S _ hSc _ A hA hAd i j ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right N₀ 1).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hdist := hN₀ k ((le_max_left N₀ 1).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (by norm_num) hk_pos.le) (Real.exp_pos _).le))] at hdist
  set e1 : ℝ := Real.exp (-(2 * c) * (k : ℝ))
  set e2 : ℝ := Real.exp (-(4 * c) * (k : ℝ))
  have he1_pos : 0 < e1 := Real.exp_pos _
  have h12_lt : 12 * (k : ℝ) * e2 < 1 := by linarith [Real.exp_pos (-(2 * c) * (k : ℝ))]
  have h16_le : 16 * e1 + 12 * (k : ℝ) * e2 ≤ 1 := hdist.le
  set d : ℝ := averagingBound c (4 * k)
  have hd0 : 0 ≤ d := by
    simp only [d, averagingBound_apply, Nat.cast_mul, Nat.cast_ofNat]; positivity
  have hd_eq : d = 1 / (4 * (k : ℝ)) + e2 := by
    simp only [d, averagingBound_apply, Nat.cast_mul, Nat.cast_ofNat, e2]; congr 2; ring
  have hSd : (Fintype.card ↥Sᶜ : ℝ) * d < 1 := by
    rw [hSc, Nat.cast_mul, Nat.cast_ofNat, hd_eq]
    have : 3 * (k : ℝ) * (1 / (4 * (k : ℝ)) + e2) = (3 + 12 * (k : ℝ) * e2) / 4 := by
      field_simp [hk_ne]; ring
    rw [this]; linarith
  set B : Matrix ↥Sᶜ ↥Sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hρ : B.perronRoot < 1 := by
    let _ : Nonempty ↥Sᶜ := Fintype.card_pos_iff.mp (by rw [hSc]; omega)
    rw [← Matrix.perronRoot_transpose]
    have hpow_lt : Bᵀ.perronRoot ^ 1 < 1 :=
      Matrix.perronRoot_lt_of_pow_rowSum_lt (A := Bᵀ)
        (fun u v ↦ Matrix.nonneg_of_mem_colStochastic hA) Nat.one_pos (M := 1) fun u ↦ by
          rw [pow_one]
          calc ∑ v : ↥Sᶜ, Bᵀ u v ≤ ∑ _v : ↥Sᶜ, d := Finset.sum_le_sum fun v _ ↦ hAd v.1 u.1
            _ = (Fintype.card ↥Sᶜ : ℝ) * d := by simp
            _ < 1 := hSd
    simpa only [pow_one] using hpow_lt
  have hle := isospectralReductionEval_one_apply_le_of_entry_le hA S hd0 hAd hSd hρ i j
  have hdenom_pos : 0 < 1 - 12 * (k : ℝ) * e2 := sub_pos.mpr h12_lt
  have hnum_eq : d / (1 - (Fintype.card ↥Sᶜ : ℝ) * d) =
      (1 / (k : ℝ) + 4 * e2) / (1 - 12 * (k : ℝ) * e2) := by
    rw [hSc, Nat.cast_mul, Nat.cast_ofNat, hd_eq]; field_simp [hk_ne, hdenom_pos.ne']; ring
  have htarget_eq : averagingBound (2 * c) k = 1 / (k : ℝ) + e1 := by
    simp [averagingBound_apply, e1]
  refine hle.trans ?_
  rw [hnum_eq, htarget_eq, div_le_iff₀ hdenom_pos]
  have he1_sq : e1 * e1 = e2 := by simp only [e1, e2, ← Real.exp_add]; congr 1; ring
  have hdiff : (1 / (k : ℝ) + e1) * (1 - 12 * (k : ℝ) * e2) - (1 / (k : ℝ) + 4 * e2) =
      e1 * (1 - 16 * e1 - 12 * (k : ℝ) * e2) := by
    calc (1 / (k : ℝ) + e1) * (1 - 12 * (k : ℝ) * e2) - (1 / (k : ℝ) + 4 * e2)
        = e1 - 16 * e2 - 12 * (k : ℝ) * e1 * e2 := by field_simp [hk_ne]; ring
      _ = e1 - 16 * (e1 * e1) - 12 * (k : ℝ) * e1 * e2 := by rw [he1_sq]
      _ = e1 * (1 - 16 * e1 - 12 * (k : ℝ) * e2) := by ring
  have hnonneg : 0 ≤ e1 * (1 - 16 * e1 - 12 * (k : ℝ) * e2) :=
    mul_nonneg he1_pos.le (by linarith)
  linarith

end CloseToAveraging

end Papers.arxiv_2308_00063
