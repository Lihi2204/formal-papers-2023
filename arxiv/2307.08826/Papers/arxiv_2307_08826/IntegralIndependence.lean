module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yatharth Dubey, Siyue Liu, "On the smallest
   support size of integer solutions to linear equations", arXiv:2307.08826,
   https://arxiv.org/abs/2307.08826, DOI: https://doi.org/10.1007/s10107-025-02202-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.TFAE
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Integral Independence and Minimum Support Size of Integer Linear Systems

This module formalizes the foundational definitions and structural results from Sections 1, 2,
and 3.1 of Yatharth Dubey and Siyue Liu, *On the smallest support size of integer solutions to
linear equations* (`arXiv:2307.08826`).

Given an integer matrix `A : Matrix (Fin m) (Fin n) ℤ`, we study the column lattice
`ℒ(A) = {A *ᵥ x | x ∈ ℤⁿ}`, the minimum support size `minSupportSize A b` of integer solutions to
`A *ᵥ x = b`, the integer linear rank `integerLinearRank A` (`f(A)`), and the worst-case bound
`maxMinSupport m t` (`h(m, t)`) over matrices of entrywise supremum norm at most `t`. We also
formalize the conic-hull counterparts `intCone`, `realCone`, `IsHilbertBasis`,
`minNonnegSupportSize`, and `nonnegMaxMinSupport` (`g(m, t)`), proving `h(m, t) ≤ g(m, t)`,
together with integral independence of vector families and matrices and the three-way equivalence
characterizing integrally independent matrices.

## Main declarations

* `Papers.arxiv_2307_08826.zeroNorm`: the support size `‖x‖₀` of `x : Fin n → ℤ`.
* `Papers.arxiv_2307_08826.colLattice`: the column lattice `ℒ(A)` of `A`.
* `Papers.arxiv_2307_08826.minSupportSize`: minimum support size of an integer solution to
  `A *ᵥ x = b`.
* `Papers.arxiv_2307_08826.integerLinearRank`: the integer linear rank `f(A)` of `A`, with
  `rows_le_integerLinearRank_of_rank_eq` establishing `m ≤ f(A)` when `A.rank = m`.
* `Papers.arxiv_2307_08826.maxMinSupport` and `norm_int_matrix_le_nat_iff`: the worst-case
  integer linear rank `h(m, t)` over matrices with `‖A‖ ≤ t`, its finiteness bound
  `(2 * t + 1) ^ m`, and full-row-rank attainment
  `exists_fullRowRank_integerLinearRank_eq_maxMinSupport`.
* `Papers.arxiv_2307_08826.intCone`, `realCone`, `IsHilbertBasis`, `minNonnegSupportSize`,
  `nonnegMaxMinSupport`, and `maxMinSupport_le_nonnegMaxMinSupport`: nonnegative conic counterparts
  and the inequality `h(m, t) ≤ g(m, t)`.
* `Papers.arxiv_2307_08826.IsIntegrallyDependent`, `IsIntegrallyIndependent`,
  `IsIntegrallyIndependentMatrix`, `isIntegrallyIndependentMatrix_tfae`, and
  `isIntegrallyIndependentMatrix_submatrix_of_minSupportSize`: integral independence, its
  characterizations, and extraction of integrally independent minimum-support column submatrices.

## Source correspondence

* Section 1 (`sec:intro`), equations `eq:main_prob`, `eq:def:min:support`, and
  `eq:def:maxmin:support`: `zeroNorm`, `colLattice`, `minSupportSize`, `integerLinearRank`,
  `maxMinSupport`, `maxMinSupport_eq_sSup_minSupportSize`, and
  `exists_fullRowRank_integerLinearRank_eq_maxMinSupport`.
* Section 2 (`sec:literature`), equation `eq:def:maxmin:support:ineq`: `intCone`, `realCone`,
  `IsHilbertBasis`, `isHilbertBasis_iff`, `minNonnegSupportSize`, `nonnegMaxMinSupport`, and
  `maxMinSupport_le_nonnegMaxMinSupport`.
* Section 3.1 (`sec:integral_independence`), Definition 3 and Proposition 4 (`prop:int_indep`):
  `IsIntegrallyDependent`, `IsIntegrallyIndependent`, `IsIntegrallyIndependentMatrix`,
  `isIntegrallyIndependentMatrix_iff_exists_forall_zeroNorm_eq`,
  `isIntegrallyIndependentMatrix_iff_ker_one_eq_empty`, and `isIntegrallyIndependentMatrix_tfae`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2307_08826

/-! ### Support size and column lattice -/

section ZeroNorm

variable {n : ℕ}

/-- The support size `‖x‖₀` of an integer vector `x : Fin n → ℤ`, defined as the cardinality of
`{j : Fin n | x j ≠ 0}`. -/
def zeroNorm (x : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun j ↦ x j ≠ 0).card

/-- Definitional unfolding of `zeroNorm`. -/
theorem zeroNorm_def (x : Fin n → ℤ) :
    zeroNorm x = (Finset.univ.filter fun j ↦ x j ≠ 0).card := by
  rfl

/-- The zero vector has support size `0`. -/
@[simp]
theorem zeroNorm_zero : zeroNorm (0 : Fin n → ℤ) = 0 := by
  simp [zeroNorm]

/-- The support size of `x : Fin n → ℤ` is at most `n`. -/
theorem zeroNorm_le (x : Fin n → ℤ) : zeroNorm x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- A vector `x : Fin n → ℤ` has full support size `n` if and only if every coordinate is
nonzero. -/
theorem zeroNorm_eq_card_iff {x : Fin n → ℤ} : zeroNorm x = n ↔ ∀ j, x j ≠ 0 := by
  have h : (Finset.univ.filter fun j ↦ x j ≠ 0).card =
      (Finset.univ : Finset (Fin n)).card ↔ ∀ j, x j ≠ 0 := by
    rw [Finset.card_filter_eq_iff]
    simp
  simpa [zeroNorm] using h

/-- A vector has support size `0` if and only if it is the zero vector. -/
@[simp, grind =]
theorem zeroNorm_eq_zero_iff {x : Fin n → ℤ} : zeroNorm x = 0 ↔ x = 0 := by
  simp [zeroNorm, Finset.filter_eq_empty_iff, funext_iff]

end ZeroNorm

section ColLattice

variable {m n : ℕ}

/-- The lattice `ℒ(A) = {A *ᵥ x | x ∈ ℤⁿ}` generated by the columns of an integer matrix `A`. -/
def colLattice (A : Matrix (Fin m) (Fin n) ℤ) : Set (Fin m → ℤ) :=
  Set.range A.mulVec

/-- Definitional unfolding of `colLattice`. -/
theorem colLattice_def (A : Matrix (Fin m) (Fin n) ℤ) :
    colLattice A = Set.range A.mulVec := by
  rfl

/-- Membership in `colLattice A` means existence of an integer preimage under `A.mulVec`. -/
@[simp, grind =]
theorem mem_colLattice_iff {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} :
    b ∈ colLattice A ↔ ∃ x : Fin n → ℤ, A *ᵥ x = b := by
  rfl

/-- The zero vector belongs to `colLattice A`. -/
theorem zero_mem_colLattice (A : Matrix (Fin m) (Fin n) ℤ) : 0 ∈ colLattice A :=
  ⟨0, Matrix.mulVec_zero A⟩

/-- The column lattice `ℒ(A)` is always nonempty, since it contains `0`. -/
theorem colLattice_nonempty (A : Matrix (Fin m) (Fin n) ℤ) : (colLattice A).Nonempty :=
  ⟨0, zero_mem_colLattice A⟩

/-- The column lattice `ℒ(A)` coincides as a set with the range of `A.mulVecLin`. -/
theorem colLattice_eq_range_mulVecLin (A : Matrix (Fin m) (Fin n) ℤ) :
    colLattice A = (LinearMap.range A.mulVecLin : Set (Fin m → ℤ)) := by
  ext b
  simp [colLattice]

end ColLattice

/-! ### Minimum support size and integer linear rank -/

section MinSupport

variable {m n : ℕ}

/-- The smallest support size `min {‖x‖₀ | A *ᵥ x = b}` of an integer solution to `A *ᵥ x = b`. -/
noncomputable def minSupportSize (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  sInf {k : ℕ | ∃ x : Fin n → ℤ, A *ᵥ x = b ∧ zeroNorm x = k}

/-- Definitional unfolding of `minSupportSize`. -/
theorem minSupportSize_def (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    minSupportSize A b = sInf {k : ℕ | ∃ x : Fin n → ℤ, A *ᵥ x = b ∧ zeroNorm x = k} := by
  rfl

/-- The minimum support size of the zero right-hand side is `0`. -/
@[simp]
theorem minSupportSize_zero (A : Matrix (Fin m) (Fin n) ℤ) : minSupportSize A 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, Matrix.mulVec_zero A, zeroNorm_zero⟩)

/-- Every vector `b ∈ colLattice A` admits an integer solution `A *ᵥ x = b` attaining
`zeroNorm x = minSupportSize A b`. -/
theorem exists_mulVec_eq_and_zeroNorm_eq_minSupportSize {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} (hb : b ∈ colLattice A) :
    ∃ x : Fin n → ℤ, A *ᵥ x = b ∧ zeroNorm x = minSupportSize A b := by
  obtain ⟨x₀, hx₀⟩ := hb
  exact Nat.sInf_mem (s := {k : ℕ | ∃ x : Fin n → ℤ, A *ᵥ x = b ∧ zeroNorm x = k})
    ⟨zeroNorm x₀, x₀, hx₀, rfl⟩

/-- Any integer solution `A *ᵥ x = b` has support size at least `minSupportSize A b`. -/
theorem minSupportSize_le_of_mulVec_eq {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x : Fin n → ℤ} (hx : A *ᵥ x = b) : minSupportSize A b ≤ zeroNorm x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- For any `b ∈ colLattice A`, the minimum support size is at most the number of columns `n`. -/
theorem minSupportSize_le_cols {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hb : b ∈ colLattice A) : minSupportSize A b ≤ n := by
  obtain ⟨x, rfl⟩ := hb
  exact (minSupportSize_le_of_mulVec_eq rfl).trans (zeroNorm_le x)

/-- The integer linear rank `f(A) = sup_{b ∈ ℒ(A)} minSupportSize A b` of an integer matrix `A`. -/
noncomputable def integerLinearRank (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  sSup (minSupportSize A '' colLattice A)

/-- Definitional unfolding of `integerLinearRank`. -/
theorem integerLinearRank_def (A : Matrix (Fin m) (Fin n) ℤ) :
    integerLinearRank A = sSup (minSupportSize A '' colLattice A) := by
  rfl

/-- The set of minimum support sizes over `colLattice A` is bounded above (by `n`). -/
theorem bddAbove_image_minSupportSize (A : Matrix (Fin m) (Fin n) ℤ) :
    BddAbove (minSupportSize A '' colLattice A) :=
  ⟨n, by rintro _ ⟨b, hb, rfl⟩; exact minSupportSize_le_cols hb⟩

/-- There exists a lattice vector `b ∈ colLattice A` attaining `integerLinearRank A`. -/
theorem exists_mem_colLattice_minSupportSize_eq (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ b ∈ colLattice A, minSupportSize A b = integerLinearRank A :=
  Nat.sSup_mem ((colLattice_nonempty A).image _) (bddAbove_image_minSupportSize A)

/-- Every `b ∈ colLattice A` has `minSupportSize A b ≤ integerLinearRank A`. -/
theorem minSupportSize_le_integerLinearRank {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hb : b ∈ colLattice A) : minSupportSize A b ≤ integerLinearRank A :=
  le_csSup (bddAbove_image_minSupportSize A) ⟨b, hb, rfl⟩

/-- The integer linear rank of an `m × n` integer matrix is at most `n`. -/
theorem integerLinearRank_le_cols (A : Matrix (Fin m) (Fin n) ℤ) : integerLinearRank A ≤ n := by
  obtain ⟨b, hb, hEq⟩ := exists_mem_colLattice_minSupportSize_eq A
  exact hEq ▸ minSupportSize_le_cols hb

private lemma mulVec_eq_sum_col {R : Type*} [CommSemiring R] (B : Matrix (Fin m) (Fin n) R)
    (x : Fin n → R) : B *ᵥ x = ∑ j : Fin n, x j • B.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- If an `m × n` integer matrix `A` has full row rank `A.rank = m`, then its integer linear rank
is at least `m`. -/
theorem rows_le_integerLinearRank_of_rank_eq {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.rank = m) :
    m ≤ integerLinearRank A := by
  by_contra! hlt
  obtain ⟨k, H, U, hdecomp⟩ := A.exists_isHermiteDecomposition
  have hk : k = m := hdecomp.rank_eq.symm.trans hA
  subst k
  have hdet_pos : 0 < H.det := hdecomp.isHermiteNormalForm.det_pos
  let Aℚ : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
  let p : {S : Finset (Fin n) // S.card < m} → Submodule ℚ (Fin m → ℚ) :=
    fun S ↦ Submodule.span ℚ ((S.1.image Aℚ.col : Finset (Fin m → ℚ)) : Set (Fin m → ℚ))
  have hp_ne_top (S : {S : Finset (Fin n) // S.card < m}) : p S ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank ℚ (p S) ≤ S.1.card :=
      (finrank_span_finset_le_card _).trans Finset.card_image_le
    rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
    exact S.2.not_ge hfin
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp_ne_top
  let d : ℕ := ∏ i : Fin m, (v i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (v i).pos
  let w : Fin m → ℤ := fun i ↦ (v i).num * ((d / (v i).den : ℕ) : ℤ)
  have hw_cast (i : Fin m) : (w i : ℚ) = (d : ℚ) * v i := by
    have hdvd : (v i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_mul : ((d / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc
      (w i : ℚ) = ((v i).num : ℚ) * ((d / (v i).den : ℕ) : ℚ) := by
        simp only [w, Int.cast_mul, Int.cast_natCast]
      _ = v i * ((v i).den : ℚ) * ((d / (v i).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (d : ℚ) * v i := by rw [mul_assoc, mul_comm ((v i).den : ℚ), hden_mul, mul_comm]
  let b : Fin m → ℤ := H.det • w
  have hb_mem : b ∈ colLattice A := by
    rw [colLattice_eq_range_mulVecLin, hdecomp.range_mulVecLin_eq]
    refine ⟨H.adjugate *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  obtain ⟨x, hx, hxmin⟩ := exists_mulVec_eq_and_zeroNorm_eq_minSupportSize hb_mem
  have hx_lt : zeroNorm x < m :=
    (hxmin.trans_le (minSupportSize_le_integerLinearRank hb_mem)).trans_lt hlt
  let S₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hS₀ : S₀.card < m := hx_lt
  have hcv_mem : ((H.det : ℚ) * (d : ℚ)) • v ∈ p ⟨S₀, hS₀⟩ := by
    have hEq : ((H.det : ℚ) * (d : ℚ)) • v = Aℚ *ᵥ fun j ↦ (x j : ℚ) := by
      ext i
      have hbi := congrFun hx i
      have hcast : ((A *ᵥ x) i : ℚ) = (b i : ℚ) := by exact_mod_cast hbi
      simpa [Aℚ, Matrix.mulVec, dotProduct, b, hw_cast, mul_assoc] using hcast.symm
    rw [hEq, mulVec_eq_sum_col]
    have hsum : (∑ j : Fin n, (x j : ℚ) • Aℚ.col j) = ∑ j ∈ S₀, (x j : ℚ) • Aℚ.col j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hxj : x j = 0 := by simpa [S₀] using hj
      simp [hxj]
    rw [hsum]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)))
  have hc_ne : (H.det : ℚ) * (d : ℚ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hdet_pos.ne') (by exact_mod_cast hd_pos.ne')
  exact hv ⟨S₀, hS₀⟩ (((p ⟨S₀, hS₀⟩).smul_mem_iff hc_ne).mp hcv_mem)

end MinSupport

/-! ### Worst-case minimum support `h(m, t)` over norm-bounded matrices -/

section MaxMinSupport

/-- The elementwise supremum norm `‖A‖` of an integer matrix is at most a natural number `t` if
and only if every entry has `natAbs ≤ t`. -/
theorem norm_int_matrix_le_nat_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {t : ℕ} :
    ‖A‖ ≤ (t : ℝ) ↔ ∀ i j, (A i j).natAbs ≤ t := by
  rw [Matrix.norm_le_iff (Nat.cast_nonneg t)]
  refine forall₂_congr fun i j ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_le]

private lemma card_int_box (m t : ℕ) :
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(t : ℤ)) (t : ℤ)).card = (2 * t + 1) ^ m := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
  congr 1
  omega

private lemma mem_int_box_of_norm_le {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) (j : Fin n) :
    A.col j ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(t : ℤ)) (t : ℤ) := by
  rw [Fintype.mem_piFinset]
  intro i
  have hij := (norm_int_matrix_le_nat_iff.mp hA) i j
  rw [Finset.mem_Icc, Matrix.col_apply]
  exact ⟨by omega, by omega⟩

private lemma filter_add_single_sub_subset_erase {n : ℕ} (x : Fin n → ℤ) {j₁ j₂ : Fin n}
    (hj₁ : j₁ ∈ Finset.univ.filter fun j ↦ x j ≠ 0) (hne : j₁ ≠ j₂) :
    (Finset.univ.filter fun j ↦
        ((x + x j₂ • (Pi.single j₁ 1 - Pi.single j₂ 1) : Fin n → ℤ)) j ≠ 0) ⊆
      (Finset.univ.filter fun j ↦ x j ≠ 0).erase j₂ := by
  intro j hj
  rw [Finset.mem_filter] at hj
  have hj_ne₂ : j ≠ j₂ := by
    rintro rfl
    exact hj.2 (by simp [Pi.single_eq_of_ne' hne])
  rw [Finset.mem_erase]
  refine ⟨hj_ne₂, ?_⟩
  by_cases hj₁_eq : j = j₁
  · exact hj₁_eq ▸ hj₁
  · have hxj : ((x + x j₂ • (Pi.single j₁ 1 - Pi.single j₂ 1) : Fin n → ℤ)) j = x j := by
      simp [Pi.single_eq_of_ne hj₁_eq, Pi.single_eq_of_ne hj_ne₂]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj ▸ hj.2⟩

private lemma injOn_col_of_zeroNorm_eq_minSupportSize {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {x : Fin n → ℤ} (hx : A *ᵥ x = b) (hmin : zeroNorm x = minSupportSize A b) :
    Set.InjOn A.col (Finset.univ.filter fun j ↦ x j ≠ 0) := by
  intro j₁ hj₁ j₂ hj₂ hcol
  by_contra hne
  let x' : Fin n → ℤ := x + x j₂ • (Pi.single j₁ 1 - Pi.single j₂ 1)
  have hx' : A *ᵥ x' = b := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, hcol, sub_self, smul_zero, add_zero, hx]
  have hcard_lt : zeroNorm x' < zeroNorm x :=
    (Finset.card_le_card (filter_add_single_sub_subset_erase x hj₁ hne)).trans_lt
      (Finset.card_erase_lt_of_mem hj₂)
  exact (hcard_lt.trans_eq hmin).not_ge (minSupportSize_le_of_mulVec_eq hx')

/-- For any `m × n` integer matrix `A` with `‖A‖ ≤ t` and any `b ∈ colLattice A`, the minimum
support size is at most `(2 * t + 1) ^ m`, since the columns supported by a minimum-support
solution are pairwise distinct vectors in `[-t, t]^m`. -/
theorem minSupportSize_le_pow_of_norm_le {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) {b : Fin m → ℤ} (hb : b ∈ colLattice A) :
    minSupportSize A b ≤ (2 * t + 1) ^ m := by
  obtain ⟨x, hx, hmin⟩ := exists_mulVec_eq_and_zeroNorm_eq_minSupportSize hb
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hinj := injOn_col_of_zeroNorm_eq_minSupportSize hx hmin
  have hsub : S.image A.col ⊆ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(t : ℤ)) (t : ℤ) :=
    Finset.image_subset_iff.mpr fun j _ ↦ mem_int_box_of_norm_le hA j
  calc
    minSupportSize A b = S.card := hmin.symm
    _ = (S.image A.col).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(t : ℤ)) (t : ℤ)).card :=
      Finset.card_le_card hsub
    _ = (2 * t + 1) ^ m := card_int_box m t

/-- Any `m`-row integer matrix `A` with `‖A‖ ≤ t` satisfies
`integerLinearRank A ≤ (2 * t + 1) ^ m`. -/
theorem integerLinearRank_le_pow_of_norm_le {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) : integerLinearRank A ≤ (2 * t + 1) ^ m := by
  obtain ⟨b, hb, hEq⟩ := exists_mem_colLattice_minSupportSize_eq A
  exact hEq ▸ minSupportSize_le_pow_of_norm_le hA hb

/-- The worst-case integer linear rank `h(m, t)` over all `m`-row integer matrices `A` (with
arbitrary column count) satisfying `‖A‖ ≤ t`. -/
noncomputable def maxMinSupport (m t : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = k}

/-- Definitional unfolding of `maxMinSupport`. -/
theorem maxMinSupport_def (m t : ℕ) :
    maxMinSupport m t =
      sSup {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
        ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = k} := by
  rfl

/-- The set of integer linear ranks of `m`-row integer matrices with `‖A‖ ≤ t` is bounded above
(by `(2 * t + 1) ^ m`). -/
theorem bddAbove_maxMinSupport_set (m t : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = k} :=
  ⟨(2 * t + 1) ^ m, by rintro _ ⟨n, A, hA, rfl⟩; exact integerLinearRank_le_pow_of_norm_le hA⟩

/-- Explicit exponential finiteness bound `h(m, t) ≤ (2 * t + 1) ^ m`. -/
theorem maxMinSupport_le_pow (m t : ℕ) : maxMinSupport m t ≤ (2 * t + 1) ^ m := by
  have hne : ({k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = k}).Nonempty :=
    ⟨integerLinearRank (0 : Matrix (Fin m) (Fin 0) ℤ), 0, 0, by simp, rfl⟩
  exact csSup_le hne fun _ ⟨_, _, hA, hEq⟩ ↦ hEq ▸ integerLinearRank_le_pow_of_norm_le hA

/-- Every `m`-row integer matrix `A` with `‖A‖ ≤ t` satisfies
`integerLinearRank A ≤ maxMinSupport m t`. -/
theorem integerLinearRank_le_maxMinSupport {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) : integerLinearRank A ≤ maxMinSupport m t :=
  le_csSup (bddAbove_maxMinSupport_set m t) ⟨n, A, hA, rfl⟩

/-- There exists an `m`-row integer matrix `A` with `‖A‖ ≤ t` attaining
`integerLinearRank A = maxMinSupport m t`. -/
theorem exists_matrix_integerLinearRank_eq_maxMinSupport (m t : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = maxMinSupport m t := by
  have hne : ({k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = k}).Nonempty :=
    ⟨integerLinearRank (0 : Matrix (Fin m) (Fin 0) ℤ), 0, 0, by simp, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_maxMinSupport_set m t)

/-- Equivalence of the two defining expressions for `h(m, t)`: maximizing `minSupportSize A b`
jointly over `(A, b)` with `‖A‖ ≤ t` and `b ∈ colLattice A` equals maximizing `integerLinearRank A`
over `A` with `‖A‖ ≤ t`. -/
theorem maxMinSupport_eq_sSup_minSupportSize (m t : ℕ) :
    maxMinSupport m t =
      sSup {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
        ‖A‖ ≤ (t : ℝ) ∧ b ∈ colLattice A ∧ minSupportSize A b = k} := by
  let S := {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
    ‖A‖ ≤ (t : ℝ) ∧ b ∈ colLattice A ∧ minSupportSize A b = k}
  have hS_bdd : BddAbove S :=
    ⟨(2 * t + 1) ^ m, by
      rintro _ ⟨n, A, b, hA, hb, rfl⟩
      exact minSupportSize_le_pow_of_norm_le hA hb⟩
  have hS_ne : S.Nonempty :=
    ⟨0, 0, 0, 0, by simp, zero_mem_colLattice _, minSupportSize_zero _⟩
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · obtain ⟨n, A, hA, hEq⟩ := exists_matrix_integerLinearRank_eq_maxMinSupport m t
    obtain ⟨b, hb, hbEq⟩ := exists_mem_colLattice_minSupportSize_eq A
    exact le_csSup hS_bdd ⟨n, A, b, hA, hb, hbEq.trans hEq⟩
  · rintro _ ⟨n, A, b, hA, hb, rfl⟩
    exact (minSupportSize_le_integerLinearRank hb).trans (integerLinearRank_le_maxMinSupport hA)

private lemma int_matrix_rank_eq_rat_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).rank = A.rank := by
  obtain ⟨k, H, U, hdecomp⟩ := A.exists_isHermiteDecomposition
  exact hdecomp.rank_map_eq.trans hdecomp.rank_eq.symm

/-- For `m ≥ 1` and `t ≥ 1`, the supremum `maxMinSupport m t` is attained by an `m`-row integer
matrix of full row rank (`A.rank = m`) with `‖A‖ ≤ t`. -/
theorem exists_fullRowRank_integerLinearRank_eq_maxMinSupport {m t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) :
    ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      A.rank = m ∧ ‖A‖ ≤ (t : ℝ) ∧ integerLinearRank A = maxMinSupport m t := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨n₀, A₀, hA₀_norm, hA₀_ilr⟩ := exists_matrix_integerLinearRank_eq_maxMinSupport m t
  let A₀ℚ : Matrix (Fin m) (Fin n₀) ℚ := A₀.map Int.cast
  let r : ℕ := A₀.rank
  have hr_le : r ≤ m := A₀.rank_le_height
  have hA₀ℚ_rank : A₀ℚ.rank = r := int_matrix_rank_eq_rat_rank A₀
  obtain ⟨rowEmb, colEmb, hdet_ne⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hA₀ℚ_rank.symm.le
  -- The selected `r` rows span the full `ℚ`-row space of `A₀`.
  have hrow_li : LinearIndependent ℚ (A₀ℚ.submatrix rowEmb id).row :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr
      ⟨colEmb, by rwa [Matrix.submatrix_submatrix, Function.id_comp]⟩
  have hspan_eq :
      Submodule.span ℚ (Set.range (A₀ℚ.submatrix rowEmb id).row) =
        Submodule.span ℚ (Set.range A₀ℚ.row) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨rowEmb k, rfl⟩
    · rw [finrank_span_eq_card hrow_li, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_row,
        hA₀ℚ_rank]
  have hmulVec_eq_iff (x y : Fin n₀ → ℤ) :
      A₀ *ᵥ x = A₀ *ᵥ y ↔ ∀ k : Fin r, (A₀ *ᵥ x) (rowEmb k) = (A₀ *ᵥ y) (rowEmb k) := by
    refine ⟨fun h k ↦ congrFun h (rowEmb k), fun h ↦ ?_⟩
    let φ : (Fin n₀ → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v ↦ dotProduct v (fun j ↦ (x j : ℚ) - (y j : ℚ))
        map_add' := fun u v ↦ add_dotProduct u v _
        map_smul' := fun c v ↦ by simp [smul_dotProduct] }
    have hker_le :
        Submodule.span ℚ (Set.range (A₀ℚ.submatrix rowEmb id).row) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hk : ((A₀ *ᵥ x) (rowEmb k) : ℚ) - ((A₀ *ᵥ y) (rowEmb k) : ℚ) = 0 := by
        rw [h k, sub_self]
      simpa [LinearMap.mem_ker, φ, A₀ℚ, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib] using hk
    rw [hspan_eq] at hker_le
    ext i
    have hi : A₀ℚ.row i ∈ LinearMap.ker φ := hker_le (Submodule.subset_span ⟨i, rfl⟩)
    have hi' : ((A₀ *ᵥ x) i : ℚ) - ((A₀ *ᵥ y) i : ℚ) = 0 := by
      simpa [LinearMap.mem_ker, φ, A₀ℚ, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib] using hi
    exact Int.cast_injective (sub_eq_zero.mp hi')
  -- Pad the remaining `m - r` rows with standard basis columns from the `m × m` identity matrix.
  let S_row : Finset (Fin m) := Finset.univ.map rowEmb
  have hcompl_card : S_rowᶜ.card = m - r := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_fin]
  let complEquiv : Fin (m - r) ≃ {i : Fin m // i ∈ S_rowᶜ} :=
    (Finset.equivFinOfCardEq hcompl_card).symm
  let complEmb : Fin (m - r) ↪ Fin m :=
    complEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hdisj (k : Fin r) (l : Fin (m - r)) : rowEmb k ≠ complEmb l := by
    intro hEq
    have hmem : complEmb l ∈ S_row := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hEq⟩
    exact (Finset.mem_compl.mp (complEquiv l).2) hmem
  let E : Matrix (Fin m) (Fin (m - r)) ℤ := (1 : Matrix (Fin m) (Fin m) ℤ).submatrix id complEmb
  let e_col : Fin (n₀ + (m - r)) ≃ Fin n₀ ⊕ Fin (m - r) := finSumFinEquiv.symm
  let A₁ : Matrix (Fin m) (Fin (n₀ + (m - r))) ℤ := (Matrix.fromCols A₀ E).submatrix id e_col
  have hI_norm : ‖(1 : Matrix (Fin m) (Fin m) ℤ)‖ ≤ (t : ℝ) := by
    rw [norm_one]
    exact_mod_cast ht
  have hA₁_norm : ‖A₁‖ ≤ (t : ℝ) := by
    rw [Matrix.norm_le_iff (Nat.cast_nonneg t)]
    intro i j
    rcases hp : e_col j with j₀ | l
    · simpa [A₁, hp] using (Matrix.norm_apply_le_norm A₀).trans hA₀_norm
    · simpa [A₁, hp, E] using
        (Matrix.norm_apply_le_norm (1 : Matrix (Fin m) (Fin m) ℤ)).trans hI_norm
  -- Check `A₁.rank = m` via the `m × m` block lower-triangular minor over `ℚ`.
  have hA₁_rank : A₁.rank = m := by
    refine le_antisymm A₁.rank_le_height ?_
    rw [← int_matrix_rank_eq_rat_rank A₁, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    have hrow_inj : Function.Injective (Sum.elim rowEmb complEmb) := by
      rintro (k₁ | l₁) (k₂ | l₂) h
      · exact congrArg Sum.inl (rowEmb.injective h)
      · exact (hdisj k₁ l₂ h).elim
      · exact (hdisj k₂ l₁ h.symm).elim
      · exact congrArg Sum.inr (complEmb.injective h)
    let e_m : Fin m ≃ Fin r ⊕ Fin (m - r) :=
      (finCongr (Nat.add_sub_of_le hr_le).symm).trans finSumFinEquiv.symm
    let rEmb : Fin m ↪ Fin m := ⟨Sum.elim rowEmb complEmb ∘ e_m, hrow_inj.comp e_m.injective⟩
    let cSum : Fin r ⊕ Fin (m - r) ↪ Fin n₀ ⊕ Fin (m - r) :=
      ⟨Sum.map colEmb id, Sum.map_injective.mpr ⟨colEmb.injective, Function.injective_id⟩⟩
    let cEmb : Fin m ↪ Fin (n₀ + (m - r)) :=
      e_m.toEmbedding.trans (cSum.trans e_col.symm.toEmbedding)
    refine ⟨rEmb, cEmb, ?_⟩
    let M : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) ℚ :=
      Matrix.fromBlocks (A₀ℚ.submatrix rowEmb colEmb) 0
        (A₀ℚ.submatrix complEmb colEmb) (1 : Matrix (Fin (m - r)) (Fin (m - r)) ℚ)
    have hsub_eq : (A₁.map (Int.cast : ℤ → ℚ)).submatrix rEmb cEmb = M.submatrix e_m e_m := by
      ext i j
      rcases hi : e_m i with k | l₁ <;> rcases hj : e_m j with k' | l₂
      · simp [rEmb, cEmb, cSum, A₁, M, A₀ℚ, hi, hj]
      · simp [rEmb, cEmb, cSum, A₁, M, E, hi, hj, hdisj k l₂]
      · simp [rEmb, cEmb, cSum, A₁, M, A₀ℚ, hi, hj]
      · simp [rEmb, cEmb, cSum, A₁, M, E, hi, hj, Matrix.one_apply, complEmb.injective.eq_iff]
    rw [hsub_eq, Matrix.det_submatrix_equiv_self e_m]
    simpa [M] using hdet_ne
  -- Check `integerLinearRank A₁ = maxMinSupport m t`.
  have hA₁_ilr : integerLinearRank A₁ = maxMinSupport m t := by
    refine le_antisymm (integerLinearRank_le_maxMinSupport hA₁_norm) ?_
    obtain ⟨_, ⟨x₀, rfl⟩, hb₀_eq⟩ := exists_mem_colLattice_minSupportSize_eq A₀
    have hb₀_mem : A₀ *ᵥ x₀ ∈ colLattice A₁ := by
      refine ⟨Sum.elim x₀ 0 ∘ e_col, ?_⟩
      have hmul : A₁ *ᵥ (Sum.elim x₀ 0 ∘ e_col) = Matrix.fromCols A₀ E *ᵥ Sum.elim x₀ 0 := by
        ext i'
        simp only [A₁, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply]
        exact e_col.sum_comp (fun s ↦ Matrix.fromCols A₀ E i' s * Sum.elim x₀ 0 s)
      rw [hmul, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
    have hle₀ : maxMinSupport m t ≤ minSupportSize A₀ (A₀ *ᵥ x₀) := by
      rw [hb₀_eq, hA₀_ilr]
    refine hle₀.trans (le_trans ?_ (minSupportSize_le_integerLinearRank hb₀_mem))
    obtain ⟨w, hw, hw_min⟩ := exists_mulVec_eq_and_zeroNorm_eq_minSupportSize hb₀_mem
    rw [← hw_min]
    let x : Fin n₀ → ℤ := fun j ↦ w (e_col.symm (Sum.inl j))
    let z : Fin (m - r) → ℤ := fun l ↦ w (e_col.symm (Sum.inr l))
    have hw_split : A₀ *ᵥ x + E *ᵥ z = A₀ *ᵥ x₀ := by
      have hmul : A₁ *ᵥ w = Matrix.fromCols A₀ E *ᵥ (w ∘ e_col.symm) := by
        ext i
        simp only [A₁, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply]
        exact (e_col.symm.sum_comp
          (fun s ↦ Matrix.fromCols A₀ E i (e_col s) * w s)).symm.trans (by simp)
      rw [hmul, Matrix.fromCols_mulVec] at hw
      exact hw
    have hx_eq : A₀ *ᵥ x = A₀ *ᵥ x₀ := by
      refine (hmulVec_eq_iff x x₀).mpr fun k ↦ ?_
      have hk := congrFun hw_split (rowEmb k)
      have hEz : (E *ᵥ z) (rowEmb k) = 0 := by
        simp [E, Matrix.mulVec, dotProduct, hdisj k]
      simpa [hEz] using hk
    have hzn_le : zeroNorm x ≤ zeroNorm w := by
      let inlEmb : Fin n₀ ↪ Fin (n₀ + (m - r)) :=
        (Function.Embedding.inl).trans e_col.symm.toEmbedding
      have hsub : (Finset.univ.filter fun j ↦ x j ≠ 0).map inlEmb ⊆
          Finset.univ.filter fun j ↦ w j ≠ 0 := by
        intro j hj
        obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₀).2⟩
      simpa [zeroNorm] using Finset.card_le_card hsub
    exact (minSupportSize_le_of_mulVec_eq hx_eq).trans hzn_le
  exact ⟨n₀ + (m - r), A₁, hA₁_rank, hA₁_norm, hA₁_ilr⟩

end MaxMinSupport

/-! ### Nonnegative solutions, conic hulls, and Hilbert bases -/

section ConesAndHilbertBasis

variable {m n : ℕ}

/-- The integer conic hull `int_cone(A) = {A *ᵥ x | x ≥ 0, x ∈ ℤⁿ}` generated by the columns of
an integer matrix `A`. -/
def intCone (A : Matrix (Fin m) (Fin n) ℤ) : Set (Fin m → ℤ) :=
  {b | ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b}

/-- Definitional unfolding of `intCone`. -/
theorem intCone_def (A : Matrix (Fin m) (Fin n) ℤ) :
    intCone A = {b | ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b} := by
  rfl

/-- Membership in `intCone A` means existence of a nonnegative integer preimage under `A.mulVec`. -/
@[simp, grind =]
theorem mem_intCone_iff {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} :
    b ∈ intCone A ↔ ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b := by
  rfl

/-- The zero vector belongs to `intCone A`. -/
theorem zero_mem_intCone (A : Matrix (Fin m) (Fin n) ℤ) : 0 ∈ intCone A :=
  ⟨0, fun _ ↦ le_rfl, Matrix.mulVec_zero A⟩

/-- The integer conic hull `intCone A` is always nonempty. -/
theorem intCone_nonempty (A : Matrix (Fin m) (Fin n) ℤ) : (intCone A).Nonempty :=
  ⟨0, zero_mem_intCone A⟩

/-- Every element of `intCone A` belongs to `colLattice A`. -/
theorem intCone_subset_colLattice (A : Matrix (Fin m) (Fin n) ℤ) :
    intCone A ⊆ colLattice A := by
  rintro b ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- The real conic hull `cone(A) = {A *ᵥ x | x ≥ 0, x ∈ ℝⁿ}` generated by the columns of a real
matrix `A`. -/
def realCone (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {b | ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b}

/-- Definitional unfolding of `realCone`. -/
theorem realCone_def (A : Matrix (Fin m) (Fin n) ℝ) :
    realCone A = {b | ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b} := by
  rfl

/-- Membership in `realCone A` means existence of a nonnegative real preimage under `A.mulVec`. -/
@[simp, grind =]
theorem mem_realCone_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} :
    b ∈ realCone A ↔ ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b := by
  rfl

/-- The zero vector belongs to `realCone A`. -/
theorem zero_mem_realCone (A : Matrix (Fin m) (Fin n) ℝ) : 0 ∈ realCone A :=
  ⟨0, fun _ ↦ le_rfl, Matrix.mulVec_zero A⟩

/-- The columns of an integer matrix `A` form a Hilbert basis if every integer vector in the real
conic hull of `A` lies in the integer conic hull `intCone A`. -/
def IsHilbertBasis (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ b : Fin m → ℤ, (fun i ↦ (b i : ℝ)) ∈ realCone (A.map Int.cast) → b ∈ intCone A

/-- Definitional unfolding of `IsHilbertBasis`. -/
theorem isHilbertBasis_def (A : Matrix (Fin m) (Fin n) ℤ) :
    IsHilbertBasis A =
      (∀ b : Fin m → ℤ, (fun i ↦ (b i : ℝ)) ∈ realCone (A.map Int.cast) → b ∈ intCone A) := by
  rfl

/-- An integer matrix `A` has the Hilbert basis property if and only if its integer conic hull
equals the set of integer points in its real conic hull `cone(A) ∩ ℤᵐ`. -/
theorem isHilbertBasis_iff {A : Matrix (Fin m) (Fin n) ℤ} :
    IsHilbertBasis A ↔
      intCone A = {b : Fin m → ℤ | (fun i ↦ (b i : ℝ)) ∈ realCone (A.map Int.cast)} := by
  refine ⟨fun h ↦ Set.Subset.antisymm ?_ h, fun h b hb ↦ h ▸ hb⟩
  rintro _ ⟨x, hx_nonneg, rfl⟩
  refine ⟨fun j ↦ (x j : ℝ), fun j ↦ Int.cast_nonneg (hx_nonneg j), ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- The smallest support size `min {‖x‖₀ | x ≥ 0, A *ᵥ x = b}` of a nonnegative integer solution
to `A *ᵥ x = b`. -/
noncomputable def minNonnegSupportSize (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  sInf {k : ℕ | ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧ zeroNorm x = k}

/-- Definitional unfolding of `minNonnegSupportSize`. -/
theorem minNonnegSupportSize_def (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    minNonnegSupportSize A b =
      sInf {k : ℕ | ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧ zeroNorm x = k} := by
  rfl

/-- The minimum nonnegative support size of the zero right-hand side is `0`. -/
@[simp]
theorem minNonnegSupportSize_zero (A : Matrix (Fin m) (Fin n) ℤ) :
    minNonnegSupportSize A 0 = 0 :=
  Nat.eq_zero_of_le_zero
    (Nat.sInf_le ⟨0, fun _ ↦ le_rfl, Matrix.mulVec_zero A, zeroNorm_zero⟩)

/-- Every `b ∈ intCone A` admits a nonnegative integer solution `A *ᵥ x = b` attaining
`zeroNorm x = minNonnegSupportSize A b`. -/
theorem exists_nonneg_mulVec_eq_and_zeroNorm_eq_minNonnegSupportSize
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} (hb : b ∈ intCone A) :
    ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧ zeroNorm x = minNonnegSupportSize A b := by
  obtain ⟨x₀, hx₀_nonneg, hx₀⟩ := hb
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ x : Fin n → ℤ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧ zeroNorm x = k})
    ⟨zeroNorm x₀, x₀, hx₀_nonneg, hx₀, rfl⟩

/-- Any nonnegative integer solution `A *ᵥ x = b` has support size at least
`minNonnegSupportSize A b`. -/
theorem minNonnegSupportSize_le_of_mulVec_eq {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x : Fin n → ℤ} (hx_nonneg : ∀ j, 0 ≤ x j) (hx : A *ᵥ x = b) :
    minNonnegSupportSize A b ≤ zeroNorm x :=
  Nat.sInf_le ⟨x, hx_nonneg, hx, rfl⟩

/-- For any `b ∈ intCone A`, relaxing nonnegativity cannot increase the minimum support size:
`minSupportSize A b ≤ minNonnegSupportSize A b`. -/
theorem minSupportSize_le_minNonnegSupportSize {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hb : b ∈ intCone A) : minSupportSize A b ≤ minNonnegSupportSize A b := by
  obtain ⟨x, _, hx, hmin⟩ := exists_nonneg_mulVec_eq_and_zeroNorm_eq_minNonnegSupportSize hb
  exact hmin ▸ minSupportSize_le_of_mulVec_eq hx

/-- For any `b ∈ intCone A`, `minNonnegSupportSize A b ≤ n`. -/
theorem minNonnegSupportSize_le_cols {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hb : b ∈ intCone A) : minNonnegSupportSize A b ≤ n := by
  obtain ⟨x, hx_nonneg, rfl⟩ := hb
  exact (minNonnegSupportSize_le_of_mulVec_eq hx_nonneg rfl).trans (zeroNorm_le x)

/-- For any `m × n` integer matrix `A` with `‖A‖ ≤ t` and any `b ∈ intCone A`, the minimum
nonnegative support size is at most `(2 * t + 1) ^ m`. -/
theorem minNonnegSupportSize_le_pow_of_norm_le {t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) {b : Fin m → ℤ} (hb : b ∈ intCone A) :
    minNonnegSupportSize A b ≤ (2 * t + 1) ^ m := by
  obtain ⟨x, hx_nonneg, hx, hmin⟩ :=
    exists_nonneg_mulVec_eq_and_zeroNorm_eq_minNonnegSupportSize hb
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hinj : Set.InjOn A.col S := by
    intro j₁ hj₁ j₂ hj₂ hcol
    by_contra hne
    let x' : Fin n → ℤ := x + x j₂ • (Pi.single j₁ 1 - Pi.single j₂ 1)
    have hx'_nonneg (j : Fin n) : 0 ≤ x' j := by
      by_cases hj₂_eq : j = j₂
      · subst hj₂_eq
        simp [x', Pi.single_eq_of_ne' hne]
      · by_cases hj₁_eq : j = j₁
        · subst hj₁_eq
          have hnn := add_nonneg (hx_nonneg j) (hx_nonneg j₂)
          simpa [x', Pi.single_eq_of_ne hj₂_eq] using hnn
        · simpa [x', Pi.single_eq_of_ne hj₁_eq, Pi.single_eq_of_ne hj₂_eq] using hx_nonneg j
    have hx' : A *ᵥ x' = b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one, hcol, sub_self, smul_zero, add_zero, hx]
    have hcard_lt : zeroNorm x' < zeroNorm x :=
      (Finset.card_le_card (filter_add_single_sub_subset_erase x hj₁ hne)).trans_lt
        (Finset.card_erase_lt_of_mem hj₂)
    exact (hcard_lt.trans_eq hmin).not_ge (minNonnegSupportSize_le_of_mulVec_eq hx'_nonneg hx')
  have hsub : S.image A.col ⊆ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(t : ℤ)) (t : ℤ) :=
    Finset.image_subset_iff.mpr fun j _ ↦ mem_int_box_of_norm_le hA j
  calc
    minNonnegSupportSize A b = S.card := hmin.symm
    _ = (S.image A.col).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(t : ℤ)) (t : ℤ)).card :=
      Finset.card_le_card hsub
    _ = (2 * t + 1) ^ m := card_int_box m t

end ConesAndHilbertBasis

section NonnegMaxMinSupport

/-- The worst-case minimum nonnegative support size `g(m, t)` over all `m`-row integer matrices
`A` with `‖A‖ ≤ t` and vectors `b ∈ intCone A`. -/
noncomputable def nonnegMaxMinSupport (m t : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
    ‖A‖ ≤ (t : ℝ) ∧ b ∈ intCone A ∧ minNonnegSupportSize A b = k}

/-- Definitional unfolding of `nonnegMaxMinSupport`. -/
theorem nonnegMaxMinSupport_def (m t : ℕ) :
    nonnegMaxMinSupport m t =
      sSup {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
        ‖A‖ ≤ (t : ℝ) ∧ b ∈ intCone A ∧ minNonnegSupportSize A b = k} := by
  rfl

/-- The defining set of `nonnegMaxMinSupport m t` is bounded above (by `(2 * t + 1) ^ m`). -/
theorem bddAbove_nonnegMaxMinSupport_set (m t : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ b ∈ intCone A ∧ minNonnegSupportSize A b = k} :=
  ⟨(2 * t + 1) ^ m, by
    rintro _ ⟨n, A, b, hA, hb, rfl⟩
    exact minNonnegSupportSize_le_pow_of_norm_le hA hb⟩

/-- Explicit finiteness bound `g(m, t) ≤ (2 * t + 1) ^ m`. -/
theorem nonnegMaxMinSupport_le_pow (m t : ℕ) : nonnegMaxMinSupport m t ≤ (2 * t + 1) ^ m := by
  have hne : ({k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ b ∈ intCone A ∧ minNonnegSupportSize A b = k}).Nonempty :=
    ⟨0, 0, 0, 0, by simp, zero_mem_intCone _, minNonnegSupportSize_zero _⟩
  exact csSup_le hne fun _ ⟨_, _, _, hA, hb, hEq⟩ ↦
    hEq ▸ minNonnegSupportSize_le_pow_of_norm_le hA hb

/-- For any `m × n` integer matrix `A` with `‖A‖ ≤ t` and `b ∈ intCone A`,
`minNonnegSupportSize A b ≤ nonnegMaxMinSupport m t`. -/
theorem minNonnegSupportSize_le_nonnegMaxMinSupport {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) {b : Fin m → ℤ} (hb : b ∈ intCone A) :
    minNonnegSupportSize A b ≤ nonnegMaxMinSupport m t :=
  le_csSup (bddAbove_nonnegMaxMinSupport_set m t) ⟨n, A, b, hA, hb, rfl⟩

/-- There exists a triple `(n, A, b)` with `‖A‖ ≤ t` and `b ∈ intCone A` attaining
`minNonnegSupportSize A b = nonnegMaxMinSupport m t`. -/
theorem exists_minNonnegSupportSize_eq_nonnegMaxMinSupport (m t : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ b ∈ intCone A ∧ minNonnegSupportSize A b = nonnegMaxMinSupport m t := by
  have hne : ({k : ℕ | ∃ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      ‖A‖ ≤ (t : ℝ) ∧ b ∈ intCone A ∧ minNonnegSupportSize A b = k}).Nonempty :=
    ⟨0, 0, 0, 0, by simp, zero_mem_intCone _, minNonnegSupportSize_zero _⟩
  exact Nat.sSup_mem hne (bddAbove_nonnegMaxMinSupport_set m t)

/-- The worst-case minimum support size for general integer solutions is bounded above by the
worst-case minimum support size for nonnegative integer solutions: `h(m, t) ≤ g(m, t)`. -/
theorem maxMinSupport_le_nonnegMaxMinSupport (m t : ℕ) :
    maxMinSupport m t ≤ nonnegMaxMinSupport m t := by
  obtain ⟨n, A, hA, hA_eq⟩ := exists_matrix_integerLinearRank_eq_maxMinSupport m t
  obtain ⟨_, ⟨x₀, rfl⟩, hb_eq⟩ := exists_mem_colLattice_minSupportSize_eq A
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let A' : Matrix (Fin m) (Fin (n + n)) ℤ := (Matrix.fromCols A (-A)).submatrix id e
  have hA'_norm : ‖A'‖ ≤ (t : ℝ) := by
    rw [norm_int_matrix_le_nat_iff] at hA ⊢
    intro i j
    rcases hp : e j with j₀ | j₀
    · simpa [A', hp] using hA i j₀
    · simpa [A', hp] using hA i j₀
  have hmul_A' (y : Fin (n + n) → ℤ) :
      A' *ᵥ y = A *ᵥ (fun j ↦ y (e.symm (Sum.inl j))) -
        A *ᵥ (fun j ↦ y (e.symm (Sum.inr j))) := by
    have h1 : A' *ᵥ y = Matrix.fromCols A (-A) *ᵥ (y ∘ e.symm) := by
      ext i
      simp only [A', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact (e.symm.sum_comp
        (fun s ↦ Matrix.fromCols A (-A) i (e s) * y s)).symm.trans (by simp)
    rw [h1, Matrix.fromCols_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]
    rfl
  have hb_cone : A *ᵥ x₀ ∈ intCone A' := by
    let y₀ : Fin (n + n) → ℤ :=
      Sum.elim (fun j ↦ max (x₀ j) 0) (fun j ↦ max (-x₀ j) 0) ∘ e
    refine ⟨y₀, fun k ↦ ?_, ?_⟩
    · rcases hp : e k with j | j <;> simp [y₀, hp]
    · rw [hmul_A', ← Matrix.mulVec_sub]
      congr 1
      ext j
      simp only [y₀, Pi.sub_apply, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl,
        Sum.elim_inr]
      omega
  obtain ⟨y, _, hy, hy_min⟩ := exists_nonneg_mulVec_eq_and_zeroNorm_eq_minNonnegSupportSize hb_cone
  let u : Fin n → ℤ := fun j ↦ y (e.symm (Sum.inl j))
  let v : Fin n → ℤ := fun j ↦ y (e.symm (Sum.inr j))
  have huv : A *ᵥ (u - v) = A *ᵥ x₀ := by
    rw [Matrix.mulVec_sub, ← hmul_A', hy]
  have hzn_le : zeroNorm (u - v) ≤ zeroNorm y := by
    let f : Fin n → Fin (n + n) := fun j ↦ e.symm (if u j ≠ 0 then Sum.inl j else Sum.inr j)
    have hf_inj : Function.Injective f := by
      have hproj (j : Fin n) :
          Sum.elim id id (if u j ≠ 0 then Sum.inl j else Sum.inr j) = j := by
        split_ifs <;> rfl
      intro j₁ j₂ hfj
      rw [← hproj j₁, ← hproj j₂]
      exact congrArg (Sum.elim id id) (e.symm.injective hfj)
    have hsub : (Finset.univ.filter fun j ↦ (u - v) j ≠ 0).map ⟨f, hf_inj⟩ ⊆
        Finset.univ.filter fun k ↦ y k ≠ 0 := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have hj_ne : u j - v j ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases huj : u j ≠ 0
      · simp [f, huj, u]
      · push Not at huj
        have hvj : v j ≠ 0 := fun hv₀ ↦ hj_ne (by rw [huj, hv₀, sub_self])
        simp [f, huj, v, hvj]
    simpa [zeroNorm] using Finset.card_le_card hsub
  calc
    maxMinSupport m t = minSupportSize A (A *ᵥ x₀) := (hb_eq.trans hA_eq).symm
    _ ≤ zeroNorm (u - v) := minSupportSize_le_of_mulVec_eq huv
    _ ≤ zeroNorm y := hzn_le
    _ = minNonnegSupportSize A' (A *ᵥ x₀) := hy_min
    _ ≤ nonnegMaxMinSupport m t := minNonnegSupportSize_le_nonnegMaxMinSupport hA'_norm hb_cone

end NonnegMaxMinSupport

/-! ### Integral independence -/

section IntegralIndependence

variable {m n : ℕ}

/-- A family of `n` integer vectors `a : Fin n → Fin m → ℤ` is integrally dependent if one of its
vectors is an integer linear combination of the remaining vectors. -/
def IsIntegrallyDependent (a : Fin n → Fin m → ℤ) : Prop :=
  ∃ (k : Fin n) (μ : Fin n → ℤ), a k = ∑ i ∈ Finset.univ.erase k, μ i • a i

/-- Definitional unfolding of `IsIntegrallyDependent`. -/
theorem isIntegrallyDependent_def (a : Fin n → Fin m → ℤ) :
    IsIntegrallyDependent a =
      (∃ (k : Fin n) (μ : Fin n → ℤ), a k = ∑ i ∈ Finset.univ.erase k, μ i • a i) := by
  rfl

/-- A family `a` is integrally dependent if and only if some `a k` is an integer linear combination
of the remaining vectors. -/
@[simp, grind =]
theorem isIntegrallyDependent_iff {a : Fin n → Fin m → ℤ} :
    IsIntegrallyDependent a ↔
      ∃ (k : Fin n) (μ : Fin n → ℤ), a k = ∑ i ∈ Finset.univ.erase k, μ i • a i := by
  rfl

/-- A family of `n` integer vectors `a : Fin n → Fin m → ℤ` is integrally independent if it is not
integrally dependent. -/
def IsIntegrallyIndependent (a : Fin n → Fin m → ℤ) : Prop :=
  ¬ IsIntegrallyDependent a

/-- Definitional unfolding of `IsIntegrallyIndependent`. -/
theorem isIntegrallyIndependent_def (a : Fin n → Fin m → ℤ) :
    IsIntegrallyIndependent a = ¬ IsIntegrallyDependent a := by
  rfl

/-- A family `a` is integrally independent if and only if no `a k` is an integer linear combination
of the remaining vectors. -/
@[simp, grind =]
theorem isIntegrallyIndependent_iff {a : Fin n → Fin m → ℤ} :
    IsIntegrallyIndependent a ↔
      ∀ (k : Fin n) (μ : Fin n → ℤ), a k ≠ ∑ i ∈ Finset.univ.erase k, μ i • a i := by
  simp [IsIntegrallyIndependent]

/-- An integer matrix `A` is integrally independent if its column family `A.col` is integrally
independent. -/
def IsIntegrallyIndependentMatrix (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsIntegrallyIndependent A.col

/-- Definitional unfolding of `IsIntegrallyIndependentMatrix`. -/
theorem isIntegrallyIndependentMatrix_def (A : Matrix (Fin m) (Fin n) ℤ) :
    IsIntegrallyIndependentMatrix A = IsIntegrallyIndependent A.col := by
  rfl

/-- A matrix `A` is integrally independent if and only if its column family `A.col` is integrally
independent. -/
@[simp, grind =]
theorem isIntegrallyIndependentMatrix_iff {A : Matrix (Fin m) (Fin n) ℤ} :
    IsIntegrallyIndependentMatrix A ↔ IsIntegrallyIndependent A.col := by
  rfl

/-- An integer matrix `A` has integrally independent columns if and only if no integer vector in
the null space of `A` has a coordinate equal to `1`. -/
theorem isIntegrallyIndependentMatrix_iff_ker_one_eq_empty {A : Matrix (Fin m) (Fin n) ℤ} :
    IsIntegrallyIndependentMatrix A ↔
      {x : Fin n → ℤ | A *ᵥ x = 0 ∧ ∃ j : Fin n, x j = 1} = ∅ := by
  rw [isIntegrallyIndependentMatrix_iff, isIntegrallyIndependent_iff,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x ⟨hx, k, hxk⟩ ↦ ?_, fun h k μ hk ↦ ?_⟩
  · have hsum : x k • A.col k + ∑ i ∈ Finset.univ.erase k, x i • A.col i = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ x i • A.col i) (Finset.mem_univ k),
        ← mulVec_eq_sum_col, hx]
    rw [hxk, one_smul, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    exact h k (-x) (by simpa [neg_smul] using hsum)
  · let x : Fin n → ℤ := fun i ↦ if i = k then 1 else -μ i
    refine h x ⟨?_, k, by simp [x]⟩
    rw [mulVec_eq_sum_col,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ x i • A.col i) (Finset.mem_univ k)]
    have herase : (∑ i ∈ Finset.univ.erase k, x i • A.col i) =
        -∑ i ∈ Finset.univ.erase k, μ i • A.col i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [x, Finset.ne_of_mem_erase hi]
    have hxk : x k • A.col k = A.col k := by simp [x]
    rw [hxk, herase, hk, add_neg_cancel]

/-- An integer matrix `A` has integrally independent columns if and only if there exists a lattice
vector `b ∈ colLattice A` such that every integer solution to `A *ᵥ x = b` has full support size
`n`. -/
theorem isIntegrallyIndependentMatrix_iff_exists_forall_zeroNorm_eq
    {A : Matrix (Fin m) (Fin n) ℤ} :
    IsIntegrallyIndependentMatrix A ↔
      ∃ b ∈ colLattice A, ∀ x : Fin n → ℤ, A *ᵥ x = b → zeroNorm x = n := by
  rw [isIntegrallyIndependentMatrix_iff_ker_one_eq_empty, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun ⟨_, ⟨x', rfl⟩, hb⟩ z ⟨hz, j, hzj⟩ ↦ ?_⟩
  · let x₁ : Fin n → ℤ := fun _ ↦ 1
    refine ⟨A *ᵥ x₁, ⟨x₁, rfl⟩, fun x hx ↦ zeroNorm_eq_card_iff.mpr fun j hxj ↦ ?_⟩
    refine h (x₁ - x) ⟨by rw [Matrix.mulVec_sub, hx, sub_self], j, ?_⟩
    simp [x₁, hxj]
  · let x : Fin n → ℤ := x' - x' j • z
    have hx : A *ᵥ x = A *ᵥ x' := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hz, smul_zero, sub_zero]
    have hxj : x j = 0 := by simp [x, hzj]
    exact zeroNorm_eq_card_iff.mp (hb x hx) j hxj

/-- Three-way characterization of integral independence of the columns of `A`:
(1) `A` is integrally independent;
(2) there exists `b ∈ colLattice A` whose integer preimages all have support size `n`;
(3) no integer vector in `ker A` has an entry equal to `1`. -/
theorem isIntegrallyIndependentMatrix_tfae (A : Matrix (Fin m) (Fin n) ℤ) :
    List.TFAE [IsIntegrallyIndependentMatrix A,
      ∃ b ∈ colLattice A, ∀ x : Fin n → ℤ, A *ᵥ x = b → zeroNorm x = n,
      {x : Fin n → ℤ | A *ᵥ x = 0 ∧ ∃ j : Fin n, x j = 1} = ∅] := by
  tfae_have 1 ↔ 2 := isIntegrallyIndependentMatrix_iff_exists_forall_zeroNorm_eq
  tfae_have 1 ↔ 3 := isIntegrallyIndependentMatrix_iff_ker_one_eq_empty
  tfae_finish

/-- Restricting `A` to a subset of columns containing the support of `x` preserves the product
`A *ᵥ x`. -/
theorem submatrix_mulVec_comp_of_support_subset {k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {x : Fin n → ℤ} {e : Fin k ↪ Fin n} (he : {j : Fin n | x j ≠ 0} ⊆ Set.range e) :
    A.submatrix id e *ᵥ (x ∘ e) = A *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ ?_) (fun _ ↦ rfl)
  have hxj : x j = 0 := by
    by_contra hne
    exact hj (he hne)
  simp [hxj]

/-- If `A *ᵥ x = b` and the support of `x` is contained in `Set.range e`, then `b` belongs to the
column lattice of `A.submatrix id e`. -/
theorem mem_colLattice_submatrix_of_mulVec_eq {k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {x : Fin n → ℤ} {b : Fin m → ℤ} (hx : A *ᵥ x = b) {e : Fin k ↪ Fin n}
    (he : {j : Fin n | x j ≠ 0} ⊆ Set.range e) :
    b ∈ colLattice (A.submatrix id e) :=
  ⟨x ∘ e, (submatrix_mulVec_comp_of_support_subset he).trans hx⟩

/-- If `A *ᵥ x = b` is a minimum-support integer solution (`zeroNorm x = minSupportSize A b`) and
`e : Fin k ↪ Fin n` enumerates the support `{j | x j ≠ 0}`, then the column submatrix
`A.submatrix id e` is integrally independent. -/
theorem isIntegrallyIndependentMatrix_submatrix_of_minSupportSize {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {x : Fin n → ℤ} {b : Fin m → ℤ} (hx : A *ᵥ x = b)
    (hmin : zeroNorm x = minSupportSize A b) {e : Fin k ↪ Fin n}
    (he : Set.range e = {j : Fin n | x j ≠ 0}) :
    IsIntegrallyIndependentMatrix (A.submatrix id e) := by
  have hb_mem : b ∈ colLattice (A.submatrix id e) :=
    mem_colLattice_submatrix_of_mulVec_eq hx he.symm.subset
  refine isIntegrallyIndependentMatrix_iff_exists_forall_zeroNorm_eq.mpr ⟨b, hb_mem, ?_⟩
  have hk : k = zeroNorm x := by
    have hmap : Finset.univ.map e = Finset.univ.filter fun j ↦ x j ≠ 0 := by
      ext j
      simpa using Set.ext_iff.mp he j
    simpa [zeroNorm] using congrArg Finset.card hmap
  intro y hy
  let y' : Fin n → ℤ := ∑ l : Fin k, y l • Pi.single (e l) 1
  have hy'_mul : A *ᵥ y' = b := by
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
    rw [← hy, mulVec_eq_sum_col]
    rfl
  have hy'_apply (l : Fin k) : y' (e l) = y l := by
    simp [y', Pi.single_apply, e.injective.eq_iff]
  have hy'_outside {j : Fin n} (hj : j ∉ Set.range e) : y' j = 0 := by
    simp only [y', Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : e l ≠ j := fun hEq ↦ hj ⟨l, hEq⟩
    simp [Pi.single_eq_of_ne' hne]
  have hzn_eq : zeroNorm y' = zeroNorm y := by
    have hmap : (Finset.univ.filter fun l ↦ y l ≠ 0).map e =
        Finset.univ.filter fun j ↦ y' j ≠ 0 := by
      ext j
      rw [Finset.mem_map, Finset.mem_filter]
      refine ⟨?_, fun ⟨_, hj_ne⟩ ↦ ?_⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨Finset.mem_univ _, by rw [hy'_apply]; exact (Finset.mem_filter.mp hl).2⟩
      · have hj_mem : j ∈ Set.range e := by
          by_contra hnot
          exact hj_ne (hy'_outside hnot)
        obtain ⟨l, rfl⟩ := hj_mem
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, by rwa [hy'_apply] at hj_ne⟩, rfl⟩
    simpa [zeroNorm] using (congrArg Finset.card hmap).symm
  refine le_antisymm (zeroNorm_le y) ?_
  calc
    k = zeroNorm x := hk
    _ = minSupportSize A b := hmin
    _ ≤ zeroNorm y' := minSupportSize_le_of_mulVec_eq hy'_mul
    _ = zeroNorm y := hzn_eq

/-- Every vector `b ∈ colLattice A` lies in the column lattice of an integrally independent column
submatrix of `A` having `minSupportSize A b` columns. -/
theorem exists_isIntegrallyIndependentMatrix_submatrix_of_mem_colLattice
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} (hb : b ∈ colLattice A) :
    ∃ e : Fin (minSupportSize A b) ↪ Fin n,
      IsIntegrallyIndependentMatrix (A.submatrix id e) ∧
        b ∈ colLattice (A.submatrix id e) := by
  obtain ⟨x, hx, hmin⟩ := exists_mulVec_eq_and_zeroNorm_eq_minSupportSize hb
  let e : Fin (minSupportSize A b) ↪ Fin n :=
    (Finset.equivFinOfCardEq hmin).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : Set.range e = {j : Fin n | x j ≠ 0} := by
    ext j
    simp [e]
  exact ⟨e, isIntegrallyIndependentMatrix_submatrix_of_minSupportSize hx hmin he,
    mem_colLattice_submatrix_of_mulVec_eq hx he.symm.subset⟩

end IntegralIndependence

end Papers.arxiv_2307_08826
