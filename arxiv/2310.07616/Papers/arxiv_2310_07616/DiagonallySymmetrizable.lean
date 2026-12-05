module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Patel, Patrick De Leenheer, "On the
   spectral radius properties of a key matrix in periodic impulse control", arXiv:2310.07616,
   https://arxiv.org/abs/2310.07616. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Sign

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Diagonally Symmetrizable Matrices and Spectral Reality

Formalization of the definitions and preliminaries on diagonally symmetrizable, sign-symmetric,
and tridiagonal real matrices from Patel and De Leenheer, *On the spectral radius properties of a
key matrix in periodic impulse control* (`arXiv:2310.07616`), together with the McKee–Smyth cycle
characterization, openness and low-dimensional (`2 × 2` and `3 × 3`) genericity properties, and
spectral reality and largest-eigenvalue interfaces for diagonally symmetrizable matrices.

## Main declarations

* `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_iff_exists_diagonal_ne_zero`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_iff_exists_pos_diagonal`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_iff_balance`,
  `Papers.arxiv_2310_07616.IsSymm.isDiagonallySymmetrizable`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.transpose`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.diag_eq_symm`:
  diagonal symmetrizability, positivity reduction, detailed-balance equations, transpose
  invariance, and diagonal entry preservation.
* `Papers.arxiv_2310_07616.IsSignSymmetric`,
  `Papers.arxiv_2310_07616.SatisfiesCycleCondition`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_iff_isSignSymmetric_and_cycle`:
  sign symmetry, the McKee–Smyth cycle condition, and the spanning-walk characterization of
  diagonal symmetrizability.
* `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_of_isSignSymmetric_of_isTridiagonal`:
  every sign-symmetric tridiagonal matrix is diagonally symmetrizable.
* `Papers.arxiv_2310_07616.IsStrictlyCooperative`,
  `Papers.arxiv_2310_07616.IsStrictlyCompetitive`,
  `Papers.arxiv_2310_07616.isOpen_isStrictlyCooperative`,
  `Papers.arxiv_2310_07616.isOpen_isStrictlyCompetitive`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_fin_two_of_isSignSymmetric`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_fin_three_iff`,
  `Papers.arxiv_2310_07616.exists_dist_lt_not_isDiagonallySymmetrizable_fin_three`,
  `Papers.arxiv_2310_07616.dense_not_isDiagonallySymmetrizable_fin_three`,
  `Papers.arxiv_2310_07616.interior_isDiagonallySymmetrizable_fin_three`:
  openness of strict cooperativity and competitiveness, universal diagonal symmetrizability of
  `2 × 2` sign-symmetric matrices, and `3 × 3` cycle equivalence and non-genericity.
* `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.exists_pos_diag_symm`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.charpoly_eq`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.spectrum_complex_subset_real`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.mem_spectrum_complex_iff`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.mem_spectrum_real_iff`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.nonempty_spectrum_real`,
  `Papers.arxiv_2310_07616.largestEigenvalue`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.largestEigenvalue_mem_spectrum_real`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.le_largestEigenvalue_of_mem_spectrum_real`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.diag_le_largestEigenvalue`,
  `Papers.arxiv_2310_07616.IsDiagonallySymmetrizable.eigenvalues_ne_zero_of_isUnit`:
  positive-diagonal Hermitian conjugation preserving the characteristic polynomial, reality of the
  complex spectrum, largest-eigenvalue API, and diagonal/nonsingularity spectral consequences.

## Source correspondence

Corresponds to Section 2.2 (Definitions and Preliminaries) and the spectral properties of
diagonally symmetrizable matrices in Section 3 of `Manuscript_arXiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix SimpleGraph

namespace Papers.arxiv_2310_07616

/-! ### 1. Diagonally Symmetrizable Matrices and Detailed Balance -/

section Definitions

variable {N : ℕ}

/-- A real `N × N` matrix `A` is *diagonally symmetrizable* if there exists a real, invertible
diagonal matrix `T` such that `T⁻¹ * A * T` is symmetric. -/
def IsDiagonallySymmetrizable (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ T : Matrix (Fin N) (Fin N) ℝ, (∀ i j, i ≠ j → T i j = 0) ∧ IsUnit T ∧ (T⁻¹ * A * T).IsSymm

/-- Definitional unfolding of `IsDiagonallySymmetrizable`. -/
theorem isDiagonallySymmetrizable_def (A : Matrix (Fin N) (Fin N) ℝ) :
    IsDiagonallySymmetrizable A ↔
      ∃ T : Matrix (Fin N) (Fin N) ℝ,
        (∀ i j, i ≠ j → T i j = 0) ∧ IsUnit T ∧ (T⁻¹ * A * T).IsSymm := Iff.rfl

/-- Simplification characterization of `IsDiagonallySymmetrizable`. -/
@[simp, grind =]
theorem isDiagonallySymmetrizable_iff {A : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagonallySymmetrizable A ↔
      ∃ T : Matrix (Fin N) (Fin N) ℝ,
        (∀ i j, i ≠ j → T i j = 0) ∧ IsUnit T ∧ (T⁻¹ * A * T).IsSymm := Iff.rfl

/-- Diagonal symmetrizability is equivalent to conjugation by `Matrix.diagonal t` with all
entries `t i ≠ 0`. -/
theorem isDiagonallySymmetrizable_iff_exists_diagonal_ne_zero {A : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagonallySymmetrizable A ↔
      ∃ t : Fin N → ℝ, (∀ i, t i ≠ 0) ∧ ((diagonal t)⁻¹ * A * diagonal t).IsSymm := by
  constructor
  · rintro ⟨T, hTdiag, hTunit, hTsym⟩
    have hdiag : diagonal (Matrix.diag T) = T := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hTdiag i j hij]
    refine ⟨Matrix.diag T, fun i ↦ ?_, ?_⟩
    · have hunit : IsUnit (Matrix.diag T) := Matrix.isUnit_diagonal.mp (hdiag.symm ▸ hTunit)
      exact (Pi.isUnit_iff.mp hunit i).ne_zero
    · rw [hdiag]; exact hTsym
  · rintro ⟨t, ht, hsym⟩
    refine ⟨diagonal t, fun i j hij ↦ diagonal_apply_ne t hij, ?_, hsym⟩
    exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (ht i))

private lemma diag_conj_apply {A : Matrix (Fin N) (Fin N) ℝ} {t : Fin N → ℝ}
    (ht : ∀ i, t i ≠ 0) (i j : Fin N) :
    ((diagonal t)⁻¹ * A * diagonal t) i j = (t i)⁻¹ * A i j * t j := by
  have hinv : (diagonal t)⁻¹ = diagonal (fun k ↦ (t k)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext k
      exact mul_inv_cancel₀ (ht k))
  rw [hinv]
  change (diagonal (fun k ↦ (t k)⁻¹) * A * diagonal t) i j = (t i)⁻¹ * A i j * t j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A diagonal similarity transformation preserves the diagonal entries of `A`. -/
theorem IsDiagonallySymmetrizable.diag_eq_symm {A : Matrix (Fin N) (Fin N) ℝ}
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0) (i : Fin N) :
    ((diagonal t)⁻¹ * A * diagonal t) i i = A i i := by
  rw [diag_conj_apply ht i i, mul_right_comm, inv_mul_cancel₀ (ht i), one_mul]

/-- Diagonal symmetrizability is equivalent to the detailed-balance equations
`A i j = A j i * (t i / t j) ^ 2` for some nowhere-vanishing vector `t`. -/
theorem isDiagonallySymmetrizable_iff_balance {A : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagonallySymmetrizable A ↔
      ∃ t : Fin N → ℝ, (∀ i, t i ≠ 0) ∧ ∀ i j, i ≠ j → A i j = A j i * (t i / t j) ^ 2 := by
  rw [isDiagonallySymmetrizable_iff_exists_diagonal_ne_zero]
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [Matrix.IsSymm.ext_iff]
  constructor
  · intro h i j _
    have hij := h j i
    rw [diag_conj_apply ht i j, diag_conj_apply ht j i] at hij
    have hti : t i ≠ 0 := ht i
    have htj : t j ≠ 0 := ht j
    field_simp at hij ⊢
    linarith
  · intro h i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hbal := h j i (Ne.symm hij)
      rw [diag_conj_apply ht j i, diag_conj_apply ht i j, hbal]
      have hti : t i ≠ 0 := ht i
      have htj : t j ≠ 0 := ht j
      field_simp

/-- Replacing any nowhere-vanishing diagonal scaling `t` that symmetrizes `A` with `fun i ↦ |t i|`
also symmetrizes `A`. -/
theorem IsDiagonallySymmetrizable.abs_diagonal_symm {A : Matrix (Fin N) (Fin N) ℝ}
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0) (hsym : ((diagonal t)⁻¹ * A * diagonal t).IsSymm) :
    ((diagonal (fun i ↦ |t i|))⁻¹ * A * diagonal (fun i ↦ |t i|)).IsSymm := by
  have hpos : ∀ i, 0 < |t i| := fun i ↦ abs_pos.mpr (ht i)
  rw [Matrix.IsSymm.ext_iff] at hsym ⊢
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hti : t i ≠ 0 := ht i
    have htj : t j ≠ 0 := ht j
    have hij_sym := hsym j i
    rw [diag_conj_apply ht i j, diag_conj_apply ht j i] at hij_sym
    rw [diag_conj_apply (fun k ↦ (hpos k).ne') j i, diag_conj_apply (fun k ↦ (hpos k).ne') i j]
    have hbal : A i j = A j i * (t i / t j) ^ 2 := by
      field_simp at hij_sym ⊢
      linarith
    have hsq : (t i / t j) ^ 2 = (|t i| / |t j|) ^ 2 := by rw [← abs_div, sq_abs]
    rw [hbal, hsq]
    have hati : |t i| ≠ 0 := (hpos i).ne'
    have hatj : |t j| ≠ 0 := (hpos j).ne'
    field_simp

/-- Replacing a diagonal scaling `t` by its entrywise absolute value shows that diagonal
symmetrizability is equivalent to conjugation by a strictly positive diagonal matrix. -/
theorem isDiagonallySymmetrizable_iff_exists_pos_diagonal {A : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagonallySymmetrizable A ↔
      ∃ t : Fin N → ℝ, (∀ i, 0 < t i) ∧ ((diagonal t)⁻¹ * A * diagonal t).IsSymm := by
  constructor
  · intro hA
    obtain ⟨t, ht, hsym⟩ := isDiagonallySymmetrizable_iff_exists_diagonal_ne_zero.mp hA
    exact ⟨fun i ↦ |t i|, fun i ↦ abs_pos.mpr (ht i),
      IsDiagonallySymmetrizable.abs_diagonal_symm ht hsym⟩
  · rintro ⟨t, ht, hsym⟩
    exact isDiagonallySymmetrizable_iff_exists_diagonal_ne_zero.mpr ⟨t, fun i ↦ (ht i).ne', hsym⟩

/-- Every symmetric real matrix is diagonally symmetrizable. -/
theorem IsSymm.isDiagonallySymmetrizable {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    IsDiagonallySymmetrizable A := by
  refine isDiagonallySymmetrizable_iff_exists_diagonal_ne_zero.mpr
    ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_⟩
  simpa using hA

/-- Diagonal symmetrizability is invariant under transposition. -/
theorem IsDiagonallySymmetrizable.transpose {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDiagonallySymmetrizable A) : IsDiagonallySymmetrizable Aᵀ := by
  rw [isDiagonallySymmetrizable_iff_balance] at hA ⊢
  obtain ⟨t, ht, hbal⟩ := hA
  refine ⟨fun i ↦ (t i)⁻¹, fun i ↦ inv_ne_zero (ht i), fun i j hij ↦ ?_⟩
  have h1 := hbal j i (Ne.symm hij)
  have hti : t i ≠ 0 := ht i
  have htj : t j ≠ 0 := ht j
  simp only [Matrix.transpose_apply]
  rw [h1]
  field_simp

end Definitions

/-! ### 2. Sign Symmetry and the Cycle Condition -/

section SignAndCycle

variable {N : ℕ}

/-- A real `N × N` matrix `A` is *sign-symmetric* if `Real.sign (A i j) = Real.sign (A j i)` for
all off-diagonal index pairs `i ≠ j`. -/
def IsSignSymmetric (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Real.sign (A i j) = Real.sign (A j i)

/-- Definitional unfolding of `IsSignSymmetric`. -/
theorem isSignSymmetric_def (A : Matrix (Fin N) (Fin N) ℝ) :
    IsSignSymmetric A ↔ ∀ i j : Fin N, i ≠ j → Real.sign (A i j) = Real.sign (A j i) := Iff.rfl

/-- Simplification characterization of `IsSignSymmetric`. -/
@[simp, grind =]
theorem isSignSymmetric_iff {A : Matrix (Fin N) (Fin N) ℝ} :
    IsSignSymmetric A ↔ ∀ i j : Fin N, i ≠ j → Real.sign (A i j) = Real.sign (A j i) := Iff.rfl

/-- Sign symmetry expressed in terms of simultaneous vanishing and nonnegative pairwise products. -/
theorem isSignSymmetric_iff_zero_iff_and_mul_nonneg {A : Matrix (Fin N) (Fin N) ℝ} :
    IsSignSymmetric A ↔
      ∀ i j : Fin N, i ≠ j → (A i j = 0 ↔ A j i = 0) ∧ 0 ≤ A i j * A j i := by
  constructor
  · intro h i j hij
    have hs := h i j hij
    refine ⟨?_, ?_⟩
    · rw [← Real.sign_eq_zero_iff, hs, Real.sign_eq_zero_iff]
    · rcases lt_trichotomy (A i j) 0 with hneg | hzero | hpos
      · have hs' : Real.sign (A j i) = -1 := hs.symm.trans (Real.sign_of_neg hneg)
        have hneg2 : A j i < 0 := by
          rcases lt_trichotomy (A j i) 0 with h1 | h2 | h3
          · exact h1
          · rw [h2, Real.sign_zero] at hs'; norm_num at hs'
          · rw [Real.sign_of_pos h3] at hs'; norm_num at hs'
        exact mul_nonneg_of_nonpos_of_nonpos hneg.le hneg2.le
      · simp [hzero]
      · have hs' : Real.sign (A j i) = 1 := hs.symm.trans (Real.sign_of_pos hpos)
        have hpos2 : 0 < A j i := by
          rcases lt_trichotomy (A j i) 0 with h1 | h2 | h3
          · rw [Real.sign_of_neg h1] at hs'; norm_num at hs'
          · rw [h2, Real.sign_zero] at hs'; norm_num at hs'
          · exact h3
        exact mul_nonneg hpos.le hpos2.le
  · intro h i j hij
    obtain ⟨hz, hmul⟩ := h i j hij
    rcases lt_trichotomy (A i j) 0 with hneg | hzero | hpos
    · have hj : A j i < 0 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with h0 | hgt
        · exact hneg.ne (hz.mpr h0.symm)
        · have : A i j * A j i < 0 := mul_neg_of_neg_of_pos hneg hgt
          linarith
      rw [Real.sign_of_neg hneg, Real.sign_of_neg hj]
    · have hj : A j i = 0 := hz.mp hzero
      rw [hzero, hj]
    · have hj : 0 < A j i := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hlt
        · exact hpos.ne' (hz.mpr h0)
        · have : A i j * A j i < 0 := mul_neg_of_pos_of_neg hpos hlt
          linarith
      rw [Real.sign_of_pos hpos, Real.sign_of_pos hj]

/-- Sign symmetry expressed via matching strict positivity and negativity inequalities. -/
theorem isSignSymmetric_iff_lt_iff {A : Matrix (Fin N) (Fin N) ℝ} :
    IsSignSymmetric A ↔
      ∀ i j : Fin N, i ≠ j → (0 < A i j ↔ 0 < A j i) ∧ (A i j < 0 ↔ A j i < 0) := by
  rw [isSignSymmetric_iff_zero_iff_and_mul_nonneg]
  constructor
  · intro h i j hij
    obtain ⟨hz, hmul⟩ := h i j hij
    constructor
    · constructor <;> intro hp
      · rcases lt_trichotomy (A j i) 0 with hneg | h0 | hpos
        · linarith [mul_neg_of_pos_of_neg hp hneg]
        · exact absurd (hz.mpr h0) hp.ne'
        · exact hpos
      · rcases lt_trichotomy (A i j) 0 with hneg | h0 | hpos
        · linarith [mul_neg_of_neg_of_pos hneg hp]
        · exact absurd (hz.mp h0) hp.ne'
        · exact hpos
    · constructor <;> intro hn
      · rcases lt_trichotomy (A j i) 0 with hneg | h0 | hpos
        · exact hneg
        · exact absurd (hz.mpr h0) hn.ne
        · linarith [mul_neg_of_neg_of_pos hn hpos]
      · rcases lt_trichotomy (A i j) 0 with hneg | h0 | hpos
        · exact hneg
        · exact absurd (hz.mp h0) hn.ne
        · linarith [mul_neg_of_pos_of_neg hpos hn]
  · intro h i j hij
    obtain ⟨hp, hn⟩ := h i j hij
    refine ⟨?_, ?_⟩
    · constructor <;> intro h0
      · by_contra hne
        rcases lt_trichotomy (A j i) 0 with hlt | heq | hgt
        · exact absurd (hn.mpr hlt) (by simp [h0])
        · exact hne heq
        · exact absurd (hp.mpr hgt) (by simp [h0])
      · by_contra hne
        rcases lt_trichotomy (A i j) 0 with hlt | heq | hgt
        · exact absurd (hn.mp hlt) (by simp [h0])
        · exact hne heq
        · exact absurd (hp.mp hgt) (by simp [h0])
    · rcases lt_trichotomy (A i j) 0 with hlt | heq | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos hlt.le (hn.mp hlt).le
      · simp [heq]
      · exact mul_nonneg hgt.le (hp.mp hgt).le

/-- Every symmetric real matrix is sign-symmetric. -/
theorem IsSymm.isSignSymmetric {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    IsSignSymmetric A := fun i j _ ↦ by rw [hA.apply i j]

/-- A real `N × N` matrix `A` satisfies the *cycle condition* if along every cycle of distinct
indices `c 0, ..., c (k - 1)`, the forward cyclic edge product equals the reversed cyclic edge
product. -/
def SatisfiesCycleCondition (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ {k : ℕ} (hk : 0 < k) (c : Fin k ↪ Fin N),
    (∏ r : Fin k, A (c r) (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) =
      (∏ r : Fin k, A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r))

/-- Definitional unfolding of `SatisfiesCycleCondition`. -/
theorem satisfiesCycleCondition_def (A : Matrix (Fin N) (Fin N) ℝ) :
    SatisfiesCycleCondition A ↔
      ∀ {k : ℕ} (hk : 0 < k) (c : Fin k ↪ Fin N),
        (∏ r : Fin k, A (c r) (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) =
          (∏ r : Fin k, A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r)) := Iff.rfl

/-- Simplification characterization of `SatisfiesCycleCondition`. -/
@[simp, grind =]
theorem satisfiesCycleCondition_iff {A : Matrix (Fin N) (Fin N) ℝ} :
    SatisfiesCycleCondition A ↔
      ∀ {k : ℕ} (hk : 0 < k) (c : Fin k ↪ Fin N),
        (∏ r : Fin k, A (c r) (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) =
          (∏ r : Fin k, A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r)) := Iff.rfl

/-- Every symmetric real matrix satisfies the cycle condition. -/
theorem IsSymm.satisfiesCycleCondition {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    SatisfiesCycleCondition A := by
  intro k hk c
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact (hA.apply _ _).symm

end SignAndCycle

/-! ### 3. McKee–Smyth Characterization of Diagonally Symmetrizable Matrices -/

section McKeeSmyth

variable {N : ℕ}

/-- Forward direction of the McKee–Smyth characterization: every diagonally symmetrizable matrix
is sign-symmetric and satisfies the cycle condition. -/
theorem IsDiagonallySymmetrizable.isSignSymmetric_and_cycle {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDiagonallySymmetrizable A) :
    IsSignSymmetric A ∧ SatisfiesCycleCondition A := by
  obtain ⟨t, ht, hbal⟩ := isDiagonallySymmetrizable_iff_balance.mp hA
  refine ⟨fun i j hij ↦ ?_, fun {k} hk c ↦ ?_⟩
  · rw [hbal i j hij]
    have hpos : 0 < (t i / t j) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (ht i) (ht j))
    rcases lt_trichotomy (A j i) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hlt hpos), Real.sign_of_neg hlt]
    · simp [heq]
    · rw [Real.sign_of_pos (mul_pos hgt hpos), Real.sign_of_pos hgt]
  · by_cases hk1 : k = 1
    · subst hk1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr : (⟨(r.1 + 1) % 1, Nat.mod_lt _ hk⟩ : Fin 1) = r := by fin_cases r; rfl
      rw [hr]
    · have hk2 : 2 ≤ k := by omega
      have hnext (r : Fin k) : c r ≠ c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩ := by
        intro heq
        have hinj : r = ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩ := c.injective heq
        have hval := congrArg Fin.val hinj
        dsimp only at hval
        by_cases hr1 : r.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hr1] at hval; omega
        · have hge : r.1 + 1 = k := by omega
          rw [hge, Nat.mod_self] at hval
          omega
      have hsq : ∀ r : Fin k,
          A (c r) (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) =
            A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r) *
              (t (c r) / t (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) ^ 2 :=
        fun r ↦ hbal _ _ (hnext r)
      calc
        (∏ r : Fin k, A (c r) (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩))
            = ∏ r : Fin k,
                (A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r) *
                  (t (c r) / t (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) ^ 2) :=
              Finset.prod_congr rfl fun r _ ↦ hsq r
        _ = (∏ r : Fin k, A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r)) *
              ∏ r : Fin k, (t (c r) / t (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) ^ 2 :=
              Finset.prod_mul_distrib
        _ = (∏ r : Fin k, A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r)) * 1 := by
              congr 1
              have hdiv : (∏ r : Fin k, (t (c r) / t (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) ^ 2) =
                  ((∏ r : Fin k, t (c r)) /
                    (∏ r : Fin k, t (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩))) ^ 2 := by
                rw [div_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
                refine Finset.prod_congr rfl fun r _ ↦ ?_
                rw [div_pow]
              rw [hdiv]
              have hshift :
                  (∏ r : Fin k, t (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) =
                    ∏ r : Fin k, t (c r) := by
                let σ : Fin k ≃ Fin k :=
                  { toFun := fun r ↦ ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩
                    invFun := fun r ↦ ⟨(r.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
                    left_inv := fun r ↦ Fin.ext <| by
                      dsimp only
                      rcases Nat.lt_or_ge (r.1 + 1) k with hlt | hge
                      · rw [Nat.mod_eq_of_lt hlt]
                        have hsum : r.1 + 1 + (k - 1) = r.1 + k := by omega
                        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
                      · have hr : r.1 + 1 = k := by omega
                        rw [hr, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
                        omega
                    right_inv := fun r ↦ Fin.ext <| by
                      dsimp only
                      by_cases hr0 : r.1 = 0
                      · have h1 : (r.1 + (k - 1)) % k = k - 1 := by
                          rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
                        rw [h1]
                        have hsum : k - 1 + 1 = k := by omega
                        rw [hsum, Nat.mod_self, hr0]
                      · have hsum : r.1 + (k - 1) = (r.1 - 1) + k := by omega
                        have h1 : (r.1 + (k - 1)) % k = r.1 - 1 := by
                          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        rw [h1]
                        have hsum2 : r.1 - 1 + 1 = r.1 := by omega
                        rw [hsum2, Nat.mod_eq_of_lt r.2] }
                exact Fintype.prod_equiv σ _ (fun r ↦ t (c r)) fun _ ↦ rfl
              rw [hshift, div_self (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ht (c r)), one_pow]
        _ = ∏ r : Fin k, A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r) := mul_one _

private def supportGraph {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma supportGraph_adj_iff {A : Matrix (Fin N) (Fin N) ℝ} (hsign : IsSignSymmetric A)
    {i j : Fin N} : (supportGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  constructor
  · exact fun h ↦ ⟨h.1, h.2.1⟩
  · intro ⟨hne, hnz⟩
    have h0 := (isSignSymmetric_iff_zero_iff_and_mul_nonneg.mp hsign i j hne).1
    exact ⟨hne, hnz, fun hz ↦ hnz (h0.mpr hz)⟩

private noncomputable def walkRatioProd {A : Matrix (Fin N) (Fin N) ℝ} :
    ∀ {u v : Fin N}, (supportGraph A).Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => (A u v / A v u) * walkRatioProd p

private lemma walkRatioProd_pos {A : Matrix (Fin N) (Fin N) ℝ} (hsign : IsSignSymmetric A) :
    ∀ {u v : Fin N} (w : (supportGraph A).Walk u v), 0 < walkRatioProd w
  | _, _, .nil => one_pos
  | u, _, .cons (v := v) hadj p => by
      have hmul : 0 ≤ A u v * A v u :=
        (isSignSymmetric_iff_zero_iff_and_mul_nonneg.mp hsign u v hadj.1).2
      have hdiv_nonneg : 0 ≤ A u v / A v u := by
        rw [div_nonneg_iff]
        by_cases hu : 0 ≤ A u v
        · left
          refine ⟨hu, ?_⟩
          rcases lt_trichotomy (A v u) 0 with hv_neg | hv_zero | hv_pos
          · rcases eq_or_lt_of_le hu with hu0 | hu_pos
            · exact False.elim (hadj.2.1 hu0.symm)
            · exact False.elim ((mul_neg_of_pos_of_neg hu_pos hv_neg).not_ge hmul)
          · exact hv_zero.ge
          · exact hv_pos.le
        · right
          push Not at hu
          refine ⟨hu.le, ?_⟩
          rcases lt_trichotomy (A v u) 0 with hv_neg | hv_zero | hv_pos
          · exact hv_neg.le
          · exact hv_zero.le
          · exact False.elim ((mul_neg_of_neg_of_pos hu hv_pos).not_ge hmul)
      have hdiv_ne : A u v / A v u ≠ 0 := div_ne_zero hadj.2.1 hadj.2.2
      exact mul_pos (lt_of_le_of_ne hdiv_nonneg hdiv_ne.symm) (walkRatioProd_pos hsign p)

private lemma walkRatioProd_append {A : Matrix (Fin N) (Fin N) ℝ} :
    ∀ {u v w : Fin N} (p : (supportGraph A).Walk u v) (q : (supportGraph A).Walk v w),
      walkRatioProd (p.append q) = walkRatioProd p * walkRatioProd q
  | _, _, _, .nil, q => by simp [walkRatioProd]
  | u, _, _, .cons hadj p, q => by
      simp only [SimpleGraph.Walk.cons_append, walkRatioProd, walkRatioProd_append p q, mul_assoc]

private lemma walkRatioProd_copy {A : Matrix (Fin N) (Fin N) ℝ} {u v u' v' : Fin N}
    (p : (supportGraph A).Walk u v) (hu : u = u') (hv : v = v') :
    walkRatioProd (p.copy hu hv) = walkRatioProd p := by
  subst hu hv; rfl

private lemma walkRatioProd_reverse {A : Matrix (Fin N) (Fin N) ℝ} :
    ∀ {u v : Fin N} (w : (supportGraph A).Walk u v),
      walkRatioProd w.reverse = (walkRatioProd w)⁻¹
  | _, _, .nil => by simp [walkRatioProd]
  | u, _, .cons (v := v) _ p => by
      rw [SimpleGraph.Walk.reverse_cons, walkRatioProd_append, walkRatioProd_reverse p]
      simp only [walkRatioProd, mul_one, _root_.mul_inv_rev, inv_div]

private lemma walkRatioProd_eq_div_prod_nat {A : Matrix (Fin N) (Fin N) ℝ} :
    ∀ {u v : Fin N} (w : (supportGraph A).Walk u v),
      walkRatioProd w =
        (∏ r ∈ Finset.range w.length, A (w.getVert r) (w.getVert (r + 1))) /
          (∏ r ∈ Finset.range w.length, A (w.getVert (r + 1)) (w.getVert r))
  | _, _, .nil => by simp [walkRatioProd]
  | u, _, .cons (v := v) hadj p => by
      have ih := walkRatioProd_eq_div_prod_nat p
      have hnum : (∏ r ∈ Finset.range (SimpleGraph.Walk.cons hadj p).length,
            A ((SimpleGraph.Walk.cons hadj p).getVert r)
              ((SimpleGraph.Walk.cons hadj p).getVert (r + 1))) =
          A u v * ∏ r ∈ Finset.range p.length, A (p.getVert r) (p.getVert (r + 1)) := by
        rw [SimpleGraph.Walk.length_cons, Finset.prod_range_succ']
        have h0 : (SimpleGraph.Walk.cons hadj p).getVert 0 = u := rfl
        have h1 : (SimpleGraph.Walk.cons hadj p).getVert 1 = v := SimpleGraph.Walk.getVert_zero p
        rw [h0, h1, mul_comm]
        rfl
      have hden : (∏ r ∈ Finset.range (SimpleGraph.Walk.cons hadj p).length,
            A ((SimpleGraph.Walk.cons hadj p).getVert (r + 1))
              ((SimpleGraph.Walk.cons hadj p).getVert r)) =
          A v u * ∏ r ∈ Finset.range p.length, A (p.getVert (r + 1)) (p.getVert r) := by
        rw [SimpleGraph.Walk.length_cons, Finset.prod_range_succ']
        have h0 : (SimpleGraph.Walk.cons hadj p).getVert 0 = u := rfl
        have h1 : (SimpleGraph.Walk.cons hadj p).getVert 1 = v := SimpleGraph.Walk.getVert_zero p
        rw [h0, h1, mul_comm]
        rfl
      rw [walkRatioProd, hnum, hden, ih, div_mul_div_comm]

private lemma walkRatioProd_eq_div_prod {A : Matrix (Fin N) (Fin N) ℝ}
    {u v : Fin N} (w : (supportGraph A).Walk u v) :
    walkRatioProd w =
      (∏ r : Fin w.length, A (w.getVert r.1) (w.getVert (r.1 + 1))) /
        (∏ r : Fin w.length, A (w.getVert (r.1 + 1)) (w.getVert r.1)) := by
  rw [walkRatioProd_eq_div_prod_nat,
    Fin.prod_univ_eq_prod_range (fun r ↦ A (w.getVert r) (w.getVert (r + 1))) w.length,
    Fin.prod_univ_eq_prod_range (fun r ↦ A (w.getVert (r + 1)) (w.getVert r)) w.length]

private lemma prod_forward_ne_zero_of_walk {A : Matrix (Fin N) (Fin N) ℝ} :
    ∀ {u v : Fin N} (w : (supportGraph A).Walk u v),
      (∏ r ∈ Finset.range w.length, A (w.getVert r) (w.getVert (r + 1))) ≠ 0
  | _, _, .nil => by simp
  | u, _, .cons (v := v) hadj p => by
      rw [SimpleGraph.Walk.length_cons, Finset.prod_range_succ']
      have h0 : (SimpleGraph.Walk.cons hadj p).getVert 0 = u := rfl
      have h1 : (SimpleGraph.Walk.cons hadj p).getVert 1 = v := SimpleGraph.Walk.getVert_zero p
      rw [h0, h1]
      exact mul_ne_zero (prod_forward_ne_zero_of_walk p) hadj.2.1

private lemma prod_backward_ne_zero_of_walk {A : Matrix (Fin N) (Fin N) ℝ} :
    ∀ {u v : Fin N} (w : (supportGraph A).Walk u v),
      (∏ r ∈ Finset.range w.length, A (w.getVert (r + 1)) (w.getVert r)) ≠ 0
  | _, _, .nil => by simp
  | u, _, .cons (v := v) hadj p => by
      rw [SimpleGraph.Walk.length_cons, Finset.prod_range_succ']
      have h0 : (SimpleGraph.Walk.cons hadj p).getVert 0 = u := rfl
      have h1 : (SimpleGraph.Walk.cons hadj p).getVert 1 = v := SimpleGraph.Walk.getVert_zero p
      rw [h0, h1]
      exact mul_ne_zero (prod_backward_ne_zero_of_walk p) hadj.2.2

private lemma walkRatioProd_closed_of_isCycle {A : Matrix (Fin N) (Fin N) ℝ}
    (hcyc : SatisfiesCycleCondition A) {u : Fin N} {w : (supportGraph A).Walk u u}
    (hw : w.IsCycle) : walkRatioProd w = 1 := by
  have hk : 0 < w.length := lt_of_lt_of_le (by omega) hw.three_le_length
  let cFun : Fin w.length → Fin N := fun r ↦ w.getVert r.1
  have hcInj : Function.Injective cFun := by
    intro i j hij
    have hi : i.1 ≤ w.length - 1 := Nat.le_sub_one_of_lt i.2
    have hj : j.1 ≤ w.length - 1 := Nat.le_sub_one_of_lt j.2
    exact Fin.ext (hw.getVert_injOn' hi hj hij)
  let c : Fin w.length ↪ Fin N := ⟨cFun, hcInj⟩
  have hcond := hcyc hk c
  have hget : ∀ r : Fin w.length,
      w.getVert (r.1 + 1) = c ⟨(r.1 + 1) % w.length, Nat.mod_lt _ hk⟩ := fun r ↦ by
    by_cases hlt : r.1 + 1 < w.length
    · simp [c, cFun, Nat.mod_eq_of_lt hlt]
    · have hlast : r.1 + 1 = w.length := by omega
      have hmod : (r.1 + 1) % w.length = 0 := by rw [hlast, Nat.mod_self]
      have hidx : (⟨(r.1 + 1) % w.length, Nat.mod_lt _ hk⟩ : Fin w.length) = ⟨0, hk⟩ :=
        Fin.ext hmod
      rw [hidx, hlast]
      change w.getVert w.length = w.getVert 0
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have hnum :
      (∏ r : Fin w.length, A (w.getVert r.1) (w.getVert (r.1 + 1))) =
        ∏ r : Fin w.length, A (c r) (c ⟨(r.1 + 1) % w.length, Nat.mod_lt _ hk⟩) :=
    Finset.prod_congr rfl fun r _ ↦ by rw [hget r]; rfl
  have hden :
      (∏ r : Fin w.length, A (w.getVert (r.1 + 1)) (w.getVert r.1)) =
        ∏ r : Fin w.length, A (c ⟨(r.1 + 1) % w.length, Nat.mod_lt _ hk⟩) (c r) :=
    Finset.prod_congr rfl fun r _ ↦ by rw [hget r]; rfl
  have hden_ne : (∏ r : Fin w.length, A (w.getVert (r.1 + 1)) (w.getVert r.1)) ≠ 0 := by
    rw [Fin.prod_univ_eq_prod_range (fun r ↦ A (w.getVert (r + 1)) (w.getVert r)) w.length]
    exact prod_backward_ne_zero_of_walk w
  rw [walkRatioProd_eq_div_prod, hnum, hden, hcond, div_self]
  rw [← hden]
  exact hden_ne

private lemma walkRatioProd_closed_eq_one_aux {A : Matrix (Fin N) (Fin N) ℝ}
    (hcyc : SatisfiesCycleCondition A) :
    ∀ n : ℕ, ∀ {u : Fin N} (w : (supportGraph A).Walk u u), w.length ≤ n → walkRatioProd w = 1
  | 0, u, w, hw => by
      have hlen : w.length = 0 := Nat.eq_zero_of_le_zero hw
      cases w with
      | nil => rfl
      | cons _ _ => simp at hlen
  | n + 1, u, w, hlen => by
      by_cases hnil : w.Nil
      · cases w with
        | nil => rfl
        | cons _ _ => cases hnil
      · by_cases hcycle : w.IsCycle
        · exact walkRatioProd_closed_of_isCycle hcyc hcycle
        · have hnot : ¬ (w.tail.IsPath ∧ 3 ≤ w.length) := by
            rwa [← SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
          by_cases h3 : w.length < 3
          · match w with
            | .nil => rfl
            | .cons hadj₁ .nil => exact absurd hadj₁.1 (by simp)
            | .cons hadj₁ (.cons hadj₂ .nil) =>
                simp only [walkRatioProd, mul_one]
                have hne1 : A u _ ≠ 0 := hadj₁.2.1
                have hne2 : A _ u ≠ 0 := hadj₁.2.2
                field_simp
            | .cons _ (.cons _ (.cons _ _)) =>
                simp only [SimpleGraph.Walk.length_cons] at h3
                omega
          · push Not at h3
            have hnotpath : ¬ w.tail.IsPath := fun hp ↦ hnot ⟨hp, h3⟩
            rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil] at hnotpath
            push Not at hnotpath
            obtain ⟨z, c, hc_sub, hc_nnil⟩ := hnotpath
            have htail_sub : w.tail.IsSubwalk w := SimpleGraph.Walk.isSubwalk_drop _ 1
            obtain ⟨ru, rv, hsplit⟩ := hc_sub.trans htail_sub
            have hc_pos : 0 < c.length := by
              cases c with
              | nil => exact False.elim (hc_nnil .nil)
              | cons _ _ => simp
            have hlen_eq : w.length = ru.length + c.length + rv.length := by
              rw [hsplit, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]
            have hru_rv_pos : 0 < ru.length ∨ 0 < rv.length := by
              by_contra h0
              push Not at h0
              have hru0 : ru.length = 0 := Nat.eq_zero_of_le_zero h0.1
              have hrv0 : rv.length = 0 := Nat.eq_zero_of_le_zero h0.2
              have hlen_tail : w.tail.length = w.length - 1 := by cases w <;> simp
              obtain ⟨r1, r2, htc⟩ := hc_sub
              have hc_le_tail : c.length ≤ w.tail.length := by
                have := congrArg SimpleGraph.Walk.length htc
                rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at this
                omega
              omega
            have hc_le_n : c.length ≤ n := by omega
            have hc1 : walkRatioProd c = 1 := walkRatioProd_closed_eq_one_aux hcyc n c hc_le_n
            let w' : (supportGraph A).Walk u u := ru.append rv
            have hw'_len : w'.length ≤ n := by
              change (ru.append rv).length ≤ n
              rw [SimpleGraph.Walk.length_append]
              omega
            have hw'1 : walkRatioProd w' = 1 := walkRatioProd_closed_eq_one_aux hcyc n w' hw'_len
            calc
              walkRatioProd w = walkRatioProd ((ru.append c).append rv) := by rw [← hsplit]
              _ = walkRatioProd ru * walkRatioProd c * walkRatioProd rv := by
                    rw [walkRatioProd_append, walkRatioProd_append]
              _ = walkRatioProd ru * 1 * walkRatioProd rv := by rw [hc1]
              _ = walkRatioProd w' := by
                    change walkRatioProd ru * 1 * walkRatioProd rv = walkRatioProd (ru.append rv)
                    rw [mul_one, walkRatioProd_append]
              _ = 1 := hw'1

private lemma walkRatioProd_closed_eq_one {A : Matrix (Fin N) (Fin N) ℝ}
    (hcyc : SatisfiesCycleCondition A) {u : Fin N} (w : (supportGraph A).Walk u u) :
    walkRatioProd w = 1 :=
  walkRatioProd_closed_eq_one_aux hcyc w.length w le_rfl

private lemma walkRatioProd_eq_of_endpoints {A : Matrix (Fin N) (Fin N) ℝ}
    (hcyc : SatisfiesCycleCondition A) {u v : Fin N} (w₁ w₂ : (supportGraph A).Walk u v) :
    walkRatioProd w₁ = walkRatioProd w₂ := by
  have hclosed := walkRatioProd_closed_eq_one hcyc (w₁.append w₂.reverse)
  rw [walkRatioProd_append, walkRatioProd_reverse] at hclosed
  exact eq_of_mul_inv_eq_one hclosed

/-- McKee–Smyth characterization: a real `N × N` matrix `A` is diagonally symmetrizable if and
only if it is sign-symmetric and satisfies the cycle condition. -/
theorem isDiagonallySymmetrizable_iff_isSignSymmetric_and_cycle {A : Matrix (Fin N) (Fin N) ℝ} :
    IsDiagonallySymmetrizable A ↔ IsSignSymmetric A ∧ SatisfiesCycleCondition A := by
  refine ⟨IsDiagonallySymmetrizable.isSignSymmetric_and_cycle, ?_⟩
  rintro ⟨hsign, hcyc⟩
  rw [isDiagonallySymmetrizable_iff_balance]
  classical
  let G := supportGraph A
  let root : Fin N → Fin N := fun i ↦ (G.connectedComponentMk i).exists_rep.choose
  have hroot_eq : ∀ i j : Fin N, G.Adj i j → root i = root j := by
    intro i j hij
    have hcomp : G.connectedComponentMk i = G.connectedComponentMk j :=
      SimpleGraph.ConnectedComponent.eq.mpr hij.reachable
    simp only [root, hcomp]
  have hreach : ∀ i : Fin N, G.Reachable (root i) i := by
    intro i
    have hmem : G.connectedComponentMk (G.connectedComponentMk i).exists_rep.choose =
        G.connectedComponentMk i :=
      (G.connectedComponentMk i).exists_rep.choose_spec
    exact SimpleGraph.ConnectedComponent.eq.mp hmem
  let walkTo : ∀ i : Fin N, G.Walk (root i) i := fun i ↦ (hreach i).some
  let t : Fin N → ℝ := fun i ↦ (Real.sqrt (walkRatioProd (walkTo i)))⁻¹
  have ht_pos : ∀ i, 0 < t i := fun i ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (walkRatioProd_pos hsign (walkTo i)))
  refine ⟨t, fun i ↦ (ht_pos i).ne', fun i j hij ↦ ?_⟩
  by_cases hAij : A i j = 0
  · have hAji : A j i = 0 :=
      (isSignSymmetric_iff_zero_iff_and_mul_nonneg.mp hsign i j hij).1.mp hAij
    rw [hAij, hAji, zero_mul]
  · have hadj : G.Adj i j := (supportGraph_adj_iff hsign).mpr ⟨hij, hAij⟩
    have hrij : root i = root j := hroot_eq i j hadj
    have hwalk_eq :
        walkRatioProd (walkTo j) = walkRatioProd ((walkTo i).copy hrij rfl |>.concat hadj) :=
      walkRatioProd_eq_of_endpoints hcyc _ _
    have hconcat :
        walkRatioProd ((walkTo i).copy hrij rfl |>.concat hadj) =
          walkRatioProd (walkTo i) * (A i j / A j i) := by
      rw [SimpleGraph.Walk.concat_eq_append, walkRatioProd_append, walkRatioProd_copy]
      simp [walkRatioProd]
    rw [hconcat] at hwalk_eq
    have hw_i_pos : 0 < walkRatioProd (walkTo i) := walkRatioProd_pos hsign (walkTo i)
    have hw_j_pos : 0 < walkRatioProd (walkTo j) := walkRatioProd_pos hsign (walkTo j)
    have hAji : A j i ≠ 0 := hadj.2.2
    have hratio : walkRatioProd (walkTo j) / walkRatioProd (walkTo i) = A i j / A j i := by
      rw [hwalk_eq]
      field_simp [hw_i_pos.ne']
    have hsq : (t i / t j) ^ 2 = walkRatioProd (walkTo j) / walkRatioProd (walkTo i) := by
      dsimp only [t]
      rw [inv_div_inv, div_pow, Real.sq_sqrt hw_j_pos.le, Real.sq_sqrt hw_i_pos.le]
    rw [hsq, hratio]
    field_simp [hAji]

end McKeeSmyth

/-! ### 4. Tridiagonal Matrices and Corollary 1 -/

section Tridiagonal

variable {N : ℕ}

/-- Every sign-symmetric tridiagonal real matrix is diagonally symmetrizable. -/
theorem isDiagonallySymmetrizable_of_isSignSymmetric_of_isTridiagonal
    {A : Matrix (Fin N) (Fin N) ℝ} (hsign : IsSignSymmetric A) (htri : A.IsTridiagonal) :
    IsDiagonallySymmetrizable A := by
  rw [isDiagonallySymmetrizable_iff_isSignSymmetric_and_cycle]
  refine ⟨hsign, fun {k} hk c ↦ ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr : (⟨(r.1 + 1) % 1, Nat.mod_lt _ hk⟩ : Fin 1) = r := by fin_cases r; rfl
    rw [hr]
  · by_cases hk2 : k = 2
    · subst hk2
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one]
      have h01 : (⟨(0 + 1) % 2, Nat.mod_lt _ hk⟩ : Fin 2) = 1 := rfl
      have h10 : (⟨(1 + 1) % 2, Nat.mod_lt _ hk⟩ : Fin 2) = 0 := rfl
      rw [h01, h10]
      ring
    · have hk3 : 3 ≤ k := by omega
      have htri' : ∀ i j : Fin N, 1 < ((i : ℤ) - (j : ℤ)).natAbs → A i j = 0 :=
        fun i j hij ↦ htri i j (by omega)
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin k, ∀ r : Fin k, (c r₀ : ℕ) ≤ (c r : ℕ) := by
        have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        obtain ⟨r₀, _, hr₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
          (fun r ↦ (c r : ℕ)) hne
        exact ⟨r₀, fun r ↦ hr₀ r (Finset.mem_univ r)⟩
      let r_next : Fin k := ⟨(r₀.1 + 1) % k, Nat.mod_lt _ hk⟩
      let r_prev : Fin k := ⟨(r₀.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
      have hr_next_val : r_next.1 = if r₀.1 + 1 < k then r₀.1 + 1 else 0 := by
        dsimp only [r_next]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hlast : r₀.1 + 1 = k := by omega
          rw [hlast, Nat.mod_self]
      have hr_prev_val : r_prev.1 = if r₀.1 = 0 then k - 1 else r₀.1 - 1 := by
        dsimp only [r_prev]
        split_ifs with hr0
        · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · have hsum : r₀.1 + (k - 1) = (r₀.1 - 1) + k := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne_next : r₀ ≠ r_next := by
        intro h
        have hv := congrArg Fin.val h
        rw [hr_next_val] at hv
        split_ifs at hv <;> omega
      have hne_prev : r₀ ≠ r_prev := by
        intro h
        have hv := congrArg Fin.val h
        rw [hr_prev_val] at hv
        split_ifs at hv <;> omega
      have hne_prev_next : r_prev ≠ r_next := by
        intro h
        have hv := congrArg Fin.val h
        rw [hr_prev_val, hr_next_val] at hv
        split_ifs at hv <;> omega
      have hc_lt_next : (c r₀ : ℕ) < (c r_next : ℕ) :=
        lt_of_le_of_ne (hr₀ r_next) fun h ↦ hne_next (c.injective (Fin.ext h))
      have hc_lt_prev : (c r₀ : ℕ) < (c r_prev : ℕ) :=
        lt_of_le_of_ne (hr₀ r_prev) fun h ↦ hne_prev (c.injective (Fin.ext h))
      have hc_prev_ne_next : (c r_prev : ℕ) ≠ (c r_next : ℕ) := fun h ↦
        hne_prev_next (c.injective (Fin.ext h))
      have hgt1 : 1 < ((c r₀ : ℤ) - (c r_next : ℤ)).natAbs ∨
          1 < ((c r₀ : ℤ) - (c r_prev : ℤ)).natAbs := by omega
      have hprev_succ : (⟨(r_prev.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = r₀ := by
        apply Fin.ext
        dsimp only
        rw [hr_prev_val]
        split_ifs with hr0
        · have hsum : k - 1 + 1 = k := by omega
          rw [hsum, Nat.mod_self, hr0]
        · have hsum2 : r₀.1 - 1 + 1 = r₀.1 := by omega
          rw [hsum2, Nat.mod_eq_of_lt r₀.2]
      rcases hgt1 with hfar | hfar
      · have hz1 : A (c r₀) (c r_next) = 0 := htri' (c r₀) (c r_next) hfar
        have hz2 : A (c r_next) (c r₀) = 0 :=
          (isSignSymmetric_iff_zero_iff_and_mul_nonneg.mp hsign (c r₀) (c r_next)
            (c.injective.ne hne_next)).1.mp hz1
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hz1,
          Finset.prod_eq_zero (Finset.mem_univ r₀) hz2]
      · have hfar' : 1 < ((c r_prev : ℤ) - (c r₀ : ℤ)).natAbs := by omega
        have hz1 : A (c r_prev) (c r₀) = 0 := htri' (c r_prev) (c r₀) hfar'
        have hz2 : A (c r₀) (c r_prev) = 0 :=
          (isSignSymmetric_iff_zero_iff_and_mul_nonneg.mp hsign (c r_prev) (c r₀)
            (c.injective.ne hne_prev.symm)).1.mp hz1
        have hz1' : A (c r_prev) (c ⟨(r_prev.1 + 1) % k, Nat.mod_lt _ hk⟩) = 0 := by
          rwa [hprev_succ]
        have hz2' : A (c ⟨(r_prev.1 + 1) % k, Nat.mod_lt _ hk⟩) (c r_prev) = 0 := by
          rwa [hprev_succ]
        rw [Finset.prod_eq_zero (Finset.mem_univ r_prev) hz1',
          Finset.prod_eq_zero (Finset.mem_univ r_prev) hz2']

end Tridiagonal

/-! ### 5. Cooperative / Competitive Matrices and Low-Dimensional Genericity -/

section CooperativeCompetitiveAndLowDim

variable {N : ℕ}

/-- A real `N × N` matrix `A` is *strictly cooperative* if every off-diagonal entry is strictly
positive: `0 < A i j` for all `i ≠ j`. -/
def IsStrictlyCooperative (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 < A i j

/-- Definitional unfolding of `IsStrictlyCooperative`. -/
theorem isStrictlyCooperative_def (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictlyCooperative A ↔ ∀ i j : Fin N, i ≠ j → 0 < A i j := Iff.rfl

/-- Simplification characterization of `IsStrictlyCooperative`. -/
@[simp, grind =]
theorem isStrictlyCooperative_iff {A : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictlyCooperative A ↔ ∀ i j : Fin N, i ≠ j → 0 < A i j := Iff.rfl

/-- A real `N × N` matrix `A` is *strictly competitive* if every off-diagonal entry is strictly
negative: `A i j < 0` for all `i ≠ j`. -/
def IsStrictlyCompetitive (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → A i j < 0

/-- Definitional unfolding of `IsStrictlyCompetitive`. -/
theorem isStrictlyCompetitive_def (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictlyCompetitive A ↔ ∀ i j : Fin N, i ≠ j → A i j < 0 := Iff.rfl

/-- Simplification characterization of `IsStrictlyCompetitive`. -/
@[simp, grind =]
theorem isStrictlyCompetitive_iff {A : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictlyCompetitive A ↔ ∀ i j : Fin N, i ≠ j → A i j < 0 := Iff.rfl

/-- Every strictly cooperative matrix is sign-symmetric. -/
theorem IsStrictlyCooperative.isSignSymmetric {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictlyCooperative A) : IsSignSymmetric A := fun i j hij ↦ by
  rw [Real.sign_of_pos (hA i j hij), Real.sign_of_pos (hA j i hij.symm)]

/-- Every strictly competitive matrix is sign-symmetric. -/
theorem IsStrictlyCompetitive.isSignSymmetric {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictlyCompetitive A) : IsSignSymmetric A := fun i j hij ↦ by
  rw [Real.sign_of_neg (hA i j hij), Real.sign_of_neg (hA j i hij.symm)]

/-- The set of strictly cooperative `N × N` real matrices is open in the entrywise topology. -/
theorem isOpen_isStrictlyCooperative :
    IsOpen {A : Matrix (Fin N) (Fin N) ℝ | IsStrictlyCooperative A} := by
  have hEq : {A : Matrix (Fin N) (Fin N) ℝ | IsStrictlyCooperative A} =
      ⋂ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A p.1.1 p.1.2) ⁻¹' Set.Ioi 0 := by
    ext A
    simp [IsStrictlyCooperative]
  rw [hEq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_Ioi.preimage (continuous_apply_apply p.1.1 p.1.2)

/-- The set of strictly competitive `N × N` real matrices is open in the entrywise topology. -/
theorem isOpen_isStrictlyCompetitive :
    IsOpen {A : Matrix (Fin N) (Fin N) ℝ | IsStrictlyCompetitive A} := by
  have hEq : {A : Matrix (Fin N) (Fin N) ℝ | IsStrictlyCompetitive A} =
      ⋂ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A p.1.1 p.1.2) ⁻¹' Set.Iio 0 := by
    ext A
    simp [IsStrictlyCompetitive]
  rw [hEq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_Iio.preimage (continuous_apply_apply p.1.1 p.1.2)

/-- Every `2 × 2` matrix is tridiagonal. -/
theorem isTridiagonal_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) : A.IsTridiagonal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij

/-- Every `2 × 2` sign-symmetric real matrix is diagonally symmetrizable. -/
theorem isDiagonallySymmetrizable_fin_two_of_isSignSymmetric
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hsign : IsSignSymmetric A) :
    IsDiagonallySymmetrizable A :=
  isDiagonallySymmetrizable_of_isSignSymmetric_of_isTridiagonal hsign (isTridiagonal_fin_two A)

/-- Every `2 × 2` strictly cooperative real matrix is diagonally symmetrizable. -/
theorem isDiagonallySymmetrizable_fin_two_of_isStrictlyCooperative
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hcoop : IsStrictlyCooperative A) :
    IsDiagonallySymmetrizable A :=
  isDiagonallySymmetrizable_fin_two_of_isSignSymmetric hcoop.isSignSymmetric

/-- Every `2 × 2` strictly competitive real matrix is diagonally symmetrizable. -/
theorem isDiagonallySymmetrizable_fin_two_of_isStrictlyCompetitive
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hcomp : IsStrictlyCompetitive A) :
    IsDiagonallySymmetrizable A :=
  isDiagonallySymmetrizable_fin_two_of_isSignSymmetric hcomp.isSignSymmetric

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- For a `3 × 3` sign-symmetric real matrix `A`, diagonal symmetrizability is equivalent to the
single `3`-cycle identity `A 0 1 * A 1 2 * A 2 0 = A 0 2 * A 2 1 * A 1 0`. -/
theorem isDiagonallySymmetrizable_fin_three_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hsign : IsSignSymmetric A) :
    IsDiagonallySymmetrizable A ↔ A 0 1 * A 1 2 * A 2 0 = A 0 2 * A 2 1 * A 1 0 := by
  rw [isDiagonallySymmetrizable_iff_isSignSymmetric_and_cycle]
  constructor
  · rintro ⟨_, hcyc⟩
    have h0 := hcyc (by omega : 0 < 3) (Equiv.refl (Fin 3)).toEmbedding
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at h0
    dsimp only [Equiv.toEmbedding_apply, Equiv.refl_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h0
    have h1 : (⟨(0 + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨(1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 2 := rfl
    have h3 : (⟨(2 + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = 0 := rfl
    rw [h1, h2, h3] at h0
    linarith
  · intro heq
    refine ⟨hsign, fun {k} hk c ↦ ?_⟩
    have hk_le : k ≤ 3 := by
      simpa using Fintype.card_le_of_embedding c
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr : (⟨(r.1 + 1) % 1, Nat.mod_lt _ hk⟩ : Fin 1) = r := by fin_cases r; rfl
      rw [hr]
    · rw [Fin.prod_univ_two, Fin.prod_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one]
      have h01 : (⟨(0 + 1) % 2, Nat.mod_lt _ hk⟩ : Fin 2) = 1 := rfl
      have h10 : (⟨(1 + 1) % 2, Nat.mod_lt _ hk⟩ : Fin 2) = 0 := rfl
      rw [h01, h10]
      ring
    · rw [Fin.prod_univ_three, Fin.prod_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have h1 : (⟨(0 + 1) % 3, Nat.mod_lt _ hk⟩ : Fin 3) = 1 := rfl
      have h2 : (⟨(1 + 1) % 3, Nat.mod_lt _ hk⟩ : Fin 3) = 2 := rfl
      have h3 : (⟨(2 + 1) % 3, Nat.mod_lt _ hk⟩ : Fin 3) = 0 := rfl
      rw [h1, h2, h3]
      have h01 : c 0 ≠ c 1 := c.injective.ne (by decide)
      have h12 : c 1 ≠ c 2 := c.injective.ne (by decide)
      have h20 : c 2 ≠ c 0 := c.injective.ne (by decide)
      rcases fin_three_cases (c 0) with hc0 | hc0 | hc0 <;>
        rcases fin_three_cases (c 1) with hc1 | hc1 | hc1 <;>
        rcases fin_three_cases (c 2) with hc2 | hc2 | hc2 <;>
        simp only [hc0, hc1, hc2] at h01 h12 h20
      all_goals try exact absurd rfl h01
      all_goals try exact absurd rfl h12
      all_goals try exact absurd rfl h20
      all_goals (rw [hc0, hc1, hc2]; linarith)

private noncomputable def perturbThree (A : Matrix (Fin 3) (Fin 3) ℝ) (δ₀₁ δ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then A 0 1 + δ₀₁
    else if i = 1 ∧ j = 0 then if A 1 0 = 0 then δ else A 1 0
    else if i = 1 ∧ j = 2 then if A 1 2 = 0 then δ else A 1 2
    else if i = 2 ∧ j = 1 then if A 2 1 = 0 then δ else A 2 1
    else if i = 2 ∧ j = 0 then if A 2 0 = 0 then δ else A 2 0
    else if i = 0 ∧ j = 2 then if A 0 2 = 0 then δ else A 0 2
    else A i j

private lemma perturbThree_norm_le (A : Matrix (Fin 3) (Fin 3) ℝ) {d δ : ℝ}
    (hd : |d| ≤ δ) (hδ : 0 ≤ δ) :
    let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
    ‖perturbThree A d δ - A‖ ≤ δ := by
  let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
  rw [Matrix.norm_le_iff hδ]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.of_apply, perturbThree]
  · simp [hδ]
  · simpa [Real.norm_eq_abs] using hd
  · by_cases h : A 0 2 = 0 <;> simp [h, Real.norm_eq_abs, abs_of_nonneg hδ, hδ]
  · by_cases h : A 1 0 = 0 <;> simp [h, Real.norm_eq_abs, abs_of_nonneg hδ, hδ]
  · simp [hδ]
  · by_cases h : A 1 2 = 0 <;> simp [h, Real.norm_eq_abs, abs_of_nonneg hδ, hδ]
  · by_cases h : A 2 0 = 0 <;> simp [h, Real.norm_eq_abs, abs_of_nonneg hδ, hδ]
  · by_cases h : A 2 1 = 0 <;> simp [h, Real.norm_eq_abs, abs_of_nonneg hδ, hδ]
  · simp [hδ]

/-- Non-genericity of `3 × 3` diagonally symmetrizable matrices in metric form: every entrywise
`ε`-ball around any `3 × 3` real matrix contains a matrix that is not diagonally symmetrizable;
moreover, if `A` is strictly cooperative, the witness can be chosen strictly cooperative. -/
theorem exists_dist_lt_not_isDiagonallySymmetrizable_fin_three :
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ ε > 0,
      let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
      ∃ B : Matrix (Fin 3) (Fin 3) ℝ, dist B A < ε ∧ ¬ IsDiagonallySymmetrizable B := by
  intro A ε hε
  let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
  by_cases hds : IsDiagonallySymmetrizable A
  · let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let s₀₁ : ℝ := if 0 ≤ A 0 1 then 1 else -1
    let d₁ : ℝ := s₀₁ * (δ / 2)
    let d₂ : ℝ := s₀₁ * δ
    have hd₁_norm : |d₁| ≤ δ := by
      have hs : |s₀₁| = 1 := by dsimp [s₀₁]; split_ifs <;> norm_num
      rw [abs_mul, hs, one_mul, abs_of_pos (half_pos hδ)]
      linarith
    have hd₂_norm : |d₂| ≤ δ := by
      have hs : |s₀₁| = 1 := by dsimp [s₀₁]; split_ifs <;> norm_num
      rw [abs_mul, hs, one_mul, abs_of_pos hδ]
    have hd_ne : d₁ ≠ d₂ := by
      have hs_ne : s₀₁ ≠ 0 := by dsimp [s₀₁]; split_ifs <;> norm_num
      intro h
      have := mul_left_cancel₀ hs_ne h
      linarith
    let B₁ := perturbThree A d₁ δ
    let B₂ := perturbThree A d₂ δ
    have hdist : ∀ {d : ℝ}, |d| ≤ δ → dist (perturbThree A d δ) A < ε := fun hd ↦ by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (perturbThree_norm_le A hd hδ.le) (by dsimp [δ]; linarith)
    by_cases hB₁ : IsDiagonallySymmetrizable B₁
    · refine ⟨B₂, hdist hd₂_norm, fun hB₂ ↦ ?_⟩
      have hcyc₁ : B₁ 0 1 * B₁ 1 2 * B₁ 2 0 = B₁ 0 2 * B₁ 2 1 * B₁ 1 0 :=
        (isDiagonallySymmetrizable_fin_three_iff hB₁.isSignSymmetric_and_cycle.1).mp hB₁
      have hcyc₂ : B₂ 0 1 * B₂ 1 2 * B₂ 2 0 = B₂ 0 2 * B₂ 2 1 * B₂ 1 0 :=
        (isDiagonallySymmetrizable_fin_three_iff hB₂.isSignSymmetric_and_cycle.1).mp hB₂
      have h12 : B₁ 1 2 = B₂ 1 2 := by simp [B₁, B₂, perturbThree]
      have h20 : B₁ 2 0 = B₂ 2 0 := by simp [B₁, B₂, perturbThree]
      have h02 : B₁ 0 2 = B₂ 0 2 := by simp [B₁, B₂, perturbThree]
      have h21 : B₁ 2 1 = B₂ 2 1 := by simp [B₁, B₂, perturbThree]
      have h10 : B₁ 1 0 = B₂ 1 0 := by simp [B₁, B₂, perturbThree]
      have h01₁ : B₁ 0 1 = A 0 1 + d₁ := by simp [B₁, perturbThree]
      have h01₂ : B₂ 0 1 = A 0 1 + d₂ := by simp [B₂, perturbThree]
      have hB₁12 : B₁ 1 2 = if A 1 2 = 0 then δ else A 1 2 := by simp [B₁, perturbThree]
      have hB₁12_ne : B₁ 1 2 ≠ 0 := by
        rw [hB₁12]
        split_ifs with h
        · exact hδ.ne'
        · exact h
      have hB₁20 : B₁ 2 0 = if A 2 0 = 0 then δ else A 2 0 := by simp [B₁, perturbThree]
      have hB₁20_ne : B₁ 2 0 ≠ 0 := by
        rw [hB₁20]
        split_ifs with h
        · exact hδ.ne'
        · exact h
      have hdiff : (d₁ - d₂) * (B₁ 1 2 * B₁ 2 0) = 0 := by
        rw [h01₁] at hcyc₁
        rw [h01₂, ← h12, ← h20, ← h02, ← h21, ← h10] at hcyc₂
        linarith
      rcases mul_eq_zero.mp hdiff with h | h
      · exact hd_ne (sub_eq_zero.mp h)
      · rcases mul_eq_zero.mp h with h1 | h2
        · exact hB₁12_ne h1
        · exact hB₁20_ne h2
    · exact ⟨B₁, hdist hd₁_norm, hB₁⟩
  · exact ⟨A, by simpa using hε, hds⟩

/-- Every open neighborhood of any strictly cooperative `3 × 3` matrix (in fact, any `ε`-ball)
contains a strictly cooperative `3 × 3` matrix that is not diagonally symmetrizable. -/
theorem exists_dist_lt_isStrictlyCooperative_not_isDiagonallySymmetrizable_fin_three
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hcoop : IsStrictlyCooperative A) {ε : ℝ} (hε : 0 < ε) :
    let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
      dist B A < ε ∧ IsStrictlyCooperative B ∧ ¬ IsDiagonallySymmetrizable B := by
  let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
  by_cases hds : IsDiagonallySymmetrizable A
  · let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      A + Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then δ else 0
    have hB_dist : dist B A < ε := by
      have hnorm : ‖B - A‖ ≤ δ := by
        rw [Matrix.norm_le_iff hδ.le]
        intro i j
        have hdiff : B - A = Matrix.of fun p q ↦ if p = 0 ∧ q = 1 then δ else 0 := by
          ext p q; simp [B]
        rw [hdiff, Matrix.of_apply]
        split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos hδ, hδ.le]
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hnorm (by dsimp [δ]; linarith)
    have hB_coop : IsStrictlyCooperative B := by
      intro i j hij
      dsimp only [B, Matrix.add_apply, Matrix.of_apply]
      split_ifs
      · exact add_pos (hcoop i j hij) hδ
      · simpa using hcoop i j hij
    refine ⟨B, hB_dist, hB_coop, fun hB ↦ ?_⟩
    have hcycA : A 0 1 * A 1 2 * A 2 0 = A 0 2 * A 2 1 * A 1 0 :=
      (isDiagonallySymmetrizable_fin_three_iff hcoop.isSignSymmetric).mp hds
    have hcycB : B 0 1 * B 1 2 * B 2 0 = B 0 2 * B 2 1 * B 1 0 :=
      (isDiagonallySymmetrizable_fin_three_iff hB_coop.isSignSymmetric).mp hB
    have hB01 : B 0 1 = A 0 1 + δ := by simp [B]
    have hB12 : B 1 2 = A 1 2 := by simp [B]
    have hB20 : B 2 0 = A 2 0 := by simp [B]
    have hB02 : B 0 2 = A 0 2 := by simp [B]
    have hB21 : B 2 1 = A 2 1 := by simp [B]
    have hB10 : B 1 0 = A 1 0 := by simp [B]
    rw [hB01, hB12, hB20, hB02, hB21, hB10] at hcycB
    have hmul : δ * (A 1 2 * A 2 0) = 0 := by linarith
    have h12 : 0 < A 1 2 := hcoop 1 2 (by decide)
    have h20 : 0 < A 2 0 := hcoop 2 0 (by decide)
    exact (mul_pos hδ (mul_pos h12 h20)).ne' hmul
  · exact ⟨A, by simpa using hε, hcoop, hds⟩

/-- Non-genericity of `3 × 3` diagonally symmetrizable matrices in the product topology: the set
of `3 × 3` real matrices that are *not* diagonally symmetrizable is dense. -/
theorem dense_not_isDiagonallySymmetrizable_fin_three :
    Dense {B : Matrix (Fin 3) (Fin 3) ℝ | ¬ IsDiagonallySymmetrizable B} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨A, hAU⟩
  have hcont : Continuous (Matrix.of : (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  have hU_pi : IsOpen ((Matrix.of : (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) ⁻¹' U) :=
    hU.preimage hcont
  rw [isOpen_pi_iff'] at hU_pi
  obtain ⟨u, hu, huU⟩ := hU_pi A hAU
  choose v hv hvU using fun i ↦ isOpen_pi_iff'.mp (hu i).1 (A i) (hu i).2
  have hball : ∀ i j : Fin 3, ∃ r : ℝ, 0 < r ∧ Metric.ball (A i j) r ⊆ v i j := fun i j ↦
    Metric.isOpen_iff.mp (hv i j).1 (A i j) (hv i j).2
  choose r hr_pos hr_sub using hball
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 ↦ r p.1 p.2
  have hε : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hr_pos p.1 p.2
  let := Matrix.normedAddCommGroup (m := Fin 3) (n := Fin 3) (α := ℝ)
  obtain ⟨B, hBA, hBnot⟩ := exists_dist_lt_not_isDiagonallySymmetrizable_fin_three A ε hε
  refine ⟨B, ?_, hBnot⟩
  refine huU fun i _ ↦ hvU i fun j _ ↦ hr_sub i j ?_
  rw [Metric.mem_ball, Real.dist_eq]
  have hnorm_lt : ‖B - A‖ < ε := by rwa [← dist_eq_norm]
  have hij : ‖(B - A) i j‖ < ε := (Matrix.norm_lt_iff hε).mp hnorm_lt i j
  have hle : ε ≤ r i j :=
    Finset.inf'_le (f := fun p : Fin 3 × Fin 3 ↦ r p.1 p.2) (Finset.mem_univ (i, j))
  exact lt_of_lt_of_le (by simpa [Real.norm_eq_abs] using hij) hle

/-- Equivalently, the set of `3 × 3` diagonally symmetrizable matrices has empty interior. -/
theorem interior_isDiagonallySymmetrizable_fin_three :
    interior {B : Matrix (Fin 3) (Fin 3) ℝ | IsDiagonallySymmetrizable B} = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr dense_not_isDiagonallySymmetrizable_fin_three

/-- Benchmark witness showing `IsDiagonallySymmetrizable` is strictly broader than `IsSymm`: the
asymmetric `2 × 2` strictly cooperative matrix `!![-1, 1; 4, -2]` is not symmetric, yet
diagonally symmetrizable. -/
theorem isDiagonallySymmetrizable_asymmetric_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 4, -2]
    ¬ A.IsSymm ∧ IsStrictlyCooperative A ∧ IsDiagonallySymmetrizable A := by
  intro A
  have hnsym : ¬ A.IsSymm := by
    intro h
    have h01 := h.apply 0 1
    norm_num [A] at h01
  have hcoop : IsStrictlyCooperative A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  exact ⟨hnsym, hcoop, isDiagonallySymmetrizable_fin_two_of_isStrictlyCooperative hcoop⟩

/-- Skew-symmetric `2 × 2` example `!![0, 1; -1, 0]` is not sign-symmetric, hence not
diagonally symmetrizable. -/
theorem not_isDiagonallySymmetrizable_skew_fin_two :
    ¬ IsDiagonallySymmetrizable (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hsign := h.isSignSymmetric_and_cycle.1 0 1 (by decide)
  norm_num [Real.sign_of_pos, Real.sign_of_neg] at hsign

/-- Sharpness witness for `N ≥ 3`: the `3 × 3` strictly cooperative matrix
`!![0, 1, 1; 1, 0, 1; 1, 2, 0]` is sign-symmetric, yet fails the `3`-cycle condition and
is not diagonally symmetrizable. -/
theorem exists_isStrictlyCooperative_not_isDiagonallySymmetrizable_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 2, 0]
    IsStrictlyCooperative A ∧ ¬ IsDiagonallySymmetrizable A := by
  intro A
  have hcoop : IsStrictlyCooperative A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  refine ⟨hcoop, fun h ↦ ?_⟩
  have hcyc := (isDiagonallySymmetrizable_fin_three_iff hcoop.isSignSymmetric).mp h
  norm_num [A] at hcyc

end CooperativeCompetitiveAndLowDim

/-! ### 6. Spectral Reality and Largest-Eigenvalue API -/

section SpectralReality

variable {N : ℕ}

/-- Every diagonally symmetrizable real matrix `A` is conjugate via a strictly positive diagonal
matrix `diagonal t` to a real Hermitian (symmetric) matrix `S = (diagonal t)⁻¹ * A * diagonal t`
having the same characteristic polynomial as `A`. -/
theorem IsDiagonallySymmetrizable.exists_pos_diag_symm {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDiagonallySymmetrizable A) :
    ∃ t : Fin N → ℝ, (∀ i, 0 < t i) ∧
      ((diagonal t)⁻¹ * A * diagonal t).IsHermitian ∧
      ((diagonal t)⁻¹ * A * diagonal t).charpoly = A.charpoly := by
  obtain ⟨t, ht, hsym⟩ := isDiagonallySymmetrizable_iff_exists_pos_diagonal.mp hA
  have hunit : IsUnit (diagonal t) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (ht i).ne')
  refine ⟨t, ht, Matrix.isHermitian_iff_isSymm.mpr hsym, ?_⟩
  rw [← hunit.unit_spec, Matrix.charpoly_units_conj']

/-- A diagonally symmetrizable real matrix `A` has the same characteristic polynomial as any
symmetric conjugate `(diagonal t)⁻¹ * A * diagonal t`. -/
theorem IsDiagonallySymmetrizable.charpoly_eq {A : Matrix (Fin N) (Fin N) ℝ}
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0) :
    ((diagonal t)⁻¹ * A * diagonal t).charpoly = A.charpoly := by
  have hunit : IsUnit (diagonal t) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (ht i))
  rw [← hunit.unit_spec, Matrix.charpoly_units_conj']

/-- Real-to-complex conjugation preserves characteristic-polynomial roots, so every complex
eigenvalue of a diagonally symmetrizable matrix is real (`μ = (μ.re : ℂ)`). -/
theorem IsDiagonallySymmetrizable.spectrum_complex_subset_real {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDiagonallySymmetrizable A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    μ = (μ.re : ℂ) := by
  obtain ⟨t, _, hS, hchar⟩ := hA.exists_pos_diag_symm
  set S : Matrix (Fin N) (Fin N) ℝ := (diagonal t)⁻¹ * A * diagonal t
  have hrootA : Polynomial.IsRoot (A.map (Complex.ofRealHom : ℝ →+* ℂ)).charpoly μ :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [Matrix.charpoly_map, ← hchar, ← Matrix.charpoly_map] at hrootA
  have hmemS : μ ∈ spectrum ℂ (S.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootA
  have hSherm : (S.map Complex.ofReal).IsHermitian :=
    hS.map Complex.ofReal (fun r ↦ by simp)
  rw [hSherm.spectrum_eq_image_range] at hmemS
  rcases hmemS with ⟨r, _, rfl⟩
  simp

/-- The complex spectrum of a diagonally symmetrizable real matrix matches the real spectrum of
any symmetric diagonal conjugate `S` via `(r : ℂ)`. -/
theorem IsDiagonallySymmetrizable.mem_spectrum_complex_iff {A : Matrix (Fin N) (Fin N) ℝ}
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0) {μ : ℝ} :
    (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ↔
      μ ∈ spectrum ℝ ((diagonal t)⁻¹ * A * diagonal t) := by
  change (Complex.ofRealHom μ) ∈ spectrum ℂ (A.map (Complex.ofRealHom : ℝ →+* ℂ)) ↔ _
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_map, ← IsDiagonallySymmetrizable.charpoly_eq ht]
  exact Polynomial.isRoot_map_iff Complex.ofRealHom.injective

/-- The real spectrum of a diagonally symmetrizable matrix coincides with that of any diagonal
conjugate. -/
theorem IsDiagonallySymmetrizable.mem_spectrum_real_iff {A : Matrix (Fin N) (Fin N) ℝ}
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0) {μ : ℝ} :
    μ ∈ spectrum ℝ A ↔ μ ∈ spectrum ℝ ((diagonal t)⁻¹ * A * diagonal t) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    IsDiagonallySymmetrizable.charpoly_eq ht]

/-- Every diagonally symmetrizable `N × N` real matrix with `N > 0` has a nonempty real
spectrum (all `N` eigenvalues are real). -/
theorem IsDiagonallySymmetrizable.nonempty_spectrum_real (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A) :
    (spectrum ℝ A).Nonempty := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  let i0 : Fin N := ⟨0, hN⟩
  refine ⟨hS.eigenvalues i0, ?_⟩
  rw [IsDiagonallySymmetrizable.mem_spectrum_real_iff (fun i ↦ (ht i).ne')]
  exact hS.eigenvalues_mem_spectrum_real i0

/-- The largest real eigenvalue of an `N × N` real matrix `A`, defined as `sSup (spectrum ℝ A)`.
For diagonally symmetrizable matrices with `0 < N`, this is attained and equals the maximum real
eigenvalue. -/
noncomputable def largestEigenvalue (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sSup (spectrum ℝ A)

/-- Definitional unfolding of `largestEigenvalue`. -/
theorem largestEigenvalue_def (A : Matrix (Fin N) (Fin N) ℝ) :
    largestEigenvalue A = sSup (spectrum ℝ A) := rfl

/-- The real spectrum of `A` equals the range of eigenvalues of any Hermitian diagonal conjugate
`S = (diagonal t)⁻¹ * A * diagonal t`. -/
theorem IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues {A : Matrix (Fin N) (Fin N) ℝ}
    {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0)
    (hS : ((diagonal t)⁻¹ * A * diagonal t).IsHermitian) :
    spectrum ℝ A = Set.range hS.eigenvalues := by
  ext μ
  rw [IsDiagonallySymmetrizable.mem_spectrum_real_iff ht, hS.spectrum_real_eq_range_eigenvalues]

/-- For any symmetric conjugate `S = (diagonal t)⁻¹ * A * diagonal t` of a diagonally
symmetrizable matrix `A` with `0 < N`, `largestEigenvalue A` equals `hS.eigenvalues₀ 0`. -/
theorem IsDiagonallySymmetrizable.largestEigenvalue_eq_eigenvalues₀ (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0)
    (hS : ((diagonal t)⁻¹ * A * diagonal t).IsHermitian) :
    largestEigenvalue A = hS.eigenvalues₀ ⟨0, by simpa using hN⟩ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [largestEigenvalue_def, IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues ht hS]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    rw [Matrix.IsHermitian.eigenvalues]
    exact hS.eigenvalues₀_antitone (Fin.zero_le _)
  · refine le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ?_
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    refine ⟨e ⟨0, by simpa using hN⟩, ?_⟩
    simp [Matrix.IsHermitian.eigenvalues, e]

/-- Every real eigenvalue of a diagonally symmetrizable matrix is bounded above by
`largestEigenvalue A`. -/
theorem IsDiagonallySymmetrizable.le_largestEigenvalue_of_mem_spectrum_real
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    μ ≤ largestEigenvalue A := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  rw [largestEigenvalue_def]
  have hbdd : BddAbove (spectrum ℝ A) := by
    rw [IsDiagonallySymmetrizable.spectrum_real_eq_range_eigenvalues (fun i ↦ (ht i).ne') hS]
    exact (Set.finite_range _).bddAbove
  exact le_csSup hbdd hμ

/-- Every complex eigenvalue of a diagonally symmetrizable matrix is real and bounded above by
`largestEigenvalue A`. -/
theorem IsDiagonallySymmetrizable.le_largestEigenvalue_of_mem_spectrum_complex
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    μ.re ≤ largestEigenvalue A := by
  obtain ⟨t, ht, _, _⟩ := hA.exists_pos_diag_symm
  have hreal : μ = (μ.re : ℂ) := hA.spectrum_complex_subset_real hμ
  have hμre : (μ.re : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := hreal ▸ hμ
  rw [IsDiagonallySymmetrizable.mem_spectrum_complex_iff (fun i ↦ (ht i).ne')] at hμre
  rw [← IsDiagonallySymmetrizable.mem_spectrum_real_iff (fun i ↦ (ht i).ne')] at hμre
  exact hA.le_largestEigenvalue_of_mem_spectrum_real hμre

/-- For `N > 0`, `largestEigenvalue A` lies in `spectrum ℝ A` whenever `A` is diagonally
symmetrizable. -/
theorem IsDiagonallySymmetrizable.largestEigenvalue_mem_spectrum_real (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDiagonallySymmetrizable A) :
    largestEigenvalue A ∈ spectrum ℝ A := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  rw [IsDiagonallySymmetrizable.largestEigenvalue_eq_eigenvalues₀ hN (fun i ↦ (ht i).ne') hS,
    IsDiagonallySymmetrizable.mem_spectrum_real_iff (fun i ↦ (ht i).ne')]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hmem := hS.eigenvalues_mem_spectrum_real (e ⟨0, by simpa using hN⟩)
  simpa [Matrix.IsHermitian.eigenvalues, e] using hmem

/-- If `A` is invertible (`IsUnit A`), every eigenvalue of any Hermitian diagonal conjugate `S` is
nonzero. -/
theorem IsDiagonallySymmetrizable.eigenvalues_ne_zero_of_isUnit {A : Matrix (Fin N) (Fin N) ℝ}
    (hunitA : IsUnit A) {t : Fin N → ℝ} (ht : ∀ i, t i ≠ 0)
    (hS : ((diagonal t)⁻¹ * A * diagonal t).IsHermitian) (i : Fin N) :
    hS.eigenvalues i ≠ 0 := by
  set S : Matrix (Fin N) (Fin N) ℝ := (diagonal t)⁻¹ * A * diagonal t
  have hdetA : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hunitA |>.ne_zero
  have hchar : S.charpoly = A.charpoly := IsDiagonallySymmetrizable.charpoly_eq ht
  have hdetS : S.det ≠ 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hchar, ← Matrix.det_eq_sign_charpoly_coeff]
    exact hdetA
  rw [hS.det_eq_prod_eigenvalues] at hdetS
  exact Finset.prod_ne_zero_iff.mp hdetS i (Finset.mem_univ i)

/-- For any diagonally symmetrizable real matrix `A`, every diagonal entry satisfies
`A i i ≤ largestEigenvalue A` (in particular, if `A` is stable with `largestEigenvalue A < 0`,
then `A i i < 0` for all `i`). -/
theorem IsDiagonallySymmetrizable.diag_le_largestEigenvalue {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDiagonallySymmetrizable A) (i : Fin N) :
    A i i ≤ largestEigenvalue A := by
  obtain ⟨t, ht, hS, _⟩ := hA.exists_pos_diag_symm
  set S : Matrix (Fin N) (Fin N) ℝ := (diagonal t)⁻¹ * A * diagonal t
  have hdiag : A i i = S i i := (IsDiagonallySymmetrizable.diag_eq_symm (fun k ↦ (ht k).ne') i).symm
  rw [hdiag]
  let b := hS.eigenvectorBasis
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hnorm_sq : ∑ k : Fin N, (b.repr u k) ^ 2 = 1 := by
    have hparseval := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    have hnorm_u : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Pi.single_apply]
    linarith [hparseval, hnorm_u]
  have hSu : S i i = ∑ k : Fin N, hS.eigenvalues k * (b.repr u k) ^ 2 := by
    have hrepr : u = ∑ k : Fin N, b.repr u k • b k := (b.sum_repr u).symm
    have hSu_vec : S *ᵥ (Pi.single i (1 : ℝ)) =
        ∑ k : Fin N, (b.repr u k * hS.eigenvalues k) • (⇑(b k) : Fin N → ℝ) := by
      have hvec : (Pi.single i (1 : ℝ) : Fin N → ℝ) =
          ∑ k : Fin N, b.repr u k • (⇑(b k) : Fin N → ℝ) := by
        ext j
        have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j) hrepr
        simpa [u] using this
      conv_lhs => rw [hvec, mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_smul, hS.mulVec_eigenvectorBasis k, smul_smul]
    have hdot : (Pi.single i (1 : ℝ) : Fin N → ℝ) ⬝ᵥ (S *ᵥ Pi.single i 1) = S i i := by
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
      rfl
    rw [← hdot, hSu_vec, dotProduct_sum]
    have hinner_k : ∀ k : Fin N,
        (Pi.single i (1 : ℝ) : Fin N → ℝ) ⬝ᵥ (⇑(b k) : Fin N → ℝ) = b.repr u k := by
      intro k
      have hk := b.repr_apply_apply u k
      rw [hk, EuclideanSpace.inner_eq_star_dotProduct]
      simp [u]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, hinner_k k]
    ring
  rw [hSu]
  have hle : ∑ k : Fin N, hS.eigenvalues k * (b.repr u k) ^ 2 ≤
      ∑ k : Fin N, largestEigenvalue A * (b.repr u k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hA.le_largestEigenvalue_of_mem_spectrum_real (by
      rw [IsDiagonallySymmetrizable.mem_spectrum_real_iff (fun m ↦ (ht m).ne')]
      exact hS.eigenvalues_mem_spectrum_real k)
  calc
    ∑ k : Fin N, hS.eigenvalues k * (b.repr u k) ^ 2
        ≤ ∑ k : Fin N, largestEigenvalue A * (b.repr u k) ^ 2 := hle
    _ = largestEigenvalue A * ∑ k : Fin N, (b.repr u k) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = largestEigenvalue A := by rw [hnorm_sq, mul_one]

end SpectralReality

end Papers.arxiv_2310_07616
