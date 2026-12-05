module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05834.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Numerator Support Bounds and Irreducibility of Face Binomials

Support bounds for the Bergman kernel numerator coefficients $C_B(\nu)$, tight-box and infinite
multi-index series representations of the numerator polynomial, and irreducibility of the face
binomials $p_k(t) = t^{(b_-)^k} - t^{(b_+)^k}$ in $\mathbb{C}[t_1, \dots, t_n]$.

## Main declarations

* `monomialSupportBound_pos`, `bounds_of_monomialKernelCoeff_ne_zero`,
  `monomialKernelCoeff_eq_zero_of_not_bounds`, `nonneg_of_monomialKernelCoeff_ne_zero`,
  `le_two_mul_sum_sub_two_of_monomialKernelCoeff_ne_zero`: positivity $\xi_j \ge 1$ of the
  ceiling support bound and two-sided support inequalities
  $-1 + \xi_j \le \nu_j \le 2 \sum_k |b^k_j| - 1 - \xi_j$ whenever $\det B > 0$ and
  $C_B(\nu) \neq 0$.
* `monomialNumeratorPoly_eq_sum_Icc`, `aeval_monomialNumeratorPoly_eq_sum_Icc`,
  `hasSum_monomialKernelCoeff_nat`, `tsum_monomialKernelCoeff_nat`,
  `hasSum_monomialKernelCoeff_int`, `tsum_monomialKernelCoeff_int`: tight
  integer-box formula and unconditionally convergent $\mathbb{N}^n$- and $\mathbb{Z}^n$-indexed
  series evaluations of `monomialNumeratorPoly`.
* `irreducible_monomial_sub_monomial`, `irreducible_monomialFaceFactor`,
  `monomialFaceFactor_ne_zero_of_det_ne_zero`, `not_associated_monomialFaceFactor_of_ne`,
  `irreducible_and_not_associated_monomialFaceFactor`: irreducibility of coprime
  disjoint-support binomials $X^\alpha - X^\beta$ in `MvPolynomial (Fin n) ℂ`, irreducibility of
  each face factor $p_k$ when $\gcd(b^k) = 1$, and pairwise non-associatedness when $\det B \neq 0$.

## Source correspondence

In `main.tex`:

* Eqs. (2.11), (2.12), (4.46a), (4.46b): `monomialSupportBound_pos`,
  `bounds_of_monomialKernelCoeff_ne_zero`, `monomialKernelCoeff_eq_zero_of_not_bounds`,
  `nonneg_of_monomialKernelCoeff_ne_zero`, `le_two_mul_sum_sub_two_of_monomialKernelCoeff_ne_zero`,
  `monomialNumeratorPoly_eq_sum_Icc`, `aeval_monomialNumeratorPoly_eq_sum_Icc`.
* Eq. (2.9) (numerator series representations): `hasSum_monomialKernelCoeff_nat`,
  `tsum_monomialKernelCoeff_nat`, `hasSum_monomialKernelCoeff_int`,
  `tsum_monomialKernelCoeff_int`.
* Lemma 4.48: `irreducible_monomial_sub_monomial`, `irreducible_monomialFaceFactor`,
  `not_associated_monomialFaceFactor_of_ne`, `irreducible_and_not_associated_monomialFaceFactor`.
-/

public section

open Complex
open scoped BigOperators Matrix

namespace Papers.arxiv_2308_05834

/-! ### 1. Numerator support bounds and series representations -/

section SupportBounds

private theorem sum_mul_adjugate_mul_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (j : Fin n) :
    ∑ i : Fin n, (∑ k : Fin n, v k * Matrix.adjugate B k i) * B i j = B.det * v j := by
  classical
  calc ∑ i : Fin n, (∑ k : Fin n, v k * Matrix.adjugate B k i) * B i j
      = ∑ k : Fin n, v k * ∑ i : Fin n, Matrix.adjugate B k i * B i j := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k : Fin n, v k * (Matrix.adjugate B * B) k j := rfl
    _ = ∑ k : Fin n, v k * (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) k j := by
          simp_rw [Matrix.adjugate_mul]
    _ = B.det * v j := by
          rw [Finset.sum_eq_single j]
          · simp [mul_comm]
          · intro k _ hkj
            simp [hkj]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim

private theorem det_mul_bounds_of_monomialKernelCoeff_ne_zero {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} {ν : Fin n → ℤ} (hν : monomialKernelCoeff B ν ≠ 0)
    (j : Fin n) :
    (∑ k : Fin n, (matrixAbs B k j : ℤ)) - B.det ≤ B.det * ν j ∧
      B.det * ν j ≤ (2 * B.det - 1) * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - B.det := by
  rw [monomialKernelCoeff_def] at hν
  have hfac := Finset.prod_ne_zero_iff.mp hν
  let A := Matrix.adjugate B
  let c : Fin n → ℤ := fun k ↦ 2 * (∑ m : Fin n, (matrixNegPart B m k : ℤ)) - 1
  let u : Fin n → ℤ := fun i ↦ ∑ k : Fin n, ν k * A k i
  let w : Fin n → ℤ := fun i ↦ ∑ k : Fin n, c k * A k i
  have hr : ∀ i : Fin n, w i + 1 ≤ u i ∧ u i ≤ w i + (2 * B.det - 1) := by
    intro i
    have htw : triangleWeight B.det ((∑ k : Fin n, (ν k - c k) * A k i) - 1) ≠ 0 := by
      convert hfac i (Finset.mem_univ i) using 2
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c, A]
      ring
    have hmem : 0 ≤ (∑ k : Fin n, (ν k - c k) * A k i) - 1 ∧
        (∑ k : Fin n, (ν k - c k) * A k i) - 1 ≤ 2 * B.det - 2 := by
      by_contra hnot
      exact htw (triangleWeight_eq_zero_of_not_mem hnot)
    have hsub : (∑ k : Fin n, (ν k - c k) * A k i) = u i - w i := by
      simp only [u, w, sub_mul, Finset.sum_sub_distrib]
    rw [hsub] at hmem
    omega
  let P : Fin n → ℤ := fun i ↦ (matrixPosPart B i j : ℤ)
  let M : Fin n → ℤ := fun i ↦ (matrixNegPart B i j : ℤ)
  have hPM_sub : ∀ i : Fin n, P i - M i = B i j := by
    intro i
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X i j)
      (matrixPosPart_sub_matrixNegPart B)
    simpa [P, M] using h
  have hPM_add : ∀ i : Fin n, P i + M i = (matrixAbs B i j : ℤ) := by
    intro i
    have h : matrixAbs B i j = matrixPosPart B i j + matrixNegPart B i j := by
      rw [matrixAbs_def, Matrix.add_apply]
    dsimp only [P, M]
    exact_mod_cast h.symm
  have huB : ∑ i : Fin n, u i * B i j = B.det * ν j := sum_mul_adjugate_mul_eq B ν j
  have hwB : ∑ i : Fin n, w i * B i j = B.det * c j := sum_mul_adjugate_mul_eq B c j
  have hcj : c j = 2 * (∑ i : Fin n, M i) - 1 := rfl
  have hsum_add : (∑ i : Fin n, P i) + (∑ i : Fin n, M i) =
      ∑ i : Fin n, (matrixAbs B i j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hPM_add i
  constructor
  · have hstep : ∀ i : Fin n,
        w i * B i j + (matrixAbs B i j : ℤ) - 2 * B.det * M i ≤ u i * B i j := by
      intro i
      have hPi : 0 ≤ P i := Nat.cast_nonneg _
      have hMi : 0 ≤ M i := Nat.cast_nonneg _
      have h1 : (w i + 1) * P i ≤ u i * P i := mul_le_mul_of_nonneg_right (hr i).1 hPi
      have h2 : u i * M i ≤ (w i + (2 * B.det - 1)) * M i :=
        mul_le_mul_of_nonneg_right (hr i).2 hMi
      rw [← hPM_sub i, ← hPM_add i]
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, huB, hwB,
      hcj] at hsum
    linarith
  · have hstep : ∀ i : Fin n,
        u i * B i j ≤ w i * B i j + 2 * B.det * P i - (matrixAbs B i j : ℤ) := by
      intro i
      have hPi : 0 ≤ P i := Nat.cast_nonneg _
      have hMi : 0 ≤ M i := Nat.cast_nonneg _
      have h1 : u i * P i ≤ (w i + (2 * B.det - 1)) * P i :=
        mul_le_mul_of_nonneg_right (hr i).2 hPi
      have h2 : (w i + 1) * M i ≤ u i * M i := mul_le_mul_of_nonneg_right (hr i).1 hMi
      rw [← hPM_sub i, ← hPM_add i]
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, huB, hwB,
      hcj] at hsum
    have hlin : B.det * (2 * ∑ i : Fin n, M i - 1) + 2 * B.det * ∑ i : Fin n, P i =
        2 * B.det * ((∑ i : Fin n, P i) + (∑ i : Fin n, M i)) - B.det := by ring
    rw [hlin, hsum_add] at hsum
    linarith

/-- When $\det B > 0$, each ceiling support quantity $\xi_j$ satisfies $\xi_j \ge 1$. -/
theorem monomialSupportBound_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hdet : 0 < B.det)
    (j : Fin n) :
    1 ≤ monomialSupportBound B j := by
  have hcol : 0 < ∑ k : Fin n, matrixAbs B k j := by
    by_contra h0
    have hzero : ∑ k : Fin n, matrixAbs B k j = 0 := Nat.eq_zero_of_not_pos h0
    have hentry : ∀ k : Fin n, B k j = 0 := by
      intro k
      have hk : matrixAbs B k j = 0 :=
        Finset.sum_eq_zero_iff.mp hzero k (Finset.mem_univ k)
      rw [matrixAbs_apply, Int.natAbs_eq_zero] at hk
      exact hk
    exact hdet.ne' (Matrix.det_eq_zero_of_column_eq_zero j hentry)
  rw [monomialSupportBound_def]
  have hnum_pos : (0 : ℚ) < ∑ k : Fin n, (matrixAbs B k j : ℚ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hcol
  have hden_pos : (0 : ℚ) < (B.det : ℚ) := Int.cast_pos.mpr hdet
  have hceil : 0 < ⌈(∑ k : Fin n, (matrixAbs B k j : ℚ)) / (B.det : ℚ)⌉ :=
    Int.ceil_pos.mpr (div_pos hnum_pos hden_pos)
  omega

/-- If $\det B > 0$ and $C_B(\nu) \neq 0$, then every coordinate $\nu_j$ lies in the closed interval
$[-1 + \xi_j,\; 2 \sum_k |b^k_j| - 1 - \xi_j]$. -/
theorem bounds_of_monomialKernelCoeff_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {ν : Fin n → ℤ} (hdet : 0 < B.det) (hν : monomialKernelCoeff B ν ≠ 0) (j : Fin n) :
    -1 + monomialSupportBound B j ≤ ν j ∧
      ν j ≤ 2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j := by
  obtain ⟨hlo, hhi⟩ := det_mul_bounds_of_monomialKernelCoeff_ne_zero hν j
  set S : ℤ := ∑ k : Fin n, (matrixAbs B k j : ℤ)
  have hS_rat : (∑ k : Fin n, (matrixAbs B k j : ℚ)) = (S : ℚ) := by
    simp [S]
  have hdet_q : (0 : ℚ) < (B.det : ℚ) := Int.cast_pos.mpr hdet
  rw [monomialSupportBound_def, hS_rat]
  constructor
  · have h1 : S ≤ (ν j + 1) * B.det := by linarith
    have hq : (S : ℚ) / (B.det : ℚ) ≤ ((ν j + 1 : ℤ) : ℚ) :=
      (div_le_iff₀ hdet_q).mpr (by exact_mod_cast h1)
    have hceil : ⌈(S : ℚ) / (B.det : ℚ)⌉ ≤ ν j + 1 := Int.ceil_le.mpr hq
    omega
  · have h2 : S ≤ (2 * S - 1 - ν j) * B.det := by linarith
    have hq : (S : ℚ) / (B.det : ℚ) ≤ ((2 * S - 1 - ν j : ℤ) : ℚ) :=
      (div_le_iff₀ hdet_q).mpr (by exact_mod_cast h2)
    have hceil : ⌈(S : ℚ) / (B.det : ℚ)⌉ ≤ 2 * S - 1 - ν j := Int.ceil_le.mpr hq
    omega

/-- If $\det B > 0$ and $\nu$ violates $-1 + \xi_j \le \nu_j \le 2 \sum_k |b^k_j| - 1 - \xi_j$
for some coordinate $j$, then $C_B(\nu) = 0$. -/
theorem monomialKernelCoeff_eq_zero_of_not_bounds {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {ν : Fin n → ℤ} (hdet : 0 < B.det)
    (hν : ∃ j : Fin n,
      ¬ (-1 + monomialSupportBound B j ≤ ν j ∧
        ν j ≤ 2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j)) :
    monomialKernelCoeff B ν = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := hν
  exact hj (bounds_of_monomialKernelCoeff_ne_zero hdet hne j)

/-- If $\det B > 0$ and $C_B(\nu) \neq 0$, then $\nu_j \ge 0$ for every coordinate $j$. -/
theorem nonneg_of_monomialKernelCoeff_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {ν : Fin n → ℤ} (hdet : 0 < B.det) (hν : monomialKernelCoeff B ν ≠ 0) (j : Fin n) :
    0 ≤ ν j := by
  have hlo := (bounds_of_monomialKernelCoeff_ne_zero hdet hν j).1
  have hpos := monomialSupportBound_pos hdet j
  omega

/-- If $\det B > 0$ and $C_B(\nu) \neq 0$, then $\nu_j \le 2 \sum_k |b^k_j| - 2$ for every
coordinate $j$. -/
theorem le_two_mul_sum_sub_two_of_monomialKernelCoeff_ne_zero {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} {ν : Fin n → ℤ} (hdet : 0 < B.det)
    (hν : monomialKernelCoeff B ν ≠ 0) (j : Fin n) :
    ν j ≤ 2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 2 := by
  have hhi := (bounds_of_monomialKernelCoeff_ne_zero hdet hν j).2
  have hpos := monomialSupportBound_pos hdet j
  omega

/-- When $\det B > 0$, `monomialNumeratorPoly B` equals the sum over the tight integer box
$\prod_j [-1 + \xi_j,\; 2 \sum_k |b^k_j| - 1 - \xi_j]$. -/
theorem monomialNumeratorPoly_eq_sum_Icc {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) :
    monomialNumeratorPoly B =
      ∑ ν ∈ Fintype.piFinset (fun j : Fin n ↦
          Finset.Icc (-1 + monomialSupportBound B j)
            (2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j)),
        MvPolynomial.C (monomialKernelCoeff B ν : ℂ) *
          ∏ j : Fin n, MvPolynomial.X j ^ (ν j).natAbs := by
  classical
  rw [monomialNumeratorPoly_def]
  let boxNat := Fintype.piFinset
    (fun j : Fin n ↦ Finset.range (2 * (∑ k : Fin n, matrixAbs B k j) + 1))
  let boxInt := Fintype.piFinset (fun j : Fin n ↦
    Finset.Icc (-1 + monomialSupportBound B j)
      (2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j))
  let ι : (Fin n → ℕ) → (Fin n → ℤ) := fun μ j ↦ (μ j : ℤ)
  let g : (Fin n → ℤ) → MvPolynomial (Fin n) ℂ := fun ν ↦
    MvPolynomial.C (monomialKernelCoeff B ν : ℂ) *
      ∏ j : Fin n, MvPolynomial.X j ^ (ν j).natAbs
  have hinj : Function.Injective ι := fun μ₁ μ₂ h ↦
    funext fun j ↦ Nat.cast_injective (congr_fun h j)
  have hterm : ∑ μ ∈ boxNat,
      MvPolynomial.C (monomialKernelCoeff B (fun j ↦ (μ j : ℤ)) : ℂ) *
        (∏ j : Fin n, MvPolynomial.X j ^ μ j) = ∑ μ ∈ boxNat, g (ι μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [g, ι]
  rw [hterm, ← Finset.sum_image (f := g) (fun a _ b _ h ↦ hinj h)]
  refine (Finset.sum_subset (s₁ := boxInt) (s₂ := boxNat.image ι) ?_ ?_).symm
  · intro ν hν
    rw [Finset.mem_image]
    refine ⟨fun j ↦ (ν j).natAbs, ?_, funext fun j ↦ ?_⟩
    · rw [Fintype.mem_piFinset] at hν ⊢
      intro j
      have hj := Finset.mem_Icc.mp (hν j)
      have hpos := monomialSupportBound_pos hdet j
      rw [Finset.mem_range]
      have hsum_cast : (∑ k : Fin n, (matrixAbs B k j : ℤ)) =
          ((∑ k : Fin n, matrixAbs B k j : ℕ) : ℤ) := by simp
      omega
    · rw [Fintype.mem_piFinset] at hν
      have hj := Finset.mem_Icc.mp (hν j)
      have hpos := monomialSupportBound_pos hdet j
      exact Int.natAbs_of_nonneg (by omega)
  · intro ν _ hnot
    rw [Fintype.mem_piFinset] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    rw [Finset.mem_Icc] at hj
    have hzero := monomialKernelCoeff_eq_zero_of_not_bounds hdet ⟨j, hj⟩
    simp [g, hzero]

/-- Tight-box evaluation formula for `monomialNumeratorPoly B` at any $t \in \mathbb{C}^n$ when
$\det B > 0$. -/
theorem aeval_monomialNumeratorPoly_eq_sum_Icc {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialNumeratorPoly B) =
      ∑ ν ∈ Fintype.piFinset (fun j : Fin n ↦
          Finset.Icc (-1 + monomialSupportBound B j)
            (2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j)),
        (monomialKernelCoeff B ν : ℂ) * ∏ j : Fin n, t j ^ (ν j).natAbs := by
  rw [monomialNumeratorPoly_eq_sum_Icc hdet]
  simp

/-- For $\det B > 0$ and any $t \in \mathbb{C}^n$, the finitely supported $\mathbb{N}^n$-series
$\sum_{\nu \in \mathbb{N}^n} C_B(\nu) t^\nu$ sums to
`MvPolynomial.aeval t (monomialNumeratorPoly B)`. -/
theorem hasSum_monomialKernelCoeff_nat {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (t : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun ν : Fin n → ℕ ↦ (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) * vecPow t ν)
      (MvPolynomial.aeval t (monomialNumeratorPoly B)) := by
  rw [aeval_monomialNumeratorPoly]
  refine hasSum_sum_of_ne_finset_zero fun ν hν ↦ ?_
  rw [Fintype.mem_piFinset] at hν
  push Not at hν
  obtain ⟨j, hj⟩ := hν
  rw [Finset.mem_range] at hj
  have hzero : monomialKernelCoeff B (fun i ↦ (ν i : ℤ)) = 0 := by
    by_contra hne
    have hle := le_two_mul_sum_sub_two_of_monomialKernelCoeff_ne_zero hdet hne j
    have hsum_cast : (∑ k : Fin n, (matrixAbs B k j : ℤ)) =
        ((∑ k : Fin n, matrixAbs B k j : ℕ) : ℤ) := by simp
    omega
  simp [hzero]

/-- `tsum` form of the $\mathbb{N}^n$-series representation of `monomialNumeratorPoly B` when
$\det B > 0$. -/
theorem tsum_monomialKernelCoeff_nat {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (t : EuclideanSpace ℂ (Fin n)) :
    (∑' ν : Fin n → ℕ, (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) * vecPow t ν) =
      MvPolynomial.aeval t (monomialNumeratorPoly B) :=
  (hasSum_monomialKernelCoeff_nat hdet t).tsum_eq

/-- For $\det B > 0$ and any $t \in \mathbb{C}^n$, the finitely supported $\mathbb{Z}^n$-series
$\sum_{\nu \in \mathbb{Z}^n} C_B(\nu) t^\nu$ sums to
`MvPolynomial.aeval t (monomialNumeratorPoly B)`. -/
theorem hasSum_monomialKernelCoeff_int {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (t : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun ν : Fin n → ℤ ↦ (monomialKernelCoeff B ν : ℂ) * vecZPow t ν)
      (MvPolynomial.aeval t (monomialNumeratorPoly B)) := by
  rw [aeval_monomialNumeratorPoly_eq_sum_Icc hdet t]
  let boxInt := Fintype.piFinset (fun j : Fin n ↦
    Finset.Icc (-1 + monomialSupportBound B j)
      (2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j))
  have hcongr : (∑ ν ∈ boxInt,
      (monomialKernelCoeff B ν : ℂ) * ∏ j : Fin n, t j ^ (ν j).natAbs) =
      ∑ ν ∈ boxInt, (monomialKernelCoeff B ν : ℂ) * vecZPow t ν := by
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    congr 1
    rw [vecZPow_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.mem_piFinset] at hν
    have hj := Finset.mem_Icc.mp (hν j)
    have hpos := monomialSupportBound_pos hdet j
    have hnn : 0 ≤ ν j := by omega
    conv_rhs => rw [← Int.natAbs_of_nonneg hnn, zpow_natCast]
  rw [hcongr]
  refine hasSum_sum_of_ne_finset_zero fun ν hν ↦ ?_
  rw [Fintype.mem_piFinset] at hν
  push Not at hν
  obtain ⟨j, hj⟩ := hν
  rw [Finset.mem_Icc] at hj
  have hzero := monomialKernelCoeff_eq_zero_of_not_bounds hdet ⟨j, hj⟩
  simp [hzero]

/-- `tsum` form of the $\mathbb{Z}^n$-series representation of `monomialNumeratorPoly B` when
$\det B > 0$. -/
theorem tsum_monomialKernelCoeff_int {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : 0 < B.det) (t : EuclideanSpace ℂ (Fin n)) :
    (∑' ν : Fin n → ℤ, (monomialKernelCoeff B ν : ℂ) * vecZPow t ν) =
      MvPolynomial.aeval t (monomialNumeratorPoly B) :=
  (hasSum_monomialKernelCoeff_int hdet t).tsum_eq

end SupportBounds

/-! ### 2. Irreducibility and pairwise non-associatedness of face binomials -/

section Irreducibility

private theorem irreducible_X_pow_sub_C_of_sq_eq_neg_one {d : ℕ} {K : Type*} [Field K]
    {i a : K} (hd : d ≠ 0) (hi : i ^ 2 = -1)
    (ha : ∀ p : ℕ, p.Prime → p ∣ d → ∀ b : K, b ^ p ≠ a) :
    Irreducible (Polynomial.X ^ d - Polynomial.C a) := by
  induction d using induction_on_primes generalizing K i a with
  | zero => exact (hd rfl).elim
  | one => simpa using Polynomial.irreducible_X_sub_C a
  | prime_mul p m hp IH =>
    have hm : m ≠ 0 := right_ne_zero_of_mul hd
    rw [mul_comm]
    have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) :=
      irreducible_X_pow_sub_C_of_prime hp (ha p hp (dvd_mul_right p m))
    apply irreducible_X_pow_mul_sub_C hirr
    let _ : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C a)) := ⟨hirr⟩
    have hi' : (AdjoinRoot.of (Polynomial.X ^ p - Polynomial.C a) i) ^ 2 = -1 := by
      rw [← map_pow, hi, map_neg, map_one]
    refine IH hm hi' fun q hq hqm b hb ↦ ?_
    have hnorm : (Algebra.norm K b) ^ q = (-1 : K) ^ p * -a := by
      rw [← map_pow, hb, norm_root_X_pow_sub_C hp.ne_zero]
    have hqdvd : q ∣ p * m := dvd_mul_of_dvd_right hqm p
    by_cases hp2 : p = 2
    · subst hp2
      have hnorm2 : (Algebra.norm K b) ^ q = -a := by simpa using hnorm
      by_cases hq2 : q = 2
      · subst hq2
        refine ha 2 hq hqdvd (i * Algebra.norm K b) ?_
        rw [mul_pow, hi, hnorm2]
        ring
      · have hqodd : Odd q := hq.odd_of_ne_two hq2
        refine ha q hq hqdvd (-Algebra.norm K b) ?_
        rw [hqodd.neg_pow, hnorm2, neg_neg]
    · have hpodd : Odd p := hp.odd_of_ne_two hp2
      refine ha q hq hqdvd (Algebra.norm K b) ?_
      rw [hnorm, hpodd.neg_one_pow, neg_one_mul, neg_neg]

private theorem eq_C_coeff_zero_of_forall_degreeOf_eq_zero {σ : Type*}
    {r : MvPolynomial σ ℂ} (hdeg : ∀ j : σ, r.degreeOf j = 0) :
    r = MvPolynomial.C (r.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    simp
  · have hnot : m ∉ r.support := by
      intro hmem
      apply hm
      ext j
      have hle := MvPolynomial.le_degreeOf_of_mem_support j hmem
      rw [hdeg j] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp [MvPolynomial.coeff_C, Ne.symm hm]

private theorem prod_X_pow_eq_monomial_equivFunOnFinite {σ : Type*} [Fintype σ] (γ : σ → ℕ) :
    (∏ j : σ, (MvPolynomial.X j : MvPolynomial σ ℂ) ^ γ j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

private theorem isPrimitive_C_monomial_mul_X_pow_sub_C_monomial {σ : Type*}
    {α' β' : σ →₀ ℕ} (hdisj : ∀ j : σ, α' j = 0 ∨ β' j = 0) {d : ℕ} (hd : d ≠ 0) :
    (Polynomial.C (MvPolynomial.monomial α' (1 : ℂ)) * Polynomial.X ^ d -
      Polynomial.C (MvPolynomial.monomial β' (1 : ℂ))).IsPrimitive := by
  let P : MvPolynomial σ ℂ := MvPolynomial.monomial α' 1
  let Q : MvPolynomial σ ℂ := MvPolynomial.monomial β' 1
  have hP_ne : P ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hQ_ne : Q ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  intro r ⟨g, hg⟩
  have hrP : P = r * g.coeff d := by
    have hc := congrArg (fun p ↦ p.coeff d) hg
    simpa [P, Q, Polynomial.coeff_C_mul, Polynomial.coeff_C, hd] using hc
  have hrQ : -Q = r * g.coeff 0 := by
    have hc := congrArg (fun p ↦ p.coeff 0) hg
    simpa [P, Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hd.symm] using hc
  have hr_ne : r ≠ 0 := left_ne_zero_of_mul (hrP ▸ hP_ne)
  have hgd_ne : g.coeff d ≠ 0 := right_ne_zero_of_mul (hrP ▸ hP_ne)
  have hg0_ne : g.coeff 0 ≠ 0 := right_ne_zero_of_mul (hrQ ▸ neg_ne_zero.mpr hQ_ne)
  have hdeg0 : ∀ j : σ, r.degreeOf j = 0 := by
    intro j
    have hdP : r.degreeOf j ≤ α' j := by
      have h1 := MvPolynomial.degreeOf_mul_eq (n := j) hr_ne hgd_ne
      rw [← hrP, MvPolynomial.degreeOf_monomial_eq α' j one_ne_zero] at h1
      omega
    have hdQ : r.degreeOf j ≤ β' j := by
      have h1 := MvPolynomial.degreeOf_mul_eq (n := j) hr_ne hg0_ne
      rw [← hrQ, MvPolynomial.degreeOf_neg,
        MvPolynomial.degreeOf_monomial_eq β' j one_ne_zero] at h1
      omega
    rcases hdisj j with h0 | h0 <;> omega
  have hrC := eq_C_coeff_zero_of_forall_degreeOf_eq_zero hdeg0
  have hc0 : r.coeff 0 ≠ 0 := by
    intro h0
    apply hr_ne
    rw [hrC, h0, map_zero]
  rw [hrC]
  exact (IsUnit.mk0 (r.coeff 0) hc0).map MvPolynomial.C

private theorem irreducible_C_monomial_mul_X_pow_sub_C_monomial {σ : Type*}
    {α' β' : σ →₀ ℕ} (hdisj' : ∀ j : σ, α' j = 0 ∨ β' j = 0) {d : ℕ} (hd : d ≠ 0)
    (hnopow : ∀ p : ℕ, p.Prime → p ∣ d → ∃ j : σ, ¬ p ∣ α' j + β' j) :
    Irreducible (Polynomial.C (MvPolynomial.monomial α' (1 : ℂ)) * Polynomial.X ^ d -
      Polynomial.C (MvPolynomial.monomial β' (1 : ℂ))) := by
  let R := MvPolynomial σ ℂ
  let P : R := MvPolynomial.monomial α' 1
  let Q : R := MvPolynomial.monomial β' 1
  let f : Polynomial R := Polynomial.C P * Polynomial.X ^ d - Polynomial.C Q
  have hprim : f.IsPrimitive := isPrimitive_C_monomial_mul_X_pow_sub_C_monomial hdisj' hd
  let F := FractionRing R
  refine hprim.irreducible_of_irreducible_map_of_injective (IsFractionRing.injective R F) ?_
  have hP_ne : P ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hQ_ne : Q ≠ 0 := MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hpF_ne : algebraMap R F P ≠ 0 := fun h ↦
    hP_ne ((injective_iff_map_eq_zero (algebraMap R F)).mp (IsFractionRing.injective R F) P h)
  let a : F := algebraMap R F Q / algebraMap R F P
  have hmap_eq : f.map (algebraMap R F) =
      (Polynomial.X ^ d - Polynomial.C a) * Polynomial.C (algebraMap R F P) := by
    change (Polynomial.C P * Polynomial.X ^ d - Polynomial.C Q).map (algebraMap R F) = _
    dsimp only [a]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, sub_mul, mul_comm (Polynomial.X ^ d),
      ← Polynomial.C_mul, div_mul_cancel₀ _ hpF_ne]
  have huC : IsUnit (Polynomial.C (algebraMap R F P)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hpF_ne)
  have hassoc : Associated (Polynomial.X ^ d - Polynomial.C a) (f.map (algebraMap R F)) :=
    ⟨huC.unit, hmap_eq.symm⟩
  refine hassoc.irreducible ?_
  let iF : F := algebraMap R F (MvPolynomial.C Complex.I)
  have hiF : iF ^ 2 = -1 := by
    change (algebraMap R F (MvPolynomial.C Complex.I)) ^ 2 = -1
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
  refine irreducible_X_pow_sub_C_of_sq_eq_neg_one hd hiF fun p hp hpd b hb ↦ ?_
  obtain ⟨u, v, hv_mem, huv⟩ := IsFractionRing.div_surjective (A := R) b
  have hv_ne : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv_mem
  have hvp_ne : v ^ p ≠ 0 := pow_ne_zero p hv_ne
  have hvpF_ne : algebraMap R F (v ^ p) ≠ 0 := fun h ↦
    hvp_ne ((injective_iff_map_eq_zero (algebraMap R F)).mp (IsFractionRing.injective R F) _ h)
  have hfrac : algebraMap R F (u ^ p) / algebraMap R F (v ^ p) =
      algebraMap R F Q / algebraMap R F P := by
    rw [map_pow, map_pow, ← div_pow, huv, hb]
  have hmulF : algebraMap R F (u ^ p * P) = algebraMap R F (Q * v ^ p) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hvpF_ne hpF_ne).mp hfrac
  have hmulR : u ^ p * P = Q * v ^ p := IsFractionRing.injective R F hmulF
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_pow hp.ne_zero, zero_mul] at hmulR
    exact mul_ne_zero hQ_ne hvp_ne hmulR.symm
  obtain ⟨j, hj⟩ := hnopow p hp hpd
  apply hj
  have hdeg_eq : p * u.degreeOf j + α' j = β' j + p * v.degreeOf j := by
    have hL : (u ^ p * P).degreeOf j = p * u.degreeOf j + α' j := by
      rw [MvPolynomial.degreeOf_mul_eq (pow_ne_zero p hu_ne) hP_ne,
        MvPolynomial.degreeOf_pow_eq j u p hu_ne,
        MvPolynomial.degreeOf_monomial_eq α' j one_ne_zero]
    have hR : (Q * v ^ p).degreeOf j = β' j + p * v.degreeOf j := by
      rw [MvPolynomial.degreeOf_mul_eq hQ_ne hvp_ne,
        MvPolynomial.degreeOf_pow_eq j v p hv_ne,
        MvPolynomial.degreeOf_monomial_eq β' j one_ne_zero]
    rw [← hL, hmulR, hR]
  rcases hdisj' j with hα0 | hβ0
  · rw [hα0] at hdeg_eq ⊢
    rw [zero_add]
    refine ⟨u.degreeOf j - v.degreeOf j, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rw [hβ0] at hdeg_eq ⊢
    rw [add_zero]
    refine ⟨v.degreeOf j - u.degreeOf j, ?_⟩
    rw [Nat.mul_sub]
    omega

private theorem irreducible_prod_X_pow_sub_of_ne_zero {n : ℕ} {α β : Fin n → ℕ}
    (hdisj : ∀ i : Fin n, α i = 0 ∨ β i = 0)
    (hgcd : (Finset.univ.gcd fun i : Fin n ↦ α i + β i) = 1)
    {i₀ : Fin n} (hd : α i₀ ≠ 0) :
    Irreducible
      ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i) -
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ β i)) := by
  have hβ0 : β i₀ = 0 := (hdisj i₀).resolve_left hd
  let e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial {i : Fin n // i ≠ i₀} ℂ) :=
    (MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe i₀).symm).trans
      (MvPolynomial.optionEquivLeft ℂ {i : Fin n // i ≠ i₀})
  have he_prod : ∀ γ : Fin n → ℕ,
      e (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ γ i) =
        Polynomial.C (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun j : {i : Fin n // i ≠ i₀} ↦ γ j.1)) (1 : ℂ)) *
          Polynomial.X ^ γ i₀ := by
    intro γ
    rw [map_prod]
    simp_rw [map_pow]
    rw [← (Equiv.optionSubtypeNe i₀).prod_comp, Fintype.prod_option]
    have hnone : e (MvPolynomial.X (Equiv.optionSubtypeNe i₀ none)) = Polynomial.X := by
      change MvPolynomial.optionEquivLeft ℂ {i : Fin n // i ≠ i₀}
        (MvPolynomial.rename (Equiv.optionSubtypeNe i₀).symm
          (MvPolynomial.X (Equiv.optionSubtypeNe i₀ none))) = Polynomial.X
      rw [MvPolynomial.rename_X, Equiv.symm_apply_apply, MvPolynomial.optionEquivLeft_X_none]
    have hsome : ∀ j : {i : Fin n // i ≠ i₀},
        e (MvPolynomial.X (Equiv.optionSubtypeNe i₀ (some j))) =
          Polynomial.C (MvPolynomial.X j) := by
      intro j
      change MvPolynomial.optionEquivLeft ℂ {i : Fin n // i ≠ i₀}
        (MvPolynomial.rename (Equiv.optionSubtypeNe i₀).symm
          (MvPolynomial.X (Equiv.optionSubtypeNe i₀ (some j)))) = Polynomial.C (MvPolynomial.X j)
      rw [MvPolynomial.rename_X, Equiv.symm_apply_apply, MvPolynomial.optionEquivLeft_X_some]
    simp_rw [hnone, hsome, ← map_pow, ← map_prod, prod_X_pow_eq_monomial_equivFunOnFinite]
    rw [Equiv.optionSubtypeNe_none, mul_comm]
    rfl
  rw [← MulEquiv.irreducible_iff (f := e), map_sub, he_prod α, he_prod β, hβ0, pow_zero, mul_one]
  refine irreducible_C_monomial_mul_X_pow_sub_C_monomial (fun j ↦ hdisj j.1) hd fun p hp hpd ↦ ?_
  by_contra hall
  push Not at hall
  have hdvd_all : ∀ m : Fin n, p ∣ α m + β m := by
    intro m
    by_cases hm : m = i₀
    · subst hm
      rw [hβ0, add_zero]
      exact hpd
    · exact hall ⟨m, hm⟩
  have hp1 : p ∣ Finset.univ.gcd (fun m : Fin n ↦ α m + β m) :=
    Finset.dvd_gcd fun m _ ↦ hdvd_all m
  rw [hgcd] at hp1
  exact hp.not_dvd_one hp1

/-- Any binomial $\prod_i X_i^{\alpha_i} - \prod_i X_i^{\beta_i}$ in `MvPolynomial (Fin n) ℂ` with
disjoint exponent supports ($\alpha_i = 0$ or $\beta_i = 0$ for all $i$) and coprime exponent sum
$\gcd_i (\alpha_i + \beta_i) = 1$ is irreducible. -/
theorem irreducible_monomial_sub_monomial {n : ℕ} {α β : Fin n → ℕ}
    (hdisj : ∀ i : Fin n, α i = 0 ∨ β i = 0)
    (hgcd : (Finset.univ.gcd fun i : Fin n ↦ α i + β i) = 1) :
    Irreducible
      ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i) -
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ β i)) := by
  have hex : ∃ i₀ : Fin n, α i₀ + β i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (Finset.univ.gcd fun i : Fin n ↦ α i + β i) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ ↦ hall i
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  by_cases hα0 : α i₀ = 0
  · have hβ_ne : β i₀ ≠ 0 := by omega
    have hdisj_symm : ∀ i : Fin n, β i = 0 ∨ α i = 0 := fun i ↦ (hdisj i).symm
    have hgcd_symm : (Finset.univ.gcd fun i : Fin n ↦ β i + α i) = 1 := by
      simp_rw [add_comm]
      exact hgcd
    have hirr := irreducible_prod_X_pow_sub_of_ne_zero hdisj_symm hgcd_symm hβ_ne
    have hneg : Associated
        ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ β i) -
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i))
        ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i) -
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ β i)) :=
      ⟨-1, by simp⟩
    exact hneg.irreducible hirr
  · exact irreducible_prod_X_pow_sub_of_ne_zero hdisj hgcd hα0

/-- When the $k$-th row of $B \in \mathbb{Z}^{n \times n}$ has coprime entries (`rowGcd B k = 1`),
the face binomial $p_k(X) = X^{(b_-)^k} - X^{(b_+)^k}$ is irreducible in
`MvPolynomial (Fin n) ℂ`. -/
theorem irreducible_monomialFaceFactor {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {k : Fin n}
    (hgcd : rowGcd B k = 1) :
    Irreducible (monomialFaceFactor B k) := by
  rw [monomialFaceFactor_def]
  refine irreducible_monomial_sub_monomial
    (fun i ↦ (matrixPosPart_eq_zero_or_matrixNegPart_eq_zero B k i).symm) ?_
  have hsum : ∀ i : Fin n, matrixNegPart B k i + matrixPosPart B k i = (B k i).natAbs := by
    intro i
    rw [add_comm, ← Matrix.add_apply, ← matrixAbs_def, matrixAbs_apply]
  simp_rw [hsum]
  rwa [← rowGcd_def]

/-- When $\det B \neq 0$, every face binomial $p_k(X) = X^{(b_-)^k} - X^{(b_+)^k}$ is nonzero in
`MvPolynomial (Fin n) ℂ`. -/
theorem monomialFaceFactor_ne_zero_of_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) (k : Fin n) :
    monomialFaceFactor B k ≠ 0 := by
  rw [monomialFaceFactor_def, prod_X_pow_eq_monomial_equivFunOnFinite,
    prod_X_pow_eq_monomial_equivFunOnFinite, sub_ne_zero]
  intro heq
  have hrow : ∀ m : Fin n, B k m = 0 := by
    intro m
    have hcoeff := congrArg
      (fun p : MvPolynomial (Fin n) ℂ ↦
        p.coeff (Finsupp.equivFunOnFinite.symm (matrixNegPart B k))) heq
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    have hfun : matrixPosPart B k = matrixNegPart B k := by
      by_contra hne
      have hne' : Finsupp.equivFunOnFinite.symm (matrixPosPart B k) ≠
          Finsupp.equivFunOnFinite.symm (matrixNegPart B k) :=
        fun h ↦ hne (Finsupp.equivFunOnFinite.symm.injective h)
      simp [hne'] at hcoeff
    have hm := congr_fun hfun m
    have hsub := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X k m)
      (matrixPosPart_sub_matrixNegPart B)
    simp only [Matrix.sub_apply, Matrix.map_apply] at hsub
    rw [hm, sub_self] at hsub
    exact hsub.symm
  exact hdet (Matrix.det_eq_zero_of_row_eq_zero k hrow)

/-- When $\det B \neq 0$, distinct rows $j \neq k$ give non-associated face binomials
$p_j(X)$ and $p_k(X)$ in `MvPolynomial (Fin n) ℂ`. -/
theorem not_associated_monomialFaceFactor_of_ne {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) {j k : Fin n} (hjk : j ≠ k) :
    ¬ Associated (monomialFaceFactor B j) (monomialFaceFactor B k) := by
  rintro ⟨u, hu⟩
  have hu_ne : (u : MvPolynomial (Fin n) ℂ) ≠ 0 := u.ne_zero
  have huinv_ne : ((u⁻¹ : (MvPolynomial (Fin n) ℂ)ˣ) : MvPolynomial (Fin n) ℂ) ≠ 0 := u⁻¹.ne_zero
  have hdeg_u : ∀ i : Fin n, (u : MvPolynomial (Fin n) ℂ).degreeOf i = 0 := by
    intro i
    have h1 := MvPolynomial.degreeOf_mul_eq (n := i) hu_ne huinv_ne
    rw [Units.mul_inv, MvPolynomial.degreeOf_one] at h1
    omega
  let c : ℂ := (u : MvPolynomial (Fin n) ℂ).coeff 0
  have huC : (u : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c :=
    eq_C_coeff_zero_of_forall_degreeOf_eq_zero hdeg_u
  let α : Fin n → Fin n →₀ ℕ := fun r ↦ Finsupp.equivFunOnFinite.symm (matrixNegPart B r)
  let β : Fin n → Fin n →₀ ℕ := fun r ↦ Finsupp.equivFunOnFinite.symm (matrixPosPart B r)
  have hαβ_ne : ∀ r : Fin n, α r ≠ β r := by
    intro r hr
    apply monomialFaceFactor_ne_zero_of_det_ne_zero hdet r
    rw [monomialFaceFactor_def, prod_X_pow_eq_monomial_equivFunOnFinite,
      prod_X_pow_eq_monomial_equivFunOnFinite]
    change MvPolynomial.monomial (α r) 1 - MvPolynomial.monomial (β r) 1 = 0
    rw [hr, sub_self]
  have hface : ∀ r : Fin n, monomialFaceFactor B r =
      MvPolynomial.monomial (α r) 1 - MvPolynomial.monomial (β r) 1 := by
    intro r
    rw [monomialFaceFactor_def, prod_X_pow_eq_monomial_equivFunOnFinite,
      prod_X_pow_eq_monomial_equivFunOnFinite]
  rw [hface j, hface k, huC, mul_comm _ (MvPolynomial.C c), mul_sub,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one] at hu
  have hc_αk := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff (α k)) hu
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte,
    (hαβ_ne k).symm, sub_zero] at hc_αk
  by_cases hαeq : α j = α k
  · have hβne : β j ≠ α k := hαeq ▸ (hαβ_ne j).symm
    simp only [hαeq, ↓reduceIte, hβne, sub_zero] at hc_αk
    rw [hc_αk] at hu
    have hc_βk := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff (β k)) hu
    have hαj_ne_βk : α j ≠ β k := hαeq ▸ hαβ_ne k
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hαj_ne_βk,
      hαβ_ne k, ↓reduceIte, zero_sub, neg_inj] at hc_βk
    have hβeq : β j = β k := by
      by_contra hne
      simp [hne] at hc_βk
    have hneg_eq : matrixNegPart B j = matrixNegPart B k :=
      Finsupp.equivFunOnFinite.symm.injective hαeq
    have hpos_eq : matrixPosPart B j = matrixPosPart B k :=
      Finsupp.equivFunOnFinite.symm.injective hβeq
    have hrow_eq : B j = B k := by
      ext m
      have hj := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X j m)
        (matrixPosPart_sub_matrixNegPart B)
      have hk := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X k m)
        (matrixPosPart_sub_matrixNegPart B)
      simp only [Matrix.sub_apply, Matrix.map_apply] at hj hk
      rw [← hj, ← hk, hpos_eq, hneg_eq]
    exact hdet (Matrix.det_zero_of_row_eq hjk hrow_eq)
  · have hβeq : β j = α k := by
      by_contra hne
      simp [hαeq, hne] at hc_αk
    simp only [hαeq, hβeq, ↓reduceIte, zero_sub] at hc_αk
    have hc_val : c = -1 := neg_eq_iff_eq_neg.mp hc_αk
    rw [hc_val] at hu
    have hc_βk := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff (β k)) hu
    have hβj_ne_βk : β j ≠ β k := hβeq ▸ hαβ_ne k
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hβj_ne_βk,
      hαβ_ne k, ↓reduceIte, sub_zero] at hc_βk
    have hα_βk : α j = β k := by
      by_contra hne
      simp [hne] at hc_βk
    have hpos_neg : matrixPosPart B j = matrixNegPart B k :=
      Finsupp.equivFunOnFinite.symm.injective hβeq
    have hneg_pos : matrixNegPart B j = matrixPosPart B k :=
      Finsupp.equivFunOnFinite.symm.injective hα_βk
    have hrow_neg : B j = (-1 : ℤ) • B k := by
      ext m
      have hj := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X j m)
        (matrixPosPart_sub_matrixNegPart B)
      have hk := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X k m)
        (matrixPosPart_sub_matrixNegPart B)
      simp only [Matrix.sub_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hj hk ⊢
      rw [← hj, ← hk, hpos_neg, hneg_pos]
      ring
    have hdet_zero : B.det = 0 := by
      calc B.det = (B.updateRow j (B j)).det := by rw [Matrix.updateRow_eq_self]
        _ = (B.updateRow j ((-1 : ℤ) • B k)).det := by rw [hrow_neg]
        _ = (-1 : ℤ) * (B.updateRow j (B k)).det := Matrix.det_updateRow_smul B j (-1) (B k)
        _ = 0 := by rw [Matrix.det_updateRow_eq_zero hjk.symm, mul_zero]
    exact hdet hdet_zero

/-- When $\det B \neq 0$ and every row of $B$ has coprime entries (`∀ j, rowGcd B j = 1`), the $n$
face binomials $p_1(X), \dots, p_n(X)$ are pairwise non-associated irreducible polynomials in
`MvPolynomial (Fin n) ℂ`. -/
theorem irreducible_and_not_associated_monomialFaceFactor {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) (hgcd : ∀ j : Fin n, rowGcd B j = 1) :
    (∀ k : Fin n, Irreducible (monomialFaceFactor B k)) ∧
      Pairwise fun j k ↦ ¬ Associated (monomialFaceFactor B j) (monomialFaceFactor B k) :=
  ⟨fun k ↦ irreducible_monomialFaceFactor (hgcd k),
    fun _ _ hjk ↦ not_associated_monomialFaceFactor_of_ne hdet hjk⟩

end Irreducibility

end Papers.arxiv_2308_05834
