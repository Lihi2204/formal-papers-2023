module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lower Triangular Toeplitz Inversion and Discrete Convolution

This module formalizes the finite lower triangular Toeplitz matrix representation `T(U_N)`,
the recursive formula for the entries `g_k` of its inverse `G(U_N) = T⁻¹(U_N)`, and the recovery
of Markov parameters `h_k` from discrete input-output convolution in `arXiv:2306.11805`.

## Main declarations

* `Papers.«arxiv-2306.11805».lowerToeplitz`: `(N + 1) × (N + 1)` lower triangular Toeplitz matrix
  constructed from a coefficient sequence `u : ℕ → K` via `Matrix.toeplitz`.
* `Papers.«arxiv-2306.11805».toeplitzInvCoeff`: recursive inverse Toeplitz sequence `g_k` for
  `u 0 ≠ 0`.
* `Papers.«arxiv-2306.11805».lowerToeplitz_mul_inv`,
  `Papers.«arxiv-2306.11805».inv_mul_lowerToeplitz`,
  `Papers.«arxiv-2306.11805».inv_lowerToeplitz`: two-sided inverse and `Matrix.inv` identity
  `T⁻¹(U_N) = G(U_N)`.
* `Papers.«arxiv-2306.11805».discreteConvolution`,
  `Papers.«arxiv-2306.11805».discreteConvolution_eq_paper_sum`,
  `Papers.«arxiv-2306.11805».deconvolve_markov_params`: discrete convolution and closed-form
  deconvolution of Markov parameters `h_k = ∑_{j=0}^k g_{k-j} y_j`.

## Source correspondence

* Appendix A, Lemma `\label{lm:toeplitz}` (`closed_delay.tex`,
  lines 507--524): `lowerToeplitz`, `toeplitzInvCoeff`, `lowerToeplitz_mul_inv`,
  `inv_mul_lowerToeplitz`, `inv_lowerToeplitz`.
* Section 4, Proposition `\label{th:convolution}` (`closed_delay.tex`, lines 277--292):
  `discreteConvolution`, `discreteConvolution_eq_paper_sum`, `deconvolve_markov_params`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Finset Matrix

/-- The `(N + 1) × (N + 1)` lower triangular Toeplitz matrix `T(U_N)` associated with a sequence
`u : ℕ → K`, having `(i, j)` entry `u (i - j)` for `j ≤ i` and `0` for `i < j`. -/
noncomputable def lowerToeplitz (N : ℕ) {K : Type*} [Zero K] (u : ℕ → K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  Matrix.toeplitz (N + 1) fun d ↦ if 0 ≤ d then u d.toNat else 0

/-- Definitional expansion of `lowerToeplitz`. -/
theorem lowerToeplitz_def (N : ℕ) {K : Type*} [Zero K] (u : ℕ → K) :
    lowerToeplitz N u = Matrix.toeplitz (N + 1) fun d ↦ if 0 ≤ d then u d.toNat else 0 :=
  rfl

/-- Lower-triangular entries (`j ≤ i`) of `lowerToeplitz N u` equal `u (i - j)`. -/
@[simp]
theorem lowerToeplitz_apply_of_le (N : ℕ) {K : Type*} [Zero K] (u : ℕ → K)
    {i j : Fin (N + 1)} (hij : j.1 ≤ i.1) :
    lowerToeplitz N u i j = u (i.1 - j.1) := by
  have htoNat : ((i : ℤ) - (j : ℤ)).toNat = i.1 - j.1 := by omega
  have h0 : (0 : ℤ) ≤ (i : ℤ) - (j : ℤ) := by omega
  simp only [lowerToeplitz_def, Matrix.toeplitz_apply, h0, ↓reduceIte, htoNat]

/-- Strictly upper-triangular entries (`i < j`) of `lowerToeplitz N u` vanish. -/
@[simp]
theorem lowerToeplitz_apply_of_lt (N : ℕ) {K : Type*} [Zero K] (u : ℕ → K)
    {i j : Fin (N + 1)} (hij : i.1 < j.1) :
    lowerToeplitz N u i j = 0 := by
  have h0 : ¬ ((0 : ℤ) ≤ (i : ℤ) - (j : ℤ)) := by omega
  simp only [lowerToeplitz_def, Matrix.toeplitz_apply, h0, ↓reduceIte]

/-- `lowerToeplitz N u` is a Toeplitz matrix in the sense of `Matrix.IsToeplitz`. -/
theorem isToeplitz_lowerToeplitz (N : ℕ) {K : Type*} [Zero K] (u : ℕ → K) :
    (lowerToeplitz N u).IsToeplitz :=
  Matrix.isToeplitz_toeplitz (N + 1) _

/-- Recursive inverse Toeplitz coefficients `g_k` for a sequence `u : ℕ → K` over a field `K`:
`g_0 = u_0⁻¹` and `g_{k+1} = -u_0⁻¹ * ∑_{j=0}^k u_{k+1-j} * g_j`. -/
noncomputable def toeplitzInvCoeff {K : Type*} [Field K] (u : ℕ → K) : ℕ → K
  | 0 => (u 0)⁻¹
  | k + 1 =>
    -(u 0)⁻¹ *
      ∑ j ∈ (range (k + 1)).attach, u (k + 1 - j.1) * toeplitzInvCoeff u j.1
termination_by k => k
decreasing_by
  have hj : j.1 < k + 1 := mem_range.mp j.2
  omega

/-- Base value `g_0 = u_0⁻¹` of `toeplitzInvCoeff`. -/
@[simp]
theorem toeplitzInvCoeff_zero {K : Type*} [Field K] (u : ℕ → K) :
    toeplitzInvCoeff u 0 = (u 0)⁻¹ := by
  rw [toeplitzInvCoeff]

/-- Inductive step `g_{k+1} = -u_0⁻¹ * ∑_{j=0}^k u_{k+1-j} * g_j` of `toeplitzInvCoeff`. -/
theorem toeplitzInvCoeff_succ {K : Type*} [Field K] (u : ℕ → K) (k : ℕ) :
    toeplitzInvCoeff u (k + 1) =
      -(u 0)⁻¹ * ∑ j ∈ range (k + 1), u (k + 1 - j) * toeplitzInvCoeff u j := by
  rw [toeplitzInvCoeff]
  congr 1
  exact sum_attach (range (k + 1)) fun j ↦ u (k + 1 - j) * toeplitzInvCoeff u j

/-- Cauchy-product cancellation `∑_{j=0}^k u_{k-j} * g_j = 0` for `1 ≤ k` when `u 0 ≠ 0`. -/
theorem sum_mul_toeplitzInvCoeff_eq_zero {K : Type*} [Field K] {u : ℕ → K}
    (hu0 : u 0 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (k + 1), u (k - j) * toeplitzInvCoeff u j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [sum_range_succ, Nat.sub_self, toeplitzInvCoeff_succ]
  have hmul : u 0 * -(u 0)⁻¹ = -1 := by
    rw [mul_neg, mul_inv_cancel₀ hu0]
  calc
    (∑ j ∈ range (m + 1), u (m + 1 - j) * toeplitzInvCoeff u j) +
        u 0 * (-(u 0)⁻¹ * ∑ j ∈ range (m + 1), u (m + 1 - j) * toeplitzInvCoeff u j)
      = (∑ j ∈ range (m + 1), u (m + 1 - j) * toeplitzInvCoeff u j) +
          (u 0 * -(u 0)⁻¹) * ∑ j ∈ range (m + 1), u (m + 1 - j) * toeplitzInvCoeff u j := by
        ring
    _ = 0 := by
        rw [hmul]
        ring

/-- Right-inverse identity `T(U_N) * G(U_N) = I_{N+1}` when `u 0 ≠ 0` (`\label{lm:toeplitz}`). -/
theorem lowerToeplitz_mul_inv (N : ℕ) {K : Type*} [Field K] {u : ℕ → K} (hu0 : u 0 ≠ 0) :
    lowerToeplitz N u * lowerToeplitz N (toeplitzInvCoeff u) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij_lt : i.1 < j.1
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    rw [Matrix.one_apply_ne hne]
    refine sum_eq_zero fun r _ ↦ ?_
    by_cases hir : r.1 ≤ i.1
    · have hrj : r.1 < j.1 := by omega
      rw [lowerToeplitz_apply_of_lt N (toeplitzInvCoeff u) hrj, mul_zero]
    · have hir' : i.1 < r.1 := Nat.lt_of_not_ge hir
      rw [lowerToeplitz_apply_of_lt N u hir', zero_mul]
  · by_cases hij_eq : i = j
    · subst hij_eq
      rw [Matrix.one_apply_eq, sum_eq_single i]
      · simp [mul_inv_cancel₀ hu0]
      · intro r _ hri
        by_cases hir : r.1 ≤ i.1
        · have hir_lt : r.1 < i.1 := lt_of_le_of_ne hir (Fin.val_ne_of_ne hri)
          rw [lowerToeplitz_apply_of_lt N (toeplitzInvCoeff u) hir_lt, mul_zero]
        · have hri_lt : i.1 < r.1 := Nat.lt_of_not_ge hir
          rw [lowerToeplitz_apply_of_lt N u hri_lt, zero_mul]
      · intro hi_mem
        exact absurd (mem_univ i) hi_mem
    · have hij_gt : j.1 < i.1 := by
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij_eq
        omega
      have hiN : i.1 < N + 1 := i.2
      rw [Matrix.one_apply_ne hij_eq]
      let f : ℕ → K := fun m ↦ u (i.1 - j.1 - m) * toeplitzInvCoeff u m
      have hbounds : ∀ r : Fin (N + 1),
          lowerToeplitz N u i r * lowerToeplitz N (toeplitzInvCoeff u) r j ≠ 0 →
            j.1 ≤ r.1 ∧ r.1 ≤ i.1 := by
        intro r hr0
        refine ⟨?_, ?_⟩
        · by_contra hnot
          have hrj : r.1 < j.1 := Nat.lt_of_not_ge hnot
          rw [lowerToeplitz_apply_of_lt N (toeplitzInvCoeff u) hrj, mul_zero] at hr0
          exact hr0 rfl
        · by_contra hnot
          have hir : i.1 < r.1 := Nat.lt_of_not_ge hnot
          rw [lowerToeplitz_apply_of_lt N u hir, zero_mul] at hr0
          exact hr0 rfl
      have hsum :
          ∑ r : Fin (N + 1), lowerToeplitz N u i r * lowerToeplitz N (toeplitzInvCoeff u) r j =
            ∑ m ∈ range (i.1 - j.1 + 1), f m := by
        refine sum_bij_ne_zero (fun r _ _ ↦ r.1 - j.1) ?_ ?_ ?_ ?_
        · intro r _ hr0
          obtain ⟨hjr, hir⟩ := hbounds r hr0
          exact mem_range.mpr (by omega)
        · intro r₁ _ hr₁ r₂ _ hr₂ heq
          obtain ⟨hjr₁, _⟩ := hbounds r₁ hr₁
          obtain ⟨hjr₂, _⟩ := hbounds r₂ hr₂
          exact Fin.ext (by omega)
        · intro m hm hm0
          have hm_le : m ≤ i.1 - j.1 := Nat.lt_succ_iff.mp (mem_range.mp hm)
          refine ⟨⟨j.1 + m, by omega⟩, mem_univ _, ?_, by dsimp; omega⟩
          have h1 : j.1 + m ≤ i.1 := by omega
          have h2 : j.1 ≤ j.1 + m := by omega
          rw [lowerToeplitz_apply_of_le N u h1, lowerToeplitz_apply_of_le N (toeplitzInvCoeff u) h2]
          have hsub1 : i.1 - (j.1 + m) = i.1 - j.1 - m := by omega
          have hsub2 : j.1 + m - j.1 = m := by omega
          rw [hsub1, hsub2]
          exact hm0
        · intro r _ hr0
          obtain ⟨hjr, hir⟩ := hbounds r hr0
          rw [lowerToeplitz_apply_of_le N u hir,
            lowerToeplitz_apply_of_le N (toeplitzInvCoeff u) hjr]
          have hsub : i.1 - r.1 = i.1 - j.1 - (r.1 - j.1) := by omega
          rw [hsub]
      rw [hsum]
      exact sum_mul_toeplitzInvCoeff_eq_zero hu0 (by omega)

/-- Left-inverse identity `G(U_N) * T(U_N) = I_{N+1}` when `u 0 ≠ 0`. -/
theorem inv_mul_lowerToeplitz (N : ℕ) {K : Type*} [Field K] {u : ℕ → K} (hu0 : u 0 ≠ 0) :
    lowerToeplitz N (toeplitzInvCoeff u) * lowerToeplitz N u = 1 :=
  mul_eq_one_comm.mp (lowerToeplitz_mul_inv N hu0)

/-- Matrix inverse formula `T⁻¹(U_N) = G(U_N)` (`\label{lm:toeplitz}`). -/
theorem inv_lowerToeplitz (N : ℕ) {K : Type*} [Field K] {u : ℕ → K} (hu0 : u 0 ≠ 0) :
    (lowerToeplitz N u)⁻¹ = lowerToeplitz N (toeplitzInvCoeff u) :=
  Matrix.inv_eq_right_inv (lowerToeplitz_mul_inv N hu0)

/-- Discrete causal convolution `(h * u)_j = ∑_{k=0}^j h_k u_{j-k}` of Markov parameters `h`
with an input sequence `u`. -/
def discreteConvolution {K : Type*} [CommSemiring K] (h u : ℕ → K) (j : ℕ) : K :=
  ∑ k ∈ range (j + 1), h k * u (j - k)

/-- Definitional expansion of `discreteConvolution`. -/
theorem discreteConvolution_def {K : Type*} [CommSemiring K] (h u : ℕ → K) (j : ℕ) :
    discreteConvolution h u j = ∑ k ∈ range (j + 1), h k * u (j - k) :=
  rfl

/-- Equivalence of `discreteConvolution h u j` with the paper's separated `j = 0` term
`∑_{k=0}^{j-1} h_{j-k} u_k + h_0 u_j` (`\eqref{eq:poly_pure_delay}`, `\eqref{eq:delay-coeffs}`). -/
theorem discreteConvolution_eq_paper_sum {K : Type*} [CommSemiring K] (h u : ℕ → K) (j : ℕ) :
    discreteConvolution h u j = ∑ k ∈ range j, h (j - k) * u k + h 0 * u j := by
  rw [discreteConvolution_def, sum_range_succ', Nat.sub_zero]
  congr 1
  rw [← sum_range_reflect (fun k ↦ h (k + 1) * u (j - (k + 1))) j]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkj : k < j := mem_range.mp hk
  have hsub1 : j - 1 - k + 1 = j - k := by omega
  have hsub2 : j - (j - k) = k := by omega
  rw [hsub1, hsub2]

/-- Matrix-vector form `Y_N = T(U_N) H_N` (`\eqref{eq:system_markov}`) of `discreteConvolution`. -/
theorem discreteConvolution_eq_mulVec (N : ℕ) {K : Type*} [CommSemiring K] (h u : ℕ → K)
    (j : Fin (N + 1)) :
    discreteConvolution h u j.1 =
      ((lowerToeplitz N u).mulVec fun k : Fin (N + 1) ↦ h k.1) j := by
  have hjN : j.1 < N + 1 := j.2
  rw [discreteConvolution_def, Matrix.mulVec, dotProduct]
  refine (sum_bij_ne_zero (s := univ) (t := range (j.1 + 1))
    (f := fun r : Fin (N + 1) ↦ lowerToeplitz N u j r * h r.1)
    (g := fun k ↦ h k * u (j.1 - k))
    (fun (r : Fin (N + 1)) _ _ ↦ r.1)
    ?_ ?_ ?_ ?_).symm
  · intro r _ hr0
    have hrj : r.1 ≤ j.1 := by
      by_contra hnot
      have hjr : j.1 < r.1 := Nat.lt_of_not_ge hnot
      rw [lowerToeplitz_apply_of_lt N u hjr, zero_mul] at hr0
      exact hr0 rfl
    exact mem_range.mpr (Nat.lt_succ_of_le hrj)
  · intro r₁ _ _ r₂ _ _ h
    exact Fin.ext h
  · intro k hk hk0
    have hkj : k ≤ j.1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine ⟨⟨k, by omega⟩, mem_univ _, ?_, rfl⟩
    rw [lowerToeplitz_apply_of_le N u hkj, mul_comm]
    exact hk0
  · intro r _ hr0
    have hrj : r.1 ≤ j.1 := by
      by_contra hnot
      have hjr : j.1 < r.1 := Nat.lt_of_not_ge hnot
      rw [lowerToeplitz_apply_of_lt N u hjr, zero_mul] at hr0
      exact hr0 rfl
    rw [lowerToeplitz_apply_of_le N u hrj, mul_comm]

/-- **Deconvolution of Markov parameters** (`\label{th:convolution}`, `\eqref{eq:markov_conv}`):
if `u 0 ≠ 0` and `y j = ∑_{k=0}^j h_k u_{j-k}` for all `j`, then
`h k = ∑_{j=0}^k g_{k-j} y_j` for all `k`. -/
theorem deconvolve_markov_params {K : Type*} [Field K] {h u y : ℕ → K}
    (hu0 : u 0 ≠ 0) (hy : ∀ j, y j = discreteConvolution h u j) (k : ℕ) :
    h k = ∑ j ∈ range (k + 1), toeplitzInvCoeff u (k - j) * y j := by
  let kFin : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let hVec : Fin (k + 1) → K := fun i ↦ h i.1
  let yVec : Fin (k + 1) → K := fun j ↦ y j.1
  have hyVec : yVec = (lowerToeplitz k u).mulVec hVec := by
    ext j
    simp only [yVec, hVec]
    rw [hy j.1, discreteConvolution_eq_mulVec k h u j]
  have hhVec :
      (lowerToeplitz k (toeplitzInvCoeff u)).mulVec yVec = hVec := by
    rw [hyVec, Matrix.mulVec_mulVec, inv_mul_lowerToeplitz k hu0, Matrix.one_mulVec]
  have hk_eq := congr_fun hhVec kFin
  simp only [hVec, kFin] at hk_eq
  rw [← hk_eq, Matrix.mulVec, dotProduct]
  refine sum_bij_ne_zero (fun (j : Fin (k + 1)) _ _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j _ _
    exact mem_range.mpr j.2
  · intro j₁ _ _ j₂ _ _ h
    exact Fin.ext h
  · intro j hj hj0
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine ⟨⟨j, Nat.lt_succ_of_le hjk⟩, mem_univ _, ?_, rfl⟩
    rw [lowerToeplitz_apply_of_le k (toeplitzInvCoeff u) hjk]
    exact hj0
  · intro j _ _
    have hjk : j.1 ≤ k := Nat.le_of_lt_succ j.2
    rw [lowerToeplitz_apply_of_le k (toeplitzInvCoeff u) hjk]

end Papers.arxiv_2306_11805
