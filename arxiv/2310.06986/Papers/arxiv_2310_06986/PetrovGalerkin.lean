module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2310_06986.OrthogonalPoly
import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Legendre–Jacobi Cancellation Integrals and Petrov–Galerkin Projection

This module formalizes the unweighted Legendre–Jacobi pairing (`lemma:IntJacLeg`) and its gradient
and low-order Nédélec cancellation corollaries, the finite-matrix transformation of block-diagonal
pairings into biorthogonal systems (`modBi`), and the abstract Petrov–Galerkin projection operator
(`sec:Con`) used throughout `arXiv:2310.06986`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06986.derivative_legendrePoly_succ_eq_jacobi_one_one`,
  `Papers.arxiv_2310_06986.integral_legendrePoly_mul_jacobi_one_one`,
  `Papers.arxiv_2310_06986.integral_gradF_cancel_jacobi_one_one`,
  `Papers.arxiv_2310_06986.integral_nedelec_cancel_jacobi_one_one`: Lemma 4.5 (`lemma:IntJacLeg`)
  and 1D gradient/Nédélec cancellations against `P_k^{(1, 1)}`.
* `Papers.arxiv_2310_06986.kroneckerDelta`,
  `Papers.arxiv_2310_06986.biorthogonal_linear_comb`,
  `Papers.arxiv_2310_06986.biorthogonal_linear_comb_const`: Kronecker delta API and Lemma 4.3
  (`modBi`) transforming block-diagonal pairings into biorthogonal systems.
* `Papers.arxiv_2310_06986.biorthogonalProj`: Section 5 (`sec:Con`) Petrov–Galerkin projection
  operator with idempotence, variational characterization, uniqueness, and linear independence.

## Source correspondence

* Section 4.1 (`modBi`, `main.tex:345-360`): `biorthogonal_linear_comb` and
  `biorthogonal_linear_comb_const`.
* Section 4.2 (`lemma:IntJacLeg`, `main.tex:480-497`, `524-526`):
  `integral_legendrePoly_mul_jacobi_one_one` and `integral_gradF_cancel_jacobi_one_one`.
* Section 4.3 (`main.tex:864-874`): `integral_nedelec_cancel_jacobi_one_one`.
* Section 5 (`sec:Con`, `main.tex:924-939`): `biorthogonalProj` and its Petrov–Galerkin API.

## Formalization Notes

In `main.tex:871`, the intermediate integration-by-parts display writes
`[x L_i(x)]_{-1}^1 - \int_{-1}^1 L_{-1}(x) dx` in place of
`[x L_{i-1}(x)]_{-1}^1 - \int_{-1}^1 L_{i-1}(x) dx`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_06986

open Polynomial MeasureTheory

/-! ### Legendre–Jacobi pairing (`lemma:IntJacLeg`) and cancellation integrals -/

/-- Derivative identity `L_{k+1}'(X) = ((k + 2) / 2) P_k^{(1, 1)}(X)`. -/
theorem derivative_legendrePoly_succ_eq_jacobi_one_one (k : ℕ) :
    (legendrePoly (k + 1)).derivative =
      Polynomial.C (((k : ℝ) + 2) / 2) * Polynomial.jacobiPoly ℝ 1 1 k := by
  simpa [legendrePoly_def] using Polynomial.derivative_jacobiPoly_succ ℝ 0 0 k

/-- Exact integral of `L_i(x) P_k^{(1, 1)}(x)` over `[-1, 1]`, equal to `4 / (2 + k)` when
`i ≤ k` and `k - i` is even, and `0` otherwise. -/
theorem integral_legendrePoly_mul_jacobi_one_one (i k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly i).eval x * (Polynomial.jacobiPoly ℝ 1 1 k).eval x =
      if i ≤ k ∧ Even (k - i) then 4 / (2 + (k : ℝ)) else 0 := by
  by_cases hik : i ≤ k
  · have hjac : ∀ x : ℝ, (Polynomial.jacobiPoly ℝ 1 1 k).eval x =
        2 / (2 + (k : ℝ)) * (legendrePoly (k + 1)).derivative.eval x := by
      intro x
      rw [derivative_legendrePoly_succ_eq_jacobi_one_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    have hrew : (fun x : ℝ ↦ (legendrePoly i).eval x * (Polynomial.jacobiPoly ℝ 1 1 k).eval x) =
        (fun x : ℝ ↦ (2 / (2 + (k : ℝ))) *
          ((legendrePoly i).eval x * (legendrePoly (k + 1)).derivative.eval x)) := by
      ext x; rw [hjac x]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hftc : ∫ x in (-1 : ℝ)..1, (legendrePoly i * legendrePoly (k + 1)).derivative.eval x =
        1 - (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k + 1) := by
      have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (legendrePoly i * legendrePoly (k + 1)).eval t)
            ((legendrePoly i * legendrePoly (k + 1)).derivative.eval x) x :=
        fun x _ ↦ (legendrePoly i * legendrePoly (k + 1)).hasDerivAt x
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ (legendrePoly i * legendrePoly (k + 1)).derivative.eval t) volume (-1) 1 :=
        (legendrePoly i * legendrePoly (k + 1)).derivative.continuous.intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
    have horth : ∫ x in (-1 : ℝ)..1,
        (legendrePoly i).derivative.eval x * (legendrePoly (k + 1)).eval x = 0 := by
      have hd : (legendrePoly i).derivative.natDegree < k + 1 := by
        have h1 := Polynomial.natDegree_derivative_le (legendrePoly i)
        rw [natDegree_legendrePoly] at h1
        omega
      have hdeg : (legendrePoly i).derivative.degree < ((k + 1 : ℕ) : WithBot ℕ) :=
        Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
      simpa [legendrePoly_def] using Polynomial.integral_jacobiWeight_mul_poly_eq_zero
        (α := 0) (β := 0) (by norm_num) (by norm_num) (k + 1) hdeg
    have hparts : ∫ x in (-1 : ℝ)..1,
        (legendrePoly i).eval x * (legendrePoly (k + 1)).derivative.eval x =
        1 - (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k + 1) := by
      have hprod : (fun x : ℝ ↦ (legendrePoly i * legendrePoly (k + 1)).derivative.eval x) =
          (fun x : ℝ ↦ (legendrePoly i).derivative.eval x * (legendrePoly (k + 1)).eval x +
            (legendrePoly i).eval x * (legendrePoly (k + 1)).derivative.eval x) := by
        ext x; simp [Polynomial.derivative_mul]
      rw [hprod, intervalIntegral.integral_add
        (f := fun x ↦ (legendrePoly i).derivative.eval x * (legendrePoly (k + 1)).eval x)
        (g := fun x ↦ (legendrePoly i).eval x * (legendrePoly (k + 1)).derivative.eval x)
        (((legendrePoly i).derivative.continuous.mul
          (legendrePoly (k + 1)).continuous).intervalIntegrable (-1) 1)
        (((legendrePoly i).continuous.mul
          (legendrePoly (k + 1)).derivative.continuous).intervalIntegrable (-1) 1),
        horth, zero_add] at hftc
      exact hftc
    rw [hparts]
    have hexp : i + (k + 1) = 2 * i + (k - i) + 1 := by omega
    have hpow : 1 - (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k + 1) = 1 + (-1 : ℝ) ^ (k - i) := by
      rw [← pow_add, hexp, pow_add, pow_add, pow_mul]; norm_num
    rw [hpow]
    by_cases hev : Even (k - i)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hik, hev⟩ h, hev.neg_one_pow]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hev,
        (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hik]
    have hlt : k < i := by omega
    have hdeg : (Polynomial.jacobiPoly ℝ 1 1 k).degree < ((i : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_jacobiPoly_le ℝ 1 1 k).trans_lt (WithBot.coe_lt_coe.mpr hlt)
    have hw := Polynomial.integral_jacobiWeight_mul_poly_eq_zero (α := 0) (β := 0)
      (by norm_num) (by norm_num) i hdeg
    have hcomm : (fun x : ℝ ↦ (legendrePoly i).eval x *
          (Polynomial.jacobiPoly ℝ 1 1 k).eval x) =
        (fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
          (Polynomial.jacobiPoly ℝ 1 1 k).eval x *
          (Polynomial.jacobiPoly ℝ 0 0 i).eval x) := by
      ext x; rw [Real.rpow_zero, Real.rpow_zero, legendrePoly_def]; ring
    rw [hcomm]; exact hw

/-- Cancellation identity `∫_{-1}^1 ((k + 1) L_{i-1}(x) P_{k-1}^{(1, 1)}(x) -
k L_{i-2}(x) P_{k-2}^{(1, 1)}(x)) dx = 0` for `2 ≤ i` and `2 ≤ k`. -/
theorem integral_gradF_cancel_jacobi_one_one {i k : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k) :
    ∫ x in (-1 : ℝ)..1,
      (((k : ℝ) + 1) * (legendrePoly (i - 1)).eval x *
          (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x -
        (k : ℝ) * (legendrePoly (i - 2)).eval x *
          (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x) = 0 := by
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ ((k : ℝ) + 1) *
        ((legendrePoly (i - 1)).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x))
      volume (-1) 1 :=
    (continuous_const.mul ((legendrePoly (i - 1)).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).continuous)).intervalIntegrable (-1) 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (k : ℝ) *
        ((legendrePoly (i - 2)).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x))
      volume (-1) 1 :=
    (continuous_const.mul ((legendrePoly (i - 2)).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous)).intervalIntegrable (-1) 1
  have hassoc : (fun x : ℝ ↦ ((k : ℝ) + 1) * (legendrePoly (i - 1)).eval x *
        (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x -
      (k : ℝ) * (legendrePoly (i - 2)).eval x *
        (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x) =
      (fun x : ℝ ↦ ((k : ℝ) + 1) *
        ((legendrePoly (i - 1)).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x) -
      (k : ℝ) *
        ((legendrePoly (i - 2)).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x)) := by
    ext x; ring
  rw [hassoc, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_legendrePoly_mul_jacobi_one_one,
    integral_legendrePoly_mul_jacobi_one_one]
  have hsub1 : k - 1 - (i - 1) = k - i := by omega
  have hsub2 : k - 2 - (i - 2) = k - i := by omega
  rw [hsub1, hsub2]
  split_ifs with h1 h2 h2
  · have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk, Nat.cast_ofNat]
    have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hk1, hk2, show 2 + ((k : ℝ) - 1) = (k : ℝ) + 1 by ring,
      show 2 + ((k : ℝ) - 2) = (k : ℝ) by ring]
    field_simp; ring
  · exfalso; exact h2 ⟨by omega, h1.2⟩
  · exfalso; exact h1 ⟨by omega, h2.2⟩
  · simp

/-- Low-order Nédélec cancellation `∫_{-1}^1 ((k + 1) P_{k-1}^{(1, 1)}(x) -
k x P_{k-2}^{(1, 1)}(x)) dx = 0` for `2 ≤ k`. -/
theorem integral_nedelec_cancel_jacobi_one_one {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in (-1 : ℝ)..1,
      (((k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x -
        (k : ℝ) * x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x) = 0 := by
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ ((k : ℝ) + 1) *
        ((legendrePoly 0).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x))
      volume (-1) 1 :=
    (continuous_const.mul ((legendrePoly 0).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).continuous)).intervalIntegrable (-1) 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (k : ℝ) *
        ((legendrePoly 1).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x))
      volume (-1) 1 :=
    (continuous_const.mul ((legendrePoly 1).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous)).intervalIntegrable (-1) 1
  have hrew : (fun x : ℝ ↦ ((k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x -
        (k : ℝ) * x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x) =
      (fun x : ℝ ↦ ((k : ℝ) + 1) *
          ((legendrePoly 0).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval x) -
        (k : ℝ) *
          ((legendrePoly 1).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x)) := by
    ext x; simp [mul_assoc]
  rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_legendrePoly_mul_jacobi_one_one,
    integral_legendrePoly_mul_jacobi_one_one]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  cases m with
  | zero => simp
  | succ n =>
    rw [show n + 1 + 2 - 1 = n + 2 by omega, show n + 1 + 2 - 2 = n + 1 by omega]
    split_ifs with h1 h2 h2
    · push_cast
      have hd1 : 2 + ((n : ℝ) + 2) ≠ 0 := by positivity
      have hd2 : 2 + ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    · exfalso
      obtain ⟨r, hr⟩ := h1.2
      exact h2 ⟨by omega, ⟨r - 1, by omega⟩⟩
    · exfalso
      obtain ⟨r, hr⟩ := h2.2
      exact h1 ⟨by omega, ⟨r + 1, by omega⟩⟩
    · simp

/-! ### Block-diagonal biorthogonal linear combinations and Petrov–Galerkin projection -/

/-- Real-valued Kronecker delta `δ_{i, j}`, equal to `1` when `i = j` and `0` when `i ≠ j`. -/
noncomputable def kroneckerDelta {α : Type*} (i j : α) : ℝ :=
  ({i} : Set α).indicator 1 j

/-- Set-indicator characterization of `kroneckerDelta`. -/
theorem kroneckerDelta_def {α : Type*} (i j : α) :
    kroneckerDelta i j = ({i} : Set α).indicator 1 j := by
  rfl

/-- Diagonal value `δ_{i, i} = 1`. -/
@[simp]
theorem kroneckerDelta_self {α : Type*} (i : α) : kroneckerDelta i i = 1 := by
  simp [kroneckerDelta]

/-- Off-diagonal value `δ_{i, j} = 0` for `i ≠ j`. -/
theorem kroneckerDelta_of_ne {α : Type*} {i j : α} (h : i ≠ j) : kroneckerDelta i j = 0 := by
  simp [kroneckerDelta, h.symm]

/-- Symmetry `δ_{i, j} = δ_{j, i}`. -/
theorem kroneckerDelta_comm {α : Type*} (i j : α) : kroneckerDelta i j = kroneckerDelta j i := by
  classical
  by_cases h : i = j
  · subst h; rfl
  · rw [kroneckerDelta_of_ne h, kroneckerDelta_of_ne (Ne.symm h)]

/-- Conditional representation of `kroneckerDelta` when equality is decidable. -/
theorem kroneckerDelta_eq_ite {α : Type*} [DecidableEq α] (i j : α) :
    kroneckerDelta i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [kroneckerDelta_of_ne h, h]

/-- Matrix transformation of a block-diagonal bilinear pairing `B (φ i t) (ψ j r) = d_{i, t}
δ_{i, j} δ_{t, r}` into a biorthogonal system via `A_i diag(d_i) C_iᵀ = I`. -/
theorem biorthogonal_linear_comb {ι τ V W : Type*} [Fintype τ] [DecidableEq τ]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : ι → τ → V) (ψ : ι → τ → W) (d : ι → τ → ℝ)
    (A C : ι → Matrix τ τ ℝ)
    (hbio : ∀ i j t r, B (φ i t) (ψ j r) = d i t * kroneckerDelta i j * kroneckerDelta t r)
    (hmat : ∀ i, A i * Matrix.diagonal (d i) * (C i).transpose = 1)
    (i j : ι) (t r : τ) :
    B (∑ s : τ, A i t s • φ i s) (∑ s : τ, C j r s • ψ j s) =
      kroneckerDelta i j * kroneckerDelta r t := by
  classical
  have hsum : B (∑ s : τ, A i t s • φ i s) (∑ u : τ, C j r u • ψ j u) =
      ∑ s : τ, ∑ u : τ, A i t s * C j r u * (d i s * kroneckerDelta i j * kroneckerDelta s u) := by
    rw [map_sum B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [B.map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, smul_eq_mul, hbio]; ring
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    rw [kroneckerDelta_self, one_mul]
    have hdiag : ∑ s : τ, ∑ u : τ, A i t s * C i r u * (d i s * 1 * kroneckerDelta s u) =
        ∑ s : τ, A i t s * d i s * C i r s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [kroneckerDelta_eq_ite, mul_right_comm]
    rw [hdiag]
    have hentry := congr_fun (congr_fun (hmat i) t) r
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    have hlhs : ∑ s : τ, (A i * Matrix.diagonal (d i)) t s * (C i).transpose s r =
        ∑ s : τ, A i t s * d i s * C i r s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [← hlhs, hentry, kroneckerDelta_eq_ite]
    by_cases hrt : r = t
    · subst hrt; simp
    · simp [hrt, Ne.symm hrt]
  · simp [kroneckerDelta_of_ne hij]

/-- Constant-matrix specialization of `biorthogonal_linear_comb` with index-independent
coefficient matrices `A, C : Matrix τ τ ℝ` satisfying `A diag(d_i) Cᵀ = I`. -/
theorem biorthogonal_linear_comb_const {ι τ V W : Type*} [Fintype τ] [DecidableEq τ]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : ι → τ → V) (ψ : ι → τ → W) (d : ι → τ → ℝ)
    (A C : Matrix τ τ ℝ)
    (hbio : ∀ i j t r, B (φ i t) (ψ j r) = d i t * kroneckerDelta i j * kroneckerDelta t r)
    (hmat : ∀ i, A * Matrix.diagonal (d i) * C.transpose = 1)
    (i j : ι) (t r : τ) :
    B (∑ s : τ, A t s • φ i s) (∑ s : τ, C r s • ψ j s) =
      kroneckerDelta i j * kroneckerDelta r t :=
  biorthogonal_linear_comb B φ ψ d (fun _ ↦ A) (fun _ ↦ C) hbio hmat i j t r

/-- The Petrov–Galerkin projection operator `𝒫 u = ∑_i B(u, ψ_i) φ_i` associated with a
bilinear pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`, primal family `φ`, and dual family `ψ`. -/
def biorthogonalProj {κ V W : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W) :
    V →ₗ[ℝ] V where
  toFun u := ∑ i : κ, B u (ψ i) • φ i
  map_add' u₁ u₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

/-- Explicit linear-map characterization of `biorthogonalProj`. -/
theorem biorthogonalProj_def {κ V W : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W) :
    ⇑(biorthogonalProj B φ ψ) = fun u : V ↦ ∑ i : κ, B u (ψ i) • φ i := by
  rfl

/-- Pointwise evaluation of `biorthogonalProj B φ ψ` at `u : V`. -/
@[simp]
theorem biorthogonalProj_apply {κ V W : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W) (u : V) :
    biorthogonalProj B φ ψ u = ∑ i : κ, B u (ψ i) • φ i := by
  rfl

/-- Every value of `biorthogonalProj B φ ψ` lies in the span of the primal family `φ`. -/
theorem biorthogonalProj_mem_span {κ V W : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W) (u : V) :
    biorthogonalProj B φ ψ u ∈ Submodule.span ℝ (Set.range φ) := by
  rw [biorthogonalProj_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Biorthogonal reproduction of each primal basis element `φ i`. -/
theorem biorthogonalProj_apply_primal {κ V W : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W)
    (hbio : ∀ i j : κ, B (φ i) (ψ j) = kroneckerDelta i j) (i : κ) :
    biorthogonalProj B φ ψ (φ i) = φ i := by
  classical
  simp [biorthogonalProj_apply, hbio, kroneckerDelta_eq_ite]

/-- Idempotence `𝒫 (𝒫 u) = 𝒫 u` under biorthogonality of `φ` and `ψ`. -/
theorem biorthogonalProj_idem {κ V W : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W)
    (hbio : ∀ i j : κ, B (φ i) (ψ j) = kroneckerDelta i j) (u : V) :
    biorthogonalProj B φ ψ (biorthogonalProj B φ ψ u) = biorthogonalProj B φ ψ u := by
  calc biorthogonalProj B φ ψ (biorthogonalProj B φ ψ u)
      = biorthogonalProj B φ ψ (∑ i : κ, B u (ψ i) • φ i) :=
          congrArg (biorthogonalProj B φ ψ) (biorthogonalProj_apply B φ ψ u)
    _ = ∑ i : κ, B u (ψ i) • biorthogonalProj B φ ψ (φ i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    _ = ∑ i : κ, B u (ψ i) • φ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [biorthogonalProj_apply_primal B φ ψ hbio]
    _ = biorthogonalProj B φ ψ u := (biorthogonalProj_apply B φ ψ u).symm

/-- Petrov–Galerkin orthogonality `B (𝒫 u) v = B u v` for every test vector `v` in the span of
the dual family `ψ`. -/
theorem biorthogonalProj_petrovGalerkin {κ V W : Type*} [Fintype κ] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W)
    (hbio : ∀ i j : κ, B (φ i) (ψ j) = kroneckerDelta i j) (u : V)
    {v : W} (hv : v ∈ Submodule.span ℝ (Set.range ψ)) :
    B (biorthogonalProj B φ ψ u) v = B u v := by
  classical
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [biorthogonalProj_apply, map_sum B, LinearMap.sum_apply]
    have hsum : ∑ i : κ, (B (B u (ψ i) • φ i)) (ψ j) =
        ∑ i : κ, B u (ψ i) * (if i = j then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [B.map_smul, LinearMap.smul_apply, smul_eq_mul, hbio, kroneckerDelta_eq_ite]
    rw [hsum]
    simp
  | zero => rw [map_zero, map_zero]
  | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | smul c w _ ih => rw [map_smul, map_smul, ih]

/-- Uniqueness of the Petrov–Galerkin projection inside `Submodule.span ℝ (Set.range φ)`. -/
theorem eq_biorthogonalProj_of_petrovGalerkin {κ V W : Type*} [Fintype κ] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W)
    (hbio : ∀ i j : κ, B (φ i) (ψ j) = kroneckerDelta i j) (u p : V)
    (hp : p ∈ Submodule.span ℝ (Set.range φ))
    (hpg : ∀ v ∈ Submodule.span ℝ (Set.range ψ), B p v = B u v) :
    p = biorthogonalProj B φ ψ u := by
  have hfix : ∀ w ∈ Submodule.span ℝ (Set.range φ), biorthogonalProj B φ ψ w = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact biorthogonalProj_apply_primal B φ ψ hbio i
    | zero => simp
    | add z₁ z₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
    | smul c z _ ih => rw [map_smul, ih]
  rw [← hfix p hp, biorthogonalProj_apply, biorthogonalProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpg (ψ i) (Submodule.subset_span ⟨i, rfl⟩)]

/-- Linear independence of both primal and dual families from a biorthogonal pairing. -/
theorem linearIndependent_of_biorthogonal {κ V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (φ : κ → V) (ψ : κ → W)
    (hbio : ∀ i j : κ, B (φ i) (ψ j) = kroneckerDelta i j) :
    LinearIndependent ℝ φ ∧ LinearIndependent ℝ ψ := by
  classical
  refine ⟨linearIndependent_iff'.mpr fun s g hg j hj ↦ ?_,
    linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_⟩
  · have h := congr_arg (fun v ↦ B v (ψ j)) hg
    rw [B.map_zero, LinearMap.zero_apply, map_sum B, LinearMap.sum_apply] at h
    have h' : ∑ x ∈ s, (B (g x • φ x)) (ψ j) =
        ∑ x ∈ s, g x * (if x = j then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [B.map_smul, LinearMap.smul_apply, smul_eq_mul, hbio, kroneckerDelta_eq_ite]
    rw [h'] at h
    simpa [hj] using h
  · have h := congr_arg (fun w ↦ B (φ i) w) hg
    rw [map_zero, map_sum] at h
    have h' : ∑ x ∈ s, (B (φ i)) (g x • ψ x) =
        ∑ x ∈ s, g x * (if x = i then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [map_smul, smul_eq_mul, hbio, kroneckerDelta_eq_ite, eq_comm]
    rw [h'] at h
    simpa [hi] using h

end Papers.arxiv_2310_06986
