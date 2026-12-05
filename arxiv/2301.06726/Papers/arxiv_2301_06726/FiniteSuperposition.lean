module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2301_06726.DoubleExponential

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.CarrChmaj
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Finite Exponential Superposition Memory Kernels

Formalization of Sections 3.C and 4.c of Sakuraba, Kurebayashi, Hisakado, and Mori
(`arXiv:2301.06726v2`, `20230501.v2.2.tex`).

## Main declarations

- `HawkesNBD.expKernelMatrixH`, `HawkesNBD.expKernelVecK`, `HawkesNBD.det_expKernelMatrixH`,
  `HawkesNBD.expKernelDiagScale`, `HawkesNBD.expKernelSymS`, `HawkesNBD.isHermitian_expKernelSymS`,
  `HawkesNBD.dotProduct_expKernelSymS_ge`, `HawkesNBD.posDef_expKernelSymS`,
  `HawkesNBD.posSemidef_expKernelSymS`, `HawkesNBD.expKernelAlpha`,
  `HawkesNBD.expKernelMatrixH_mulVec_tauVec`, `HawkesNBD.vecMul_expKernelMatrixH`,
  `HawkesNBD.expKernelMatrixH_mulVec_eq_zero_iff`,
  `HawkesNBD.dotProduct_expKernelSymS_pos_of_nVec_orth`,
  `HawkesNBD.expKernelVecK_dotProduct_inv_expKernelMatrixH_ones`,
  `HawkesNBD.diagonal_subcritical_eval_K`.
- `HawkesNBD.lagrangeCharpit_steadyState_K`, `HawkesNBD.criticalSlowCoord`,
  `HawkesNBD.criticalFastProj`, `HawkesNBD.hasDerivAt_criticalSlowCoord_of_characteristic`,
  `HawkesNBD.abs_critical_transcritical_remainder_K_le`, `HawkesNBD.criticalNormalXK`,
  `HawkesNBD.criticalNormalYK`, `HawkesNBD.criticalNormalTrajectory`, `HawkesNBD.criticalLogPK`,
  `HawkesNBD.tendsto_criticalLogQ_K_div_log`, `HawkesNBD.expKernelExcessExponent`,
  `HawkesNBD.tendsto_expKernelExcessExponent_zero`,
  `HawkesNBD.tendsto_critical_density_K_tauberian`, `HawkesNBD.section4c_triple_exp_witness`.

## Source correspondence

In `20230501.v2.2.tex` (lines 712--720, 916--955):
- `\eqref{power-law_exponent:K}` and small-`\omega` limit (line 719):
  `HawkesNBD.expKernelMatrixH`, `HawkesNBD.det_expKernelMatrixH`, `HawkesNBD.expKernelSymS`,
  `HawkesNBD.posDef_expKernelSymS`, `HawkesNBD.lagrangeCharpit_steadyState_K`,
  `HawkesNBD.criticalSlowCoord`, `HawkesNBD.criticalFastProj`,
  `HawkesNBD.hasDerivAt_criticalSlowCoord_of_characteristic`, `HawkesNBD.criticalLogPK`,
  `HawkesNBD.tendsto_criticalLogQ_K_div_log`, `HawkesNBD.expKernelExcessExponent`,
  `HawkesNBD.tendsto_expKernelExcessExponent_zero`,
  `HawkesNBD.tendsto_critical_density_K_tauberian`, `HawkesNBD.section4c_triple_exp_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

/-! ### 1. Finite `K`-exponential relaxation matrix, determinant, and symmetrization -/

section MatrixAndSpectrum

/-- Linearized `K × K` relaxation matrix
$H = \mathrm{diag}(1/\tau_1, \dots, 1/\tau_K) - \mathbf{1} K^\top$. -/
noncomputable def expKernelMatrixH {K : ℕ} (nVec τVec : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun k ↦ (τVec k)⁻¹) - Matrix.of (fun _ j ↦ nVec j / τVec j)

lemma expKernelMatrixH_def {K : ℕ} (nVec τVec : Fin K → ℝ) : expKernelMatrixH nVec τVec =
    Matrix.diagonal (fun k ↦ (τVec k)⁻¹) - Matrix.of (fun _ j ↦ nVec j / τVec j) := rfl

@[simp, grind =] lemma expKernelMatrixH_apply {K : ℕ} (nVec τVec : Fin K → ℝ) (i j : Fin K) :
    expKernelMatrixH nVec τVec i j = if i = j then (1 - nVec i) / τVec i else -nVec j / τVec j := by
  dsimp only [expKernelMatrixH]; rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Specialization of `expKernelMatrixH` to `K = 2` matches `doubleExpMatrixH`. -/
theorem expKernelMatrixH_fin_two (n₁ n₂ τ₁ τ₂ : ℝ) :
    expKernelMatrixH ![n₁, n₂] ![τ₁, τ₂] = doubleExpMatrixH n₁ n₂ τ₁ τ₂ := by
  ext i j; revert i j
  exact Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩

/-- Coupling row vector $K = (n_1/\tau_1, \dots, n_K/\tau_K)$ for the `K`-exponential kernel. -/
noncomputable def expKernelVecK {K : ℕ} (nVec τVec : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ nVec k / τVec k

lemma expKernelVecK_def {K : ℕ} (nVec τVec : Fin K → ℝ) :
    expKernelVecK nVec τVec = fun k ↦ nVec k / τVec k := rfl

@[simp, grind =] lemma expKernelVecK_apply {K : ℕ} (nVec τVec : Fin K → ℝ) (k : Fin K) :
    expKernelVecK nVec τVec k = nVec k / τVec k := rfl

/-- Specialization of `expKernelVecK` to `K = 2` matches `doubleExpVecK`. -/
theorem expKernelVecK_fin_two (n₁ n₂ τ₁ τ₂ : ℝ) :
    expKernelVecK ![n₁, n₂] ![τ₁, τ₂] = doubleExpVecK n₁ n₂ τ₁ τ₂ := by
  ext i; revert i; exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

/-- Exact determinant of `expKernelMatrixH` for arbitrary `K`:
$\det H = \left(1 - \sum_{k=1}^K n_k\right) \prod_{k=1}^K \tau_k^{-1}$. -/
theorem det_expKernelMatrixH {K : ℕ} (nVec τVec : Fin K → ℝ) :
    (expKernelMatrixH nVec τVec).det = (1 - ∑ k : Fin K, nVec k) * ∏ k : Fin K, (τVec k)⁻¹ := by
  let B : Matrix (Fin 1) (Fin K) ℝ := Matrix.replicateRow (Fin 1) nVec
  let C : Matrix (Fin K) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (fun _ ↦ (1 : ℝ))
  have hfact : expKernelMatrixH nVec τVec = (1 - C * B) * Matrix.diagonal (fun k ↦ (τVec k)⁻¹) := by
    ext i j; rw [expKernelMatrixH_apply, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.one_apply,
      show (C * B) i j = nVec j by
        simp [C, B, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]]
    split_ifs with h
    · subst h; ring
    · ring
  have hBC : (1 - B * C).det = 1 - ∑ k : Fin K, nVec k := by
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]
    congr 1; simp [B, C, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
  rw [hfact, Matrix.det_mul, Matrix.det_diagonal, ← Matrix.det_fromBlocks_one₁₁ B C 1,
    Matrix.det_fromBlocks_one₂₂ 1 B C, hBC]

/-- Diagonal similarity scaling $\Delta = \mathrm{diag}(\sqrt{\tau_1/n_1}, \dots,
\sqrt{\tau_K/n_K})$ symmetrizing `expKernelMatrixH`. -/
noncomputable def expKernelDiagScale {K : ℕ} (nVec τVec : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun k ↦ Real.sqrt (τVec k / nVec k))

lemma expKernelDiagScale_def {K : ℕ} (nVec τVec : Fin K → ℝ) :
    expKernelDiagScale nVec τVec = Matrix.diagonal (fun k ↦ Real.sqrt (τVec k / nVec k)) := rfl

@[simp, grind =] lemma expKernelDiagScale_apply {K : ℕ} (nVec τVec : Fin K → ℝ) (i j : Fin K) :
    expKernelDiagScale nVec τVec i j = if i = j then Real.sqrt (τVec i / nVec i) else 0 := by
  dsimp only [expKernelDiagScale]; rw [Matrix.diagonal_apply]

/-- Invertibility of `expKernelDiagScale` when `0 < τVec k` and `0 < nVec k` for all `k`. -/
theorem isUnit_expKernelDiagScale {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) : IsUnit (expKernelDiagScale nVec τVec).det := by
  rw [expKernelDiagScale_def, Matrix.det_diagonal]
  exact (Finset.prod_pos fun k _ ↦ Real.sqrt_pos.mpr (div_pos (hτ k) (hn k))).ne'.isUnit

private lemma inv_expKernelDiagScale_of_pos {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hpos : ∀ k, 0 < τVec k / nVec k) :
    (expKernelDiagScale nVec τVec)⁻¹ = Matrix.diagonal (fun k ↦ Real.sqrt (nVec k / τVec k)) := by
  refine Matrix.inv_eq_right_inv ?_; rw [expKernelDiagScale_def, Matrix.diagonal_mul_diagonal]
  ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with hij
  · rw [← Real.sqrt_mul (hpos i).le, show (τVec i / nVec i) * (nVec i / τVec i) = 1 by
      rw [← inv_div (τVec i) (nVec i), mul_inv_cancel₀ (hpos i).ne'], Real.sqrt_one]
  · rfl

/-- Explicit diagonal inverse of `expKernelDiagScale` when `0 < τVec k` and `0 < nVec k`. -/
theorem inv_expKernelDiagScale {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) :
    (expKernelDiagScale nVec τVec)⁻¹ = Matrix.diagonal (fun k ↦ Real.sqrt (nVec k / τVec k)) :=
  inv_expKernelDiagScale_of_pos fun k ↦ div_pos (hτ k) (hn k)

/-- Symmetrized relaxation matrix $S = \Delta^{-1} H \Delta$. -/
noncomputable def expKernelSymS {K : ℕ} (nVec τVec : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (expKernelDiagScale nVec τVec)⁻¹ * expKernelMatrixH nVec τVec * expKernelDiagScale nVec τVec

lemma expKernelSymS_def {K : ℕ} (nVec τVec : Fin K → ℝ) : expKernelSymS nVec τVec =
    (expKernelDiagScale nVec τVec)⁻¹ * expKernelMatrixH nVec τVec * expKernelDiagScale nVec τVec :=
  rfl

private lemma ratio_mul_sqrt_inv {a : ℝ} (ha : 0 < a) : a * Real.sqrt (a⁻¹) = Real.sqrt a := by
  rw [Real.sqrt_inv a]
  calc a * (Real.sqrt a)⁻¹ = (Real.sqrt a * Real.sqrt a) * (Real.sqrt a)⁻¹ := by
        rw [Real.mul_self_sqrt ha.le]
    _ = Real.sqrt a := by field_simp [(Real.sqrt_pos.mpr ha).ne']

private lemma expKernelSymS_eq_sub_of_pos {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hpos : ∀ k, 0 < τVec k / nVec k) :
    expKernelSymS nVec τVec = Matrix.diagonal (fun k ↦ (τVec k)⁻¹) -
      Matrix.of (fun i j ↦ Real.sqrt (nVec i / τVec i) * Real.sqrt (nVec j / τVec j)) := by
  have hsq_pos : ∀ k, 0 < nVec k / τVec k := fun k ↦ by simpa [inv_div] using inv_pos.mpr (hpos k)
  rw [expKernelSymS_def, inv_expKernelDiagScale_of_pos hpos, expKernelDiagScale_def]
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.of_apply, expKernelMatrixH_apply]
  split_ifs with hij
  · subst hij
    have hmul : Real.sqrt (nVec i / τVec i) * Real.sqrt (τVec i / nVec i) = 1 := by
      rw [← Real.sqrt_mul (hsq_pos i).le,
        show (nVec i / τVec i) * (τVec i / nVec i) = 1 by
          rw [← inv_div (nVec i) (τVec i), mul_inv_cancel₀ (hsq_pos i).ne'], Real.sqrt_one]
    have hτi : τVec i ≠ 0 := fun h0 ↦ by simpa [h0] using hpos i
    calc Real.sqrt (nVec i / τVec i) * ((1 - nVec i) / τVec i) * Real.sqrt (τVec i / nVec i)
        = (Real.sqrt (nVec i / τVec i) * Real.sqrt (τVec i / nVec i)) *
            ((1 - nVec i) / τVec i) := by ring
      _ = (τVec i)⁻¹ - Real.sqrt (nVec i / τVec i) * Real.sqrt (nVec i / τVec i) := by
          rw [hmul, one_mul, Real.mul_self_sqrt (hsq_pos i).le]; field_simp [hτi]
  · have hterm : (nVec j / τVec j) * Real.sqrt (τVec j / nVec j) = Real.sqrt (nVec j / τVec j) := by
      simpa [inv_div] using ratio_mul_sqrt_inv (hsq_pos j)
    rw [show Real.sqrt (nVec i / τVec i) * (-nVec j / τVec j) * Real.sqrt (τVec j / nVec j) =
      -Real.sqrt (nVec i / τVec i) * ((nVec j / τVec j) * Real.sqrt (τVec j / nVec j)) by ring,
      hterm]; ring

/-- Entrywise formula for `expKernelSymS` when `0 < τVec k` and `0 < nVec k`. -/
theorem expKernelSymS_apply {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (i j : Fin K) :
    expKernelSymS nVec τVec i j =
      (if i = j then (τVec i)⁻¹ else 0) -
        Real.sqrt (nVec i / τVec i) * Real.sqrt (nVec j / τVec j) := by
  rw [expKernelSymS_eq_sub_of_pos fun k ↦ div_pos (hτ k) (hn k), Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply]

/-- `expKernelSymS` is real symmetric (Hermitian) unconditionally for all `nVec` and `τVec`,
so all of its eigenvalues are real via `Matrix.IsHermitian.eigenvalues`. -/
theorem isHermitian_expKernelSymS {K : ℕ} (nVec τVec : Fin K → ℝ) :
    (expKernelSymS nVec τVec).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  by_cases hdet : IsUnit (expKernelDiagScale nVec τVec).det
  · have hpos : ∀ k, 0 < τVec k / nVec k := fun k ↦ by
      by_contra hc
      exact hdet.ne_zero (by
        rw [expKernelDiagScale_def, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (Real.sqrt_eq_zero_of_nonpos (not_lt.mp hc)))
    rw [expKernelSymS_eq_sub_of_pos hpos]
    ext i j; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]
  · rw [expKernelSymS_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.transpose_zero]

/-- Similarity of `expKernelMatrixH` and `expKernelSymS` preserves characteristic polynomials
when `0 < τVec k` and `0 < nVec k`, so every eigenvalue of `H` is real. -/
theorem charpoly_expKernelMatrixH_eq_charpoly_expKernelSymS {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) :
    (expKernelMatrixH nVec τVec).charpoly = (expKernelSymS nVec τVec).charpoly := by
  rw [expKernelSymS_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_expKernelDiagScale hτ hn), Matrix.one_mul]

/-- Exact quadratic-form identity and Cauchy--Schwarz coercivity lower bound for `expKernelSymS`:
$u^\top S u \ge \left(1 - \sum_{k=1}^K n_k\right) \sum_{k=1}^K \frac{u_k^2}{\tau_k}$. -/
theorem dotProduct_expKernelSymS_ge {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (u : Fin K → ℝ) :
    (1 - ∑ k : Fin K, nVec k) * ∑ k : Fin K, u k ^ 2 / τVec k ≤
      u ⬝ᵥ (expKernelSymS nVec τVec *ᵥ u) := by
  let w : Fin K → ℝ := fun k ↦ Real.sqrt (nVec k / τVec k)
  have hS : expKernelSymS nVec τVec =
      Matrix.diagonal (fun k ↦ (τVec k)⁻¹) - Matrix.vecMulVec w w := by
    rw [expKernelSymS_eq_sub_of_pos fun k ↦ div_pos (hτ k) (hn k)]; rfl
  have hvmv : Matrix.vecMulVec w w *ᵥ u = (w ⬝ᵥ u) • w := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hform : u ⬝ᵥ (expKernelSymS nVec τVec *ᵥ u) =
      (∑ k : Fin K, u k ^ 2 / τVec k) - (∑ k : Fin K, u k * w k) ^ 2 := by
    rw [hS, Matrix.sub_mulVec, dotProduct_sub, hvmv, dotProduct_smul, smul_eq_mul]
    rw [show u ⬝ᵥ (Matrix.diagonal (fun k ↦ (τVec k)⁻¹) *ᵥ u) = ∑ k : Fin K, u k ^ 2 / τVec k by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun k _ ↦ by ring, dotProduct_comm w u, ← sq]; rfl
  have hcs_eq : ∑ k : Fin K, u k * w k =
      ∑ k : Fin K, Real.sqrt (nVec k) * (u k / Real.sqrt (τVec k)) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; rw [Real.sqrt_div (hn k).le]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ Real.sqrt (nVec k)) (fun k ↦ u k / Real.sqrt (τVec k))
  have hsum_n : (∑ k : Fin K, Real.sqrt (nVec k) ^ 2) = ∑ k : Fin K, nVec k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hn k).le
  have hsum_u : (∑ k : Fin K, (u k / Real.sqrt (τVec k)) ^ 2) = ∑ k : Fin K, u k ^ 2 / τVec k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, Real.sq_sqrt (hτ k).le]
  rw [hform, hcs_eq]; rw [hsum_n, hsum_u] at hcs; linarith

/-- Strict positive definiteness of `expKernelSymS` in the subcritical regime $\sum n_k < 1$. -/
theorem posDef_expKernelSymS {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k < 1) :
    (expKernelSymS nVec τVec).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_expKernelSymS nVec τVec) fun u hu ↦ ?_
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu
  have hsum_pos : 0 < ∑ k : Fin K, u k ^ 2 / τVec k :=
    lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hk₀) (hτ k₀))
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg _) (hτ k).le) (Finset.mem_univ k₀))
  simpa using lt_of_lt_of_le (mul_pos (sub_pos.mpr hsum) hsum_pos)
    (dotProduct_expKernelSymS_ge hτ hn u)

/-- All eigenvalues of `expKernelSymS` are strictly positive when $\sum n_k < 1$. -/
theorem eigenvalues_expKernelSymS_pos {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k < 1) (k : Fin K) :
    0 < (isHermitian_expKernelSymS nVec τVec).eigenvalues k :=
  (posDef_expKernelSymS hτ hn hsum).eigenvalues_pos k

/-- Positive semidefiniteness of `expKernelSymS` when $\sum n_k \le 1$. -/
theorem posSemidef_expKernelSymS {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k ≤ 1) :
    (expKernelSymS nVec τVec).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_expKernelSymS nVec τVec)
    fun u ↦ ?_
  have hnonneg : 0 ≤ (1 - ∑ k : Fin K, nVec k) * ∑ k : Fin K, u k ^ 2 / τVec k :=
    mul_nonneg (sub_nonneg.mpr hsum)
      (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hτ k).le)
  simpa using le_trans hnonneg (dotProduct_expKernelSymS_ge hτ hn u)

/-- All eigenvalues of `expKernelSymS` are nonnegative when $\sum n_k \le 1$. -/
theorem eigenvalues_expKernelSymS_nonneg {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k ≤ 1) (k : Fin K) :
    0 ≤ (isHermitian_expKernelSymS nVec τVec).eigenvalues k :=
  (posSemidef_expKernelSymS hτ hn hsum).eigenvalues_nonneg k

end MatrixAndSpectrum

/-! ### 2. Critical 1-D kernel, orthogonal coercivity, and subcritical diagonal evaluation -/

section KernelAndSubcritical

private lemma expKernelMatrixH_mulVec_apply {K : ℕ} (nVec τVec v : Fin K → ℝ) (i : Fin K) :
    (expKernelMatrixH nVec τVec *ᵥ v) i = v i / τVec i - expKernelVecK nVec τVec ⬝ᵥ v := by
  simp only [Matrix.mulVec, dotProduct, expKernelMatrixH_apply, expKernelVecK_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (if i = j then (1 - nVec i) / τVec i else -nVec j / τVec j) * v j =
      ∑ j ∈ Finset.univ.erase i, -(nVec j / τVec j * v j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring
  rw [ite_eq_left rfl, hrest, Finset.sum_neg_distrib]; ring

private lemma sqrt_div_mul_sqrt_div_mul_tau {n τ x : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    Real.sqrt (n / τ) * τ * (Real.sqrt (n / τ) * x) = n * x := by
  calc Real.sqrt (n / τ) * τ * (Real.sqrt (n / τ) * x)
      = (Real.sqrt (n / τ) * Real.sqrt (n / τ)) * τ * x := by ring
    _ = n * x := by rw [Real.mul_self_sqrt (div_pos hn hτ).le]; field_simp [hτ.ne']

/-- Effective relaxation scale $\alpha = \sum_{k=1}^K n_k \tau_k$. -/
def expKernelAlpha {K : ℕ} (nVec τVec : Fin K → ℝ) : ℝ := ∑ k : Fin K, nVec k * τVec k

/-- Definitional unfolding lemma for `HawkesNBD.expKernelAlpha`. -/
lemma expKernelAlpha_def {K : ℕ} (nVec τVec : Fin K → ℝ) :
    expKernelAlpha nVec τVec = ∑ k : Fin K, nVec k * τVec k := rfl

/-- Dot-product form `nVec ⬝ᵥ τVec = expKernelAlpha nVec τVec`. -/
lemma dotProduct_nVec_tauVec_eq_alpha {K : ℕ} (nVec τVec : Fin K → ℝ) :
    nVec ⬝ᵥ τVec = expKernelAlpha nVec τVec := rfl

/-- Strict positivity $\alpha > 0$ when `0 < τVec k`, `0 ≤ nVec k`, and $\sum n_k = 1$. -/
theorem expKernelAlpha_pos {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1) :
    0 < expKernelAlpha nVec τVec := by
  have hnonneg : ∀ k : Fin K, 0 ≤ nVec k * τVec k := fun k ↦ mul_nonneg (hn k) (hτ k).le
  have hpos_ne : ∃ k : Fin K, nVec k * τVec k ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hn0 : ∀ k : Fin K, nVec k = 0 := fun k ↦
      (mul_eq_zero.mp (hzero k)).resolve_right (hτ k).ne'
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦ hn0 k]
  obtain ⟨k₀, hk₀⟩ := hpos_ne
  exact lt_of_lt_of_le (lt_of_le_of_ne (hnonneg k₀) hk₀.symm)
    (Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ k₀))

/-- Exact right action of `expKernelMatrixH` on `τVec`:
$H \tau = \left(1 - \sum_{k=1}^K n_k\right) \mathbf{1}$. -/
theorem expKernelMatrixH_mulVec_tauVec_eq {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) :
    expKernelMatrixH nVec τVec *ᵥ τVec = fun _ ↦ 1 - ∑ k : Fin K, nVec k := by
  ext i; rw [expKernelMatrixH_mulVec_apply, div_self (hτ i)]
  have hdot : expKernelVecK nVec τVec ⬝ᵥ τVec = ∑ k : Fin K, nVec k := by
    simp only [dotProduct, expKernelVecK_apply]
    exact Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hτ k)
  rw [hdot]

/-- At criticality $\sum n_k = 1$, `τVec` lies in the right kernel of `expKernelMatrixH`:
$H \tau = 0$. -/
theorem expKernelMatrixH_mulVec_tauVec {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) (hsum : ∑ k : Fin K, nVec k = 1) :
    expKernelMatrixH nVec τVec *ᵥ τVec = 0 := by
  rw [expKernelMatrixH_mulVec_tauVec_eq hτ, hsum, sub_self]; rfl

/-- Exact left action of `nVec` on `expKernelMatrixH`:
$n^\top H = \left(1 - \sum_{k=1}^K n_k\right) K$. -/
theorem vecMul_expKernelMatrixH {K : ℕ} (nVec τVec : Fin K → ℝ) :
    nVec ᵥ* expKernelMatrixH nVec τVec = (1 - ∑ k : Fin K, nVec k) • expKernelVecK nVec τVec := by
  ext j; simp only [Matrix.vecMul, dotProduct, expKernelMatrixH_apply, Pi.smul_apply, smul_eq_mul,
    expKernelVecK_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      nVec i * (if i = j then (1 - nVec i) / τVec i else -nVec j / τVec j) =
      ∑ i ∈ Finset.univ.erase j, nVec i * (-nVec j / τVec j) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [ite_eq_left rfl, hrest, show nVec j * ((1 - nVec j) / τVec j) +
      ∑ i ∈ Finset.univ.erase j, nVec i * (-nVec j / τVec j) =
      (nVec j * ((1 - nVec j) / τVec j) - nVec j * (-nVec j / τVec j)) +
        ∑ i : Fin K, nVec i * (-nVec j / τVec j) by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring,
    show ∑ i : Fin K, nVec i * (-nVec j / τVec j) =
      -(∑ i : Fin K, nVec i) * (nVec j / τVec j) by rw [← Finset.sum_mul]; ring]
  ring

/-- At criticality $\sum n_k = 1$, `nVec` lies in the left kernel of `expKernelMatrixH`:
$n^\top H = 0$. -/
theorem nVec_vecMul_expKernelMatrixH_critical {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : ∑ k : Fin K, nVec k = 1) :
    nVec ᵥ* expKernelMatrixH nVec τVec = 0 := by
  rw [vecMul_expKernelMatrixH, hsum, sub_self, zero_smul]

/-- Exact 1-dimensional right kernel of `expKernelMatrixH` at criticality $\sum n_k = 1$:
$H v = 0 \iff \exists c \in \mathbb{R},\, v = c \cdot \tau$. -/
theorem expKernelMatrixH_mulVec_eq_zero_iff {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) (hsum : ∑ k : Fin K, nVec k = 1) (v : Fin K → ℝ) :
    expKernelMatrixH nVec τVec *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • τVec := by
  constructor
  · intro hv; refine ⟨expKernelVecK nVec τVec ⬝ᵥ v, funext fun i ↦ ?_⟩
    have hi := congrFun hv i; rw [expKernelMatrixH_mulVec_apply, Pi.zero_apply, sub_eq_zero] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    calc v i = (v i / τVec i) * τVec i := by field_simp [hτ i]
      _ = (expKernelVecK nVec τVec ⬝ᵥ v) * τVec i := by rw [hi]
  · rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul, expKernelMatrixH_mulVec_tauVec hτ hsum, smul_zero]

/-- Exact 1-dimensional kernel of `expKernelSymS` at criticality $\sum n_k = 1$:
$S u = 0 \iff \exists c \in \mathbb{R},\, u = c \cdot (\Delta^{-1} \tau)$. -/
theorem expKernelSymS_mulVec_eq_zero_iff {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (u : Fin K → ℝ) :
    expKernelSymS nVec τVec *ᵥ u = 0 ↔
      ∃ c : ℝ, u = c • ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec) := by
  have hdet := isUnit_expKernelDiagScale hτ hn; have hτ_ne : ∀ k, τVec k ≠ 0 := fun k ↦ (hτ k).ne'
  rw [expKernelSymS_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hu
    have hHu : expKernelMatrixH nVec τVec *ᵥ (expKernelDiagScale nVec τVec *ᵥ u) = 0 := by
      have hmul := congrArg (expKernelDiagScale nVec τVec *ᵥ ·) hu
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
    obtain ⟨c, hc⟩ := (expKernelMatrixH_mulVec_eq_zero_iff hτ_ne hsum _).mp hHu
    refine ⟨c, ?_⟩
    have hmul := congrArg ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ ·) hc
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, show expKernelDiagScale nVec τVec *ᵥ
        ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec) = τVec by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec],
      Matrix.mulVec_smul, expKernelMatrixH_mulVec_tauVec hτ_ne hsum, smul_zero, Matrix.mulVec_zero]

/-- Strict positivity of `expKernelSymS` on the subspace orthogonal to its critical null vector
$\Delta^{-1} \tau$. -/
theorem dotProduct_expKernelSymS_pos_of_orth {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    {u : Fin K → ℝ} (hu : u ≠ 0)
    (horth : ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec) ⬝ᵥ u = 0) :
    0 < u ⬝ᵥ (expKernelSymS nVec τVec *ᵥ u) := by
  have hpsd := posSemidef_expKernelSymS hτ hn hsum.le
  refine lt_of_le_of_ne (by simpa using hpsd.dotProduct_mulVec_nonneg u) fun hzero ↦ ?_
  obtain ⟨c, rfl⟩ := (expKernelSymS_mulVec_eq_zero_iff hτ hn hsum u).mp
    (hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using hzero.symm))
  rw [dotProduct_smul, smul_eq_mul] at horth
  have hnorm_pos : 0 < ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec) ⬝ᵥ
      ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec) := by
    rw [inv_expKernelDiagScale hτ hn]; simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.sum_congr rfl fun k _ ↦ sqrt_div_mul_sqrt_div_mul_tau (hτ k) (hn k)]
    exact expKernelAlpha_pos hτ (fun k ↦ (hn k).le) hsum
  rcases mul_eq_zero.mp horth with hc0 | hdot0
  · subst hc0; exact hu (zero_smul ℝ _)
  · linarith

/-- Strict positivity on the `nVec`-orthogonal subspace $\{v : n \cdot v = 0\}$. -/
theorem dotProduct_expKernelSymS_pos_of_nVec_orth {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    {v : Fin K → ℝ} (hv : v ≠ 0) (horth : nVec ⬝ᵥ v = 0) :
    0 < ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ v) ⬝ᵥ
        (expKernelSymS nVec τVec *ᵥ ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ v)) ∧
      expKernelMatrixH nVec τVec *ᵥ v ≠ 0 := by
  have hdet := isUnit_expKernelDiagScale hτ hn
  have hα_pos := expKernelAlpha_pos hτ (fun k ↦ (hn k).le) hsum
  have hu_ne : (expKernelDiagScale nVec τVec)⁻¹ *ᵥ v ≠ 0 := fun hu0 ↦ by
    have hmul := congrArg (expKernelDiagScale nVec τVec *ᵥ ·) hu0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul; exact hv hmul
  have hu_orth : ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec) ⬝ᵥ
      ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ v) = 0 := by
    rw [inv_expKernelDiagScale hτ hn]; simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.sum_congr rfl fun k _ ↦ sqrt_div_mul_sqrt_div_mul_tau (hτ k) (hn k)]; exact horth
  have hHv : expKernelMatrixH nVec τVec *ᵥ v ≠ 0 := fun h0 ↦ by
    obtain ⟨c, rfl⟩ := (expKernelMatrixH_mulVec_eq_zero_iff (fun k ↦ (hτ k).ne') hsum v).mp h0
    rw [dotProduct_smul, smul_eq_mul, dotProduct_nVec_tauVec_eq_alpha] at horth
    rcases mul_eq_zero.mp horth with hc | hα0
    · subst hc; exact hv (zero_smul ℝ _)
    · exact hα_pos.ne' hα0
  exact ⟨dotProduct_expKernelSymS_pos_of_orth hτ hn hsum hu_ne hu_orth, hHv⟩

/-- Subcritical coupling contraction identity for arbitrary `K`. -/
theorem expKernelVecK_dotProduct_inv_expKernelMatrixH_ones {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) (hsum : ∑ k : Fin K, nVec k ≠ 1) :
    expKernelVecK nVec τVec ⬝ᵥ ((expKernelMatrixH nVec τVec)⁻¹ *ᵥ (fun _ ↦ 1)) =
      (∑ k : Fin K, nVec k) / (1 - ∑ k : Fin K, nVec k) := by
  have h1n : 1 - ∑ k : Fin K, nVec k ≠ 0 := sub_ne_zero.mpr hsum.symm
  have hdet_ne : (expKernelMatrixH nVec τVec).det ≠ 0 := by
    rw [det_expKernelMatrixH]
    exact mul_ne_zero h1n (Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (hτ k))
  have hsol : expKernelMatrixH nVec τVec *ᵥ ((1 - ∑ k : Fin K, nVec k)⁻¹ • τVec) = fun _ ↦ 1 := by
    rw [Matrix.mulVec_smul, expKernelMatrixH_mulVec_tauVec_eq hτ]; ext i; simp [inv_mul_cancel₀ h1n]
  rw [show (expKernelMatrixH nVec τVec)⁻¹ *ᵥ (fun _ ↦ 1) = (1 - ∑ k : Fin K, nVec k)⁻¹ • τVec by
      rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_ne.isUnit, Matrix.one_mulVec],
    dotProduct_smul, smul_eq_mul,
    show expKernelVecK nVec τVec ⬝ᵥ τVec = ∑ k : Fin K, nVec k by
      simp only [dotProduct, expKernelVecK_apply]
      exact Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hτ k),
    inv_mul_eq_div]

/-- Exact subcritical diagonal evaluation for arbitrary `K`. -/
theorem diagonal_subcritical_eval_K {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) (hsum : ∑ k : Fin K, nVec k < 1) (ν₀ s : ℝ) :
    -ν₀ * s - ν₀ * (expKernelVecK nVec τVec ⬝ᵥ
        ((expKernelMatrixH nVec τVec)⁻¹ *ᵥ (fun _ ↦ s))) =
      -(ν₀ / (1 - ∑ k : Fin K, nVec k)) * s := by
  have h1n : 1 - ∑ k : Fin K, nVec k ≠ 0 := (sub_pos.mpr hsum).ne'
  rw [show (fun _ : Fin K ↦ s) = s • (fun _ : Fin K ↦ (1 : ℝ)) by ext k; simp,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    expKernelVecK_dotProduct_inv_expKernelMatrixH_ones hτ hsum.ne]
  field_simp [h1n]; ring

end KernelAndSubcritical

/-! ### 3. Critical Lagrange--Charpit reduction, slow-fast normal form, and Tauberian bridge -/

section CriticalNormalForm

/-- Steady-state Lagrange--Charpit identity along `K`-dimensional characteristic curves. -/
theorem lagrangeCharpit_steadyState_K {K : ℕ} {U : Set (Fin K → ℝ)}
    {P_tilde : (Fin K → ℝ) → ℝ} {s : ℝ → Fin K → ℝ} {nVec τVec : Fin K → ℝ} {ω ν₀ l : ℝ}
    (hU : IsOpen U) (hP_diff : ContDiffOn ℝ 1 P_tilde U) (hP_pos : ∀ x ∈ U, 0 < P_tilde x)
    (hPDE : ∀ x ∈ U, -(∑ k : Fin K, (x k / τVec k) * fderiv ℝ P_tilde x (Pi.single k 1)) +
        nbdSeriesSum ω (expKernelVecK nVec τVec ⬝ᵥ x) *
          (ν₀ * P_tilde x - ∑ k : Fin K, fderiv ℝ P_tilde x (Pi.single k 1)) = 0)
    (hs_mem : s l ∈ U)
    (hs_deriv : ∀ k : Fin K, HasDerivAt (fun t ↦ s t k)
      (-nbdSeriesSum ω (expKernelVecK nVec τVec ⬝ᵥ s l) - s l k / τVec k) l) :
    HasDerivAt (fun t ↦ Real.log (P_tilde (s t)))
      (-ν₀ * nbdSeriesSum ω (expKernelVecK nVec τVec ⬝ᵥ s l)) l := by
  set S : ℝ := nbdSeriesSum ω (expKernelVecK nVec τVec ⬝ᵥ s l)
  have hP_ne := (hP_pos (s l) hs_mem).ne'
  have hP_fderiv : HasFDerivAt P_tilde (fderiv ℝ P_tilde (s l)) (s l) :=
    ((hP_diff.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hs_mem)).hasFDerivAt
  let v : Fin K → ℝ := fun k ↦ -S - s l k / τVec k
  have hs_vec : HasDerivAt s v l := hasDerivAt_pi.mpr hs_deriv
  have hv_sum : v = ∑ k : Fin K, v k • Pi.single k (1 : ℝ) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hpde_l := hPDE (s l) hs_mem
  have hDP_val : fderiv ℝ P_tilde (s l) v = -(ν₀ * S * P_tilde (s l)) := by
    rw [hv_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, v, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    dsimp only [S] at *; linarith [hpde_l]
  refine ((hP_fderiv.comp_hasDerivAt l hs_vec).log hP_ne).congr_deriv ?_
  dsimp only [Function.comp_def]; rw [hDP_val]; field_simp [hP_ne]

/-- Slow critical eigen-coordinate $X = \frac{1}{\alpha} \sum_{k=1}^K n_k s_k$. -/
noncomputable def criticalSlowCoord {K : ℕ} (nVec τVec s : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, nVec k * s k) / expKernelAlpha nVec τVec

lemma criticalSlowCoord_def {K : ℕ} (nVec τVec s : Fin K → ℝ) :
    criticalSlowCoord nVec τVec s = (∑ k : Fin K, nVec k * s k) / expKernelAlpha nVec τVec := rfl

lemma criticalSlowCoord_eq_dotProduct {K : ℕ} (nVec τVec s : Fin K → ℝ) :
    criticalSlowCoord nVec τVec s = (nVec ⬝ᵥ s) / expKernelAlpha nVec τVec := rfl

@[simp] lemma criticalSlowCoord_const {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : ∑ k : Fin K, nVec k = 1) (s₀ : ℝ) :
    criticalSlowCoord nVec τVec (fun _ ↦ s₀) = s₀ / expKernelAlpha nVec τVec := by
  rw [criticalSlowCoord_def, ← Finset.sum_mul, hsum, one_mul]

/-- Fast critical projection $Y = s - X \tau$ onto the `nVec`-orthogonal subspace. -/
noncomputable def criticalFastProj {K : ℕ} (nVec τVec s : Fin K → ℝ) : Fin K → ℝ :=
  s - criticalSlowCoord nVec τVec s • τVec

lemma criticalFastProj_def {K : ℕ} (nVec τVec s : Fin K → ℝ) :
    criticalFastProj nVec τVec s = s - criticalSlowCoord nVec τVec s • τVec := rfl

/-- The fast projection `criticalFastProj` is orthogonal to `nVec` whenever `α ≠ 0`. -/
theorem dotProduct_nVec_criticalFastProj {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hα : expKernelAlpha nVec τVec ≠ 0) (s : Fin K → ℝ) :
    nVec ⬝ᵥ criticalFastProj nVec τVec s = 0 := by
  rw [criticalFastProj_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_nVec_tauVec_eq_alpha nVec τVec, criticalSlowCoord_eq_dotProduct,
    div_mul_cancel₀ _ hα, sub_self]

/-- Exact slow-fast vector decomposition `s = X • τVec + Y`. -/
lemma criticalSlow_add_criticalFast_eq {K : ℕ} (nVec τVec s : Fin K → ℝ) :
    criticalSlowCoord nVec τVec s • τVec + criticalFastProj nVec τVec s = s := by
  rw [criticalFastProj_def]; abel

/-- Exact critical coupling decomposition:
$K \cdot s = X + K \cdot Y$ when $\sum n_k = 1$ and $\tau_k \ne 0$. -/
theorem expKernelVecK_dotProduct_eq {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) (hsum : ∑ k : Fin K, nVec k = 1) (s : Fin K → ℝ) :
    expKernelVecK nVec τVec ⬝ᵥ s =
      criticalSlowCoord nVec τVec s +
        expKernelVecK nVec τVec ⬝ᵥ criticalFastProj nVec τVec s := by
  conv_lhs => rw [← criticalSlow_add_criticalFast_eq nVec τVec s]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hKτ : expKernelVecK nVec τVec ⬝ᵥ τVec = 1 := by
    simp only [dotProduct, expKernelVecK_apply]
    rw [← hsum]; exact Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hτ k)
  rw [hKτ, mul_one]

/-- Exact linear cancellation in the `K`-dimensional critical Lagrange--Charpit dynamics. -/
theorem hasDerivAt_criticalSlowCoord_of_characteristic {K : ℕ} {nVec τVec : Fin K → ℝ}
    {s : ℝ → Fin K → ℝ} {ω l : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hs_deriv : ∀ k : Fin K, HasDerivAt (fun t ↦ s t k)
      (-nbdSeriesSum ω (expKernelVecK nVec τVec ⬝ᵥ s l) - s l k / τVec k) l) :
    let u := expKernelVecK nVec τVec ⬝ᵥ s l
    let α := expKernelAlpha nVec τVec
    HasDerivAt (fun t ↦ criticalSlowCoord nVec τVec (s t)) (-(nbdSeriesSum ω u + u) / α) l ∧
    HasDerivAt (fun t ↦ criticalFastProj nVec τVec (s t))
      (-(expKernelMatrixH nVec τVec *ᵥ criticalFastProj nVec τVec (s l)) +
        (nbdSeriesSum ω u + u) • ((1 / α) • τVec - (fun _ ↦ 1))) l := by
  intro u α
  have hα_pos := expKernelAlpha_pos hτ hn hsum
  have hτ_ne : ∀ k, τVec k ≠ 0 := fun k ↦ (hτ k).ne'
  set S : ℝ := nbdSeriesSum ω u
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ k : Fin K, nVec k * s t k) (-(S + u)) l := by
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hs_deriv k).const_mul (nVec k)).congr_deriv ?_
    simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      hsum, one_mul]
    rw [show ∑ k : Fin K, nVec k * (s l k / τVec k) = u by
      simp only [u, dotProduct, expKernelVecK_apply]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    ring
  have hX : HasDerivAt (fun t ↦ criticalSlowCoord nVec τVec (s t)) (-(S + u) / α) l := by
    simpa [criticalSlowCoord_def] using hsum_deriv.div_const α
  refine ⟨hX, ?_⟩
  have hY : HasDerivAt (fun t ↦ criticalFastProj nVec τVec (s t))
      (fun k ↦ (-S - s l k / τVec k) - (-(S + u) / α) * τVec k) l := by
    rw [hasDerivAt_pi]; intro k
    simpa [criticalFastProj_def] using (hs_deriv k).fun_sub (hX.mul_const (τVec k))
  refine hY.congr_deriv ?_
  set X := criticalSlowCoord nVec τVec (s l); set Y := criticalFastProj nVec τVec (s l)
  ext k
  have hsk : s l k = X * τVec k + Y k := by
    have := congrFun (criticalSlow_add_criticalFast_eq nVec τVec (s l)) k
    simpa [X, Y] using this.symm
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    expKernelMatrixH_mulVec_apply, hsk]
  rw [show (X * τVec k + Y k) / τVec k = X + Y k / τVec k by field_simp [(hτ k).ne'],
    show u = X + expKernelVecK nVec τVec ⬝ᵥ Y from expKernelVecK_dotProduct_eq hτ_ne hsum (s l)]
  ring

/-- Quantitative transcritical normal-form remainder bound in `K` dimensions. -/
theorem abs_critical_transcritical_remainder_K_le {K : ℕ} {nVec τVec : Fin K → ℝ} {ω : ℝ}
    (hω : 0 < ω) (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (s : Fin K → ℝ)
    (hu : |expKernelVecK nVec τVec ⬝ᵥ s| ≤ min 1 (Real.log (1 + 1 / (2 * ω)) / 2)) :
    let u := expKernelVecK nVec τVec ⬝ᵥ s
    let α := expKernelAlpha nVec τVec
    let X := criticalSlowCoord nVec τVec s
    let yC := expKernelVecK nVec τVec ⬝ᵥ criticalFastProj nVec τVec s
    let C := 4 * (ω + 1) * (1 + 4 * ω)
    |-(nbdSeriesSum ω u + u) / α - (-((ω + 1) / (2 * α)) * X ^ 2)| ≤
        ((ω + 1) / (2 * α)) * (2 * |X| * |yC| + yC ^ 2) + (C / α) * |u| ^ 3 ∧
      ∀ k : Fin K, |(nbdSeriesSum ω u + u) * (τVec k / α - 1)| ≤
        |τVec k / α - 1| * (((ω + 1) / 2) * u ^ 2 + C * |u| ^ 3) := by
  intro u α X yC C
  have hα_pos := expKernelAlpha_pos hτ hn hsum
  set R : ℝ := nbdSeriesSum ω u - (-u + ((ω + 1) / 2) * u ^ 2)
  have hR_le : |R| ≤ C * |u| ^ 3 := abs_nbdSeriesSum_sub_quadratic_le hω hu
  have hSu : nbdSeriesSum ω u + u = ((ω + 1) / 2) * u ^ 2 + R := by dsimp only [R]; ring
  have hu_XY : u = X + yC := expKernelVecK_dotProduct_eq (fun k ↦ (hτ k).ne') hsum s
  constructor
  · have hcoeff : 0 ≤ (ω + 1) / (2 * α) := by positivity
    have hterm1 : |(-((ω + 1) / (2 * α))) * (u ^ 2 - X ^ 2)| ≤
        ((ω + 1) / (2 * α)) * (2 * |X| * |yC| + yC ^ 2) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hcoeff,
        show u ^ 2 - X ^ 2 = 2 * X * yC + yC ^ 2 by rw [hu_XY]; ring]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) hcoeff
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg yC)]
    rw [show -(nbdSeriesSum ω u + u) / α - (-((ω + 1) / (2 * α)) * X ^ 2) =
      -((ω + 1) / (2 * α)) * (u ^ 2 - X ^ 2) - R / α by rw [hSu]; field_simp [hα_pos.ne']; ring]
    exact (abs_sub _ _).trans (add_le_add hterm1 (by
      rw [abs_div, abs_of_pos hα_pos]
      exact (div_le_div_of_nonneg_right hR_le hα_pos.le).trans_eq (by ring)))
  · intro k; rw [hSu, abs_mul, mul_comm _ |τVec k / α - 1|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |((ω + 1) / 2) * u ^ 2 + R| ≤ |((ω + 1) / 2) * u ^ 2| + |R| := abs_add_le _ _
      _ = ((ω + 1) / 2) * u ^ 2 + |R| := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg u))]
      _ ≤ ((ω + 1) / 2) * u ^ 2 + C * |u| ^ 3 := by linarith

/-- Explicit transcritical normal-form slow coordinate
$X(l) = \frac{2\alpha}{\omega + 1} \frac{1}{l - l_0}$. -/
noncomputable def criticalNormalXK {K : ℕ} (nVec τVec : Fin K → ℝ) (ω l₀ l : ℝ) : ℝ :=
  (2 * expKernelAlpha nVec τVec / (ω + 1)) / (l - l₀)

/-- Definitional unfolding lemma for `HawkesNBD.criticalNormalXK`. -/
lemma criticalNormalXK_def {K : ℕ} (nVec τVec : Fin K → ℝ) (ω l₀ l : ℝ) :
    criticalNormalXK nVec τVec ω l₀ l =
      (2 * expKernelAlpha nVec τVec / (ω + 1)) / (l - l₀) := rfl

/-- `criticalNormalXK` solves $\frac{dX}{dl} = -\frac{\omega + 1}{2\alpha} X^2$ for `l ≠ l₀`. -/
theorem hasDerivAt_criticalNormalXK {K : ℕ} {nVec τVec : Fin K → ℝ} {ω l₀ l : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hω : 0 ≤ ω) (hl : l ≠ l₀) :
    HasDerivAt (criticalNormalXK nVec τVec ω l₀)
      (-((ω + 1) / (2 * expKernelAlpha nVec τVec)) *
        (criticalNormalXK nVec τVec ω l₀ l) ^ 2) l := by
  have hα_pos := expKernelAlpha_pos hτ hn hsum
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hl0 : l - l₀ ≠ 0 := sub_ne_zero.mpr hl
  have hinv := (((hasDerivAt_id l).sub_const l₀).inv hl0).const_mul
    (2 * expKernelAlpha nVec τVec / (ω + 1))
  rw [show criticalNormalXK nVec τVec ω l₀ =
      fun t ↦ 2 * expKernelAlpha nVec τVec / (ω + 1) * (t - l₀)⁻¹ by
    ext t; simp [criticalNormalXK_def, div_eq_mul_inv]]
  refine hinv.congr_deriv ?_; simp only [id_eq]; field_simp [hα_pos.ne', hω1, hl0]

/-- Explicit spectral normal-form fast coordinate $Y(l) = \mathrm{e}^{-(l - l_0) H} y_0$. -/
noncomputable def criticalNormalYK {K : ℕ} (nVec τVec y₀ : Fin K → ℝ) (l₀ l : ℝ) : Fin K → ℝ :=
  let hS := isHermitian_expKernelSymS nVec τVec; let u₀ := (expKernelDiagScale nVec τVec)⁻¹ *ᵥ y₀
  expKernelDiagScale nVec τVec *ᵥ ∑ j : Fin K,
    ((u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) * Real.exp (-hS.eigenvalues j * (l - l₀))) •
      ⇑(hS.eigenvectorBasis j)

lemma criticalNormalYK_def {K : ℕ} (nVec τVec y₀ : Fin K → ℝ) (l₀ l : ℝ) :
    criticalNormalYK nVec τVec y₀ l₀ l =
      let hS := isHermitian_expKernelSymS nVec τVec
      let u₀ := (expKernelDiagScale nVec τVec)⁻¹ *ᵥ y₀
      expKernelDiagScale nVec τVec *ᵥ ∑ j : Fin K, ((u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) *
        Real.exp (-hS.eigenvalues j * (l - l₀))) • ⇑(hS.eigenvectorBasis j) := rfl

private lemma hasDerivAt_mulVec_const {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    {u : ℝ → Fin K → ℝ} {u' : Fin K → ℝ} {l : ℝ} (hu : HasDerivAt u u' l) :
    HasDerivAt (fun t ↦ A *ᵥ u t) (A *ᵥ u') l := by
  rw [hasDerivAt_pi]; intro i
  rw [show (fun t ↦ (A *ᵥ u t) i) = fun t ↦ ∑ j : Fin K, A i j * u t j by
    ext t; simp [Matrix.mulVec, dotProduct]]
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    ((hasDerivAt_pi.mp hu j).const_mul (A i j))).congr_deriv ?_
  simp [Matrix.mulVec, dotProduct]

private lemma expKernelDiagScale_mulVec_nVec {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) :
    expKernelDiagScale nVec τVec *ᵥ nVec = (expKernelDiagScale nVec τVec)⁻¹ *ᵥ τVec := by
  rw [inv_expKernelDiagScale hτ hn, expKernelDiagScale_def]
  ext k; simp only [Matrix.mulVec_diagonal]
  have hτpos := hτ k; have hnpos := hn k
  rw [Real.sqrt_div hτpos.le, Real.sqrt_div hnpos.le]
  have h1 : Real.sqrt (τVec k) / Real.sqrt (nVec k) * nVec k =
      Real.sqrt (τVec k) * Real.sqrt (nVec k) := by
    nth_rw 2 [← Real.mul_self_sqrt hnpos.le]
    field_simp [(Real.sqrt_pos.mpr hnpos).ne']
  have h2 : Real.sqrt (nVec k) / Real.sqrt (τVec k) * τVec k =
      Real.sqrt (τVec k) * Real.sqrt (nVec k) := by
    nth_rw 2 [← Real.mul_self_sqrt hτpos.le]
    field_simp [(Real.sqrt_pos.mpr hτpos).ne']
  exact h1.trans h2.symm

private lemma eigenvectorBasis_dotProduct_null_eq_zero {K : ℕ} {nVec τVec y₀ : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hy₀ : nVec ⬝ᵥ y₀ = 0) {j : Fin K}
    (hμ : (isHermitian_expKernelSymS nVec τVec).eigenvalues j = 0) :
    ((expKernelDiagScale nVec τVec)⁻¹ *ᵥ y₀) ⬝ᵥ
      ⇑((isHermitian_expKernelSymS nVec τVec).eigenvectorBasis j) = 0 := by
  let hS := isHermitian_expKernelSymS nVec τVec; have hdet := isUnit_expKernelDiagScale hτ hn
  have hSj : expKernelSymS nVec τVec *ᵥ ⇑(hS.eigenvectorBasis j) = 0 := by
    rw [hS.mulVec_eigenvectorBasis j, hμ, zero_smul]
  obtain ⟨c, hc⟩ := (expKernelSymS_mulVec_eq_zero_iff hτ hn hsum _).mp hSj
  rw [hc, dotProduct_smul, smul_eq_mul, ← expKernelDiagScale_mulVec_nVec hτ hn,
    dotProduct_comm _ (expKernelDiagScale nVec τVec *ᵥ nVec),
    show expKernelDiagScale nVec τVec *ᵥ nVec = nVec ᵥ* expKernelDiagScale nVec τVec by
      ext i; simp [expKernelDiagScale_def, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal,
        mul_comm],
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec, hy₀, mul_zero]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- At `l = l₀`, `criticalNormalYK` equals `y₀` when `0 < τVec k` and `0 < nVec k`. -/
@[simp] theorem criticalNormalYK_self {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (y₀ : Fin K → ℝ) (l₀ : ℝ) :
    criticalNormalYK nVec τVec y₀ l₀ l₀ = y₀ := by
  have hdet := isUnit_expKernelDiagScale hτ hn
  let hS := isHermitian_expKernelSymS nVec τVec; let u₀ := (expKernelDiagScale nVec τVec)⁻¹ *ᵥ y₀
  have hsum_eq : ∑ j : Fin K, (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) • ⇑(hS.eigenvectorBasis j) = u₀ := by
    let u₀Lp : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 u₀
    have hcoeff : ∀ j : Fin K, inner ℝ (hS.eigenvectorBasis j) u₀Lp =
        u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j) := fun j ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa [u₀Lp, hcoeff] using congrArg WithLp.ofLp (hS.eigenvectorBasis.sum_repr' u₀Lp)
  rw [criticalNormalYK_def]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [hsum_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- `criticalNormalYK` solves $\frac{dY}{dl} = -H Y$ when `0 < τVec k` and `0 < nVec k`. -/
theorem hasDerivAt_criticalNormalYK {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (y₀ : Fin K → ℝ) (l₀ l : ℝ) :
    HasDerivAt (criticalNormalYK nVec τVec y₀ l₀)
      (-(expKernelMatrixH nVec τVec *ᵥ criticalNormalYK nVec τVec y₀ l₀ l)) l := by
  have hdet := isUnit_expKernelDiagScale hτ hn
  let hS := isHermitian_expKernelSymS nVec τVec; let S := expKernelSymS nVec τVec
  let Δ := expKernelDiagScale nVec τVec; let u₀ := Δ⁻¹ *ᵥ y₀
  let w : ℝ → Fin K → ℝ := fun t ↦ ∑ j : Fin K,
    ((u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) * Real.exp (-hS.eigenvalues j * (t - l₀))) •
      ⇑(hS.eigenvectorBasis j)
  have hw_deriv : HasDerivAt w (-(S *ᵥ w l)) l := by
    rw [hasDerivAt_pi]; intro i
    rw [show (fun t ↦ w t i) = fun t ↦ ∑ j : Fin K,
        ((u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) * Real.exp (-hS.eigenvalues j * (t - l₀))) *
          (hS.eigenvectorBasis j i) by
      ext t; simp [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    have hsum_d := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -hS.eigenvalues j * (t - l₀)) (-hS.eigenvalues j) l := by
        simpa using ((hasDerivAt_id l).sub_const l₀).const_mul (-hS.eigenvalues j)
      exact (hlin.exp.const_mul (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j))).mul_const
        (hS.eigenvectorBasis j i)
    refine hsum_d.congr_deriv ?_
    rw [show -(S *ᵥ w l) = ∑ j : Fin K,
        (-hS.eigenvalues j * ((u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) *
          Real.exp (-hS.eigenvalues j * (l - l₀)))) • ⇑(hS.eigenvectorBasis j) by
      dsimp only [w]; rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis j, smul_smul, ← neg_smul]; congr 1; ring]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (hasDerivAt_mulVec_const Δ hw_deriv).congr_deriv ?_
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    show Δ * S = expKernelMatrixH nVec τVec * Δ by
      rw [show S = Δ⁻¹ * expKernelMatrixH nVec τVec * Δ from rfl, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul],
    ← Matrix.mulVec_mulVec]; rfl

/-- When `nVec ⬝ᵥ y₀ = 0`, `criticalNormalYK` stays in `{v | nVec ⬝ᵥ v = 0}`. -/
theorem dotProduct_nVec_criticalNormalYK {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    {y₀ : Fin K → ℝ} (hy₀ : nVec ⬝ᵥ y₀ = 0) (l₀ l : ℝ) :
    nVec ⬝ᵥ criticalNormalYK nVec τVec y₀ l₀ l = 0 := by
  let hS := isHermitian_expKernelSymS nVec τVec; let S := expKernelSymS nVec τVec
  let Δ := expKernelDiagScale nVec τVec; let u₀ := Δ⁻¹ *ᵥ y₀
  have hS_null : S *ᵥ (Δ⁻¹ *ᵥ τVec) = 0 :=
    (expKernelSymS_mulVec_eq_zero_iff hτ hn hsum _).mpr ⟨1, by simp [Δ]⟩
  have hdot_term : ∀ j : Fin K,
      (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) * (nVec ⬝ᵥ (Δ *ᵥ ⇑(hS.eigenvectorBasis j))) = 0 := by
    intro j
    by_cases hμ : hS.eigenvalues j = 0
    · rw [eigenvectorBasis_dotProduct_null_eq_zero hτ hn hsum hy₀ hμ, zero_mul]
    · have hΔsym : nVec ᵥ* Δ = Δ *ᵥ nVec := by
        ext k; simp [Δ, expKernelDiagScale_def, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal,
          mul_comm]
      have h1 : (Δ⁻¹ *ᵥ τVec) ⬝ᵥ (S *ᵥ ⇑(hS.eigenvectorBasis j)) =
          hS.eigenvalues j * ((Δ⁻¹ *ᵥ τVec) ⬝ᵥ ⇑(hS.eigenvectorBasis j)) := by
        rw [hS.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul]
      have h2 : (Δ⁻¹ *ᵥ τVec) ⬝ᵥ (S *ᵥ ⇑(hS.eigenvectorBasis j)) = 0 := by
        rw [Matrix.dotProduct_mulVec, show (Δ⁻¹ *ᵥ τVec) ᵥ* S = S *ᵥ (Δ⁻¹ *ᵥ τVec) by
          rw [← Matrix.mulVec_transpose, Matrix.isHermitian_iff_isSymm.mp hS],
          hS_null, zero_dotProduct]
      rw [Matrix.dotProduct_mulVec, hΔsym, expKernelDiagScale_mulVec_nVec hτ hn,
        (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left hμ, mul_zero]
  rw [criticalNormalYK_def, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    show (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j) * Real.exp (-hS.eigenvalues j * (l - l₀))) *
      (nVec ⬝ᵥ (Δ *ᵥ ⇑(hS.eigenvectorBasis j))) =
      Real.exp (-hS.eigenvalues j * (l - l₀)) *
        (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j) * (nVec ⬝ᵥ (Δ *ᵥ ⇑(hS.eigenvectorBasis j)))) by ring,
    hdot_term j, mul_zero]

/-- Asymptotic dominance of the slow coordinate over the fast normal-form trajectory:
$\lim_{l \to \infty} Y(l) / X(l) = 0$ componentwise when `nVec ⬝ᵥ y₀ = 0`. -/
theorem tendsto_criticalNormalYK_div_criticalNormalXK {K : ℕ} {nVec τVec : Fin K → ℝ}
    {y₀ : Fin K → ℝ} {ω l₀ : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hω : 0 ≤ ω) (hy₀ : nVec ⬝ᵥ y₀ = 0) :
    Tendsto (fun l : ℝ ↦
      fun k : Fin K ↦ criticalNormalYK nVec τVec y₀ l₀ l k /
        criticalNormalXK nVec τVec ω l₀ l) atTop (𝓝 0) := by
  have hα_pos := expKernelAlpha_pos hτ (fun k ↦ (hn k).le) hsum
  have hω1 : 0 < ω + 1 := by linarith
  let hS := isHermitian_expKernelSymS nVec τVec
  let Δ := expKernelDiagScale nVec τVec; let u₀ := Δ⁻¹ *ᵥ y₀
  rw [tendsto_pi_nhds]; intro k; simp only [Pi.zero_apply]
  have hexpand : ∀ l : ℝ, criticalNormalYK nVec τVec y₀ l₀ l k /
      criticalNormalXK nVec τVec ω l₀ l =
      ∑ j : Fin K, ((ω + 1) / (2 * expKernelAlpha nVec τVec) *
          (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) * (Δ *ᵥ ⇑(hS.eigenvectorBasis j)) k) *
        ((l - l₀) * Real.exp (-hS.eigenvalues j * (l - l₀))) := fun l ↦ by
    rw [criticalNormalYK_def, criticalNormalXK_def]
    simp only [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [u₀, Δ]; field_simp [hα_pos.ne', hω1.ne']
  simp_rw [hexpand]
  refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
  by_cases hμ : hS.eigenvalues j = 0
  · rw [eigenvectorBasis_dotProduct_null_eq_zero hτ hn hsum hy₀ hμ]; simp
  · have hμ_pos : 0 < hS.eigenvalues j :=
      lt_of_le_of_ne (eigenvalues_expKernelSymS_nonneg hτ hn hsum.le j) (Ne.symm hμ)
    have h_scaled : Tendsto (fun l : ℝ ↦ hS.eigenvalues j * (l - l₀)) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop hμ_pos
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := -l₀))).congr fun t ↦ by
          simp [sub_eq_add_neg])
    have h_lim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h_scaled).const_mul
      (((ω + 1) / (2 * expKernelAlpha nVec τVec) *
        (u₀ ⬝ᵥ ⇑(hS.eigenvectorBasis j)) * (Δ *ᵥ ⇑(hS.eigenvectorBasis j)) k) /
          hS.eigenvalues j)
    rw [mul_zero] at h_lim
    refine h_lim.congr fun l ↦ ?_
    dsimp only [Function.comp_def]; rw [pow_one, show -(hS.eigenvalues j * (l - l₀)) =
      -hS.eigenvalues j * (l - l₀) by ring]; field_simp [hμ_pos.ne']

/-- Explicit normal-form trajectory $s(l) = X(l)\,\tau + Y(l)$ for arbitrary `K`. -/
noncomputable def criticalNormalTrajectory {K : ℕ} (nVec τVec y₀ : Fin K → ℝ)
    (ω l₀ l : ℝ) : Fin K → ℝ :=
  criticalNormalXK nVec τVec ω l₀ l • τVec + criticalNormalYK nVec τVec y₀ l₀ l

/-- Definitional unfolding lemma for `HawkesNBD.criticalNormalTrajectory`. -/
lemma criticalNormalTrajectory_def {K : ℕ} (nVec τVec y₀ : Fin K → ℝ) (ω l₀ l : ℝ) :
    criticalNormalTrajectory nVec τVec y₀ ω l₀ l =
      criticalNormalXK nVec τVec ω l₀ l • τVec + criticalNormalYK nVec τVec y₀ l₀ l := rfl

/-- Extracting `criticalSlowCoord` and `criticalFastProj` from `X • τVec + Y` (`nVec ⬝ᵥ Y = 0`).
-/
lemma criticalSlowCoord_smul_add {K : ℕ} {nVec τVec Y : Fin K → ℝ}
    (hα : expKernelAlpha nVec τVec ≠ 0) (hY : nVec ⬝ᵥ Y = 0) (X : ℝ) :
    criticalSlowCoord nVec τVec (X • τVec + Y) = X ∧
      criticalFastProj nVec τVec (X • τVec + Y) = Y := by
  have hX : criticalSlowCoord nVec τVec (X • τVec + Y) = X := by
    rw [criticalSlowCoord_eq_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, hY,
      add_zero, dotProduct_nVec_tauVec_eq_alpha nVec τVec, mul_div_cancel_right₀ _ hα]
  refine ⟨hX, ?_⟩; rw [criticalFastProj_def, hX, add_sub_cancel_left]

/-- Integrated critical steady-state log-Laplace functional for arbitrary `K`:
$\log \tilde{P}_{ss}(s) = -\frac{2\nu_0 \alpha}{\omega + 1}\log X(s) +
\frac{\nu_0}{\alpha}\sum_{k=1}^K n_k \tau_k Y_k(s)$. -/
noncomputable def criticalLogPK {K : ℕ} (nVec τVec : Fin K → ℝ) (ν₀ ω : ℝ) (s : Fin K → ℝ) : ℝ :=
  -(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.log (criticalSlowCoord nVec τVec s) +
    (ν₀ / expKernelAlpha nVec τVec) * ∑ k : Fin K, nVec k * τVec k * criticalFastProj nVec τVec s k

lemma criticalLogPK_def {K : ℕ} (nVec τVec : Fin K → ℝ) (ν₀ ω : ℝ) (s : Fin K → ℝ) :
    criticalLogPK nVec τVec ν₀ ω s =
      -(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.log (criticalSlowCoord nVec τVec s) +
        (ν₀ / expKernelAlpha nVec τVec) *
          ∑ k : Fin K, nVec k * τVec k * criticalFastProj nVec τVec s k := rfl

/-- Specialization of `criticalLogPK` to `K = 2` matches `criticalLogP`. -/
theorem criticalLogPK_fin_two {n₁ n₂ τ₁ τ₂ ν₀ ω : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) (s : Fin 2 → ℝ) :
    criticalLogPK ![n₁, n₂] ![τ₁, τ₂] ν₀ ω s =
      criticalLogP n₁ n₂ τ₁ τ₂ ν₀ ω (criticalCoordX n₁ n₂ τ₁ τ₂ s)
        (criticalCoordY n₁ n₂ τ₁ τ₂ s) := by
  have hα_eq : expKernelAlpha ![n₁, n₂] ![τ₁, τ₂] = doubleExpAlpha n₁ n₂ τ₁ τ₂ := by
    simp [expKernelAlpha_def, doubleExpAlpha_def, Fin.sum_univ_two]; ring
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hX_eq : criticalSlowCoord ![n₁, n₂] ![τ₁, τ₂] s = criticalCoordX n₁ n₂ τ₁ τ₂ s := by
    rw [criticalSlowCoord_def, hα_eq, criticalCoordX_eq hα_pos.ne']; simp [Fin.sum_univ_two]
  have hY0 : criticalFastProj ![n₁, n₂] ![τ₁, τ₂] s 0 = -n₂ * criticalCoordY n₁ n₂ τ₁ τ₂ s := by
    rw [criticalFastProj_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hX_eq,
      criticalCoordX_eq hα_pos.ne', criticalCoordY_eq hα_pos.ne']
    simp only [Matrix.cons_val_zero]; field_simp [hα_pos.ne']
    rw [doubleExpAlpha_def, show n₁ = 1 - n₂ by linarith]; ring
  have hY1 : criticalFastProj ![n₁, n₂] ![τ₁, τ₂] s 1 = n₁ * criticalCoordY n₁ n₂ τ₁ τ₂ s := by
    rw [criticalFastProj_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hX_eq,
      criticalCoordX_eq hα_pos.ne', criticalCoordY_eq hα_pos.ne']
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hα_pos.ne']
    rw [doubleExpAlpha_def, show n₂ = 1 - n₁ by linarith]; ring
  rw [criticalLogPK_def, criticalLogP_def, hα_eq, hX_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hY0, hY1,
    doubleExpCritEigLarge_eq_alpha_div]
  field_simp [hα_pos.ne', hτ₁.ne', hτ₂.ne']; ring

/-- Exact integration of `criticalLogPK` along any slow-fast curve $s(t) = X(t)\,\tau + Y(t)$. -/
theorem hasDerivAt_criticalLogPK {K : ℕ} {nVec τVec : Fin K → ℝ} {X : ℝ → ℝ}
    {Y : ℝ → Fin K → ℝ} {ν₀ ω C₂ l : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hω : 0 ≤ ω) (hX_pos : 0 < X l)
    (hX_deriv : HasDerivAt X (-((ω + 1) / (2 * expKernelAlpha nVec τVec)) * X l ^ 2) l)
    (hY_orth : ∀ t : ℝ, nVec ⬝ᵥ Y t = 0)
    (hY_deriv : HasDerivAt Y (-(expKernelMatrixH nVec τVec *ᵥ Y l)) l) :
    HasDerivAt (fun t : ℝ ↦ criticalLogPK nVec τVec ν₀ ω (X t • τVec + Y t) + C₂)
      (ν₀ * (expKernelVecK nVec τVec ⬝ᵥ (X l • τVec + Y l))) l := by
  have hα_pos := expKernelAlpha_pos hτ hn hsum; have hω1 : ω + 1 ≠ 0 := by linarith
  have h_eq : (fun t : ℝ ↦ criticalLogPK nVec τVec ν₀ ω (X t • τVec + Y t) + C₂) =
      fun t : ℝ ↦ -(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.log (X t) +
        (ν₀ / expKernelAlpha nVec τVec) * ∑ k : Fin K, nVec k * τVec k * Y t k + C₂ := by
    ext t; obtain ⟨hXt, hYt⟩ := criticalSlowCoord_smul_add hα_pos.ne' (hY_orth t) (X t)
    rw [criticalLogPK_def, hXt, hYt]
  rw [h_eq]
  have hlog := hX_deriv.log hX_pos.ne'
  have hsum_Y : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin K, nVec k * τVec k * Y t k)
      (∑ k : Fin K, nVec k * τVec k * (-(expKernelMatrixH nVec τVec *ᵥ Y l) k)) l :=
    HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pi.mp hY_deriv) k).const_mul (nVec k * τVec k)
  refine (((hlog.const_mul (-(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)))).add
    (hsum_Y.const_mul (ν₀ / expKernelAlpha nVec τVec))).add_const C₂).congr_deriv ?_
  have hHY_sum : ∑ k : Fin K, nVec k * τVec k * (-(expKernelMatrixH nVec τVec *ᵥ Y l) k) =
      expKernelAlpha nVec τVec * (expKernelVecK nVec τVec ⬝ᵥ Y l) := by
    simp_rw [expKernelMatrixH_mulVec_apply, mul_neg, mul_sub, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 : ∑ k : Fin K, nVec k * τVec k * (Y l k / τVec k) = ∑ k : Fin K, nVec k * Y l k :=
      Finset.sum_congr rfl fun k _ ↦ by field_simp [(hτ k).ne']
    have hY0 : ∑ k : Fin K, nVec k * Y l k = 0 := hY_orth l
    rw [h1, hY0, zero_sub, neg_neg, expKernelAlpha_def]
  have hKτ : expKernelVecK nVec τVec ⬝ᵥ τVec = 1 := by
    simp only [dotProduct, expKernelVecK_apply]
    rw [← hsum]; exact Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hτ k).ne'
  rw [hHY_sum, dotProduct_add, dotProduct_smul, smul_eq_mul, hKτ, mul_one]
  field_simp [hα_pos.ne', hω1, hX_pos.ne']

/-- Exact integration of `criticalLogPK` along `criticalNormalTrajectory` for `l > l₀`. -/
theorem hasDerivAt_criticalLogPK_trajectory {K : ℕ} {nVec τVec y₀ : Fin K → ℝ}
    {ν₀ ω C₂ l₀ l : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 < nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hω : 0 ≤ ω) (hy₀ : nVec ⬝ᵥ y₀ = 0) (hl : l₀ < l) :
    HasDerivAt (fun t : ℝ ↦
        criticalLogPK nVec τVec ν₀ ω (criticalNormalTrajectory nVec τVec y₀ ω l₀ t) + C₂)
      (ν₀ * (expKernelVecK nVec τVec ⬝ᵥ criticalNormalTrajectory nVec τVec y₀ ω l₀ l)) l := by
  have hα_pos := expKernelAlpha_pos hτ (fun k ↦ (hn k).le) hsum
  have hX_pos : 0 < criticalNormalXK nVec τVec ω l₀ l := by dsimp [criticalNormalXK]; positivity
  exact hasDerivAt_criticalLogPK hτ (fun k ↦ (hn k).le) hsum hω hX_pos
    (hasDerivAt_criticalNormalXK hτ (fun k ↦ (hn k).le) hsum hω hl.ne')
    (fun t ↦ dotProduct_nVec_criticalNormalYK hτ hn hsum hy₀ l₀ t)
    (hasDerivAt_criticalNormalYK hτ hn y₀ l₀ l)

/-- Critical log-Laplace power-law scaling `\eqref{power-law_exponent:K}` for arbitrary `K`:
$\lim_{s_0 \to 0^+} \frac{-\nu_0 s_0 + \log \tilde{P}_{ss}(s_0, \dots, s_0)}{\log s_0} =
-\frac{2 \nu_0 \alpha}{\omega + 1}$. -/
theorem tendsto_criticalLogQ_K_div_log {K : ℕ} {nVec τVec : Fin K → ℝ} {ν₀ ω : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1) (hω : 0 ≤ ω) :
    Tendsto (fun s₀ : ℝ ↦
        (-ν₀ * s₀ + criticalLogPK nVec τVec ν₀ ω (fun _ ↦ s₀)) / Real.log s₀)
      (𝓝[>] 0) (𝓝 (-(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)))) := by
  have hω1 : 0 < ω + 1 := by linarith
  set α := expKernelAlpha nVec τVec; set a : ℝ := 2 * ν₀ * α / (ω + 1)
  set c_fast : ℝ := (ν₀ / α) * ∑ k : Fin K, nVec k * τVec k * (1 - τVec k / α)
  set b : ℝ := -ν₀ + c_fast
  have hα_pos := expKernelAlpha_pos hτ hn hsum
  have hid : Tendsto (fun s₀ : ℝ ↦ b * s₀ + a * Real.log α) (𝓝[>] 0) (𝓝 (b * 0 + a * Real.log α)) :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s₀ : ℝ ↦ s₀) (𝓝[>] 0) (𝓝 0)).const_mul b).add tendsto_const_nhds
  have hlim : Tendsto (fun s₀ : ℝ ↦ -a + (b * s₀ + a * Real.log α) * (Real.log s₀)⁻¹)
      (𝓝[>] 0) (𝓝 (-a)) := by
    simpa [mul_zero, add_zero] using
      tendsto_const_nhds.add (hid.mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero))
  refine hlim.congr' ?_
  filter_upwards [Filter.Eventually.and self_mem_nhdsWithin
    ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)] with s₀ hs₀
  have hlog_ne : Real.log s₀ ≠ 0 := (Real.log_neg hs₀.1 hs₀.2).ne
  have hP_eval : criticalLogPK nVec τVec ν₀ ω (fun _ ↦ s₀) =
      -a * (Real.log s₀ - Real.log α) + c_fast * s₀ := by
    rw [criticalLogPK_def, criticalSlowCoord_const hsum, Real.log_div hs₀.1.ne' hα_pos.ne']
    have hY_const : ∑ k : Fin K, nVec k * τVec k * criticalFastProj nVec τVec (fun _ ↦ s₀) k =
        (∑ k : Fin K, nVec k * τVec k * (1 - τVec k / α)) * s₀ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [criticalFastProj_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        criticalSlowCoord_const hsum]
      change nVec k * τVec k * (s₀ - (s₀ / α) * τVec k) =
        nVec k * τVec k * (1 - τVec k / α) * s₀; ring
    rw [hY_const]; dsimp only [a, c_fast, α]; ring
  rw [hP_eval]; dsimp only [b]; field_simp [hlog_ne, hω1.ne']; ring

/-- Exact cumulant-generating function of `gammaMeasure (2 * ν₀ * α / (ω + 1)) ε` at `-s`. -/
theorem cgf_gammaMeasure_critical_K_eq {K : ℕ} {nVec τVec : Fin K → ℝ} {ν₀ ω ε s : ℝ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) (hs : -ε < s) :
    cgf id (gammaMeasure (2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) ε) (-s) =
      -(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.log (1 + s / ε) := by
  have hα_pos := expKernelAlpha_pos hτ hn hsum
  rw [TauCeti.Probability.cgf_id_gammaMeasure (by positivity) hε (t := -s) (by linarith),
    neg_div, sub_neg_eq_add]

/-- Small-cutoff limit $\varepsilon \to 0^+$ of the renormalized log-Laplace transform of
`gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`. -/
theorem tendsto_cgf_gammaMeasure_sub_log_critical_K {K : ℕ} {nVec τVec : Fin K → ℝ}
    {ν₀ ω s : ℝ} (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k)
    (hsum : ∑ k : Fin K, nVec k = 1) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hs : 0 < s) :
    Tendsto (fun ε : ℝ ↦
        cgf id (gammaMeasure (2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) ε) (-s) -
          (2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.log ε)
      (𝓝[>] 0) (𝓝 (-(2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.log s)) := by
  set a : ℝ := 2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)
  have hcont : ContinuousAt (fun ε : ℝ ↦ -a * Real.log (ε + s)) 0 :=
    continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log
      (by simp [hs.ne'] : (0 : ℝ) + s ≠ 0))
  have hlim : Tendsto (fun ε : ℝ ↦ -a * Real.log (ε + s)) (𝓝[>] 0) (𝓝 (-a * Real.log s)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [cgf_gammaMeasure_critical_K_eq hτ hn hsum hν₀ hω hε (by linarith),
    show 1 + s / ε = (ε + s) / ε by field_simp, Real.log_div (by linarith) hε.ne']; ring

/-- General Carr--Chmaj Tauberian bridge for the arbitrary-`K` critical exponential kernel. -/
theorem tendsto_critical_density_K_tauberian {K : ℕ} {nVec τVec : Fin K → ℝ}
    {ν₀ ω ε ξ₀ : ℝ} {P : ℝ → ℝ} {ℋ : ℂ → ℂ}
    (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k) (hsum : ∑ k : Fin K, nVec k = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hP_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ P ξ) (hP_anti : AntitoneOn P (Ici ξ₀))
    (hP_int : ∀ σ ∈ Ioo (-ε) 0, IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * P ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ε ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ε < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (P ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ε : ℂ) + z) ^ (((2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1) : ℝ)) : ℂ)) :
    Tendsto (fun lam : ℝ ↦
        P lam / (lam ^ (-1 + 2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)) * Real.exp (-ε * lam)))
      atTop (𝓝 ((ℋ (-ε)).re / Real.Gamma (2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)))) := by
  set a : ℝ := 2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)
  have hα_pos := expKernelAlpha_pos hτ hn hsum; have ha_pos : 0 < a := by positivity
  have htaub := LaplaceTransform.carr_chmaj_tauberian_eventually_antitone (φ := P) (l := -1 + a)
    (ϑ₀ := ε) (δ := ε) (ξ₀ := ξ₀) (by linarith) hε hε hP_nonneg hP_anti
    (by simpa only [neg_add_cancel] using hP_int) (by simpa only [neg_add_cancel] using hℋ_anal)
    fun z hz1 hz2 ↦ by rw [hℋ_eq z hz1 (by linarith)]; congr 2; push_cast; ring
  simpa [show -1 + a + 1 = a by ring] using htaub

private lemma antitoneOn_gammaPDFReal_of_le_K {a ε : ℝ} {S : Set ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hS_conv : Convex ℝ S) (hS_pos : S ⊆ Ioi 0)
    (hle : ∀ ξ ∈ S, a - 1 ≤ ε * ξ) : AntitoneOn (gammaPDFReal a ε) S := by
  have hf_anti : AntitoneOn (fun ξ : ℝ ↦ ξ ^ (a - 1) * Real.exp (-(ε * ξ))) S := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun ξ : ℝ ↦ ξ ^ (a - 2) * Real.exp (-(ε * ξ)) * (a - 1 - ε * ξ)) hS_conv
      ((continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hS_pos hξ).ne').mul (by fun_prop))
      (fun ξ hξ ↦ by
        have hξ_pos : 0 < ξ := hS_pos (interior_subset hξ)
        have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (a - 1)) ((a - 1) * ξ ^ (a - 2)) ξ := by
          simpa [show a - 1 - 1 = a - 2 by ring] using
            (hasDerivAt_id ξ).rpow_const (p := a - 1) (Or.inl hξ_pos.ne')
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(ε * x))) (-ε * Real.exp (-(ε * ξ))) ξ := by
          have hlin : HasDerivAt (fun x : ℝ ↦ -(ε * x)) (-ε) ξ :=
            (((hasDerivAt_id ξ).const_mul ε).neg).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        have hpm : ξ ^ (a - 2) * ξ = ξ ^ (a - 1) := by
          rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hξ_pos, Real.rpow_one]
        refine ((hpow.mul hexp).congr_deriv ?_).hasDerivWithinAt; rw [← hpm]; ring)
      (fun ξ hξ ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_pos_of_pos (hS_pos (interior_subset hξ)) _).le (Real.exp_pos _).le)
        (sub_nonpos.mpr (hle ξ (interior_subset hξ))))
  intro x hx y hy hxy
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hS_pos hx).le,
    TauCeti.Probability.gammaPDFReal_of_nonneg (hS_pos hy).le, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf_anti hx hy hxy)
    (div_nonneg (Real.rpow_pos_of_pos hε a).le (Real.Gamma_pos_of_pos ha).le)

/-- Carr--Chmaj Tauberian theorem verified directly on the critical `K`-exponential Gamma law
`gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`. -/
theorem tendsto_critical_density_gammaMeasure_K_tauberian {K : ℕ} {nVec τVec : Fin K → ℝ}
    {ν₀ ω ε : ℝ} (hτ : ∀ k, 0 < τVec k) (hn : ∀ k, 0 ≤ nVec k)
    (hsum : ∑ k : Fin K, nVec k = 1) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1)
    Tendsto (fun lam : ℝ ↦ gammaPDFReal a ε lam / (lam ^ (-1 + a) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have hα_pos := expKernelAlpha_pos hτ hn hsum
  have ha_pos : 0 < a := by positivity
  let ξ₀ : ℝ := max 1 ((a - 1) / ε)
  have h_int : ∀ σ ∈ Ioo (-ε) 0,
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * gammaPDFReal a ε ξ) (Ioi 0) := fun σ hσ ↦ by
    have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha_pos hε
      (t := -σ) (by linarith [hσ.1])
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha_pos hε] at hint
    exact hint.congr_fun (fun ξ (hξ : 0 < ξ) ↦ by
      dsimp only [smul_eq_mul]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]; ring)
      measurableSet_Ioi
  have htaub := tendsto_critical_density_K_tauberian (nVec := nVec) (τVec := τVec)
    (P := gammaPDFReal a ε) (ℋ := fun _ : ℂ ↦ (ε : ℂ) ^ (a : ℂ)) hτ hn hsum hν₀ hω hε
    (fun ξ _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha_pos hε ξ)
    (antitoneOn_gammaPDFReal_of_le_K ha_pos hε (convex_Ici ξ₀)
      (fun ξ hξ ↦ lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hξ))
      (fun ξ hξ ↦ (div_le_iff₀ hε).mp ((le_max_right 1 _).trans hξ) |>.trans_eq (mul_comm ξ ε)))
    h_int (fun _ _ ↦ analyticAt_const) fun z hz1 _ ↦ gammaPDFReal_critical_laplace_eq ha_pos hε hz1
  simpa [show (((ε : ℂ) ^ (a : ℂ)).re) = ε ^ a by
    rw [← Complex.ofReal_cpow hε.le, Complex.ofReal_re]] using htaub

/-- Concrete Section 4.c triple-exponential (`K = 3`) witness at `τVec = ![1, 2, 3]` and
`nVec = ![3/10, 1/5, 1/2]` (`α = 11/5 = 2.2`). -/
theorem section4c_triple_exp_witness (ν₀ ω ε : ℝ) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let nVec : Fin 3 → ℝ := ![3 / 10, 1 / 5, 1 / 2]; let τVec : Fin 3 → ℝ := ![1, 2, 3]
    expKernelAlpha nVec τVec = 11 / 5 ∧ (expKernelMatrixH nVec τVec).det = 0 ∧
    (expKernelSymS nVec τVec).PosSemidef ∧
    1 - 2 * ν₀ * expKernelAlpha nVec τVec / (ω + 1) = 1 - 22 * ν₀ / (5 * (ω + 1)) ∧
    1 - 2 * (1 / 5 : ℝ) * expKernelAlpha nVec τVec / (1 + 1) = 14 / 25 ∧
    1 - 2 * (1 / 5 : ℝ) * expKernelAlpha nVec τVec / (10 + 1) = 23 / 25 ∧
    1 - 2 * (1 : ℝ) * expKernelAlpha nVec τVec / (1 + 1) = -6 / 5 ∧
    1 - 2 * (1 : ℝ) * expKernelAlpha nVec τVec / (10 + 1) = 3 / 5 ∧
    Tendsto (fun s₀ : ℝ ↦
        (-ν₀ * s₀ + criticalLogPK nVec τVec ν₀ ω (fun _ ↦ s₀)) / Real.log s₀)
      (𝓝[>] 0) (𝓝 (-(22 * ν₀ / (5 * (ω + 1))))) ∧
    Tendsto (fun lam : ℝ ↦ gammaPDFReal (22 * ν₀ / (5 * (ω + 1))) ε lam /
        (lam ^ (-1 + 22 * ν₀ / (5 * (ω + 1))) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ (22 * ν₀ / (5 * (ω + 1))) / Real.Gamma (22 * ν₀ / (5 * (ω + 1))))) := by
  intro nVec τVec
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hτ : ∀ k : Fin 3, 0 < τVec k := fun k ↦ by fin_cases k <;> norm_num [τVec]
  have hn : ∀ k : Fin 3, 0 < nVec k := fun k ↦ by fin_cases k <;> norm_num [nVec]
  have hsum : ∑ k : Fin 3, nVec k = 1 := by simp [nVec, Fin.sum_univ_three]; norm_num
  have hα : expKernelAlpha nVec τVec = 11 / 5 := by
    simp [expKernelAlpha_def, nVec, τVec, Fin.sum_univ_three]; norm_num
  have hlog := tendsto_criticalLogQ_K_div_log (ν₀ := ν₀) hτ (fun k ↦ (hn k).le) hsum hω
  have htaub := tendsto_critical_density_gammaMeasure_K_tauberian (nVec := nVec) (τVec := τVec)
    hτ (fun k ↦ (hn k).le) hsum hν₀ hω hε
  rw [hα, show 2 * ν₀ * (11 / 5) / (ω + 1) = 22 * ν₀ / (5 * (ω + 1)) by
    field_simp [hω1]; ring] at hlog htaub
  refine ⟨hα, by rw [det_expKernelMatrixH, hsum, sub_self, zero_mul],
    posSemidef_expKernelSymS hτ hn hsum.le, by rw [hα]; field_simp [hω1]; ring,
    by rw [hα]; norm_num, by rw [hα]; norm_num, by rw [hα]; norm_num, by rw [hα]; norm_num,
    hlog, htaub⟩


/-- Excess-intensity power-law exponent $1 - \frac{2\nu_0 \alpha}{\omega + 1}$ for a finite
exponential superposition kernel. -/
noncomputable def expKernelExcessExponent (ν₀ α ω : ℝ) : ℝ :=
  1 - 2 * ν₀ * α / (ω + 1)

/-- Definitional unfolding lemma for `HawkesNBD.expKernelExcessExponent`. -/
lemma expKernelExcessExponent_def (ν₀ α ω : ℝ) :
    expKernelExcessExponent ν₀ α ω = 1 - 2 * ν₀ * α / (ω + 1) := rfl

/-- Small-$\omega$ limit of `expKernelExcessExponent`: as $\omega \to 0^+$, the excess-intensity
exponent converges to the Poisson--Hawkes exponent $1 - 2 \nu_0 \alpha$. -/
theorem tendsto_expKernelExcessExponent_zero (ν₀ α : ℝ) :
    Tendsto (expKernelExcessExponent ν₀ α) (𝓝[>] 0) (𝓝 (1 - 2 * ν₀ * α)) := by
  have hfn : expKernelExcessExponent ν₀ α = fun ω : ℝ ↦ 1 - 2 * ν₀ * α / (ω + 1) := rfl
  have hcont : ContinuousAt (fun ω : ℝ ↦ 1 - 2 * ν₀ * α / (ω + 1)) 0 :=
    continuousAt_const.sub
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num))
  rw [hfn]
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end CriticalNormalForm

end HawkesNBD
end Papers.arxiv_2301_06726
