module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.ClampedGUE

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_12925.ChoiProjection
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Reindexing, Trace-Norm Hölder Inequality, and Clamped-GUE Difference Moments

Defines the bipartite matrix reindexing equivalences `reindexMat` / `unreindexMat` between
`Fin (din * dout)` and `Fin din × Fin dout`, proves the pointwise and integral trace-norm Hölder
inequalities without `rpow`, evaluates the second and fourth moments of
`clampedGUE D z - clampedGUE D z'`, and derives `E[‖X - X'‖₁] ≥ 0.994 √α D` for `D ≥ 128`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology Cslib.Quantum
open scoped BigOperators ENNReal Real Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section ReindexMat

/-- Reindexing a `Fin (din * dout)` square matrix to `Fin din × Fin dout`. -/
def reindexMat {din dout : ℕ}
    (A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  A.submatrix finProdFinEquiv finProdFinEquiv

theorem reindexMat_apply {din dout : ℕ}
    (A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ)
    (p q : Fin din × Fin dout) :
    reindexMat A p q = A (finProdFinEquiv p) (finProdFinEquiv q) := by
  unfold reindexMat; rfl

/-- Inverse reindexing from `Fin din × Fin dout` back to `Fin (din * dout)`. -/
def unreindexMat {din dout : ℕ}
    (A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ :=
  A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem unreindexMat_apply {din dout : ℕ}
    (A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)
    (i j : Fin (din * dout)) :
    unreindexMat A i j = A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by
  unfold unreindexMat; rfl

theorem reindexMat_unreindexMat {din dout : ℕ}
    (A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    reindexMat (unreindexMat A) = A := by
  ext p q
  simp [reindexMat, unreindexMat]

theorem unreindexMat_reindexMat {din dout : ℕ}
    (A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    unreindexMat (reindexMat A) = A := by
  ext i j
  simp only [reindexMat, unreindexMat, Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem reindexMat_add {din dout : ℕ}
    (A B : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    reindexMat (A + B) = reindexMat A + reindexMat B := by
  ext p q; rfl

theorem reindexMat_sub {din dout : ℕ}
    (A B : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    reindexMat (A - B) = reindexMat A - reindexMat B := by
  ext p q; rfl

theorem reindexMat_smul {din dout : ℕ} (c : ℂ)
    (A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    reindexMat (c • A) = c • reindexMat A := by
  ext p q; rfl

theorem reindexMat_one {din dout : ℕ} :
    reindexMat (din := din) (dout := dout)
      (1 : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) = 1 := by
  ext p q
  simp only [reindexMat, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, finProdFinEquiv.injective.ne h]

theorem reindexMat_mul {din dout : ℕ}
    (A B : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    reindexMat (A * B) = reindexMat A * reindexMat B := by
  ext p q
  simp only [reindexMat, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm

theorem reindexMat_isHermitian {din dout : ℕ}
    {A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ} (hA : A.IsHermitian) :
    (reindexMat A).IsHermitian := by
  ext p q
  simpa [reindexMat] using
    congrFun (congrFun hA.eq (finProdFinEquiv p)) (finProdFinEquiv q)

theorem reindexMat_posSemidef {din dout : ℕ}
    {A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ} (hA : A.PosSemidef) :
    (reindexMat A).PosSemidef :=
  hA.submatrix finProdFinEquiv

theorem reindexMat_trace {din dout : ℕ}
    (A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    (reindexMat A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindexMat, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl

theorem frobNorm_reindexMat {din dout : ℕ}
    (A : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ) :
    frobNorm (reindexMat A) = frobNorm A := by
  have hsq : frobNorm (reindexMat A) ^ 2 = frobNorm A ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    have h1 : (reindexMat A)ᴴ * reindexMat A = reindexMat (Aᴴ * A) := by
      rw [reindexMat_mul]; rfl
    rw [h1, reindexMat_trace]
  nlinarith [frobNorm_nonneg (reindexMat A), frobNorm_nonneg A]

theorem unreindexMat_add {din dout : ℕ}
    (A B : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    unreindexMat (A + B) = unreindexMat A + unreindexMat B := by
  ext i j; rfl

theorem unreindexMat_sub {din dout : ℕ}
    (A B : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    unreindexMat (A - B) = unreindexMat A - unreindexMat B := by
  ext i j; rfl

theorem unreindexMat_smul {din dout : ℕ} (c : ℂ)
    (A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    unreindexMat (c • A) = c • unreindexMat A := by
  ext i j; rfl

theorem unreindexMat_mul {din dout : ℕ}
    (A B : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    unreindexMat (A * B) = unreindexMat A * unreindexMat B := by
  ext i j
  simp only [unreindexMat, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl).symm

theorem unreindexMat_isHermitian {din dout : ℕ}
    {A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ} (hA : A.IsHermitian) :
    (unreindexMat A).IsHermitian := by
  ext i j
  simpa [unreindexMat] using
    congrFun (congrFun hA.eq (finProdFinEquiv.symm i)) (finProdFinEquiv.symm j)

theorem unreindexMat_posSemidef {din dout : ℕ}
    {A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ} (hA : A.PosSemidef) :
    (unreindexMat A).PosSemidef :=
  hA.submatrix finProdFinEquiv.symm

theorem unreindexMat_trace {din dout : ℕ}
    (A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    (unreindexMat A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, unreindexMat, Matrix.submatrix_apply]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl

end ReindexMat

section HolderInequalities

/-- Pointwise Hermitian trace-norm Hölder inequality `(Tr(A²))³ ≤ ‖A‖₁² · Tr(A⁴)`. -/
theorem trace_sq_cube_le_traceNorm_sq_mul_trace_pow_four {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((A * A).trace.re) ^ 3 ≤ A.traceNorm ^ 2 * (A ^ 4).trace.re := by
  have h1 : A.traceNorm = ∑ i : n, |hA.eigenvalues i| := hA.traceNorm_eq_sum_abs_eigenvalues
  have h2 : (A * A).trace.re = ∑ i : n, hA.eigenvalues i ^ 2 := by
    rw [← sq, hA.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
  have h4 : (A ^ 4).trace.re = ∑ i : n, hA.eigenvalues i ^ 4 := by
    rw [hA.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
  rw [h1, h2, h4]
  let S1 := ∑ i : n, |hA.eigenvalues i|
  let S2 := ∑ i : n, hA.eigenvalues i ^ 2
  let S3 := ∑ i : n, |hA.eigenvalues i| ^ 3
  let S4 := ∑ i : n, hA.eigenvalues i ^ 4
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset n)
      (fun i ↦ Real.sqrt |hA.eigenvalues i|)
      (fun i ↦ Real.sqrt (|hA.eigenvalues i| ^ 3))
    have hL :
        ∑ i : n, Real.sqrt |hA.eigenvalues i| * Real.sqrt (|hA.eigenvalues i| ^ 3) = S2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.sqrt_mul (abs_nonneg _),
        show |hA.eigenvalues i| * |hA.eigenvalues i| ^ 3 = (hA.eigenvalues i ^ 2) ^ 2 by
          calc |hA.eigenvalues i| * |hA.eigenvalues i| ^ 3
              = (|hA.eigenvalues i| ^ 2) ^ 2 := by ring
            _ = (hA.eigenvalues i ^ 2) ^ 2 := by rw [sq_abs],
        Real.sqrt_sq (sq_nonneg _)]
    have hR1 : ∑ i : n, Real.sqrt |hA.eigenvalues i| ^ 2 = S1 :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hR2 : ∑ i : n, Real.sqrt (|hA.eigenvalues i| ^ 3) ^ 2 = S3 :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (pow_nonneg (abs_nonneg _) 3)
    rw [hL, hR1, hR2] at h
    have hsq := pow_le_pow_left₀ hS2_nn h 2
    rwa [mul_pow, Real.sq_sqrt hS1_nn, Real.sq_sqrt hS3_nn] at hsq
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset n)
      (fun i ↦ |hA.eigenvalues i|) (fun i ↦ hA.eigenvalues i ^ 2)
    have hL : ∑ i : n, |hA.eigenvalues i| * hA.eigenvalues i ^ 2 = S3 := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs, ← pow_succ']
    have hR1 : ∑ i : n, |hA.eigenvalues i| ^ 2 = S2 :=
      Finset.sum_congr rfl fun i _ ↦ sq_abs _
    have hR2 : ∑ i : n, (hA.eigenvalues i ^ 2) ^ 2 = S4 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL, hR1, hR2] at h
    have hsq := pow_le_pow_left₀ hS3_nn h 2
    rwa [mul_pow, Real.sq_sqrt hS2_nn, Real.sq_sqrt hS4_nn] at hsq
  have hpow4 : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := by
    calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = S1 ^ 2 * S3 ^ 2 := by ring
      _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  change S2 ^ 3 ≤ S1 ^ 2 * S4
  rcases eq_or_lt_of_le hS2_nn with h0 | hpos
  · rw [← h0]; norm_num; exact mul_nonneg (sq_nonneg _) hS4_nn
  · nlinarith [show S2 ^ 4 = S2 * S2 ^ 3 by ring,
      show S1 ^ 2 * (S2 * S4) = S2 * (S1 ^ 2 * S4) by ring]

/-- Integral Hölder inequality without `rpow`: if `0 ≤ u, v, w` and `v³ ≤ u² w` pointwise on a
probability space, then `(E[v])³ ≤ (E[u])² · E[w]`. -/
theorem integral_cube_le_integral_sq_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u v w : Ω → ℝ}
    (hu_nn : ∀ ω, 0 ≤ u ω) (hv_nn : ∀ ω, 0 ≤ v ω) (hw_nn : ∀ ω, 0 ≤ w ω)
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ)
    (hpt : ∀ ω, v ω ^ 3 ≤ u ω ^ 2 * w ω) :
    (∫ ω, v ω ∂μ) ^ 3 ≤ (∫ ω, u ω ∂μ) ^ 2 * (∫ ω, w ω ∂μ) := by
  have hyoung : ∀ lam : ℝ, 0 < lam →
      3 * (∫ ω, v ω ∂μ) ≤ 2 * lam * (∫ ω, u ω ∂μ) + lam⁻¹ ^ 2 * (∫ ω, w ω ∂μ) :=
    fun lam hlam ↦ by
      have hle : ∀ ω, 3 * v ω ≤ 2 * lam * u ω + lam⁻¹ ^ 2 * w ω := fun ω ↦ by
        have ha : 0 ≤ lam * u ω := mul_nonneg hlam.le (hu_nn ω)
        have hb : 0 ≤ lam⁻¹ ^ 2 * w ω := mul_nonneg (sq_nonneg _) (hw_nn ω)
        have hid : (2 * (lam * u ω) + lam⁻¹ ^ 2 * w ω) ^ 3 -
            27 * (lam * u ω) ^ 2 * (lam⁻¹ ^ 2 * w ω) =
            (lam * u ω - lam⁻¹ ^ 2 * w ω) ^ 2 * (8 * (lam * u ω) + lam⁻¹ ^ 2 * w ω) := by ring
        have hprod : (lam * u ω) ^ 2 * (lam⁻¹ ^ 2 * w ω) = u ω ^ 2 * w ω := by
          have : lam ^ 2 * lam⁻¹ ^ 2 = 1 := by field_simp [hlam.ne']
          linear_combination (u ω ^ 2 * w ω) * this
        have hcube : (3 * v ω) ^ 3 ≤ (2 * lam * u ω + lam⁻¹ ^ 2 * w ω) ^ 3 := by
          have h1 : 0 ≤ (lam * u ω - lam⁻¹ ^ 2 * w ω) ^ 2 *
              (8 * (lam * u ω) + lam⁻¹ ^ 2 * w ω) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          have h2 := hpt ω
          nlinarith
        by_contra hlt
        push Not at hlt
        have hlt3 : (2 * lam * u ω + lam⁻¹ ^ 2 * w ω) ^ 3 < (3 * v ω) ^ 3 :=
          pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
        linarith
      have hint := integral_mono (hv.const_mul 3)
        ((hu.const_mul (2 * lam)).add (hw.const_mul (lam⁻¹ ^ 2))) hle
      dsimp only [Pi.add_apply] at hint
      rw [integral_const_mul, integral_add (hu.const_mul _) (hw.const_mul _),
        integral_const_mul, integral_const_mul] at hint
      exact hint
  have hEv_nn : 0 ≤ ∫ ω, v ω ∂μ := integral_nonneg hv_nn
  have hEu_nn : 0 ≤ ∫ ω, u ω ∂μ := integral_nonneg hu_nn
  have hEw_nn : 0 ≤ ∫ ω, w ω ∂μ := integral_nonneg hw_nn
  rcases eq_or_lt_of_le hEv_nn with hEv0 | hEv_pos
  · rw [← hEv0]
    norm_num
    exact mul_nonneg (sq_nonneg _) hEw_nn
  · rcases eq_or_lt_of_le hEu_nn with hEu0 | hEu_pos
    · exfalso
      have h1 := hyoung (Real.sqrt ((∫ ω, w ω ∂μ) + 1) / Real.sqrt (∫ ω, v ω ∂μ)) (by positivity)
      rw [← hEu0, mul_zero, zero_add] at h1
      have hsq : (Real.sqrt ((∫ ω, w ω ∂μ) + 1) / Real.sqrt (∫ ω, v ω ∂μ))⁻¹ ^ 2 =
          (∫ ω, v ω ∂μ) / ((∫ ω, w ω ∂μ) + 1) := by
        rw [inv_div, div_pow, Real.sq_sqrt hEv_pos.le, Real.sq_sqrt (by linarith)]
      rw [hsq] at h1
      have h2 : (∫ ω, v ω ∂μ) / ((∫ ω, w ω ∂μ) + 1) * (∫ ω, w ω ∂μ) ≤ ∫ ω, v ω ∂μ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · have h1 := hyoung ((∫ ω, v ω ∂μ) / (∫ ω, u ω ∂μ)) (div_pos hEv_pos hEu_pos)
      have h2 : 2 * ((∫ ω, v ω ∂μ) / (∫ ω, u ω ∂μ)) * (∫ ω, u ω ∂μ) = 2 * ∫ ω, v ω ∂μ := by
        field_simp [hEu_pos.ne']
      have h3 : ((∫ ω, v ω ∂μ) / (∫ ω, u ω ∂μ))⁻¹ ^ 2 =
          (∫ ω, u ω ∂μ) ^ 2 / (∫ ω, v ω ∂μ) ^ 2 := by
        rw [inv_div, div_pow]
      rw [h2, h3] at h1
      have h4 : (∫ ω, v ω ∂μ) ≤ (∫ ω, u ω ∂μ) ^ 2 / (∫ ω, v ω ∂μ) ^ 2 * (∫ ω, w ω ∂μ) := by
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (∫ ω, v ω ∂μ))
      have h6 : (∫ ω, v ω ∂μ) ^ 2 * ((∫ ω, u ω ∂μ) ^ 2 / (∫ ω, v ω ∂μ) ^ 2 * (∫ ω, w ω ∂μ)) =
          (∫ ω, u ω ∂μ) ^ 2 * (∫ ω, w ω ∂μ) := by field_simp [hEv_pos.ne']
      linarith

end HolderInequalities

section DifferenceMoments

private local instance instIsProbGaussPiMom (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

private theorem opNorm_clampedGUE_pow_le_one {D : ℕ} (z : Fin D × Fin D → ℝ) (k : ℕ) :
    ‖clampedGUE D z ^ k‖ ≤ 1 := by
  induction k with
  | zero => rw [pow_zero]; exact opNorm_one_le
  | succ k ih =>
    rw [pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul ih (clampedGUE_opNorm_le_one D z) (norm_nonneg _) zero_le_one).trans
        (by norm_num)

private theorem integrable_trace_re_of_opNorm_le_one {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {G : Ω → Matrix (Fin D) (Fin D) ℂ} (hGc : Continuous G) (hGb : ∀ p, ‖G p‖ ≤ 1) :
    Integrable (fun p ↦ (G p).trace.re) ν := by
  refine (integrable_const (D : ℝ)).mono'
    (continuous_trace_re_of_continuous hGc).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |(G p).trace.re| ≤ ‖(G p).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i : Fin D, ‖G p i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        (norm_entry_le_opNorm _ i i).trans (hGb p)
    _ = D := by simp

private theorem integrable_trace_clampedGUE_re_sq {D : ℕ} (hD : 0 < D) :
    Integrable (fun w ↦ ((clampedGUE D w).trace.re) ^ 2) (gaussPi (Fin D × Fin D)) := by
  have hlip : ∀ u v, |(clampedGUE D u).trace.re - (clampedGUE D v).trace.re| ≤
      1 * eucNorm (u - v) := fun u v ↦ by simpa using abs_trace_clampedGUE_sub_le hD u v
  refine (integrable_const ((D : ℝ) ^ 2)).mono'
    ((continuous_of_eucLipschitz zero_le_one hlip).pow 2).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htr_le : |(clampedGUE D w).trace.re| ≤ D := by
    calc |(clampedGUE D w).trace.re|
        ≤ ‖(clampedGUE D w).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin D, ‖clampedGUE D w i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (norm_entry_le_opNorm _ i i).trans (clampedGUE_opNorm_le_one D w)
      _ = D := by simp
  have hsq := pow_le_pow_left₀ (abs_nonneg _) htr_le 2
  rwa [sq_abs] at hsq

/-- Second moment of the difference of two i.i.d. clamped-GUE matrices:
`E[Tr((X - X')²)] = 2 E[Tr(X²)]`. -/
theorem integral_trace_clampedGUE_sub_sq {D : ℕ} (hD : 0 < D) :
    let μ := gaussPi (Fin D × Fin D)
    (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      ((clampedGUE D p.1 - clampedGUE D p.2) *
        (clampedGUE D p.1 - clampedGUE D p.2)).trace.re ∂(μ.prod μ)) =
      2 * ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ := by
  intro μ
  have hexp : ∀ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      ((clampedGUE D p.1 - clampedGUE D p.2) *
        (clampedGUE D p.1 - clampedGUE D p.2)).trace.re =
      (clampedGUE D p.1 * clampedGUE D p.1).trace.re +
      (clampedGUE D p.2 * clampedGUE D p.2).trace.re -
      2 * (clampedGUE D p.1 * clampedGUE D p.2).trace.re := fun p ↦ by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm (clampedGUE D p.2) (clampedGUE D p.1)]
    simp only [Complex.sub_re]; ring
  simp_rw [hexp]
  have hint1 : Integrable (fun z ↦ (clampedGUE D z * clampedGUE D z).trace.re) μ :=
    integrable_trace_clampedGUE_sq hD
  have hint_cross : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      (((continuous_clampedGUE hD).comp continuous_fst).mul
        ((continuous_clampedGUE hD).comp continuous_snd))
      fun p ↦ (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul (clampedGUE_opNorm_le_one D p.1) (clampedGUE_opNorm_le_one D p.2)
          (norm_nonneg _) zero_le_one).trans (by norm_num)
  have h12 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 * clampedGUE D p.1).trace.re +
      (clampedGUE D p.2 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    (hint1.comp_fst μ).add (hint1.comp_snd μ)
  have h2c : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      2 * (clampedGUE D p.1 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    hint_cross.const_mul 2
  rw [integral_sub h12 h2c, integral_add (hint1.comp_fst μ) (hint1.comp_snd μ),
    integral_const_mul]
  have h1 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.1 * clampedGUE D p.1).trace.re ∂(μ.prod μ)) =
      ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ := by
    rw [integral_prod _ (hint1.comp_fst μ)]
    simp only [integral_const, probReal_univ, one_smul]
  have h2 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.2 * clampedGUE D p.2).trace.re ∂(μ.prod μ)) =
      ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ := by
    rw [integral_prod _ (hint1.comp_snd μ)]
    simp only [integral_const, probReal_univ, one_smul]
  have h3 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.1 * clampedGUE D p.2).trace.re ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ hint_cross]
    have hzero : ∀ z : Fin D × Fin D → ℝ,
        (∫ w, (clampedGUE D z * clampedGUE D w).trace.re ∂μ) = 0 := fun z ↦ by
      let L : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (clampedGUE D z * M).trace.re
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r M ↦ by
            simp [Matrix.trace_smul, Complex.real_smul] }
      have hintX : Integrable (clampedGUE D) μ :=
        (integrable_const (1 : ℝ)).mono' (continuous_clampedGUE hD).aestronglyMeasurable
          (ae_of_all _ fun w ↦ clampedGUE_opNorm_le_one D w)
      change (∫ w, L (clampedGUE D w) ∂μ) = 0
      rw [L.integral_comp_comm hintX, integral_clampedGUE_eq_zero hD, map_zero]
    simp_rw [hzero, integral_zero]
  rw [h1, h2, h3]; ring

/-- Cross-quartic Haar averaging bound: for fixed Hermitian `A` (`‖A‖ ≤ 1`, `2 ≤ D`),
`E_U[Re Tr(A (U B Uᴴ) A (U B Uᴴ))] ≤ ((Tr B)² Tr(A²) + Tr(B²) (Tr A)²) / (D² - 1)`. -/
private theorem haar_integral_trace_abab_le {D : ℕ} (hD2 : 2 ≤ D)
    {A B : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∫ U : Matrix.unitaryGroup (Fin D) ℂ,
      (A * (U.1 * B * U.1ᴴ) * A * (U.1 * B * U.1ᴴ)).trace.re ∂unitaryHaar D) ≤
    ((B.trace.re) ^ 2 * (A * A).trace.re + (B * B).trace.re * (A.trace.re) ^ 2) /
      ((D : ℝ) ^ 2 - 1) := by
  have hexpU : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      (A * (U.1 * B * U.1ᴴ) * A * (U.1 * B * U.1ᴴ)).trace =
      ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (A e a * A b c) * ((U.1 * B * U.1ᴴ) a b * (U.1 * B * U.1ᴴ) c e) := fun U ↦ by
    generalize U.1 * B * U.1ᴴ = M
    have hL : (A * M * A * M).trace =
        ∑ e : Fin D, ∑ c : Fin D, ∑ b : Fin D, ∑ a : Fin D,
          (A e a * A b c) * (M a b * M c e) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hL]
    conv_lhs => arg 2; ext e; arg 2; ext c; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  have hintU : ∀ a b c e : Fin D, Integrable (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦
      (A e a * A b c) * ((U.1 * B * U.1ᴴ) a b * (U.1 * B * U.1ᴴ) c e)) (unitaryHaar D) :=
    fun a b c e ↦ by
      refine integrable_of_continuous_unitaryHaar <| continuous_const.mul <| ?_
      have hconj : Continuous (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ U.1 * B * U.1ᴴ) := by
        have hUh : Continuous (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ U.1ᴴ) :=
          continuous_pi fun i ↦ continuous_pi fun j ↦
            continuous_star.comp (continuous_unitary_entry j i)
        exact (continuous_subtype_val.mul continuous_const).mul hUh
      exact ((continuous_apply b).comp ((continuous_apply a).comp hconj)).mul
        ((continuous_apply e).comp ((continuous_apply c).comp hconj))
  have hre_comm : (∫ U : Matrix.unitaryGroup (Fin D) ℂ,
      (A * (U.1 * B * U.1ᴴ) * A * (U.1 * B * U.1ᴴ)).trace.re ∂unitaryHaar D) =
      (∫ U : Matrix.unitaryGroup (Fin D) ℂ,
        (A * (U.1 * B * U.1ᴴ) * A * (U.1 * B * U.1ᴴ)).trace ∂unitaryHaar D).re :=
    Complex.reCLM.integral_comp_comm (by
      simp_rw [hexpU]
      exact integrable_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun b _ ↦
        integrable_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hintU a b c e)
  rw [hre_comm]
  simp_rw [hexpU]
  rw [integral_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun b _ ↦
    integrable_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hintU a b c e]
  have hval : (∑ a : Fin D, ∫ U, ∑ b, ∑ c, ∑ e,
      (A e a * A b c) * ((U.1 * B * U.1ᴴ) a b * (U.1 * B * U.1ᴴ) c e) ∂unitaryHaar D) =
      (((D : ℂ) * B.trace ^ 2 - (B * B).trace) * (A * A).trace +
        ((D : ℂ) * (B * B).trace - B.trace ^ 2) * A.trace ^ 2) /
        ((D : ℂ) * ((D : ℂ) ^ 2 - 1)) := by
    have ha : ∀ a : Fin D, (∫ U, ∑ b, ∑ c, ∑ e,
        (A e a * A b c) * ((U.1 * B * U.1ᴴ) a b * (U.1 * B * U.1ᴴ) c e) ∂unitaryHaar D) =
        ∑ b, ∑ c, ∑ e, (A e a * A b c) *
          ((((D : ℂ) * B.trace ^ 2 - (B * B).trace) * (if a = b ∧ c = e then (1 : ℂ) else 0) +
            ((D : ℂ) * (B * B).trace - B.trace ^ 2) * (if a = e ∧ c = b then (1 : ℂ) else 0)) /
            ((D : ℂ) * ((D : ℂ) ^ 2 - 1))) := fun a ↦ by
      rw [integral_finsetSum univ fun b _ ↦ integrable_finsetSum univ fun c _ ↦
        integrable_finsetSum univ fun e _ ↦ hintU a b c e]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hintU a b c e]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_finsetSum univ fun e _ ↦ hintU a b c e]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [integral_const_mul, haar_conj_sq_entry hD2 hB a b c e]
    simp_rw [ha, ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    congr 1
    have hS1 : ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        A e a * A b c * (((D : ℂ) * B.trace ^ 2 - (B * B).trace) *
          (if a = b ∧ c = e then (1 : ℂ) else 0)) =
        ((D : ℂ) * B.trace ^ 2 - (B * B).trace) * (A * A).trace := by
      have hinner : ∀ a : Fin D, ∑ b, ∑ c, ∑ e,
          A e a * A b c * (((D : ℂ) * B.trace ^ 2 - (B * B).trace) *
            (if a = b ∧ c = e then (1 : ℂ) else 0)) =
          ((D : ℂ) * B.trace ^ 2 - (B * B).trace) * ∑ c, A c a * A a c := fun a ↦ by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun e _ ↦ by simp [Ne.symm hba]) (by simp)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c (fun e _ hec ↦ by simp [Ne.symm hec]) (by simp)]
        simp; ring
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hS2 : ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        A e a * A b c * (((D : ℂ) * (B * B).trace - B.trace ^ 2) *
          (if a = e ∧ c = b then (1 : ℂ) else 0)) =
        ((D : ℂ) * (B * B).trace - B.trace ^ 2) * A.trace ^ 2 := by
      have hinner : ∀ a : Fin D, ∑ b, ∑ c, ∑ e,
          A e a * A b c * (((D : ℂ) * (B * B).trace - B.trace ^ 2) *
            (if a = e ∧ c = b then (1 : ℂ) else 0)) =
          ((D : ℂ) * (B * B).trace - B.trace ^ 2) * (A a a * ∑ b, A b b) := fun a ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b (fun c _ hcb ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hcb])
          (by simp)]
        rw [Finset.sum_eq_single a (fun e _ hea ↦ by simp [Ne.symm hea]) (by simp)]
        simp; ring
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq, Matrix.trace, Matrix.diag_apply]
    rw [hS1, hS2]
  rw [hval]
  have hreal_tr : ∀ {M : Matrix (Fin D) (Fin D) ℂ}, M.IsHermitian →
      M.trace = ((M.trace.re : ℝ) : ℂ) ∧ (M * M).trace = (((M * M).trace.re : ℝ) : ℂ) :=
    fun {M} hM ↦
      ⟨complex_eq_ofReal_re_of_star_eq (by rw [← Matrix.trace_conjTranspose, hM.eq]),
       complex_eq_ofReal_re_of_star_eq (by
         rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq])⟩
  conv_lhs =>
    rw [(hreal_tr hA).1, (hreal_tr hA).2, (hreal_tr hB).1, (hreal_tr hB).2]
  have hre : ((((D : ℂ) * (B.trace.re : ℂ) ^ 2 - ((B * B).trace.re : ℂ)) *
      ((A * A).trace.re : ℂ) +
      ((D : ℂ) * ((B * B).trace.re : ℂ) - (B.trace.re : ℂ) ^ 2) * (A.trace.re : ℂ) ^ 2) /
      ((D : ℂ) * ((D : ℂ) ^ 2 - 1))).re =
      (((D : ℝ) * B.trace.re ^ 2 - (B * B).trace.re) * (A * A).trace.re +
        ((D : ℝ) * (B * B).trace.re - B.trace.re ^ 2) * A.trace.re ^ 2) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) := by
    have heq : (((D : ℂ) * (B.trace.re : ℂ) ^ 2 - ((B * B).trace.re : ℂ)) *
        ((A * A).trace.re : ℂ) +
        ((D : ℂ) * ((B * B).trace.re : ℂ) - (B.trace.re : ℂ) ^ 2) * (A.trace.re : ℂ) ^ 2) /
        ((D : ℂ) * ((D : ℂ) ^ 2 - 1)) =
        (((((D : ℝ) * B.trace.re ^ 2 - (B * B).trace.re) * (A * A).trace.re +
          ((D : ℝ) * (B * B).trace.re - B.trace.re ^ 2) * A.trace.re ^ 2) /
          ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  conv_lhs => rw [hre]
  have hD2_r : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hA2_nn : 0 ≤ (A * A).trace.re := by
    rw [isHermitian_trace_mul_self_eq_frobNorm_sq hA]; exact sq_nonneg _
  have hB2_nn : 0 ≤ (B * B).trace.re := by
    rw [isHermitian_trace_mul_self_eq_frobNorm_sq hB]; exact sq_nonneg _
  have hden_pos : 0 < (D : ℝ) * ((D : ℝ) ^ 2 - 1) := by nlinarith
  have hnum : ((D : ℝ) * B.trace.re ^ 2 - (B * B).trace.re) * (A * A).trace.re +
      ((D : ℝ) * (B * B).trace.re - B.trace.re ^ 2) * A.trace.re ^ 2 ≤
      (D : ℝ) * (B.trace.re ^ 2 * (A * A).trace.re + (B * B).trace.re * A.trace.re ^ 2) := by
    nlinarith [mul_nonneg hB2_nn hA2_nn, mul_nonneg (sq_nonneg B.trace.re) (sq_nonneg A.trace.re)]
  have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
  have hsimp : (D : ℝ) * (B.trace.re ^ 2 * (A * A).trace.re + (B * B).trace.re * A.trace.re ^ 2) /
      ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) =
      (B.trace.re ^ 2 * (A * A).trace.re + (B * B).trace.re * A.trace.re ^ 2) /
        ((D : ℝ) ^ 2 - 1) := by
    have hDne : (D : ℝ) ≠ 0 := by linarith
    have hD2ne : (D : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hDne, hD2ne]
  linarith

/-- Fourth moment bound for the difference of two i.i.d. clamped-GUE matrices (`128 ≤ D`):
`E[Tr((X - X')⁴)] ≤ (2.01 α + 4 α²) D`, where `α = D⁻¹ E[Tr(X²)]`. -/
theorem integral_trace_clampedGUE_sub_pow_four_le {D : ℕ} (hD128 : 128 ≤ D) :
    let μ := gaussPi (Fin D × Fin D)
    let α : ℝ := (D : ℝ)⁻¹ * ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ
    (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      ((clampedGUE D p.1 - clampedGUE D p.2) ^ 4).trace.re ∂(μ.prod μ)) ≤
      (201 / 100 * α + 4 * α ^ 2) * (D : ℝ) := by
  intro μ α
  have hD : 0 < D := by omega
  have hD2 : 2 ≤ D := by omega
  have hD128_r : (128 : ℝ) ≤ D := by exact_mod_cast hD128
  have htrX2_eq : (∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ) = α * (D : ℝ) := by
    dsimp only [α]; field_simp [show (D : ℝ) ≠ 0 by linarith]
  have hα_nn : 0 ≤ α := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D)) <|
    integral_nonneg fun z ↦ by
      rw [isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE_isHermitian D z)]
      exact sq_nonneg _
  have hexp : ∀ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      ((clampedGUE D p.1 - clampedGUE D p.2) ^ 4).trace.re =
      (clampedGUE D p.1 ^ 4).trace.re + (clampedGUE D p.2 ^ 4).trace.re +
      4 * ((clampedGUE D p.1 * clampedGUE D p.1) *
        (clampedGUE D p.2 * clampedGUE D p.2)).trace.re +
      2 * (clampedGUE D p.1 * clampedGUE D p.2 *
        clampedGUE D p.1 * clampedGUE D p.2).trace.re -
      4 * (clampedGUE D p.1 ^ 3 * clampedGUE D p.2).trace.re -
      4 * (clampedGUE D p.1 * clampedGUE D p.2 ^ 3).trace.re := fun p ↦ by
    let A := clampedGUE D p.1
    let B := clampedGUE D p.2
    have h4 : (A - B) ^ 4 = ((A - B) * (A - B)) * ((A - B) * (A - B)) := by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]
    have hA3 : A ^ 3 = A * A * A := by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]
    have hB3 : B ^ 3 = B * B * B := by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]
    have hA4 : A ^ 4 = A * A * A * A := by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]
    have hB4 : B ^ 4 = B * B * B * B := by
      simp [pow_succ, pow_zero, Matrix.mul_assoc]
    have hcyc1 : (A * A * B * A).trace = (A * A * A * B).trace := by
      rw [Matrix.trace_mul_cycle (A * A) B A]; simp only [Matrix.mul_assoc]
    have hcyc2 : (A * B * A * A).trace = (A * A * A * B).trace := by
      rw [Matrix.mul_assoc (A * B) A A, Matrix.trace_mul_comm (A * B) (A * A)]
      simp only [Matrix.mul_assoc]
    have hcyc3 : (B * A * A * A).trace = (A * A * A * B).trace := by
      rw [Matrix.mul_assoc B A A, Matrix.mul_assoc B (A * A) A, Matrix.trace_mul_comm B]
    have hcyc4 : (B * B * A * B).trace = (A * B * B * B).trace := by
      rw [Matrix.mul_assoc (B * B) A B, Matrix.trace_mul_comm (B * B) (A * B)]
      simp only [Matrix.mul_assoc]
    have hcyc5 : (B * A * B * B).trace = (A * B * B * B).trace := by
      rw [Matrix.mul_assoc B A B, Matrix.mul_assoc B (A * B) B, Matrix.trace_mul_comm B]
    have hcyc6 : (B * B * B * A).trace = (A * B * B * B).trace := by
      rw [Matrix.trace_mul_comm (B * B * B) A]; simp only [Matrix.mul_assoc]
    have hcyc7 : (A * B * B * A).trace = (A * A * (B * B)).trace := by
      rw [Matrix.trace_mul_cycle (A * B) B A]; simp only [Matrix.mul_assoc]
    have hcyc8 : (B * A * A * B).trace = (A * A * (B * B)).trace := by
      rw [Matrix.mul_assoc B A A, Matrix.mul_assoc B (A * A) B, Matrix.trace_mul_comm B]
      simp only [Matrix.mul_assoc]
    have hcyc9 : (B * B * A * A).trace = (A * A * (B * B)).trace := by
      rw [Matrix.mul_assoc (B * B) A A, Matrix.trace_mul_comm (B * B) (A * A)]
    have hcyc10 : (B * A * B * A).trace = (A * B * A * B).trace := by
      rw [Matrix.trace_mul_cycle (B * A) B A]; simp only [Matrix.mul_assoc]
    have htr_all : ((A - B) ^ 4).trace =
        (A ^ 4).trace + (B ^ 4).trace + 4 * ((A * A) * (B * B)).trace +
        2 * (A * B * A * B).trace - 4 * (A ^ 3 * B).trace - 4 * (A * B ^ 3).trace := by
      rw [h4, hA3, hB3, hA4, hB4]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
      simp only [Matrix.mul_assoc] at hcyc1 hcyc2 hcyc3 hcyc4 hcyc5 hcyc6 hcyc7 hcyc8 hcyc9 hcyc10
      rw [hcyc1, hcyc2, hcyc3, hcyc4, hcyc5, hcyc6, hcyc7, hcyc8, hcyc9, hcyc10]
      ring
    have := congrArg Complex.re htr_all
    simpa [Complex.add_re, Complex.sub_re, Complex.mul_re] using this
  have hI_A4 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 ^ 4).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      (((continuous_clampedGUE hD).comp continuous_fst).pow 4) fun p ↦
        opNorm_clampedGUE_pow_le_one p.1 4
  have hI_B4 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.2 ^ 4).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      (((continuous_clampedGUE hD).comp continuous_snd).pow 4) fun p ↦
        opNorm_clampedGUE_pow_le_one p.2 4
  have hI_A2B2 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      ((clampedGUE D p.1 * clampedGUE D p.1) *
        (clampedGUE D p.2 * clampedGUE D p.2)).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      ((((continuous_clampedGUE hD).comp continuous_fst).mul
        ((continuous_clampedGUE hD).comp continuous_fst)).mul
        (((continuous_clampedGUE hD).comp continuous_snd).mul
          ((continuous_clampedGUE hD).comp continuous_snd))) fun p ↦ by
      have h2 : ∀ z, ‖clampedGUE D z * clampedGUE D z‖ ≤ 1 := fun z ↦
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul (clampedGUE_opNorm_le_one D z) (clampedGUE_opNorm_le_one D z)
            (norm_nonneg _) zero_le_one).trans (by norm_num)
      exact (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul (h2 p.1) (h2 p.2) (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hI_ABAB : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 * clampedGUE D p.2 *
        clampedGUE D p.1 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      (((((continuous_clampedGUE hD).comp continuous_fst).mul
        ((continuous_clampedGUE hD).comp continuous_snd)).mul
          ((continuous_clampedGUE hD).comp continuous_fst)).mul
            ((continuous_clampedGUE hD).comp continuous_snd)) fun p ↦ by
      have h12 : ‖clampedGUE D p.1 * clampedGUE D p.2‖ ≤ 1 :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul (clampedGUE_opNorm_le_one D p.1) (clampedGUE_opNorm_le_one D p.2)
            (norm_nonneg _) zero_le_one).trans (by norm_num)
      have h121 : ‖clampedGUE D p.1 * clampedGUE D p.2 * clampedGUE D p.1‖ ≤ 1 :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul h12 (clampedGUE_opNorm_le_one D p.1) (norm_nonneg _) zero_le_one).trans
            (by norm_num)
      exact (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul h121 (clampedGUE_opNorm_le_one D p.2) (norm_nonneg _) zero_le_one).trans
          (by norm_num)
  have hI_A3B : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 ^ 3 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      ((((continuous_clampedGUE hD).comp continuous_fst).pow 3).mul
        ((continuous_clampedGUE hD).comp continuous_snd)) fun p ↦
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul (opNorm_clampedGUE_pow_le_one p.1 3) (clampedGUE_opNorm_le_one D p.2)
          (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hI_AB3 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 * clampedGUE D p.2 ^ 3).trace.re) (μ.prod μ) :=
    integrable_trace_re_of_opNorm_le_one
      (((continuous_clampedGUE hD).comp continuous_fst).mul
        (((continuous_clampedGUE hD).comp continuous_snd).pow 3)) fun p ↦
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul (clampedGUE_opNorm_le_one D p.1) (opNorm_clampedGUE_pow_le_one p.2 3)
          (norm_nonneg _) zero_le_one).trans (by norm_num)
  simp_rw [hexp]
  have h12 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 ^ 4).trace.re + (clampedGUE D p.2 ^ 4).trace.re) (μ.prod μ) :=
    hI_A4.add hI_B4
  have h123 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 ^ 4).trace.re + (clampedGUE D p.2 ^ 4).trace.re +
      4 * ((clampedGUE D p.1 * clampedGUE D p.1) *
        (clampedGUE D p.2 * clampedGUE D p.2)).trace.re) (μ.prod μ) :=
    h12.add (hI_A2B2.const_mul 4)
  have h1234 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 ^ 4).trace.re + (clampedGUE D p.2 ^ 4).trace.re +
      4 * ((clampedGUE D p.1 * clampedGUE D p.1) *
        (clampedGUE D p.2 * clampedGUE D p.2)).trace.re +
      2 * (clampedGUE D p.1 * clampedGUE D p.2 *
        clampedGUE D p.1 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    h123.add (hI_ABAB.const_mul 2)
  have h12345 : Integrable (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      (clampedGUE D p.1 ^ 4).trace.re + (clampedGUE D p.2 ^ 4).trace.re +
      4 * ((clampedGUE D p.1 * clampedGUE D p.1) *
        (clampedGUE D p.2 * clampedGUE D p.2)).trace.re +
      2 * (clampedGUE D p.1 * clampedGUE D p.2 *
        clampedGUE D p.1 * clampedGUE D p.2).trace.re -
      4 * (clampedGUE D p.1 ^ 3 * clampedGUE D p.2).trace.re) (μ.prod μ) :=
    h1234.sub (hI_A3B.const_mul 4)
  rw [integral_sub h12345 (hI_AB3.const_mul 4), integral_sub h1234 (hI_A3B.const_mul 4),
    integral_add h123 (hI_ABAB.const_mul 2), integral_add h12 (hI_A2B2.const_mul 4),
    integral_add hI_A4 hI_B4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  -- Terms 1 & 2: `Tr(X⁴) ≤ Tr(X²)`
  have hT_X4 : (∫ z, (clampedGUE D z ^ 4).trace.re ∂μ) ≤ α * (D : ℝ) := by
    rw [← htrX2_eq]
    have hle42 : ∀ z, (clampedGUE D z ^ 4).trace.re ≤
        (clampedGUE D z * clampedGUE D z).trace.re := fun z ↦ by
      have hX := clampedGUE_isHermitian D z
      have h4 : (clampedGUE D z ^ 4).trace.re = ∑ i : Fin D, hX.eigenvalues i ^ 4 := by
        rw [hX.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
      have h2 : (clampedGUE D z * clampedGUE D z).trace.re =
          ∑ i : Fin D, hX.eigenvalues i ^ 2 := by
        rw [← sq, hX.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
      rw [h4, h2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hab : |hX.eigenvalues i| ≤ 1 :=
        (isHermitian_abs_eigenvalues_le_opNorm hX i).trans (clampedGUE_opNorm_le_one D z)
      have hsq1 : hX.eigenvalues i ^ 2 ≤ 1 := by
        nlinarith only [hab, sq_abs (hX.eigenvalues i), abs_nonneg (hX.eigenvalues i)]
      nlinarith only [hsq1, sq_nonneg (hX.eigenvalues i)]
    refine integral_mono ?_ (integrable_trace_clampedGUE_sq hD) hle42
    exact hI_A4.integral_prod_left.congr (ae_of_all _ fun z ↦ by
      simp [integral_const, probReal_univ])
  have hE_A4 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.1 ^ 4).trace.re ∂(μ.prod μ)) ≤ α * (D : ℝ) := by
    rw [integral_prod _ hI_A4]; simpa [integral_const, probReal_univ] using hT_X4
  have hE_B4 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.2 ^ 4).trace.re ∂(μ.prod μ)) ≤ α * (D : ℝ) := by
    rw [integral_prod _ hI_B4]; simpa [integral_const, probReal_univ] using hT_X4
  -- Term 3: `E[Tr(X² X'²)] = α² D`
  have hE_A2B2 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      ((clampedGUE D p.1 * clampedGUE D p.1) *
        (clampedGUE D p.2 * clampedGUE D p.2)).trace.re ∂(μ.prod μ)) = α ^ 2 * (D : ℝ) := by
    rw [integral_prod _ hI_A2B2]
    have hinner : ∀ z : Fin D × Fin D → ℝ,
        (∫ w, ((clampedGUE D z * clampedGUE D z) *
          (clampedGUE D w * clampedGUE D w)).trace.re ∂μ) =
        α * (clampedGUE D z * clampedGUE D z).trace.re := fun z ↦ by
      let L : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ ((clampedGUE D z * clampedGUE D z) * M).trace.re
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r M ↦ by
            simp [Matrix.trace_smul, Complex.real_smul] }
      have hintX2 : Integrable (fun w ↦ clampedGUE D w * clampedGUE D w) μ := by
        refine (integrable_const (1 : ℝ)).mono'
          ((continuous_clampedGUE hD).mul (continuous_clampedGUE hD)).aestronglyMeasurable
          (ae_of_all _ fun w ↦ ?_)
        exact (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul (clampedGUE_opNorm_le_one D w) (clampedGUE_opNorm_le_one D w)
            (norm_nonneg _) zero_le_one).trans (by norm_num)
      have hM_eq : (∫ w, clampedGUE D w * clampedGUE D w ∂μ) =
          ((α : ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        ext a b
        let ev : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M a b
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        change ev (∫ w, clampedGUE D w * clampedGUE D w ∂μ) = _
        rw [← ev.integral_comp_comm hintX2]
        change (∫ w, (clampedGUE D w * clampedGUE D w) a b ∂μ) = _
        rw [integral_clampedGUE_sq_entry hD a b]
        by_cases hab : a = b <;> simp [hab, α, μ]
      change (∫ w, L (clampedGUE D w * clampedGUE D w) ∂μ) = _
      rw [L.integral_comp_comm hintX2, hM_eq]
      change ((clampedGUE D z * clampedGUE D z) * ((α : ℂ) • 1)).trace.re = _
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hinner, integral_const_mul, htrX2_eq]; ring
  -- Term 4: `E[Tr(X X' X X')] ≤ 2 π² α D / (D² - 1)`
  have hE_ABAB : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.1 * clampedGUE D p.2 *
        clampedGUE D p.1 * clampedGUE D p.2).trace.re ∂(μ.prod μ)) ≤
      2 * Real.pi ^ 2 * α * (D : ℝ) / ((D : ℝ) ^ 2 - 1) := by
    rw [integral_prod _ hI_ABAB]
    have hinner : ∀ z : Fin D × Fin D → ℝ,
        (∫ w, (clampedGUE D z * clampedGUE D w *
          clampedGUE D z * clampedGUE D w).trace.re ∂μ) ≤
        (Real.pi ^ 2 * (clampedGUE D z * clampedGUE D z).trace.re +
          (α * (D : ℝ)) * ((clampedGUE D z).trace.re) ^ 2) / ((D : ℝ) ^ 2 - 1) := fun z ↦ by
      let A := clampedGUE D z
      have hA : A.IsHermitian := clampedGUE_isHermitian D z
      have hop_conj : ∀ (w : Fin D × Fin D → ℝ) (U : Matrix.unitaryGroup (Fin D) ℂ),
          ‖A * (U.1 * clampedGUE D w * U.1ᴴ) * A * (U.1 * clampedGUE D w * U.1ᴴ)‖ ≤ 1 :=
        fun w U ↦ by
          have hU := opNorm_unitary_le_one U
          have hUh : ‖U.1ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU
          have hM : ‖U.1 * clampedGUE D w * U.1ᴴ‖ ≤ 1 :=
            (Matrix.l2_opNorm_mul _ _).trans <|
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
                (mul_le_mul (mul_le_mul hU (clampedGUE_opNorm_le_one D w) (norm_nonneg _)
                  zero_le_one) hUh (norm_nonneg _) (by norm_num)).trans (by norm_num)
          have hAM : ‖A * (U.1 * clampedGUE D w * U.1ᴴ)‖ ≤ 1 :=
            (Matrix.l2_opNorm_mul _ _).trans <|
              (mul_le_mul (clampedGUE_opNorm_le_one D z) hM (norm_nonneg _) zero_le_one).trans
                (by norm_num)
          have hAMA : ‖A * (U.1 * clampedGUE D w * U.1ᴴ) * A‖ ≤ 1 :=
            (Matrix.l2_opNorm_mul _ _).trans <|
              (mul_le_mul hAM (clampedGUE_opNorm_le_one D z) (norm_nonneg _) zero_le_one).trans
                (by norm_num)
          exact (Matrix.l2_opNorm_mul _ _).trans <|
            (mul_le_mul hAMA hM (norm_nonneg _) zero_le_one).trans (by norm_num)
      have havg := integral_clampedGUE_eq_haar_avg hD
        (fun M : Matrix (Fin D) (Fin D) ℂ ↦ (A * M * A * M).trace.re)
        (continuous_trace_re_of_continuous
          (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id))
        (B := D) fun w (U : Matrix.unitaryGroup (Fin D) ℂ) ↦ by
          rw [Real.norm_eq_abs]
          calc |(A * (U.1 * clampedGUE D w * U.1ᴴ) * A *
                  (U.1 * clampedGUE D w * U.1ᴴ)).trace.re|
              ≤ ‖(A * (U.1 * clampedGUE D w * U.1ᴴ) * A *
                  (U.1 * clampedGUE D w * U.1ᴴ)).trace‖ := Complex.abs_re_le_norm _
            _ ≤ ∑ i : Fin D, ‖(A * (U.1 * clampedGUE D w * U.1ᴴ) * A *
                  (U.1 * clampedGUE D w * U.1ᴴ)) i i‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
                (norm_entry_le_opNorm _ i i).trans (hop_conj w U)
            _ = D := by simp
      rw [havg]
      have hint_L : Integrable (fun w ↦ ∫ U, (A * (U.1 * clampedGUE D w * U.1ᴴ) * A *
          (U.1 * clampedGUE D w * U.1ᴴ)).trace.re ∂unitaryHaar D) μ := by
        have hU : Continuous (fun p : (Fin D × Fin D → ℝ) × Matrix.unitaryGroup (Fin D) ℂ ↦
            (p.2 : Matrix (Fin D) (Fin D) ℂ)) := continuous_subtype_val.comp continuous_snd
        have hUh : Continuous (fun p : (Fin D × Fin D → ℝ) × Matrix.unitaryGroup (Fin D) ℂ ↦
            (p.2 : Matrix (Fin D) (Fin D) ℂ)ᴴ) :=
          continuous_pi fun i ↦ continuous_pi fun j ↦
            continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hU))
        have hM : Continuous (fun p : (Fin D × Fin D → ℝ) × Matrix.unitaryGroup (Fin D) ℂ ↦
            p.2.1 * clampedGUE D p.1 * p.2.1ᴴ) :=
          (hU.mul ((continuous_clampedGUE hD).comp continuous_fst)).mul hUh
        exact (integrable_trace_re_of_opNorm_le_one
          (((continuous_const.mul hM).mul continuous_const).mul hM)
          fun ⟨w, U⟩ ↦ hop_conj w U).integral_prod_left
      have hR1 : Integrable (fun w ↦
          ((clampedGUE D w).trace.re) ^ 2 * (A * A).trace.re +
          (clampedGUE D w * clampedGUE D w).trace.re * (A.trace.re) ^ 2) μ :=
        ((integrable_trace_clampedGUE_re_sq hD).mul_const ((A * A).trace.re)).add
          ((integrable_trace_clampedGUE_sq hD).mul_const ((A.trace.re) ^ 2))
      have hR : Integrable (fun w ↦
          (((clampedGUE D w).trace.re) ^ 2 * (A * A).trace.re +
            (clampedGUE D w * clampedGUE D w).trace.re * (A.trace.re) ^ 2) /
            ((D : ℝ) ^ 2 - 1)) μ :=
        hR1.div_const ((D : ℝ) ^ 2 - 1)
      have hmono := integral_mono hint_L hR
        fun w ↦ haar_integral_trace_abab_le hD2 hA (clampedGUE_isHermitian D w)
      rw [integral_div,
        integral_add ((integrable_trace_clampedGUE_re_sq hD).mul_const ((A * A).trace.re))
          ((integrable_trace_clampedGUE_sq hD).mul_const ((A.trace.re) ^ 2)),
        integral_mul_const, integral_mul_const, htrX2_eq] at hmono
      have hvar := integral_trace_clampedGUE_sq_le hD
      have hA2_nn : 0 ≤ (A * A).trace.re := by
        rw [isHermitian_trace_mul_self_eq_frobNorm_sq hA]; exact sq_nonneg _
      have hden : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith only [hD128_r]
      refine hmono.trans (div_le_div_of_nonneg_right ?_ hden.le)
      have hmul_var := mul_le_mul_of_nonneg_right hvar hA2_nn
      linarith only [hmul_var]
    have hR2_add : Integrable (fun z ↦
        Real.pi ^ 2 * (clampedGUE D z * clampedGUE D z).trace.re +
        (α * (D : ℝ)) * ((clampedGUE D z).trace.re) ^ 2) μ :=
      ((integrable_trace_clampedGUE_sq hD).const_mul (Real.pi ^ 2)).add
        ((integrable_trace_clampedGUE_re_sq hD).const_mul (α * (D : ℝ)))
    have hR2 : Integrable (fun z ↦
        (Real.pi ^ 2 * (clampedGUE D z * clampedGUE D z).trace.re +
          (α * (D : ℝ)) * ((clampedGUE D z).trace.re) ^ 2) / ((D : ℝ) ^ 2 - 1)) μ :=
      hR2_add.div_const ((D : ℝ) ^ 2 - 1)
    have hmono := integral_mono hI_ABAB.integral_prod_left hR2 hinner
    rw [integral_div,
      integral_add ((integrable_trace_clampedGUE_sq hD).const_mul (Real.pi ^ 2))
        ((integrable_trace_clampedGUE_re_sq hD).const_mul (α * (D : ℝ))),
      integral_const_mul, integral_const_mul, htrX2_eq] at hmono
    have hvar := integral_trace_clampedGUE_sq_le hD
    have hden : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith only [hD128_r]
    refine hmono.trans (div_le_div_of_nonneg_right ?_ hden.le)
    have hαD_nn : 0 ≤ α * (D : ℝ) := by positivity
    have hmul_var := mul_le_mul_of_nonneg_left hvar hαD_nn
    linarith only [hmul_var]
  -- Odd terms vanish: `E[Tr(X³ X')] = 0` and `E[Tr(X X'³)] = 0`
  have hE_A3B : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.1 ^ 3 * clampedGUE D p.2).trace.re ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ hI_A3B]
    have h0 : ∀ z : Fin D × Fin D → ℝ,
        (∫ w, (clampedGUE D z ^ 3 * clampedGUE D w).trace.re ∂μ) = 0 := fun z ↦ by
      let L : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (clampedGUE D z ^ 3 * M).trace.re
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r M ↦ by
            simp [Matrix.trace_smul, Complex.real_smul] }
      have hintX : Integrable (clampedGUE D) μ :=
        (integrable_const (1 : ℝ)).mono' (continuous_clampedGUE hD).aestronglyMeasurable
          (ae_of_all _ fun w ↦ clampedGUE_opNorm_le_one D w)
      change (∫ w, L (clampedGUE D w) ∂μ) = 0
      rw [L.integral_comp_comm hintX, integral_clampedGUE_eq_zero hD, map_zero]
    simp_rw [h0, integral_zero]
  have hE_AB3 : (∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      (clampedGUE D p.1 * clampedGUE D p.2 ^ 3).trace.re ∂(μ.prod μ)) = 0 := by
    rw [integral_prod _ hI_AB3]
    have h0 : ∀ z : Fin D × Fin D → ℝ,
        (∫ w, (clampedGUE D z * clampedGUE D w ^ 3).trace.re ∂μ) = 0 := fun z ↦ by
      let L : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (clampedGUE D z * M).trace.re
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r M ↦ by
            simp [Matrix.trace_smul, Complex.real_smul] }
      have hintX3 : Integrable (fun w ↦ clampedGUE D w ^ 3) μ :=
        (integrable_const (1 : ℝ)).mono'
          ((continuous_clampedGUE hD).pow 3).aestronglyMeasurable
          (ae_of_all _ fun w ↦ opNorm_clampedGUE_pow_le_one w 3)
      change (∫ w, L (clampedGUE D w ^ 3) ∂μ) = 0
      rw [L.integral_comp_comm hintX3, integral_clampedGUE_cube_eq_zero hD, map_zero]
    simp_rw [h0, integral_zero]
  rw [hE_A2B2, hE_A3B, hE_AB3]
  have hpi_le : Real.pi ^ 2 < 10 := by
    have hpi := Real.pi_lt_d2; nlinarith only [hpi, Real.pi_pos]
  have hsmall : 2 * (2 * Real.pi ^ 2 * α * (D : ℝ) / ((D : ℝ) ^ 2 - 1)) ≤
      (1 / 100 : ℝ) * α * (D : ℝ) := by
    rw [show 2 * (2 * Real.pi ^ 2 * α * (D : ℝ) / ((D : ℝ) ^ 2 - 1)) =
      (4 * Real.pi ^ 2 / ((D : ℝ) ^ 2 - 1)) * (α * (D : ℝ)) by ring,
      show (1 / 100 : ℝ) * α * (D : ℝ) = (1 / 100 : ℝ) * (α * (D : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by nlinarith only [hD128_r])]
    nlinarith only [hpi_le, hD128_r]
  linarith only [hE_A4, hE_B4, hE_ABAB, hsmall]

/-- Expected trace-norm lower bound for the difference of two i.i.d. clamped-GUE matrices
(`128 ≤ din * dout`): `0.994 √α D ≤ E[‖reindexMat (X - X')‖₁]`, where `α = D⁻¹ E[Tr(X²)]`. -/
theorem integral_traceNorm_clampedGUE_sub_ge {din dout : ℕ}
    (hdin : 1 ≤ din) (hdout : 1 ≤ dout) (hD128 : 128 ≤ din * dout) :
    let D := din * dout
    let μ := gaussPi (Fin D × Fin D)
    let α : ℝ := (D : ℝ)⁻¹ * ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ
    (994 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) ≤
      ∫ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
        (reindexMat (din := din) (dout := dout)
          (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm ∂(μ.prod μ) := by
  intro D μ α
  have hD : 0 < D := by omega
  have hD128_r : (128 : ℝ) ≤ D := by exact_mod_cast hD128
  have hα_ge : (499 / 1000 : ℝ) ≤ α := by
    have hge := integral_trace_clampedGUE_sq_ge hD
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (Nat.cast_nonneg D))
    have hsimp : (D : ℝ)⁻¹ * ((D : ℝ) / 2 - (4 * (D : ℝ))⁻¹) =
        1 / 2 - 1 / (4 * (D : ℝ) ^ 2) := by
      field_simp [show (D : ℝ) ≠ 0 by linarith]
    rw [hsimp] at hmul
    have h1 : 1 / (4 * (D : ℝ) ^ 2) ≤ (1 / 1000 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hα_le : α ≤ 1 := by
    have hle : (∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ) ≤ D := by
      calc (∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ)
          ≤ ∫ _z, (D : ℝ) ∂μ :=
            integral_mono (integrable_trace_clampedGUE_sq hD) (integrable_const _)
              fun z ↦ trace_clampedGUE_sq_le z
        _ = D := by rw [integral_const, probReal_univ, one_smul]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg D))
    rwa [inv_mul_cancel₀ (by linarith)] at hmul
  have htrX2_eq : (∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ) = α * (D : ℝ) := by
    dsimp only [α]; field_simp [show (D : ℝ) ≠ 0 by linarith]
  let u : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) → ℝ := fun p ↦
    (reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2)).traceNorm
  let v : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) → ℝ := fun p ↦
    ((clampedGUE D p.1 - clampedGUE D p.2) * (clampedGUE D p.1 - clampedGUE D p.2)).trace.re
  let w : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) → ℝ := fun p ↦
    ((clampedGUE D p.1 - clampedGUE D p.2) ^ 4).trace.re
  have hX_cont_p : Continuous (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
      clampedGUE D p.1 - clampedGUE D p.2) :=
    ((continuous_clampedGUE hD).comp continuous_fst).sub
      ((continuous_clampedGUE hD).comp continuous_snd)
  have hX_op2 : ∀ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      ‖clampedGUE D p.1 - clampedGUE D p.2‖ ≤ 2 := fun p ↦
    (norm_sub_le _ _).trans
      (by linarith [clampedGUE_opNorm_le_one D p.1, clampedGUE_opNorm_le_one D p.2])
  have hfrob_sub_le : ∀ p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ),
      frobNorm (clampedGUE D p.1 - clampedGUE D p.2) ≤ 2 * Real.sqrt D := fun p ↦ by
    have h := frobNorm_le_sqrt_card_mul_opNorm (clampedGUE D p.1 - clampedGUE D p.2)
    rw [Fintype.card_fin] at h
    nlinarith [hX_op2 p, Real.sqrt_nonneg (D : ℝ)]
  have hu_cont : Continuous u := by
    rw [Metric.continuous_iff]
    intro p δ hδ
    have hlip_u : ∀ p₁ p₂, |u p₁ - u p₂| ≤
        Real.sqrt D * frobNorm (clampedGUE D p₁.1 - clampedGUE D p₂.1) +
        Real.sqrt D * frobNorm (clampedGUE D p₁.2 - clampedGUE D p₂.2) := fun p₁ p₂ ↦ by
      have hrev : |u p₁ - u p₂| ≤
          (reindexMat (din := din) (dout := dout) (clampedGUE D p₁.1 - clampedGUE D p₁.2) -
            reindexMat (din := din) (dout := dout)
              (clampedGUE D p₂.1 - clampedGUE D p₂.2)).traceNorm := by
        let M₁ := reindexMat (din := din) (dout := dout) (clampedGUE D p₁.1 - clampedGUE D p₁.2)
        let M₂ := reindexMat (din := din) (dout := dout) (clampedGUE D p₂.1 - clampedGUE D p₂.2)
        change |M₁.traceNorm - M₂.traceNorm| ≤ (M₁ - M₂).traceNorm
        rw [abs_le]
        constructor
        · have := Matrix.traceNorm_add_le (M₂ - M₁) M₁
          rw [sub_add_cancel, ← neg_sub M₁ M₂, Matrix.traceNorm_neg] at this; linarith
        · have := Matrix.traceNorm_add_le (M₁ - M₂) M₂
          rw [sub_add_cancel] at this; linarith
      refine hrev.trans ?_
      have hle1 := traceNorm_le_sqrt_card_mul_frobNorm
        (reindexMat (din := din) (dout := dout) (clampedGUE D p₁.1 - clampedGUE D p₁.2) -
          reindexMat (din := din) (dout := dout) (clampedGUE D p₂.1 - clampedGUE D p₂.2))
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle1
      have hfrob_eq : frobNorm (reindexMat (din := din) (dout := dout)
            (clampedGUE D p₁.1 - clampedGUE D p₁.2) -
          reindexMat (din := din) (dout := dout) (clampedGUE D p₂.1 - clampedGUE D p₂.2)) ≤
          frobNorm (clampedGUE D p₁.1 - clampedGUE D p₂.1) +
            frobNorm (clampedGUE D p₁.2 - clampedGUE D p₂.2) := by
        rw [← reindexMat_sub, frobNorm_reindexMat]
        have heq : (clampedGUE D p₁.1 - clampedGUE D p₁.2) -
            (clampedGUE D p₂.1 - clampedGUE D p₂.2) =
            (clampedGUE D p₁.1 - clampedGUE D p₂.1) + -(clampedGUE D p₁.2 - clampedGUE D p₂.2) := by
          abel
        rw [heq]
        have htri := frobNorm_add_le (clampedGUE D p₁.1 - clampedGUE D p₂.1)
          (-(clampedGUE D p₁.2 - clampedGUE D p₂.2))
        have hneg : frobNorm (-(clampedGUE D p₁.2 - clampedGUE D p₂.2)) =
            frobNorm (clampedGUE D p₁.2 - clampedGUE D p₂.2) := by
          simpa using frobNorm_smul (-1 : ℂ) (clampedGUE D p₁.2 - clampedGUE D p₂.2)
        linarith
      exact hle1.trans (by
        have hmul := mul_le_mul_of_nonneg_left hfrob_eq (Real.sqrt_nonneg (D : ℝ))
        simpa only [D, mul_add] using hmul)
    let M : ℝ := 2 * Real.sqrt (Fintype.card (Fin D × Fin D) : ℝ)
    refine ⟨δ / (M + 1), by positivity, fun q hq ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : Real.sqrt D * frobNorm (clampedGUE D q.1 - clampedGUE D p.1) ≤
        Real.sqrt (Fintype.card (Fin D × Fin D) : ℝ) * ‖q - p‖ := by
      have ha := mul_le_mul_of_nonneg_left (frobNorm_clampedGUE_sub_le hD q.1 p.1)
        (Real.sqrt_nonneg (D : ℝ))
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne',
        one_mul] at ha
      exact ha.trans ((eucNorm_le_sqrt_card_mul_norm (q.1 - p.1)).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (q - p)) (Real.sqrt_nonneg _)))
    have h2 : Real.sqrt D * frobNorm (clampedGUE D q.2 - clampedGUE D p.2) ≤
        Real.sqrt (Fintype.card (Fin D × Fin D) : ℝ) * ‖q - p‖ := by
      have ha := mul_le_mul_of_nonneg_left (frobNorm_clampedGUE_sub_le hD q.2 p.2)
        (Real.sqrt_nonneg (D : ℝ))
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne',
        one_mul] at ha
      exact ha.trans ((eucNorm_le_sqrt_card_mul_norm (q.2 - p.2)).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le (q - p)) (Real.sqrt_nonneg _)))
    have hdist : ‖q - p‖ < δ / (M + 1) := by rwa [dist_eq_norm] at hq
    have hM : 0 ≤ M := by positivity
    calc |u q - u p| ≤ M * ‖q - p‖ := by dsimp only [M]; linarith [hlip_u q p]
      _ ≤ (M + 1) * ‖q - p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (δ / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = δ := mul_div_cancel₀ δ (by linarith)
  have hu_int : Integrable u (μ.prod μ) := by
    refine (integrable_const (2 * (D : ℝ))).mono' hu_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.traceNorm_nonneg _)]
    have h1 := traceNorm_le_sqrt_card_mul_frobNorm
      (reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, frobNorm_reindexMat] at h1
    calc u p ≤ Real.sqrt D * (2 * Real.sqrt D) :=
          h1.trans (mul_le_mul_of_nonneg_left (hfrob_sub_le p) (Real.sqrt_nonneg _))
      _ = 2 * (Real.sqrt D * Real.sqrt D) := by ring
      _ = 2 * (D : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg D)]
  have hv_int : Integrable v (μ.prod μ) := by
    refine (integrable_const (4 * (D : ℝ))).mono'
      (continuous_trace_re_of_continuous (hX_cont_p.mul hX_cont_p)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hH := (clampedGUE_isHermitian D p.1).sub (clampedGUE_isHermitian D p.2)
    have hv_eq : v p = frobNorm (clampedGUE D p.1 - clampedGUE D p.2) ^ 2 :=
      isHermitian_trace_mul_self_eq_frobNorm_sq hH
    rw [hv_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) (hfrob_sub_le p) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)] at hsq; linarith
  have hw_int : Integrable w (μ.prod μ) := by
    refine (integrable_const (16 * (D : ℝ))).mono'
      (continuous_trace_re_of_continuous (hX_cont_p.pow 4)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hH := (clampedGUE_isHermitian D p.1).sub (clampedGUE_isHermitian D p.2)
    have htr4 : w p = ∑ i : Fin D, hH.eigenvalues i ^ 4 := by
      dsimp only [w]; rw [hH.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
    have hnn : 0 ≤ w p := by rw [htr4]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, htr4]
    calc ∑ i : Fin D, hH.eigenvalues i ^ 4
        ≤ ∑ _i : Fin D, (16 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hab : |hH.eigenvalues i| ≤ 2 :=
            (isHermitian_abs_eigenvalues_le_opNorm hH i).trans (hX_op2 p)
          have h2 : hH.eigenvalues i ^ 2 ≤ 4 := by
            nlinarith [sq_abs (hH.eigenvalues i), abs_nonneg (hH.eigenvalues i)]
          nlinarith [sq_nonneg (hH.eigenvalues i)]
      _ = 16 * (D : ℝ) := by simp [mul_comm]
  have hpt : ∀ p, v p ^ 3 ≤ u p ^ 2 * w p := fun p ↦ by
    have hH := reindexMat_isHermitian (din := din) (dout := dout)
      ((clampedGUE_isHermitian D p.1).sub (clampedGUE_isHermitian D p.2))
    have h := trace_sq_cube_le_traceNorm_sq_mul_trace_pow_four hH
    have h2 : (reindexMat (din := din) (dout := dout) (clampedGUE D p.1 - clampedGUE D p.2) *
        reindexMat (din := din) (dout := dout)
          (clampedGUE D p.1 - clampedGUE D p.2)).trace.re = v p := by
      rw [← reindexMat_mul, reindexMat_trace]
    have h4 : (reindexMat (din := din) (dout := dout)
        (clampedGUE D p.1 - clampedGUE D p.2) ^ 4).trace.re = w p := by
      dsimp only [w]
      have hpow : ∀ (M : Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ),
          reindexMat (din := din) (dout := dout) M ^ 4 =
            reindexMat (din := din) (dout := dout) (M ^ 4) := fun M ↦ by
        simp [pow_succ, pow_zero, reindexMat_mul]
      rw [hpow, reindexMat_trace]
    rwa [h2, h4] at h
  have hhold := integral_cube_le_integral_sq_mul_integral
    (fun _ ↦ Matrix.traceNorm_nonneg _)
    (fun p ↦ by
      have hH := (clampedGUE_isHermitian D p.1).sub (clampedGUE_isHermitian D p.2)
      dsimp only [v]; rw [isHermitian_trace_mul_self_eq_frobNorm_sq hH]; exact sq_nonneg _)
    (fun p ↦ by
      have hH := (clampedGUE_isHermitian D p.1).sub (clampedGUE_isHermitian D p.2)
      dsimp only [w]; rw [hH.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ by
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        positivity)
    hu_int hv_int hw_int hpt
  have hEv : (∫ p, v p ∂(μ.prod μ)) = 2 * α * (D : ℝ) := by
    have h := integral_trace_clampedGUE_sub_sq hD
    dsimp only at h
    change (∫ p, v p ∂(μ.prod μ)) = 2 * ∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂μ at h
    rw [htrX2_eq] at h
    linarith
  have hEw : (∫ p, w p ∂(μ.prod μ)) ≤ (201 / 100 * α + 4 * α ^ 2) * (D : ℝ) :=
    integral_trace_clampedGUE_sub_pow_four_le hD128
  rw [hEv] at hhold
  have hEu_nn : 0 ≤ ∫ p, u p ∂(μ.prod μ) := integral_nonneg fun _ ↦ Matrix.traceNorm_nonneg _
  have hsq_bound : ((994 / 1000 : ℝ) * Real.sqrt α * (D : ℝ)) ^ 2 ≤
      (∫ p, u p ∂(μ.prod μ)) ^ 2 := by
    have hnum : (994 / 1000 : ℝ) ^ 2 * (201 / 100 + 4 * α) ≤ 8 * α := by
      nlinarith only [hα_ge, hα_le]
    have hEw_pos : 0 < (201 / 100 * α + 4 * α ^ 2) * (D : ℝ) := by
      nlinarith only [hα_ge, hD128_r]
    have hprod : (2 * α * (D : ℝ)) ^ 3 ≤
        (∫ p, u p ∂(μ.prod μ)) ^ 2 * ((201 / 100 * α + 4 * α ^ 2) * (D : ℝ)) :=
      hhold.trans (mul_le_mul_of_nonneg_left hEw (sq_nonneg _))
    have hLHS : ((994 / 1000 : ℝ) * Real.sqrt α * (D : ℝ)) ^ 2 *
        ((201 / 100 * α + 4 * α ^ 2) * (D : ℝ)) ≤ (2 * α * (D : ℝ)) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hα_ge])]
      have : (994 / 1000 : ℝ) ^ 2 * α * (D : ℝ) ^ 2 *
          ((201 / 100 * α + 4 * α ^ 2) * (D : ℝ)) =
          ((994 / 1000 : ℝ) ^ 2 * (201 / 100 + 4 * α)) * (α ^ 2 * (D : ℝ) ^ 3) := by ring
      rw [this]
      have hR : (2 * α * (D : ℝ)) ^ 3 = (8 * α) * (α ^ 2 * (D : ℝ) ^ 3) := by ring
      rw [hR]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    exact le_of_mul_le_mul_right (hLHS.trans hprod) hEw_pos
  have hL_nn : 0 ≤ (994 / 1000 : ℝ) * Real.sqrt α * (D : ℝ) := by positivity
  nlinarith only [hsq_bound, hL_nn, hEu_nn]

end DifferenceMoments

end Papers.arxiv_2301_12925
