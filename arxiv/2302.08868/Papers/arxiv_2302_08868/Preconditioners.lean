module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08868.MovingWindow
public import Papers.arxiv_2302_08868.SpectralBridges
public import Papers.arxiv_2302_08868.WindowSpectrum
public import Papers.arxiv_2302_08868.WindowWitnesses

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Preconditioning Based on the Properties of the Window

Formalization of the simplest and optimal preconditioners in Section 5 (*Preconditioning Based on
the Properties of the Window*) of Alexander Stotsky, *Richardson Approach or Direct Methods? What to
Apply in the Ill-Conditioned Least Squares Problem* (`arXiv:2302.08868`), together with sharp
boundary-equality analysis and regularization for the simplest preconditioner:

1. **Simplest preconditioner (`simplestPrecondParam`) and regularized variant
   (`regSimplestPrecondParam`)**: for `A` symmetric positive definite on a nonempty finite index
   set, `α_simp = 2 / A.linftyOpNorm` yields `ρ(I - α_simp A) ≤ 1`, with strict contraction
   `ρ(I - α_simp A) < 1` if and only if `λ_max(A) < A.linftyOpNorm`, whereas adding any `ε > 0` to
   the denominator (`2 / (A.linftyOpNorm + ε)`) restores strict contraction unconditionally.
2. **Optimal preconditioner (`optimalPrecondParam`)**: `α_* = 2 / (λ_min(A) + λ_max(A))` maps the
   spectrum of `A` into `[-(κ₂ - 1)/(κ₂ + 1), (κ₂ - 1)/(κ₂ + 1)]`, attains
   `ρ(I - α_* A) = (λ_max - λ_min)/(λ_max + λ_min) = (κ₂ - 1)/(κ₂ + 1) < 1`, minimizes
   `ρ(I - α A)` over all `α ∈ ℝ`, and is invariant along the moving window `k ≥ w`.

See `Papers/arxiv_2302_08868/PowerIteration.lean` for normalized power iteration, stopping
criterion, shifted minimal eigenvalue estimation, and underestimation instability, and
`Papers/arxiv_2302_08868/SuboptimalPreconditioner.lean` for the suboptimal preconditioner and
spectral-radius branch comparisons.
-/

public section

open Filter
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2302_08868

/-! ### Private Arithmetic Helpers -/

section PrivateHelpers

private lemma one_sub_two_div_add_mul_left {x y : ℝ} (hxy : x + y ≠ 0) :
    1 - (2 / (x + y)) * x = (y - x) / (y + x) := by
  have hyx : y + x ≠ 0 := by rwa [add_comm]
  field_simp
  ring

private lemma one_sub_two_div_add_mul_right {x y : ℝ} (hxy : x + y ≠ 0) :
    1 - (2 / (x + y)) * y = -((y - x) / (y + x)) := by
  have hyx : y + x ≠ 0 := by rwa [add_comm]
  field_simp
  ring

end PrivateHelpers

/-! ### 1. Simplest Preconditioner and Boundary Equality Analysis -/

section SimplestPreconditioner

/-- Simplest preconditioner step size `α_simp = 2 / A.linftyOpNorm` for Richardson iteration. -/
noncomputable def simplestPrecondParam {I : Type*} [Fintype I] (A : Matrix I I ℝ) : ℝ :=
  2 / A.linftyOpNorm

/-- Definitional unfolding of `simplestPrecondParam`. -/
theorem simplestPrecondParam_def {I : Type*} [Fintype I] (A : Matrix I I ℝ) :
    simplestPrecondParam A = 2 / A.linftyOpNorm := by
  unfold simplestPrecondParam; rfl

/-- For the zero matrix, `simplestPrecondParam 0 = 0` by real division totalization. -/
@[simp, grind =]
theorem simplestPrecondParam_zero {I : Type*} [Fintype I] :
    simplestPrecondParam (0 : Matrix I I ℝ) = 0 := by
  rw [simplestPrecondParam_def, linftyOpNorm_zero, div_zero]

/-- For the identity matrix on a nonempty finite index set, `simplestPrecondParam 1 = 2`. -/
@[simp, grind =]
theorem simplestPrecondParam_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    simplestPrecondParam (1 : Matrix I I ℝ) = 2 := by
  rw [simplestPrecondParam_def, linftyOpNorm_one, div_one]

/-- Regularized simplest preconditioner step size `α_reg = 2 / (A.linftyOpNorm + ε)`. -/
noncomputable def regSimplestPrecondParam {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (ε : ℝ) : ℝ :=
  2 / (A.linftyOpNorm + ε)

/-- Definitional unfolding of `regSimplestPrecondParam`. -/
theorem regSimplestPrecondParam_def {I : Type*} [Fintype I] (A : Matrix I I ℝ) (ε : ℝ) :
    regSimplestPrecondParam A ε = 2 / (A.linftyOpNorm + ε) := by
  unfold regSimplestPrecondParam; rfl

/-- At `ε = 0`, `regSimplestPrecondParam A 0` reduces to `simplestPrecondParam A`. -/
@[simp, grind =]
theorem regSimplestPrecondParam_zero_eps {I : Type*} [Fintype I] (A : Matrix I I ℝ) :
    regSimplestPrecondParam A 0 = simplestPrecondParam A := by
  rw [regSimplestPrecondParam_def, add_zero, simplestPrecondParam_def]

/-- For the zero matrix, `regSimplestPrecondParam 0 ε = 2 / ε`. -/
@[simp, grind =]
theorem regSimplestPrecondParam_zero_mat {I : Type*} [Fintype I] (ε : ℝ) :
    regSimplestPrecondParam (0 : Matrix I I ℝ) ε = 2 / ε := by
  rw [regSimplestPrecondParam_def, linftyOpNorm_zero, zero_add]

/-- For any symmetric positive definite matrix `A` on a nonempty finite index set, the simplest
preconditioner `α_simp = 2 / A.linftyOpNorm` satisfies `Matrix.IsHermitian.spectralRadius ≤ 1`,
real and complex `spectralRadius ≤ 1`, and Euclidean operator norm `≤ 1`. -/
theorem spectralRadius_simplestPrecond_le_one {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (simplestPrecondParam A)))).spectralRadius ≤ 1 ∧
      spectralRadius ℝ (1 - simplestPrecondParam A • A) ≤ 1 ∧
      spectralRadius ℂ ((1 - simplestPrecondParam A • A).map Complex.ofReal) ≤ 1 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I) (1 - simplestPrecondParam A • A)‖ ≤ 1 := by
  have hSymm : (1 - simplestPrecondParam A • A).IsSymm :=
    Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul (simplestPrecondParam A))
  have hM_pos : 0 < A.linftyOpNorm := PosDef.linftyOpNorm_pos hA
  have hα_pos : 0 < simplestPrecondParam A := by
    rw [simplestPrecondParam_def]
    positivity
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hmin_le : hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hmax_le : hA.isHermitian.isSymm.maxEigenvalue ≤ A.linftyOpNorm :=
    IsSymm.maxEigenvalue_le_linftyOpNorm hA.isHermitian.isSymm
  have hα_max : simplestPrecondParam A * hA.isHermitian.isSymm.maxEigenvalue ≤ 2 := by
    rw [simplestPrecondParam_def, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    linarith
  have hα_min : simplestPrecondParam A * hA.isHermitian.isSymm.minEigenvalue ≤ 2 := by
    nlinarith
  have hsymm_le : (Matrix.isHermitian_iff_isSymm.mpr hSymm).spectralRadius ≤ 1 := by
    rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm (simplestPrecondParam A)]
    refine max_le (abs_le.mpr ⟨by linarith, by nlinarith⟩)
      (abs_le.mpr ⟨by linarith, by nlinarith⟩)
  have hreal : spectralRadius ℝ (1 - simplestPrecondParam A • A) ≤ 1 := by
    rw [spectralRadius_real_of_isSymm hSymm]
    exact ENNReal.ofReal_le_one.mpr hsymm_le
  have hcomplex : spectralRadius ℂ ((1 - simplestPrecondParam A • A).map Complex.ofReal) ≤ 1 := by
    rw [spectralRadius_complex_of_isSymm hSymm]
    exact ENNReal.ofReal_le_one.mpr hsymm_le
  have hl2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := I) (1 - simplestPrecondParam A • A)‖ ≤ 1 := by
    rw [IsSymm.toEuclideanCLM_norm_eq_spectralRadius hSymm]
    exact hsymm_le
  exact ⟨hsymm_le, hreal, hcomplex, hl2⟩

/-- Sharp characterization of strict contraction for the simplest preconditioner:
`ρ(I - (2 / ‖A‖_∞) A) < 1` if and only if `λ_max(A) < ‖A‖_∞`. -/
theorem spectralRadius_simplestPrecond_lt_one_iff {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (simplestPrecondParam A)))).spectralRadius < 1 ↔
      hA.isHermitian.isSymm.maxEigenvalue < A.linftyOpNorm := by
  have hM_pos : 0 < A.linftyOpNorm := PosDef.linftyOpNorm_pos hA
  have hα_pos : 0 < simplestPrecondParam A := by
    rw [simplestPrecondParam_def]
    positivity
  rw [IsSymm.spectralRadius_one_sub_smul_lt_one_iff hA hα_pos,
    simplestPrecondParam_def, div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
  constructor <;> intro h <;> linarith

/-- Regularized simplest preconditioner `α_reg = 2 / (‖A‖_∞ + ε)` achieves strict contraction
`ρ(I - α_reg A) < 1` for every SPD matrix `A` and every `ε > 0`. -/
theorem spectralRadius_regSimplestPrecond_lt_one {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (regSimplestPrecondParam A ε)))).spectralRadius < 1 := by
  have hM_pos : 0 < A.linftyOpNorm := PosDef.linftyOpNorm_pos hA
  have hden_pos : 0 < A.linftyOpNorm + ε := by linarith
  have hα_pos : 0 < regSimplestPrecondParam A ε := by
    rw [regSimplestPrecondParam_def]
    positivity
  rw [IsSymm.spectralRadius_one_sub_smul_lt_one_iff hA hα_pos,
    regSimplestPrecondParam_def, div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
  linarith [IsSymm.maxEigenvalue_le_linftyOpNorm hA.isHermitian.isSymm]

/-- **Boundary equality counterexample (non-scalar `2 × 2` SPD matrix)**: for
`A = Matrix.of ![![2, 1], ![1, 2]]` (eigenvalues `1` and `3`, maximum row-sum norm `3`), `A` is
positive definite, yet `α_simp = 2 / 3` produces `spectralRadius = 1` and fails both real and
complex strict spectral-radius contraction `< 1`. -/
theorem simplestPrecond_boundary_counterexample_spd :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    ∃ hA : A.PosDef,
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (simplestPrecondParam A)))).spectralRadius = 1 ∧
      ¬ (spectralRadius ℝ (1 - simplestPrecondParam A • A) < 1) ∧
      ¬ (spectralRadius ℂ ((1 - simplestPrecondParam A • A).map Complex.ofReal) < 1) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have htr : A.trace = 4 := by
    simp [A, Matrix.trace_fin_two]
    norm_num
  have hdet : A.det = 3 := by
    simp [A, Matrix.det_fin_two]
    norm_num
  have hA : A.PosDef := (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; norm_num)
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 3 := by
    have heq := Matrix.maxEigenvalue_fin_two_of_isSymm hSymm
    have h4 : Real.sqrt (4 ^ 2 - 4 * 3) = 2 := by
      rw [show (4 : ℝ) ^ 2 - 4 * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hmax' : (Matrix.isHermitian_iff_isSymm.mpr hSymm).maxEigenvalue = (4 + 2) / 2 := by
      simpa only [htr, hdet, h4] using heq
    rw [isSymm_maxEigenvalue_eq hA.isHermitian]
    linarith
  have hM : A.linftyOpNorm = 3 := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |A i j| = 3 := by
      intro i
      fin_cases i <;> simp [A] <;> norm_num
    rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ hrow i, Finset.sup'_const]
  have hF : (1 - simplestPrecondParam A • A).IsSymm :=
    Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul (simplestPrecondParam A))
  have hnot : ¬ (Matrix.isHermitian_iff_isSymm.mpr hF).spectralRadius < 1 := by
    rw [spectralRadius_simplestPrecond_lt_one_iff hA, hmax, hM]
    exact lt_irrefl 3
  have hle : (Matrix.isHermitian_iff_isSymm.mpr hF).spectralRadius ≤ 1 :=
    (spectralRadius_simplestPrecond_le_one hA).1
  have heq1 : (Matrix.isHermitian_iff_isSymm.mpr hF).spectralRadius = 1 :=
    le_antisymm hle (not_lt.mp hnot)
  refine ⟨hA, heq1, ?_, ?_⟩
  · rw [spectralRadius_real_of_isSymm hF, heq1, ENNReal.ofReal_one]
    exact lt_irrefl 1
  · rw [spectralRadius_complex_of_isSymm hF, heq1, ENNReal.ofReal_one]
    exact lt_irrefl 1

/-- **Boundary equality counterexample (harmonic moving-window SPD matrix)**: for
`A = windowInfoMatrix 0 (fun _ ↦ Real.pi / 2) 2 3`, `A` equals `1`, so `A` is positive definite
with `A.linftyOpNorm = 1`, `spectralRadius = 1`, and strict contraction `< 1` fails over both `ℝ`
and `ℂ`. -/
theorem simplestPrecond_boundary_counterexample_harmonic :
    let A : Matrix (Fin 2) (Fin 2) ℝ := windowInfoMatrix 0 (fun _ ↦ Real.pi / 2) 2 3
    ∃ hA : A.PosDef,
      A.linftyOpNorm = 1 ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (simplestPrecondParam A)))).spectralRadius = 1 ∧
      ¬ (spectralRadius ℝ (1 - simplestPrecondParam A • A) < 1) ∧
      ¬ (spectralRadius ℂ ((1 - simplestPrecondParam A • A).map Complex.ofReal) < 1) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := windowInfoMatrix 0 (fun _ ↦ Real.pi / 2) 2 3
  have hA_one : A = 1 := by
    have hIcc : Finset.Icc (3 + 1 - 2) 3 = ({2, 3} : Finset ℕ) := by decide
    have hc2 : Real.cos (Real.pi / 2 * ((2 : ℕ) : ℝ)) = -1 := by
      rw [show Real.pi / 2 * ((2 : ℕ) : ℝ) = Real.pi by ring, Real.cos_pi]
    have hs2 : Real.sin (Real.pi / 2 * ((2 : ℕ) : ℝ)) = 0 := by
      rw [show Real.pi / 2 * ((2 : ℕ) : ℝ) = Real.pi by ring, Real.sin_pi]
    have hc3 : Real.cos (Real.pi / 2 * ((3 : ℕ) : ℝ)) = 0 := by
      rw [show Real.pi / 2 * ((3 : ℕ) : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
      ring
    have hs3 : Real.sin (Real.pi / 2 * ((3 : ℕ) : ℝ)) = -1 := by
      rw [show Real.pi / 2 * ((3 : ℕ) : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    have hφ0 (k : ℕ) : harmonicRegressorVec 0 (fun _ ↦ Real.pi / 2) k 0 =
        Real.cos (Real.pi / 2 * (k : ℝ)) :=
      harmonicRegressorVec_two_mul 0 (fun _ ↦ Real.pi / 2) k 0
    have hφ1 (k : ℕ) : harmonicRegressorVec 0 (fun _ ↦ Real.pi / 2) k 1 =
        Real.sin (Real.pi / 2 * (k : ℝ)) :=
      harmonicRegressorVec_two_mul_add_one 0 (fun _ ↦ Real.pi / 2) k 0
    ext i j
    change windowInfoMatrix 0 (fun _ ↦ Real.pi / 2) 2 3 i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [windowInfoMatrix_apply, hIcc]
    simp only [Finset.mem_singleton, Nat.reduceEqDiff,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hφ0, hc2, hc3, Matrix.one_apply_eq]
      ring
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hφ0, hφ1, hc2, hs2, hc3, hs3]
      rw [Matrix.one_apply_ne (by decide)]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, hφ0, hφ1, hc2, hs2, hc3, hs3]
      rw [Matrix.one_apply_ne (by decide)]
      ring
    · simp only [Fin.mk_one, Fin.isValue, hφ1, hs2, hs3, Matrix.one_apply_eq]
      ring
  have hA : A.PosDef := hA_one ▸ Matrix.PosDef.one
  have hM : A.linftyOpNorm = 1 := by
    rw [hA_one, linftyOpNorm_one]
  have hF : (1 - simplestPrecondParam A • A).IsSymm :=
    Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul (simplestPrecondParam A))
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 1 := by
    have htr : A.trace = 2 := by
      rw [hA_one]
      simp
    have hdet : A.det = 1 := by
      rw [hA_one]
      simp
    have hm := Matrix.maxEigenvalue_fin_two_of_isSymm hA.isHermitian.isSymm
    rw [htr, hdet, show (2 : ℝ) ^ 2 - 4 * 1 = 0 by norm_num, Real.sqrt_zero] at hm
    rw [isSymm_maxEigenvalue_eq hA.isHermitian]
    linarith
  have heq1 : (Matrix.isHermitian_iff_isSymm.mpr hF).spectralRadius = 1 := by
    refine le_antisymm (spectralRadius_simplestPrecond_le_one hA).1 (not_lt.mp ?_)
    rw [spectralRadius_simplestPrecond_lt_one_iff hA, hmax, hM]
    exact lt_irrefl 1
  refine ⟨hA, hM, heq1, ?_, ?_⟩
  · rw [spectralRadius_real_of_isSymm hF, heq1, ENNReal.ofReal_one]
    exact lt_irrefl 1
  · rw [spectralRadius_complex_of_isSymm hF, heq1, ENNReal.ofReal_one]
    exact lt_irrefl 1

end SimplestPreconditioner

/-! ### 2. Optimal Preconditioner -/

section OptimalPreconditioner

/-- Optimal Richardson preconditioner step size `α_* = 2 / (λ_min(A) + λ_max(A))`. -/
noncomputable def optimalPrecondParam {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A.IsSymm) : ℝ :=
  2 / (hA.minEigenvalue + hA.maxEigenvalue)

/-- Definitional unfolding of `optimalPrecondParam`. -/
theorem optimalPrecondParam_def {I : Type*} [Fintype I] {A : Matrix I I ℝ} (hA : A.IsSymm) :
    optimalPrecondParam hA = 2 / (hA.minEigenvalue + hA.maxEigenvalue) := by
  unfold optimalPrecondParam; rfl

/-- For the zero matrix on a nonempty finite index set, `optimalPrecondParam` evaluates to `0`. -/
@[simp, grind =]
theorem optimalPrecondParam_zero {I : Type*} [Fintype I] [Nonempty I] :
    optimalPrecondParam (Matrix.isSymm_zero : (0 : Matrix I I ℝ).IsSymm) = 0 := by
  classical
  rw [optimalPrecondParam_def,
    isSymm_minEigenvalue_eq Matrix.isHermitian_zero,
    isSymm_maxEigenvalue_eq Matrix.isHermitian_zero,
    Matrix.IsHermitian.minEigenvalue_zero, Matrix.IsHermitian.maxEigenvalue_zero,
    add_zero, div_zero]

/-- For the identity matrix on a nonempty finite index set, `optimalPrecondParam` gives `1`. -/
@[simp, grind =]
theorem optimalPrecondParam_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    optimalPrecondParam (Matrix.isSymm_one : (1 : Matrix I I ℝ).IsSymm) = 1 := by
  rw [optimalPrecondParam_def,
    isSymm_minEigenvalue_eq Matrix.isHermitian_one,
    isSymm_maxEigenvalue_eq Matrix.isHermitian_one,
    Matrix.IsHermitian.minEigenvalue_one, Matrix.IsHermitian.maxEigenvalue_one]
  norm_num

/-- Exact contraction factor of the optimal preconditioner `α_* = 2 / (λ_min + λ_max)`:
`ρ(I - α_* A) = (λ_max - λ_min) / (λ_max + λ_min) = (κ₂(A) - 1) / (κ₂(A) + 1) < 1`. -/
theorem spectralRadius_optimalPrecond_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) :
    let hSymm := Matrix.isSymm_one.sub
      (hA.isHermitian.isSymm.smul (optimalPrecondParam hA.isHermitian.isSymm))
    let lamMin := hA.isHermitian.isSymm.minEigenvalue
    let lamMax := hA.isHermitian.isSymm.maxEigenvalue
    (Matrix.isHermitian_iff_isSymm.mpr hSymm).spectralRadius =
        (lamMax - lamMin) / (lamMax + lamMin) ∧
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).spectralRadius =
        (hA.spectralCond - 1) / (hA.spectralCond + 1) ∧
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).spectralRadius < 1 := by
  dsimp only
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hle : lamMin ≤ lamMax := hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hsum_pos : 0 < lamMin + lamMax := by linarith
  have hsum_pos' : 0 < lamMax + lamMin := by linarith
  have hmin_ne : lamMin ≠ 0 := hmin_pos.ne'
  have h1 : 1 - optimalPrecondParam hA.isHermitian.isSymm * lamMin =
      (lamMax - lamMin) / (lamMax + lamMin) := by
    rw [optimalPrecondParam_def]
    exact one_sub_two_div_add_mul_left hsum_pos.ne'
  have h2 : 1 - optimalPrecondParam hA.isHermitian.isSymm * lamMax =
      -((lamMax - lamMin) / (lamMax + lamMin)) := by
    rw [optimalPrecondParam_def]
    exact one_sub_two_div_add_mul_right hsum_pos.ne'
  have hr_nn : 0 ≤ (lamMax - lamMin) / (lamMax + lamMin) :=
    div_nonneg (sub_nonneg.mpr hle) hsum_pos'.le
  have hrad : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
      (hA.isHermitian.isSymm.smul (optimalPrecondParam hA.isHermitian.isSymm)))).spectralRadius =
      (lamMax - lamMin) / (lamMax + lamMin) := by
    rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm, h1, h2, abs_neg, max_self,
      abs_of_nonneg hr_nn]
  have hcond : (lamMax - lamMin) / (lamMax + lamMin) =
      (hA.spectralCond - 1) / (hA.spectralCond + 1) := by
    rw [Matrix.PosDef.spectralCond_def]
    change (lamMax - lamMin) / (lamMax + lamMin) =
      (lamMax / lamMin - 1) / (lamMax / lamMin + 1)
    field_simp
  have hlt : (lamMax - lamMin) / (lamMax + lamMin) < 1 := by
    rw [div_lt_one hsum_pos']
    linarith
  exact ⟨hrad, hrad.trans hcond, hrad ▸ hlt⟩

/-- The optimal preconditioner maps every real eigenvalue `λ ∈ spectrum ℝ A` into the symmetric
interval `[-(λ_max - λ_min)/(λ_max + λ_min), (λ_max - λ_min)/(λ_max + λ_min)]`. -/
theorem optimalPrecond_maps_spectrum_symmetric {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {lam : ℝ} (hlam : lam ∈ spectrum ℝ A) :
    1 - optimalPrecondParam hA.isHermitian.isSymm * lam ∈
      Set.Icc
        (-((hA.isHermitian.isSymm.maxEigenvalue - hA.isHermitian.isSymm.minEigenvalue) /
          (hA.isHermitian.isSymm.maxEigenvalue + hA.isHermitian.isSymm.minEigenvalue)))
        ((hA.isHermitian.isSymm.maxEigenvalue - hA.isHermitian.isSymm.minEigenvalue) /
          (hA.isHermitian.isSymm.maxEigenvalue + hA.isHermitian.isSymm.minEigenvalue)) := by
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < lamMax := hA.maxEigenvalue_pos
  have hsum_pos : 0 < lamMin + lamMax := by linarith
  have hα_pos : 0 < optimalPrecondParam hA.isHermitian.isSymm := by
    rw [optimalPrecondParam_def]
    positivity
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨i, rfl⟩ := hlam
  have hmin_le : lamMin ≤ hA.isHermitian.eigenvalues i := by
    change hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.eigenvalues i
    rw [isSymm_minEigenvalue_eq hA.isHermitian]
    exact hA.isHermitian.minEigenvalue_le_eigenvalues i
  have hle_max : hA.isHermitian.eigenvalues i ≤ lamMax := by
    change hA.isHermitian.eigenvalues i ≤ hA.isHermitian.isSymm.maxEigenvalue
    rw [isSymm_maxEigenvalue_eq hA.isHermitian]
    exact hA.isHermitian.eigenvalues_le_maxEigenvalue i
  have h1 : 1 - optimalPrecondParam hA.isHermitian.isSymm * lamMin =
      (lamMax - lamMin) / (lamMax + lamMin) := by
    rw [optimalPrecondParam_def]
    exact one_sub_two_div_add_mul_left hsum_pos.ne'
  have h2 : 1 - optimalPrecondParam hA.isHermitian.isSymm * lamMax =
      -((lamMax - lamMin) / (lamMax + lamMin)) := by
    rw [optimalPrecondParam_def]
    exact one_sub_two_div_add_mul_right hsum_pos.ne'
  exact ⟨by nlinarith [hle_max, hα_pos], by nlinarith [hmin_le, hα_pos]⟩

/-- Global optimality of `optimalPrecondParam`: for every real step size `α : ℝ`,
`ρ(I - α_* A) ≤ ρ(I - α A)`. -/
theorem optimalPrecond_isLeast_spectralRadius {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) (α : ℝ) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (optimalPrecondParam hA.isHermitian.isSymm)))).spectralRadius ≤
      (Matrix.isHermitian_iff_isSymm.mpr
        (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul α))).spectralRadius := by
  rw [(spectralRadius_optimalPrecond_eq hA).1,
    IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm α]
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < lamMax := hA.maxEigenvalue_pos
  have hsum_pos : 0 < lamMin + lamMax := by linarith
  set r : ℝ := (lamMax - lamMin) / (lamMax + lamMin)
  have hr1 : 1 - optimalPrecondParam hA.isHermitian.isSymm * lamMin = r := by
    rw [optimalPrecondParam_def]
    exact one_sub_two_div_add_mul_left hsum_pos.ne'
  have hr2 : 1 - optimalPrecondParam hA.isHermitian.isSymm * lamMax = -r := by
    rw [optimalPrecondParam_def]
    exact one_sub_two_div_add_mul_right hsum_pos.ne'
  rcases le_or_gt α (optimalPrecondParam hA.isHermitian.isSymm) with hle | hgt
  · have hge_r : r ≤ 1 - α * lamMin := by nlinarith
    exact le_max_of_le_left (hge_r.trans (le_abs_self _))
  · have hle_neg_r : 1 - α * lamMax ≤ -r := by nlinarith
    exact le_max_of_le_right ((by linarith : r ≤ -(1 - α * lamMax)).trans (neg_le_abs _))

/-- Window-shift invariance of the optimal preconditioner: for `w ≤ k`,
`optimalPrecondParam` of the moving-window information matrix at step `k` equals its value at
step `w`. -/
theorem optimalPrecondParam_windowInfoMatrix_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    optimalPrecondParam (windowInfoMatrix_isSymm h q w k) =
      optimalPrecondParam (windowInfoMatrix_isSymm h q w w) := by
  rw [optimalPrecondParam_def, optimalPrecondParam_def,
    windowInfoMatrix_minEigenvalue_eq h q hk,
    windowInfoMatrix_maxEigenvalue_eq h q hk]

/-- Concrete moving-window witness for `optimalPrecondParam` on `harmonicWindowFourMat`
(`h = 0`, `q = π / 3`, `w = 4`, `k = 4` and `k = 5`): `λ_min = 3 / 2`, `λ_max = 5 / 2`,
`α_* = 1 / 2` at both `k = 4` and `k = 5`, `κ₂(A) = 5 / 3`, and `ρ(I - α_* A) = 1 / 4`. -/
theorem optimalPrecond_harmonicWindowFourMat_witness :
    let q : Fin 1 → ℝ := fun _ ↦ Real.pi / 3
    let A : Matrix (Fin 2) (Fin 2) ℝ := windowInfoMatrix 0 q 4 4
    ∃ hA : A.PosDef,
      A = harmonicWindowFourMat ∧
      optimalPrecondParam hA.isHermitian.isSymm = 1 / 2 ∧
      optimalPrecondParam (windowInfoMatrix_isSymm 0 q 4 5) = 1 / 2 ∧
      hA.spectralCond = 5 / 3 ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul (optimalPrecondParam hA.isHermitian.isSymm)))).spectralRadius =
        1 / 4 := by
  dsimp only
  set q : Fin 1 → ℝ := fun _ ↦ Real.pi / 3
  have heq : windowInfoMatrix 0 q 4 4 = harmonicWindowFourMat :=
    windowInfoMatrix_pi_div_three_four_eq
  have hA : (windowInfoMatrix 0 q 4 4).PosDef := heq ▸ harmonicWindowFourMat_posDef
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 3 / 2 := by
    simpa only [heq] using harmonicWindowFourMat_minEigenvalue
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 5 / 2 := by
    simpa only [heq] using harmonicWindowFourMat_maxEigenvalue
  have hopt : optimalPrecondParam hA.isHermitian.isSymm = 1 / 2 := by
    rw [optimalPrecondParam_def, hmin, hmax]
    norm_num
  have hopt5 : optimalPrecondParam (windowInfoMatrix_isSymm 0 q 4 5) = 1 / 2 := by
    rw [optimalPrecondParam_windowInfoMatrix_eq 0 q (by decide)]
    exact hopt
  have hcond : hA.spectralCond = 5 / 3 := by
    rw [Matrix.PosDef.spectralCond_def, hmin, hmax]
    norm_num
  have hrad : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
      (hA.isHermitian.isSymm.smul (optimalPrecondParam hA.isHermitian.isSymm)))).spectralRadius =
      1 / 4 := by
    rw [(spectralRadius_optimalPrecond_eq hA).1, hmin, hmax]
    norm_num
  exact ⟨hA, heq, hopt, hopt5, hcond, hrad⟩

end OptimalPreconditioner

end Papers.arxiv_2302_08868

end
