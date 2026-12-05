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

public import Papers.arxiv_2302_08868.Preconditioners

/-!
# Suboptimal Preconditioner and Spectral-Radius Comparisons

Formalization of the suboptimal preconditioner analysis in Section 5 (*Preconditioning Based on the
Properties of the Window*, lines 398–418) of Alexander Stotsky, *Richardson Approach or Direct
Methods? What to Apply in the Ill-Conditioned Least Squares Problem* (`arXiv:2302.08868`), together
with window-shift invariance, exact two-branch spectral-radius formulas, and counterexamples to the
single-branch expressions discussed in Section 5.

## Main declarations

- `Papers.arxiv_2302_08868.suboptimalPrecondParam`: suboptimal Richardson step size
  `α_sub = 2 / (ε + λ_max(A))`.
- `Papers.arxiv_2302_08868.suboptimalPrecondParam_windowInfoMatrix_eq`: window-shift invariance
  of `suboptimalPrecondParam` along `windowInfoMatrix h q w k` for `w ≤ k`.
- `Papers.arxiv_2302_08868.spectralRadius_suboptimalPrecond_lt_one`: strict contraction
  `ρ(I - α_sub A) < 1` for every SPD matrix `A` and every `ε > 0`.
- `Papers.arxiv_2302_08868.spectralRadius_simplestPrecond_eq`,
  `Papers.arxiv_2302_08868.spectralRadius_simplestPrecond_eq_one_sub_iff`: exact two-branch
  formula `max (1 - 2 λ_min / ‖A‖_∞) (2 λ_max / ‖A‖_∞ - 1)` for `ρ(I - α_simp A)` and
  characterization `λ_min + λ_max ≤ ‖A‖_∞` of when the `1 - 2 λ_min / ‖A‖_∞` branch dominates.
- `Papers.arxiv_2302_08868.spectralRadius_suboptimalPrecond_eq`,
  `Papers.arxiv_2302_08868.spectralRadius_suboptimalPrecond_eq_abs_of_le`,
  `Papers.arxiv_2302_08868.spectralRadius_suboptimalPrecond_eq_abs_iff`: exact two-branch
  formula `max (1 - 2 λ_min / (ε + λ_max)) ((λ_max - ε) / (ε + λ_max))` for `ρ(I - α_sub A)`
  and characterization `ε ≤ λ_min` of when the `|1 - 2 λ_max / (λ_max + ε)|` branch dominates.
- `Papers.arxiv_2302_08868.spectralRadius_optimal_le_suboptimal`:
  `ρ(I - α_* A) ≤ ρ(I - α_sub A)` for every `ε : ℝ`.
- `Papers.arxiv_2302_08868.spectralRadius_suboptimal_gt_simplest_of_small_eps`,
  `Papers.arxiv_2302_08868.spectralRadius_suboptimal_gt_simplest_of_large_eps`,
  `Papers.arxiv_2302_08868.exists_suboptimal_gt_simplest_witnesses`: regimes where
  `ρ(I - α_simp A) < ρ(I - α_sub A)` for sufficiently small or sufficiently large `ε > 0`,
  together with joint concrete non-vacuity witnesses for both regimes.
- `Papers.arxiv_2302_08868.suboptimalPrecond_twoBranch_counterexample_spd`,
  `Papers.arxiv_2302_08868.suboptimalPrecond_twoBranch_counterexample_harmonic`,
  `Papers.arxiv_2302_08868.suboptimalPrecond_twoBranch_counterexample_illConditioned`: concrete
  SPD, moving-window harmonic, and Section 2 ill-conditioned (`diag(1, 10⁻⁸)`, small `ε = 10⁻⁴`)
  counterexamples where the Section 5 single-branch spectral-radius formulas do not hold.

## Source correspondence

- `ifacconf_10.tex`, Section 5 (lines 398–418):
  `suboptimalPrecondParam`, `suboptimalPrecondParam_windowInfoMatrix_eq`,
  `spectralRadius_suboptimalPrecond_lt_one`, `spectralRadius_simplestPrecond_eq`,
  `spectralRadius_simplestPrecond_eq_one_sub_iff`, `spectralRadius_suboptimalPrecond_eq`,
  `spectralRadius_suboptimalPrecond_eq_abs_iff`, `spectralRadius_optimal_le_suboptimal`,
  `spectralRadius_suboptimal_gt_simplest_of_small_eps`,
  `spectralRadius_suboptimal_gt_simplest_of_large_eps`,
  `exists_suboptimal_gt_simplest_witnesses`.

## Formalization Notes

Section 5 (`ifacconf_10.tex`, lines 405–409) writes single-branch expressions
`1 - 2 λ_1 / ‖A‖_∞` and `|1 - 2 λ_n / (λ_n + ε)|` for the spectral radii of `I - α_simp A` and
`I - α_sub A`. Under the standing SPD assumption, the exact spectral radius in each case is a
two-branch maximum (`spectralRadius_simplestPrecond_eq`, `spectralRadius_suboptimalPrecond_eq`),
with the single-branch formulas valid precisely when `λ_min + λ_max ≤ ‖A‖_∞` and `ε ≤ λ_min`
(`spectralRadius_simplestPrecond_eq_one_sub_iff`, `spectralRadius_suboptimalPrecond_eq_abs_iff`);
see `suboptimalPrecond_twoBranch_counterexample_spd`,
`suboptimalPrecond_twoBranch_counterexample_harmonic`,
`suboptimalPrecond_twoBranch_counterexample_illConditioned`, and
`Papers/arxiv_2302_08868/README.md`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_08868

private lemma max_abs_eq_max_neg_of_le_subopt {a b : ℝ} (hba : b ≤ a) :
    max |a| |b| = max a (-b) := by
  refine le_antisymm ?_ ?_
  · refine max_le (abs_le.mpr ⟨?_, le_max_left a (-b)⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [le_max_right a (-b)]
    · linarith [le_max_right a (-b)]
    · exact hba.trans (le_max_left a (-b))
  · exact max_le ((le_abs_self a).trans (le_max_left _ _))
      ((neg_le_abs b).trans (le_max_right _ _))

/-! ### Suboptimal Preconditioner and Two-Branch Spectral-Radius Analysis -/

section SuboptimalPreconditioner

/-- Suboptimal Richardson preconditioner step size `α_sub = 2 / (ε + λ_max(A))`. -/
noncomputable def suboptimalPrecondParam {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A.IsSymm) (ε : ℝ) : ℝ :=
  2 / (ε + hA.maxEigenvalue)

/-- Definitional unfolding of `suboptimalPrecondParam`. -/
theorem suboptimalPrecondParam_def {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A.IsSymm) (ε : ℝ) :
    suboptimalPrecondParam hA ε = 2 / (ε + hA.maxEigenvalue) := by
  unfold suboptimalPrecondParam; rfl

/-- At `ε = 0`, `suboptimalPrecondParam hA 0` reduces to `2 / hA.maxEigenvalue`. -/
@[simp, grind =]
theorem suboptimalPrecondParam_zero_eps {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A.IsSymm) :
    suboptimalPrecondParam hA 0 = 2 / hA.maxEigenvalue := by
  rw [suboptimalPrecondParam_def, zero_add]

/-- For the identity matrix on a nonempty finite index set, `suboptimalPrecondParam` evaluates to
`2 / (ε + 1)`. -/
@[simp, grind =]
theorem suboptimalPrecondParam_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (ε : ℝ) :
    suboptimalPrecondParam (Matrix.isSymm_one : (1 : Matrix I I ℝ).IsSymm) ε = 2 / (ε + 1) := by
  rw [suboptimalPrecondParam_def, isSymm_maxEigenvalue_eq Matrix.isHermitian_one,
    Matrix.IsHermitian.maxEigenvalue_one]

/-- Window-shift invariance of the suboptimal preconditioner: for `w ≤ k` and every `ε : ℝ`,
`suboptimalPrecondParam` of the moving-window information matrix at step `k` equals its value at
step `w`. -/
theorem suboptimalPrecondParam_windowInfoMatrix_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) (ε : ℝ) :
    suboptimalPrecondParam (windowInfoMatrix_isSymm h q w k) ε =
      suboptimalPrecondParam (windowInfoMatrix_isSymm h q w w) ε := by
  rw [suboptimalPrecondParam_def, suboptimalPrecondParam_def,
    windowInfoMatrix_maxEigenvalue_eq h q hk]

/-- For every SPD matrix `A` on a nonempty finite index set and every `ε > 0`, the suboptimal
preconditioner `α_sub = 2 / (ε + λ_max(A))` satisfies `ρ(I - α_sub A) < 1`. -/
theorem spectralRadius_suboptimalPrecond_lt_one {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius < 1 := by
  rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm]
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hle : lamMin ≤ lamMax := hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hden_pos : 0 < ε + lamMax := by linarith
  have hα_pos : 0 < suboptimalPrecondParam hA.isHermitian.isSymm ε := by
    rw [suboptimalPrecondParam_def]
    positivity
  have hα_max : suboptimalPrecondParam hA.isHermitian.isSymm ε * lamMax < 2 := by
    rw [suboptimalPrecondParam_def, div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  have hα_min : suboptimalPrecondParam hA.isHermitian.isSymm ε * lamMin < 2 := by
    nlinarith
  exact max_lt (abs_lt.mpr ⟨by linarith, by nlinarith⟩)
    (abs_lt.mpr ⟨by linarith, by nlinarith⟩)

/-- Exact two-branch spectral-radius formula for the simplest preconditioner:
`ρ(I - α_simp A) = max (1 - 2 λ_min / ‖A‖_∞) (2 λ_max / ‖A‖_∞ - 1)`. -/
theorem spectralRadius_simplestPrecond_eq {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius =
      max (1 - 2 * hA.isHermitian.isSymm.minEigenvalue / A.linftyOpNorm)
        (2 * hA.isHermitian.isSymm.maxEigenvalue / A.linftyOpNorm - 1) := by
  rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm, simplestPrecondParam_def]
  have hM_pos : 0 < A.linftyOpNorm := PosDef.linftyOpNorm_pos hA
  have hle : hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hba : 1 - 2 / A.linftyOpNorm * hA.isHermitian.isSymm.maxEigenvalue ≤
      1 - 2 / A.linftyOpNorm * hA.isHermitian.isSymm.minEigenvalue := by
    have hmul : 2 / A.linftyOpNorm * hA.isHermitian.isSymm.minEigenvalue ≤
        2 / A.linftyOpNorm * hA.isHermitian.isSymm.maxEigenvalue :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  rw [max_abs_eq_max_neg_of_le_subopt hba]
  congr 1 <;> ring

/-- The simplest-preconditioner spectral radius equals the minimal-eigenvalue branch
`1 - 2 λ_min / ‖A‖_∞` if and only if `λ_min(A) + λ_max(A) ≤ ‖A‖_∞`. -/
theorem spectralRadius_simplestPrecond_eq_one_sub_iff {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius =
      1 - 2 * hA.isHermitian.isSymm.minEigenvalue / A.linftyOpNorm ↔
      hA.isHermitian.isSymm.minEigenvalue + hA.isHermitian.isSymm.maxEigenvalue ≤
        A.linftyOpNorm := by
  rw [spectralRadius_simplestPrecond_eq hA, max_eq_left_iff]
  have hM_pos : 0 < A.linftyOpNorm := PosDef.linftyOpNorm_pos hA
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  constructor
  · intro h
    have h1 : (2 * lamMax + 2 * lamMin) / A.linftyOpNorm ≤ 2 := by
      rw [add_div]
      linarith
    rw [div_le_iff₀ hM_pos] at h1
    linarith
  · intro hsum
    have h1 : (2 * lamMax + 2 * lamMin) / A.linftyOpNorm ≤ 2 := by
      rw [div_le_iff₀ hM_pos]
      linarith
    rw [add_div] at h1
    linarith

/-- Exact two-branch spectral-radius formula for the suboptimal preconditioner for every `ε > 0`:
`ρ(I - α_sub A) = max (1 - 2 λ_min / (ε + λ_max)) ((λ_max - ε) / (ε + λ_max))`. -/
theorem spectralRadius_suboptimalPrecond_eq {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius =
      max (1 - 2 * hA.isHermitian.isSymm.minEigenvalue /
          (ε + hA.isHermitian.isSymm.maxEigenvalue))
        ((hA.isHermitian.isSymm.maxEigenvalue - ε) /
          (ε + hA.isHermitian.isSymm.maxEigenvalue)) := by
  rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm, suboptimalPrecondParam_def]
  have hmax_pos : 0 < hA.isHermitian.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
  have hden_pos : 0 < ε + hA.isHermitian.isSymm.maxEigenvalue := by linarith
  have hle : hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hba : 1 - 2 / (ε + hA.isHermitian.isSymm.maxEigenvalue) *
        hA.isHermitian.isSymm.maxEigenvalue ≤
      1 - 2 / (ε + hA.isHermitian.isSymm.maxEigenvalue) *
        hA.isHermitian.isSymm.minEigenvalue := by
    have hmul : 2 / (ε + hA.isHermitian.isSymm.maxEigenvalue) *
          hA.isHermitian.isSymm.minEigenvalue ≤
        2 / (ε + hA.isHermitian.isSymm.maxEigenvalue) *
          hA.isHermitian.isSymm.maxEigenvalue :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  rw [max_abs_eq_max_neg_of_le_subopt hba]
  have hneg : -(1 - 2 / (ε + hA.isHermitian.isSymm.maxEigenvalue) *
        hA.isHermitian.isSymm.maxEigenvalue) =
      (hA.isHermitian.isSymm.maxEigenvalue - ε) /
        (ε + hA.isHermitian.isSymm.maxEigenvalue) := by
    have hne : ε + hA.isHermitian.isSymm.maxEigenvalue ≠ 0 := hden_pos.ne'
    field_simp
    ring
  rw [hneg]
  congr 1
  ring

/-- When `0 < ε` and `ε ≤ λ_min(A)`, the suboptimal-preconditioner spectral radius equals the
maximal-eigenvalue branch `|1 - 2 λ_max / (λ_max + ε)|`. -/
theorem spectralRadius_suboptimalPrecond_eq_abs_of_le {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (hle : ε ≤ hA.isHermitian.isSymm.minEigenvalue) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius =
      |1 - 2 * hA.isHermitian.isSymm.maxEigenvalue /
        (hA.isHermitian.isSymm.maxEigenvalue + ε)| := by
  rw [spectralRadius_suboptimalPrecond_eq hA hε]
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_le : lamMin ≤ lamMax := hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hden_pos : 0 < ε + lamMax := by linarith
  have hbranch : 1 - 2 * lamMin / (ε + lamMax) ≤ (lamMax - ε) / (ε + lamMax) := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div hden_pos]
    linarith
  have habs_eq : |1 - 2 * lamMax / (lamMax + ε)| = (lamMax - ε) / (ε + lamMax) := by
    have hnonpos : 1 - 2 * lamMax / (lamMax + ε) ≤ 0 := by
      rw [sub_nonpos, one_le_div (by linarith)]
      linarith
    rw [abs_of_nonpos hnonpos]
    have hne1 : lamMax + ε ≠ 0 := by linarith
    have hne2 : ε + lamMax ≠ 0 := hden_pos.ne'
    field_simp
    ring
  rw [max_eq_right hbranch, habs_eq]

/-- For any non-scalar SPD matrix (`λ_min(A) < λ_max(A)`) and `ε > 0`, the suboptimal-preconditioner
spectral radius equals `|1 - 2 λ_max / (λ_max + ε)|` if and only if `ε ≤ λ_min(A)`. -/
theorem spectralRadius_suboptimalPrecond_eq_abs_iff {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (hstrict : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {ε : ℝ} (hε : 0 < ε) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius =
      |1 - 2 * hA.isHermitian.isSymm.maxEigenvalue /
        (hA.isHermitian.isSymm.maxEigenvalue + ε)| ↔
      ε ≤ hA.isHermitian.isSymm.minEigenvalue := by
  refine ⟨fun heq ↦ ?_, fun hle ↦ spectralRadius_suboptimalPrecond_eq_abs_of_le hA hε hle⟩
  by_contra hlt
  push Not at hlt
  rw [spectralRadius_suboptimalPrecond_eq hA hε] at heq
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hden_pos : 0 < ε + lamMax := by linarith
  have hden_pos' : 0 < lamMax + ε := by linarith
  have hlt_abs : |1 - 2 * lamMax / (lamMax + ε)| < 1 - 2 * lamMin / (ε + lamMax) := by
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · rw [← sub_pos]
      have hdiff : 1 - 2 * lamMax / (lamMax + ε) - -(1 - 2 * lamMin / (ε + lamMax)) =
          2 * (ε - lamMin) / (ε + lamMax) := by
        have hne1 : ε + lamMax ≠ 0 := hden_pos.ne'
        have hne2 : lamMax + ε ≠ 0 := hden_pos'.ne'
        field_simp
        ring
      rw [hdiff]
      exact div_pos (by linarith) hden_pos
    · rw [← sub_pos]
      have hdiff : 1 - 2 * lamMin / (ε + lamMax) - (1 - 2 * lamMax / (lamMax + ε)) =
          2 * (lamMax - lamMin) / (ε + lamMax) := by
        have hne1 : ε + lamMax ≠ 0 := hden_pos.ne'
        have hne2 : lamMax + ε ≠ 0 := hden_pos'.ne'
        field_simp
        ring
      rw [hdiff]
      exact div_pos (by linarith) hden_pos
  exact (lt_of_lt_of_le hlt_abs (le_max_left _ _)).ne heq.symm

/-- The optimal preconditioner `α_*` always achieves spectral radius at most that of the
suboptimal preconditioner `α_sub(ε)` for every `ε : ℝ`. -/
theorem spectralRadius_optimal_le_suboptimal {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) (ε : ℝ) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (optimalPrecondParam hA.isHermitian.isSymm)))).spectralRadius ≤
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius :=
  optimalPrecond_isLeast_spectralRadius hA (suboptimalPrecondParam hA.isHermitian.isSymm ε)

/-- Small-`ε` regime where the suboptimal preconditioner has strictly larger spectral radius than
the simplest preconditioner: if `0 < ε`, `ε < ‖A‖_∞ - λ_max(A)`, and
`ε * (‖A‖_∞ - λ_min(A)) < λ_min(A) * λ_max(A)`, then `ρ(I - α_simp A) < ρ(I - α_sub(ε) A)`. -/
theorem spectralRadius_suboptimal_gt_simplest_of_small_eps {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (h1 : ε < A.linftyOpNorm - hA.isHermitian.isSymm.maxEigenvalue)
    (h2 : ε * (A.linftyOpNorm - hA.isHermitian.isSymm.minEigenvalue) <
      hA.isHermitian.isSymm.minEigenvalue * hA.isHermitian.isSymm.maxEigenvalue) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius <
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius := by
  rw [spectralRadius_simplestPrecond_eq hA, spectralRadius_suboptimalPrecond_eq hA hε]
  set M := A.linftyOpNorm
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hM_pos : 0 < M := PosDef.linftyOpNorm_pos hA
  have hmax_pos : 0 < lamMax := hA.maxEigenvalue_pos
  have hden_pos : 0 < ε + lamMax := by linarith
  have hb1 : 1 - 2 * lamMin / M < (lamMax - ε) / (ε + lamMax) := by
    rw [← sub_pos]
    have hdiff : (lamMax - ε) / (ε + lamMax) - (1 - 2 * lamMin / M) =
        2 * (lamMin * lamMax - ε * (M - lamMin)) / ((ε + lamMax) * M) := by
      have hne1 : ε + lamMax ≠ 0 := hden_pos.ne'
      have hne2 : M ≠ 0 := hM_pos.ne'
      field_simp
      ring
    rw [hdiff]
    exact div_pos (by linarith) (mul_pos hden_pos hM_pos)
  have hb2 : 2 * lamMax / M - 1 < (lamMax - ε) / (ε + lamMax) := by
    rw [← sub_pos]
    have hdiff : (lamMax - ε) / (ε + lamMax) - (2 * lamMax / M - 1) =
        2 * lamMax * (M - lamMax - ε) / ((ε + lamMax) * M) := by
      have hne1 : ε + lamMax ≠ 0 := hden_pos.ne'
      have hne2 : M ≠ 0 := hM_pos.ne'
      field_simp
      ring
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hden_pos hM_pos)
  exact (max_lt hb1 hb2).trans_le (le_max_right _ _)

/-- Large-`ε` regime where the suboptimal preconditioner has strictly larger spectral radius than
the simplest preconditioner: if `0 < ε`, `‖A‖_∞ - λ_max(A) < ε`, and
`λ_min(A) * ‖A‖_∞ < (‖A‖_∞ - λ_max(A)) * (ε + λ_max(A))`, then
`ρ(I - α_simp A) < ρ(I - α_sub(ε) A)`. -/
theorem spectralRadius_suboptimal_gt_simplest_of_large_eps {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (h1 : A.linftyOpNorm - hA.isHermitian.isSymm.maxEigenvalue < ε)
    (h2 : hA.isHermitian.isSymm.minEigenvalue * A.linftyOpNorm <
      (A.linftyOpNorm - hA.isHermitian.isSymm.maxEigenvalue) *
        (ε + hA.isHermitian.isSymm.maxEigenvalue)) :
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius <
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius := by
  rw [spectralRadius_simplestPrecond_eq hA, spectralRadius_suboptimalPrecond_eq hA hε]
  set M := A.linftyOpNorm
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hM_pos : 0 < M := PosDef.linftyOpNorm_pos hA
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < lamMax := hA.maxEigenvalue_pos
  have hden_pos : 0 < ε + lamMax := by linarith
  have hb1 : 1 - 2 * lamMin / M < 1 - 2 * lamMin / (ε + lamMax) := by
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hden_pos hM_pos]
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hb2 : 2 * lamMax / M - 1 < 1 - 2 * lamMin / (ε + lamMax) := by
    rw [← sub_pos]
    have hdiff : 1 - 2 * lamMin / (ε + lamMax) - (2 * lamMax / M - 1) =
        2 * ((M - lamMax) * (ε + lamMax) - lamMin * M) / ((ε + lamMax) * M) := by
      have hne1 : ε + lamMax ≠ 0 := hden_pos.ne'
      have hne2 : M ≠ 0 := hM_pos.ne'
      field_simp
      ring
    rw [hdiff]
    exact div_pos (by linarith) (mul_pos hden_pos hM_pos)
  exact (max_lt hb1 hb2).trans_le (le_max_left _ _)

private lemma spdExample_data :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![11, 2], ![2, 8]]
    ∃ hA : A.PosDef,
      hA.isHermitian.isSymm.minEigenvalue = 7 ∧
      hA.isHermitian.isSymm.maxEigenvalue = 12 ∧
      A.linftyOpNorm = 13 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(11 : ℝ), 2], ![2, 8]]
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have htr : A.trace = 19 := by
    simp [A, Matrix.trace_fin_two]
    norm_num
  have hdet : A.det = 84 := by
    simp [A, Matrix.det_fin_two]
    norm_num
  have hA : A.PosDef := (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; norm_num)
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 7 := by
    have hm := Matrix.minEigenvalue_fin_two_of_isSymm hSymm
    rw [htr, hdet, show (19 : ℝ) ^ 2 - 4 * 84 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hm
    rw [isSymm_minEigenvalue_eq hA.isHermitian]
    linarith
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 12 := by
    have hm := Matrix.maxEigenvalue_fin_two_of_isSymm hSymm
    rw [htr, hdet, show (19 : ℝ) ^ 2 - 4 * 84 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hm
    rw [isSymm_maxEigenvalue_eq hA.isHermitian]
    linarith
  have hM : A.linftyOpNorm = 13 := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |A i j| = if i = 0 then 13 else 10 := by
      intro i
      fin_cases i <;> simp [A] <;> norm_num
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [hrow i]
      split_ifs <;> norm_num
    · have h0 : ∑ j : Fin 2, |A 0 j| = 13 := by
        rw [hrow 0]
        simp
      exact h0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |A i j|) (Finset.mem_univ 0)
  exact ⟨hA, hmin, hmax, hM⟩

/-- Joint non-vacuity witness for the small-`ε` and large-`ε` regimes where the suboptimal
preconditioner has strictly larger spectral radius than the simplest preconditioner:
1. Small-`ε` regime (`spectralRadius_suboptimal_gt_simplest_of_small_eps`): realized on
   `harmonicWindowFourMat` (`= windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4`, `λ_min = 3 / 2`,
   `λ_max = 5 / 2`, `‖A‖_∞ = (9 + √3) / 4`) with `ε₁ = 1 / 10`.
2. Large-`ε` regime (`spectralRadius_suboptimal_gt_simplest_of_large_eps`): realized on
   `Matrix.of ![![11, 2], ![2, 8]]` (`λ_min = 7`, `λ_max = 12`, `‖A‖_∞ = 13`) with `ε₂ = 80`. -/
theorem exists_suboptimal_gt_simplest_witnesses :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := harmonicWindowFourMat
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![11, 2], ![2, 8]]
    (∃ (hA₁ : A₁.PosDef) (ε₁ : ℝ),
      0 < ε₁ ∧
      ε₁ < A₁.linftyOpNorm - hA₁.isHermitian.isSymm.maxEigenvalue ∧
      ε₁ * (A₁.linftyOpNorm - hA₁.isHermitian.isSymm.minEigenvalue) <
        hA₁.isHermitian.isSymm.minEigenvalue * hA₁.isHermitian.isSymm.maxEigenvalue ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA₁.isHermitian.isSymm.smul
        (simplestPrecondParam A₁)))).spectralRadius <
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA₁.isHermitian.isSymm.smul
          (suboptimalPrecondParam hA₁.isHermitian.isSymm ε₁)))).spectralRadius) ∧
    (∃ (hA₂ : A₂.PosDef) (ε₂ : ℝ),
      0 < ε₂ ∧
      A₂.linftyOpNorm - hA₂.isHermitian.isSymm.maxEigenvalue < ε₂ ∧
      hA₂.isHermitian.isSymm.minEigenvalue * A₂.linftyOpNorm <
        (A₂.linftyOpNorm - hA₂.isHermitian.isSymm.maxEigenvalue) *
          (ε₂ + hA₂.isHermitian.isSymm.maxEigenvalue) ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA₂.isHermitian.isSymm.smul
        (simplestPrecondParam A₂)))).spectralRadius <
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA₂.isHermitian.isSymm.smul
          (suboptimalPrecondParam hA₂.isHermitian.isSymm ε₂)))).spectralRadius) := by
  dsimp only
  have hA₁ : harmonicWindowFourMat.PosDef := harmonicWindowFourMat_posDef
  have hmin₁ : hA₁.isHermitian.isSymm.minEigenvalue = 3 / 2 := harmonicWindowFourMat_minEigenvalue
  have hmax₁ : hA₁.isHermitian.isSymm.maxEigenvalue = 5 / 2 := harmonicWindowFourMat_maxEigenvalue
  have hM₁ : harmonicWindowFourMat.linftyOpNorm = (9 + Real.sqrt 3) / 4 :=
    harmonicWindowFourMat_linftyOpNorm
  have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt_gt : (7 : ℝ) / 5 < Real.sqrt 3 := by nlinarith
  have hsqrt_lt : Real.sqrt 3 < 2 := by nlinarith
  have hε₁ : (0 : ℝ) < 1 / 10 := by norm_num
  have h1₁ : (1 : ℝ) / 10 <
      harmonicWindowFourMat.linftyOpNorm - hA₁.isHermitian.isSymm.maxEigenvalue := by
    rw [hM₁, hmax₁]
    linarith
  have h2₁ : (1 : ℝ) / 10 *
      (harmonicWindowFourMat.linftyOpNorm - hA₁.isHermitian.isSymm.minEigenvalue) <
      hA₁.isHermitian.isSymm.minEigenvalue * hA₁.isHermitian.isSymm.maxEigenvalue := by
    rw [hM₁, hmin₁, hmax₁]
    linarith
  have hrad₁ := spectralRadius_suboptimal_gt_simplest_of_small_eps hA₁ hε₁ h1₁ h2₁
  obtain ⟨hA₂, hmin₂, hmax₂, hM₂⟩ := spdExample_data
  have hε₂ : (0 : ℝ) < 80 := by norm_num
  have h1₂ : (Matrix.of ![![(11 : ℝ), 2], ![2, 8]]).linftyOpNorm -
      hA₂.isHermitian.isSymm.maxEigenvalue < 80 := by
    rw [hM₂, hmax₂]
    norm_num
  have h2₂ : hA₂.isHermitian.isSymm.minEigenvalue *
      (Matrix.of ![![(11 : ℝ), 2], ![2, 8]]).linftyOpNorm <
      ((Matrix.of ![![(11 : ℝ), 2], ![2, 8]]).linftyOpNorm -
        hA₂.isHermitian.isSymm.maxEigenvalue) *
        (80 + hA₂.isHermitian.isSymm.maxEigenvalue) := by
    rw [hmin₂, hmax₂, hM₂]
    norm_num
  have hrad₂ := spectralRadius_suboptimal_gt_simplest_of_large_eps hA₂ hε₂ h1₂ h2₂
  exact ⟨⟨hA₁, 1 / 10, hε₁, h1₁, h2₁, hrad₁⟩, ⟨hA₂, 80, hε₂, h1₂, h2₂, hrad₂⟩⟩

/-- **Two-branch counterexample (`2 × 2` SPD matrix)**: for
`A = Matrix.of ![![11, 2], ![2, 8]]` (`λ_min = 7`, `λ_max = 12`, `‖A‖_∞ = 13`), `A` is positive
definite, yet:
1. For the simplest preconditioner,
   `spectralRadius = 11 / 13 ≠ 1 - 2 * λ_min / ‖A‖_∞ = -1 / 13`.
2. For the suboptimal preconditioner at `ε = 8`,
   `spectralRadius = 3 / 10 ≠ |1 - 2 * λ_max / (λ_max + 8)| = 1 / 5`. -/
theorem suboptimalPrecond_twoBranch_counterexample_spd :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![11, 2], ![2, 8]]
    ∃ hA : A.PosDef,
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius = 11 / 13 ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius ≠
        1 - 2 * hA.isHermitian.isSymm.minEigenvalue / A.linftyOpNorm ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm 8)))).spectralRadius = 3 / 10 ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm 8)))).spectralRadius ≠
        |1 - 2 * hA.isHermitian.isSymm.maxEigenvalue /
          (hA.isHermitian.isSymm.maxEigenvalue + 8)| := by
  dsimp only
  obtain ⟨hA, hmin, hmax, hM⟩ := spdExample_data
  have hsimp : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
      (simplestPrecondParam (Matrix.of ![![(11 : ℝ), 2], ![2, 8]]))))).spectralRadius =
      11 / 13 := by
    rw [spectralRadius_simplestPrecond_eq hA, hmin, hmax, hM]
    norm_num
  have hsub : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
      (suboptimalPrecondParam hA.isHermitian.isSymm 8)))).spectralRadius = 3 / 10 := by
    rw [spectralRadius_suboptimalPrecond_eq hA (by norm_num), hmin, hmax]
    norm_num
  refine ⟨hA, hsimp, ?_, hsub, ?_⟩
  · rw [hsimp, hmin, hM]
    norm_num
  · rw [hsub, hmax]
    norm_num

/-- **Two-branch counterexample (harmonic moving-window SPD matrix)**: for
`A = windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4` (`λ_min = 3 / 2`, `λ_max = 5 / 2`,
`‖A‖_∞ = (9 + √3) / 4`), `A` is positive definite, yet:
1. For the simplest preconditioner, `spectralRadius ≠ 1 - 2 * λ_min / ‖A‖_∞`.
2. For the suboptimal preconditioner at `ε = 2`,
   `spectralRadius = 1 / 3 ≠ |1 - 2 * λ_max / (λ_max + 2)| = 1 / 9`. -/
theorem suboptimalPrecond_twoBranch_counterexample_harmonic :
    let A : Matrix (Fin 2) (Fin 2) ℝ := windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4
    ∃ hA : A.PosDef,
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (simplestPrecondParam A)))).spectralRadius ≠
        1 - 2 * hA.isHermitian.isSymm.minEigenvalue / A.linftyOpNorm ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm 2)))).spectralRadius = 1 / 3 ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm 2)))).spectralRadius ≠
        |1 - 2 * hA.isHermitian.isSymm.maxEigenvalue /
          (hA.isHermitian.isSymm.maxEigenvalue + 2)| := by
  dsimp only
  have heq : windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4 = harmonicWindowFourMat :=
    windowInfoMatrix_pi_div_three_four_eq
  have hA : (windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4).PosDef :=
    heq ▸ harmonicWindowFourMat_posDef
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 3 / 2 := by
    simpa only [heq] using harmonicWindowFourMat_minEigenvalue
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 5 / 2 := by
    simpa only [heq] using harmonicWindowFourMat_maxEigenvalue
  have hM : (windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4).linftyOpNorm =
      (9 + Real.sqrt 3) / 4 := by
    rw [heq, harmonicWindowFourMat_linftyOpNorm]
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 7 := by
    have hsq : Real.sqrt 3 ^ 2 < 7 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hnot_sum : ¬ (hA.isHermitian.isSymm.minEigenvalue + hA.isHermitian.isSymm.maxEigenvalue ≤
      (windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4).linftyOpNorm) := by
    rw [hmin, hmax, hM]
    linarith
  have hsimp_ne : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
      (hA.isHermitian.isSymm.smul
        (simplestPrecondParam (windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4))))).spectralRadius ≠
      1 - 2 * hA.isHermitian.isSymm.minEigenvalue /
        (windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4).linftyOpNorm := by
    intro h
    rw [spectralRadius_simplestPrecond_eq_one_sub_iff hA] at h
    exact hnot_sum h
  have hsub : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
      (suboptimalPrecondParam hA.isHermitian.isSymm 2)))).spectralRadius = 1 / 3 := by
    rw [spectralRadius_suboptimalPrecond_eq hA (by norm_num), hmin, hmax]
    norm_num
  refine ⟨hA, hsimp_ne, hsub, ?_⟩
  rw [hsub, hmax]
  norm_num

/-- **Two-branch counterexample (Section 2 ill-conditioned SPD matrix at small `ε`)**: for
`A = Matrix.diagonal ![1, (10 : ℝ) ^ (-8 : ℤ)]` (`λ_min = 10⁻⁸`, `λ_max = 1`, `κ₂(A) = 10⁸`) and
`ε = (10 : ℝ) ^ (-4 : ℤ)` (`0 < ε < 10⁻³`, `λ_min < ε < λ_max`), `A` is positive definite with
`κ₂(A) = 10⁸`, yet the suboptimal spectral radius is governed by the minimal-eigenvalue branch
`1 - 2 * 10⁻⁸ / (10⁻⁴ + 1)` rather than `|1 - 2 * λ_max / (λ_max + ε)|`. -/
theorem suboptimalPrecond_twoBranch_counterexample_illConditioned :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-8 : ℤ)]
    let ε : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    ∃ hA : A.PosDef,
      hA.isHermitian.isSymm.minEigenvalue = (10 : ℝ) ^ (-8 : ℤ) ∧
      hA.isHermitian.isSymm.maxEigenvalue = 1 ∧
      hA.spectralCond = (10 : ℝ) ^ 8 ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius =
        1 - 2 * (10 : ℝ) ^ (-8 : ℤ) / ((10 : ℝ) ^ (-4 : ℤ) + 1) ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius ≠
        |1 - 2 * hA.isHermitian.isSymm.maxEigenvalue /
          (hA.isHermitian.isSymm.maxEigenvalue + ε)| := by
  dsimp only
  set lamMinVal : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  set ε : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, lamMinVal]
  have hlam_pos : 0 < lamMinVal := by norm_num [lamMinVal]
  have hlam_le : lamMinVal ≤ 1 := by norm_num [lamMinVal]
  have hε_pos : 0 < ε := by norm_num [ε]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact hlam_pos
  have hquad : ∀ c : Fin 2 → ℝ, dotProduct c (A *ᵥ c) = c 0 ^ 2 + lamMinVal * c 1 ^ 2 :=
    fun c ↦ by simp [A, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hmin_ge : lamMinVal ≤ hA.isHermitian.isSymm.minEigenvalue :=
    hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad c]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0), hlam_le]
  have hvmin : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2))
  have heigmin : A *ᵥ (![(0 : ℝ), 1] : Fin 2 → ℝ) = lamMinVal • ![(0 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
  have hmin_le : hA.isHermitian.isSymm.minEigenvalue ≤ lamMinVal :=
    (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hvmin heigmin).1
  have hmax_le : hA.isHermitian.isSymm.maxEigenvalue ≤ 1 :=
    hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hquad c]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 1), hlam_le]
  have hvmax : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2))
  have heigmax : A *ᵥ (![(1 : ℝ), 0] : Fin 2 → ℝ) = (1 : ℝ) • ![(1 : ℝ), 0] := by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
  have hmax_ge : 1 ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hvmax heigmax).2
  have hmin_eq : hA.isHermitian.isSymm.minEigenvalue = lamMinVal := le_antisymm hmin_le hmin_ge
  have hmax_eq : hA.isHermitian.isSymm.maxEigenvalue = 1 := le_antisymm hmax_le hmax_ge
  have hcond_eq : hA.spectralCond = (10 : ℝ) ^ 8 := by
    rw [Matrix.PosDef.spectralCond_def, hmax_eq, hmin_eq]
    norm_num [lamMinVal]
  have hrad_eq : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
      (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius =
      1 - 2 * lamMinVal / (ε + 1) := by
    rw [spectralRadius_suboptimalPrecond_eq hA hε_pos, hmin_eq, hmax_eq]
    rw [max_eq_left]
    norm_num [lamMinVal, ε]
  have hstrict : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue := by
    rw [hmin_eq, hmax_eq]
    norm_num [lamMinVal]
  have hne : (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
      (hA.isHermitian.isSymm.smul
        (suboptimalPrecondParam hA.isHermitian.isSymm ε)))).spectralRadius ≠
      |1 - 2 * hA.isHermitian.isSymm.maxEigenvalue /
        (hA.isHermitian.isSymm.maxEigenvalue + ε)| := by
    intro heq
    rw [spectralRadius_suboptimalPrecond_eq_abs_iff hA hstrict hε_pos, hmin_eq] at heq
    norm_num [lamMinVal, ε] at heq
  exact ⟨hA, hmin_eq, hmax_eq, hcond_eq, hrad_eq, hne⟩

end SuboptimalPreconditioner

end Papers.arxiv_2302_08868

end
