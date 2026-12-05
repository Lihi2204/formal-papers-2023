/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Papers.arxiv_2306_01946.Sampling.Defs
public import Papers.arxiv_2306_01946.Spectral.GramCoercivity
public import Papers.arxiv_2306_01946.StochasticIter

/-!
# SGDAS Step Matrix, Optimal Stepsize, Algorithm, and Trajectory Integrability

Formalization of the SGDAS contraction matrix, minimax optimal stepsize, Algorithm 1 updates, and
inductive `L²` moment propagation for `arXiv:2306.01946v2`:

1. **Step matrix & minimax optimal stepsize (`sgdasStepMatrix`, `sgdasOptStepsize`)**:
   symmetry, PSD (`1 ≤ c`), eigenvector correspondence with `Aᵀ * A`, endpoint spectral radius
   formula, and minimax optimality over `τ : ℝ`.
2. **Algorithm 1 (`sgdasStep`, `sgdasIter`)**: measurability, quartic growth envelope, `L²` moment
   propagation (`memLp_two_sgdasIter`), residual/normal-residual integrability, and one-step
   Fubini disintegration monotonicity (`integral_sgdasIter_succ_mono`).

## Main declarations

- **Step matrix & minimax stepsize**: `sgdasStepMatrix`, `sgdasStepMatrix_def`,
  `sgdasStepMatrix_expand`, `isHermitian_sgdasStepMatrix`, `posSemidef_sgdasStepMatrix`,
  `sgdasStepMatrix_toEuclideanLin_of_eigen`, `spectralRadius_sgdasStepMatrix_eq_max`,
  `stepsize_mem_Ioo_of_sgdasStepMatrix_spectralRadius_lt_one_of_one_le`,
  `posDef_transpose_mul_self_of_sgdasStepMatrix_spectralRadius_lt_one`, `sgdasOptStepsize`,
  `sgdasOptStepsize_def`, `spectralRadius_sgdasStepMatrix_optStepsize`,
  `spectralRadius_sgdasStepMatrix_optStepsize_cond`, `sgdasOptStepsize_mem_Ioo`,
  `spectralRadius_sgdasStepMatrix_optStepsize_lt_one`,
  `spectralRadius_sgdasStepMatrix_optStepsize_le`.
- **SGDAS algorithm & integrability**: `sgdasStep`, `sgdasStep_def`, `sgdasStep_apply`,
  `continuous_sgdasStep`, `measurable_sgdasStep`, `sq_norm_sgdasStep_le`, `sgdasIter`,
  `sgdasIter_def`, `sgdasIter_zero`, `sgdasIter_succ`, `integrable_norm_pow_four_add_one`,
  `aemeasurable_sgdasIter`, `memLp_two_sgdasIter`, `integrable_sq_sub_sgdasIter`,
  `integrable_sq_residual_sgdasIter`, `integrable_sq_normal_residual_sgdasIter`,
  `integral_sgdasIter_succ_mono`.

## Source correspondence (`ip_article.tex`)

- `\label{alg:sgd}`: `sgdasStep`, `sgdasIter`, `sgdasStepMatrix`.
- `\label{rem:opt-stepsize}`: `sgdasStepMatrix_toEuclideanLin_of_eigen`,
  `spectralRadius_sgdasStepMatrix_eq_max`, `sgdasOptStepsize`,
  `spectralRadius_sgdasStepMatrix_optStepsize`, `spectralRadius_sgdasStepMatrix_optStepsize_cond`,
  `spectralRadius_sgdasStepMatrix_optStepsize_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

section StepMatrix

/-- The symmetric `d × d` SGDAS second-moment contraction matrix
`I_d - τ Aᵀ A (2 I_d - τ c Aᵀ A)`. -/
def sgdasStepMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (τ c : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 - τ • (Aᵀ * A) * ((2 : ℝ) • 1 - (τ * c) • (Aᵀ * A))

/-- Definitional expansion of `sgdasStepMatrix`. -/
theorem sgdasStepMatrix_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (τ c : ℝ) :
    sgdasStepMatrix A τ c =
      1 - τ • (Aᵀ * A) * ((2 : ℝ) • 1 - (τ * c) • (Aᵀ * A)) := by rfl

/-- Expanded polynomial form of `sgdasStepMatrix A τ c`. -/
theorem sgdasStepMatrix_expand {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (τ c : ℝ) :
    sgdasStepMatrix A τ c =
      1 - (2 * τ) • (Aᵀ * A) + (τ ^ 2 * c) • ((Aᵀ * A) * (Aᵀ * A)) := by
  rw [sgdasStepMatrix_def, smul_mul_assoc, Matrix.mul_sub, mul_smul_comm, Matrix.mul_one,
    mul_smul_comm, smul_sub, smul_smul, smul_smul,
    show τ * 2 = 2 * τ by ring, show τ * (τ * c) = τ ^ 2 * c by ring]
  abel

/-- `sgdasStepMatrix A τ c` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_sgdasStepMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (τ c : ℝ) :
    (sgdasStepMatrix A τ c).IsHermitian := by
  have hG : (Aᵀ * A).IsSymm := isHermitian_iff_isSymm.mp (isHermitian_transpose_mul_self_real A)
  have hGG : ((Aᵀ * A) * (Aᵀ * A)).IsSymm := by rw [IsSymm, transpose_mul, hG]
  rw [isHermitian_iff_isSymm, sgdasStepMatrix_expand, IsSymm, transpose_add, transpose_sub,
    transpose_one, transpose_smul, transpose_smul, hG, hGG]

/-- When `1 ≤ c`, `sgdasStepMatrix A τ c` is positive semidefinite. -/
theorem posSemidef_sgdasStepMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (τ : ℝ)
    {c : ℝ} (hc : 1 ≤ c) : (sgdasStepMatrix A τ c).PosSemidef := by
  rw [sgdasStepMatrix_def]
  exact posSemidef_one_sub_sgdas_step (isHermitian_transpose_mul_self_real A) hc

/-- Shared eigenvectors: every eigenvector `u` of `(Aᵀ * A).toEuclideanLin` with eigenvalue `μ` is
an eigenvector of `(sgdasStepMatrix A τ c).toEuclideanLin` with eigenvalue
`1 - τ * μ * (2 - τ * c * μ)`. -/
theorem sgdasStepMatrix_toEuclideanLin_of_eigen {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (τ c : ℝ) {u : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hu : (Aᵀ * A).toEuclideanLin u = μ • u) :
    (sgdasStepMatrix A τ c).toEuclideanLin u = (1 - τ * μ * (2 - τ * c * μ)) • u := by
  have hsq : ((Aᵀ * A) * (Aᵀ * A)).toEuclideanLin u = (μ * μ) • u := by
    have hmul : ((Aᵀ * A) * (Aᵀ * A)).toEuclideanLin u =
        (Aᵀ * A).toEuclideanLin ((Aᵀ * A).toEuclideanLin u) := by
      ext i; simp [Matrix.mulVec_mulVec]
    rw [hmul, hu, map_smul, hu, smul_smul]
  rw [sgdasStepMatrix_expand, map_add, map_sub, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = u := by simp [toEuclideanLin]
  rw [h1, hu, hsq]; module

/-- Endpoint formula for `ρ(sgdasStepMatrix A τ c)` when `[NeZero d]` and `1 ≤ c`. -/
theorem spectralRadius_sgdasStepMatrix_eq_max {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (τ : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    (isHermitian_sgdasStepMatrix A τ c).spectralRadius =
      max (1 - τ * A.minSingularValue ^ 2 * (2 - τ * c * A.minSingularValue ^ 2))
        (1 - τ * ‖A‖ ^ 2 * (2 - τ * c * ‖A‖ ^ 2)) := by
  rw [(isHermitian_sgdasStepMatrix A τ c).spectralRadius_eq_l2_opNorm, sgdasStepMatrix_def,
    l2_opNorm_one_sub_sgdas_step_eq_max (isHermitian_transpose_mul_self_real A) hc,
    minEigenvalue_transpose_mul_self_eq_sq_minSingularValue A,
    maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq A]

/-- Whenever `1 ≤ c` and `(isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1`, `A` is nonzero
and `0 < τ < 2 / (c * ‖A‖ ^ 2)`. -/
theorem stepsize_mem_Ioo_of_sgdasStepMatrix_spectralRadius_lt_one_of_one_le {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} {τ c : ℝ} (hc : 1 ≤ c)
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1) :
    A ≠ 0 ∧ 0 < τ ∧ τ < 2 / (c * ‖A‖ ^ 2) := by
  rw [spectralRadius_sgdasStepMatrix_eq_max A τ hc, max_lt_iff] at hlam
  have hmin_pos : 0 < τ * A.minSingularValue ^ 2 * (2 - τ * c * A.minSingularValue ^ 2) := by
    linarith [hlam.1]
  have hmax_pos : 0 < τ * ‖A‖ ^ 2 * (2 - τ * c * ‖A‖ ^ 2) := by linarith [hlam.2]
  have hσ_pos : 0 < A.minSingularValue :=
    lt_of_le_of_ne A.minSingularValue_nonneg (fun h0 ↦ by simp [← h0] at hmin_pos)
  have hnorm_pos : 0 < ‖A‖ := hσ_pos.trans_le A.minSingularValue_le_opNorm
  have hc_pos : 0 < c := by linarith
  have hnorm_sq_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hτ_pos : 0 < τ := by
    by_contra hle; have hτ_le : τ ≤ 0 := not_lt.mp hle
    have h1 : τ * ‖A‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτ_le hnorm_sq_pos.le
    have h2 : 0 ≤ 2 - τ * c * ‖A‖ ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hτ_le) (mul_nonneg hc_pos.le hnorm_sq_pos.le)]
    linarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]
  have h2_pos : 0 < 2 - τ * c * ‖A‖ ^ 2 :=
    (mul_pos_iff_of_pos_left (mul_pos hτ_pos hnorm_sq_pos)).mp hmax_pos
  exact ⟨norm_pos_iff.mp hnorm_pos, hτ_pos,
    (lt_div_iff₀ (mul_pos hc_pos hnorm_sq_pos)).mpr (by linarith)⟩

/-- When `[NeZero d]`, `1 ≤ c`, and `ρ(sgdasStepMatrix A τ c) < 1`, `Aᵀ * A` is positive definite
(`A.toEuclideanLin` is injective). -/
theorem posDef_transpose_mul_self_of_sgdasStepMatrix_spectralRadius_lt_one {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} {τ c : ℝ} (hc : 1 ≤ c)
    (hlam : (isHermitian_sgdasStepMatrix A τ c).spectralRadius < 1) :
    (Aᵀ * A).PosDef := by
  rw [spectralRadius_sgdasStepMatrix_eq_max A τ hc, max_lt_iff] at hlam
  have hmin_pos : 0 < τ * A.minSingularValue ^ 2 * (2 - τ * c * A.minSingularValue ^ 2) := by
    linarith [hlam.1]
  have hσ_pos : 0 < A.minSingularValue :=
    lt_of_le_of_ne A.minSingularValue_nonneg (fun h0 ↦ by simp [← h0] at hmin_pos)
  exact (posDef_transpose_mul_self_iff_injective A).mpr (A.minSingularValue_pos_iff.mp hσ_pos).2

/-- Minimax optimal SGDAS stepsize `2 / (c * (‖A‖ ^ 2 + A.minSingularValue ^ 2))`. -/
def sgdasOptStepsize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (c : ℝ) : ℝ :=
  2 / (c * (‖A‖ ^ 2 + A.minSingularValue ^ 2))

/-- Definitional expansion of `sgdasOptStepsize`. -/
theorem sgdasOptStepsize_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (c : ℝ) :
    sgdasOptStepsize A c = 2 / (c * (‖A‖ ^ 2 + A.minSingularValue ^ 2)) := by rfl

private lemma sgdasOptStepsize_endpoint_eq {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : A ≠ 0) {c : ℝ} (hc : 1 ≤ c) :
    1 - sgdasOptStepsize A c * A.minSingularValue ^ 2 *
        (2 - sgdasOptStepsize A c * c * A.minSingularValue ^ 2) =
      1 - (4 / c) * (‖A‖ ^ 2 * A.minSingularValue ^ 2) /
        (‖A‖ ^ 2 + A.minSingularValue ^ 2) ^ 2 ∧
    1 - sgdasOptStepsize A c * ‖A‖ ^ 2 * (2 - sgdasOptStepsize A c * c * ‖A‖ ^ 2) =
      1 - (4 / c) * (‖A‖ ^ 2 * A.minSingularValue ^ 2) /
        (‖A‖ ^ 2 + A.minSingularValue ^ 2) ^ 2 := by
  have hc_ne : c ≠ 0 := by linarith
  have hsum : ‖A‖ ^ 2 + A.minSingularValue ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hA)) (sq_nonneg _)).ne'
  rw [sgdasOptStepsize_def]
  constructor <;> · field_simp [hc_ne, hsum]; ring

/-- Exact spectral radius achieved by `sgdasOptStepsize` when `A ≠ 0` and `1 ≤ c`. -/
theorem spectralRadius_sgdasStepMatrix_optStepsize {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (hA : A ≠ 0) {c : ℝ} (hc : 1 ≤ c) :
    (isHermitian_sgdasStepMatrix A (sgdasOptStepsize A c) c).spectralRadius =
      1 - (4 / c) * (‖A‖ ^ 2 * A.minSingularValue ^ 2) /
        (‖A‖ ^ 2 + A.minSingularValue ^ 2) ^ 2 := by
  rw [spectralRadius_sgdasStepMatrix_eq_max A (sgdasOptStepsize A c) hc]
  obtain ⟨h1, h2⟩ := sgdasOptStepsize_endpoint_eq hA hc
  rw [h1, h2, max_self]

/-- Condition-number form of the optimal SGDAS spectral radius when `0 < A.minSingularValue`:
`1 - (4 / c) * κ / (κ + 1) ^ 2` with `κ = ‖A‖ ^ 2 / A.minSingularValue ^ 2`. -/
theorem spectralRadius_sgdasStepMatrix_optStepsize_cond {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : 0 < A.minSingularValue) {c : ℝ} (hc : 1 ≤ c) :
    let κ := ‖A‖ ^ 2 / A.minSingularValue ^ 2
    (isHermitian_sgdasStepMatrix A (sgdasOptStepsize A c) c).spectralRadius =
      1 - (4 / c) * κ / (κ + 1) ^ 2 := by
  dsimp only
  rw [spectralRadius_sgdasStepMatrix_optStepsize A (fun h0 ↦ by simp [h0] at hA) hc]
  have hσ_ne : A.minSingularValue ≠ 0 := hA.ne'
  have hsum_ne : ‖A‖ ^ 2 + A.minSingularValue ^ 2 ≠ 0 := by positivity
  have hκ_ne : ‖A‖ ^ 2 / A.minSingularValue ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hσ_ne, hsum_ne, hκ_ne]

/-- When `0 < A.minSingularValue` and `1 ≤ c`, `sgdasOptStepsize A c ∈ (0, 2 / (c * ‖A‖ ^ 2))`.
-/
theorem sgdasOptStepsize_mem_Ioo {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : 0 < A.minSingularValue) {c : ℝ} (hc : 1 ≤ c) :
    0 < sgdasOptStepsize A c ∧ sgdasOptStepsize A c < 2 / (c * ‖A‖ ^ 2) := by
  have hc_pos : 0 < c := by linarith
  have hσ_sq : 0 < A.minSingularValue ^ 2 := sq_pos_of_pos hA
  have hnorm_sq : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (hA.trans_le A.minSingularValue_le_opNorm)
  rw [sgdasOptStepsize_def]
  exact ⟨div_pos two_pos (mul_pos hc_pos (add_pos hnorm_sq hσ_sq)),
    div_lt_div_of_pos_left two_pos (mul_pos hc_pos hnorm_sq)
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hσ_sq) hc_pos)⟩

/-- When `[NeZero d]`, `1 ≤ c`, and `0 < A.minSingularValue`, the optimal stepsize yields spectral
radius strictly less than `1`. -/
theorem spectralRadius_sgdasStepMatrix_optStepsize_lt_one {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : 0 < A.minSingularValue) {c : ℝ} (hc : 1 ≤ c) :
    (isHermitian_sgdasStepMatrix A (sgdasOptStepsize A c) c).spectralRadius < 1 := by
  rw [spectralRadius_sgdasStepMatrix_optStepsize A (fun h0 ↦ by simp [h0] at hA) hc]
  have hc_pos : 0 < c := by linarith
  have hnorm_pos : 0 < ‖A‖ := hA.trans_le A.minSingularValue_le_opNorm
  linarith [div_pos (by positivity : 0 < (4 / c) * (‖A‖ ^ 2 * A.minSingularValue ^ 2))
    (by positivity : 0 < (‖A‖ ^ 2 + A.minSingularValue ^ 2) ^ 2)]

/-- **Minimax optimality of `sgdasOptStepsize`**: for `[NeZero d]`, `A ≠ 0`, and `1 ≤ c`,
`sgdasOptStepsize A c` minimizes `ρ(sgdasStepMatrix A τ c)` over all `τ : ℝ`. -/
theorem spectralRadius_sgdasStepMatrix_optStepsize_le {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (hA : A ≠ 0) {c : ℝ} (hc : 1 ≤ c) (τ : ℝ) :
    (isHermitian_sgdasStepMatrix A (sgdasOptStepsize A c) c).spectralRadius ≤
      (isHermitian_sgdasStepMatrix A τ c).spectralRadius := by
  rw [spectralRadius_sgdasStepMatrix_eq_max A (sgdasOptStepsize A c) hc,
    spectralRadius_sgdasStepMatrix_eq_max A τ hc]
  set μmin := A.minSingularValue ^ 2; set μmax := ‖A‖ ^ 2; set τstar := sgdasOptStepsize A c
  have hμ_le : μmin ≤ μmax :=
    pow_le_pow_left₀ A.minSingularValue_nonneg A.minSingularValue_le_opNorm 2
  have hc_pos : 0 < c := by linarith
  obtain ⟨hstar1, hstar2⟩ := sgdasOptStepsize_endpoint_eq hA hc
  have hstar_eq : 1 - τstar * μmin * (2 - τstar * c * μmin) =
      1 - τstar * μmax * (2 - τstar * c * μmax) := hstar1.trans hstar2.symm
  by_cases hmin0 : μmin = 0
  · have hleft : 1 - τstar * μmin * (2 - τstar * c * μmin) = 1 := by simp [μmin, hmin0]
    rw [← hstar_eq, max_self, hleft]; refine le_max_of_le_left ?_; simp [μmin, hmin0]
  · rw [hstar_eq, max_self]
    have hμmin_pos : 0 < μmin := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hmin0)
    have hsum_pos : 0 < μmax + μmin := add_pos (hμmin_pos.trans_le hμ_le) hμmin_pos
    rcases le_or_gt τ τstar with hle | hgt
    · refine le_max_of_le_left ?_
      have hbd : τstar * c * μmin ≤ 1 := by
        rw [show τstar * c * μmin = (2 * μmin) / (μmax + μmin) by
          change (2 / (c * (μmax + μmin))) * c * μmin = _
          field_simp [hc_pos.ne', hsum_pos.ne']]
        exact (div_le_one hsum_pos).mpr (by linarith)
      have hfac2 : 0 ≤ 2 - (τ + τstar) * c * μmin := by
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : τ + τstar ≤ 2 * τstar)
          (mul_nonneg hc_pos.le hμmin_pos.le)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hμmin_pos.le) hfac2]
    · refine le_max_of_le_right ?_
      have hbd : 1 ≤ τstar * c * μmax := by
        rw [show τstar * c * μmax = (2 * μmax) / (μmax + μmin) by
          change (2 / (c * (μmax + μmin))) * c * μmax = _
          field_simp [hc_pos.ne', hsum_pos.ne']]
        exact (one_le_div hsum_pos).mpr (by linarith)
      have hμmax_pos := hμmin_pos.trans_le hμ_le
      have hfac2 : 0 ≤ (τ + τstar) * c * μmax - 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 * τstar ≤ τ + τstar)
          (mul_nonneg hc_pos.le hμmax_pos.le)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hgt.le) hμmax_pos.le) hfac2]

end StepMatrix

section AlgorithmAndIntegrability

private lemma norm_toEuclideanLin_le_l2_opNorm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.l2_opNorm_mulVec x; change ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ at h; exact h

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (u w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h2 : (‖u‖ + ‖w‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u w) 2).trans h2

private lemma sq_norm_toEuclideanLin_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  calc ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2_opNorm A x) 2
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by ring

/-- One step of Stochastic Gradient Descent with Adjoint Sampling (SGDAS):
`v - (τ * ⟪A v - b, A x⟫) • x`. -/
def sgdasStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - (τ * ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ) • x

/-- Definitional expansion of `sgdasStep`. -/
theorem sgdasStep_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℝ) :
    sgdasStep A b τ =
      fun v x ↦ v - (τ * ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ) • x := by rfl

/-- Evaluation of `sgdasStep`. -/
@[simp, grind =]
theorem sgdasStep_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    sgdasStep A b τ v x =
      v - (τ * ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ) • x := by rfl

/-- Joint continuity of `Function.uncurry (sgdasStep A b τ)` on `(v, x)`. -/
theorem continuous_sgdasStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    Continuous (Function.uncurry (sgdasStep A b τ)) := by
  have hA : Continuous A.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hinner : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪A.toEuclideanLin p.1 - b, A.toEuclideanLin p.2⟫_ℝ) :=
    ((hA.comp continuous_fst).sub continuous_const).inner (hA.comp continuous_snd)
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    p.1 - (τ * ⟪A.toEuclideanLin p.1 - b, A.toEuclideanLin p.2⟫_ℝ) • p.2)
  exact continuous_fst.sub ((continuous_const.mul hinner).smul continuous_snd)

/-- Joint Borel measurability of `Function.uncurry (sgdasStep A b τ)` on `(v, x)`. -/
theorem measurable_sgdasStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    Measurable (Function.uncurry (sgdasStep A b τ)) :=
  (continuous_sgdasStep A b τ).measurable

/-- Factorized quartic-in-`x`, quadratic-in-`v` norm-squared growth bound for `sgdasStep`. -/
theorem sq_norm_sgdasStep_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖sgdasStep A b τ v x‖ ^ 2 ≤
      ((2 + 4 * τ ^ 2 * ‖A‖ ^ 4) * ‖v‖ ^ 2 + 4 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2) *
        (‖x‖ ^ 4 + 1) := by
  rw [sgdasStep_apply]
  set s := τ * ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ
  have htri := norm_sub_sq_le_two v (s • x)
  have hres : ‖A.toEuclideanLin v - b‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
    (norm_sub_sq_le_two (A.toEuclideanLin v) b).trans (by linarith [sq_norm_toEuclideanLin_le A v])
  have hcs : ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ ^ 2 ≤
      ‖A.toEuclideanLin v - b‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hsx : ‖s • x‖ ^ 2 ≤
      (2 * τ ^ 2 * ‖A‖ ^ 4 * ‖v‖ ^ 2 + 2 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2) * ‖x‖ ^ 4 := by
    have hstep1 : ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2 ≤
        (2 * ‖A‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖b‖ ^ 2) * (‖A‖ ^ 2 * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by
      gcongr; exact hcs.trans (mul_le_mul hres (sq_norm_toEuclideanLin_le A x) (sq_nonneg _)
        (by positivity))
    calc ‖s • x‖ ^ 2 = τ ^ 2 * (⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; simp [s, mul_pow]; ring
      _ ≤ τ ^ 2 * ((2 * ‖A‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖b‖ ^ 2) * (‖A‖ ^ 2 * ‖x‖ ^ 2) * ‖x‖ ^ 2) := by
          gcongr
      _ = (2 * τ ^ 2 * ‖A‖ ^ 4 * ‖v‖ ^ 2 + 2 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2) * ‖x‖ ^ 4 := by ring
  have h1 : 2 * ‖v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 * (‖x‖ ^ 4 + 1) := by
    nlinarith [pow_nonneg (norm_nonneg x) 4]
  have h2 : 2 * ‖s • x‖ ^ 2 ≤
      (4 * τ ^ 2 * ‖A‖ ^ 4 * ‖v‖ ^ 2 + 4 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2) * (‖x‖ ^ 4 + 1) :=
    (by linarith : 2 * ‖s • x‖ ^ 2 ≤
      (4 * τ ^ 2 * ‖A‖ ^ 4 * ‖v‖ ^ 2 + 4 * τ ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2) * ‖x‖ ^ 4).trans
      (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg x) 4]) (by positivity))
  linarith

/-- Stochastic trajectory generated by Algorithm 1 (SGDAS) with stepsizes `τ : ℕ → ℝ`, initial
iterate `v₀`, and i.i.d. directions `X : ℕ → Ω → EuclideanSpace ℝ (Fin d)`. -/
def sgdasIter {Ω : Type*} {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
  seqIter (fun j v x ↦ sgdasStep A b (τ j) v x) v₀ X

/-- Definitional expansion of `sgdasIter`. -/
theorem sgdasIter_def {Ω : Type*} {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    sgdasIter A b τ v₀ X = seqIter (fun j v x ↦ sgdasStep A b (τ j) v x) v₀ X := by rfl

@[simp, grind =]
theorem sgdasIter_zero {Ω : Type*} {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sgdasIter A b τ v₀ X 0 ω = v₀ := by
  rw [sgdasIter_def, seqIter_zero]

@[simp, grind =]
theorem sgdasIter_succ {Ω : Type*} {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    sgdasIter A b τ v₀ X (k + 1) ω =
      sgdasStep A b (τ k) (sgdasIter A b τ v₀ X k ω) (X k ω) := by
  rw [sgdasIter_def, seqIter_succ]

/-- Under `IsIsotropicSampling μ c`, `x ↦ ‖x‖ ^ 4 + 1` is integrable with respect to `μ`. -/
theorem integrable_norm_pow_four_add_one {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) [IsIsotropicSampling μ c] :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4 + 1) μ :=
  (IsIsotropicSampling.integrable_norm_pow_four μ c).add (integrable_const _)

/-- Almost-everywhere measurability of `sgdasIter A b τ v₀ X k`. -/
theorem aemeasurable_sgdasIter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    AEMeasurable (sgdasIter A b τ v₀ X k) P := by
  rw [sgdasIter_def]; exact aemeasurable_seqIter hX (fun j ↦ measurable_sgdasStep A b (τ j)) v₀ k

/-- Every SGDAS iterate `sgdasIter A b τ v₀ X k` lies in `L²(P)` under `IsIsotropicSampling μ c`.
-/
theorem memLp_two_sgdasIter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MemLp (sgdasIter A b τ v₀ X k) 2 P := by
  rw [sgdasIter_def]
  refine memLp_two_seqIter_of_sq_bound hind hX (fun j ↦ measurable_sgdasStep A b (τ j)) v₀
    (integrable_norm_pow_four_add_one μ c) (fun j ↦ ?_) k
  exact ⟨2 + 4 * (τ j) ^ 2 * ‖A‖ ^ 4, 4 * (τ j) ^ 2 * ‖A‖ ^ 2 * ‖b‖ ^ 2,
    by positivity, by positivity, fun v x ↦ sq_norm_sgdasStep_le A b (τ j) v x⟩

/-- Integrability of `‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2` under `P`. -/
theorem integrable_sq_sub_sgdasIter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ v_hat : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun ω ↦ ‖sgdasIter A b τ v₀ X k ω - v_hat‖ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  exact ((memLp_two_sgdasIter μ c hind hX A b τ v₀ k).sub (memLp_const v_hat)).norm.integrable_sq

/-- Integrability of the squared residual `‖A (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2` under `P`. -/
theorem integrable_sq_residual_sgdasIter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun ω ↦ ‖A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b‖ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let TA := A.toEuclideanLin.toContinuousLinearMap
  exact ((TA.comp_memLp' (memLp_two_sgdasIter μ c hind hX A b τ v₀ k)).sub
    (memLp_const b)).norm.integrable_sq

/-- Integrability of the squared normal-equation residual
`‖Aᵀ (A (sgdasIter A b τ v₀ X k ω) - b)‖ ^ 2` under `P`. -/
theorem integrable_sq_normal_residual_sgdasIter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (sgdasIter A b τ v₀ X k ω) - b)‖ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let TA := A.toEuclideanLin.toContinuousLinearMap
  let TAT := Aᵀ.toEuclideanLin.toContinuousLinearMap
  exact (TAT.comp_memLp' ((TA.comp_memLp' (memLp_two_sgdasIter μ c hind hX A b τ v₀ k)).sub
    (memLp_const b))).norm.integrable_sq

/-- Fubini disintegration comparison for one SGDAS step at iteration `k`: if
`0 ≤ φ v x ≤ (D₁ * ‖v‖² + D₂) * (‖x‖⁴ + 1)` and `∫ x, φ v x ∂μ ≤ ψ v`, then
`E_P[φ (v^k, X_k)] ≤ E_P[ψ (v^k)]`. -/
theorem integral_sgdasIter_succ_mono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous (Function.uncurry φ)) {D₁ D₂ : ℝ}
    (hbound : ∀ v x, 0 ≤ φ v x ∧ φ v x ≤ (D₁ * ‖v‖ ^ 2 + D₂) * (‖x‖ ^ 4 + 1))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_int : Integrable (fun ω ↦ ψ (sgdasIter A b τ v₀ X k ω)) P)
    (hstep_le : ∀ v, ∫ x, φ v x ∂μ ≤ ψ v) :
    ∫ ω, φ (sgdasIter A b τ v₀ X k ω) (X k ω) ∂P ≤
      ∫ ω, ψ (sgdasIter A b τ v₀ X k ω) ∂P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hV_sq : Integrable (fun ω ↦ ‖sgdasIter A b τ v₀ X k ω‖ ^ 2) P :=
    (memLp_two_sgdasIter μ c hind hX A b τ v₀ k).norm.integrable_sq
  have hprod : Integrable (Function.uncurry φ) ((P.map (sgdasIter A b τ v₀ X k)).prod μ) := by
    rw [sgdasIter_def]
    refine integrable_prod_seqIter_of_mul_bound hX (fun j ↦ measurable_sgdasStep A b (τ j)) v₀ k
      hφ_cont.aestronglyMeasurable
      (by fun_prop : Continuous fun v ↦ D₁ * ‖v‖ ^ 2 + D₂).aestronglyMeasurable
      ((hV_sq.const_mul D₁).add (integrable_const _))
      (integrable_norm_pow_four_add_one μ c) fun v x ↦ ?_
    rw [Real.norm_of_nonneg (hbound v x).1]; exact (hbound v x).2
  have hdis : ∫ ω, φ (sgdasIter A b τ v₀ X k ω) (X k ω) ∂P =
      ∫ ω, ∫ x, φ (sgdasIter A b τ v₀ X k ω) x ∂μ ∂P := by
    rw [sgdasIter_def]
    exact integral_seqIter_step_eq hind hX (fun j ↦ measurable_sgdasStep A b (τ j)) v₀ k hprod
  rw [hdis]
  exact integral_mono ((hasLaw_map (aemeasurable_sgdasIter hX A b τ v₀ k)).integrable_fun_comp
    hprod.integral_prod_left) hψ_int fun ω ↦ hstep_le (sgdasIter A b τ v₀ X k ω)

end AlgorithmAndIntegrability

end Papers.arxiv_2306_01946

end

end
