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

public import Papers.arxiv_2306_01946.RandomDescent.RefinedConvergence
public import Papers.arxiv_2306_01946.Sampling.DiscreteLaws
public import Papers.arxiv_2306_01946.SpectralEstimates.NormalAndSphere

/-!
# Coordinate Sampling Preconditioner Bounds, Leventhal–Lewis Rate, and Joint Witness

Formalization of Lemma `\label{lem:eigenvalue-estimates-M-coordinate}`, Frobenius-weighted
coordinate sampling (`frobeniusWeightedCoordPMF`), the Leventhal–Lewis contraction rate, and a
joint intended-domain non-vacuity witness in Section 3.2 of `arXiv:2306.01946v2`:

1. **Random coordinate vector bounds**:
   `M = d⁻¹ • diagonal (‖a_j‖⁻²)` for `coordVecMeasure d` and the Loewner sandwich
   `(d * max_j ‖a_j‖²)⁻¹ • I_d ≤ M ≤ (d * min_j ‖a_j‖²)⁻¹ • I_d` under `∀ j, a_j ≠ 0`.
2. **Weighted coordinate sampling and Leventhal–Lewis contraction**:
   `M = diagonal (p_j * ‖a_j‖⁻²)` for `weightedCoordVecMeasure p`, definition and API of
   `frobeniusWeightedCoordPMF A`, isotropic collapse `M = (∑ j, ‖a_j‖²)⁻¹ • I_d`, and the
   Leventhal–Lewis contraction rate `1 - σ_min⁺(A)² / (∑ j, ‖a_j‖²)`.
3. **Joint non-vacuity witness (`spectralEstimates_joint_witness`)**: non-diagonal `4 × 3`
   full-column-rank matrix `A` jointly satisfying all main spectral estimates simultaneously.

## Main declarations

- **Coordinate estimates**: `integrable_rdPrecondMatrix_weightedCoordVecMeasure`,
  `rdPrecondMatrix_weightedCoordVecMeasure_eq_ite`, `rdPrecondMatrix_weightedCoordVecMeasure`,
  `rdPrecondMatrix_coordVecMeasure`, `rdPrecondMatrix_coordVecMeasure_sandwich`.
- **Frobenius-weighted & Leventhal–Lewis**: `frobenius_weights_sum_eq_one`,
  `frobeniusWeightedCoordPMF`, `frobeniusWeightedCoordPMF_def`,
  `frobeniusWeightedCoordPMF_apply_of_ne_zero`, `toReal_frobeniusWeightedCoordPMF_of_ne_zero`,
  `sum_sq_norm_col_eq_sum_sq_entries`, `frobenius_norm_sq_eq_sum_sq_norm_col`,
  `rdPrecondMatrix_frobeniusWeightedCoordPMF`,
  `integral_norm_toEuclideanLin_rdStep_sub_sq_le_frobeniusWeighted`,
  `leventhal_lewis_contraction_factor_mem_Ico`, `integral_sq_residual_rdIter_le_frobeniusWeighted`.
- **Witness**: `spectralEstimates_joint_witness`.

## Source correspondence (`ip_article.tex`)

- `\label{lem:eigenvalue-estimates-M-coordinate}` (lines 877–892):
  `rdPrecondMatrix_coordVecMeasure`, `rdPrecondMatrix_coordVecMeasure_sandwich`.
- Weighted coordinate sampling & Leventhal–Lewis example (lines 898–912):
  `rdPrecondMatrix_weightedCoordVecMeasure_eq_ite`, `rdPrecondMatrix_weightedCoordVecMeasure`,
  `frobeniusWeightedCoordPMF`, `rdPrecondMatrix_frobeniusWeightedCoordPMF`,
  `integral_norm_toEuclideanLin_rdStep_sub_sq_le_frobeniusWeighted`,
  `integral_sq_residual_rdIter_le_frobeniusWeighted`.

## Formalization Notes

- **Erratum 4 (`b ∈ rg A`)** & **Erratum 7 (minor guards)**:
  `\label{lem:eigenvalue-estimates-M-coordinate}` restores `I_d` on the upper bound RHS and guards
  both the diagonal formula and the sandwich with `∀ j, a_j ≠ 0`; Frobenius-weighted coordinate
  `M = ‖A‖_F⁻² I_d` also requires `∀ j, a_j ≠ 0`, while its Leventhal–Lewis contraction requires
  `A ≠ 0` and `b ∈ rg A` (without requiring `∀ j, a_j ≠ 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

section CoordinateEstimates

private lemma toEuclideanLin_single_eq_col {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (k : Fin d) :
    A.toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) = WithLp.toLp 2 (A.col k) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply]

/-- For any weighted coordinate distribution `weightedCoordVecMeasure p`, every entry of
`rdPrecondMatrix A (weightedCoordVecMeasure p)` is integrable. -/
theorem integrable_rdPrecondMatrix_weightedCoordVecMeasure {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (p : PMF (Fin d)) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2)
      (weightedCoordVecMeasure p) :=
  integrable_weightedCoordVecMeasure p _

/-- Piecewise exact diagonal formula for `rdPrecondMatrix` under weighted coordinate sampling:
whenever every supported column (`p j ≠ 0`) is nonzero, `rdPrecondMatrix A` equals
`diagonal (fun j ↦ if p j = 0 then 0 else (p j).toReal * ‖a_j‖⁻²)`. -/
theorem rdPrecondMatrix_weightedCoordVecMeasure_eq_ite {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (p : PMF (Fin d))
    (hcol : ∀ j : Fin d, p j ≠ 0 → WithLp.toLp 2 (A.col j) ≠ 0) :
    rdPrecondMatrix A (weightedCoordVecMeasure p) =
      Matrix.diagonal fun j ↦
        if p j = 0 then 0 else (p j).toReal * (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ := by
  classical
  obtain ⟨k₀, _⟩ := p.support_nonempty
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k₀).ne'
  ext i j
  rw [rdPrecondMatrix_apply, integral_weightedCoordVecMeasure]
  simp only [smul_eq_mul, PiLp.smul_apply, PiLp.single_apply, map_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    toEuclideanLin_single_eq_col, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      by_cases hp : p i = 0
      · simp [hp]
      · have hsq_ne : ‖WithLp.toLp 2 (A.col i)‖ ^ 2 ≠ 0 :=
          (sq_pos_of_pos (norm_pos_iff.mpr (hcol i hp))).ne'
        simp only [hp, ↓reduceIte]
        rw [show Real.sqrt d * Real.sqrt d = (Real.sqrt d) ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg d)]
        field_simp [hd_ne, hsq_ne]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : i = k
    · simp [hki, show j ≠ k from fun h ↦ hij (hki.trans h.symm)]
    · simp [hki]

/-- Exact diagonal formula for `rdPrecondMatrix` under weighted coordinate sampling when all
columns of `A` are nonzero:
`rdPrecondMatrix A (weightedCoordVecMeasure p) = diagonal (fun j ↦ (p j).toReal * ‖a_j‖⁻²)`. -/
theorem rdPrecondMatrix_weightedCoordVecMeasure {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (p : PMF (Fin d))
    (hcol : ∀ j : Fin d, WithLp.toLp 2 (A.col j) ≠ 0) :
    rdPrecondMatrix A (weightedCoordVecMeasure p) =
      Matrix.diagonal fun j ↦ (p j).toReal * (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ := by
  rw [rdPrecondMatrix_weightedCoordVecMeasure_eq_ite A p fun j _ ↦ hcol j]
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hp : p i = 0 <;> simp [hp]
  · simp [hij]

/-- Coordinate sampling preconditioner diagonal formula: exact diagonal formula `rdPrecondMatrix A
(coordVecMeasure d) = d⁻¹ • diagonal (fun j ↦ ‖a_j‖⁻²)` under `[NeZero d]` and column
nonvanishing `∀ j, a_j ≠ 0`. -/
theorem rdPrecondMatrix_coordVecMeasure {m d : ℕ} [NeZero d] (A : Matrix (Fin m) (Fin d) ℝ)
    (hcol : ∀ j : Fin d, WithLp.toLp 2 (A.col j) ≠ 0) :
    rdPrecondMatrix A (coordVecMeasure d) =
      (d : ℝ)⁻¹ • Matrix.diagonal fun j ↦ (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ := by
  rw [coordVecMeasure_def, rdPrecondMatrix_weightedCoordVecMeasure _ _ hcol]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Coordinate sampling preconditioner Loewner sandwich: when every column `A.col j` is nonzero, `(d
* max_j ‖a_j‖²)⁻¹ • 1 ≤ M ≤ (d * min_j ‖a_j‖²)⁻¹ • 1`. -/
theorem rdPrecondMatrix_coordVecMeasure_sandwich {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hcol : ∀ j : Fin d, WithLp.toLp 2 (A.col j) ≠ 0) :
    let a : Fin d → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (A.col j)
    ((d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖a j‖ ^ 2)⁻¹ •
        (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      rdPrecondMatrix A (coordVecMeasure d) ∧
    rdPrecondMatrix A (coordVecMeasure d) ≤
      ((d : ℝ) * Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖a j‖ ^ 2)⁻¹ •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  dsimp only
  let a : Fin d → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (A.col j)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have ha_pos (j : Fin d) : 0 < ‖a j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hcol j))
  have hsmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖a j‖ ^ 2 :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ ha_pos j
  have hM : rdPrecondMatrix A (coordVecMeasure d) =
      Matrix.diagonal fun j ↦ (d : ℝ)⁻¹ * (‖a j‖ ^ 2)⁻¹ := by
    rw [rdPrecondMatrix_coordVecMeasure A hcol]; ext i j; by_cases hij : i = j <;> simp [hij, a]
  have hsmul_diag (c : ℝ) :
      c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ c := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hM, hsmul_diag, hsmul_diag]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, Matrix.diagonal_sub, posSemidef_diagonal_iff]
    intro j; rw [sub_nonneg, ← mul_inv]
    exact inv_anti₀ (mul_pos hd_pos (ha_pos j))
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin d ↦ ‖a k‖ ^ 2) (Finset.mem_univ j))
        hd_pos.le)
  · rw [Matrix.le_iff, Matrix.diagonal_sub, posSemidef_diagonal_iff]
    intro j; rw [sub_nonneg, ← mul_inv]
    exact inv_anti₀ (mul_pos hd_pos hsmin_pos)
      (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun k : Fin d ↦ ‖a k‖ ^ 2) (Finset.mem_univ j))
        hd_pos.le)

end CoordinateEstimates

section FrobeniusWeightedCoordinate

private lemma sum_sq_norm_col_pos_of_ne_zero {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    (hA : A ≠ 0) : 0 < ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  have hex : ∃ i j, A i j ≠ 0 := by by_contra h0; push Not at h0; exact hA (Matrix.ext h0)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hterm_pos : 0 < ‖WithLp.toLp 2 (A.col j₀)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, by simpa [Real.norm_eq_abs] using sq_pos_iff.mpr hij⟩
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖WithLp.toLp 2 (A.col j)‖) (Finset.mem_univ j₀))

/-- Total weight sum of Frobenius-squared column norms equals `1`. -/
theorem frobenius_weights_sum_eq_one {m d : ℕ} [NeZero d] (A : Matrix (Fin m) (Fin d) ℝ) :
    (∑ j : Fin d,
      if A = 0 then (d : ℝ≥0∞)⁻¹
      else ENNReal.ofReal (‖WithLp.toLp 2 (A.col j)‖ ^ 2 /
        ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2)) = 1 := by
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d)) (ENNReal.natCast_ne_top d)
  · simp only [hA, ↓reduceIte]
    have hS_pos : 0 < ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2 :=
      sum_sq_norm_col_pos_of_ne_zero hA
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (sq_nonneg _) hS_pos.le),
      ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one]

/-- Frobenius-squared-column-norm weighted coordinate probability mass function (`p_k = ‖a_k‖² /
∑ j, ‖a_j‖²` when `A ≠ 0`, falling back to uniform `(d : ℝ≥0∞)⁻¹` when `A = 0`). -/
def frobeniusWeightedCoordPMF {m d : ℕ} [NeZero d] (A : Matrix (Fin m) (Fin d) ℝ) : PMF (Fin d) :=
  PMF.ofFintype (fun j : Fin d ↦
    if A = 0 then (d : ℝ≥0∞)⁻¹
    else ENNReal.ofReal (‖WithLp.toLp 2 (A.col j)‖ ^ 2 /
      ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2)) (frobenius_weights_sum_eq_one A)

/-- Definitional characterization of `frobeniusWeightedCoordPMF` by its mass function. -/
theorem frobeniusWeightedCoordPMF_def {m d : ℕ} [NeZero d] (A : Matrix (Fin m) (Fin d) ℝ)
    (j : Fin d) :
    frobeniusWeightedCoordPMF A j =
      if A = 0 then (d : ℝ≥0∞)⁻¹
      else ENNReal.ofReal (‖WithLp.toLp 2 (A.col j)‖ ^ 2 /
        ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2) :=
  PMF.ofFintype_apply _ j

/-- Evaluation of `frobeniusWeightedCoordPMF A` when `A ≠ 0`. -/
theorem frobeniusWeightedCoordPMF_apply_of_ne_zero {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0) (j : Fin d) :
    frobeniusWeightedCoordPMF A j =
      ENNReal.ofReal (‖WithLp.toLp 2 (A.col j)‖ ^ 2 /
        ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2) := by
  simp [frobeniusWeightedCoordPMF_def, hA]

/-- Real probability value `(frobeniusWeightedCoordPMF A j).toReal` when `A ≠ 0`. -/
theorem toReal_frobeniusWeightedCoordPMF_of_ne_zero {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0) (j : Fin d) :
    (frobeniusWeightedCoordPMF A j).toReal =
      ‖WithLp.toLp 2 (A.col j)‖ ^ 2 / ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2 := by
  rw [frobeniusWeightedCoordPMF_apply_of_ne_zero hA j, ENNReal.toReal_ofReal]
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sum of squared column norms equals the sum of all squared matrix entries `∑ i, ∑ j, A i j ^ 2`.
-/
theorem sum_sq_norm_col_eq_sum_sq_entries {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin d, A i j ^ 2 := by
  have hcol (j : Fin d) : ‖WithLp.toLp 2 (A.col j)‖ ^ 2 = ∑ i : Fin m, A i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  simp_rw [hcol]; exact Finset.sum_comm

section FrobeniusNormBridge
open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm `‖A‖ ^ 2` (in `Matrix.Norms.Frobenius` scope) equals the sum of
squared Euclidean column norms `∑ j, ‖WithLp.toLp 2 (A.col j)‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq_norm_col {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt (by positivity), sum_sq_norm_col_eq_sum_sq_entries]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]

end FrobeniusNormBridge

private lemma ne_zero_of_forall_col_ne_zero {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hcol : ∀ j : Fin d, WithLp.toLp 2 (A.col j) ≠ 0) :
    A ≠ 0 := fun hA ↦ hcol ⟨0, NeZero.pos d⟩ (by ext i; simp [hA])

/-- Under `[NeZero d]` and column nonvanishing `∀ j, a_j ≠ 0`, Frobenius-weighted coordinate
sampling yields the isotropic preconditioning matrix
`rdPrecondMatrix A (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) = (∑ j, ‖a_j‖²)⁻¹ • I_d`.
-/
theorem rdPrecondMatrix_frobeniusWeightedCoordPMF {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hcol : ∀ j : Fin d, WithLp.toLp 2 (A.col j) ≠ 0) :
    rdPrecondMatrix A (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) =
      (∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hA : A ≠ 0 := ne_zero_of_forall_col_ne_zero hcol
  rw [rdPrecondMatrix_weightedCoordVecMeasure A _ hcol]
  ext i j; by_cases hij : i = j
  · subst hij
    have hnorm_ne : ‖WithLp.toLp 2 (A.col i)‖ ^ 2 ≠ 0 :=
      (sq_pos_of_pos (norm_pos_iff.mpr (hcol i))).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    rw [toReal_frobeniusWeightedCoordPMF_of_ne_zero hA i, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ hnorm_ne, one_mul]
  · simp [hij]

private lemma inner_transpose_rdPrecondMatrix_frobeniusWeightedCoordPMF {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0) (r : EuclideanSpace ℝ (Fin m)) :
    ⟪Aᵀ.toEuclideanLin r,
      (rdPrecondMatrix A (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A))).toEuclideanLin
        (Aᵀ.toEuclideanLin r)⟫_ℝ =
      ‖Aᵀ.toEuclideanLin r‖ ^ 2 / ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  set S := ∑ k : Fin d, ‖WithLp.toLp 2 (A.col k)‖ ^ 2
  set u := Aᵀ.toEuclideanLin r
  have hsupp (j : Fin d) (hp : frobeniusWeightedCoordPMF A j ≠ 0) :
      WithLp.toLp 2 (A.col j) ≠ 0 := fun hcol0 ↦ hp (by
    rw [frobeniusWeightedCoordPMF_apply_of_ne_zero hA j, hcol0, norm_zero, zero_pow two_ne_zero,
      zero_div, ENNReal.ofReal_zero])
  rw [rdPrecondMatrix_weightedCoordVecMeasure_eq_ite A _ hsupp, PiLp.inner_apply]
  have hterm (j : Fin d) :
      (if frobeniusWeightedCoordPMF A j = 0 then 0 else
        (frobeniusWeightedCoordPMF A j).toReal * (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹) *
        u j * u j = u j ^ 2 * S⁻¹ := by
    by_cases hp : frobeniusWeightedCoordPMF A j = 0
    · have hcol0 : WithLp.toLp 2 (A.col j) = 0 := by
        by_contra hne
        have hpos : 0 < ‖WithLp.toLp 2 (A.col j)‖ ^ 2 / S :=
          div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (sum_sq_norm_col_pos_of_ne_zero hA)
        exact (ENNReal.ofReal_pos.mpr hpos).ne'
          (by rw [← frobeniusWeightedCoordPMF_apply_of_ne_zero hA j, hp])
      have hu0 : u j = 0 := by
        simp only [u, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_transpose, vecMul,
          dotProduct]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hij : A i j = 0 := by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hcol0
          simp [hij]
      simp [hp, hu0]
    · have hnorm_ne : ‖WithLp.toLp 2 (A.col j)‖ ^ 2 ≠ 0 :=
        (sq_pos_of_pos (norm_pos_iff.mpr (hsupp j hp))).ne'
      simp only [hp, ↓reduceIte, toReal_frobeniusWeightedCoordPMF_of_ne_zero hA j, div_eq_mul_inv]
      calc ‖WithLp.toLp 2 (A.col j)‖ ^ 2 * S⁻¹ * (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹ *
            u j * u j
          = (‖WithLp.toLp 2 (A.col j)‖ ^ 2 * (‖WithLp.toLp 2 (A.col j)‖ ^ 2)⁻¹) *
              (u j ^ 2 * S⁻¹) := by ring
        _ = u j ^ 2 * S⁻¹ := by rw [mul_inv_cancel₀ hnorm_ne, one_mul]
  have hcoord (j : Fin d) :
      (Matrix.diagonal fun k ↦ if frobeniusWeightedCoordPMF A k = 0 then 0 else
        (frobeniusWeightedCoordPMF A k).toReal *
          (‖WithLp.toLp 2 (A.col k)‖ ^ 2)⁻¹).toEuclideanLin u j * u j = u j ^ 2 * S⁻¹ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_diagonal]
    exact hterm j
  simp_rw [RCLike.inner_apply, conj_trivial, hcoord, ← Finset.sum_mul]
  rw [div_eq_mul_inv, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]

/-- One-step Leventhal–Lewis contraction estimate for Random Descent with Frobenius-weighted
coordinate sampling: for `A ≠ 0` and `b ∈ LinearMap.range A.toEuclideanLin`, `E[‖A (rdStep A b v
x) - b‖²] ≤ (1 - σ_min^+(A)² / ∑ j, ‖a_j‖²) * ‖A v - b‖²` without requiring every column of `A`
to be nonzero. -/
theorem integral_norm_toEuclideanLin_rdStep_sub_sq_le_frobeniusWeighted {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2
        ∂weightedCoordVecMeasure (frobeniusWeightedCoordPMF A) ≤
      (1 - A.minPosSingularValue ^ 2 / ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2) *
        ‖A.toEuclideanLin v - b‖ ^ 2 := by
  rw [integral_norm_toEuclideanLin_rdStep_sub_sq_eq A b _
    (integrable_rdPrecondMatrix_weightedCoordVecMeasure A (frobeniusWeightedCoordPMF A)),
    inner_transpose_rdPrecondMatrix_frobeniusWeightedCoordPMF hA]
  have hcoerc := sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range A
    (Submodule.sub_mem _ (LinearMap.mem_range_self _ v) hb)
  have hdiv := div_le_div_of_nonneg_right hcoerc (sum_sq_norm_col_pos_of_ne_zero hA).le
  linarith [show (A.minPosSingularValue ^ 2 * ‖A.toEuclideanLin v - b‖ ^ 2) /
        ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 =
      (A.minPosSingularValue ^ 2 / ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2) *
        ‖A.toEuclideanLin v - b‖ ^ 2 by ring]

/-- Bounds `0 ≤ 1 - σ_min⁺(A)² / (∑ j, ‖a_j‖²) < 1` for the Leventhal–Lewis contraction factor
whenever `A ≠ 0`. -/
theorem leventhal_lewis_contraction_factor_mem_Ico {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (hA : A ≠ 0) :
    0 ≤ 1 - A.minPosSingularValue ^ 2 / ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 ∧
      1 - A.minPosSingularValue ^ 2 / ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 < 1 := by
  have : NeZero d := ⟨fun hd0 ↦ by subst hd0; exact hA (Matrix.ext fun _ j ↦ Fin.elim0 j)⟩
  have hS_pos : 0 < ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 :=
    sum_sq_norm_col_pos_of_ne_zero hA
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h0; push Not at h0; exact hA (Matrix.ext h0)
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
  have hAv_pos : 0 < ‖A.toEuclideanLin v‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦ hij <| by
    simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i₀) h0) 2
  have hstep := integral_norm_toEuclideanLin_rdStep_sub_sq_le_frobeniusWeighted hA 0
    (Submodule.zero_mem _) v
  simp only [sub_zero] at hstep
  exact ⟨nonneg_of_mul_nonneg_left ((integral_nonneg fun _ ↦ sq_nonneg _).trans hstep) hAv_pos,
    sub_lt_self 1 (div_pos (sq_pos_of_pos (A.minPosSingularValue_pos_iff.mpr hA)) hS_pos)⟩

/-- Multi-step Leventhal–Lewis linear residual contraction estimate for Random Descent with
Frobenius-weighted coordinate sampling. -/
theorem integral_sq_residual_rdIter_le_frobeniusWeighted {m d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) P)
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P ≤
      (1 - A.minPosSingularValue ^ 2 / ∑ j : Fin d, ‖WithLp.toLp 2 (A.col j)‖ ^ 2) ^ k *
        ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hstep (j : ℕ) :
      ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X (j + 1) ω) - b‖ ^ 2 ∂P ≤
        (1 - A.minPosSingularValue ^ 2 / ∑ i : Fin d, ‖WithLp.toLp 2 (A.col i)‖ ^ 2) *
          ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X j ω) - b‖ ^ 2 ∂P := by
    have heq := integral_sq_residual_rdIter_succ_eq A b v₀
      (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) hind hX
      (integrable_rdPrecondMatrix_weightedCoordVecMeasure A (frobeniusWeightedCoordPMF A)) j
    simp_rw [inner_transpose_rdPrecondMatrix_frobeniusWeightedCoordPMF hA] at heq
    have h1 := integrable_sq_residual_rdIter A b v₀ hX j
    have h2 := (integrable_sq_normal_residual_rdIter A b v₀ hX j).div_const
      (∑ i : Fin d, ‖WithLp.toLp 2 (A.col i)‖ ^ 2)
    have hint := integral_mono (h1.const_mul
        (A.minPosSingularValue ^ 2 / ∑ i : Fin d, ‖WithLp.toLp 2 (A.col i)‖ ^ 2)) h2
      fun ω ↦ by
        have hcoerc := sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range A
          (Submodule.sub_mem _ (LinearMap.mem_range_self _ (rdIter A b v₀ X j ω)) hb)
        simpa only [div_mul_eq_mul_div] using
          div_le_div_of_nonneg_right hcoerc (sum_sq_norm_col_pos_of_ne_zero hA).le
    rw [integral_const_mul] at hint
    linarith
  simpa only [rdIter_zero, integral_const, probReal_univ, one_smul] using le_pow_mul_of_step_le
    (a := fun j ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X j ω) - b‖ ^ 2 ∂P)
    (leventhal_lewis_contraction_factor_mem_Ico A hA).1 hstep k

end FrobeniusWeightedCoordinate

section Witness

private lemma spectrum_eq_range_of_orthogonal_diag {d : ℕ}
    {G U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ orthogonalGroup (Fin d) ℝ)
    {lam : Fin d → ℝ} (hG : G = U * diagonal lam * Uᵀ) :
    spectrum ℝ G = Set.range lam := by
  have hoff (i j : Fin d) (hij : i ≠ j) : (Uᵀ * G * U) i j = 0 := by
    have hUTU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
    have hconj : Uᵀ * G * U = diagonal lam := by
      calc
        Uᵀ * G * U = (Uᵀ * U) * diagonal lam * (Uᵀ * U) := by
          rw [hG]; simp only [Matrix.mul_assoc]
        _ = diagonal lam := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
    rw [hconj, diagonal_apply_ne _ hij]
  have h1 := (eq_mul_diagonal_transpose_of_offDiag_eq_zero hU hoff).2.2.2
  have hdiag_val (i : Fin d) : U.col i ⬝ᵥ G *ᵥ U.col i = lam i := by
    have hdot : U.col i ⬝ᵥ U.col i = 1 := by
      have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU) i) i
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct,
        Matrix.col_apply] using h
    rw [mulVec_orthogonal_col_eq_smul hU lam hG i, dotProduct_smul, smul_eq_mul, hdot, mul_one]
  simpa [funext hdiag_val] using h1

/-- **Joint intended-domain non-vacuity witness**: on the non-diagonal `4 × 3` full-column-rank
matrix `A = Matrix.of ![![2, 1, 2], ![-4, 4, 2], ![3, 6, -6], ![4, 8, -8]]` (`m = 4 > d = 3 > 2`)
with orthogonal eigenbasis `U = (1 / 3) • Matrix.of ![![2, -2, 1], ![1, 2, 2], ![2, 1, -2]]`
and eigenvalues `lam = ![9, 36, 225]`, ALL main theorems (`prop:expectation-M-AMA`,
`lem:ev-estimates-M-normal-dist` for both `stdGaussian` and `scaledSphereMeasure 3`,
`lem:eigenvalue-estimates-M-coordinate`, and `frobeniusWeightedCoordPMF`) are jointly satisfied
with `A.minSingularValue ^ 2 = 9`, `‖A‖ ^ 2 = 225`, and `∑ j, ‖a_j‖ ^ 2 = 270`. -/
theorem spectralEstimates_joint_witness :
    let A : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![2, 1, 2], ![-4, 4, 2], ![3, 6, -6], ![4, 8, -8]]
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 3 : ℝ) • Matrix.of ![![2, -2, 1], ![1, 2, 2], ![2, 1, -2]]
    let lam : Fin 3 → ℝ := ![9, 36, 225]
    let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 (U.col i)
    let mu : Fin 3 → ℝ := fun i ↦
      ∫ x, ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin 3, lam j * ⟪u j, x⟫_ℝ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 3))
    let a : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j ↦ WithLp.toLp 2 (A.col j)
    2 < 3 ∧ 3 < 4 ∧
      U ∈ orthogonalGroup (Fin 3) ℝ ∧
      (∀ j : Fin 3, 0 < lam j) ∧
      Aᵀ * A = U * diagonal lam * Uᵀ ∧
      Function.Injective A.toEuclideanLin ∧
      (∀ j : Fin 3, a j ≠ 0) ∧
      A.minSingularValue ^ 2 = 9 ∧
      ‖A‖ ^ 2 = 225 ∧
      (∑ j : Fin 3, ‖a j‖ ^ 2 = 270) ∧
      rdPrecondMatrix A (scaledSphereMeasure 3) =
        rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin 3))) ∧
      ((3 : ℝ) * ‖A‖ ^ 2)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
        rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin 3))) ∧
      rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin 3))) ≤
        ((3 : ℝ) * A.minSingularValue ^ 2)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      A * rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin 3))) * Aᵀ ≤
        ((3 : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2)) •
          (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin 3))) = U * diagonal mu * Uᵀ ∧
      (∀ i : Fin 3,
        (2 * ∑ j : Fin 3, lam j)⁻¹ * (Real.Gamma (3 / 2) / Real.Gamma ((3 + 1) / 2)) ≤ mu i) ∧
      (∀ i : Fin 3,
        mu i ≤ (3 * (∏ j : Fin 3, lam j) ^ ((3 : ℝ)⁻¹))⁻¹ *
          Real.pi ^ (-(3 : ℝ) / 2) * Real.Gamma (3 / 2 - 3⁻¹) *
          Real.Gamma (1 / 2 - 3⁻¹) ^ 2) ∧
      rdPrecondMatrix A (coordVecMeasure 3) =
        ((3 : ℝ)⁻¹ • Matrix.diagonal fun j ↦ (‖a j‖ ^ 2)⁻¹) ∧
      ((3 : ℝ) * 117)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
        rdPrecondMatrix A (coordVecMeasure 3) ∧
      rdPrecondMatrix A (coordVecMeasure 3) ≤
        ((3 : ℝ) * 45)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      rdPrecondMatrix A (weightedCoordVecMeasure (frobeniusWeightedCoordPMF A)) =
        (270 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (0 ≤ 1 - A.minPosSingularValue ^ 2 / ∑ j : Fin 3, ‖a j‖ ^ 2 ∧
        1 - A.minPosSingularValue ^ 2 / ∑ j : Fin 3, ‖a j‖ ^ 2 < 1) := by
  dsimp only
  let A : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![2, 1, 2], ![-4, 4, 2], ![3, 6, -6], ![4, 8, -8]]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 3 : ℝ) • Matrix.of ![![2, -2, 1], ![1, 2, 2], ![2, 1, -2]]
  let lam : Fin 3 → ℝ := ![9, 36, 225]
  let a : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j ↦ WithLp.toLp 2 (A.col j)
  have hU_mem : U ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hlam : ∀ j : Fin 3, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hATA : Aᵀ * A = U * diagonal lam * Uᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, lam, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three,
        Fin.sum_univ_four] <;> norm_num
  have hinj : Function.Injective A.toEuclideanLin := injective_of_diagonal_gram hU_mem hlam hATA
  have ha_sq : ∀ j : Fin 3, ‖a j‖ ^ 2 = ![45, 117, 108] j := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases j <;> simp [a, A, Fin.sum_univ_four, Real.norm_eq_abs] <;> norm_num
  have ha_ne : ∀ j : Fin 3, a j ≠ 0 := fun j h0 ↦ by
    have hsq := ha_sq j
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    fin_cases j <;> norm_num at hsq
  have hcol_sum : ∑ j : Fin 3, ‖a j‖ ^ 2 = 270 := by
    simp_rw [ha_sq, Fin.sum_univ_three]; norm_num
  have hG_herm := isHermitian_transpose_mul_self_real A
  have hspec_eq : Set.range hG_herm.eigenvalues = Set.range lam := by
    rw [← hG_herm.spectrum_real_eq_range_eigenvalues]
    exact spectrum_eq_range_of_orthogonal_diag hU_mem hATA
  have hmin_sv_sq : A.minSingularValue ^ 2 = 9 := by
    rw [← minEigenvalue_transpose_mul_self_eq_sq_minSingularValue]
    have hleast := hG_herm.isLeast_range_eigenvalues_minEigenvalue
    refine le_antisymm (hleast.2 (hspec_eq ▸ ⟨0, rfl⟩)) ?_
    obtain ⟨k, hk⟩ := hleast.1
    obtain ⟨j, hj⟩ := (show hG_herm.eigenvalues k ∈ Set.range lam from hspec_eq ▸ ⟨k, rfl⟩)
    rw [← hk, ← hj]; fin_cases j <;> norm_num [lam]
  have hnorm_sq : ‖A‖ ^ 2 = 225 := by
    rw [← maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq]
    have hgreat := hG_herm.isGreatest_range_eigenvalues_maxEigenvalue
    refine le_antisymm ?_ (hgreat.2 (hspec_eq ▸ ⟨2, rfl⟩))
    obtain ⟨k, hk⟩ := hgreat.1
    obtain ⟨j, hj⟩ := (show hG_herm.eigenvalues k ∈ Set.range lam from hspec_eq ▸ ⟨k, rfl⟩)
    rw [← hk, ← hj]; fin_cases j <;> norm_num [lam]
  obtain ⟨hM_lo, hM_hi⟩ :=
    rdPrecondMatrix_sandwich_of_isUnitDirectionIsotropic A (stdGaussian (EuclideanSpace ℝ (Fin 3)))
      hinj
  obtain ⟨_, _, hAMA_hi, _⟩ :=
    mul_rdPrecondMatrix_transpose_sandwich_of_isUnitDirectionIsotropic A
      (stdGaussian (EuclideanSpace ℝ (Fin 3))) hinj
  obtain ⟨hdiag_g, _, hlo_g, hhi_g⟩ :=
    rdPrecondMatrix_stdGaussian_eigen_estimates (by omega : 2 < 3) A hU_mem hlam hATA
  obtain ⟨hcoord_lo, hcoord_hi⟩ := rdPrecondMatrix_coordVecMeasure_sandwich A ha_ne
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ ‖a j‖ ^ 2) = 117 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [ha_sq j]; fin_cases j <;> norm_num)
      ((show ‖a 1‖ ^ 2 = 117 from by rw [ha_sq 1]; norm_num) ▸
        Finset.le_sup' (fun j : Fin 3 ↦ ‖a j‖ ^ 2) (Finset.mem_univ (1 : Fin 3)))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦ ‖a j‖ ^ 2) = 45 :=
    le_antisymm
      ((show ‖a 0‖ ^ 2 = 45 from by rw [ha_sq 0]; norm_num) ▸
        Finset.inf'_le (fun j : Fin 3 ↦ ‖a j‖ ^ 2) (Finset.mem_univ (0 : Fin 3)))
      (Finset.le_inf' _ _ fun j _ ↦ by rw [ha_sq j]; fin_cases j <;> norm_num)
  rw [hsup] at hcoord_lo; rw [hinf] at hcoord_hi
  have hfrob := rdPrecondMatrix_frobeniusWeightedCoordPMF A ha_ne; rw [hcol_sum] at hfrob
  refine ⟨by norm_num, by norm_num, hU_mem, hlam, hATA, hinj, ha_ne, hmin_sv_sq, hnorm_sq,
    hcol_sum, (rdPrecondMatrix_scaledSphereMeasure_eq_stdGaussian A
      (integrable_rdPrecondMatrix_of_injective A _ hinj)).2,
    hM_lo, hM_hi, hAMA_hi, hdiag_g, fun i ↦ ?_, fun i ↦ ?_,
    rdPrecondMatrix_coordVecMeasure A ha_ne, hcoord_lo, hcoord_hi,
    hfrob, leventhal_lewis_contraction_factor_mem_Ico A (ne_zero_of_forall_col_ne_zero ha_ne)⟩
  · simpa only [U, lam, Nat.cast_ofNat] using hlo_g i
  · simpa only [U, lam, Nat.cast_ofNat] using hhi_g i

end Witness

end Papers.arxiv_2306_01946

end

end
