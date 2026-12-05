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

public import PaperLib.Probability.Moments.SecondMomentMatrix

/-!
# Isotropic Sampling Assumption, Unbiased Adjoint Sampling, and Moment Identities

Formalization of the standing distributional assumption, the unbiased sampled-gradient lemma,
moment consequences, and the unit-direction isotropy condition for `arXiv:2306.01946v2`:

1. **Standing assumption (`IsIsotropicSampling`)**: probability measures `μ` on
   `EuclideanSpace ℝ (Fin d)` with finite fourth moment, raw second-moment matrix
   `secondMomentMatrix μ id = 1`, and fourth mixed moments
   `∫ x, x i * x j * ‖x‖ ^ 2 ∂μ = c * (1 : Matrix (Fin d) (Fin d) ℝ) i j`.
2. **Unbiased adjoint sampling**: for any measure `μ` with `MemLp id 2 μ` and
   `secondMomentMatrix μ id = 1`, `∫ x, ⟪y, A.toEuclideanLin x⟫ • x ∂μ = Aᵀ.toEuclideanLin y`.
3. **Consequences of isotropy**: `E[‖x‖²] = d`, `E[‖x‖⁴] = c * d`, `d ≤ c` and `1 ≤ c` for
   `[NeZero d]`, and quadratic second- and fourth-moment formulas.
4. **Unit-direction isotropy (`unitDirSecondMomentMatrix`, `IsUnitDirectionIsotropic`)**:
   the normalized second-moment matrix `E[x x^T / ‖x‖^2]` and the condition
   `E[x x^T / ‖x‖^2] = d⁻¹ • 1`.

## Main declarations

- `Papers.arxiv_2306_01946.IsIsotropicSampling`,
  `Papers.arxiv_2306_01946.isIsotropicSampling_def`,
  `Papers.arxiv_2306_01946.isIsotropicSampling_iff`,
  `Papers.arxiv_2306_01946.IsIsotropicSampling.memLp_two`,
  `Papers.arxiv_2306_01946.IsIsotropicSampling.integrable_coord_mul_norm_sq`,
  `Papers.arxiv_2306_01946.IsIsotropicSampling.integrable_norm_sq`,
  `Papers.arxiv_2306_01946.IsIsotropicSampling.integrable_norm_pow_four`.
- `Papers.arxiv_2306_01946.integrable_inner_toEuclideanLin_smul`,
  `Papers.arxiv_2306_01946.integral_inner_toEuclideanLin_smul_eq`,
  `Papers.arxiv_2306_01946.integral_inner_toEuclideanLin_sub_smul_eq`.
- `Papers.arxiv_2306_01946.integral_norm_sq_eq_card`,
  `Papers.arxiv_2306_01946.integral_norm_pow_four_eq`,
  `Papers.arxiv_2306_01946.card_le_constant`,
  `Papers.arxiv_2306_01946.one_le_constant`,
  `Papers.arxiv_2306_01946.integrable_inner_mul_inner`,
  `Papers.arxiv_2306_01946.integral_inner_mul_inner_eq`,
  `Papers.arxiv_2306_01946.integral_inner_toEuclideanLin_sq_eq`,
  `Papers.arxiv_2306_01946.integrable_inner_mul_inner_mul_norm_sq`,
  `Papers.arxiv_2306_01946.integral_inner_mul_inner_mul_norm_sq`,
  `Papers.arxiv_2306_01946.integrable_inner_toEuclideanLin_sq_mul_norm_sq`,
  `Papers.arxiv_2306_01946.integral_inner_toEuclideanLin_sq_mul_norm_sq`.
- `Papers.arxiv_2306_01946.unitDirSecondMomentMatrix`,
  `Papers.arxiv_2306_01946.unitDirSecondMomentMatrix_def`,
  `Papers.arxiv_2306_01946.unitDirSecondMomentMatrix_apply`,
  `Papers.arxiv_2306_01946.isHermitian_unitDirSecondMomentMatrix`,
  `Papers.arxiv_2306_01946.integrable_div_norm_sq`,
  `Papers.arxiv_2306_01946.integrable_inner_mul_inner_div_norm_sq`,
  `Papers.arxiv_2306_01946.dotProduct_unitDirSecondMomentMatrix_mulVec`,
  `Papers.arxiv_2306_01946.IsUnitDirectionIsotropic`,
  `Papers.arxiv_2306_01946.isUnitDirectionIsotropic_def`,
  `Papers.arxiv_2306_01946.isUnitDirectionIsotropic_iff`,
  `Papers.arxiv_2306_01946.integral_inner_mul_inner_div_norm_sq_eq`.

## Source correspondence

- `ip_article.tex`:
  - `\label{lem:sampled-gradient}`: `integrable_inner_toEuclideanLin_smul`,
    `integral_inner_toEuclideanLin_smul_eq`, `integral_inner_toEuclideanLin_sub_smul_eq`.
  - `\label{ass:distribution}`: `IsIsotropicSampling`, `integral_norm_sq_eq_card`,
    `integral_norm_pow_four_eq`, `card_le_constant`, `one_le_constant`,
    `integral_inner_mul_inner_eq`, `integral_inner_toEuclideanLin_sq_eq`,
    `integrable_inner_mul_inner_mul_norm_sq`, `integral_inner_mul_inner_mul_norm_sq`,
    `integrable_inner_toEuclideanLin_sq_mul_norm_sq`,
    `integral_inner_toEuclideanLin_sq_mul_norm_sq`.
  - Section 3.2 (`\label{prop:expectation-M-AMA}`,
    weighted coordinate sampling): `unitDirSecondMomentMatrix`, `IsUnitDirectionIsotropic`.

## Formalization Notes

See `Papers/arxiv_2306_01946/Sampling/DiscreteLaws.lean` (`nonUnitIsotropicMeasure`) and
`README.md#formalization-notes` (Erratum 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Metric ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Standing Distributional Assumption (`IsIsotropicSampling`) -/

section StandingAssumption

/-- Standing distributional assumption on sampling vectors `x ∈ ℝ^d`: `μ` is a probability
measure with finite fourth moment, raw second-moment matrix `E[x xᵀ] = I_d`, and fourth-moment
isotropy `E[x_i x_j ‖x‖²] = c · δ_{ij}`. -/
class IsIsotropicSampling {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) : Prop
    extends IsProbabilityMeasure μ where
  /-- The identity vector has finite fourth moment under `μ`. -/
  memLp_four : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 4 μ
  /-- The raw second-moment matrix of `μ` is the identity matrix. -/
  secondMomentMatrix_id : secondMomentMatrix μ id = 1
  /-- The norm-squared-weighted second-moment matrix equals `c • 1`. -/
  fourthMoment_eq :
    ∀ i j : Fin d, ∫ x, x i * x j * ‖x‖ ^ 2 ∂μ = c * (1 : Matrix (Fin d) (Fin d) ℝ) i j

/-- Definitional characterization of `IsIsotropicSampling`. -/
theorem isIsotropicSampling_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsIsotropicSampling μ c ↔
      IsProbabilityMeasure μ ∧
        MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 4 μ ∧
        secondMomentMatrix μ id = 1 ∧
        ∀ i j : Fin d, ∫ x, x i * x j * ‖x‖ ^ 2 ∂μ = c * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.memLp_four, h.secondMomentMatrix_id, h.fourthMoment_eq⟩,
    fun ⟨hp, h4, h2, h4m⟩ ↦
      { toIsProbabilityMeasure := hp
        memLp_four := h4
        secondMomentMatrix_id := h2
        fourthMoment_eq := h4m }⟩

/-- Equivalence characterization of `IsIsotropicSampling`. -/
@[simp, grind =]
theorem isIsotropicSampling_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ} :
    IsIsotropicSampling μ c ↔
      IsProbabilityMeasure μ ∧
        MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 4 μ ∧
        secondMomentMatrix μ id = 1 ∧
        ∀ i j : Fin d, ∫ x, x i * x j * ‖x‖ ^ 2 ∂μ = c * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
  isIsotropicSampling_def μ c

namespace IsIsotropicSampling

/-- Under `IsIsotropicSampling μ c`, the identity vector is square-integrable. -/
theorem memLp_two {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ :=
  (memLp_four (μ := μ) (c := c)).mono_exponent (by norm_num)

/-- Under `IsIsotropicSampling μ c`, `‖x‖ ^ 4` is integrable. -/
theorem integrable_norm_pow_four {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4) μ := by
  simpa only [id_eq] using (memLp_four (μ := μ) (c := c)).integrable_norm_pow (by norm_num)

/-- Under `IsIsotropicSampling μ c`, `‖x‖ ^ 2` is integrable. -/
theorem integrable_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ :=
  (memLp_two μ c).norm.integrable_sq

/-- Under `IsIsotropicSampling μ c`, each coordinate-weighted fourth-order observable
`x i * x j * ‖x‖ ^ 2` is integrable. -/
theorem integrable_coord_mul_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * ‖x‖ ^ 2) μ := by
  refine (integrable_norm_pow_four μ c).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  nlinarith [mul_le_mul hi hj (abs_nonneg _) (norm_nonneg x), sq_nonneg ‖x‖]

end IsIsotropicSampling

end StandingAssumption

/-! ### Unbiased Sampled Gradient and Moment Consequences -/

section SampledGradientAndMoments

private lemma inner_toEuclideanLin_eq_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪y, A.toEuclideanLin x⟫ = ⟪Aᵀ.toEuclideanLin y, x⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Integrability of the sampled adjoint-gradient estimator `x ↦ ⟪y, A x⟫ • x` under a finite
second moment. -/
theorem integrable_inner_toEuclideanLin_smul {m d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪y, A.toEuclideanLin x⟫ • x) μ := by
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ := by
    simpa only [id_eq] using hmem.norm.integrable_sq
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪y, A.toEuclideanLin x⟫ • x) := by
    fun_prop
  refine (hsq.const_mul ‖Aᵀ.toEuclideanLin y‖).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, inner_toEuclideanLin_eq_transpose]
  calc
    |⟪Aᵀ.toEuclideanLin y, x⟫| * ‖x‖ ≤ (‖Aᵀ.toEuclideanLin y‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg x)
    _ = ‖Aᵀ.toEuclideanLin y‖ * ‖x‖ ^ 2 := by ring

/-- Unbiasedness of the adjoint-sampling estimator: when `MemLp id 2 μ` and
`secondMomentMatrix μ id = 1`, `∫ x, ⟪y, A x⟫ • x ∂μ = Aᵀ y`. -/
theorem integral_inner_toEuclideanLin_smul_eq {m d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hiso : secondMomentMatrix μ id = 1)
    (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪y, A.toEuclideanLin x⟫ • x ∂μ = Aᵀ.toEuclideanLin y := by
  ext i
  have hint := integrable_inner_toEuclideanLin_smul hmem A y
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [hproj]
  have hcoord (j : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (Aᵀ.toEuclideanLin y) j * (x i * x j)) μ := by
    have hi : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmem
    have hj : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 μ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hmem
    exact (hi.integrable_mul hj).const_mul _
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      (⟪y, A.toEuclideanLin x⟫ • x) i =
        ∑ j : Fin d, (Aᵀ.toEuclideanLin y) j * (x i * x j) := by
    rw [PiLp.smul_apply, smul_eq_mul, inner_toEuclideanLin_eq_transpose, PiLp.inner_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ hcoord j]
  simp_rw [integral_const_mul]
  have hiso_ij (j : Fin d) : ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂μ =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simpa only [secondMomentMatrix_apply, id_eq] using congrFun (congrFun hiso i) j
  simp_rw [hiso_ij]
  simp [Matrix.one_apply]

/-- Unbiased gradient estimator for the least-squares objective `‖A v - b‖² / 2`:
`∫ x, ⟪A v - b, A x⟫ • x ∂μ = Aᵀ (A v - b)`. -/
theorem integral_inner_toEuclideanLin_sub_smul_eq {m d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hiso : secondMomentMatrix μ id = 1)
    (A : Matrix (Fin m) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫ • x ∂μ =
      Aᵀ.toEuclideanLin (A.toEuclideanLin v - b) :=
  integral_inner_toEuclideanLin_smul_eq hmem hiso A (A.toEuclideanLin v - b)

/-- Expected squared Euclidean norm of a second-order isotropic vector equals the dimension `d`. -/
theorem integral_norm_sq_eq_card {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hiso : secondMomentMatrix μ id = 1) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂μ = (d : ℝ) := by
  have hcoord (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x i) μ := by
    have hi : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmem
    exact hi.integrable_mul hi
  have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ 2 = ∑ i : Fin d, x i * x i := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hcoord i]
  have hiso_ii (i : Fin d) : ∫ x : EuclideanSpace ℝ (Fin d), x i * x i ∂μ = 1 := by
    simpa only [secondMomentMatrix_apply, id_eq, Matrix.one_apply_eq] using
      congrFun (congrFun hiso i) i
  simp [hiso_ii]

/-- Expected fourth power of the Euclidean norm under `IsIsotropicSampling μ c` equals `c * d`. -/
theorem integral_norm_pow_four_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 4 ∂μ = c * (d : ℝ) := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ 4 = ∑ i : Fin d, x i * x i * ‖x‖ ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, x i * x i := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    calc
      ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ = (∑ i : Fin d, x i * x i) * ‖x‖ ^ 2 := by rw [hnorm]
      _ = ∑ i : Fin d, x i * x i * ‖x‖ ^ 2 := Finset.sum_mul _ _ _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ IsIsotropicSampling.integrable_coord_mul_norm_sq μ c i i]
  simp_rw [IsIsotropicSampling.fourthMoment_eq (μ := μ) (c := c)]
  simp [mul_comm]

/-- In positive dimension `d ≠ 0`, the fourth-moment isotropy constant satisfies `d ≤ c`. -/
theorem card_le_constant {d : ℕ} [NeZero d] (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] : (d : ℝ) ≤ c := by
  have h2 : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂μ = (d : ℝ) :=
    integral_norm_sq_eq_card (IsIsotropicSampling.memLp_two μ c)
      (IsIsotropicSampling.secondMomentMatrix_id (μ := μ) (c := c))
  have h4 : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 4 ∂μ = c * (d : ℝ) :=
    integral_norm_pow_four_eq μ c
  have hint4 := IsIsotropicSampling.integrable_norm_pow_four μ c
  have hint2 := IsIsotropicSampling.integrable_norm_sq μ c
  have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ ^ 2 - (d : ℝ)) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp (x : EuclideanSpace ℝ (Fin d)) :
      (‖x‖ ^ 2 - (d : ℝ)) ^ 2 = (‖x‖ ^ 4 - 2 * (d : ℝ) * ‖x‖ ^ 2) + (d : ℝ) ^ 2 := by ring
  simp_rw [hexp] at hnn
  rw [integral_add (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4 - 2 * (d : ℝ) * ‖x‖ ^ 2)
      (g := fun _ ↦ (d : ℝ) ^ 2) (hint4.sub (hint2.const_mul _)) (integrable_const _),
    integral_sub hint4 (hint2.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, h4, h2] at hnn
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  nlinarith

/-- In positive dimension `d ≠ 0`, the fourth-moment isotropy constant satisfies `1 ≤ c`. -/
theorem one_le_constant {d : ℕ} [NeZero d] (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] : 1 ≤ c :=
  (Nat.one_le_cast.mpr (NeZero.pos d)).trans (card_le_constant μ c)

/-- Product of two linear observables `x ↦ ⟪u, x⟫ * ⟪v, x⟫` is integrable under `MemLp id 2 μ`. -/
theorem integrable_inner_mul_inner {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫ * ⟪v, x⟫) μ := by
  have hu : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) 2 μ := by
    simpa only [Function.comp_def, innerSL_apply_apply, id_eq] using (innerSL ℝ u).comp_memLp' hmem
  have hv : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫) 2 μ := by
    simpa only [Function.comp_def, innerSL_apply_apply, id_eq] using (innerSL ℝ v).comp_memLp' hmem
  exact hu.integrable_mul hv

/-- Mixed second moment of two inner-product observables under second-order isotropy:
`∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂μ = ⟪u, v⟫`. -/
theorem integral_inner_mul_inner_eq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hiso : secondMomentMatrix μ id = 1) (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫ * ⟪v, x⟫ ∂μ = ⟪u, v⟫ := by
  have h := dotProduct_crossSecondMomentMatrix_mulVec hmem hmem u.ofLp v.ofLp
  rw [← secondMomentMatrix_eq_crossSecondMomentMatrix_self, hiso, Matrix.one_mulVec] at h
  simp only [id_eq] at h
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      (u.ofLp ⬝ᵥ x.ofLp) * (v.ofLp ⬝ᵥ x.ofLp) = ⟪u, x⟫ * ⟪v, x⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  simp_rw [hpt] at h
  rw [← h]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

/-- Second moment of `x ↦ ⟪y, A x⟫²` under second-order isotropy:
`∫ x, ⟪y, A x⟫² ∂μ = ‖Aᵀ y‖²`. -/
theorem integral_inner_toEuclideanLin_sq_eq {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hiso : secondMomentMatrix μ id = 1)
    (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪y, A.toEuclideanLin x⟫ ^ 2 ∂μ =
      ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪y, A.toEuclideanLin x⟫ ^ 2 = ⟪Aᵀ.toEuclideanLin y, x⟫ * ⟪Aᵀ.toEuclideanLin y, x⟫ := by
    rw [inner_toEuclideanLin_eq_transpose, sq]
  simp_rw [hpt]
  rw [integral_inner_mul_inner_eq hmem hiso, real_inner_self_eq_norm_sq]

/-- Integrability of `x ↦ ⟪u, x⟫ * ⟪v, x⟫ * ‖x‖²` under `IsIsotropicSampling μ c`. -/
theorem integrable_inner_mul_inner_mul_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) [IsIsotropicSampling μ c] (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫ * ⟪v, x⟫ * ‖x‖ ^ 2) μ := by
  refine ((IsIsotropicSampling.integrable_norm_pow_four μ c).const_mul (‖u‖ * ‖v‖)).mono'
    (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  have h1 := abs_real_inner_le_norm u x
  have h2 := abs_real_inner_le_norm v x
  calc
    |⟪u, x⟫| * |⟪v, x⟫| * ‖x‖ ^ 2 ≤ (‖u‖ * ‖x‖) * (‖v‖ * ‖x‖) * ‖x‖ ^ 2 := by
      gcongr
    _ = ‖u‖ * ‖v‖ * ‖x‖ ^ 4 := by ring

/-- Fourth-order mixed moment of inner products under `IsIsotropicSampling μ c`:
`∫ x, ⟪u, x⟫ * ⟪v, x⟫ * ‖x‖² ∂μ = c * ⟪u, v⟫`. -/
theorem integral_inner_mul_inner_mul_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) [IsIsotropicSampling μ c] (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫ * ⟪v, x⟫ * ‖x‖ ^ 2 ∂μ = c * ⟪u, v⟫ := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪u, x⟫ * ⟪v, x⟫ * ‖x‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, u i * v j * (x i * x j * ‖x‖ ^ 2) := by
    calc
      ⟪u, x⟫ * ⟪v, x⟫ * ‖x‖ ^ 2
          = ((∑ i : Fin d, u i * x i) * (∑ j : Fin d, v j * x j)) * ‖x‖ ^ 2 := by
              simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
              congr 1; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (∑ i : Fin d, u i * x i * (∑ j : Fin d, v j * x j)) * ‖x‖ ^ 2 := by
            rw [Finset.sum_mul]
      _ = ∑ i : Fin d, (u i * x i * (∑ j : Fin d, v j * x j)) * ‖x‖ ^ 2 := Finset.sum_mul _ _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, u i * v j * (x i * x j * ‖x‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u i * v j * (x i * x j * ‖x‖ ^ 2)) μ :=
    (IsIsotropicSampling.integrable_coord_mul_norm_sq μ c i j).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul,
    IsIsotropicSampling.fourthMoment_eq (μ := μ) (c := c)]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `x ↦ ⟪y, A x⟫² * ‖x‖²` under `IsIsotropicSampling μ c`. -/
theorem integrable_inner_toEuclideanLin_sq_mul_norm_sq {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪y, A.toEuclideanLin x⟫ ^ 2 * ‖x‖ ^ 2) μ := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪y, A.toEuclideanLin x⟫ ^ 2 * ‖x‖ ^ 2 =
        ⟪Aᵀ.toEuclideanLin y, x⟫ * ⟪Aᵀ.toEuclideanLin y, x⟫ * ‖x‖ ^ 2 := by
    rw [inner_toEuclideanLin_eq_transpose, sq]
  simp_rw [hpt]
  exact integrable_inner_mul_inner_mul_norm_sq μ c (Aᵀ.toEuclideanLin y) (Aᵀ.toEuclideanLin y)

/-- Fourth-order moment of `x ↦ ⟪y, A x⟫² * ‖x‖²` under `IsIsotropicSampling μ c`:
`∫ x, ⟪y, A x⟫² * ‖x‖² ∂μ = c * ‖Aᵀ y‖²`. -/
theorem integral_inner_toEuclideanLin_sq_mul_norm_sq {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪y, A.toEuclideanLin x⟫ ^ 2 * ‖x‖ ^ 2 ∂μ =
      c * ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪y, A.toEuclideanLin x⟫ ^ 2 * ‖x‖ ^ 2 =
        ⟪Aᵀ.toEuclideanLin y, x⟫ * ⟪Aᵀ.toEuclideanLin y, x⟫ * ‖x‖ ^ 2 := by
    rw [inner_toEuclideanLin_eq_transpose, sq]
  simp_rw [hpt]
  rw [integral_inner_mul_inner_mul_norm_sq μ c, real_inner_self_eq_norm_sq]

end SampledGradientAndMoments

/-! ### Unit-Direction Second Moment Matrix and `IsUnitDirectionIsotropic` -/

section UnitDirectionIsotropy

/-- The unit-direction second-moment matrix `E[x xᵀ / ‖x‖²]` of a measure `μ` on
`EuclideanSpace ℝ (Fin d)` (evaluating to `0` at `x = 0` by totalized division). -/
def unitDirSecondMomentMatrix {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ ∫ x, x i * x j / ‖x‖ ^ 2 ∂μ

/-- Definitional expansion of `unitDirSecondMomentMatrix`. -/
theorem unitDirSecondMomentMatrix_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    unitDirSecondMomentMatrix μ = fun i j ↦ ∫ x, x i * x j / ‖x‖ ^ 2 ∂μ := by rfl

@[simp, grind =]
theorem unitDirSecondMomentMatrix_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (i j : Fin d) :
    unitDirSecondMomentMatrix μ i j = ∫ x, x i * x j / ‖x‖ ^ 2 ∂μ := by rfl

/-- The unit-direction second-moment matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_unitDirSecondMomentMatrix {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (unitDirSecondMomentMatrix μ).IsHermitian := by
  refine Matrix.isHermitian_iff_isSymm.mpr ?_
  ext j i
  simp only [Matrix.transpose_apply, unitDirSecondMomentMatrix_apply, mul_comm]

private lemma abs_coord_mul_div_norm_sq_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : |x i * x j / ‖x‖ ^ 2| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖), div_le_one hpos]
    calc
      |x i| * |x j| ≤ ‖x‖ * ‖x‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg x)
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm

/-- Every entry `x ↦ x i * x j / ‖x‖²` is uniformly bounded by `1` in absolute value and hence
integrable under any finite measure. -/
theorem integrable_div_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖x‖ ^ 2) μ := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖x‖ ^ 2) := by
    fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_coord_mul_div_norm_sq_le_one x i j)

/-- For any finite measure `μ` and vectors `u, v`, `x ↦ ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖²` is bounded
by `‖u‖ * ‖v‖` and hence integrable. -/
theorem integrable_inner_mul_inner_div_norm_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖ ^ 2) μ := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖ ^ 2) := by
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (‖u‖ * ‖v‖) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  by_cases hx : x = 0
  · simp only [hx, inner_zero_right, abs_zero, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero]
    positivity
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [div_le_iff₀ hpos]
    calc
      |⟪u, x⟫| * |⟪v, x⟫| ≤ (‖u‖ * ‖x‖) * (‖v‖ * ‖x‖) :=
        mul_le_mul (abs_real_inner_le_norm u x) (abs_real_inner_le_norm v x)
          (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg x))
      _ = ‖u‖ * ‖v‖ * ‖x‖ ^ 2 := by ring

/-- Bilinear form evaluation of `unitDirSecondMomentMatrix μ` against `u` and `v`. -/
theorem dotProduct_unitDirSecondMomentMatrix_mulVec {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (unitDirSecondMomentMatrix μ).toEuclideanLin v⟫ =
      ∫ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖ ^ 2 ∂μ := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, u i * v j * (x i * x j / ‖x‖ ^ 2) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint (i j : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u i * v j * (x i * x j / ‖x‖ ^ 2)) μ :=
    (integrable_div_norm_sq μ i j).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, unitDirSecondMomentMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Property that the normalized unit-direction second moment matrix equals `(d : ℝ)⁻¹ • 1`.
This property is strictly stronger than `secondMomentMatrix μ id = 1`, and is precisely what is
needed for the spectral upper/lower bounds on `E[x xᵀ / ‖Ax‖²]`. -/
class IsUnitDirectionIsotropic {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop
    extends IsProbabilityMeasure μ where
  /-- The unit-direction second-moment matrix equals `(d : ℝ)⁻¹ • 1`. -/
  unitDirSecondMomentMatrix_eq :
    unitDirSecondMomentMatrix μ = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional characterization of `IsUnitDirectionIsotropic`. -/
theorem isUnitDirectionIsotropic_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsUnitDirectionIsotropic μ ↔
      IsProbabilityMeasure μ ∧
        unitDirSecondMomentMatrix μ = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.unitDirSecondMomentMatrix_eq⟩,
    fun ⟨hp, heq⟩ ↦
      { toIsProbabilityMeasure := hp
        unitDirSecondMomentMatrix_eq := heq }⟩

/-- Equivalence characterization of `IsUnitDirectionIsotropic`. -/
@[simp, grind =]
theorem isUnitDirectionIsotropic_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsUnitDirectionIsotropic μ ↔
      IsProbabilityMeasure μ ∧
        unitDirSecondMomentMatrix μ = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  isUnitDirectionIsotropic_def μ

/-- Under `IsUnitDirectionIsotropic μ`, `∫ x, ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖² ∂μ = d⁻¹ * ⟪u, v⟫`. -/
theorem integral_inner_mul_inner_div_norm_sq_eq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsUnitDirectionIsotropic μ]
    (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖ ^ 2 ∂μ =
      (d : ℝ)⁻¹ * ⟪u, v⟫ := by
  rw [← dotProduct_unitDirSecondMomentMatrix_mulVec μ u v,
    IsUnitDirectionIsotropic.unitDirSecondMomentMatrix_eq, map_smul, LinearMap.smul_apply,
    inner_smul_right]
  simp

end UnitDirectionIsotropy

end Papers.arxiv_2306_01946

end

end
