module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Yang and Zhengtao Gui,
   "An introduction on the multivariate normal-ratio distribution", arXiv:2310.14306,
   https://arxiv.org/abs/2310.14306. Original paper copyright (c) 2023 Sheng Yang and
   Zhengtao Gui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14306.Defs
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Normal Approximation and Bivariate Reduction for Normal-Ratio Laws (`arXiv:2310.14306`)

Formalization of the orthant normal-approximation theory in Section 3, the worked trivariate
numerical example (including the repaired off-diagonal covariance), the Gaussian tail bound on the
approximation error, and the Section 5 Marsaglia (1965) bivariate normal-ratio reduction from
*An introduction on the multivariate normal-ratio distribution* by Sheng Yang and Zhengtao Gui
(`main.tex`, `arXiv:2310.14306`).

## Main declarations

- **Orthant event equivalence & approximation error bound (Section 3)**:
  `measureReal_normalRatioMap_lt_eq_of_ae_pos`,
  `abs_measureReal_normalRatioMap_lt_sub_ratioLinearDiff_lt_le`,
  `abs_normalRatioMeasure_lt_sub_ratioLinearDiff_lt_le`.
- **Linear combination Gaussian law (Section 3)**:
  `map_ratioLinearDiff_multivariateGaussian`, `ratioLinearMatrix_mulVec_apply`,
  `ratioLinearMatrix_mul_transpose_apply`, `ratioLinearMatrix_mul_transpose_apply_of_isSymm`,
  `ratioLinearMatrix_mul_transpose_diag`, `posDef_ratioLinearMatrix_mul_transpose`,
  `abs_normalRatioMeasure_lt_sub_multivariateGaussian_le`.
- **Worked trivariate numerical example & Chernoff bound (Section 3)**:
  `exampleOutMean_eq`, `exampleOutCov_zero_zero`, `exampleOutCov_one_one`,
  `exampleOutCov_zero_one`, `exampleOutCov_eq`, `map_ratioLinearDiff_example`,
  `exampleOutCov2_zero_one`, `exampleOutCov2Lit_zero_one`, `exampleOutCov2_ne_exampleOutCov2Lit`,
  `measureReal_example_coord_zero_nonpos_le`, `abs_normalRatioMeasure_example_lt_sub_le`.
- **Marsaglia bivariate normal-ratio standardization (Section 5)**:
  `marsaglia_ratio_reduction`, `marsaglia_ratio_reduction_of_posDef`,
  `exists_posSemidef_not_marsaglia_ratio_reduction`.

## Source correspondence

- **Section 3 (orthant approximation & linear Gaussian law)**:
  `measureReal_normalRatioMap_lt_eq_of_ae_pos` formalizes $\Pr(Y < t) = \Pr(x_{i+1} - t_i x_0 < 0)$
  when $x_0 > 0$ almost surely; `abs_measureReal_normalRatioMap_lt_sub_ratioLinearDiff_lt_le` and
  `abs_normalRatioMeasure_lt_sub_multivariateGaussian_le` bound the approximation error by
  $\Pr(x_0 \le 0)$; `map_ratioLinearDiff_multivariateGaussian` identifies the Gaussian law of the
  linear combination.
- **Section 3 (lines 225–239)**: `map_ratioLinearDiff_example` verifies the trivariate example with
  mean `exampleOutMean2` and covariance `exampleOutCov2`; `measureReal_example_coord_zero_nonpos_le`
  proves $\Pr(x_0 \le 0) \le e^{-50}$ via the Gaussian MGF Chernoff bound.
- **Section 5 (Discussion, line 274)**: `marsaglia_ratio_reduction` and
  `marsaglia_ratio_reduction_of_posDef` formalize Marsaglia's (1965) transformation of a bivariate
  normal ratio $x_0 / x_1$ to $c + d (a + X) / (b + Y)$ with $X, Y \sim \mathcal{N}(0, 1)$
  independent and $a, b \ge 0$; `exists_posSemidef_not_marsaglia_ratio_reduction` witnesses
  sharpness of the rank-one compatibility hypothesis when $\det S = 0$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace symmDiff

namespace Papers.arxiv_2310_14306

/-! ### 1. Section 3 Orthant Event Equivalence and Approximation Error Bound -/

section OrthantBounds

variable {d : ℕ}

private lemma measurableSet_normalRatioMap_lt {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → EuclideanSpace ℝ (Fin (d + 1))} (hX : Measurable X)
    (t : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {ω | ∀ i, normalRatioMap (X ω) i < t i} := by
  have heq : {ω | ∀ i, normalRatioMap (X ω) i < t i} =
      ⋂ i : Fin d, {ω | normalRatioMap (X ω) i < t i} := by ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ measurable_const
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
    (measurable_normalRatioMap.comp hX)

private lemma measurableSet_ratioLinearDiff_lt {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → EuclideanSpace ℝ (Fin (d + 1))} (hX : Measurable X)
    (t : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {ω | ∀ i, ratioLinearDiff t (X ω) i < 0} := by
  have heq : {ω | ∀ i, ratioLinearDiff t (X ω) i < 0} =
      ⋂ i : Fin d, {ω | ratioLinearDiff t (X ω) i < 0} := by ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ measurable_const
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
    ((measurable_ratioLinearDiff.comp (measurable_const.prodMk hX)))

/-- When the denominator coordinate `X ω 0` is strictly positive almost surely, the ratio orthant
event `{ω | ∀ i, normalRatioMap (X ω) i < t i}` and linear orthant event
`{ω | ∀ i, ratioLinearDiff t (X ω) i < 0}` have identical measure. -/
theorem measureReal_normalRatioMap_lt_eq_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin (d + 1))} (t : EuclideanSpace ℝ (Fin d))
    (hpos : ∀ᵐ ω ∂P, 0 < X ω 0) :
    P.real {ω | ∀ i, normalRatioMap (X ω) i < t i} =
      P.real {ω | ∀ i, ratioLinearDiff t (X ω) i < 0} := by
  have hae : ({ω | ∀ i, normalRatioMap (X ω) i < t i} : Set Ω) =ᵐ[P]
      {ω | ∀ i, ratioLinearDiff t (X ω) i < 0} := by
    filter_upwards [hpos] with ω hω
    exact forall_congr' fun i ↦ normalRatioMap_lt_iff_ratioLinearDiff_lt t hω i
  simp only [Measure.real, measure_congr hae]

/-- For any finite measure `P` and measurable `X`, the discrepancy between the ratio orthant
probability and the linear-difference orthant probability is bounded by `P.real {ω | X ω 0 ≤ 0}`.
-/
theorem abs_measureReal_normalRatioMap_lt_sub_ratioLinearDiff_lt_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin (d + 1))} (hX : Measurable X)
    (t : EuclideanSpace ℝ (Fin d)) :
    |P.real {ω | ∀ i, normalRatioMap (X ω) i < t i} -
        P.real {ω | ∀ i, ratioLinearDiff t (X ω) i < 0}| ≤
      P.real {ω | X ω 0 ≤ 0} := by
  let A : Set Ω := {ω | ∀ i, normalRatioMap (X ω) i < t i}
  let B : Set Ω := {ω | ∀ i, ratioLinearDiff t (X ω) i < 0}
  have hA : MeasurableSet A := measurableSet_normalRatioMap_lt hX t
  have hB : MeasurableSet B := measurableSet_ratioLinearDiff_lt hX t
  have hsub : A ∆ B ⊆ {ω | X ω 0 ≤ 0} := by
    intro ω hω
    by_contra hnot
    have hpos : 0 < X ω 0 := lt_of_not_ge (by simpa using hnot)
    have heqv : (ω ∈ A) ↔ (ω ∈ B) :=
      forall_congr' fun i ↦ normalRatioMap_lt_iff_ratioLinearDiff_lt t hpos i
    rcases hω with ⟨hmemA, hnotB⟩ | ⟨hmemB, hnotA⟩
    · exact hnotB (heqv.mp hmemA)
    · exact hnotA (heqv.mpr hmemB)
  exact (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
    hB.nullMeasurableSet).trans (measureReal_mono hsub)

/-- Orthant approximation error bound specialized to the multivariate normal-ratio law
`normalRatioMeasure μ S`. -/
theorem abs_normalRatioMeasure_lt_sub_ratioLinearDiff_lt_le
    (μ : EuclideanSpace ℝ (Fin (d + 1))) (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    |(normalRatioMeasure μ S).real {y | ∀ i, y i < t i} -
        (multivariateGaussian μ S).real {x | ∀ i, ratioLinearDiff t x i < 0}| ≤
      (multivariateGaussian μ S).real {x | x 0 ≤ 0} := by
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i < t i} := by
    have heq : {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i < t i} =
        ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | y i < t i} := by ext y; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ measurable_const
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  have hpush : (normalRatioMeasure μ S).real {y | ∀ i, y i < t i} =
      (multivariateGaussian μ S).real {x | ∀ i, normalRatioMap x i < t i} := by
    rw [normalRatioMeasure_def, Measure.real, Measure.map_apply measurable_normalRatioMap hset]
    rfl
  rw [hpush]
  exact abs_measureReal_normalRatioMap_lt_sub_ratioLinearDiff_lt_le measurable_id t

end OrthantBounds

/-! ### 2. Section 3 Multivariate Normal Law of the Linear Combination -/

section LinearGaussianLaw

variable {d : ℕ}

/-- Pushing `multivariateGaussian μ S` along `ratioLinearDiff t` yields the multivariate Gaussian
law with mean `(ratioLinearMatrix t).toEuclideanLin μ` and covariance
`ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose`. -/
theorem map_ratioLinearDiff_multivariateGaussian (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian μ S).map (ratioLinearDiff t) =
      multivariateGaussian ((ratioLinearMatrix t).toEuclideanLin μ)
        (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose) := by
  have hfun : ratioLinearDiff t =
      fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (ratioLinearMatrix t).toEuclideanLin x + 0 := by
    ext x i
    rw [ratioLinearDiff_def]
    simp
  rw [hfun]
  simpa using TauCeti.Probability.map_affine_multivariateGaussian μ hS (ratioLinearMatrix t) 0

/-- Coordinate formula for the transformed mean `(ratioLinearMatrix t).toEuclideanLin μ`. -/
theorem ratioLinearMatrix_mulVec_apply (t : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    ((ratioLinearMatrix t).toEuclideanLin μ) i = μ (Fin.succ i) - t i * μ 0 := by
  rw [← ratioLinearDiff_def, ratioLinearDiff_apply]

private lemma ratioLinearMatrix_mul_apply (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) (l : Fin (d + 1)) :
    (ratioLinearMatrix t * S) i l = S (Fin.succ i) l - t i * S 0 l := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, ratioLinearMatrix_zero]
  simp only [ratioLinearMatrix_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Entrywise covariance formula for `ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose`.
-/
theorem ratioLinearMatrix_mul_transpose_apply (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose) i j =
      S (Fin.succ i) (Fin.succ j) - t i * S 0 (Fin.succ j) - t j * S (Fin.succ i) 0 +
        t i * t j * S 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, ratioLinearMatrix_zero,
    ratioLinearMatrix_mul_apply]
  have hsum : ∑ l : Fin d, (ratioLinearMatrix t * S) i (Fin.succ l) *
      (ratioLinearMatrix t).transpose (Fin.succ l) j =
      S (Fin.succ i) (Fin.succ j) - t i * S 0 (Fin.succ j) := by
    simp only [Matrix.transpose_apply, ratioLinearMatrix_succ, mul_ite, mul_one, mul_zero,
      ratioLinearMatrix_mul_apply]
    rw [Finset.sum_ite_eq]
    simp
  rw [hsum]
  ring

/-- Symmetric covariance form of `ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose`. -/
theorem ratioLinearMatrix_mul_transpose_apply_of_isSymm
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.IsSymm)
    (t : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose) i j =
      S (Fin.succ i) (Fin.succ j) - t i * S 0 (Fin.succ j) - t j * S 0 (Fin.succ i) +
        t i * t j * S 0 0 := by
  rw [ratioLinearMatrix_mul_transpose_apply, hS.apply (Fin.succ i) 0]

/-- Diagonal variance form of `ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose` for
symmetric `S`. -/
theorem ratioLinearMatrix_mul_transpose_diag
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.IsSymm)
    (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose) i i =
      S (Fin.succ i) (Fin.succ i) + t i ^ 2 * S 0 0 - 2 * t i * S 0 (Fin.succ i) := by
  rw [ratioLinearMatrix_mul_transpose_apply_of_isSymm hS t i i]
  ring

/-- When `S` is positive definite, the transformed covariance matrix
`ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose` is positive definite. -/
theorem posDef_ratioLinearMatrix_mul_transpose {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : S.PosDef) (t : EuclideanSpace ℝ (Fin d)) :
    (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose).PosDef := by
  have hinj : Function.Injective (ratioLinearMatrix t).vecMul := by
    intro v₁ v₂ hv
    ext i
    have hi := congrArg (fun w : Fin (d + 1) → ℝ ↦ w (Fin.succ i)) hv
    simpa [Matrix.vecMul, dotProduct, ratioLinearMatrix_succ] using hi
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same hinj

/-- Normal approximation error bound between `normalRatioMeasure μ S` and the transformed
multivariate Gaussian law on orthants `{z | ∀ i, z i < 0}`. -/
theorem abs_normalRatioMeasure_lt_sub_multivariateGaussian_le
    (μ : EuclideanSpace ℝ (Fin (d + 1))) {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : S.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    |(normalRatioMeasure μ S).real {y | ∀ i, y i < t i} -
        (multivariateGaussian ((ratioLinearMatrix t).toEuclideanLin μ)
          (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose)).real
          {z | ∀ i, z i < 0}| ≤
      (multivariateGaussian μ S).real {x | x 0 ≤ 0} := by
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i < 0} := by
    have heq : {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i < 0} =
        ⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | z i < 0} := by ext z; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ measurable_const
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  have hmeas : Measurable (ratioLinearDiff t) :=
    measurable_ratioLinearDiff.comp (measurable_const.prodMk measurable_id)
  have hpush : (multivariateGaussian ((ratioLinearMatrix t).toEuclideanLin μ)
        (ratioLinearMatrix t * S * (ratioLinearMatrix t).transpose)).real
        {z | ∀ i, z i < 0} =
      (multivariateGaussian μ S).real {x | ∀ i, ratioLinearDiff t x i < 0} := by
    rw [← map_ratioLinearDiff_multivariateGaussian μ hS t, Measure.real,
      Measure.map_apply hmeas hset]
    rfl
  rw [hpush]
  exact abs_normalRatioMeasure_lt_sub_ratioLinearDiff_lt_le μ S t

end LinearGaussianLaw

/-! ### 3. Section 3 Worked Trivariate Example and Gaussian Tail Bound -/

section WorkedExample

/-- Mean verification for the Section 3 example:
`(ratioLinearMatrix exampleThreshold2).toEuclideanLin exampleMean3 = exampleOutMean2`. -/
theorem exampleOutMean_eq :
    (ratioLinearMatrix exampleThreshold2).toEuclideanLin exampleMean3 = exampleOutMean2 := by
  ext i
  rw [ratioLinearMatrix_mulVec_apply]
  fin_cases i <;> simp <;> norm_num

/-- `(0, 0)` variance verification for the Section 3 example: `Var(y - 2x) = 3`. -/
theorem exampleOutCov_zero_zero :
    (ratioLinearMatrix exampleThreshold2 * exampleCov3 *
      (ratioLinearMatrix exampleThreshold2).transpose) 0 0 = 3 := by
  rw [ratioLinearMatrix_mul_transpose_apply]
  simp
  norm_num

/-- `(1, 1)` variance verification for the Section 3 example: `Var(z - 3x) = 7`. -/
theorem exampleOutCov_one_one :
    (ratioLinearMatrix exampleThreshold2 * exampleCov3 *
      (ratioLinearMatrix exampleThreshold2).transpose) 1 1 = 7 := by
  rw [ratioLinearMatrix_mul_transpose_apply]
  simp
  norm_num

/-- `(0, 1)` covariance verification for the Section 3 example: `Cov(y - 2x, z - 3x) = 4`. -/
theorem exampleOutCov_zero_one :
    (ratioLinearMatrix exampleThreshold2 * exampleCov3 *
      (ratioLinearMatrix exampleThreshold2).transpose) 0 1 = 4 := by
  rw [ratioLinearMatrix_mul_transpose_apply]
  simp
  norm_num

/-- Full covariance matrix identity for the Section 3 example. -/
theorem exampleOutCov_eq :
    ratioLinearMatrix exampleThreshold2 * exampleCov3 *
      (ratioLinearMatrix exampleThreshold2).transpose = exampleOutCov2 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using exampleOutCov_zero_zero
  · simpa using exampleOutCov_zero_one
  · rw [ratioLinearMatrix_mul_transpose_apply]
    simp
    norm_num
  · simpa using exampleOutCov_one_one

/-- Exact multivariate Gaussian law of `ratioLinearDiff exampleThreshold2` in the Section 3
example. -/
theorem map_ratioLinearDiff_example :
    (multivariateGaussian exampleMean3 exampleCov3).map (ratioLinearDiff exampleThreshold2) =
      multivariateGaussian exampleOutMean2 exampleOutCov2 := by
  rw [map_ratioLinearDiff_multivariateGaussian exampleMean3 exampleCov3_posDef.posSemidef
    exampleThreshold2, exampleOutMean_eq, exampleOutCov_eq]

/-- Off-diagonal entry of the repaired covariance matrix `exampleOutCov2` equals `4`. -/
theorem exampleOutCov2_zero_one : exampleOutCov2 0 1 = 4 := by simp

/-- Off-diagonal entry of the source literal covariance matrix `exampleOutCov2Lit` equals `9 / 2`.
-/
theorem exampleOutCov2Lit_zero_one : exampleOutCov2Lit 0 1 = 9 / 2 := by simp

/-- Erratum 3 witness: the exact transformed covariance `exampleOutCov2` differs from the source
literal covariance `exampleOutCov2Lit`. -/
theorem exampleOutCov2_ne_exampleOutCov2Lit : exampleOutCov2 ≠ exampleOutCov2Lit := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [exampleOutCov2_zero_one, exampleOutCov2Lit_zero_one] at h01
  norm_num at h01

/-- Gaussian Chernoff tail bound on `{x | x 0 ≤ 0}` in the Section 3 example:
`(multivariateGaussian exampleMean3 exampleCov3).real {x | x 0 ≤ 0} ≤ Real.exp (-50)`. -/
theorem measureReal_example_coord_zero_nonpos_le :
    (multivariateGaussian exampleMean3 exampleCov3).real {x | x 0 ≤ 0} ≤ Real.exp (-50) := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := exampleMean3) exampleCov3_posDef.posSemidef (i := 0)
  have hmean : exampleMean3 0 = 10 := by simp
  have hvar : (exampleCov3 0 0).toNNReal = 1 := by simp
  rw [hmean, hvar] at hmp
  have heq : (multivariateGaussian exampleMean3 exampleCov3).real {x | x 0 ≤ 0} =
      (gaussianReal 10 1).real (Set.Iic 0) := by
    rw [← hmp.map_eq, Measure.real, Measure.real,
      Measure.map_apply (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
        measurableSet_Iic]
    rfl
  rw [heq]
  have hch := measure_le_le_exp_mul_mgf (μ := gaussianReal 10 1) (X := id) (t := -10) 0
    (by norm_num) (integrable_exp_mul_gaussianReal (-10))
  have hmgf : mgf id (gaussianReal 10 1) (-10) = Real.exp (-50) := by
    rw [mgf_id_gaussianReal]
    norm_num
  simpa [Set.Iic, hmgf] using hch

/-- Combined approximation error bound for the Section 3 numerical example: the bivariate normal
approximation `multivariateGaussian exampleOutMean2 exampleOutCov2` agrees with the exact
normal-ratio orthant probability to within `Real.exp (-50)`. -/
theorem abs_normalRatioMeasure_example_lt_sub_le :
    |(normalRatioMeasure exampleMean3 exampleCov3).real {y | ∀ i, y i < exampleThreshold2 i} -
        (multivariateGaussian exampleOutMean2 exampleOutCov2).real {z | ∀ i, z i < 0}| ≤
      Real.exp (-50) := by
  have h := abs_normalRatioMeasure_lt_sub_multivariateGaussian_le
    exampleMean3 exampleCov3_posDef.posSemidef exampleThreshold2
  rw [exampleOutMean_eq, exampleOutCov_eq] at h
  exact h.trans measureReal_example_coord_zero_nonpos_le

end WorkedExample

/-! ### 4. Section 5 Marsaglia (1965) Bivariate Normal-Ratio Standardization -/

section MarsagliaReduction

private lemma multivariateGaussian_one_finTwo_eq_map_prod :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  have hpi : (Measure.pi fun i : Fin 2 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map MeasurableEquiv.finTwoArrow.symm := by
    simpa using (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm.map_eq.symm
  rw [hpi, Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    MeasurableEquiv.finTwoArrow.symm.measurable]
  rfl

private lemma gaussianReal_prod_eq_zero_ae {b : ℝ} :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | b + p.2 = 0} = 0 := by
  have hset : {p : ℝ × ℝ | b + p.2 = 0} = (Set.univ : Set ℝ) ×ˢ {-b} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · intro hp; linarith
    · intro hp; linarith
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hset, Measure.prod_prod, measure_singleton, mul_zero]

private lemma marsaglia_affine_cov {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h11 : 0 < S 1 1) {σ₁ τ c ε₁ ε₂ : ℝ}
    (hσ₁_sq : σ₁ ^ 2 = S 1 1) (hτ_sq : τ ^ 2 = S 0 0 - S 0 1 ^ 2 / S 1 1)
    (hc : c = S 0 1 / S 1 1) (hε₁_sq : ε₁ ^ 2 = 1) (hε₂_sq : ε₂ ^ 2 = 1) :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![ε₁ * τ, c * ε₂ * σ₁], ![0, ε₂ * σ₁]]
    L * 1 * L.transpose = S := by
  intro L
  have hsymm : S 1 0 = S 0 1 := by simpa using hS.isHermitian.apply 0 1
  rw [Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue]
  · calc (ε₁ * τ) * (ε₁ * τ) + (c * ε₂ * σ₁) * (c * ε₂ * σ₁)
        = ε₁ ^ 2 * τ ^ 2 + c ^ 2 * ε₂ ^ 2 * σ₁ ^ 2 := by ring
      _ = S 0 0 - S 0 1 ^ 2 / S 1 1 + (S 0 1 / S 1 1) ^ 2 * S 1 1 := by
        rw [hε₁_sq, hε₂_sq, hτ_sq, hσ₁_sq, hc]; ring
      _ = S 0 0 := by field_simp [h11.ne']; ring
  · calc (ε₁ * τ) * 0 + (c * ε₂ * σ₁) * (ε₂ * σ₁)
        = c * ε₂ ^ 2 * σ₁ ^ 2 := by ring
      _ = (S 0 1 / S 1 1) * S 1 1 := by rw [hε₂_sq, mul_one, hσ₁_sq, hc]
      _ = S 0 1 := by field_simp [h11.ne']
  · calc 0 * (ε₁ * τ) + (ε₂ * σ₁) * (c * ε₂ * σ₁)
        = c * ε₂ ^ 2 * σ₁ ^ 2 := by ring
      _ = (S 0 1 / S 1 1) * S 1 1 := by rw [hε₂_sq, mul_one, hσ₁_sq, hc]
      _ = S 0 1 := by field_simp [h11.ne']
    exact hsymm.symm
  · calc (0 : ℝ) * 0 + (ε₂ * σ₁) * (ε₂ * σ₁)
        = ε₂ ^ 2 * σ₁ ^ 2 := by ring
      _ = S 1 1 := by rw [hε₂_sq, one_mul, hσ₁_sq]

private lemma measurable_prod_toLp2 :
    Measurable (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using measurable_fst
  · simpa using measurable_snd

/-- Marsaglia (1965) bivariate normal-ratio standardization (Section 5): for any bivariate
Gaussian `multivariateGaussian μ S` with `S.PosSemidef`, positive denominator variance
`0 < S 1 1`, and rank-one compatibility `0 < S.det ∨ μ 0 = S 0 1 / S 1 1 * μ 1`, there exist
constants `c, d, a, b : ℝ` with `0 ≤ a` and `0 ≤ b` such that the law of `x 0 / x 1` equals the
pushforward of `(gaussianReal 0 1).prod (gaussianReal 0 1)` along
`(X, Y) ↦ c + d * (a + X) / (b + Y)`. -/
theorem marsaglia_ratio_reduction (μ : EuclideanSpace ℝ (Fin 2)) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h11 : 0 < S 1 1) (hdeg : 0 < S.det ∨ μ 0 = S 0 1 / S 1 1 * μ 1) :
    ∃ c d a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (multivariateGaussian μ S).map (fun x ↦ x 0 / x 1) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) := by
  have hsymm : S 1 0 = S 0 1 := by simpa using hS.isHermitian.apply 0 1
  have hdet_formula : S.det = S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsymm]; ring
  have hv_nonneg : 0 ≤ S 0 0 - S 0 1 ^ 2 / S 1 1 := by
    have hrew : S 0 0 - S 0 1 ^ 2 / S 1 1 = S.det / S 1 1 := by
      rw [hdet_formula]; field_simp [h11.ne']
    rw [hrew]; exact div_nonneg hS.det_nonneg h11.le
  let σ₁ : ℝ := √(S 1 1)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr h11
  let c : ℝ := S 0 1 / S 1 1
  let mU : ℝ := μ 0 - c * μ 1
  let τ : ℝ := √(S 0 0 - S 0 1 ^ 2 / S 1 1)
  let ε₁ : ℝ := if 0 ≤ mU then 1 else -1
  let ε₂ : ℝ := if 0 ≤ μ 1 then 1 else -1
  have hε₁_sq : ε₁ ^ 2 = 1 := by by_cases h : 0 ≤ mU <;> simp [ε₁, h]
  have hε₂_sq : ε₂ ^ 2 = 1 := by by_cases h : 0 ≤ μ 1 <;> simp [ε₂, h]
  have hε₁_mul : ε₁ * mU = |mU| := by
    by_cases h : 0 ≤ mU
    · simp [ε₁, h, abs_of_nonneg]
    · simp [ε₁, h, abs_of_neg (lt_of_not_ge h)]
  have hε₂_mul : ε₂ * μ 1 = |μ 1| := by
    by_cases h : 0 ≤ μ 1
    · simp [ε₂, h, abs_of_nonneg]
    · simp [ε₂, h, abs_of_neg (lt_of_not_ge h)]
  let a : ℝ := |mU| / τ
  let b : ℝ := |μ 1| / σ₁
  let d : ℝ := ε₁ * ε₂ * (τ / σ₁)
  refine ⟨c, d, a, b, div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),
    div_nonneg (abs_nonneg _) hσ₁.le, ?_⟩
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![ε₁ * τ, c * ε₂ * σ₁], ![0, ε₂ * σ₁]]
  have hLcov : L * 1 * L.transpose = S :=
    marsaglia_affine_cov hS h11 (Real.sq_sqrt h11.le) (Real.sq_sqrt hv_nonneg) rfl hε₁_sq hε₂_sq
  have hlaw : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) =
      multivariateGaussian μ S := by
    have hmap_aff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L μ
    rw [map_zero, zero_add, hLcov] at hmap_aff
    have hcomp : (fun p : ℝ × ℝ ↦ L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x + μ) ∘
          (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_prod_toLp2,
      multivariateGaussian_one_finTwo_eq_map_prod, hmap_aff]
  have hratio_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / x 1) :=
    Measurable.div (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have haff_meas : Measurable
      (fun p : ℝ × ℝ ↦ L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) :=
    (Measurable.add (L.toEuclideanLin.continuous_of_finiteDimensional.measurable)
      measurable_const).comp measurable_prod_toLp2
  rw [← hlaw, Measure.map_map hratio_meas haff_meas]
  refine Measure.map_congr ?_
  have hzero_ae : ∀ᵐ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)), b + p.2 ≠ 0 := by
    rw [ae_iff]; simpa [not_not] using gaussianReal_prod_eq_zero_ae (b := b)
  filter_upwards [hzero_ae] with p hp
  have hε₁_mU_sq : ε₁ * |mU| = mU := by
    rw [← hε₁_mul, ← mul_assoc, ← sq, hε₁_sq, one_mul]
  have hε₂_μ1_sq : ε₂ * |μ 1| = μ 1 := by
    rw [← hε₂_mul, ← mul_assoc, ← sq, hε₂_sq, one_mul]
  have hτ_a : ε₁ * τ * a = mU := by
    by_cases hτ : τ = 0
    · have hdet0 : S.det = 0 := by
        have hsq : τ ^ 2 = 0 := by simp [hτ]
        have hv0 : S 0 0 - S 0 1 ^ 2 / S 1 1 = 0 := by
          rw [← Real.sq_sqrt hv_nonneg]; exact hsq
        rw [hdet_formula, sub_eq_zero.mp hv0]; field_simp [h11.ne']; ring
      rcases hdeg with hdet_pos | hμ0
      · exact absurd hdet0 hdet_pos.ne'
      · have hmU0 : mU = 0 := by simp [mU, c, hμ0]
        simp [hτ, hmU0]
    · dsimp only [a]; rw [mul_assoc, mul_div_cancel₀ _ hτ, hε₁_mU_sq]
  have hσ₁_b : ε₂ * σ₁ * b = μ 1 := by
    dsimp only [b]; rw [mul_assoc, mul_div_cancel₀ _ hσ₁.ne', hε₂_μ1_sq]
  have hcoord0 : (L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) 0 =
      ε₁ * τ * (a + p.1) + c * (ε₂ * σ₁ * (b + p.2)) := by
    have h0 : (L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) 0 =
        ε₁ * τ * p.1 + c * ε₂ * σ₁ * p.2 + μ 0 := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
    rw [h0]
    calc ε₁ * τ * p.1 + c * ε₂ * σ₁ * p.2 + μ 0
        = (ε₁ * τ * a + ε₁ * τ * p.1) + c * (ε₂ * σ₁ * b + ε₂ * σ₁ * p.2) := by
          rw [hτ_a, hσ₁_b]; simp only [mU]; ring
      _ = ε₁ * τ * (a + p.1) + c * (ε₂ * σ₁ * (b + p.2)) := by ring
  have hcoord1 : (L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) 1 =
      ε₂ * σ₁ * (b + p.2) := by
    have h1 : (L.toEuclideanLin (WithLp.toLp 2 ![p.1, p.2]) + μ) 1 =
        ε₂ * σ₁ * p.2 + μ 1 := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
    rw [h1, ← hσ₁_b]; ring
  have hε₂_ne : ε₂ ≠ 0 := by by_cases h : 0 ≤ μ 1 <;> simp [ε₂, h]
  have hW_ne : ε₂ * σ₁ * (b + p.2) ≠ 0 := mul_ne_zero (mul_ne_zero hε₂_ne hσ₁.ne') hp
  simp only [Function.comp_apply]
  rw [hcoord0, hcoord1, add_div, mul_div_cancel_right₀ _ hW_ne, add_comm c]
  congr 1
  dsimp only [d]
  calc (ε₁ * τ * (a + p.1)) / (ε₂ * σ₁ * (b + p.2))
      = (ε₁ * τ * (a + p.1) * ε₂ ^ 2) / (ε₂ * σ₁ * (b + p.2)) := by rw [hε₂_sq, mul_one]
    _ = ε₁ * ε₂ * (τ / σ₁) * (a + p.1) / (b + p.2) := by field_simp [hε₂_ne, hσ₁.ne', hp]

/-- Marsaglia (1965) bivariate normal-ratio standardization for every positive-definite bivariate
Gaussian law `multivariateGaussian μ S`. -/
theorem marsaglia_ratio_reduction_of_posDef (μ : EuclideanSpace ℝ (Fin 2))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∃ c d a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (multivariateGaussian μ S).map (fun x ↦ x 0 / x 1) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) :=
  marsaglia_ratio_reduction μ hS.posSemidef hS.diag_pos (Or.inl hS.det_pos)

private lemma gaussianReal_zero_one_Ioo_ge {u v M : ℝ} (huv : u ≤ v)
    (hu : -M ≤ u) (hv : v ≤ M) :
    ENNReal.ofReal ((v - u) * gaussianPDFReal 0 1 M) ≤ gaussianReal 0 1 (Set.Ioo u v) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioo u v)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnonneg : 0 ≤ gaussianPDFReal 0 1 M := gaussianPDFReal_nonneg 0 1 M
  have hle : ∀ x ∈ Set.Ioo u v, gaussianPDFReal 0 1 M ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hxabs : |x| ≤ M := abs_le.mpr ⟨by linarith [hx.1, hu], by linarith [hx.2, hv]⟩
    have hm0 : 0 ≤ M := le_trans (abs_nonneg x) hxabs
    have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 (abs_nonneg x) hm0 hxabs
    rcases le_total 0 x with hx0 | hx0
    · simpa [abs_of_nonneg hx0] using hanti
    · have hneg := TauCeti.Probability.gaussianPDFReal_zero_neg 1 x
      rw [← hneg]
      simpa [abs_of_nonpos hx0] using hanti
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioo u v) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint
    measurableSet_Ioo hle
  have hconst : ∫ _x in Set.Ioo u v, gaussianPDFReal 0 1 M =
      (v - u) * gaussianPDFReal 0 1 M := by
    simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  linarith

private lemma reciprocal_gaussianReal_Ioo_le {ε : ℝ} (hε_pos : 0 < ε) :
    ((gaussianReal 0 1).map (fun w : ℝ ↦ 1 / w)).real (Set.Ioo (-ε) ε) ≤
      2 * Real.exp (-(1 / (2 * ε ^ 2))) := by
  rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioo]
  have hsub : (fun w : ℝ ↦ 1 / w) ⁻¹' Set.Ioo (-ε) ε ⊆
      ({0} : Set ℝ) ∪ ({w : ℝ | 1 / ε ≤ w} ∪ {w : ℝ | w ≤ -(1 / ε)}) := by
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · right
      have habs : |1 / w| < ε := abs_lt.mpr hw
      rw [one_div, abs_inv, inv_lt_comm₀ (abs_pos.mpr hw0) hε_pos] at habs
      rcases le_or_gt 0 w with hwpos | hwneg
      · left; rw [abs_of_nonneg hwpos] at habs; simpa [one_div] using habs.le
      · right
        rw [abs_of_neg hwneg] at habs
        have hwle : w ≤ -ε⁻¹ := by linarith
        simpa [one_div] using hwle
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h0 : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := measure_singleton 0
  have hupper : (gaussianReal 0 1).real {w : ℝ | 1 / ε ≤ w} ≤
      Real.exp (-(1 / (2 * ε ^ 2))) := by
    have hch := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := 1 / ε)
      (1 / ε) (by positivity) (integrable_exp_mul_gaussianReal (1 / ε))
    have hmgf : mgf id (gaussianReal 0 1) (1 / ε) = Real.exp (1 / (2 * ε ^ 2)) := by
      rw [mgf_id_gaussianReal]; simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
      congr 1; ring
    have hset : {ω : ℝ | 1 / ε ≤ id ω} = {w : ℝ | 1 / ε ≤ w} := rfl
    rw [hset, hmgf, ← Real.exp_add] at hch
    have hexp_eq : -(1 / ε) * (1 / ε) + 1 / (2 * ε ^ 2) = -(1 / (2 * ε ^ 2)) := by ring
    rwa [hexp_eq] at hch
  have hlower : (gaussianReal 0 1).real {w : ℝ | w ≤ -(1 / ε)} ≤
      Real.exp (-(1 / (2 * ε ^ 2))) := by
    have hch := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := -(1 / ε))
      (-(1 / ε)) (by linarith [show (0 : ℝ) < 1 / ε by positivity])
      (integrable_exp_mul_gaussianReal (-(1 / ε)))
    have hmgf : mgf id (gaussianReal 0 1) (-(1 / ε)) = Real.exp (1 / (2 * ε ^ 2)) := by
      rw [mgf_id_gaussianReal]; simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
      congr 1; ring
    have hset : {ω : ℝ | id ω ≤ -(1 / ε)} = {w : ℝ | w ≤ -(1 / ε)} := rfl
    rw [hset, hmgf, ← Real.exp_add] at hch
    have hexp_eq : -(-(1 / ε)) * -(1 / ε) + 1 / (2 * ε ^ 2) = -(1 / (2 * ε ^ 2)) := by ring
    rwa [hexp_eq] at hch
  have hunion : (gaussianReal 0 1) ((fun w : ℝ ↦ 1 / w) ⁻¹' Set.Ioo (-ε) ε) ≤
      (gaussianReal 0 1) {w : ℝ | 1 / ε ≤ w} + (gaussianReal 0 1) {w : ℝ | w ≤ -(1 / ε)} := by
    calc (gaussianReal 0 1) ((fun w : ℝ ↦ 1 / w) ⁻¹' Set.Ioo (-ε) ε)
        ≤ (gaussianReal 0 1) (({0} : Set ℝ) ∪
            ({w : ℝ | 1 / ε ≤ w} ∪ {w : ℝ | w ≤ -(1 / ε)})) := measure_mono hsub
      _ ≤ (gaussianReal 0 1) {0} + ((gaussianReal 0 1) {w : ℝ | 1 / ε ≤ w} +
            (gaussianReal 0 1) {w : ℝ | w ≤ -(1 / ε)}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = _ := by rw [h0, zero_add]
  calc ((gaussianReal 0 1) ((fun w : ℝ ↦ 1 / w) ⁻¹' Set.Ioo (-ε) ε)).toReal
      ≤ ((gaussianReal 0 1) {w : ℝ | 1 / ε ≤ w} +
          (gaussianReal 0 1) {w : ℝ | w ≤ -(1 / ε)}).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          hunion
    _ = (gaussianReal 0 1).real {w : ℝ | 1 / ε ≤ w} +
          (gaussianReal 0 1).real {w : ℝ | w ≤ -(1 / ε)} := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; rfl
    _ ≤ Real.exp (-(1 / (2 * ε ^ 2))) + Real.exp (-(1 / (2 * ε ^ 2))) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-(1 / (2 * ε ^ 2))) := by ring

private lemma marsaglia_rect_subset {c d a b ε : ℝ} (hd : d ≠ 0) (hε_pos : 0 < ε) :
    Set.Ioo (-c / d - a - ε / (4 * |d|)) (-c / d - a + ε / (4 * |d|)) ×ˢ
        Set.Ioo (1 - b) (1 - b + ε / (4 * (|c| + 1))) ⊆
      (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) ⁻¹' Set.Ioo (-ε) ε := by
  intro p ⟨hp1, hp2⟩
  have hby_gt1 : 1 < b + p.2 := by linarith [hp2.1]
  have hby_lt : b + p.2 - 1 < ε / (4 * (|c| + 1)) := by linarith [hp2.2]
  have hby_nonneg : 0 ≤ b + p.2 - 1 := by linarith
  have hnum1 : |c * (b + p.2 - 1)| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg hby_nonneg]
    have hc1 : |c| < |c| + 1 := lt_add_one _
    calc |c| * (b + p.2 - 1) ≤ |c| * (ε / (4 * (|c| + 1))) := by gcongr
      _ < (|c| + 1) * (ε / (4 * (|c| + 1))) := by gcongr
      _ = ε / 4 := by field_simp [show |c| + 1 ≠ 0 by positivity]
  have hnum2 : |c + d * (a + p.1)| < ε / 4 := by
    have hd_abs : 0 < |d| := abs_pos.mpr hd
    have hp1_abs : |p.1 - (-c / d - a)| < ε / (4 * |d|) := by
      rw [abs_lt]; constructor <;> linarith [hp1.1, hp1.2]
    have hid : c + d * (a + p.1) = d * (p.1 - (-c / d - a)) := by field_simp [hd]; ring
    rw [hid, abs_mul]
    calc |d| * |p.1 - (-c / d - a)| < |d| * (ε / (4 * |d|)) := by gcongr
      _ = ε / 4 := by field_simp [hd_abs.ne']
  have hrew : c + d * (a + p.1) / (b + p.2) =
      (c * (b + p.2 - 1) + (c + d * (a + p.1))) / (b + p.2) := by
    field_simp [show b + p.2 ≠ 0 by linarith]; ring
  have habs_denom : |b + p.2| = b + p.2 := abs_of_pos (by linarith)
  have hfull : |c + d * (a + p.1) / (b + p.2)| < ε := by
    rw [hrew, abs_div, habs_denom]
    have hlt : |c * (b + p.2 - 1)| + |c + d * (a + p.1)| < ε / 4 + ε / 4 :=
      add_lt_add hnum1 hnum2
    have hnonneg : 0 ≤ |c * (b + p.2 - 1)| + |c + d * (a + p.1)| := by positivity
    calc |c * (b + p.2 - 1) + (c + d * (a + p.1))| / (b + p.2)
        ≤ (|c * (b + p.2 - 1)| + |c + d * (a + p.1)|) / (b + p.2) := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|c * (b + p.2 - 1)| + |c + d * (a + p.1)|) / 1 := by gcongr
      _ < (ε / 4 + ε / 4) / 1 := by gcongr
      _ < ε := by linarith
  exact abs_lt.mp hfull

private lemma marsaglia_form_Ioo_ge (c d a b : ℝ) (hd : d ≠ 0) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2) (hε_d : ε ≤ 2 * |d|) :
    let C₀ : ℝ := gaussianPDFReal 0 1 (|c / d| + |a| + 1) *
      gaussianPDFReal 0 1 (|b| + 2) / (8 * |d| * (|c| + 1))
    C₀ * ε ^ 2 ≤ (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2))).real (Set.Ioo (-ε) ε) := by
  intro C₀
  have hd_abs : 0 < |d| := abs_pos.mpr hd
  have hpos1 : 0 < gaussianPDFReal 0 1 (|c / d| + |a| + 1) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hm_rhs : Measurable (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) := by fun_prop
  rw [Measure.real, Measure.map_apply hm_rhs measurableSet_Ioo]
  let u₁ : ℝ := -c / d - a - ε / (4 * |d|)
  let v₁ : ℝ := -c / d - a + ε / (4 * |d|)
  let u₂ : ℝ := 1 - b
  let v₂ : ℝ := 1 - b + ε / (4 * (|c| + 1))
  have hε_div_d : ε / (4 * |d|) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hε_div_c : ε / (4 * (|c| + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ |c| := abs_nonneg _; linarith
  have h1 : ENNReal.ofReal ((v₁ - u₁) * gaussianPDFReal 0 1 (|c / d| + |a| + 1)) ≤
      gaussianReal 0 1 (Set.Ioo u₁ v₁) := by
    refine gaussianReal_zero_one_Ioo_ge
      (by dsimp [u₁, v₁]; linarith [div_pos hε_pos (by positivity : 0 < 4 * |d|)]) ?_ ?_
    · dsimp only [u₁]
      have hle1 : -|c / d| ≤ -c / d := by rw [neg_div]; exact neg_le_neg (le_abs_self _)
      have hle2 : -|a| ≤ -a := neg_le_neg (le_abs_self _)
      linarith
    · dsimp only [v₁]
      have hle1 : -c / d ≤ |c / d| := by rw [neg_div]; exact neg_le_abs _
      have hle2 : -a ≤ |a| := neg_le_abs _
      linarith
  have h2 : ENNReal.ofReal ((v₂ - u₂) * gaussianPDFReal 0 1 (|b| + 2)) ≤
      gaussianReal 0 1 (Set.Ioo u₂ v₂) := by
    refine gaussianReal_zero_one_Ioo_ge
      (by dsimp [u₂, v₂]; linarith [div_pos hε_pos (by positivity : 0 < 4 * (|c| + 1))]) ?_ ?_
    · dsimp only [u₂]; have hle : -|b| ≤ -b := neg_le_neg (le_abs_self _); linarith
    · dsimp only [v₂]; have hle : -b ≤ |b| := neg_le_abs _; linarith
  have hprod_val : ((v₁ - u₁) * gaussianPDFReal 0 1 (|c / d| + |a| + 1)) *
      ((v₂ - u₂) * gaussianPDFReal 0 1 (|b| + 2)) = C₀ * ε ^ 2 := by
    have hdiff1 : v₁ - u₁ = ε / (2 * |d|) := by dsimp [u₁, v₁]; ring
    have hdiff2 : v₂ - u₂ = ε / (4 * (|c| + 1)) := by dsimp [u₂, v₂]; ring
    rw [hdiff1, hdiff2]
    dsimp only [C₀]
    field_simp [hd_abs.ne', show |c| + 1 ≠ 0 by positivity]
    ring
  have hnonneg1 : 0 ≤ (v₁ - u₁) * gaussianPDFReal 0 1 (|c / d| + |a| + 1) :=
    mul_nonneg (sub_nonneg.mpr
      (by dsimp [u₁, v₁]; linarith [div_pos hε_pos (by positivity : 0 < 4 * |d|)])) hpos1.le
  have hprod_le : ENNReal.ofReal (C₀ * ε ^ 2) ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (Set.Ioo u₁ v₁ ×ˢ Set.Ioo u₂ v₂) := by
    rw [← hprod_val, ENNReal.ofReal_mul hnonneg1, Measure.prod_prod]
    exact mul_le_mul' h1 h2
  have hle_pre : ENNReal.ofReal (C₀ * ε ^ 2) ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) ⁻¹' Set.Ioo (-ε) ε) :=
    hprod_le.trans (measure_mono (marsaglia_rect_subset hd hε_pos))
  have hpos2 : 0 < gaussianPDFReal 0 1 (|b| + 2) := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  calc C₀ * ε ^ 2 = (ENNReal.ofReal (C₀ * ε ^ 2)).toReal :=
        (ENNReal.toReal_ofReal (by positivity)).symm
    _ ≤ (((gaussianReal 0 1).prod (gaussianReal 0 1))
          ((fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) ⁻¹' Set.Ioo (-ε) ε)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hle_pre

private lemma exp_neg_inv_two_sq_le {ε : ℝ} (hε_pos : 0 < ε) :
    Real.exp (-(1 / (2 * ε ^ 2))) ≤ 48 * ε ^ 6 := by
  let u : ℝ := 1 / (2 * ε ^ 2)
  have hu : 0 < u := by positivity
  have hpow : u ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu.le 3
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfact] at hpow
  have hinv : (Real.exp u)⁻¹ ≤ (u ^ 3 / 6)⁻¹ := inv_anti₀ (by positivity) hpow
  have hrew_u : Real.exp (-(1 / (2 * ε ^ 2))) = (Real.exp u)⁻¹ := Real.exp_neg _
  have hrhs_u : (u ^ 3 / 6)⁻¹ = 48 * ε ^ 6 := by
    dsimp only [u]; field_simp [hε_pos.ne']; ring
  linarith [hinv, hrew_u, hrhs_u]

/-- Sharpness counterexample for `marsaglia_ratio_reduction`: when `S` is only positive
semidefinite with `0 < S 1 1`, `S.det = 0`, and `μ 0 ≠ S 0 1 / S 1 1 * μ 1`, the ratio `x 0 / x 1`
is a shifted reciprocal `1 / W` and cannot be realized as `c + d * (a + X) / (b + Y)` with
independent standard normals `X, Y`. -/
theorem exists_posSemidef_not_marsaglia_ratio_reduction :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosSemidef ∧ 0 < S 1 1 ∧
        ¬ ∃ c d a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
          (multivariateGaussian μ S).map (fun x ↦ x 0 / x 1) =
            ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
              (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) := by
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    · have hquad : star x ⬝ᵥ (S *ᵥ x) = x 1 ^ 2 := by
        simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hquad]; exact sq_nonneg _
  refine ⟨μ, S, hS, by simp [S], ?_⟩
  rintro ⟨c, d, a, b, -, -, heq⟩
  have hlhs : (multivariateGaussian μ S).map (fun x ↦ x 0 / x 1) =
      (gaussianReal 0 1).map (fun w : ℝ ↦ 1 / w) := by
    have hmp0 := measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := 0)
    rw [show μ 0 = 1 by simp [μ], show (S 0 0).toNNReal = 0 by simp [S],
      gaussianReal_zero_var] at hmp0
    have hpre0 : {x : EuclideanSpace ℝ (Fin 2) | x 0 ≠ 1} = (fun x ↦ x 0) ⁻¹' {1}ᶜ := by
      ext x; simp
    have hzero0 : (multivariateGaussian μ S) {x | x 0 ≠ 1} = 0 := by
      rw [hpre0, hmp0.measure_preimage (measurableSet_singleton 1).compl.nullMeasurableSet]; simp
    have hae0 : ∀ᵐ x ∂(multivariateGaussian μ S), x 0 / x 1 = 1 / x 1 := by
      have hae : ∀ᵐ x ∂(multivariateGaussian μ S), x 0 = 1 := by rwa [ae_iff]
      filter_upwards [hae] with x hx using by rw [hx]
    have hmp1 := measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := 1)
    rw [show μ 1 = 0 by simp [μ], show (S 1 1).toNNReal = 1 by simp [S]] at hmp1
    have hcomp1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / x 1) =
        (fun w : ℝ ↦ 1 / w) ∘ (fun x ↦ x 1) := rfl
    rw [Measure.map_congr hae0, hcomp1,
      ← Measure.map_map (by fun_prop) (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable,
      hmp1.map_eq]
  rw [hlhs] at heq
  by_cases hd : d = 0
  · have hrhs : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) = Measure.dirac c := by
      rw [show (fun p : ℝ × ℝ ↦ c + d * (a + p.1) / (b + p.2)) = fun _ ↦ c by
        ext p; simp [hd]]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hrhs] at heq
    have hsing := congrArg (fun m : Measure ℝ ↦ m {c}) heq
    have hnull : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    have hsub : {w : ℝ | 1 / w = c} ⊆ ({0, c⁻¹} : Set ℝ) := by
      intro w hw
      by_cases hw0 : w = 0
      · exact Or.inl hw0
      · right; rw [← hw]; simp
    have hlhs0 : (gaussianReal 0 1).map (fun w : ℝ ↦ 1 / w) {c} = 0 := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
      exact measure_mono_null hsub
        (measure_union_null (measure_singleton 0) (measure_singleton c⁻¹))
    have hrhs1 : Measure.dirac c {c} = 1 := by simp
    rw [hlhs0, hrhs1] at hsing
    exact zero_ne_one hsing
  · have hpos1 : 0 < gaussianPDFReal 0 1 (|c / d| + |a| + 1) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hpos2 : 0 < gaussianPDFReal 0 1 (|b| + 2) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    let C₀ : ℝ := gaussianPDFReal 0 1 (|c / d| + |a| + 1) *
      gaussianPDFReal 0 1 (|b| + 2) / (8 * |d| * (|c| + 1))
    have hC₀ : 0 < C₀ := by have hd_abs : 0 < |d| := abs_pos.mpr hd; positivity
    let ε : ℝ := min (1 / 2) (min (2 * |d|) (√(C₀ / 192)))
    have hε_pos : 0 < ε := by
      have hd_abs : 0 < |d| := abs_pos.mpr hd
      exact lt_min (by norm_num) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_d : ε ≤ 2 * |d| := (min_le_right _ _).trans (min_le_left _ _)
    have hε_sq : ε ^ 2 ≤ C₀ / 192 := by
      have hle : ε ≤ √(C₀ / 192) := (min_le_right _ _).trans (min_le_right _ _)
      calc ε ^ 2 ≤ (√(C₀ / 192)) ^ 2 := by gcongr
        _ = C₀ / 192 := Real.sq_sqrt (by positivity)
    have hlhs_bound := reciprocal_gaussianReal_Ioo_le hε_pos
    have hrhs_bound := marsaglia_form_Ioo_ge c d a b hd hε_pos hε_le_half hε_le_d
    have hexp_bound := exp_neg_inv_two_sq_le hε_pos
    have hcombine : C₀ * ε ^ 2 ≤ 2 * Real.exp (-(1 / (2 * ε ^ 2))) := by
      have heq_set := congrArg (fun m : Measure ℝ ↦ m.real (Set.Ioo (-ε) ε)) heq
      linarith [hlhs_bound, hrhs_bound, heq_set]
    have hε_sq_le_one : ε ^ 2 ≤ 1 := by nlinarith [hε_le_half, hε_pos]
    have hbound2 : 2 * Real.exp (-(1 / (2 * ε ^ 2))) ≤ (C₀ / 2) * ε ^ 2 := by
      calc 2 * Real.exp (-(1 / (2 * ε ^ 2))) ≤ 2 * (48 * ε ^ 6) := by linarith
        _ = 96 * ε ^ 2 * ε ^ 2 * ε ^ 2 := by ring
        _ ≤ 96 * (C₀ / 192) * 1 * ε ^ 2 := by gcongr
        _ = (C₀ / 2) * ε ^ 2 := by ring
    have hlt : (C₀ / 2) * ε ^ 2 < C₀ * ε ^ 2 := by
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      nlinarith
    linarith

end MarsagliaReduction

end Papers.arxiv_2310_14306

end
