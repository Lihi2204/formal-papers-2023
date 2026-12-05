module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.QuadraticFormAndSpherical
public import PaperLib.Probability.Distributions.MatrixFisher

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Fisher Distribution on SO(3) and Log-Partition Gradient (§3.2)

Formalizes Section 3.2 (`Univariate_integral_reduced.tex:1011-1055`) of `arXiv:2305.07434v1`
under standard Lean axioms:

1. **Diagonal Matrix Fisher–Bingham identity (repaired `L1020`)**: relates
   `matrixFisherConst (Matrix.diagonal φ)` on `SO(3)` (probability Haar measure) to `binghamConst`
   on `S³` (surface measure `2 * π ^ 2`) and to `chiSquaredLinCombPDFReal` (`p = 4, n = 1, γ = 0`).
2. **Sphere differentiation and log-partition gradient (`L1028-1053`)**: proves `HasFDerivAt` and
   coordinate `HasDerivAt` for `binghamConst (Matrix.diagonal θ)`, its logarithm, and
   `Real.log (matrixFisherConst (Matrix.diagonal φ))`.
3. **Concrete refutations of printed `L1020` and `L1036-1038`**:
   * `L1020` prints `(1 / 2) * exp(φ₀ + φ₁ + φ₂) * C(θ)` instead of
     `(2 * π ^ 2)⁻¹ * exp(-(φ₀ + φ₁ + φ₂)) * C(θ)`: (a) `matrixFisherConst 0 = 1` vs
     `binghamConst 0 = 2 * π ^ 2` (even with `S³` mass `2`, the factor is `π ^ (-2)`, not
     `1 / 2`); (b) the exponential sign is `-`, not `+` (refuted at `φ = 0` and modulo any
     scalar Haar constant `c : ℝ` on `{0, ![1, 0, 0]}`).
   * `L1036-1038` prints `+1 - 2 * (...)` instead of `-1 - 2 * (...)`: left Haar invariance under
     sign-flip rotations makes `t ↦ matrixFisherConst (Matrix.diagonal (Function.update 0 i t))`
     even, forcing the true log-gradient at `φ = 0` to be `0` while the printed RHS equals `2`.

## Main declarations

* `Papers.«arxiv-2305.07434».matrixFisherConst_diagonal_eq_bingham`
* `Papers.«arxiv-2305.07434».binghamConst_fin_four_diagonal_eq_chiSquaredLinCombPDFReal`
* `Papers.«arxiv-2305.07434».matrixFisherConst_diagonal_eq_chiSquaredLinCombPDFReal`
* `Papers.«arxiv-2305.07434».hasFDerivAt_binghamConst_diagonal`,
  `Papers.«arxiv-2305.07434».hasDerivAt_binghamConst_diag_update`
* `Papers.«arxiv-2305.07434».hasFDerivAt_log_binghamConst_diagonal`,
  `Papers.«arxiv-2305.07434».hasDerivAt_log_binghamConst_diag_update`
* `Papers.«arxiv-2305.07434».hasFDerivAt_log_matrixFisherConst_diag`,
  `Papers.«arxiv-2305.07434».hasDerivAt_log_matrixFisherConst_diag_coord`
* `Papers.«arxiv-2305.07434».matrixFisher_printed_eq_disproof`,
  `Papers.«arxiv-2305.07434».matrixFisher_printed_grad_disproof`

## Source correspondence & errata

* `Univariate_integral_reduced.tex:1011-1022`: diagonal Matrix Fisher identity and `C(θ)`;
  `L1020` omits `(2 * π ^ 2)⁻¹` (even with `S³` mass `2`, `π ^ (-2) ≠ 1 / 2`) and flips `-` to `+`.
* `Univariate_integral_reduced.tex:1024-1055`: gradient of
  `log matrixFisherConst (Matrix.diagonal φ)`; `L1036-1038` prints `+1` instead of `-1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2305_07434

/-! ### 1. Diagonal Matrix Fisher–Bingham Identity and Link to `(11)` -/

section DiagonalMatrixFisher

/-- **Repaired diagonal Matrix Fisher identity (`Univariate_integral_reduced.tex:1020`)**:
with canonical probability Haar measure on `SO(3)` (`matrixFisherConst 0 = 1`) and surface
measure on `S³` (`binghamConst 0 = 2 * π ^ 2`), the prefactor is `(2 * π ^ 2)⁻¹` (even with `S³`
normalized to `2`, it would be `π ^ (-2)`, not `1 / 2`) and the exponential factor is
`exp (-(φ 0 + φ 1 + φ 2))` rather than `exp (+(φ 0 + φ 1 + φ 2))`. -/
theorem matrixFisherConst_diagonal_eq_bingham (φ : Fin 3 → ℝ) :
    matrixFisherConst (Matrix.diagonal φ) =
      (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(φ 0 + φ 1 + φ 2)) *
        binghamConst
          (Matrix.diagonal ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]) :=
  matrixFisherConst_diagonal_eq_binghamConst φ

private lemma diag_add_smul_one' {α : Type*} [DecidableEq α] (f : α → ℝ) (c : ℝ) :
    Matrix.diagonal (fun i ↦ f i + c) = Matrix.diagonal f + c • (1 : Matrix α α ℝ) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma binghamConst_sigma_fin_one {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    binghamConst (Matrix.diagonal fun p : Σ _ : ι, Fin 1 ↦ θ p.1) =
      binghamConst (Matrix.diagonal θ) := by
  let e : (Σ _ : ι, Fin 1) ≃ ι :=
    ⟨fun p ↦ p.1, fun i ↦ ⟨i, 0⟩, fun ⟨_, j⟩ ↦ by fin_cases j; rfl, fun _ ↦ rfl⟩
  have h := fisherBinghamConst_diagonal_equiv e θ (0 : ι → ℝ)
  rw [show WithLp.toLp 2 ((0 : ι → ℝ) ∘ e) = 0 from by ext p; simp,
    show WithLp.toLp 2 (0 : ι → ℝ) = 0 from by ext i; simp,
    show θ ∘ e = fun p : Σ _ : ι, Fin 1 ↦ θ p.1 from rfl] at h
  simpa [binghamConst_def] using h

/-- Link between a shifted `4`-dimensional diagonal Bingham normalizing constant and the univariate
chi-squared linear-combination density `chiSquaredLinCombPDFReal` (`p = 4`, `n = 1`, `γ = 0`)
referenced at `Univariate_integral_reduced.tex:1022`. -/
theorem binghamConst_fin_four_diagonal_eq_chiSquaredLinCombPDFReal (θ : Fin 4 → ℝ) {c : ℝ}
    (hc : ∀ i : Fin 4, 0 < θ i + c) :
    binghamConst (Matrix.diagonal θ) =
      Real.exp c * (2 * Real.pi ^ 2) * (1 / ∏ i : Fin 4, Real.sqrt (θ i + c)) *
        chiSquaredLinCombPDFReal (fun i ↦ θ i + c) (fun _ ↦ 1) 0 1 := by
  have hshift := binghamConst_add_smul_one (Matrix.diagonal θ) c
  rw [← diag_add_smul_one'] at hshift
  have hcb := binghamConst_eq_chiSquaredLinCombPDFReal_one hc (fun _ : Fin 4 ↦ Nat.one_pos)
  rw [binghamConst_sigma_fin_one (fun i ↦ θ i + c)] at hcb
  simp_rw [show (∑ _ : Fin 4, ((1 : ℕ) : ℝ)) / 2 = (2 : ℝ) by norm_num,
    show ∀ i : Fin 4, (θ i + c) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (θ i + c) from
      fun i ↦ by rw [Nat.cast_one, Real.sqrt_eq_rpow]] at hcb
  have hmul := congrArg (Real.exp c * ·) hshift
  rw [← mul_assoc (Real.exp c), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  rw [← hmul, hcb]; norm_num; ring

/-- Expression for `matrixFisherConst (Matrix.diagonal φ)` directly in terms of
`chiSquaredLinCombPDFReal` (`p = 4`, `n = 1`, `γ = 0`) for any shift `c` making all four Bingham
parameters strictly positive (`Univariate_integral_reduced.tex:1022`). -/
theorem matrixFisherConst_diagonal_eq_chiSquaredLinCombPDFReal (φ : Fin 3 → ℝ) {c : ℝ}
    (hc : ∀ i : Fin 4,
      0 < (![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)] : Fin 4 → ℝ) i + c) :
    matrixFisherConst (Matrix.diagonal φ) =
      Real.exp (c - (φ 0 + φ 1 + φ 2)) *
        (∏ i : Fin 4, Real.sqrt
          ((![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)] : Fin 4 → ℝ) i + c))⁻¹ *
        chiSquaredLinCombPDFReal
          (fun i : Fin 4 ↦
            (![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)] : Fin 4 → ℝ) i + c)
          (fun _ ↦ 1) 0 1 := by
  rw [matrixFisherConst_diagonal_eq_bingham,
    binghamConst_fin_four_diagonal_eq_chiSquaredLinCombPDFReal _ hc]
  have hpi : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [sub_eq_add_neg, Real.exp_add]; field_simp [hpi]

end DiagonalMatrixFisher

/-! ### 2. Differentiating `binghamConst` and `log matrixFisherConst` (`L1028-1053`) -/

section LogPartitionGradient

private lemma fisherBinghamWeight_diagonal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    fisherBinghamWeight (Matrix.diagonal θ) 0 x = -∑ i : ι, x i ^ 2 * θ i := by
  have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) θ x
  simp only [RCLike.re_to_real] at hre
  change ⟪(Matrix.diagonal θ).toEuclideanLin x, x⟫_ℝ = ∑ i : ι, ‖x i‖ ^ 2 * θ i at hre
  rw [fisherBinghamWeight_def, inner_zero_left, add_zero, real_inner_comm, hre]
  simp [Real.norm_eq_abs, sq_abs]

private def diagWeightCLM {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, (-(x i ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

private lemma diagWeightCLM_apply {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (θ : ι → ℝ) :
    diagWeightCLM x θ = -∑ i : ι, x i ^ 2 * θ i := by
  simp [diagWeightCLM, Finset.sum_neg_distrib]

private lemma norm_diagWeightCLM_le_one {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ ι) 1) : ‖diagWeightCLM x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun θ ↦ ?_
  rw [Real.norm_eq_abs, diagWeightCLM_apply, abs_neg, one_mul]
  calc |∑ i : ι, x i ^ 2 * θ i| ≤ ∑ i : ι, |x i ^ 2 * θ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, x i ^ 2 * |θ i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ i : ι, x i ^ 2 * ‖θ‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm θ i) (sq_nonneg _)
    _ = (∑ i : ι, x i ^ 2) * ‖θ‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖θ‖ := by
        rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp hx, one_pow, one_mul]

private lemma continuous_diagWeightCLM {ι : Type*} [Fintype ι] :
    Continuous (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      diagWeightCLM (x : EuclideanSpace ℝ ι)) := by
  change Continuous fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
    ∑ i : ι, (-((x : EuclideanSpace ℝ ι) i ^ 2)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hcoord : ∀ i : ι, Continuous fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (x : EuclideanSpace ℝ ι) i := fun i ↦
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  fun_prop

private lemma isFiniteMeasure_toSphere {ι : Type*} [Fintype ι] :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
  ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma sum_proj_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (i : ι) :
    (∑ j : ι, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      (Pi.single i (1 : ℝ)) = c i := by
  rw [sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Full Fréchet derivative** of `θ ↦ binghamConst (Matrix.diagonal θ)` on `ι → ℝ`. -/
theorem hasFDerivAt_binghamConst_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ₀ : ι → ℝ) :
    HasFDerivAt (fun θ : ι → ℝ ↦ binghamConst (Matrix.diagonal θ))
      (∑ i : ι, (-∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
          (x : EuclideanSpace ℝ ι) i ^ 2 *
            Real.exp (fisherBinghamWeight (Matrix.diagonal θ₀) 0 x)
          ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      θ₀ := by
  let μ := (volume : Measure (EuclideanSpace ℝ ι)).toSphere
  have : IsFiniteMeasure μ := isFiniteMeasure_toSphere
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ ι) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1)
  let F (θ : ι → ℝ) (x : sphere (0 : EuclideanSpace ℝ ι) 1) : ℝ :=
    Real.exp (diagWeightCLM (x : EuclideanSpace ℝ ι) θ)
  let F' (θ : ι → ℝ) (x : sphere (0 : EuclideanSpace ℝ ι) 1) : (ι → ℝ) →L[ℝ] ℝ :=
    (F θ x) • diagWeightCLM (x : EuclideanSpace ℝ ι)
  have h_eq : (fun θ : ι → ℝ ↦ binghamConst (Matrix.diagonal θ)) = fun θ ↦ ∫ x, F θ x ∂μ := by
    funext θ; rw [binghamConst_def, fisherBinghamConst_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [F]; rw [fisherBinghamWeight_diagonal_zero, diagWeightCLM_apply])
  have hF_cont : ∀ θ : ι → ℝ, Continuous (F θ) := fun θ ↦
    Real.continuous_exp.comp
      ((ContinuousLinearMap.apply ℝ ℝ θ).continuous.comp continuous_diagWeightCLM)
  have hF'_cont : Continuous (F' θ₀) := (hF_cont θ₀).smul continuous_diagWeightCLM
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (x₀ := θ₀) (s := Metric.ball θ₀ 1) (μ := μ)
    (bound := fun _ ↦ Real.exp (‖θ₀‖ + 1)) (Metric.ball_mem_nhds θ₀ one_pos)
    (Filter.Eventually.of_forall fun θ ↦ (hF_cont θ).aestronglyMeasurable)
    ((hF_cont θ₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x θ hθ ↦ by
      have hx : ‖diagWeightCLM (x : EuclideanSpace ℝ ι)‖ ≤ 1 := norm_diagWeightCLM_le_one x.2
      have htri := norm_add_le (θ - θ₀) θ₀; rw [sub_add_cancel] at htri
      have hball : ‖θ - θ₀‖ < 1 := Metric.mem_ball.mp hθ
      have hθnorm : ‖θ‖ ≤ ‖θ₀‖ + 1 := by linarith
      have harg : diagWeightCLM (x : EuclideanSpace ℝ ι) θ ≤ ‖θ₀‖ + 1 :=
        (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul hx hθnorm (norm_nonneg _) zero_le_one).trans (one_mul _).le))
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
        (by simpa [F] using Real.exp_le_exp.mpr harg))
    (integrable_const _)
    (Filter.Eventually.of_forall fun x θ _ ↦
      (Real.hasDerivAt_exp (diagWeightCLM (x : EuclideanSpace ℝ ι) θ)).comp_hasFDerivAt
        θ (diagWeightCLM (x : EuclideanSpace ℝ ι)).hasFDerivAt)
  have hL_eq : (∫ x, F' θ₀ x ∂μ) =
      ∑ i : ι, (-∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
          (x : EuclideanSpace ℝ ι) i ^ 2 *
            Real.exp (fisherBinghamWeight (Matrix.diagonal θ₀) 0 x)
          ∂μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
    ext h
    rw [ContinuousLinearMap.integral_apply
        (hF'_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h,
      sum_apply]
    have hterm : (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ F' θ₀ x h) =
        fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∑ i : ι,
          (-((x : EuclideanSpace ℝ ι) i ^ 2 *
            Real.exp (fisherBinghamWeight (Matrix.diagonal θ₀) 0 x))) * h i := funext fun x ↦ by
      simp only [F', smul_apply, smul_eq_mul, diagWeightCLM_apply, F,
        fisherBinghamWeight_diagonal_zero, neg_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hterm, integral_finsetSum Finset.univ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [← integral_neg, ← integral_mul_const]
    · have : Continuous fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (x : EuclideanSpace ℝ ι) i :=
        (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
      have : Continuous fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          Real.exp (fisherBinghamWeight (Matrix.diagonal θ₀) 0 x) :=
        Real.continuous_exp.comp
          ((continuous_fisherBinghamWeight (Matrix.diagonal θ₀) 0).comp continuous_subtype_val)
      exact (show Continuous fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          (-((x : EuclideanSpace ℝ ι) i ^ 2 *
            Real.exp (fisherBinghamWeight (Matrix.diagonal θ₀) 0 x))) * h i by fun_prop
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h_eq, ← hL_eq]; exact hint

/-- **Coordinate partial derivative** of `binghamConst (Matrix.diagonal ·)` along index `j`. -/
theorem hasDerivAt_binghamConst_diag_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (j : ι) :
    HasDerivAt (fun t ↦ binghamConst (Matrix.diagonal (Function.update θ j t)))
      (-∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
        (x : EuclideanSpace ℝ ι) j ^ 2 *
          Real.exp (fisherBinghamWeight (Matrix.diagonal θ) 0 x)
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere)
      (θ j) := by
  have hcomp := (hasFDerivAt_binghamConst_diagonal θ).comp_hasDerivAt_of_eq
    (θ j) (hasDerivAt_update θ j (θ j)) (Function.update_eq_self j θ).symm
  rwa [sum_proj_single] at hcomp

private lemma binghamConst_diag_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (θ : ι → ℝ) : 0 < binghamConst (Matrix.diagonal θ) := by
  rw [binghamConst_def]; exact fisherBinghamConst_pos _ _

/-- **Full Fréchet derivative** of `θ ↦ Real.log (binghamConst (Matrix.diagonal θ))`. -/
theorem hasFDerivAt_log_binghamConst_diagonal {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (θ₀ : ι → ℝ) :
    HasFDerivAt (fun θ : ι → ℝ ↦ Real.log (binghamConst (Matrix.diagonal θ)))
      (∑ i : ι,
        (deriv (fun t ↦ binghamConst (Matrix.diagonal (Function.update θ₀ i t))) (θ₀ i) /
          binghamConst (Matrix.diagonal θ₀)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      θ₀ := by
  have hlog := (hasFDerivAt_binghamConst_diagonal θ₀).log (binghamConst_diag_pos θ₀).ne'
  rw [Finset.smul_sum] at hlog
  simp_rw [smul_smul, ← (hasDerivAt_binghamConst_diag_update θ₀ _).deriv, ← div_eq_inv_mul] at hlog
  exact hlog

/-- Coordinate partial derivative of `log (binghamConst (Matrix.diagonal θ))`. -/
theorem hasDerivAt_log_binghamConst_diag_update {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (θ : ι → ℝ) (j : ι) :
    HasDerivAt (fun t ↦ Real.log (binghamConst (Matrix.diagonal (Function.update θ j t))))
      (deriv (fun t ↦ binghamConst (Matrix.diagonal (Function.update θ j t))) (θ j) /
        binghamConst (Matrix.diagonal θ))
      (θ j) := by
  have h := (hasDerivAt_binghamConst_diag_update θ j).log (by
    rw [Function.update_eq_self]; exact (binghamConst_diag_pos θ).ne')
  rw [Function.update_eq_self, div_eq_mul_inv,
    ← (hasDerivAt_binghamConst_diag_update θ j).deriv] at h
  exact h

private def fisherToBinghamCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) where
  toFun φ := ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]
  map_add' φ ψ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c φ := by ext i; fin_cases i <;> simp <;> ring
  cont := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop

private def negTraceDiagCLM : (Fin 3 → ℝ) →L[ℝ] ℝ where
  toFun φ := -(φ 0 + φ 1 + φ 2)
  map_add' φ ψ := by simp; ring
  map_smul' c φ := by simp; ring
  cont := by fun_prop

/-- **Full Fréchet gradient** of `φ ↦ Real.log (matrixFisherConst (Matrix.diagonal φ))`
(repaired `Univariate_integral_reduced.tex:1028-1038`, with leading `-1` rather than `+1`). -/
theorem hasFDerivAt_log_matrixFisherConst_diag (φ₀ : Fin 3 → ℝ) :
    HasFDerivAt (fun φ : Fin 3 → ℝ ↦ Real.log (matrixFisherConst (Matrix.diagonal φ)))
      (∑ i : Fin 3,
        (-1 - 2 *
          (deriv (fun t ↦ binghamConst (Matrix.diagonal
              (Function.update ![-2 * φ₀ 0, -2 * φ₀ 1, -2 * φ₀ 2, -2 * (φ₀ 0 + φ₀ 1 + φ₀ 2)]
                i.castSucc t))) (-2 * φ₀ i) /
              binghamConst (Matrix.diagonal
                ![-2 * φ₀ 0, -2 * φ₀ 1, -2 * φ₀ 2, -2 * (φ₀ 0 + φ₀ 1 + φ₀ 2)]) +
            deriv (fun t ↦ binghamConst (Matrix.diagonal
              (Function.update ![-2 * φ₀ 0, -2 * φ₀ 1, -2 * φ₀ 2, -2 * (φ₀ 0 + φ₀ 1 + φ₀ 2)]
                3 t))) (-2 * (φ₀ 0 + φ₀ 1 + φ₀ 2)) /
              binghamConst (Matrix.diagonal
                ![-2 * φ₀ 0, -2 * φ₀ 1, -2 * φ₀ 2, -2 * (φ₀ 0 + φ₀ 1 + φ₀ 2)]))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
      φ₀ := by
  let θ₀ : Fin 4 → ℝ := ![-2 * φ₀ 0, -2 * φ₀ 1, -2 * φ₀ 2, -2 * (φ₀ 0 + φ₀ 1 + φ₀ 2)]
  have hlog_eq : (fun φ : Fin 3 → ℝ ↦ Real.log (matrixFisherConst (Matrix.diagonal φ))) =
      fun φ ↦ Real.log (2 * Real.pi ^ 2)⁻¹ + negTraceDiagCLM φ +
        Real.log (binghamConst (Matrix.diagonal (fisherToBinghamCLM φ))) := funext fun φ ↦ by
    rw [matrixFisherConst_diagonal_eq_bingham]
    change Real.log (((2 * Real.pi ^ 2)⁻¹ * Real.exp (-(φ 0 + φ 1 + φ 2))) *
        binghamConst (Matrix.diagonal (fisherToBinghamCLM φ))) = _
    rw [Real.log_mul (mul_ne_zero (by positivity) (Real.exp_pos _).ne')
        (binghamConst_diag_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; rfl
  have hsum := ((hasFDerivAt_const (Real.log (2 * Real.pi ^ 2)⁻¹) φ₀).add
    negTraceDiagCLM.hasFDerivAt).add
    ((hasFDerivAt_log_binghamConst_diagonal θ₀).comp φ₀ fisherToBinghamCLM.hasFDerivAt)
  change HasFDerivAt
    (fun φ ↦ Real.log (2 * Real.pi ^ 2)⁻¹ + negTraceDiagCLM φ +
      Real.log (binghamConst (Matrix.diagonal (fisherToBinghamCLM φ)))) _ φ₀ at hsum
  let d : Fin 4 → ℝ := fun k ↦
    deriv (fun t ↦ binghamConst (Matrix.diagonal (Function.update θ₀ k t))) (θ₀ k) /
      binghamConst (Matrix.diagonal θ₀)
  have hder_eq :
      (0 + negTraceDiagCLM +
        (∑ k : Fin 4, d k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
          fisherToBinghamCLM) =
      ∑ i : Fin 3, (-1 - 2 * (d i.castSucc + d 3)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i := by
    ext h
    simp only [zero_add, add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, negTraceDiagCLM, fisherToBinghamCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    change -(h 0 + h 1 + h 2) + (d 0 * (-2 * h 0) + d 1 * (-2 * h 1) + d 2 * (-2 * h 2) +
        d 3 * (-2 * (h 0 + h 1 + h 2))) =
      (-1 - 2 * (d 0 + d 3)) * h 0 + (-1 - 2 * (d 1 + d 3)) * h 1 + (-1 - 2 * (d 2 + d 3)) * h 2
    ring
  rw [hder_eq] at hsum
  simp only [d, show ∀ i : Fin 3, θ₀ i.castSucc = -2 * φ₀ i from fun i ↦ by fin_cases i <;> rfl,
    show θ₀ 3 = -2 * (φ₀ 0 + φ₀ 1 + φ₀ 2) from rfl] at hsum
  rwa [hlog_eq]

/-- **Repaired coordinate partial derivatives** of `log matrixFisherConst (Matrix.diagonal φ)`
(`Univariate_integral_reduced.tex:1036-1038`): for each `i : Fin 3`, the derivative with respect
to `φ i` equals `-1 - 2 * ((∂_i log C)(θ(φ)) + (∂_3 log C)(θ(φ)))`, NOT `+1 - 2 * (...)`. -/
theorem hasDerivAt_log_matrixFisherConst_diag_coord (φ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t ↦ Real.log (matrixFisherConst (Matrix.diagonal (Function.update φ i t))))
      (-1 - 2 *
        (deriv (fun t ↦ binghamConst (Matrix.diagonal
            (Function.update ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]
              i.castSucc t))) (-2 * φ i) /
            binghamConst (Matrix.diagonal
              ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]) +
          deriv (fun t ↦ binghamConst (Matrix.diagonal
            (Function.update ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]
              3 t))) (-2 * (φ 0 + φ 1 + φ 2)) /
            binghamConst (Matrix.diagonal
              ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)])))
      (φ i) := by
  have hcomp := (hasFDerivAt_log_matrixFisherConst_diag φ).comp_hasDerivAt_of_eq
    (φ i) (hasDerivAt_update φ i (φ i)) (Function.update_eq_self i φ).symm
  rwa [sum_proj_single] at hcomp

end LogPartitionGradient

/-! ### 3. Concrete Standing-Hypothesis Disproofs (`L1020`, `L1036-1038`) -/

section Disproofs

/-- **Refutation of printed `L1020`**:
1. Literally at `φ = 0`, `matrixFisherConst (Matrix.diagonal 0) = 1 ≠ π ^ 2`, whereas the printed
   right-hand side `(1 / 2) * exp(φ₀ + φ₁ + φ₂) * C(θ)` evaluates to `π ^ 2`.
2. Even allowing an arbitrary scalar Haar normalization constant `c : ℝ`, no `c` can satisfy
   `c * matrixFisherConst (Matrix.diagonal φ) = exp(φ₀ + φ₁ + φ₂) * C(θ)` at both `φ = 0` and
   `φ = ![1, 0, 0]`, because `φ = 0` forces `c = 2 * π ^ 2` while `φ = ![1, 0, 0]` then gives
   `exp (-1) * C(θ) = exp 1 * C(θ)`. -/
theorem matrixFisher_printed_eq_disproof :
    matrixFisherConst (Matrix.diagonal (0 : Fin 3 → ℝ)) ≠
      (1 / 2 : ℝ) *
        Real.exp ((0 : Fin 3 → ℝ) 0 + (0 : Fin 3 → ℝ) 1 + (0 : Fin 3 → ℝ) 2) *
        binghamConst (Matrix.diagonal
          ![-2 * (0 : Fin 3 → ℝ) 0, -2 * (0 : Fin 3 → ℝ) 1, -2 * (0 : Fin 3 → ℝ) 2,
            -2 * ((0 : Fin 3 → ℝ) 0 + (0 : Fin 3 → ℝ) 1 + (0 : Fin 3 → ℝ) 2)]) ∧
    ¬ ∃ c : ℝ, ∀ φ : Fin 3 → ℝ,
      c * matrixFisherConst (Matrix.diagonal φ) =
        Real.exp (φ 0 + φ 1 + φ 2) *
          binghamConst (Matrix.diagonal
            ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]) := by
  have hlhs0 : matrixFisherConst (Matrix.diagonal (0 : Fin 3 → ℝ)) = 1 := by simp
  have hC0 :
      binghamConst (Matrix.diagonal
          ![-2 * (0 : Fin 3 → ℝ) 0, -2 * (0 : Fin 3 → ℝ) 1, -2 * (0 : Fin 3 → ℝ) 2,
            -2 * ((0 : Fin 3 → ℝ) 0 + (0 : Fin 3 → ℝ) 1 + (0 : Fin 3 → ℝ) 2)]) =
        2 * Real.pi ^ 2 := by
    convert binghamConst_fin_four_zero; ext i j; fin_cases i <;> fin_cases j <;> simp
  constructor
  · rw [hlhs0, hC0]; simp only [Pi.zero_apply, add_zero, Real.exp_zero, mul_one]
    nlinarith [Real.two_le_pi]
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    rw [hlhs0, hC0] at h0
    simp only [Pi.zero_apply, add_zero, Real.exp_zero, one_mul, mul_one] at h0
    have h1 := hc ![1, 0, 0]
    rw [h0, matrixFisherConst_diagonal_eq_bingham] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, add_zero] at h1
    rw [← mul_assoc (2 * Real.pi ^ 2), ← mul_assoc (2 * Real.pi ^ 2),
      mul_inv_cancel₀ (by positivity : (2 * Real.pi ^ 2 : ℝ) ≠ 0), one_mul] at h1
    exact (Real.exp_lt_exp.mpr (by norm_num : -(1 : ℝ) < 1)).ne
      (mul_right_cancel₀ (binghamConst_diag_pos _).ne' h1)

private lemma mem_specialOrthogonalGroup_diagonal_sign (s : Fin 3 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hdet : ∏ i : Fin 3, s i = 1) :
    Matrix.diagonal s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [Matrix.det_diagonal]; exact hdet⟩
  ext i j; by_cases hij : i = j
  · subst hij; rcases hs i with h | h <;> simp [h]
  · simp [hij]

private lemma matrixFisherConst_diag_update_zero_even (i : Fin 3) (t : ℝ) :
    matrixFisherConst (Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i (-t))) =
      matrixFisherConst (Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i t)) := by
  let s : Fin 3 → ℝ := match i with | 0 => ![-1, -1, 1] | 1 => ![-1, -1, 1] | 2 => ![-1, 1, -1]
  let J : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨Matrix.diagonal s, mem_specialOrthogonalGroup_diagonal_sign s
      (fun k ↦ by fin_cases i <;> fin_cases k <;> simp [s])
      (by fin_cases i <;> simp [s, Fin.prod_univ_three])⟩
  have hmul_diag : Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i t) *
      (J : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i (-t)) := by
    ext a b; by_cases hab : a = b
    · subst hab; fin_cases i <;> fin_cases a <;> simp [J, s]
    · simp [J, hab]
  let μ : Measure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
  have : μ.IsMulLeftInvariant := inferInstance
  rw [matrixFisherConst_def, matrixFisherConst_def]
  rw [← MeasureTheory.integral_mul_left_eq_self (μ := μ)
    (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      Real.exp (Matrix.trace (Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i t) *
        (R : Matrix (Fin 3) (Fin 3) ℝ)))) J]
  refine integral_congr_ae (Filter.Eventually.of_forall fun R ↦ ?_); dsimp only
  have hcoe : ((J * R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (J : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  rw [hcoe, ← Matrix.mul_assoc, hmul_diag]

/-- **Refutation of printed `L1036-1038`**: at `φ = 0` (`θ = 0`) and every coordinate `i : Fin 3`,
left Haar invariance under `diag(-1, -1, 1), diag(-1, 1, -1) ∈ SO(3)` shows that
`t ↦ log matrixFisherConst (Matrix.diagonal (Function.update 0 i t))` is even, so its derivative
at `0` equals `0`. Combining this with `hasDerivAt_log_matrixFisherConst_diag_coord` yields
`-(2 / C(0)) * (∂_i C(0) + ∂_3 C(0)) = 1`, so the printed `L1036-1038` expression
`1 - (2 / C(0)) * ∂_i C(0) - (2 / C(0)) * ∂_3 C(0)` evaluates to `2 ≠ 0`. -/
theorem matrixFisher_printed_grad_disproof (i : Fin 3) :
    deriv (fun t ↦
        Real.log (matrixFisherConst (Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i t)))) 0 =
        0 ∧
      (1 : ℝ) -
          2 / binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ) *
            deriv (fun t ↦ binghamConst (Matrix.diagonal
              (Function.update (0 : Fin 4 → ℝ) i.castSucc t))) 0 -
          2 / binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ) *
            deriv (fun t ↦ binghamConst (Matrix.diagonal (Function.update (0 : Fin 4 → ℝ) 3 t))) 0 =
        2 ∧
      deriv (fun t ↦
        Real.log (matrixFisherConst (Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i t)))) 0 ≠
        (1 : ℝ) -
          2 / binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ) *
            deriv (fun t ↦ binghamConst (Matrix.diagonal
              (Function.update (0 : Fin 4 → ℝ) i.castSucc t))) 0 -
          2 / binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ) *
            deriv (fun t ↦ binghamConst (Matrix.diagonal
              (Function.update (0 : Fin 4 → ℝ) 3 t))) 0 := by
  have hrep := hasDerivAt_log_matrixFisherConst_diag_coord (0 : Fin 3 → ℝ) i
  rw [show (![-2 * (0 : Fin 3 → ℝ) 0, -2 * (0 : Fin 3 → ℝ) 1, -2 * (0 : Fin 3 → ℝ) 2,
      -2 * ((0 : Fin 3 → ℝ) 0 + (0 : Fin 3 → ℝ) 1 + (0 : Fin 3 → ℝ) 2)] : Fin 4 → ℝ) = 0 by
      ext k; fin_cases k <;> simp,
    show Matrix.diagonal (0 : Fin 4 → ℝ) = (0 : Matrix (Fin 4) (Fin 4) ℝ) by simp] at hrep
  simp only [Pi.zero_apply, mul_zero, add_zero] at hrep
  have hneg := hrep.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  dsimp only [Function.comp_def] at hneg
  simp_rw [matrixFisherConst_diag_update_zero_even, mul_neg_one] at hneg
  have hd_eq := hneg.unique hrep
  have htrue0 : deriv (fun t ↦ Real.log (matrixFisherConst
      (Matrix.diagonal (Function.update (0 : Fin 3 → ℝ) i t)))) 0 = 0 := by
    rw [hrep.deriv]; linarith
  have hdiv : ∀ a : ℝ, 2 / binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ) * a =
      2 * (a / binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ)) := fun _ ↦ by ring
  refine ⟨htrue0, ?_, ?_⟩
  · rw [hdiv, hdiv]; linarith
  · rw [htrue0, hdiv, hdiv]; linarith

end Disproofs

end Papers.arxiv_2305_07434
