module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2304_02355/README.md.
-/

public import Papers.arxiv_2304_02355.MixedStrategy
public import Papers.arxiv_2304_02355.SteinIdentity

import Mathlib.Probability.Independence.Integration

/-!
# One-Point and Two-Point Zeroth-Order Gradient Estimators

Formalization of the one-point and two-point Gaussian gradient estimators, zero-mean estimation
residuals, unbiasedness (Lemma 1), and second-moment variance bounds (Lemma 2) from Section III of
Tatarenko and Kamgarpour (`arXiv:2304.02355v2`).

## Main declarations

- `Papers.arxiv_2304_02355.FeedbackMode`, `Papers.arxiv_2304_02355.onePointGradEst`,
  `Papers.arxiv_2304_02355.twoPointGradEst`, `Papers.arxiv_2304_02355.gradEst`,
  `Papers.arxiv_2304_02355.gradEstResidual`: one-point and two-point zeroth-order gradient
  estimators and zero-mean noise residuals.
- `Papers.arxiv_2304_02355.integrable_gradEst`: standard-Gaussian integrability of the
  estimators.
- `Papers.arxiv_2304_02355.integral_gradEst_eq_mixedPseudoGrad`,
  `Papers.arxiv_2304_02355.integral_gradEstResidual_eq_zero`: unbiasedness of the one-point and
  two-point estimators (Lemma 1).
- `Papers.arxiv_2304_02355.exists_bound_integral_norm_sq_gradEstResidual_onePoint`,
  `Papers.arxiv_2304_02355.exists_bound_integral_norm_sq_gradEstResidual_twoPoint`: conditional
  second-moment variance bounds `O(d / σ^2)` and `O(N d^2)` (Lemma 2).

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Section III:

- Eqs. (3)–(4) (`\label{eq:est_Gd}`, L365–367; `\label{eq:est_Gd2}`, L371–373):
  `onePointGradEst`, `twoPointGradEst`.
- Eq. (8) (`\label{eq:Rterm}`, L405–410): `gradEstResidual`.
- Lemma 1 (`\label{lem:sample_grad}`, L427–432): `integral_gradEst_eq_mixedPseudoGrad`,
  `integral_gradEstResidual_eq_zero`.
- Lemma 2 (`\label{lem:Rsq}`, L442–448): `exists_bound_integral_norm_sq_gradEstResidual_onePoint`,
  `exists_bound_integral_norm_sq_gradEstResidual_twoPoint`.

## Formalization notes

None.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set GameTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

/-! ### Zeroth-Order Gradient Estimators and Moment Bounds -/

section GradientEstimators

/-- Feedback model in Algorithm 1: `onePoint` (`j = 1`) uses a single perturbed cost evaluation,
while `twoPoint` (`j = 2`) subtracts the unperturbed cost at the current mean state. -/
inductive FeedbackMode where
  | onePoint
  | twoPoint
  deriving DecidableEq

/-- One-point zeroth-order gradient estimator:
`J_i(μ + σ z) * (z_i / σ)`. -/
noncomputable def onePointGradEst {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) : EuclideanSpace ℝ (Fin d) :=
  (J i (WithLp.ofLp (μ + σ • z)) / σ) • z i

/-- Definitional equality for `onePointGradEst`. -/
theorem onePointGradEst_def {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) :
    onePointGradEst J i σ μ z = (J i (WithLp.ofLp (μ + σ • z)) / σ) • z i := rfl

@[simp, grind =]
theorem onePointGradEst_apply {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) (k : Fin d) :
    onePointGradEst J i σ μ z k = (J i (WithLp.ofLp (μ + σ • z)) / σ) * z i k := rfl

/-- Two-point zeroth-order gradient estimator:
`(J_i(μ + σ z) - J_i(μ)) * (z_i / σ)`. -/
noncomputable def twoPointGradEst {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) : EuclideanSpace ℝ (Fin d) :=
  ((J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)) / σ) • z i

/-- Definitional equality for `twoPointGradEst`. -/
theorem twoPointGradEst_def {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) :
    twoPointGradEst J i σ μ z =
      ((J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)) / σ) • z i := rfl

@[simp, grind =]
theorem twoPointGradEst_apply {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) (k : Fin d) :
    twoPointGradEst J i σ μ z k =
      ((J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)) / σ) * z i k := rfl

/-- Unified zeroth-order gradient estimator `m_j^i` selected by `FeedbackMode`. -/
noncomputable def gradEst {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) (μ z : JointAction N d) :
    EuclideanSpace ℝ (Fin d) :=
  match mode with
  | .onePoint => onePointGradEst J i σ μ z
  | .twoPoint => twoPointGradEst J i σ μ z

/-- Definitional equality for `gradEst`. -/
theorem gradEst_def {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) (μ z : JointAction N d) :
    gradEst J i mode σ μ z = match mode with
      | .onePoint => onePointGradEst J i σ μ z
      | .twoPoint => twoPointGradEst J i σ μ z := rfl

@[simp, grind =]
theorem gradEst_onePoint {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) :
    gradEst J i .onePoint σ μ z = onePointGradEst J i σ μ z := rfl

@[simp, grind =]
theorem gradEst_twoPoint {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (σ : ℝ) (μ z : JointAction N d) :
    gradEst J i .twoPoint σ μ z = twoPointGradEst J i σ μ z := rfl

/-- Zero-mean stochastic estimation error `R_{i,j} = m_j^i - \tilde{M}_i^\sigma(\mu)`. -/
noncomputable def gradEstResidual {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) (μ z : JointAction N d) :
    EuclideanSpace ℝ (Fin d) :=
  gradEst J i mode σ μ z - mixedPseudoGrad J σ μ i

/-- Definitional equality for `gradEstResidual`. -/
theorem gradEstResidual_def {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) (μ z : JointAction N d) :
    gradEstResidual J i mode σ μ z = gradEst J i mode σ μ z - mixedPseudoGrad J σ μ i := rfl

@[simp, grind =]
theorem gradEstResidual_apply {N d : ℕ}
    (J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) (μ z : JointAction N d) :
    gradEstResidual J i mode σ μ z = gradEst J i mode σ μ z - mixedPseudoGrad J σ μ i := rfl

private noncomputable def coordUnitJointAction {N d : ℕ} (i : Fin N) (k : Fin d) :
    JointAction N d :=
  WithLp.toLp 2 (Function.update (0 : Fin N → EuclideanSpace ℝ (Fin d)) i
    (EuclideanSpace.single k 1))

private lemma inner_coordUnitJointAction {N d : ℕ} (i : Fin N) (k : Fin d)
    (z : JointAction N d) :
    inner ℝ (coordUnitJointAction i k) z = z i k := by
  rw [jointAction_inner_eq_sum_sum]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [coordUnitJointAction, hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      simp [coordUnitJointAction, hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [coordUnitJointAction]

private lemma norm_coordUnitJointAction {N d : ℕ} (i : Fin N) (k : Fin d) :
    ‖coordUnitJointAction i k‖ = 1 := by
  have hsq : ‖coordUnitJointAction i k‖ ^ 2 = 1 := by
    rw [jointAction_norm_sq_eq_sum_sum]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [coordUnitJointAction, hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [coordUnitJointAction, hlk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [coordUnitJointAction]
  nlinarith [norm_nonneg (coordUnitJointAction i k)]

private lemma integrable_id_stdGaussian_jointAction (N d : ℕ) :
    Integrable (fun z : JointAction N d ↦ z) (stdGaussian (JointAction N d)) := by
  have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
    (E := JointAction N d) le_rfl zero_le_one one_lt_two 1
  refine h0.mono' continuous_id.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)

private lemma integral_coord_stdGaussian_eq_zero {N d : ℕ} (i : Fin N) (k : Fin d) :
    ∫ z : JointAction N d, z i k ∂(stdGaussian (JointAction N d)) = 0 := by
  have heq : (fun z : JointAction N d ↦ z i k) =
      fun z ↦ (innerSL ℝ (coordUnitJointAction i k)) z := by
    funext z; simp [inner_coordUnitJointAction]
  rw [heq, (innerSL ℝ (coordUnitJointAction i k)).integral_comp_comm
    (integrable_id_stdGaussian_jointAction N d), integral_id_stdGaussian, map_zero]

/-- Integrability of `gradEst J i mode σ μ` under `stdGaussian (JointAction N d)`. -/
theorem integrable_gradEst {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (i : Fin N) (mode : FeedbackMode) (σ : ℝ) (μ : JointAction N d) :
    Integrable (fun z : JointAction N d ↦ gradEst J i mode σ μ z)
      (stdGaussian (JointAction N d)) := by
  obtain ⟨α, hα0, hα2, C_J, _, hJ_le⟩ :=
    (hgrowth i).abs_le_const_mul_exp (hgame.contDiff i).continuous
  have hdom : Integrable (fun z : JointAction N d ↦
      ((C_J + |J i (WithLp.ofLp μ)|) / |σ|) *
        (‖z‖ ^ 1 * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)))
      (stdGaussian (JointAction N d)) :=
    (integrable_norm_pow_mul_exp_shift_stdGaussian
      zero_le_one hα0 hα2 (norm_nonneg μ) σ 1).const_mul _
  have hcont : Continuous (fun z : JointAction N d ↦ gradEst J i mode σ μ z) := by
    cases mode <;> simp only [gradEst_onePoint, gradEst_twoPoint, onePointGradEst, twoPointGradEst]
    · exact (((hgame.contDiff i).continuous.comp
        ((continuous_const (y := μ)).add (continuous_id.const_smul σ))).div_const σ).smul
        (PiLp.continuous_apply 2 _ i)
    · exact ((((hgame.contDiff i).continuous.comp
        ((continuous_const (y := μ)).add (continuous_id.const_smul σ))).sub
        continuous_const).div_const σ).smul (PiLp.continuous_apply 2 _ i)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hzi : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
  have hexp_ge : 1 ≤ Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) :=
    Real.one_le_exp (by positivity)
  have hexp_shift : Real.exp (‖μ + σ • z‖ ^ α) ≤ Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
    rw [one_mul]
    refine Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) ?_ hα0)
    exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
  cases mode <;> simp only [gradEst_onePoint, gradEst_twoPoint, onePointGradEst, twoPointGradEst,
    norm_smul, Real.norm_eq_abs, abs_div, pow_one]
  · calc |J i (WithLp.ofLp (μ + σ • z))| / |σ| * ‖z i‖
        ≤ (C_J * Real.exp (‖μ + σ • z‖ ^ α)) / |σ| * ‖z‖ := by
          gcongr; exact hJ_le (μ + σ • z)
      _ ≤ (C_J * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) / |σ| * ‖z‖ := by gcongr
      _ ≤ (C_J + |J i (WithLp.ofLp μ)|) / |σ| *
            (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by
          have : 0 ≤ |J i (WithLp.ofLp μ)| / |σ| *
              (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by positivity
          calc (C_J * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) / |σ| * ‖z‖
              = C_J / |σ| * (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by ring
            _ ≤ C_J / |σ| * (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) +
                  |J i (WithLp.ofLp μ)| / |σ| *
                    (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by linarith
            _ = (C_J + |J i (WithLp.ofLp μ)|) / |σ| *
                  (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by ring
  · have hdiff_le : |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ≤
        (C_J + |J i (WithLp.ofLp μ)|) * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
      calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)|
          ≤ |J i (WithLp.ofLp (μ + σ • z))| + |J i (WithLp.ofLp μ)| := abs_sub _ _
        _ ≤ C_J * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) +
              |J i (WithLp.ofLp μ)| * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
            gcongr
            · exact (hJ_le (μ + σ • z)).trans (mul_le_mul_of_nonneg_left hexp_shift (by positivity))
            · exact le_mul_of_one_le_right (abs_nonneg _) hexp_ge
        _ = (C_J + |J i (WithLp.ofLp μ)|) * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by ring
    calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| / |σ| * ‖z i‖
        ≤ ((C_J + |J i (WithLp.ofLp μ)|) * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) / |σ| * ‖z‖ := by
          gcongr
      _ = (C_J + |J i (WithLp.ofLp μ)|) / |σ| *
            (‖z‖ * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by ring

private lemma integral_onePointGradEst_coord_eq_mixedPseudoGrad {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (i : Fin N) {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) (k : Fin d) :
    ∫ z : JointAction N d, onePointGradEst J i σ μ z k ∂(stdGaussian (JointAction N d)) =
      mixedPseudoGrad J σ μ i k := by
  let e_ik : JointAction N d := coordUnitJointAction i k
  let g : JointAction N d → ℝ := fun z ↦ J i (WithLp.ofLp (μ + σ • z))
  have hg_diff : Differentiable ℝ g :=
    (hgame.differentiable i).comp ((differentiable_const μ).add (differentiable_id.const_smul σ))
  have hfderiv_cost (x : JointAction N d) :
      fderiv ℝ (fun w : JointAction N d ↦ J i (WithLp.ofLp w)) x e_ik =
        costPseudoGradient J x i k := by
    have hline1_diff : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • e_ik) 0 :=
      (differentiableAt_const x).add (differentiableAt_id.smul_const e_ik)
    have hline1_fd : fderiv ℝ (fun t : ℝ ↦ x + t • e_ik) 0 1 = e_ik := by
      have hlin : (fun t : ℝ ↦ x + t • e_ik) =
          fun t ↦ x + ((ContinuousLinearMap.id ℝ ℝ).smulRight e_ik) t := rfl
      rw [hlin, fderiv_const_add, ContinuousLinearMap.fderiv]
      simp
    have h1 : fderiv ℝ (fun t : ℝ ↦ J i (WithLp.ofLp (x + t • e_ik))) 0 1 =
        fderiv ℝ (fun w : JointAction N d ↦ J i (WithLp.ofLp w)) x e_ik := by
      change fderiv ℝ ((fun w : JointAction N d ↦ J i (WithLp.ofLp w)) ∘
        (fun t : ℝ ↦ x + t • e_ik)) 0 1 = _
      rw [fderiv_comp 0 (hgame.differentiable i (x + (0 : ℝ) • e_ik)) hline1_diff]
      simp only [zero_smul, add_zero, ContinuousLinearMap.comp_apply, hline1_fd]
    have h_upd : (fun t : ℝ ↦ J i (WithLp.ofLp (x + t • e_ik))) =
        (fun y : EuclideanSpace ℝ (Fin d) ↦ J i (Function.update (WithLp.ofLp x) i y)) ∘
          (fun t : ℝ ↦ x i + t • EuclideanSpace.single k 1) := by
      funext t; simp only [Function.comp_def]; congr 1; ext j l
      rcases eq_or_ne j i with rfl | hji
      · simp [e_ik, coordUnitJointAction]
      · simp [e_ik, coordUnitJointAction, hji]
    have hline2_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ x i + t • (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d))) 0 :=
      (differentiableAt_const (x i)).add
        (differentiableAt_id.smul_const (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d)))
    have hline2_fd : fderiv ℝ
        (fun t : ℝ ↦ x i + t • (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d))) 0 1 =
        EuclideanSpace.single k 1 := by
      have hlin :
          (fun t : ℝ ↦ x i + t • (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d))) =
            fun t ↦ x i + ((ContinuousLinearMap.id ℝ ℝ).smulRight
              (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d))) t := rfl
      rw [hlin, fderiv_const_add, ContinuousLinearMap.fderiv]
      simp
    have h2 : fderiv ℝ (fun t : ℝ ↦ J i (WithLp.ofLp (x + t • e_ik))) 0 1 =
        costPseudoGradient J x i k := by
      rw [h_upd, fderiv_comp 0
        (by simpa only [zero_smul, add_zero] using (hgame.differentiableAt_update x i))
        hline2_diff]
      simp only [zero_smul, add_zero, ContinuousLinearMap.comp_apply, hline2_fd]
      rw [(hgame.differentiableAt_update x i).hasGradientAt.hasFDerivAt.fderiv,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [costPseudoGradient_apply]
    exact h1.symm.trans h2
  have hfderiv_g (z : JointAction N d) :
      fderiv ℝ g z e_ik = σ * costPseudoGradient J (μ + σ • z) i k := by
    have haff : DifferentiableAt ℝ (fun w : JointAction N d ↦ μ + σ • w) z :=
      (differentiable_const μ z).add ((differentiable_id z).const_smul σ)
    have hfaff : fderiv ℝ (fun w : JointAction N d ↦ μ + σ • w) z e_ik = σ • e_ik := by
      have hlin : (fun w : JointAction N d ↦ μ + σ • w) =
          fun w ↦ μ + (σ • ContinuousLinearMap.id ℝ (JointAction N d)) w := rfl
      rw [hlin, fderiv_const_add, ContinuousLinearMap.fderiv]
      simp
    change fderiv ℝ ((fun x : JointAction N d ↦ J i (WithLp.ofLp x)) ∘
      (fun w : JointAction N d ↦ μ + σ • w)) z e_ik = _
    rw [fderiv_comp z (hgame.differentiable i (μ + σ • z)) haff,
      ContinuousLinearMap.comp_apply, hfaff, map_smul, smul_eq_mul, hfderiv_cost]
  have hg_norm : Integrable (fun z : JointAction N d ↦ ‖g z‖ * ‖z‖)
      (stdGaussian (JointAction N d)) := by
    obtain ⟨α, hα0, hα2, C_J, _, hJ_le⟩ :=
      (hgrowth i).abs_le_const_mul_exp (hgame.contDiff i).continuous
    have hdom : Integrable (fun z : JointAction N d ↦
        C_J * (‖z‖ ^ 1 * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)))
        (stdGaussian (JointAction N d)) :=
      (integrable_norm_pow_mul_exp_shift_stdGaussian
        zero_le_one hα0 hα2 (norm_nonneg μ) σ 1).const_mul C_J
    refine hdom.mono' (((hgame.contDiff i).continuous.comp
      ((continuous_const (y := μ)).add (continuous_id.const_smul σ))).norm.mul
        continuous_norm).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one, one_mul]
    dsimp [g]
    have hexp_shift : Real.exp (‖μ + σ • z‖ ^ α) ≤ Real.exp ((‖μ‖ + |σ| * ‖z‖) ^ α) := by
      refine Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) ?_ hα0)
      exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
    calc |J i (WithLp.ofLp (μ + σ • z))| * ‖z‖
        ≤ (C_J * Real.exp (‖μ + σ • z‖ ^ α)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (hJ_le _) (norm_nonneg _)
      _ ≤ (C_J * Real.exp ((‖μ‖ + |σ| * ‖z‖) ^ α)) * ‖z‖ := by gcongr
      _ = C_J * (‖z‖ * Real.exp ((‖μ‖ + |σ| * ‖z‖) ^ α)) := by ring
  have hg_fderiv :
      Integrable (fun z : JointAction N d ↦ fderiv ℝ g z e_ik)
        (stdGaussian (JointAction N d)) := by
    have hrhs_eq : (fun z : JointAction N d ↦ fderiv ℝ g z e_ik) =
        fun z ↦ σ * costPseudoGradient J (μ + σ • z) i k := funext hfderiv_g
    rw [hrhs_eq]
    let eval_ik : JointAction N d →L[ℝ] ℝ :=
      (EuclideanSpace.proj k).comp (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)
    have h_int_ik : Integrable (fun z : JointAction N d ↦ costPseudoGradient J (μ + σ • z) i k)
        (stdGaussian (JointAction N d)) :=
      eval_ik.integrable_comp
        (integrable_costPseudoGradient_add_smul_stdGaussian hgame hgrowth σ μ)
    exact h_int_ik.const_mul σ
  have hstein := integral_mul_inner_stdGaussian_eq_integral_fderiv_of_norm_eq_one
    hg_diff hg_norm (norm_coordUnitJointAction i k) hg_fderiv
  have hlhs_eq : (fun z : JointAction N d ↦ g z * inner ℝ e_ik z) =
      fun z ↦ σ * onePointGradEst J i σ μ z k := by
    funext z
    rw [onePointGradEst_apply]
    dsimp [g, e_ik]
    rw [inner_coordUnitJointAction]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp
  have hrhs_eq : (fun z : JointAction N d ↦ fderiv ℝ g z e_ik) =
      fun z ↦ σ * costPseudoGradient J (μ + σ • z) i k := funext hfderiv_g
  rw [hlhs_eq, hrhs_eq, integral_const_mul, integral_const_mul,
    ← mixedPseudoGrad_apply_eq_integral_stdGaussian hgame hgrowth hσ μ i k] at hstein
  exact mul_left_cancel₀ hσ.ne' hstein

/-- **Lemma 1 (`\label{lem:sample_grad}`, Gaussian expectation form)**: for `0 < σ` and both
one-point (`j = 1`) and two-point (`j = 2`) feedback, the standard-Gaussian expectation of
`gradEst J i mode σ μ z` equals `mixedPseudoGrad J σ μ i`. -/
theorem integral_gradEst_eq_mixedPseudoGrad {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (i : Fin N) (mode : FeedbackMode) {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) :
    ∫ z : JointAction N d, gradEst J i mode σ μ z ∂(stdGaussian (JointAction N d)) =
      mixedPseudoGrad J σ μ i := by
  have hint := integrable_gradEst hgame hgrowth i mode σ μ
  refine PiLp.ext fun k ↦ ?_
  let eval_k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  change eval_k (∫ z : JointAction N d, gradEst J i mode σ μ z ∂(stdGaussian (JointAction N d))) =
    eval_k (mixedPseudoGrad J σ μ i)
  rw [← eval_k.integral_comp_comm hint]
  cases mode
  · exact integral_onePointGradEst_coord_eq_mixedPseudoGrad hgame hgrowth i hσ μ k
  · have h_coord_int : Integrable (fun z : JointAction N d ↦ z i k)
        (stdGaussian (JointAction N d)) := by
      have heq : (fun z : JointAction N d ↦ z i k) =
          fun z ↦ (innerSL ℝ (coordUnitJointAction i k)) z := by
        funext z; simp [inner_coordUnitJointAction]
      rw [heq]
      exact (innerSL ℝ (coordUnitJointAction i k)).integrable_comp
        (integrable_id_stdGaussian_jointAction N d)
    have h_one_int : Integrable (fun z : JointAction N d ↦ onePointGradEst J i σ μ z k)
        (stdGaussian (JointAction N d)) :=
      eval_k.integrable_comp (integrable_gradEst hgame hgrowth i .onePoint σ μ)
    have hsplit : (fun z : JointAction N d ↦ eval_k (gradEst J i .twoPoint σ μ z)) =
        fun z ↦ onePointGradEst J i σ μ z k - (J i (WithLp.ofLp μ) / σ) * z i k := by
      funext z
      change (twoPointGradEst J i σ μ z) k =
        onePointGradEst J i σ μ z k - (J i (WithLp.ofLp μ) / σ) * z i k
      simp only [twoPointGradEst_apply, onePointGradEst_apply]
      ring
    rw [hsplit, integral_sub h_one_int (h_coord_int.const_mul _),
      integral_const_mul, integral_coord_stdGaussian_eq_zero, mul_zero, sub_zero]
    exact integral_onePointGradEst_coord_eq_mixedPseudoGrad hgame hgrowth i hσ μ k

/-- The estimation residual `gradEstResidual J i mode σ μ z` has zero standard-Gaussian mean. -/
theorem integral_gradEstResidual_eq_zero {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (i : Fin N) (mode : FeedbackMode) {σ : ℝ} (hσ : 0 < σ) (μ : JointAction N d) :
    ∫ z : JointAction N d, gradEstResidual J i mode σ μ z ∂(stdGaussian (JointAction N d)) = 0 := by
  have hint := integrable_gradEst hgame hgrowth i mode σ μ
  have heq : (fun z : JointAction N d ↦ gradEstResidual J i mode σ μ z) =
      fun z ↦ gradEst J i mode σ μ z - mixedPseudoGrad J σ μ i := rfl
  rw [heq, integral_sub hint (integrable_const _), integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_gradEst_eq_mixedPseudoGrad hgame hgrowth i mode hσ μ, sub_self]

private lemma integral_mul_sq_le_sqrt_mul_sqrt {E : Type*} [MeasurableSpace E]
    {P : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hfg : Integrable (fun z ↦ f z * g z) P) :
    ∫ z : E, f z * g z ∂P ≤
      Real.sqrt (∫ z : E, f z ^ 2 ∂P) * Real.sqrt (∫ z : E, g z ^ 2 ∂P) := by
  have hf2 : Integrable (fun z ↦ f z ^ 2) P := (hf.integrable_norm_pow (by norm_num)).congr
    (ae_of_all _ fun z ↦ by simp)
  have hg2 : Integrable (fun z ↦ g z ^ 2) P := (hg.integrable_norm_pow (by norm_num)).congr
    (ae_of_all _ fun z ↦ by simp)
  let A : ℝ := ∫ z : E, f z ^ 2 ∂P
  let B : ℝ := ∫ z : E, f z * g z ∂P
  let C : ℝ := ∫ z : E, g z ^ 2 ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun z ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun z ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    have h_int_nn : 0 ≤ ∫ z : E, (t * f z - g z) ^ 2 ∂P := integral_nonneg fun z ↦ sq_nonneg _
    have h_lin : ∫ z : E, (t * f z - g z) ^ 2 ∂P = t ^ 2 * A - 2 * t * B + C := by
      have hexp : (fun z : E ↦ (t * f z - g z) ^ 2) =
          fun z ↦ (t ^ 2 * f z ^ 2 - 2 * t * (f z * g z)) + g z ^ 2 := by
        funext z; ring
      rw [hexp, integral_add (f := fun z ↦ t ^ 2 * f z ^ 2 - 2 * t * (f z * g z))
        (g := fun z ↦ g z ^ 2) ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
        integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [h_lin] at h_int_nn
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hB
        have h1 := hquad ((C + 1) / (2 * B))
        rw [hA0, zero_mul, zero_sub] at h1
        have h2 : 2 * B * ((C + 1) / (2 * B)) = C + 1 := mul_div_cancel₀ _ (by positivity)
        dsimp [B, C] at h1 h2
        linarith
      rw [hA0, hB0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h1 := hquad (B / A)
      have h2 : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C

private lemma integral_coord_gaussianReal_sq :
    ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h1 := integral_norm_sq_stdGaussian (E := EuclideanSpace ℝ (Fin 1))
  rw [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one] at h1
  rw [← map_pi_eq_stdGaussian (ι := Fin 1),
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)] at h1
  have h_eq : (fun x : Fin 1 → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 2) = fun x ↦ (x 0) ^ 2 := by
    funext x; rw [EuclideanSpace.real_norm_sq_eq]; simp
  rw [h_eq] at h1
  have h_proj : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hint_map : ∫ x : Fin 1 → ℝ, (x 0) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      ∫ t : ℝ, t ^ 2
        ∂((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun x : Fin 1 → ℝ ↦ x 0)) :=
    (integral_map (φ := fun x : Fin 1 → ℝ ↦ x 0) (f := fun t : ℝ ↦ t ^ 2)
      (measurable_pi_apply 0).aemeasurable (by fun_prop)).symm
  rw [h_proj.map_eq] at hint_map
  linarith

private lemma integral_coord_gaussianReal_pow_four :
    ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h1 := integral_norm_pow_four_stdGaussian (E := EuclideanSpace ℝ (Fin 1))
  rw [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one] at h1
  norm_num at h1
  rw [← map_pi_eq_stdGaussian (ι := Fin 1),
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)] at h1
  have h_eq : (fun x : Fin 1 → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 4) = fun x ↦ (x 0) ^ 4 := by
    funext x
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = (x 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp
    calc ‖WithLp.toLp 2 x‖ ^ 4 = (‖WithLp.toLp 2 x‖ ^ 2) ^ 2 := by ring
      _ = ((x 0) ^ 2) ^ 2 := by rw [hsq]
      _ = (x 0) ^ 4 := by ring
  rw [h_eq] at h1
  have h_proj : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hint_map : ∫ x : Fin 1 → ℝ, (x 0) ^ 4 ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      ∫ t : ℝ, t ^ 4
        ∂((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun x : Fin 1 → ℝ ↦ x 0)) :=
    (integral_map (φ := fun x : Fin 1 → ℝ ↦ x 0) (f := fun t : ℝ ↦ t ^ 4)
      (measurable_pi_apply 0).aemeasurable (by fun_prop)).symm
  rw [h_proj.map_eq] at hint_map
  linarith

private lemma integral_norm_proj_pow_four_stdGaussian {N d : ℕ} (i : Fin N) :
    ∫ z : JointAction N d, ‖z i‖ ^ 4 ∂(stdGaussian (JointAction N d)) =
      (d : ℝ) * ((d : ℝ) + 2) := by
  let P : Measure (Fin N × Fin d → ℝ) := Measure.pi fun _ : Fin N × Fin d ↦ gaussianReal 0 1
  have hmap1 : (stdGaussian (JointAction N d)).map (jointActionEquivEuclideanSpace N d) =
      stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)) :=
    stdGaussian_map (jointActionEquivEuclideanSpace N d)
  have hmap2 : P.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)) :=
    map_pi_eq_stdGaussian
  have h_eq : ∫ z : JointAction N d, ‖z i‖ ^ 4 ∂(stdGaussian (JointAction N d)) =
      ∫ x : Fin N × Fin d → ℝ, (∑ k : Fin d, (x (i, k)) ^ 2) ^ 2 ∂P := by
    have h1 : (fun z : JointAction N d ↦ ‖z i‖ ^ 4) =
        (fun y : EuclideanSpace ℝ (Fin N × Fin d) ↦ (∑ k : Fin d, (y (i, k)) ^ 2) ^ 2) ∘
          (jointActionEquivEuclideanSpace N d) := by
      funext z
      have hsq : ‖z i‖ ^ 2 = ∑ k : Fin d, (jointActionEquivEuclideanSpace N d z (i, k)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp
      calc ‖z i‖ ^ 4 = (‖z i‖ ^ 2) ^ 2 := by ring
        _ = (∑ k : Fin d, (jointActionEquivEuclideanSpace N d z (i, k)) ^ 2) ^ 2 := by rw [hsq]
    rw [h1]
    change ∫ z : JointAction N d,
      (∑ k : Fin d, (jointActionEquivEuclideanSpace N d z (i, k)) ^ 2) ^ 2
      ∂(stdGaussian (JointAction N d)) = _
    rw [← integral_map (φ := jointActionEquivEuclideanSpace N d)
      (f := fun y : EuclideanSpace ℝ (Fin N × Fin d) ↦ (∑ k : Fin d, (y (i, k)) ^ 2) ^ 2)
      (jointActionEquivEuclideanSpace N d).continuous.measurable.aemeasurable (by fun_prop),
      hmap1, ← hmap2, integral_map (φ := WithLp.toLp 2)
      (f := fun y : EuclideanSpace ℝ (Fin N × Fin d) ↦ (∑ k : Fin d, (y (i, k)) ^ 2) ^ 2)
      (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  rw [h_eq]
  have hindep : iIndepFun (fun p : Fin N × Fin d ↦ fun x : Fin N × Fin d → ℝ ↦ x p) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have heval (p : Fin N × Fin d) :
      MeasurePreserving (fun x : Fin N × Fin d → ℝ ↦ x p) P (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin N × Fin d ↦ gaussianReal 0 1) p
  have hsq_int (p : Fin N × Fin d) : Integrable (fun x : Fin N × Fin d → ℝ ↦ (x p) ^ 2) P := by
    have h2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      have h0 := (integrable_norm_pow_mul_exp_subGaussian_stdGaussian
        (E := EuclideanSpace ℝ (Fin 1)) le_rfl zero_le_one one_lt_two 2)
      rw [← map_pi_eq_stdGaussian (ι := Fin 1),
        integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))] at h0
      have h_proj : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
      have hiff0 : Integrable (fun t : ℝ ↦ t ^ 2)
          ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun x : Fin 1 → ℝ ↦ x 0)) ↔
          Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2)
            (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) :=
        integrable_map_measure (g := fun t : ℝ ↦ t ^ 2) (f := fun x : Fin 1 → ℝ ↦ x 0)
          (by fun_prop) (measurable_pi_apply 0).aemeasurable
      rw [h_proj.map_eq] at hiff0
      refine hiff0.mpr (h0.congr (ae_of_all _ fun x ↦ ?_))
      simp only [Function.comp_def, zero_mul, Real.exp_zero, mul_one]
      rw [EuclideanSpace.real_norm_sq_eq]; simp
    have hiff : Integrable (fun t : ℝ ↦ t ^ 2) (P.map fun x : Fin N × Fin d → ℝ ↦ x p) ↔
        Integrable (fun x : Fin N × Fin d → ℝ ↦ (x p) ^ 2) P :=
      integrable_map_measure (g := fun t : ℝ ↦ t ^ 2) (f := fun x : Fin N × Fin d → ℝ ↦ x p)
        (by fun_prop) (measurable_pi_apply p).aemeasurable
    rw [(heval p).map_eq] at hiff
    exact hiff.mp h2
  have hpow4_int (p : Fin N × Fin d) : Integrable (fun x : Fin N × Fin d → ℝ ↦ (x p) ^ 4) P := by
    have h4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
      have h0 := (integrable_norm_pow_mul_exp_subGaussian_stdGaussian
        (E := EuclideanSpace ℝ (Fin 1)) le_rfl zero_le_one one_lt_two 4)
      rw [← map_pi_eq_stdGaussian (ι := Fin 1),
        integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))] at h0
      have h_proj : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
      have hiff0 : Integrable (fun t : ℝ ↦ t ^ 4)
          ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun x : Fin 1 → ℝ ↦ x 0)) ↔
          Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ 4)
            (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) :=
        integrable_map_measure (g := fun t : ℝ ↦ t ^ 4) (f := fun x : Fin 1 → ℝ ↦ x 0)
          (by fun_prop) (measurable_pi_apply 0).aemeasurable
      rw [h_proj.map_eq] at hiff0
      refine hiff0.mpr (h0.congr (ae_of_all _ fun x ↦ ?_))
      simp only [Function.comp_def, zero_mul, Real.exp_zero, mul_one]
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = (x 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp
      calc ‖WithLp.toLp 2 x‖ ^ 4 = (‖WithLp.toLp 2 x‖ ^ 2) ^ 2 := by ring
        _ = ((x 0) ^ 2) ^ 2 := by rw [hsq]
        _ = (x 0) ^ 4 := by ring
    have hiff : Integrable (fun t : ℝ ↦ t ^ 4) (P.map fun x : Fin N × Fin d → ℝ ↦ x p) ↔
        Integrable (fun x : Fin N × Fin d → ℝ ↦ (x p) ^ 4) P :=
      integrable_map_measure (g := fun t : ℝ ↦ t ^ 4) (f := fun x : Fin N × Fin d → ℝ ↦ x p)
        (by fun_prop) (measurable_pi_apply p).aemeasurable
    rw [(heval p).map_eq] at hiff
    exact hiff.mp h4
  have h_expand : (fun x : Fin N × Fin d → ℝ ↦ (∑ k : Fin d, (x (i, k)) ^ 2) ^ 2) =
      fun x ↦ ∑ k : Fin d, ∑ l : Fin d, (x (i, k)) ^ 2 * (x (i, l)) ^ 2 := by
    funext x; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  rw [h_expand, integral_finsetSum _ fun k _ ↦ ?_]
  swap
  · refine integrable_finsetSum _ fun l _ ↦ ?_
    rcases eq_or_ne k l with rfl | hkl
    · exact (hpow4_int (i, k)).congr (ae_of_all _ fun x ↦ by ring)
    · have hind_kl : IndepFun (fun x : Fin N × Fin d → ℝ ↦ (x (i, k)) ^ 2)
          (fun x : Fin N × Fin d → ℝ ↦ (x (i, l)) ^ 2) P :=
        (hindep.indepFun fun h ↦ hkl (Prod.mk.inj h).2).comp
          (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      exact hind_kl.integrable_mul (hsq_int (i, k)) (hsq_int (i, l))
  have h_row (k : Fin d) :
      ∫ x : Fin N × Fin d → ℝ, ∑ l : Fin d, (x (i, k)) ^ 2 * (x (i, l)) ^ 2 ∂P =
        (d : ℝ) + 2 := by
    rw [integral_finsetSum _ fun l _ ↦ ?_]
    swap
    · rcases eq_or_ne k l with rfl | hkl
      · exact (hpow4_int (i, k)).congr (ae_of_all _ fun x ↦ by ring)
      · have hind_kl : IndepFun (fun x : Fin N × Fin d → ℝ ↦ (x (i, k)) ^ 2)
            (fun x : Fin N × Fin d → ℝ ↦ (x (i, l)) ^ 2) P :=
          (hindep.indepFun fun h ↦ hkl (Prod.mk.inj h).2).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        exact hind_kl.integrable_mul (hsq_int (i, k)) (hsq_int (i, l))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hdiag : ∫ x : Fin N × Fin d → ℝ, (x (i, k)) ^ 2 * (x (i, k)) ^ 2 ∂P = 3 := by
      have heq : (fun x : Fin N × Fin d → ℝ ↦ (x (i, k)) ^ 2 * (x (i, k)) ^ 2) =
          fun x : Fin N × Fin d → ℝ ↦ (x (i, k)) ^ 4 := funext fun x ↦ by ring
      have hint_map : ∫ x : Fin N × Fin d → ℝ, (x (i, k)) ^ 4 ∂P =
          ∫ t : ℝ, t ^ 4 ∂(P.map fun x : Fin N × Fin d → ℝ ↦ x (i, k)) :=
        (integral_map (φ := fun x : Fin N × Fin d → ℝ ↦ x (i, k)) (f := fun t : ℝ ↦ t ^ 4)
          (measurable_pi_apply (i, k)).aemeasurable (by fun_prop)).symm
      rw [(heval (i, k)).map_eq, integral_coord_gaussianReal_pow_four] at hint_map
      rw [heq, hint_map]
    have hoff : ∑ l ∈ Finset.univ.erase k,
        ∫ x : Fin N × Fin d → ℝ, (x (i, k)) ^ 2 * (x (i, l)) ^ 2 ∂P = (d : ℝ) - 1 := by
      have hterm : ∀ l ∈ Finset.univ.erase k,
          ∫ x : Fin N × Fin d → ℝ, (x (i, k)) ^ 2 * (x (i, l)) ^ 2 ∂P = 1 := by
        intro l hl
        have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
        have hind_kl : IndepFun (fun x : Fin N × Fin d → ℝ ↦ (x (i, k)) ^ 2)
            (fun x : Fin N × Fin d → ℝ ↦ (x (i, l)) ^ 2) P :=
          (hindep.indepFun fun h ↦ hkl (Prod.mk.inj h).2).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hint_k : ∫ x : Fin N × Fin d → ℝ, (x (i, k)) ^ 2 ∂P = 1 := by
          have hm : ∫ x : Fin N × Fin d → ℝ, (x (i, k)) ^ 2 ∂P =
              ∫ t : ℝ, t ^ 2 ∂(P.map fun x : Fin N × Fin d → ℝ ↦ x (i, k)) :=
            (integral_map (φ := fun x : Fin N × Fin d → ℝ ↦ x (i, k)) (f := fun t : ℝ ↦ t ^ 2)
              (measurable_pi_apply (i, k)).aemeasurable (by fun_prop)).symm
          rw [(heval (i, k)).map_eq, integral_coord_gaussianReal_sq] at hm
          exact hm
        have hint_l : ∫ x : Fin N × Fin d → ℝ, (x (i, l)) ^ 2 ∂P = 1 := by
          have hm : ∫ x : Fin N × Fin d → ℝ, (x (i, l)) ^ 2 ∂P =
              ∫ t : ℝ, t ^ 2 ∂(P.map fun x : Fin N × Fin d → ℝ ↦ x (i, l)) :=
            (integral_map (φ := fun x : Fin N × Fin d → ℝ ↦ x (i, l)) (f := fun t : ℝ ↦ t ^ 2)
              (measurable_pi_apply (i, l)).aemeasurable (by fun_prop)).symm
          rw [(heval (i, l)).map_eq, integral_coord_gaussianReal_sq] at hm
          exact hm
        rw [hind_kl.integral_fun_mul_eq_mul_integral
          (hsq_int (i, k)).aestronglyMeasurable (hsq_int (i, l)).aestronglyMeasurable,
          hint_k, hint_l, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt k.pos)]
      simp
    rw [hdiag, hoff]; ring
  simp_rw [h_row]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integral_norm_sq_sub_mean_le_four_mul {E F : Type*} [MeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : E → F} (hX_int : Integrable X P)
    (hX_sq : Integrable (fun z ↦ ‖X z‖ ^ 2) P) :
    Integrable (fun z ↦ ‖X z - ∫ w, X w ∂P‖ ^ 2) P ∧
      ∫ z, ‖X z - ∫ w, X w ∂P‖ ^ 2 ∂P ≤ 4 * ∫ z, ‖X z‖ ^ 2 ∂P := by
  let m : F := ∫ w, X w ∂P
  have hdom : Integrable (fun z : E ↦ 2 * ‖X z‖ ^ 2 + 2 * ‖m‖ ^ 2) P :=
    (hX_sq.const_mul 2).add (integrable_const _)
  have hint : Integrable (fun z : E ↦ ‖X z - m‖ ^ 2) P := by
    refine hdom.mono' ((hX_int.sub (integrable_const m)).aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri := norm_sub_le (X z) m
    nlinarith [sq_nonneg (‖X z‖ - ‖m‖), norm_nonneg (X z - m)]
  have hm_sq : ‖m‖ ^ 2 ≤ ∫ z, ‖X z‖ ^ 2 ∂P := by
    have hnorm_le : ‖m‖ ≤ ∫ z, ‖X z‖ ∂P := norm_integral_le_integral_norm X
    have hcs := integral_mul_sq_le_sqrt_mul_sqrt
      ((memLp_two_iff_integrable_sq_norm hX_int.norm.aestronglyMeasurable).mpr
        (hX_sq.congr (ae_of_all _ fun z ↦ by simp)))
      (memLp_const (1 : ℝ)) (hX_int.norm.mul_const 1)
    simp only [mul_one, one_pow, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, Real.sqrt_one] at hcs
    have hsqrt_nn : 0 ≤ Real.sqrt (∫ z, ‖X z‖ ^ 2 ∂P) := Real.sqrt_nonneg _
    calc ‖m‖ ^ 2 ≤ (Real.sqrt (∫ z, ‖X z‖ ^ 2 ∂P)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans hcs) 2
      _ = ∫ z, ‖X z‖ ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle : ∫ z, ‖X z - m‖ ^ 2 ∂P ≤ 4 * ∫ z, ‖X z‖ ^ 2 ∂P := by
    calc ∫ z, ‖X z - m‖ ^ 2 ∂P
        ≤ ∫ z, (2 * ‖X z‖ ^ 2 + 2 * ‖m‖ ^ 2) ∂P := by
          refine integral_mono hint hdom fun z ↦ ?_
          have htri := norm_sub_le (X z) m
          nlinarith [sq_nonneg (‖X z‖ - ‖m‖), norm_nonneg (X z - m)]
      _ = 2 * (∫ z, ‖X z‖ ^ 2 ∂P) + 2 * ‖m‖ ^ 2 := by
          rw [integral_add (hX_sq.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      _ ≤ 4 * ∫ z, ‖X z‖ ^ 2 ∂P := by linarith
  exact ⟨hint, hle⟩

/-- **Lemma 2 (`\label{lem:Rsq}`, one-point case `j = 1`)**: under Assumptions 1, 2, and 4, the
standard-Gaussian second moment of the one-point residual `gradEstResidual J i .onePoint σ μ z`
is uniformly `O(d / σ^2)` over `μ ∈ piLpStrategySet A` and `σ ∈ (0, σ_max]`. -/
theorem exists_bound_integral_norm_sq_gradEstResidual_onePoint {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C₁ > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max, ∀ i : Fin N,
      Integrable (fun z : JointAction N d ↦ ‖gradEstResidual J i .onePoint σ μ z‖ ^ 2)
        (stdGaussian (JointAction N d)) ∧
      ∫ z : JointAction N d, ‖gradEstResidual J i .onePoint σ μ z‖ ^ 2
        ∂(stdGaussian (JointAction N d)) ≤ C₁ * (d : ℝ) / σ ^ 2 := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  have hper_i : ∀ i : Fin N, ∃ C_i > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      Integrable (fun z : JointAction N d ↦ ‖gradEstResidual J i .onePoint σ μ z‖ ^ 2)
        (stdGaussian (JointAction N d)) ∧
      ∫ z : JointAction N d, ‖gradEstResidual J i .onePoint σ μ z‖ ^ 2
        ∂(stdGaussian (JointAction N d)) ≤ C_i * (d : ℝ) / σ ^ 2 := by
    intro i
    obtain ⟨α, hα0, hα2, C_J, hC_J, hJ_le⟩ :=
      (hgrowth i).abs_le_const_mul_exp (hgame.isConvexGame.contDiff i).continuous
    obtain ⟨M_exp, hM_exp, hM⟩ :=
      (exists_bound_integral_exp_tail_stdGaussian (E := JointAction N d)
        (by norm_num : (0 : ℝ) ≤ 4) hα0 hα2 hσ_max 0).1
    let C_i : ℝ := 8 * C_J ^ 2 * Real.sqrt M_exp + 1
    refine ⟨C_i, by positivity, fun μ hμ σ hσ ↦ ?_⟩
    have h_raw_int := integrable_gradEst hgame.isConvexGame hgrowth i .onePoint σ μ
    have h_raw_sq : Integrable (fun z : JointAction N d ↦ ‖onePointGradEst J i σ μ z‖ ^ 2)
        (stdGaussian (JointAction N d)) := by
      have hdom : Integrable (fun z : JointAction N d ↦
          (C_J ^ 2 / σ ^ 2) * (‖z‖ ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α)))
          (stdGaussian (JointAction N d)) :=
        (integrable_norm_pow_mul_exp_shift_stdGaussian
          (by norm_num : (0 : ℝ) ≤ 2) hα0 hα2 (norm_nonneg μ) σ 2).const_mul _
      refine hdom.mono' (h_raw_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [onePointGradEst, norm_smul, Real.norm_eq_abs, abs_div, mul_pow, div_pow]
      have hJ2 : |J i (WithLp.ofLp (μ + σ • z))| ^ 2 ≤
          C_J ^ 2 * Real.exp (2 * ‖μ + σ • z‖ ^ α) := by
        calc |J i (WithLp.ofLp (μ + σ • z))| ^ 2
            ≤ (C_J * Real.exp (‖μ + σ • z‖ ^ α)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hJ_le (μ + σ • z)) 2
          _ = C_J ^ 2 * Real.exp (2 * ‖μ + σ • z‖ ^ α) := by
              rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
      have hexp2 : Real.exp (2 * ‖μ + σ • z‖ ^ α) ≤
          Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) ?_ hα0) zero_le_two)
        exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
      have hzi2 : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) 2
      calc |J i (WithLp.ofLp (μ + σ • z))| ^ 2 / |σ| ^ 2 * ‖z i‖ ^ 2
          ≤ (C_J ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α)) / σ ^ 2 * ‖z‖ ^ 2 := by
            rw [sq_abs σ]
            exact mul_le_mul (div_le_div_of_nonneg_right
              (hJ2.trans (mul_le_mul_of_nonneg_left hexp2 (sq_nonneg _))) (sq_nonneg σ))
              hzi2 (sq_nonneg _) (by positivity)
        _ = C_J ^ 2 / σ ^ 2 * (‖z‖ ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by ring
    have hmean := integral_gradEst_eq_mixedPseudoGrad hgame.isConvexGame hgrowth i .onePoint hσ.1 μ
    obtain ⟨hint_res, hle_res⟩ := integral_norm_sq_sub_mean_le_four_mul h_raw_int h_raw_sq
    rw [hmean] at hint_res hle_res
    refine ⟨hint_res, hle_res.trans ?_⟩
    let f : JointAction N d → ℝ := fun z ↦ J i (WithLp.ofLp (μ + σ • z)) ^ 2
    let g : JointAction N d → ℝ := fun z ↦ ‖z i‖ ^ 2
    have hf_meas : Measurable f :=
      ((hgame.isConvexGame.contDiff i).continuous.comp
        ((continuous_const (y := μ)).add (continuous_id.const_smul σ))).measurable.pow_const 2
    have hg_meas : Measurable g :=
      ((PiLp.continuous_apply 2 _ i).norm.pow 2).measurable
    have hf_sq_int : Integrable (fun z ↦ f z ^ 2) (stdGaussian (JointAction N d)) := by
      have hdom : Integrable (fun z : JointAction N d ↦
          C_J ^ 4 * (‖z‖ ^ 0 * Real.exp (4 * (‖μ‖ + |σ| * ‖z‖) ^ α)))
          (stdGaussian (JointAction N d)) :=
        (integrable_norm_pow_mul_exp_shift_stdGaussian
          (by norm_num : (0 : ℝ) ≤ 4) hα0 hα2 (norm_nonneg μ) σ 0).const_mul _
      refine hdom.mono' (hf_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_zero, one_mul]
      dsimp [f]
      have hexp4 : Real.exp (4 * ‖μ + σ • z‖ ^ α) ≤
          Real.exp (4 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) ?_ hα0) (by norm_num))
        exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
      calc (J i (WithLp.ofLp (μ + σ • z)) ^ 2) ^ 2
          = (|J i (WithLp.ofLp (μ + σ • z))| ^ 2) ^ 2 := by rw [sq_abs]
        _ ≤ (C_J * Real.exp (‖μ + σ • z‖ ^ α)) ^ 4 := by
            rw [← pow_mul]
            exact pow_le_pow_left₀ (abs_nonneg _) (hJ_le (μ + σ • z)) 4
        _ = C_J ^ 4 * Real.exp (4 * ‖μ + σ • z‖ ^ α) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
        _ ≤ C_J ^ 4 * Real.exp (4 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by gcongr
    have hg_sq_int : Integrable (fun z ↦ g z ^ 2) (stdGaussian (JointAction N d)) := by
      have hdom : Integrable (fun z : JointAction N d ↦
          1 * (‖z‖ ^ 4 * Real.exp (0 * (‖μ‖ + |σ| * ‖z‖) ^ α)))
          (stdGaussian (JointAction N d)) :=
        (integrable_norm_pow_mul_exp_shift_stdGaussian
          le_rfl hα0 hα2 (norm_nonneg μ) σ 4).const_mul 1
      refine hdom.mono' (hg_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), zero_mul, Real.exp_zero, mul_one, one_mul]
      dsimp [g]
      have hzi : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
      calc (‖z i‖ ^ 2) ^ 2 = ‖z i‖ ^ 4 := by ring
        _ ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hzi 4
    have hfg_int : Integrable (fun z ↦ f z * g z) (stdGaussian (JointAction N d)) := by
      convert h_raw_sq.const_mul (σ ^ 2) using 1
      funext z; simp only [f, g, onePointGradEst, norm_smul, Real.norm_eq_abs,
        abs_div, abs_of_pos hσ.1, mul_pow, div_pow, sq_abs]
      field_simp [hσ.1.ne']
    have hcs := integral_mul_sq_le_sqrt_mul_sqrt
      ((memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr
        (hf_sq_int.congr (ae_of_all _ fun z ↦ by simp)))
      ((memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mpr
        (hg_sq_int.congr (ae_of_all _ fun z ↦ by simp)))
      hfg_int
    have hf_bound : ∫ z, f z ^ 2 ∂(stdGaussian (JointAction N d)) ≤ C_J ^ 4 * M_exp := by
      have hdom4 : Integrable (fun z : JointAction N d ↦
          C_J ^ 4 * (‖z‖ ^ 0 * Real.exp (4 * ‖μ + σ • z‖ ^ α)))
          (stdGaussian (JointAction N d)) := by
        have h0 := (integrable_norm_pow_mul_exp_shift_stdGaussian (N := N) (d := d)
          (by norm_num : (0 : ℝ) ≤ 4) hα0 hα2 (norm_nonneg μ) σ 0).const_mul (C_J ^ 4)
        refine h0.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, one_mul, one_mul]
        gcongr
        exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
      calc ∫ z, f z ^ 2 ∂(stdGaussian (JointAction N d))
          ≤ ∫ z, C_J ^ 4 * (‖z‖ ^ 0 * Real.exp (4 * ‖μ + σ • z‖ ^ α))
              ∂(stdGaussian (JointAction N d)) := by
            refine integral_mono hf_sq_int hdom4 fun z ↦ ?_
            rw [pow_zero, one_mul]
            dsimp [f]
            calc (J i (WithLp.ofLp (μ + σ • z)) ^ 2) ^ 2
                = (|J i (WithLp.ofLp (μ + σ • z))| ^ 2) ^ 2 := by rw [sq_abs]
              _ ≤ (C_J * Real.exp (‖μ + σ • z‖ ^ α)) ^ 4 := by
                  rw [← pow_mul]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hJ_le (μ + σ • z)) 4
              _ = C_J ^ 4 * Real.exp (4 * ‖μ + σ • z‖ ^ α) := by
                  rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
        _ = C_J ^ 4 * ∫ z, ‖z‖ ^ 0 * Real.exp (4 * ‖μ + σ • z‖ ^ α)
              ∂(stdGaussian (JointAction N d)) := integral_const_mul _ _
        _ ≤ C_J ^ 4 * M_exp := mul_le_mul_of_nonneg_left (hM μ (hR_A μ hμ) σ hσ) (by positivity)
    have hg_val : ∫ z, g z ^ 2 ∂(stdGaussian (JointAction N d)) =
        (d : ℝ) * ((d : ℝ) + 2) := by
      simpa only [g, ← pow_mul] using integral_norm_proj_pow_four_stdGaussian (N := N) (d := d) i
    have hsqrt_f : Real.sqrt (∫ z, f z ^ 2 ∂(stdGaussian (JointAction N d))) ≤
        C_J ^ 2 * Real.sqrt M_exp := by
      calc Real.sqrt (∫ z, f z ^ 2 ∂(stdGaussian (JointAction N d)))
          ≤ Real.sqrt (C_J ^ 4 * M_exp) := Real.sqrt_le_sqrt hf_bound
        _ = Real.sqrt ((C_J ^ 2) ^ 2) * Real.sqrt M_exp := by
            rw [← Real.sqrt_mul (by positivity)]; ring_nf
        _ = C_J ^ 2 * Real.sqrt M_exp := by
            rw [Real.sqrt_sq (sq_nonneg C_J)]
    have hsqrt_g : Real.sqrt (∫ z, g z ^ 2 ∂(stdGaussian (JointAction N d))) ≤ 2 * (d : ℝ) := by
      rw [hg_val]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith
    have h_raw_eq : ∫ z, ‖onePointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) =
        (∫ z, f z * g z ∂(stdGaussian (JointAction N d))) / σ ^ 2 := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [f, g, onePointGradEst, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos hσ.1, mul_pow, div_pow, sq_abs]
      ring
    change 4 * ∫ z, ‖onePointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) ≤
      C_i * (d : ℝ) / σ ^ 2
    rw [h_raw_eq]
    have hfg_le : ∫ z, f z * g z ∂(stdGaussian (JointAction N d)) ≤
        (C_J ^ 2 * Real.sqrt M_exp) * (2 * (d : ℝ)) :=
      hcs.trans (mul_le_mul hsqrt_f hsqrt_g (Real.sqrt_nonneg _) (by positivity))
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ.1
    calc 4 * ((∫ z, f z * g z ∂(stdGaussian (JointAction N d))) / σ ^ 2)
        ≤ 4 * (((C_J ^ 2 * Real.sqrt M_exp) * (2 * (d : ℝ))) / σ ^ 2) := by gcongr
      _ = (8 * C_J ^ 2 * Real.sqrt M_exp) * (d : ℝ) / σ ^ 2 := by ring
      _ ≤ C_i * (d : ℝ) / σ ^ 2 := by
          dsimp [C_i]; gcongr; linarith
  choose C_fn hC_pos hC_bound using hper_i
  refine ⟨(∑ i : Fin N, C_fn i) + 1, by
      have : 0 ≤ ∑ i : Fin N, C_fn i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
      linarith,
    fun μ hμ σ hσ i ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hC_bound i μ hμ σ hσ
  refine ⟨hint, hle.trans ?_⟩
  have hCi_le : C_fn i ≤ (∑ j : Fin N, C_fn j) + 1 := by
    have hmem : C_fn i ≤ ∑ j : Fin N, C_fn j :=
      Finset.single_le_sum (fun j _ ↦ (hC_pos j).le) (Finset.mem_univ i)
    linarith
  gcongr

/-- **Lemma 2 (`\label{lem:Rsq}`, two-point case `j = 2`)**: under Assumptions 1, 2, and 4, the
standard-Gaussian second moment of the two-point residual `gradEstResidual J i .twoPoint σ μ z`
is uniformly `O(N d^2)` over `μ ∈ piLpStrategySet A` and `σ ∈ (0, σ_max]` (for `1 ≤ N, 1 ≤ d`).
-/
theorem exists_bound_integral_norm_sq_gradEstResidual_twoPoint {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C₂ > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max, ∀ i : Fin N,
      Integrable (fun z : JointAction N d ↦ ‖gradEstResidual J i .twoPoint σ μ z‖ ^ 2)
        (stdGaussian (JointAction N d)) ∧
      ∫ z : JointAction N d, ‖gradEstResidual J i .twoPoint σ μ z‖ ^ 2
        ∂(stdGaussian (JointAction N d)) ≤ C₂ * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1) := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  have hper_i : ∀ i : Fin N, ∃ C_i > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      Integrable (fun z : JointAction N d ↦ ‖gradEstResidual J i .twoPoint σ μ z‖ ^ 2)
        (stdGaussian (JointAction N d)) ∧
      ∫ z : JointAction N d, ‖gradEstResidual J i .twoPoint σ μ z‖ ^ 2
        ∂(stdGaussian (JointAction N d)) ≤ C_i * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1) := by
    intro i
    obtain ⟨α, hα0, hα2, C_J, _, hJ_le⟩ :=
      (hgrowth i).abs_le_const_mul_exp (hgame.isConvexGame.contDiff i).continuous
    obtain ⟨M_tail, _, hTail⟩ :=
      (exists_bound_integral_exp_tail_stdGaussian (E := JointAction N d)
        (by norm_num : (0 : ℝ) ≤ 2) hα0 hα2 hσ_max 4).2
    let g : JointAction N d → ℝ := fun x ↦ J i (WithLp.ofLp x)
    have hg_cont_fd : Continuous (fderiv ℝ g) :=
      ((hgame.isConvexGame.contDiff i).fderiv_right (m := 0) le_rfl).continuous
    obtain ⟨L_sup, hL_sup⟩ := (isCompact_closedBall (0 : JointAction N d) (R_A + 1)).bddAbove_image
      hg_cont_fd.norm.continuousOn
    let L_i : ℝ := max L_sup 1
    have hL_i_pos : 0 < L_i := by positivity
    let K_out : ℝ := (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 * M_tail
    let C_i : ℝ := 8 * L_i ^ 2 + 4 * K_out + 1
    refine ⟨C_i, by positivity, fun μ hμ σ hσ ↦ ?_⟩
    have hμ_norm : ‖μ‖ ≤ R_A := hR_A μ hμ
    have h_raw_int := integrable_gradEst hgame.isConvexGame hgrowth i .twoPoint σ μ
    have h_raw_sq : Integrable (fun z : JointAction N d ↦ ‖twoPointGradEst J i σ μ z‖ ^ 2)
        (stdGaussian (JointAction N d)) := by
      have hdom : Integrable (fun z : JointAction N d ↦
          ((C_J + |J i (WithLp.ofLp μ)|) ^ 2 / σ ^ 2) *
            (‖z‖ ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α)))
          (stdGaussian (JointAction N d)) :=
        (integrable_norm_pow_mul_exp_shift_stdGaussian
          (by norm_num : (0 : ℝ) ≤ 2) hα0 hα2 (norm_nonneg μ) σ 2).const_mul _
      refine hdom.mono' (h_raw_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [twoPointGradEst, norm_smul, Real.norm_eq_abs, abs_div, mul_pow, div_pow]
      have hexp_ge : 1 ≤ Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := Real.one_le_exp (by positivity)
      have hexp_shift : Real.exp (‖μ + σ • z‖ ^ α) ≤ Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
        rw [one_mul]; refine Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) ?_ hα0)
        exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
      have hdiff_le : |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ≤
          (C_J + |J i (WithLp.ofLp μ)|) * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
        calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)|
            ≤ |J i (WithLp.ofLp (μ + σ • z))| + |J i (WithLp.ofLp μ)| := abs_sub _ _
          _ ≤ C_J * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) +
                |J i (WithLp.ofLp μ)| * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
              gcongr
              · exact (hJ_le (μ + σ • z)).trans
                  (mul_le_mul_of_nonneg_left hexp_shift (by positivity))
              · exact le_mul_of_one_le_right (abs_nonneg _) hexp_ge
          _ = (C_J + |J i (WithLp.ofLp μ)|) * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by ring
      have hdiff_sq : |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ^ 2 ≤
          (C_J + |J i (WithLp.ofLp μ)|) ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
        calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ^ 2
            ≤ ((C_J + |J i (WithLp.ofLp μ)|) * Real.exp (1 * (‖μ‖ + |σ| * ‖z‖) ^ α)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          _ = (C_J + |J i (WithLp.ofLp μ)|) ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α) := by
              rw [mul_pow, ← Real.exp_nat_mul, one_mul]; push_cast; rfl
      have hzi2 : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) 2
      calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ^ 2 / |σ| ^ 2 * ‖z i‖ ^ 2
          ≤ ((C_J + |J i (WithLp.ofLp μ)|) ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α)) / σ ^ 2 *
              ‖z‖ ^ 2 := by
            rw [sq_abs σ]
            exact mul_le_mul (div_le_div_of_nonneg_right hdiff_sq (sq_nonneg σ)) hzi2
              (sq_nonneg _) (by positivity)
        _ = (C_J + |J i (WithLp.ofLp μ)|) ^ 2 / σ ^ 2 *
              (‖z‖ ^ 2 * Real.exp (2 * (‖μ‖ + |σ| * ‖z‖) ^ α)) := by ring
    have hmean := integral_gradEst_eq_mixedPseudoGrad hgame.isConvexGame hgrowth i .twoPoint hσ.1 μ
    obtain ⟨hint_res, hle_res⟩ := integral_norm_sq_sub_mean_le_four_mul h_raw_int h_raw_sq
    rw [hmean] at hint_res hle_res
    refine ⟨hint_res, hle_res.trans ?_⟩
    let S : Set (JointAction N d) := {z | 1 ≤ ‖σ • z‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
    have hsplit_int :
        ∫ z, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) =
          (∫ z in Sᶜ, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d))) +
            ∫ z in S, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) :=
      (integral_add_compl hS h_raw_sq).symm.trans (add_comm _ _)
    have h_in_bound :
        ∫ z in Sᶜ, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) ≤
          L_i ^ 2 * ((N : ℝ) * (d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
      have h_mvt_sc : ∀ z ∈ Sᶜ,
          ‖twoPointGradEst J i σ μ z‖ ^ 2 ≤ L_i ^ 2 * (‖z‖ ^ 2 * ‖z i‖ ^ 2) := by
        intro z hz
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hz
        have hg_diff : Differentiable ℝ g := hgame.isConvexGame.differentiable i
        have h_fderiv_le : ∀ w ∈ segment ℝ μ (μ + σ • z), ‖fderiv ℝ g w‖ ≤ L_i := by
          intro w hw
          have hw_ball : w ∈ Metric.closedBall (0 : JointAction N d) (R_A + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
            have h1 : ‖a • μ + b • (μ + σ • z)‖ ≤ a * ‖μ‖ + b * ‖μ + σ • z‖ := by
              calc ‖a • μ + b • (μ + σ • z)‖
                  ≤ ‖a • μ‖ + ‖b • (μ + σ • z)‖ := norm_add_le _ _
                _ = a * ‖μ‖ + b * ‖μ + σ • z‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
            have h2 : ‖μ + σ • z‖ ≤ R_A + 1 := (norm_add_le μ (σ • z)).trans (by linarith)
            nlinarith
          exact (hL_sup ⟨w, hw_ball, rfl⟩).trans (le_max_left L_sup 1)
        have hmvt := (convex_segment μ (μ + σ • z)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun w _ ↦ (hg_diff w).hasFDerivAt.hasFDerivWithinAt) h_fderiv_le
          (left_mem_segment ℝ μ (μ + σ • z)) (right_mem_segment ℝ μ (μ + σ • z))
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.1.le] at hmvt
        simp only [twoPointGradEst, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hσ.1,
          mul_pow, div_pow]
        have hsq_diff : |g (μ + σ • z) - g μ| ^ 2 ≤ (L_i * (σ * ‖z‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hmvt 2
        calc |g (μ + σ • z) - g μ| ^ 2 / σ ^ 2 * ‖z i‖ ^ 2
            ≤ (L_i * (σ * ‖z‖)) ^ 2 / σ ^ 2 * ‖z i‖ ^ 2 := by gcongr
          _ = L_i ^ 2 * (‖z‖ ^ 2 * ‖z i‖ ^ 2) := by field_simp [hσ.1.ne']
      have hint_prod : Integrable (fun z : JointAction N d ↦ L_i ^ 2 * (‖z‖ ^ 2 * ‖z i‖ ^ 2))
          (stdGaussian (JointAction N d)) := by
        have hdom : Integrable (fun z : JointAction N d ↦ L_i ^ 2 * ‖z‖ ^ 4)
            (stdGaussian (JointAction N d)) := by
          have h0 := (integrable_norm_pow_mul_exp_subGaussian_stdGaussian
            (E := JointAction N d) le_rfl zero_le_one one_lt_two 4).const_mul (L_i ^ 2)
          refine h0.congr (ae_of_all _ fun z ↦ by simp)
        refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hzi2 : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) 2
        calc L_i ^ 2 * (‖z‖ ^ 2 * ‖z i‖ ^ 2) ≤ L_i ^ 2 * (‖z‖ ^ 2 * ‖z‖ ^ 2) := by gcongr
          _ = L_i ^ 2 * ‖z‖ ^ 4 := by ring
      calc ∫ z in Sᶜ, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d))
          ≤ ∫ z in Sᶜ, L_i ^ 2 * (‖z‖ ^ 2 * ‖z i‖ ^ 2) ∂(stdGaussian (JointAction N d)) :=
            setIntegral_mono_on h_raw_sq.integrableOn hint_prod.integrableOn hS.compl h_mvt_sc
        _ ≤ ∫ z, L_i ^ 2 * (‖z‖ ^ 2 * ‖z i‖ ^ 2) ∂(stdGaussian (JointAction N d)) :=
            setIntegral_le_integral hint_prod (ae_of_all _ fun _ ↦ by positivity)
        _ = L_i ^ 2 * ∫ z, ‖z‖ ^ 2 * ‖z i‖ ^ 2 ∂(stdGaussian (JointAction N d)) :=
            integral_const_mul _ _
        _ = L_i ^ 2 * ((N : ℝ) * (d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
            rw [integral_norm_sq_mul_norm_proj_sq_stdGaussian]
    have h_out_bound :
        ∫ z in S, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) ≤ K_out := by
      have h_pt_s : ∀ z ∈ S,
          ‖twoPointGradEst J i σ μ z‖ ^ 2 ≤
            (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 *
              (‖z‖ ^ 4 * Real.exp (2 * ‖μ + σ • z‖ ^ α)) := by
        intro z hz
        simp only [S, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1] at hz
        have hinv_le : 1 / σ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hσ.1)]
          have h1 : (1 : ℝ) ^ 2 ≤ (σ * ‖z‖) ^ 2 := pow_le_pow_left₀ zero_le_one hz 2
          nlinarith
        have hexp_ge : 1 ≤ Real.exp (‖μ + σ • z‖ ^ α) := Real.one_le_exp (by positivity)
        have hJμ : |J i (WithLp.ofLp μ)| ≤ C_J * Real.exp (R_A ^ α) :=
          (hJ_le μ).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg _) hμ_norm hα0)) (by positivity))
        have hdiff_le : |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ≤
            (C_J + C_J * Real.exp (R_A ^ α)) * Real.exp (‖μ + σ • z‖ ^ α) := by
          calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)|
              ≤ |J i (WithLp.ofLp (μ + σ • z))| + |J i (WithLp.ofLp μ)| := abs_sub _ _
            _ ≤ C_J * Real.exp (‖μ + σ • z‖ ^ α) +
                  (C_J * Real.exp (R_A ^ α)) * Real.exp (‖μ + σ • z‖ ^ α) := by
                refine add_le_add (hJ_le (μ + σ • z)) ?_
                calc |J i (WithLp.ofLp μ)|
                    ≤ C_J * Real.exp (R_A ^ α) := hJμ
                  _ = (C_J * Real.exp (R_A ^ α)) * 1 := by ring
                  _ ≤ (C_J * Real.exp (R_A ^ α)) * Real.exp (‖μ + σ • z‖ ^ α) :=
                      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
            _ = (C_J + C_J * Real.exp (R_A ^ α)) * Real.exp (‖μ + σ • z‖ ^ α) := by ring
        simp only [twoPointGradEst, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hσ.1,
          mul_pow, div_pow]
        have hzi2 : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) 2
        calc |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ^ 2 / σ ^ 2 * ‖z i‖ ^ 2
            = |J i (WithLp.ofLp (μ + σ • z)) - J i (WithLp.ofLp μ)| ^ 2 *
                (1 / σ ^ 2) * ‖z i‖ ^ 2 := by ring
          _ ≤ ((C_J + C_J * Real.exp (R_A ^ α)) * Real.exp (‖μ + σ • z‖ ^ α)) ^ 2 *
                ‖z‖ ^ 2 * ‖z‖ ^ 2 := by gcongr
          _ = (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 *
                (‖z‖ ^ 4 * Real.exp (2 * ‖μ + σ • z‖ ^ α)) := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have hdom_tail : Integrable (fun z : JointAction N d ↦
          (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 * (‖z‖ ^ 4 * Real.exp (2 * ‖μ + σ • z‖ ^ α)))
          (stdGaussian (JointAction N d)) := by
        have h0 := (integrable_norm_pow_mul_exp_shift_stdGaussian (N := N) (d := d)
          (by norm_num : (0 : ℝ) ≤ 2) hα0 hα2 (norm_nonneg μ) σ 4).const_mul
          ((C_J + C_J * Real.exp (R_A ^ α)) ^ 2)
        refine h0.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
        exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
      calc ∫ z in S, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d))
          ≤ ∫ z in S, (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 *
              (‖z‖ ^ 4 * Real.exp (2 * ‖μ + σ • z‖ ^ α)) ∂(stdGaussian (JointAction N d)) :=
            setIntegral_mono_on h_raw_sq.integrableOn hdom_tail.integrableOn hS h_pt_s
        _ = (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 *
              ∫ z in S, ‖z‖ ^ 4 * Real.exp (2 * ‖μ + σ • z‖ ^ α)
                ∂(stdGaussian (JointAction N d)) := integral_const_mul _ _
        _ ≤ (C_J + C_J * Real.exp (R_A ^ α)) ^ 2 *
              (M_tail * Real.exp (-(1 / (8 * σ ^ 2)))) :=
            mul_le_mul_of_nonneg_left (hTail μ hμ_norm σ hσ) (by positivity)
        _ ≤ K_out := by
            dsimp [K_out]
            have hexp_le1 : Real.exp (-(1 / (8 * σ ^ 2))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            have hM_le : M_tail * Real.exp (-(1 / (8 * σ ^ 2))) ≤ M_tail :=
              mul_le_of_le_one_right (by positivity) hexp_le1
            exact mul_le_mul_of_nonneg_left hM_le (sq_nonneg _)
    change 4 * ∫ z, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)) ≤
      C_i * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1)
    rw [hsplit_int]
    have hnd_nn : 0 ≤ (N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1 := by positivity
    calc 4 * ((∫ z in Sᶜ, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d))) +
            ∫ z in S, ‖twoPointGradEst J i σ μ z‖ ^ 2 ∂(stdGaussian (JointAction N d)))
        ≤ 4 * (L_i ^ 2 * ((N : ℝ) * (d : ℝ) ^ 2 + 2 * (d : ℝ)) + K_out) := by gcongr
      _ ≤ (8 * L_i ^ 2 + 4 * K_out + 1) * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1) := by
          have : 0 ≤ (N : ℝ) * (d : ℝ) ^ 2 := by positivity
          have : 0 ≤ (d : ℝ) := by positivity
          have : 0 ≤ L_i ^ 2 := sq_nonneg _
          have : 0 ≤ K_out := by dsimp [K_out]; positivity
          nlinarith
      _ = C_i * ((N : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) + 1) := rfl
  choose C_fn hC_pos hC_bound using hper_i
  refine ⟨(∑ i : Fin N, C_fn i) + 1, by
      have : 0 ≤ ∑ i : Fin N, C_fn i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
      linarith,
    fun μ hμ σ hσ i ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hC_bound i μ hμ σ hσ
  refine ⟨hint, hle.trans ?_⟩
  have hCi_le : C_fn i ≤ (∑ j : Fin N, C_fn j) + 1 := by
    have hmem : C_fn i ≤ ∑ j : Fin N, C_fn j :=
      Finset.single_le_sum (fun j _ ↦ (hC_pos j).le) (Finset.mem_univ i)
    linarith
  gcongr

end GradientEstimators

end Papers.arxiv_2304_02355
