module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v2),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05529.PrecisionAndConcentration

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian Approximation Lower Bounds for Unimodal and Multimodal Target Distributions

This module formalizes under standard Lean axioms the unimodal and multimodal Gaussian
approximation theory of Section 3.3 (`\label{sec:asp_c}`, lines 671–775) of
`main.tex` (`arXiv:2305.05529v2`) on `EuclideanSpace ℝ (Fin d)`:

1. **Unimodal Gaussian approximation lower bound (`\label{eq:unimodal}`, `main.tex:711–717`)**:
   `unimodalApproximationTailLowerBound`, `unimodalApproximationLowerBound`,
   `unimodal_gaussian_ratio_eq`, shift-free `unimodal_gaussian_approximation_lower_bound` (via
   `gibbsDensity_sub_const` without $V(\mu) = 0$), and `unimodalApproximationLowerBound_pos`.
2. **Corollary 3.8 (`v1` Corollary 2) discrepancy and sharp repair (`main.tex:764–766`)**:
   `counterexample_corollary2_strict_subset` exhibits an explicit 1D counterexample when
   $\Omega \subsetneq \mathbf{B}_2(\mu, R)$ is normalized over $\Omega$, paired with the repaired
   infimum bound `unimodal_gaussian_approximation_sInf_ball_lower_bound` over
   $\mathbf{B}_2(\mu, R)$.
3. **Remark 3.9 (`v1` Remark 2.1 / Remark 6, `main.tex:768–770`) & Remark 3.10
   (`main.tex:773–775`)**:
   `unimodalApproximationLowerBound_antitone_kappa` (monotone in $\kappa = L / M$ at fixed $L$),
   `unimodalApproximationLowerBound_antitone_dim` (monotone in $d_1 \le d_2$ for
   $R \ge \sqrt{d_2 / L}$), `unimodal_gaussian_ratio_eq_tailLowerBound_isotropic` (exact at
   $M = L$), `tendsto_unimodalApproximationLowerBound_atTop_zero`, and full Remark 3.9 / Remark 6
   coverage:
   `counterexample_remark6_kappa_fixed_M` (increasing $\kappa$ via $L$ at fixed $M$),
   `counterexample_remark6_dim_unconstrained` (increasing $d$ without $R \ge \sqrt{d_2 / L}$),
   `not_isStronglyConvexSmoothPotential_of_eq_linear_norm` /
   `not_strongConvexOn_of_eq_linear_norm` (linear outer growth fails strong convexity),
   `lt_half_mul_norm_sub_sq_of_hessian_eq_M` /
   `not_eq_half_mul_norm_sub_sq_outside_of_hessian_eq_M` ($V(x) < \frac{L}{2}\|x - \mu\|_2^2$
   when $\nabla^2 V(\mu) = M\mathbf{I}_d$, $M < L$),
   `unimodal_gaussian_approximation_lower_bound_of_hessian_eq_M` (sharp bound without
   $\exp(-(L - M)R^2 / 2)$), and `counterexample_remark6_sharpness_M_lt_L` (1D $C^{1,1}$ witness).
4. **Multimodal Gaussian mixture approximation (Theorem 3.7 / `v1` Theorem 2 `\label{Theorem2}`,
   `main.tex:718–758`)**:
   `multimodalTargetDensity`, `multimodalSupport`, `le_sum_div_sum_of_le_mul`,
   `sum_div_sum_ge_inf_ratio`, shift-free `modeWeight_multimodal_of_wellSeparated`,
   `multimodal_gaussian_approximation_lower_bound`,
   `multimodal_gaussian_approximation_exp_lower_bound`, and
   `exists_multimodal_gaussian_approximation_witness`.

## Source correspondence

Corresponds to Section 3.3 (`\label{sec:asp_c}`, Theorem 3.7 `\label{Theorem2}`, Corollary 3.8,
Remarks 3.9–3.10, lines 671–775 of `main.tex`, `arXiv:2305.05529v2`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

variable {d : ℕ}

/-! ### 1. Unimodal Gaussian Approximation, Corollary 3.8, and Remarks 3.9–3.10 -/

section UnimodalApproximation

/-- Unimodal Gaussian approximation lower bound in terms of the tail probability $\Phi(R; L)$:
$(M / L)^{d/2} (1 - \Phi(R; L)) \exp(-(L - M) R^2 / 2)$. -/
def unimodalApproximationTailLowerBound (d : ℕ) (M L R : ℝ) : ℝ :=
  (M / L) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d L R) * Real.exp (-((L - M) * R ^ 2) / 2)

/-- Definitional unfolding of `unimodalApproximationTailLowerBound`. -/
theorem unimodalApproximationTailLowerBound_def (d : ℕ) (M L R : ℝ) :
    unimodalApproximationTailLowerBound d M L R =
      (M / L) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d L R) *
        Real.exp (-((L - M) * R ^ 2) / 2) := by rfl

/-- Explicit exponential unimodal Gaussian approximation lower bound $C(d, M, L, R)$:
$C(d, M, L, R) = (M / L)^{d/2} [1 - \exp(-(L / 2)(R - \sqrt{d / L})^2)]
\exp(-(L - M) R^2 / 2)$. -/
def unimodalApproximationLowerBound (d : ℕ) (M L R : ℝ) : ℝ :=
  (M / L) ^ ((d : ℝ) / 2) *
    (1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2)) *
    Real.exp (-((L - M) * R ^ 2) / 2)

/-- Definitional unfolding of `unimodalApproximationLowerBound`. -/
theorem unimodalApproximationLowerBound_def (d : ℕ) (M L R : ℝ) :
    unimodalApproximationLowerBound d M L R =
      (M / L) ^ ((d : ℝ) / 2) *
        (1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2)) *
        Real.exp (-((L - M) * R ^ 2) / 2) := by rfl

/-- For $0 < M \le L$ and $R \ge \sqrt{d / L}$, $C(d, M, L, R)$ is at most
`unimodalApproximationTailLowerBound d M L R`. -/
theorem unimodalApproximationLowerBound_le_tailLowerBound (d : ℕ) {M L R : ℝ}
    (hM : 0 < M) (hML : M ≤ L) (hR : Real.sqrt ((d : ℝ) / L) ≤ R) :
    unimodalApproximationLowerBound d M L R ≤ unimodalApproximationTailLowerBound d M L R := by
  have hL : 0 < L := lt_of_lt_of_le hM hML
  have htail := scaledGaussianTailProb_le_exp d hL hR
  rw [unimodalApproximationLowerBound_def, unimodalApproximationTailLowerBound_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left htail 1) (Real.rpow_nonneg (by positivity) _))
    (Real.exp_nonneg _)

/-- Exact ratio factorization of $\hat{\rho}(x) = \mathcal{N}(x; \mu, \Sigma)$ and the normalized
Gibbs density $\pi(x)$ on $\mathbf{B}_2(\mu, R)$:
$\hat{\rho}(x) / \pi(x) = (Z_\pi / (|\Sigma|^{1/2} (2\pi)^{d/2}))
\exp(V(x) - \langle x - \mu, \Sigma^{-1}(x - \mu) \rangle / 2)$. -/
theorem unimodal_gaussian_ratio_eq {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hx : x ∈ Metric.ball μ R)
    (hV_int : IntegrableOn (fun y ↦ Real.exp (-V y)) (Metric.ball μ R) volume)
    (hS : S.PosDef) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S x /
        gibbsDensity (Metric.ball μ R) V x =
      (gibbsPartitionFunction (Metric.ball μ R) V /
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2))) *
      Real.exp (V x - ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
  have hZ_pos : 0 < gibbsPartitionFunction (Metric.ball μ R) V := by
    rw [gibbsPartitionFunction_def,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hV_int,
      Set.inter_eq_right.mpr fun y _ ↦ (Real.exp_pos _).ne']
    exact Metric.measure_ball_pos volume μ (pos_of_mem_ball hx)
  rw [div_eq_iff (gibbsDensity_pos_of_mem hx hZ_pos).ne', gibbsDensity_of_mem hx,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  rw [show (2 * Real.pi) ^ (-(d : ℝ) / 2) = ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ by
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)],
    show S.det ^ (-(1 : ℝ) / 2) = (S.det ^ ((1 : ℝ) / 2))⁻¹ by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hS.det_pos.le],
    show Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) =
      Real.exp (V x - ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) * Real.exp (-V x) by
        rw [← Real.exp_add]; congr 1; ring]
  rw [← one_mul (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * (S.det ^ ((1 : ℝ) / 2))⁻¹ * _),
    ← div_self hZ_pos.ne']
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Shift-free ratio factorization of $\hat{\rho}(x) / \pi(x)$ expressed using the normalized
potential $y \mapsto V(y) - V(\mu)$ without assuming $V(\mu) = 0$. -/
theorem unimodal_gaussian_ratio_sub_eq {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hx : x ∈ Metric.ball μ R)
    (hV_int : IntegrableOn (fun y ↦ Real.exp (-V y)) (Metric.ball μ R) volume)
    (hS : S.PosDef) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S x /
        gibbsDensity (Metric.ball μ R) V x =
      (gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2))) *
      Real.exp ((V x - V μ) - ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
  have hV_sub_int : IntegrableOn (fun y ↦ Real.exp (-(V y - V μ))) (Metric.ball μ R) volume := by
    rw [show (fun y ↦ Real.exp (-(V y - V μ))) = fun y ↦ Real.exp (V μ) * Real.exp (-V y) from
      funext fun y ↦ by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, Real.exp_add]]
    exact hV_int.const_mul (Real.exp (V μ))
  rw [← gibbsDensity_sub_const (Metric.ball μ R) V (V μ)]
  exact unimodal_gaussian_ratio_eq hx hV_sub_int hS

private lemma unimodal_prefactor_le {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hS : IsBoundedPrecisionMatrix M L S) :
    (M / L) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d L R) ≤
      gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2)) := by
  have hZ_div : (1 - scaledGaussianTailProb d L R) / L ^ ((d : ℝ) / 2) ≤
      gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
        (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    exact (le_of_eq (by ring)).trans
      (gibbsPartitionFunction_sub_ball_ge_mul_one_sub_tail (R := R) hV hgrad)
  have hdet_bound : M ^ ((d : ℝ) / 2) ≤ (S.det ^ ((1 : ℝ) / 2))⁻¹ := by
    have h := (sqrt_det_le_rpow_neg_half hS).2
    rwa [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hS.det_pos.le] at h
  have hmul := mul_le_mul hdet_bound hZ_div
    (div_nonneg (sub_nonneg.mpr (scaledGaussianTailProb_le_one d L R))
      (Real.rpow_nonneg hV.L_pos.le _))
    (inv_nonneg.mpr (Real.rpow_nonneg hS.det_pos.le _))
  rw [Real.div_rpow hV.M_pos.le hV.L_pos.le]
  rwa [show M ^ ((d : ℝ) / 2) * ((1 - scaledGaussianTailProb d L R) / L ^ ((d : ℝ) / 2)) =
      (M ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) * (1 - scaledGaussianTailProb d L R) by ring,
    show (S.det ^ ((1 : ℝ) / 2))⁻¹ *
      (gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
        (2 * Real.pi) ^ ((d : ℝ) / 2)) =
      gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2)) by ring] at hmul

/-- **Unimodal Gaussian approximation lower bound (Eq. (23))**: if $V$ is $M$-strongly convex and
$L$-smooth with critical point $\mu$ ($\nabla V(\mu) = 0$), $\Sigma$ satisfies
`IsBoundedPrecisionMatrix M L S`, and $R \ge \sqrt{d / L}$, then for every
$x \in \mathbf{B}_2(\mu, R)$ both `unimodalApproximationTailLowerBound d M L R` and
`unimodalApproximationLowerBound d M L R` bound $\mathcal{N}(x; \mu, \Sigma) / \pi(x)$ from below
(without requiring $V(\mu) = 0$). -/
theorem unimodal_gaussian_approximation_lower_bound {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ x : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hS : IsBoundedPrecisionMatrix M L S)
    (hR : Real.sqrt ((d : ℝ) / L) ≤ R) (hx : x ∈ Metric.ball μ R) :
    unimodalApproximationTailLowerBound d M L R ≤
        TauCeti.Probability.multivariateGaussianPDFReal μ S x /
          gibbsDensity (Metric.ball μ R) V x ∧
      unimodalApproximationLowerBound d M L R ≤
        TauCeti.Probability.multivariateGaussianPDFReal μ S x /
          gibbsDensity (Metric.ball μ R) V x := by
  have hpref := unimodal_prefactor_le (R := R) hV hgrad hS
  have hx_le : ‖x - μ‖ ≤ R := by rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx.le
  have hexp := Real.exp_le_exp.mpr (potential_sub_mode_sub_mahalanobis_ge hV hgrad hS hx_le)
  have hpref_nn : 0 ≤ gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
      (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2)) :=
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hV.M_pos.le hV.L_pos.le) _)
      (sub_nonneg.mpr (scaledGaussianTailProb_le_one d L R))).trans hpref
  have hV_int : IntegrableOn (fun y ↦ Real.exp (-V y)) (Metric.ball μ R) volume :=
    ((Real.continuous_exp.comp hV.continuous.neg).continuousOn.integrableOn_compact
      (isCompact_closedBall μ R)).mono_set Metric.ball_subset_closedBall
  have htail_bound : unimodalApproximationTailLowerBound d M L R ≤
      TauCeti.Probability.multivariateGaussianPDFReal μ S x /
        gibbsDensity (Metric.ball μ R) V x := by
    rw [unimodal_gaussian_ratio_sub_eq hx hV_int hS.posDef, unimodalApproximationTailLowerBound_def]
    exact mul_le_mul hpref hexp (Real.exp_nonneg _) hpref_nn
  exact ⟨htail_bound,
    (unimodalApproximationLowerBound_le_tailLowerBound d hV.M_pos hV.M_le_L hR).trans htail_bound⟩

/-- Counterexample to the strict-subset literal formulation of Corollary 3.8 (`v1` Corollary 2,
`main.tex`, lines 764–766): when $\Omega \subsetneq \mathbf{B}_2(\mu, R)$ is a strict subset and
$\pi_\Omega(x) = \mathbf{1}_\Omega(x)\exp(-V(x)) / Z_\Omega$ is normalized over $\Omega$, the
bound $C(d, M, L, R)$ can fail. For $d = 1$, $M = L = 1$, $\mu = 0$, $V(x) = \frac{1}{2}\|x\|_2^2$,
$\Sigma = (\nabla^2 V(\mu))^{-1} = \mathbf{I}_1$, $R = 2$, and
$\Omega = \mathbf{B}_2(0, 1/10) \subseteq \mathbf{B}_2(0, 2)$, all structural hypotheses (including
openness, Gibbs integrability and unit normalization, positivity, $C^2$ regularity, and
Hessian-inverse covariance) hold at $0 \in \Omega$ while
$\hat{\rho}(0) / \pi_\Omega(0) < C(1, 1, 1, 2)$. -/
theorem counterexample_corollary2_strict_subset :
    ∃ (M L R : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) (V : EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      IsStronglyConvexSmoothPotential M L V ∧
      ContDiffAt ℝ 2 V μ ∧
      V μ = 0 ∧ ProbabilityTheory.eucGrad V μ = 0 ∧
      IsBoundedPrecisionMatrix M L S ∧
      S = (eucHessianMatrix V μ)⁻¹ ∧
      Real.sqrt ((1 : ℝ) / L) < R ∧
      IsOpen Ω ∧
      Ω ⊆ Metric.ball μ R ∧
      μ ∈ Ω ∧
      IntegrableOn (fun y ↦ Real.exp (-V y)) Ω volume ∧
      0 < gibbsPartitionFunction Ω V ∧
      ∫ y in Ω, gibbsDensity Ω V y ∂volume = 1 ∧
      0 < gibbsDensity Ω V μ ∧
      TauCeti.Probability.multivariateGaussianPDFReal μ S μ / gibbsDensity Ω V μ <
        unimodalApproximationLowerBound 1 M L R := by
  let μ : EuclideanSpace ℝ (Fin 1) := 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - μ‖ ^ 2
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball μ (1 / 10)
  have hV := isStronglyConvexSmoothPotential_half_mul_norm_sub_sq zero_lt_one le_rfl le_rfl μ
  have hV2 : ContDiffAt ℝ 2 V μ := by
    dsimp [V, μ]; simp only [sub_zero]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  have hV0 : V μ = 0 := by simp [V]
  have hgrad : ProbabilityTheory.eucGrad V μ = 0 := by
    dsimp [V]; rw [eucGrad_half_mul_norm_sub_sq, sub_self, smul_zero]
  have hS : IsBoundedPrecisionMatrix 1 1 S := isBoundedPrecisionMatrix_one zero_lt_one le_rfl le_rfl
  have hhess : eucHessianMatrix V μ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hV_part : ProbabilityTheory.eucPartial 0 V = ⇑(innerSL ℝ e₀) := by
      ext y; rw [ProbabilityTheory.eucPartial_apply, ← ProbabilityTheory.inner_eucGrad]
      dsimp only [V, μ]
      rw [eucGrad_half_mul_norm_sub_sq 1 0 y, one_smul, sub_zero, real_inner_comm,
        innerSL_apply_apply]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [eucHessianMatrix_apply, ProbabilityTheory.eucHessian_apply,
      ProbabilityTheory.eucPartial_apply, hV_part,
      (innerSL ℝ e₀).hasFDerivAt.fderiv, innerSL_apply_apply]
    dsimp only [e₀]
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_eq_same,
      Matrix.one_apply_eq]
  have hS_hess : S = (eucHessianMatrix V μ)⁻¹ := by rw [hhess, inv_one]
  have hmem : μ ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hV_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-V y)) Ω volume :=
    ((Real.continuous_exp.comp hV.continuous.neg).continuousOn.integrableOn_compact
      (isCompact_closedBall μ (1 / 10))).mono_set Metric.ball_subset_closedBall
  have hZ_pos : 0 < gibbsPartitionFunction Ω V := by
    rw [gibbsPartitionFunction_def,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hV_int,
      Set.inter_eq_right.mpr fun y _ ↦ (Real.exp_pos _).ne']
    exact Metric.measure_ball_pos volume μ (by norm_num)
  have hZ_le : gibbsPartitionFunction Ω V ≤ volume.real Ω := by
    rw [gibbsPartitionFunction_def]
    refine (setIntegral_mono_on hV_int (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball fun x _ ↦ Real.exp_le_one_iff.mpr ?_).trans_eq (by simp)
    have : 0 ≤ V x := by dsimp [V]; positivity
    linarith
  have hvol_le : volume.real Ω ≤ 1 / 5 := by
    let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
    let box : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10)
    have hbox_sub : Ω ⊆ e ⁻¹' box := fun x hx i _ ↦ by
      rw [Metric.mem_ball, dist_eq_norm, show x - μ = x by simp [μ]] at hx
      exact mem_Ioo.mpr (abs_lt.mp ((Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans_lt hx))
    have hvol_pre : volume (e ⁻¹' box) = ENNReal.ofReal (1 / 5) := by
      rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
        Real.volume_pi_Ioo, Fintype.prod_unique]
      norm_num
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hbox_sub).trans_eq hvol_pre)).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  have hratio_lt :
      TauCeti.Probability.multivariateGaussianPDFReal μ S μ / gibbsDensity Ω V μ < 1 / 10 := by
    have hpdf : TauCeti.Probability.multivariateGaussianPDFReal μ S μ =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin, Nat.cast_one, S, Matrix.det_one, Real.one_rpow, sub_self,
        inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]
      rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity)]
    have hgibbs : gibbsDensity Ω V μ = 1 / gibbsPartitionFunction Ω V := by
      rw [gibbsDensity_of_mem hmem, hV0, neg_zero, Real.exp_zero]
    have h2pi_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]))
    rw [hpdf, hgibbs, div_div_eq_mul_div, div_one, ← div_eq_inv_mul]
    exact ((div_le_div_of_nonneg_right (hZ_le.trans hvol_le)
      (Real.sqrt_pos.mpr (by positivity)).le).trans_lt
      (div_lt_div_of_pos_left (by norm_num) (by norm_num) h2pi_gt)).trans_eq (by norm_num)
  have hbound_gt : (1 / 3 : ℝ) ≤ unimodalApproximationLowerBound 1 1 1 2 := by
    simp only [unimodalApproximationLowerBound_def, Nat.cast_one]
    rw [show (1 / 1 : ℝ) ^ ((1 : ℝ) / 2) = 1 by norm_num,
      show -(1 / 2 : ℝ) * (2 - Real.sqrt ((1 : ℝ) / 1)) ^ 2 = -(1 / 2 : ℝ) by norm_num,
      show -((1 - 1 : ℝ) * (2 : ℝ) ^ 2) / 2 = 0 by norm_num, Real.exp_zero, one_mul, mul_one,
      Real.exp_neg]
    have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ 2 / 3 :=
      (inv_le_comm₀ (Real.exp_pos (1 / 2 : ℝ)) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
    linarith
  exact ⟨1, 1, 2, μ, V, S, Ω, hV, hV2, hV0, hgrad, hS, hS_hess, by norm_num,
    Metric.isOpen_ball, Metric.ball_subset_ball (by norm_num), hmem, hV_int, hZ_pos,
    setIntegral_gibbsDensity_eq_one measurableSet_ball hZ_pos,
    gibbsDensity_pos_of_mem hmem hZ_pos, by linarith⟩

/-- Sharp repaired Corollary 2 on the full ball $\Omega = \mathbf{B}_2(\mu, R)$ ($R > 0$):
$\inf_{x \in \mathbf{B}_2(\mu, R)} (\mathcal{N}(x; \mu, \Sigma) / \pi(x)) \ge C(d, M, L, R)$. -/
theorem unimodal_gaussian_approximation_sInf_ball_lower_bound {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hS : IsBoundedPrecisionMatrix M L S)
    (hR_pos : 0 < R) (hR : Real.sqrt ((d : ℝ) / L) ≤ R) :
    unimodalApproximationLowerBound d M L R ≤
      sInf ((fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal μ S x /
        gibbsDensity (Metric.ball μ R) V x) '' Metric.ball μ R) :=
  le_csInf (Set.Nonempty.image _ ⟨μ, Metric.mem_ball_self hR_pos⟩)
    fun _ ⟨_, hx, hy⟩ ↦ hy ▸ (unimodal_gaussian_approximation_lower_bound hV hgrad hS hR hx).2

/-- Infimum formulation of the unimodal Gaussian approximation lower bound over any nonempty subset
$\Omega \subseteq \mathbf{B}_2(\mu, R)$ for the ball-normalized density $\pi = \mathrm{gibbsDensity}
(\mathbf{B}_2(\mu, R)) V$:
$\inf_{x \in \Omega} (\mathcal{N}(x; \mu, \Sigma) / \pi(x)) \ge C(d, M, L, R)$. -/
theorem unimodal_gaussian_approximation_sInf_lower_bound {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsStronglyConvexSmoothPotential M L V)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hS : IsBoundedPrecisionMatrix M L S)
    (hR : Real.sqrt ((d : ℝ) / L) ≤ R) (hΩ_sub : Ω ⊆ Metric.ball μ R) (hΩ_ne : Ω.Nonempty) :
    unimodalApproximationLowerBound d M L R ≤
      sInf ((fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal μ S x /
        gibbsDensity (Metric.ball μ R) V x) '' Ω) :=
  le_csInf (hΩ_ne.image _) fun _ ⟨_, hx, hy⟩ ↦
    hy ▸ (unimodal_gaussian_approximation_lower_bound hV hgrad hS hR (hΩ_sub hx)).2

/-- Strict positivity of $C(d, M, L, R)$ whenever $0 < M \le L$ and $R > \sqrt{d / L}$. -/
theorem unimodalApproximationLowerBound_pos (d : ℕ) {M L R : ℝ}
    (hM : 0 < M) (hML : M ≤ L) (hR : Real.sqrt ((d : ℝ) / L) < R) :
    0 < unimodalApproximationLowerBound d M L R := by
  have hL : 0 < L := lt_of_lt_of_le hM hML
  have hexp_lt : Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos (sub_pos.mpr hR)]
  rw [unimodalApproximationLowerBound_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hM hL) _) (sub_pos.mpr hexp_lt))
    (Real.exp_pos _)

/-- **Remark 2.1 (monotonicity in $\kappa = L / M$ at fixed $L$)**: for fixed $L > 0$,
increasing the condition number $\kappa = L / M$ (equivalently decreasing $0 < M_2 \le M_1 \le L$,
so $L / M_1 \le L / M_2$) decreases $C(d, M, L, R)$. -/
theorem unimodalApproximationLowerBound_antitone_kappa (d : ℕ) {M₁ M₂ L R : ℝ}
    (hM₂ : 0 < M₂) (hM : M₂ ≤ M₁) (hML : M₁ ≤ L) :
    unimodalApproximationLowerBound d M₂ L R ≤ unimodalApproximationLowerBound d M₁ L R := by
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hM₂ hM; have hL : 0 < L := lt_of_lt_of_le hM₁ hML
  have hpow : (M₂ / L) ^ ((d : ℝ) / 2) ≤ (M₁ / L) ^ ((d : ℝ) / 2) := Real.rpow_le_rpow
    (div_nonneg hM₂.le hL.le) (div_le_div_of_nonneg_right hM hL.le) (by positivity)
  have hexp : Real.exp (-((L - M₂) * R ^ 2) / 2) ≤ Real.exp (-((L - M₁) * R ^ 2) / 2) := by
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_right (sub_le_sub_left hM L) (sq_nonneg R)]
  have htail_nn : 0 ≤ 1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2) := by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [sq_nonneg (R - Real.sqrt ((d : ℝ) / L))]
  rw [unimodalApproximationLowerBound_def, unimodalApproximationLowerBound_def]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hpow htail_nn) hexp (Real.exp_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) htail_nn)

/-- **Remark 2.1 (curse of dimension)**: for fixed $0 < M \le L$ and $R \ge \sqrt{d_2 / L}$,
increasing dimension $d_1 \le d_2$ decreases $C(d, M, L, R)$. -/
theorem unimodalApproximationLowerBound_antitone_dim {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {M L R : ℝ}
    (hM : 0 < M) (hML : M ≤ L) (hR : Real.sqrt ((d₂ : ℝ) / L) ≤ R) :
    unimodalApproximationLowerBound d₂ M L R ≤ unimodalApproximationLowerBound d₁ M L R := by
  have hL : 0 < L := lt_of_lt_of_le hM hML; have hML_pos : 0 < M / L := div_pos hM hL
  have hpow : (M / L) ^ ((d₂ : ℝ) / 2) ≤ (M / L) ^ ((d₁ : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hML_pos ((div_le_one hL).mpr hML)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by norm_num))
  have hsq_le : (R - Real.sqrt ((d₂ : ℝ) / L)) ^ 2 ≤ (R - Real.sqrt ((d₁ : ℝ) / L)) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hR) (sub_le_sub_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) hL.le)) R) 2
  have htail_le : 1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d₂ : ℝ) / L)) ^ 2) ≤
      1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d₁ : ℝ) / L)) ^ 2) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  have htail₂_nn : 0 ≤ 1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d₂ : ℝ) / L)) ^ 2) := by
    rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [sq_nonneg (R - Real.sqrt ((d₂ : ℝ) / L))]
  rw [unimodalApproximationLowerBound_def, unimodalApproximationLowerBound_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hpow htail_le htail₂_nn (Real.rpow_nonneg hML_pos.le _)) (Real.exp_nonneg _)

private lemma smul_one_toEuclideanLin (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = c • v := by
  ext i; change ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v.ofLp) i = c * v i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

/-- **Remark 2.1 (isotropic sharpness)**: for $M = L > 0$, $V(x) = \frac{L}{2}\|x - \mu\|_2^2$,
and $\Sigma = L^{-1} \mathbf{I}_d$, the ratio $\hat{\rho}(x) / \pi(x)$ equals
`unimodalApproximationTailLowerBound d L L R` identically on $\mathbf{B}_2(\mu, R)$. -/
theorem unimodal_gaussian_ratio_eq_tailLowerBound_isotropic {L R : ℝ} (hL : 0 < L)
    {μ x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball μ R) :
    TauCeti.Probability.multivariateGaussianPDFReal μ (L⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) x /
        gibbsDensity (Metric.ball μ R) (fun y ↦ (L / 2) * ‖y - μ‖ ^ 2) x =
      unimodalApproximationTailLowerBound d L L R := by
  let S : Matrix (Fin d) (Fin d) ℝ := L⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_inv : S⁻¹ = L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by simp [S, hL.ne'])
  have hS_quad : ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2 = (L / 2) * ‖x - μ‖ ^ 2 := by
    rw [hS_inv, smul_one_toEuclideanLin, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hZ : gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ (L / 2) * ‖y - μ‖ ^ 2) =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2)) *
        (1 - scaledGaussianTailProb d L R) := by
    rw [gibbsPartitionFunction_def]
    simpa [neg_mul] using setIntegral_exp_neg_half_mul_norm_sub_sq_ball d μ hL R
  have hdet_rpow : S.det ^ ((1 : ℝ) / 2) = (L ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show S.det = (L ^ d)⁻¹ by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow],
      Real.inv_rpow (pow_nonneg hL.le d), ← Real.rpow_natCast L d, ← Real.rpow_mul hL.le]
    congr 2; ring
  have hV_int : IntegrableOn (fun y ↦ Real.exp (-((L / 2) * ‖y - μ‖ ^ 2)))
      (Metric.ball μ R) volume :=
    ((by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-((L / 2) * ‖y - μ‖ ^ 2)))).continuousOn.integrableOn_compact
      (isCompact_closedBall μ R)).mono_set Metric.ball_subset_closedBall
  have h2pi_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hL_rpow_pos : 0 < L ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  rw [unimodal_gaussian_ratio_eq hx hV_int (Matrix.PosDef.one.smul (inv_pos.mpr hL)),
    hS_quad, sub_self, Real.exp_zero, mul_one, hZ, hdet_rpow,
    unimodalApproximationTailLowerBound_def,
    show (L / L) ^ ((d : ℝ) / 2) = 1 by rw [div_self hL.ne', Real.one_rpow],
    show Real.exp (-((L - L) * R ^ 2) / 2) = 1 by simp, one_mul, mul_one]
  field_simp [h2pi_pos.ne', hL_rpow_pos.ne']

/-- **Remark 2.2**: as the domain radius $R \to \infty$, the quadratic mismatch factor
$\exp(-(L - M) R^2 / 2)$ converges to $0$ whenever $M < L$. -/
theorem tendsto_exp_neg_sub_mul_sq_atTop_zero {M L : ℝ} (hML : M < L) :
    Tendsto (fun R : ℝ ↦ Real.exp (-((L - M) * R ^ 2) / 2)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun R : ℝ ↦ ((L - M) / 2) * R ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) (tendsto_pow_atTop (by norm_num))
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun R ↦ by
    simp only [Function.comp_apply]; congr 1; ring

/-- **Remark 2.2**: as the domain radius $R \to \infty$, the unimodal Gaussian approximation lower
bound $C(d, M, L, R)$ converges to $0$ whenever $0 < M < L$. -/
theorem tendsto_unimodalApproximationLowerBound_atTop_zero (d : ℕ) {M L : ℝ}
    (hM : 0 < M) (hML : M < L) :
    Tendsto (fun R : ℝ ↦ unimodalApproximationLowerBound d M L R) atTop (𝓝 0) := by
  have hL : 0 < L := lt_trans hM hML
  have hmul : Tendsto (fun R : ℝ ↦ (L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right atTop (-Real.sqrt ((d : ℝ) / L)) tendsto_id))
  have htail_zero : Tendsto
      (fun R : ℝ ↦ Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun R ↦ by
      simp only [Function.comp_apply]; congr 1; ring
  have hprod := ((tendsto_const_nhds (x := (M / L) ^ ((d : ℝ) / 2))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub htail_zero)).mul
    (tendsto_exp_neg_sub_mul_sq_atTop_zero hML)
  simpa only [unimodalApproximationLowerBound_def, mul_zero] using hprod

/-- **Remark 6 (condition number monotonicity at fixed $M$)**: fixing $M > 0$ and increasing
$\kappa = L / M$ via $L$ can strictly increase $C(d, M, L, R)$ ($d = 4$, $M = 1$, $L_1 = 1$,
$L_2 = 2$, $R = 2$). -/
theorem counterexample_remark6_kappa_fixed_M :
    ∃ (d : ℕ) (M L₁ L₂ R : ℝ),
      0 < d ∧ 0 < M ∧ M ≤ L₁ ∧ L₁ < L₂ ∧ Real.sqrt ((d : ℝ) / L₁) ≤ R ∧
      Real.sqrt ((d : ℝ) / L₂) < R ∧ L₁ / M < L₂ / M ∧
      unimodalApproximationLowerBound d M L₁ R <
        unimodalApproximationLowerBound d M L₂ R := by
  have hsq1 : Real.sqrt (((4 : ℕ) : ℝ) / 1) = 2 := by
    rw [Nat.cast_ofNat, div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR2 : Real.sqrt (((4 : ℕ) : ℝ) / 2) < 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlb1 : unimodalApproximationLowerBound 4 1 1 2 = 0 := by
    rw [unimodalApproximationLowerBound_def, hsq1]; norm_num
  have hlb2 := unimodalApproximationLowerBound_pos 4 zero_lt_one (by norm_num) hR2
  exact ⟨4, 1, 1, 2, 2, by norm_num, zero_lt_one, le_rfl, one_lt_two, hsq1.le, hR2,
    by norm_num, by linarith⟩

/-- **Remark 6 (dimension monotonicity requires $R \ge \sqrt{d_2 / L}$)**: without
$R \ge \sqrt{d_2 / L}$, increasing dimension $d_1 < d_2$ can strictly increase $C(d, M, L, R)$
($d_1 = 4$, $d_2 = 9$, $M = L = 1$, $R = 2$). -/
theorem counterexample_remark6_dim_unconstrained :
    ∃ (d₁ d₂ : ℕ) (M L R : ℝ),
      0 < d₁ ∧ d₁ < d₂ ∧ 0 < M ∧ M ≤ L ∧ 0 < R ∧
      Real.sqrt ((d₁ : ℝ) / L) ≤ R ∧ R < Real.sqrt ((d₂ : ℝ) / L) ∧
      unimodalApproximationLowerBound d₁ M L R <
        unimodalApproximationLowerBound d₂ M L R := by
  have hsq1 : Real.sqrt (((4 : ℕ) : ℝ) / 1) = 2 := by
    rw [Nat.cast_ofNat, div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (((9 : ℕ) : ℝ) / 1) = 3 := by
    rw [Nat.cast_ofNat, div_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlb1 : unimodalApproximationLowerBound 4 1 1 2 = 0 := by
    rw [unimodalApproximationLowerBound_def, hsq1]; norm_num
  have hlb2 : 0 < unimodalApproximationLowerBound 9 1 1 2 := by
    rw [unimodalApproximationLowerBound_def, hsq2, div_one, Real.one_rpow, one_mul,
      show -((1 - 1 : ℝ) * 2 ^ 2) / 2 = 0 by norm_num, Real.exp_zero, mul_one, sub_pos,
      Real.exp_lt_one_iff]
    norm_num
  exact ⟨4, 9, 1, 1, 2, by norm_num, by norm_num, zero_lt_one, le_rfl, zero_lt_two, hsq1.le,
    by linarith, by linarith⟩

private lemma exists_collinear_linear_norm_triple [NeZero d] (L ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_out : ∀ x, x ∉ Metric.ball μ ε → V x = (L / 2) * ‖x - μ‖) :
    ∃ x₀ x₁ x₂ e : EuclideanSpace ℝ (Fin d),
      ‖e‖ = 1 ∧ x₀ - x₁ = -e ∧ x₂ - x₁ = e ∧
      (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₂ = x₁ ∧ ‖x₀ - x₂‖ = 2 ∧
      ∃ t₀ : ℝ, V x₀ = (L / 2) * t₀ ∧ V x₁ = (L / 2) * (t₀ + 1) ∧
        V x₂ = (L / 2) * (t₀ + 2) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by dsimp only [e]; rw [PiLp.norm_single, norm_one]
  let t₀ : ℝ := max ε 1
  have hval (s : ℝ) (hs_ge : ε ≤ s) (hs_pos : 0 ≤ s) : V (μ + s • e) = (L / 2) * s := by
    have hnorm : ‖(μ + s • e) - μ‖ = s := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos, he, mul_one]
    exact (hV_out _ (by rw [Metric.mem_ball, dist_eq_norm, hnorm, not_lt]; exact hs_ge)).trans
      (by rw [hnorm])
  have hnorm02 : ‖(μ + t₀ • e) - (μ + (t₀ + 2) • e)‖ = 2 := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, show t₀ - (t₀ + 2) = -2 by ring, norm_smul,
      Real.norm_eq_abs, abs_of_neg (by norm_num), he]; norm_num
  refine ⟨μ + t₀ • e, μ + (t₀ + 1) • e, μ + (t₀ + 2) • e, e, he,
    by ext i; simp; ring, by ext i; simp; ring, by ext i; simp; ring, hnorm02, t₀,
    hval t₀ (le_max_left ε 1) (by linarith [le_max_right ε 1]),
    hval (t₀ + 1) (by linarith [le_max_left ε 1]) (by linarith [le_max_right ε 1]),
    hval (t₀ + 2) (by linarith [le_max_left ε 1]) (by linarith [le_max_right ε 1])⟩

/-- **Remark 6 (linear-norm outer growth precludes strong convexity)**: in positive dimension
`[NeZero d]`, if $V(x) = \frac{L}{2}\|x - \mu\|_2$ outside $\mathbf{B}_2(\mu, \varepsilon)$, then
$V$ cannot satisfy `IsStronglyConvexSmoothPotential M L' V` for any $M > 0$ and $L'$. -/
theorem not_isStronglyConvexSmoothPotential_of_eq_linear_norm [NeZero d]
    {M L L' ε : ℝ} {μ : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : 0 < M) (hV_out : ∀ x, x ∉ Metric.ball μ ε → V x = (L / 2) * ‖x - μ‖) :
    ¬ IsStronglyConvexSmoothPotential M L' V := by
  intro hV
  obtain ⟨x₀, x₁, x₂, e, he, h01, h21, _, _, t₀, hV₀, hV₁, hV₂⟩ :=
    exists_collinear_linear_norm_triple L ε μ hV_out
  have hlow0 := hV.lower_bound x₁ x₀
  have hlow2 := hV.lower_bound x₁ x₂
  rw [h01, norm_neg, he, one_pow, mul_one, inner_neg_right, hV₀, hV₁] at hlow0
  rw [h21, he, one_pow, mul_one, hV₂, hV₁] at hlow2
  linarith

/-- **Remark 6 (linear-norm outer growth precludes `StrongConvexOn`)**: in positive dimension
`[NeZero d]`, if $V(x) = \frac{L}{2}\|x - \mu\|_2$ outside $\mathbf{B}_2(\mu, \varepsilon)$, then
$V$ is not $M$-strongly convex on `Set.univ` for any $M > 0$. -/
theorem not_strongConvexOn_of_eq_linear_norm [NeZero d]
    {M L ε : ℝ} {μ : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : 0 < M) (hV_out : ∀ x, x ∉ Metric.ball μ ε → V x = (L / 2) * ‖x - μ‖) :
    ¬ StrongConvexOn Set.univ M V := by
  intro hconv
  obtain ⟨x₀, x₁, x₂, _, _, _, _, hmid, hnorm02, t₀, hV₀, hV₁, hV₂⟩ :=
    exists_collinear_linear_norm_triple L ε μ hV_out
  have hconv_mid := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x₂) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid, hV₀, hV₁, hV₂, hnorm02, smul_eq_mul, smul_eq_mul] at hconv_mid
  linarith

private lemma sndFDeriv_eq_inner_eucHessianMatrix {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hV2 : ContDiffAt ℝ 2 V μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ V) μ v v = ⟪v, (eucHessianMatrix V μ).toEuclideanLin v⟫ := by
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h; exact h
  have hquad : ⟪v, (eucHessianMatrix V μ).toEuclideanLin v⟫ =
      ∑ i : Fin d, ∑ j : Fin d, v i * (v j * eucHessianMatrix V μ i j) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : ((eucHessianMatrix V μ).toEuclideanLin v) i =
        ∑ j : Fin d, eucHessianMatrix V μ i j * v j := rfl
    rw [happly, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let B := fderiv ℝ (fderiv ℝ V) μ
  have hB1 : B v = ∑ i : Fin d, v i • B (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul B (v i) _
  have hB : B v v = ∑ i : Fin d, ∑ j : Fin d, v i * (v j *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [hB1, sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, ← Finset.mul_sum]; congr 1
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hquad, hB]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [eucHessianMatrix_apply, eucHessian_eq_fderiv_fderiv hV2 i j]

/-- **Remark 6 (strict quadratic gap under $\nabla^2 V(\mu) = M\mathbf{I}_d$)**: if $V$ is
$M$-strongly convex and $L$-smooth with $M < L$, $C^2$ at $\mu$, $V(\mu) = 0$, $\nabla V(\mu) = 0$,
and $\nabla^2 V(\mu) = M\mathbf{I}_d$, then $V(x) < \frac{L}{2}\|x - \mu\|_2^2$ strictly for
every $x \ne \mu$. -/
theorem lt_half_mul_norm_sub_sq_of_hessian_eq_M {M L : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ x : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hML : M < L) (hV2 : ContDiffAt ℝ 2 V μ)
    (hμ0 : V μ = 0) (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hhess : eucHessianMatrix V μ = M • (1 : Matrix (Fin d) (Fin d) ℝ)) (hx : x ≠ μ) :
    V x < (L / 2) * ‖x - μ‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := x - μ
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  let ψ : ℝ → ℝ := fun s ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2 - V (μ + s • v)
  let ψ' : ℝ → ℝ := fun s ↦ L * s * ‖v‖ ^ 2 - ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have hq : HasDerivAt (fun t : ℝ ↦ (L / 2) * t ^ 2 * ‖v‖ ^ 2) (L * s * ‖v‖ ^ 2) s :=
      ((((hasDerivAt_id s).fun_pow 2).const_mul (L / 2)).mul_const (‖v‖ ^ 2)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]; ring)
    have hline : HasDerivAt (fun t : ℝ ↦ μ + t • v) v s :=
      (((hasDerivAt_id s).smul_const v).const_add μ).congr_deriv (one_smul ℝ v)
    have hVline : HasDerivAt (fun t : ℝ ↦ V (μ + t • v))
        ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫ s := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hV.hasFDerivAt (μ + s • v)).comp_hasDerivAt s hline
    exact hq.fun_sub hVline
  have hψ'_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ ψ' s := fun s hs ↦ by
    have h1 := hV.upper_bound μ (μ + s • v)
    have h2 := hV.upper_bound (μ + s • v) μ
    rw [add_sub_cancel_left, hgrad, inner_zero_left, sub_zero] at h1
    rw [show μ - (μ + s • v) = -(s • v) by abel, inner_neg_right, inner_smul_right,
      norm_neg, sub_neg_eq_add] at h2
    rw [show ‖s • v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]] at h1 h2
    have hdiv : ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫ ≤ L * s * ‖v‖ ^ 2 :=
      le_of_mul_le_mul_left
        ((by linarith : s * ⟪ProbabilityTheory.eucGrad V (μ + s • v), v⟫ ≤
          L * (s ^ 2 * ‖v‖ ^ 2)).trans_eq
          (by ring : L * (s ^ 2 * ‖v‖ ^ 2) = s * (L * s * ‖v‖ ^ 2))) hs
    dsimp [ψ']; linarith
  have hsnd : fderiv ℝ (fderiv ℝ V) μ v v = M * ‖v‖ ^ 2 := by
    rw [sndFDeriv_eq_inner_eucHessianMatrix hV2 v, hhess, smul_one_toEuclideanLin,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hψ'_deriv0 : HasDerivAt ψ' ((L - M) * ‖v‖ ^ 2) 0 := by
    have hV1 := (hV2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hline0 : HasDerivAt (fun t : ℝ ↦ μ + t • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add μ).congr_deriv (one_smul ℝ v)
    have hcomp := (show HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) μ) (μ + (0 : ℝ) • v) from
      by rw [zero_smul, add_zero]; exact hV1.hasFDerivAt).comp_hasDerivAt 0 hline0
    have heval : HasDerivAt (fun t : ℝ ↦ ⟪ProbabilityTheory.eucGrad V (μ + t • v), v⟫)
        (M * ‖v‖ ^ 2) 0 := by
      rw [show (fun t : ℝ ↦ ⟪ProbabilityTheory.eucGrad V (μ + t • v), v⟫) =
        fun t : ℝ ↦ fderiv ℝ V (μ + t • v) v from funext fun t ↦ ProbabilityTheory.inner_eucGrad ..,
        ← hsnd]
      exact (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)).congr_deriv (by simp)
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul L).mul_const (‖v‖ ^ 2)).fun_sub heval).congr_deriv
      (by ring)
  have hψ'0 : ψ' 0 = 0 := by
    dsimp [ψ']; rw [zero_smul, add_zero, hgrad, inner_zero_left]; ring
  have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝 ((L - M) * ‖v‖ ^ 2) :=
    Ioi_mem_nhds (mul_pos (sub_pos.mpr hML) hv_sq_pos)
  obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mp
    (hψ'_deriv0.tendsto_slope_zero_right.eventually hIoi)
  have hψ_cont : Continuous ψ :=
    ((continuous_const.mul (continuous_pow 2)).mul continuous_const).sub
      (hV.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_mem.1
    hψ_cont.continuousOn (fun s _ ↦ hψ_deriv s)
  have hc₁_pos : 0 < ψ' c₁ := by
    have hs : 0 < c₁⁻¹ * ψ' c₁ := by
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, zero_add, hψ'0, sub_zero,
        smul_eq_mul] using ht₀_sub hc₁_mem
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc₁_mem.1)).mp hs
  have hψt₀_pos : 0 < ψ t₀ := by
    rw [show ψ 0 = 0 by simp [ψ, hμ0], sub_zero, sub_zero, eq_div_iff ht₀_mem.1.ne'] at hc₁_eq
    nlinarith [mul_pos hc₁_pos ht₀_mem.1]
  have hψ1_ge : ψ t₀ ≤ ψ 1 := by
    rcases ht₀_mem.2.eq_or_lt with rfl | ht₀_lt
    · exact le_rfl
    · obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_lt
        hψ_cont.continuousOn (fun s _ ↦ hψ_deriv s)
      rw [eq_div_iff (sub_pos.mpr ht₀_lt).ne'] at hc₂_eq
      nlinarith [mul_nonneg (hψ'_nonneg c₂ (lt_trans ht₀_mem.1 hc₂_mem.1))
        (sub_nonneg.mpr ht₀_lt.le)]
  have hψ1_eq : ψ 1 = (L / 2) * ‖x - μ‖ ^ 2 - V x := by simp [ψ, v]
  linarith

/-- **Remark 6 (impossibility of quadratic outer equality under $\nabla^2 V(\mu) = M\mathbf{I}_d$
and $M < L$)**: in positive dimension `[NeZero d]`, no $M$-strongly convex and $L$-smooth potential
with $M < L$, $V(\mu) = 0$, $\nabla V(\mu) = 0$, and $\nabla^2 V(\mu) = M\mathbf{I}_d$ can satisfy
$V(x) = \frac{L}{2}\|x - \mu\|_2^2$ outside $\mathbf{B}_2(\mu, \varepsilon)$. -/
theorem not_eq_half_mul_norm_sub_sq_outside_of_hessian_eq_M [NeZero d] {M L ε : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hML : M < L) (hV2 : ContDiffAt ℝ 2 V μ)
    (hμ0 : V μ = 0) (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hhess : eucHessianMatrix V μ = M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ¬ (∀ x, x ∉ Metric.ball μ ε → V x = (L / 2) * ‖x - μ‖ ^ 2) := by
  intro hout
  let t : ℝ := max ε 1
  let x : EuclideanSpace ℝ (Fin d) := μ + t • EuclideanSpace.single 0 1
  have hx_norm : ‖x - μ‖ = t := by
    dsimp [x]; rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith [le_max_right ε 1]), PiLp.norm_single, norm_one, mul_one]
  have hx_ne : x ≠ μ := fun h ↦ by
    rw [h, sub_self, norm_zero] at hx_norm; linarith [le_max_right ε 1]
  linarith [lt_half_mul_norm_sub_sq_of_hessian_eq_M hV hML hV2 hμ0 hgrad hhess hx_ne,
    hout x (by rw [Metric.mem_ball, dist_eq_norm, hx_norm, not_lt]; exact le_max_left ε 1)]

/-- **Remark 6 (sharpness improvement when $\nabla^2 V(\mu) = M\mathbf{I}_d$)**: if $V$ is
$M$-strongly convex and $L$-smooth, $C^2$ at $\mu$, $\nabla V(\mu) = 0$, and
$\nabla^2 V(\mu) = M\mathbf{I}_d$, then for $\Sigma = (\nabla^2 V(\mu))^{-1}$ and
$R \ge \sqrt{d / L}$, $\hat{\rho}(x) / \pi(x) \ge (M / L)^{d/2}[1 - \exp(-(L / 2)(R -
\sqrt{d / L})^2)]$ without the decaying factor $\exp(-(L - M) R^2 / 2)$. -/
theorem unimodal_gaussian_approximation_lower_bound_of_hessian_eq_M {M L R : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ x : EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyConvexSmoothPotential M L V) (hV2 : ContDiffAt ℝ 2 V μ)
    (hgrad : ProbabilityTheory.eucGrad V μ = 0)
    (hhess : eucHessianMatrix V μ = M • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hR : Real.sqrt ((d : ℝ) / L) ≤ R) (hx : x ∈ Metric.ball μ R) :
    (M / L) ^ ((d : ℝ) / 2) *
        (1 - Real.exp (-(L / 2) * (R - Real.sqrt ((d : ℝ) / L)) ^ 2)) ≤
      TauCeti.Probability.multivariateGaussianPDFReal μ (eucHessianMatrix V μ)⁻¹ x /
        gibbsDensity (Metric.ball μ R) V x := by
  have hM : 0 < M := hV.M_pos; have hL : 0 < L := hV.L_pos
  let S : Matrix (Fin d) (Fin d) ℝ := (eucHessianMatrix V μ)⁻¹
  have hS : IsBoundedPrecisionMatrix M L S := isBoundedPrecisionMatrix_inv_eucHessianMatrix hV hV2
  have hS_inv : S⁻¹ = M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp [S]; rw [hhess, show (M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      M⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) from Matrix.inv_eq_right_inv (by simp [hM.ne'])]
    exact Matrix.inv_eq_right_inv (by simp [hM.ne'])
  have hexp_ge : 1 ≤ Real.exp ((V x - V μ) - ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
    rw [← Real.exp_zero, Real.exp_le_exp, hS_inv, smul_one_toEuclideanLin, inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [(potential_sub_mode_quadratic_sandwich hV hgrad x).1]
  have hV_int : IntegrableOn (fun y ↦ Real.exp (-V y)) (Metric.ball μ R) volume :=
    ((Real.continuous_exp.comp hV.continuous.neg).continuousOn.integrableOn_compact
      (isCompact_closedBall μ R)).mono_set Metric.ball_subset_closedBall
  have htail_bound : (M / L) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d L R) ≤
      TauCeti.Probability.multivariateGaussianPDFReal μ S x /
        gibbsDensity (Metric.ball μ R) V x := by
    have hpref := unimodal_prefactor_le (R := R) hV hgrad hS
    have hpref_nn : 0 ≤ gibbsPartitionFunction (Metric.ball μ R) (fun y ↦ V y - V μ) /
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2)) :=
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hM.le hL.le) _)
        (sub_nonneg.mpr (scaledGaussianTailProb_le_one d L R))).trans hpref
    rw [unimodal_gaussian_ratio_sub_eq hx hV_int hS.posDef, ← mul_one ((M / L) ^ ((d : ℝ) / 2) * _)]
    exact mul_le_mul hpref hexp_ge zero_le_one hpref_nn
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (scaledGaussianTailProb_le_exp d hL hR) 1)
    (Real.rpow_nonneg (div_nonneg hM.le hL.le) _)).trans htail_bound

private def remark6PiecewiseScalar (t : ℝ) : ℝ :=
  if |t| ≤ (1 / 10 : ℝ) then (1 / 2 : ℝ) * t ^ 2
  else t ^ 2 - (1 / 10 : ℝ) * |t| + (1 / 10 : ℝ) ^ 2 / 2

private def remark6PiecewiseScalarDeriv (t : ℝ) : ℝ :=
  if t < -(1 / 10 : ℝ) then 2 * t + 1 / 10
  else if t ≤ (1 / 10 : ℝ) then t
  else 2 * t - 1 / 10

private lemma hasDerivAt_remark6PiecewiseScalar (t : ℝ) :
    HasDerivAt remark6PiecewiseScalar (remark6PiecewiseScalarDeriv t) t := by
  have hf0 (s : ℝ) : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) s s :=
    (((hasDerivAt_id s).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hf1 (s : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 - (1 / 10 : ℝ) * u + (1 / 10 : ℝ) ^ 2 / 2)
      (2 * s - 1 / 10) s :=
    ((((hasDerivAt_id s).fun_pow 2).fun_sub ((hasDerivAt_id s).const_mul (1 / 10 : ℝ))).add_const
      ((1 / 10 : ℝ) ^ 2 / 2)).congr_deriv (by simp)
  have hnonneg : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt remark6PiecewiseScalar (remark6PiecewiseScalarDeriv s) s := fun s hs ↦ by
    rcases lt_trichotomy s (1 / 10 : ℝ) with hlt | rfl | hgt
    · rw [show remark6PiecewiseScalarDeriv s = s by
        dsimp [remark6PiecewiseScalarDeriv]; split_ifs <;> linarith]
      exact (hf0 s).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo (-(1 / 10 : ℝ)) (1 / 10), Ioo_mem_nhds (by linarith) hlt, fun u hu ↦ by
          dsimp [remark6PiecewiseScalar]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨hu.1.le, hu.2.le⟩) h⟩)
    · rw [show remark6PiecewiseScalarDeriv (1 / 10) = 1 / 10 by
        norm_num [remark6PiecewiseScalarDeriv]]
      have hL : HasDerivWithinAt remark6PiecewiseScalar (1 / 10 : ℝ) (Iic (1 / 10)) (1 / 10) := by
        refine (hf0 (1 / 10)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Iic
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : -(1 / 10 : ℝ) <
          1 / 10)), self_mem_nhdsWithin] with u hu1 hu2
        dsimp [remark6PiecewiseScalar]
        exact ite_eq_left_iff.mpr fun h ↦
          absurd (abs_le.mpr ⟨(Set.mem_Ioi.mp hu1).le, Set.mem_Iic.mp hu2⟩) h
      have hR : HasDerivWithinAt remark6PiecewiseScalar (1 / 10 : ℝ) (Ici (1 / 10)) (1 / 10) := by
        refine ((hf1 (1 / 10)).hasDerivWithinAt.congr_deriv (by norm_num)).congr_of_mem
          (fun u hu ↦ ?_) Set.self_mem_Ici
        have hu' : (1 / 10 : ℝ) ≤ u := Set.mem_Ici.mp hu
        have habs : |u| = u := abs_of_nonneg (by linarith)
        dsimp [remark6PiecewiseScalar]; split_ifs with h
        · rw [show u = 1 / 10 by linarith [habs ▸ h]]; norm_num
        · rw [habs]
      exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (1 / 10 : ℝ)) ▸ hL.union hR)
    · rw [show remark6PiecewiseScalarDeriv s = 2 * s - 1 / 10 by
        dsimp [remark6PiecewiseScalarDeriv]; split_ifs <;> linarith]
      exact (hf1 s).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi (1 / 10 : ℝ), Ioi_mem_nhds hgt, fun u hu ↦ by
          have hu' : (1 / 10 : ℝ) < u := Set.mem_Ioi.mp hu
          have habs : |u| = u := abs_of_pos (by linarith)
          dsimp [remark6PiecewiseScalar]; split_ifs with h
          · linarith
          · rw [habs]⟩)
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht
  · have hdn : -remark6PiecewiseScalarDeriv (-t) = remark6PiecewiseScalarDeriv t := by
      dsimp [remark6PiecewiseScalarDeriv]; split_ifs <;> linarith
    exact (((hnonneg (-t) (by linarith)).comp t (hasDerivAt_neg t)).congr_deriv
      (by rw [mul_neg_one, hdn])).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp only [remark6PiecewiseScalar, abs_neg, neg_sq, Function.comp_apply])

private lemma remark6PiecewiseScalar_quad_bounds (x y : ℝ) :
    (1 / 2 : ℝ) * (y - x) ^ 2 ≤ remark6PiecewiseScalar y - remark6PiecewiseScalar x -
        remark6PiecewiseScalarDeriv x * (y - x) ∧
      remark6PiecewiseScalar y - remark6PiecewiseScalar x -
          remark6PiecewiseScalarDeriv x * (y - x) ≤ (2 / 2 : ℝ) * (y - x) ^ 2 := by
  have hval : ∀ t : ℝ,
      (t < -(1 / 10 : ℝ) ∧ remark6PiecewiseScalar t =
          t ^ 2 + (1 / 10 : ℝ) * t + (1 / 10 : ℝ) ^ 2 / 2 ∧
        remark6PiecewiseScalarDeriv t = 2 * t + 1 / 10) ∨
      (-(1 / 10 : ℝ) ≤ t ∧ t ≤ 1 / 10 ∧ remark6PiecewiseScalar t = (1 / 2 : ℝ) * t ^ 2 ∧
        remark6PiecewiseScalarDeriv t = t) ∨
      ((1 / 10 : ℝ) < t ∧ remark6PiecewiseScalar t =
          t ^ 2 - (1 / 10 : ℝ) * t + (1 / 10 : ℝ) ^ 2 / 2 ∧
        remark6PiecewiseScalarDeriv t = 2 * t - 1 / 10) := fun t ↦ by
    rcases lt_or_ge t (-(1 / 10 : ℝ)) with h1 | h1
    · have hnot : ¬ (|t| ≤ (1 / 10 : ℝ)) := by rw [abs_of_neg (by linarith)]; linarith
      refine Or.inl ⟨h1, ?_, by dsimp [remark6PiecewiseScalarDeriv]; split_ifs <;> linarith⟩
      dsimp [remark6PiecewiseScalar]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, abs_of_neg (by linarith)]; ring
    · rcases le_or_gt t (1 / 10 : ℝ) with h2 | h2
      · refine Or.inr (Or.inl ⟨h1, h2, ?_, ?_⟩)
        · dsimp [remark6PiecewiseScalar]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨h1, h2⟩) h
        · dsimp [remark6PiecewiseScalarDeriv]; split_ifs <;> linarith
      · have hnot : ¬ (|t| ≤ (1 / 10 : ℝ)) := by rw [abs_of_pos (by linarith)]; linarith
        refine Or.inr (Or.inr ⟨h2, ?_, ?_⟩)
        · dsimp [remark6PiecewiseScalar]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, abs_of_pos (by linarith)]
        · dsimp [remark6PiecewiseScalarDeriv]; split_ifs <;> linarith
  rcases hval x with ⟨hx, hvx, hdx⟩ | ⟨hx1, hx2, hvx, hdx⟩ | ⟨hx, hvx, hdx⟩ <;>
    rcases hval y with ⟨hy, hvy, _⟩ | ⟨hy1, hy2, hvy, _⟩ | ⟨hy, hvy, _⟩ <;>
    rw [hvy, hvx, hdx] <;> constructor <;> nlinarith [sq_nonneg (y - x)]

/-- **Remark 6 (strict sub-optimality when $M < L$)**: exhibits an explicit $C^{1,1}$
piecewise-quadratic potential $V : \mathbb{R}^1 \to \mathbb{R}$ ($v(t) = \frac{1}{2} t^2$ for
$|t| \le \frac{1}{10}$ and $t^2 - \frac{1}{10}|t| + \frac{1}{200}$ for $|t| > \frac{1}{10}$) with
$M = 1$, $L = 2$, $V \in C^2$ near $0$, $V(0) = 0$, $\nabla V(0) = 0$, and
$\nabla^2 V(0) = \mathbf{I}_1$, showing that for $R > \sqrt{1 / 2}$, $C(1, 1, 2, R)$ is strictly
smaller than the sharp $\nabla^2 V(0) = M\mathbf{I}_1$ bound, $C(1, 1, 2, 4) < 1 / 2$ while the
infimum ratio stays $\ge 1 / 2$ for all $R \ge 4$, and $C(1, 1, 2, R) \to 0$ as $R \to \infty$. -/
theorem counterexample_remark6_sharpness_M_lt_L :
    ∃ V : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsStronglyConvexSmoothPotential 1 2 V ∧
      ContDiffAt ℝ 2 V 0 ∧
      V 0 = 0 ∧
      ProbabilityTheory.eucGrad V 0 = 0 ∧
      eucHessianMatrix V 0 = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (∀ R : ℝ, Real.sqrt ((1 : ℝ) / 2) < R →
        unimodalApproximationLowerBound 1 1 2 R <
          (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) *
            (1 - Real.exp (-(2 / 2) * (R - Real.sqrt ((1 : ℝ) / 2)) ^ 2))) ∧
      unimodalApproximationLowerBound 1 1 2 4 < 1 / 2 ∧
      (∀ R : ℝ, 4 ≤ R →
        (1 / 2 : ℝ) ≤
          sInf ((fun x ↦
            TauCeti.Probability.multivariateGaussianPDFReal
              (0 : EuclideanSpace ℝ (Fin 1)) (eucHessianMatrix V 0)⁻¹ x /
            gibbsDensity (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) V x) ''
            Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)) ∧
      Tendsto (fun R : ℝ ↦ unimodalApproximationLowerBound 1 1 2 R) atTop (𝓝 0) := by
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ remark6PiecewiseScalar (x 0)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcoord : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = ⇑(innerSL ℝ e₀) := by
    ext z; dsimp only [e₀]
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt V (innerSL ℝ (remark6PiecewiseScalarDeriv (x 0) • e₀)) x := by
    have hcoord_fderiv :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (innerSL ℝ e₀) x := by
      rw [hcoord]; exact (innerSL ℝ e₀).hasFDerivAt
    have hcomp := (hasDerivAt_remark6PiecewiseScalar (x 0)).comp_hasFDerivAt x hcoord_fderiv
    rwa [show remark6PiecewiseScalarDeriv (x 0) • innerSL ℝ e₀ =
        innerSL ℝ (remark6PiecewiseScalarDeriv (x 0) • e₀) by
      ext w; rw [smul_apply, smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply,
        inner_smul_left, RCLike.conj_to_real]] at hcomp
  have heucGrad (x : EuclideanSpace ℝ (Fin 1)) :
      ProbabilityTheory.eucGrad V x = remark6PiecewiseScalarDeriv (x 0) • e₀ := by
    apply ext_inner_right ℝ; intro w
    rw [ProbabilityTheory.inner_eucGrad, (hfderiv x).fderiv, innerSL_apply_apply]
  have hV : IsStronglyConvexSmoothPotential 1 2 V := by
    rw [isStronglyConvexSmoothPotential_iff]
    refine ⟨zero_lt_one, by norm_num, fun x y ↦ ?_⟩
    rw [heucGrad]; dsimp only [V, e₀]
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.sub_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
    exact remark6PiecewiseScalar_quad_bounds (x 0) (y 0)
  have hV_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 10),
      V z = (1 / 2 : ℝ) * ‖z - 0‖ ^ 2 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hle := (Real.norm_eq_abs (z 0) ▸ PiLp.norm_apply_le z 0).trans hz.le
    dsimp only [V, remark6PiecewiseScalar]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      show ‖z - 0‖ ^ 2 = (z 0) ^ 2 by rw [sub_zero, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one]]
  have hV2 : ContDiffAt ℝ 2 V 0 :=
    (show ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2) 0 from by
      simp only [sub_zero]; exact (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
    ).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 (1 / 10), Metric.ball_mem_nhds 0 (by norm_num), hV_ball⟩)
  have hgrad0 : ProbabilityTheory.eucGrad V 0 = 0 := by
    rw [heucGrad]; norm_num [remark6PiecewiseScalarDeriv]
  have hhess0 : eucHessianMatrix V 0 = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2
    have hpart_eq : ProbabilityTheory.eucPartial 0 V =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 1))]
        ProbabilityTheory.eucPartial 0 Q := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 (1 / 10), Metric.ball_mem_nhds 0 (by norm_num), fun y hy ↦ by
        have hVy := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball 0 (1 / 10), Metric.isOpen_ball.mem_nhds hy, hV_ball⟩
        rw [ProbabilityTheory.eucPartial_apply, ProbabilityTheory.eucPartial_apply, hVy.fderiv_eq]⟩
    have hQ_part : ProbabilityTheory.eucPartial 0 Q = ⇑(innerSL ℝ e₀) := by
      ext y; rw [ProbabilityTheory.eucPartial_apply, ← ProbabilityTheory.inner_eucGrad,
        show Q = fun z ↦ ((1 : ℝ) / 2) * ‖z - 0‖ ^ 2 from rfl,
        eucGrad_half_mul_norm_sub_sq 1 0 y, one_smul, sub_zero, real_inner_comm,
        innerSL_apply_apply]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [eucHessianMatrix_apply, ProbabilityTheory.eucHessian_apply,
      ProbabilityTheory.eucPartial_apply, hpart_eq.fderiv_eq, hQ_part,
      (innerSL ℝ e₀).hasFDerivAt.fderiv, innerSL_apply_apply]
    dsimp only [e₀]
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_eq_same,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hlt_all : ∀ R : ℝ, Real.sqrt ((1 : ℝ) / 2) < R →
      unimodalApproximationLowerBound 1 1 2 R <
        (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) *
          (1 - Real.exp (-(2 / 2) * (R - Real.sqrt ((1 : ℝ) / 2)) ^ 2)) := fun R hR ↦ by
    rw [unimodalApproximationLowerBound_def, Nat.cast_one]
    have hexp1 : Real.exp (-(2 / 2) * (R - Real.sqrt ((1 : ℝ) / 2)) ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos (sub_pos.mpr hR)]
    have hexp2 : Real.exp (-((2 - 1 : ℝ) * R ^ 2) / 2) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg _) hR)]
    exact (mul_lt_mul_of_pos_left hexp2
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hexp1))).trans_eq (mul_one _)
  have hlt4 : unimodalApproximationLowerBound 1 1 2 4 < 1 / 2 := by
    rw [unimodalApproximationLowerBound_def, Nat.cast_one]
    have h12 : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) *
        (1 - Real.exp (-(2 / 2 : ℝ) * (4 - Real.sqrt ((1 : ℝ) / 2)) ^ 2)) ≤ 1 := by
      refine ((mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _))
        (Real.rpow_nonneg (by norm_num) _)).trans_eq (mul_one _)).trans ?_
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : Real.exp (-((2 - 1 : ℝ) * 4 ^ 2) / 2) ≤ 1 / 9 := by
      rw [show -((2 - 1 : ℝ) * 4 ^ 2) / 2 = -(8 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp (8 : ℝ)])
    linarith [mul_le_mul_of_nonneg_right h12 (Real.exp_nonneg (-((2 - 1 : ℝ) * 4 ^ 2) / 2))]
  have hge4 : ∀ R : ℝ, 4 ≤ R →
      (1 / 2 : ℝ) ≤ sInf ((fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal
          (0 : EuclideanSpace ℝ (Fin 1)) (eucHessianMatrix V 0)⁻¹ x /
        gibbsDensity (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) V x) ''
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) := fun R hR ↦ by
    have hsqrt_lt : Real.sqrt ((1 : ℝ) / 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hR_ge : Real.sqrt (((1 : ℕ) : ℝ) / 2) ≤ R := by rw [Nat.cast_one]; linarith
    refine le_csInf (Set.Nonempty.image _ ⟨0, Metric.mem_ball_self (by linarith)⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hlow := unimodal_gaussian_approximation_lower_bound_of_hessian_eq_M
      hV hV2 hgrad0 hhess0 hR_ge hx
    rw [Nat.cast_one] at hlow
    have hrpow_ge : (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
      exact (le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr
        ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ ((2 / 3 : ℝ)⁻¹) ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2 / 3 : ℝ)⁻¹)))
    have htail_ge : (9 / 10 : ℝ) ≤
        1 - Real.exp (-(2 / 2 : ℝ) * (R - Real.sqrt ((1 : ℝ) / 2)) ^ 2) := by
      have hle9 : -(2 / 2 : ℝ) * (R - Real.sqrt ((1 : ℝ) / 2)) ^ 2 ≤ -9 := by nlinarith
      have hexp_le : Real.exp (-(2 / 2 : ℝ) * (R - Real.sqrt ((1 : ℝ) / 2)) ^ 2) ≤ 1 / 10 :=
        (Real.exp_le_exp.mpr hle9).trans (by
          rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
            (by linarith [Real.add_one_le_exp (9 : ℝ)]))
      linarith
    exact ((by norm_num : (1 / 2 : ℝ) ≤ (2 / 3) * (9 / 10)).trans
      (mul_le_mul hrpow_ge htail_ge (by norm_num) (by positivity))).trans hlow
  exact ⟨V, hV, hV2, by simp [V, remark6PiecewiseScalar], hgrad0, hhess0, hlt_all, hlt4, hge4,
    tendsto_unimodalApproximationLowerBound_atTop_zero 1 zero_lt_one one_lt_two⟩

end UnimodalApproximation

/-! ### 2. Multimodal Gaussian Mixture Approximation Lower Bound (Theorem 2) and Witness -/

section MultimodalApproximation

/-- Multimodal target probability density $\pi(x) = \sum_{i=1}^m w_i \pi_i(x)$, where each mode
component $\pi_i(x) = \mathbf{1}_{\mathbf{B}_2(\mu_i, R)}(x) \exp(-V_i(x)) / Z_i$ is a normalized
Gibbs density supported on $\mathbf{B}_2(\mu_i, R)$. -/
def multimodalTargetDensity {m : ℕ} (R : ℝ) (w : Fin m → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, w i * gibbsDensity (Metric.ball (μ i) R) (V i) x

/-- Pointwise evaluation of `multimodalTargetDensity`. -/
@[simp, grind =]
theorem multimodalTargetDensity_apply {m : ℕ} (R : ℝ) (w : Fin m → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multimodalTargetDensity R w μ V x =
      ∑ i : Fin m, w i * gibbsDensity (Metric.ball (μ i) R) (V i) x := by rfl

/-- Nonnegativity of `multimodalTargetDensity` when all mixture weights $w_i$ are nonnegative. -/
theorem multimodalTargetDensity_nonneg {m : ℕ} {R : ℝ} {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ multimodalTargetDensity R w μ V x :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (gibbsDensity_nonneg (Metric.ball (μ i) R) (V i) x)

/-- Union of mode balls $\Omega = \bigcup_{i=1}^m \mathbf{B}_2(\mu_i, R)$ supporting the
multimodal target density $\pi$. -/
def multimodalSupport {m : ℕ} (R : ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin m, Metric.ball (μ i) R

/-- Definitional unfolding of `multimodalSupport`. -/
theorem multimodalSupport_def {m : ℕ} (R : ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d)) :
    multimodalSupport R μ = ⋃ i : Fin m, Metric.ball (μ i) R := by rfl

/-- Membership characterization for `multimodalSupport`. -/
@[simp, grind =]
theorem mem_multimodalSupport_iff {m : ℕ} (R : ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ multimodalSupport R μ ↔ ∃ i : Fin m, x ∈ Metric.ball (μ i) R := Set.mem_iUnion

/-- Outside `multimodalSupport R μ`, the multimodal target density vanishes. -/
theorem multimodalTargetDensity_eq_zero_of_notMem {m : ℕ} {R : ℝ} {w : Fin m → ℝ}
    {μ : Fin m → EuclideanSpace ℝ (Fin d)} {V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ multimodalSupport R μ) :
    multimodalTargetDensity R w μ V x = 0 := by
  rw [multimodalTargetDensity_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [gibbsDensity_of_notMem fun hi ↦ hx ((mem_multimodalSupport_iff R μ x).mpr ⟨i, hi⟩),
      mul_zero]

/-- On `multimodalSupport R μ`, the multimodal target density is strictly positive whenever all
weights $w_i$ and partition functions $Z_i$ are strictly positive. -/
theorem multimodalTargetDensity_pos_of_mem {m : ℕ} {R : ℝ} {w : Fin m → ℝ}
    {μ : Fin m → EuclideanSpace ℝ (Fin d)} {V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : ∀ i : Fin m, 0 < w i)
    (hZ : ∀ i : Fin m, 0 < gibbsPartitionFunction (Metric.ball (μ i) R) (V i))
    (hx : x ∈ multimodalSupport R μ) : 0 < multimodalTargetDensity R w μ V x := by
  obtain ⟨i₀, hi₀⟩ := (mem_multimodalSupport_iff R μ x).mp hx
  rw [multimodalTargetDensity_apply]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le
    (gibbsDensity_nonneg (Metric.ball (μ i) R) (V i) x))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (gibbsDensity_pos_of_mem hi₀ (hZ i₀))⟩

/-- Finite sum-ratio lower bound from termwise linear inequalities: if $\sum_{i \in s} b_i > 0$ and
$c \cdot b_i \le a_i$ for all $i \in s$, then $c \le (\sum_{i \in s} a_i) / (\sum_{i \in s} b_i)$.
-/
theorem le_sum_div_sum_of_le_mul {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {c : ℝ}
    (hb_pos : 0 < ∑ i ∈ s, b i) (hcb : ∀ i ∈ s, c * b i ≤ a i) :
    c ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) := by
  rw [le_div_iff₀ hb_pos, Finset.mul_sum]; exact Finset.sum_le_sum hcb

/-- Finite sum-ratio lower bound by the minimum component ratio (Eq. (25)): for any nonempty
finite set $s$ with $b_i > 0$ for all $i \in s$,
$\min_{i \in s} (a_i / b_i) \le (\sum_{i \in s} a_i) / (\sum_{i \in s} b_i)$. -/
theorem sum_div_sum_ge_inf_ratio {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℝ} (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) :=
  le_sum_div_sum_of_le_mul s (Finset.sum_pos hb hs) fun i hi ↦
    (le_div_iff₀ (hb i hi)).mp (Finset.inf'_le (fun j ↦ a j / b j) hi)

/-- Well-separated mode evaluation and Laplace weight formula (without assuming $V_i(\mu_i) = 0$):
if $\mu_i \notin \mathbf{B}_2(\mu_k, R)$ for all $k \ne i$ and $R > 0$, letting
$Z_j^{\mathrm{sub}} = \int_{\mathbf{B}_2(\mu_j, R)} \exp(-(V_j(y) - V_j(\mu_j)))\,dy$, we have
$\pi(\mu_i) = w_i / Z_i^{\mathrm{sub}}$ and
$\widehat{w}_i = (w_i |\Sigma_i|^{1/2} / Z_i^{\mathrm{sub}}) /
\sum_{j=1}^m (w_j |\Sigma_j|^{1/2} / Z_j^{\mathrm{sub}})$. -/
theorem modeWeight_multimodal_of_wellSeparated {m : ℕ} {R : ℝ} (hR : 0 < R)
    (w : Fin m → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hsep : ∀ i k : Fin m, k ≠ i → μ i ∉ Metric.ball (μ k) R) (i : Fin m) :
    multimodalTargetDensity R w μ V (μ i) =
        w i / gibbsPartitionFunction (Metric.ball (μ i) R) (fun y ↦ V i y - V i (μ i)) ∧
      modeRawWeight (multimodalTargetDensity R w μ V) (μ i) (S i) =
        w i * Real.sqrt (S i).det /
          gibbsPartitionFunction (Metric.ball (μ i) R) (fun y ↦ V i y - V i (μ i)) ∧
      modeWeight (multimodalTargetDensity R w μ V) μ S i =
        (w i * Real.sqrt (S i).det /
          gibbsPartitionFunction (Metric.ball (μ i) R) (fun y ↦ V i y - V i (μ i))) /
          ∑ j : Fin m,
            (w j * Real.sqrt (S j).det /
              gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j))) := by
  have hπ (j : Fin m) : multimodalTargetDensity R w μ V (μ j) =
      w j / gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) := by
    rw [multimodalTargetDensity_apply, Finset.sum_eq_single j]
    · rw [← gibbsDensity_sub_const (Metric.ball (μ j) R) (V j) (V j (μ j)),
        gibbsDensity_of_mem (Metric.mem_ball_self hR), sub_self, neg_zero, Real.exp_zero,
        mul_one_div]
    · intro k _ hkj; rw [gibbsDensity_of_notMem (hsep j k hkj), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hraw (j : Fin m) : modeRawWeight (multimodalTargetDensity R w μ V) (μ j) (S j) =
      w j * Real.sqrt (S j).det /
        gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) := by
    rw [modeRawWeight_apply, hπ j, div_mul_eq_mul_div]
  refine ⟨hπ i, hraw i, ?_⟩
  rw [modeWeight_apply, hraw i]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hraw j

/-- Upper bound on the scaled mode-weight denominator
$(2\pi)^{d/2} \sum_{j=1}^m w_j |\Sigma_j|^{1/2} (Z_j^{\mathrm{sub}})^{-1}$: under simplex weights
$w_j \ge 0$, $\sum_{j=1}^m w_j = 1$, $M_j$-strong convexity and $L_j$-smoothness of $V_j$ with
critical point $\mu_j$, `IsBoundedPrecisionMatrix (M j) (L j) (S j)`, and $\sqrt{d / L_j} < R$,
$(2\pi)^{d/2} \sum_{j=1}^m w_j |\Sigma_j|^{1/2} / Z_j^{\mathrm{sub}}
\le (\min_{j \in [m]} (M_j / L_j)^{d/2} [1 - \Phi(R; L_j)])^{-1}$. -/
theorem multimodal_modeRawWeight_sum_le {m : ℕ}
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) {R : ℝ}
    {w M L : Fin m → ℝ} {μ : Fin m → EuclideanSpace ℝ (Fin d)}
    {V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hw_nonneg : ∀ j : Fin m, 0 ≤ w j) (hw_sum : ∑ j : Fin m, w j = 1)
    (hV : ∀ j : Fin m, IsStronglyConvexSmoothPotential (M j) (L j) (V j))
    (hgrad : ∀ j : Fin m, ProbabilityTheory.eucGrad (V j) (μ j) = 0)
    (hS : ∀ j : Fin m, IsBoundedPrecisionMatrix (M j) (L j) (S j))
    (hR : ∀ j : Fin m, Real.sqrt ((d : ℝ) / L j) < R) :
    (2 * Real.pi) ^ ((d : ℝ) / 2) * ∑ j : Fin m,
        (w j * Real.sqrt (S j).det /
          gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j))) ≤
      (Finset.univ.inf' hm fun j ↦
        (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R))⁻¹ := by
  let c₁ : ℝ := Finset.univ.inf' hm fun j ↦
    (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R)
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff hm).mpr fun j _ ↦ mul_pos
    (Real.rpow_pos_of_pos (div_pos (hV j).M_pos (hV j).L_pos) _)
    (one_sub_scaledGaussianTailProb_pos d (hV j).L_pos (hR j))
  have hterm (j : Fin m) : (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (S j).det /
      gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) ≤ c₁⁻¹ := by
    have hMj := (hV j).M_pos; have hLj := (hV j).L_pos
    have hZj_pos :
        0 < gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) := by
      rw [gibbsPartitionFunction_sub_const]
      exact mul_pos (Real.exp_pos _)
        (gibbsPartitionFunction_ball_pos_of_lt_radius (hV j) (hgrad j) (hR j))
    have hsqrt_le : Real.sqrt (S j).det ≤ ((M j) ^ ((d : ℝ) / 2))⁻¹ := by
      have h := (sqrt_det_le_rpow_neg_half (hS j)).1
      rwa [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hMj.le] at h
    have h1 : c₁ ≤ ((M j) ^ ((d : ℝ) / 2) / (L j) ^ ((d : ℝ) / 2)) *
        (1 - scaledGaussianTailProb d (L j) R) := by
      rw [← Real.div_rpow hMj.le hLj.le]; exact Finset.inf'_le _ (Finset.mem_univ j)
    have h2 : c₁ * Real.sqrt (S j).det ≤
        (1 - scaledGaussianTailProb d (L j) R) / (L j) ^ ((d : ℝ) / 2) := by
      have hmul := mul_le_mul h1 hsqrt_le (Real.sqrt_pos.mpr (hS j).det_pos).le
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hMj.le _) (Real.rpow_nonneg hLj.le _))
          (one_sub_scaledGaussianTailProb_pos d hLj (hR j)).le)
      rwa [show (((M j) ^ ((d : ℝ) / 2) / (L j) ^ ((d : ℝ) / 2)) *
          (1 - scaledGaussianTailProb d (L j) R)) * ((M j) ^ ((d : ℝ) / 2))⁻¹ =
          ((M j) ^ ((d : ℝ) / 2) * ((M j) ^ ((d : ℝ) / 2))⁻¹) *
            ((1 - scaledGaussianTailProb d (L j) R) / (L j) ^ ((d : ℝ) / 2)) by ring,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hMj _).ne', one_mul] at hmul
    have hlow : c₁ * ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (S j).det) ≤
        gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) :=
      (le_of_eq (by ring : c₁ * ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (S j).det) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * (c₁ * Real.sqrt (S j).det))).trans
        ((mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (by positivity) _).le).trans
          ((le_of_eq (by ring : (2 * Real.pi) ^ ((d : ℝ) / 2) *
            ((1 - scaledGaussianTailProb d (L j) R) / (L j) ^ ((d : ℝ) / 2)) =
            ((2 * Real.pi) ^ ((d : ℝ) / 2) / (L j) ^ ((d : ℝ) / 2)) *
              (1 - scaledGaussianTailProb d (L j) R))).trans
            (gibbsPartitionFunction_sub_ball_ge_mul_one_sub_tail (R := R) (hV j) (hgrad j))))
    rw [div_le_iff₀ hZj_pos]
    have hfin := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc₁_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₁_pos.ne', one_mul] at hfin
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hw_sum, one_mul])
  rw [show (2 * Real.pi) ^ ((d : ℝ) / 2) * (w j * Real.sqrt (S j).det /
      gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j))) =
      w j * ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (S j).det /
        gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j))) by ring]
  exact mul_le_mul_of_nonneg_left (hterm j) (hw_nonneg j)

/-- Component ratio lower bound for the $i$-th Gaussian mixture component on
$\mathbf{B}_2(\mu_i, R)$ (without assuming $V_i(\mu_i) = 0$): under well-separated modes, for every
$x \in \mathbf{B}_2(\mu_i, R)$,
$\widehat{w}_i \mathcal{N}(x; \mu_i, \Sigma_i) / (w_i \pi_i(x))
\ge (\min_{j \in [m]} (M_j / L_j)^{d/2} [1 - \Phi(R; L_j)])
\cdot \exp(-(L_i - M_i) R^2 / 2)$. -/
theorem multimodal_component_ratio_lower_bound {m : ℕ}
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) {R : ℝ}
    {w M L : Fin m → ℝ} {μ : Fin m → EuclideanSpace ℝ (Fin d)}
    {V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hw_pos : ∀ j : Fin m, 0 < w j) (hw_sum : ∑ j : Fin m, w j = 1)
    (hsep : ∀ i k : Fin m, k ≠ i → μ i ∉ Metric.ball (μ k) R)
    (hV : ∀ j : Fin m, IsStronglyConvexSmoothPotential (M j) (L j) (V j))
    (hgrad : ∀ j : Fin m, ProbabilityTheory.eucGrad (V j) (μ j) = 0)
    (hS : ∀ j : Fin m, IsBoundedPrecisionMatrix (M j) (L j) (S j))
    (hR : ∀ j : Fin m, Real.sqrt ((d : ℝ) / L j) < R)
    (i : Fin m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (μ i) R) :
    (Finset.univ.inf' hm fun j ↦
        (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R)) *
      Real.exp (-((L i - M i) * R ^ 2) / 2) ≤
      (modeWeight (multimodalTargetDensity R w μ V) μ S i *
        TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) /
      (w i * gibbsDensity (Metric.ball (μ i) R) (V i) x) := by
  have hR_pos : 0 < R := pos_of_mem_ball hx
  have hZ_sub_pos (j : Fin m) :
      0 < gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) := by
    rw [gibbsPartitionFunction_sub_const]
    exact mul_pos (Real.exp_pos _)
      (gibbsPartitionFunction_ball_pos_of_lt_radius (hV j) (hgrad j) (hR j))
  have hπ_eq (j : Fin m) : multimodalTargetDensity R w μ V (μ j) =
      w j / gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j)) :=
    (modeWeight_multimodal_of_wellSeparated hR_pos w μ V S hsep j).1
  have hπi_pos : 0 < multimodalTargetDensity R w μ V (μ i) := by
    rw [hπ_eq i]; exact div_pos (hw_pos i) (hZ_sub_pos i)
  have hsum_raw : ∑ j : Fin m, modeRawWeight (multimodalTargetDensity R w μ V) (μ j) (S j) =
      ∑ j : Fin m, (w j * Real.sqrt (S j).det /
        gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j))) :=
    Finset.sum_congr rfl fun j _ ↦
      (modeWeight_multimodal_of_wellSeparated hR_pos w μ V S hsep j).2.1
  have hsum_raw_pos :
      0 < ∑ j : Fin m, modeRawWeight (multimodalTargetDensity R w μ V) (μ j) (S j) :=
    Finset.sum_pos (fun j _ ↦
      modeRawWeight_pos (hπ_eq j ▸ div_pos (hw_pos j) (hZ_sub_pos j)) (hS j).det_pos) hm
  have hratio : (modeWeight (multimodalTargetDensity R w μ V) μ S i *
        TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) /
      (w i * gibbsDensity (Metric.ball (μ i) R) (V i) x) =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) *
        ∑ j : Fin m, modeRawWeight (multimodalTargetDensity R w μ V) (μ j) (S j))⁻¹ *
        Real.exp ((V i x - V i (μ i)) - ⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) := by
    have hden : w i * gibbsDensity (Metric.ball (μ i) R) (V i) x =
        multimodalTargetDensity R w μ V (μ i) * Real.exp (-(V i x - V i (μ i))) := by
      rw [← gibbsDensity_sub_const (Metric.ball (μ i) R) (V i) (V i (μ i)),
        gibbsDensity_of_mem hx, hπ_eq i]; ring
    have hexp_div : Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) /
        Real.exp (-(V i x - V i (μ i))) =
        Real.exp ((V i x - V i (μ i)) - ⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [modeWeight_mul_multivariateGaussianPDFReal_eq
        (multimodalTargetDensity R w μ V) μ S i x (hS i).det_pos, hden,
      show (multimodalTargetDensity R w μ V (μ i) / ((2 * Real.pi) ^ ((d : ℝ) / 2) *
          ∑ k : Fin m, modeRawWeight (multimodalTargetDensity R w μ V) (μ k) (S k)) *
          Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2)) /
        (multimodalTargetDensity R w μ V (μ i) * Real.exp (-(V i x - V i (μ i)))) =
        (multimodalTargetDensity R w μ V (μ i) / multimodalTargetDensity R w μ V (μ i)) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) *
          ∑ k : Fin m, modeRawWeight (multimodalTargetDensity R w μ V) (μ k) (S k))⁻¹ *
        (Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) /
          Real.exp (-(V i x - V i (μ i)))) by ring, div_self hπi_pos.ne', one_mul, hexp_div]
  rw [hratio, hsum_raw]
  have hc₁_pos : 0 < Finset.univ.inf' hm fun j ↦
      (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R) :=
    (Finset.lt_inf'_iff hm).mpr fun j _ ↦ mul_pos
      (Real.rpow_pos_of_pos (div_pos (hV j).M_pos (hV j).L_pos) _)
      (one_sub_scaledGaussianTailProb_pos d (hV j).L_pos (hR j))
  have hden_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) * ∑ j : Fin m,
      (w j * Real.sqrt (S j).det /
        gibbsPartitionFunction (Metric.ball (μ j) R) (fun y ↦ V j y - V j (μ j))) := by
    rw [← hsum_raw]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hsum_raw_pos
  exact mul_le_mul
    ((le_inv_comm₀ hc₁_pos hden_pos).mpr
      (multimodal_modeRawWeight_sum_le hm (fun j ↦ (hw_pos j).le) hw_sum hV hgrad hS hR))
    (Real.exp_le_exp.mpr (potential_sub_mode_sub_mahalanobis_ge (hV i) (hgrad i) (hS i)
      (by rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx.le)))
    (Real.exp_nonneg _) (inv_nonneg.mpr hden_pos.le)

/-- **Multimodal Gaussian mixture approximation lower bound (Theorem 2)**: for a multimodal target
density $\pi(x) = \sum_{i=1}^m w_i \pi_i(x)$ with well-separated modes $\mu_i$, $M_i$-strongly
convex and $L_i$-smooth potentials $V_i$ ($\nabla V_i(\mu_i) = 0$), local covariances $\Sigma_i$
satisfying `IsBoundedPrecisionMatrix (M i) (L i) (S i)`, and $\sqrt{d / L_j} < R$, the Gaussian
mixture proposal $\hat{\rho}(x) = \mathrm{gaussianMixtureProposal}(\mathrm{canonicalModeInfo}\,\pi\,
\mu\,\Sigma)(x)$ satisfies for every $x \in \Omega = \bigcup_{i=1}^m \mathbf{B}_2(\mu_i, R)$
(and for the infimum over $\Omega$):
$\hat{\rho}(x) / \pi(x) \ge (\min_{j \in [m]} (M_j / L_j)^{d/2} [1 - \Phi(R; L_j)])
\cdot \min_{i \in [m]} \exp(-(L_i - M_i) R^2 / 2)$. -/
theorem multimodal_gaussian_approximation_lower_bound {m : ℕ}
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) {R : ℝ}
    {w M L : Fin m → ℝ} {μ : Fin m → EuclideanSpace ℝ (Fin d)}
    {V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hw_pos : ∀ j : Fin m, 0 < w j) (hw_sum : ∑ j : Fin m, w j = 1)
    (hsep : ∀ i k : Fin m, k ≠ i → μ i ∉ Metric.ball (μ k) R)
    (hV : ∀ j : Fin m, IsStronglyConvexSmoothPotential (M j) (L j) (V j))
    (hgrad : ∀ j : Fin m, ProbabilityTheory.eucGrad (V j) (μ j) = 0)
    (hS : ∀ j : Fin m, IsBoundedPrecisionMatrix (M j) (L j) (S j))
    (hR : ∀ j : Fin m, Real.sqrt ((d : ℝ) / L j) < R) :
    (∀ x ∈ multimodalSupport R μ,
      (Finset.univ.inf' hm fun j ↦
          (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R)) *
        (Finset.univ.inf' hm fun i ↦ Real.exp (-((L i - M i) * R ^ 2) / 2)) ≤
        gaussianMixtureProposal
          (canonicalModeInfo (multimodalTargetDensity R w μ V) μ S) x /
        multimodalTargetDensity R w μ V x) ∧
    (Finset.univ.inf' hm fun j ↦
        (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R)) *
      (Finset.univ.inf' hm fun i ↦ Real.exp (-((L i - M i) * R ^ 2) / 2)) ≤
      sInf ((fun x ↦ gaussianMixtureProposal
        (canonicalModeInfo (multimodalTargetDensity R w μ V) μ S) x /
        multimodalTargetDensity R w μ V x) '' multimodalSupport R μ) := by
  let c₁ : ℝ := Finset.univ.inf' hm fun j ↦
    (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R)
  let c₂ : ℝ := Finset.univ.inf' hm fun i ↦ Real.exp (-((L i - M i) * R ^ 2) / 2)
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff hm).mpr fun j _ ↦ mul_pos
    (Real.rpow_pos_of_pos (div_pos (hV j).M_pos (hV j).L_pos) _)
    (one_sub_scaledGaussianTailProb_pos d (hV j).L_pos (hR j))
  have hZ_pos (j : Fin m) : 0 < gibbsPartitionFunction (Metric.ball (μ j) R) (V j) :=
    gibbsPartitionFunction_ball_pos_of_lt_radius (hV j) (hgrad j) (hR j)
  have hpt : ∀ x ∈ multimodalSupport R μ, c₁ * c₂ ≤ gaussianMixtureProposal
      (canonicalModeInfo (multimodalTargetDensity R w μ V) μ S) x /
      multimodalTargetDensity R w μ V x := fun x hx ↦ by
    obtain ⟨j₀, hj₀⟩ := (mem_multimodalSupport_iff R μ x).mp hx
    have hπ_mode_pos (j : Fin m) : 0 < multimodalTargetDensity R w μ V (μ j) := by
      rw [(modeWeight_multimodal_of_wellSeparated (pos_of_mem_ball hj₀) w μ V S hsep j).1,
        gibbsPartitionFunction_sub_const]
      exact div_pos (hw_pos j) (mul_pos (Real.exp_pos _) (hZ_pos j))
    rw [gaussianMixtureProposal_canonicalModeInfo_apply, multimodalTargetDensity_apply]
    refine le_sum_div_sum_of_le_mul Finset.univ
      (multimodalTargetDensity_pos_of_mem hw_pos hZ_pos hx) fun i _ ↦ ?_
    by_cases hxi : x ∈ Metric.ball (μ i) R
    · have hbi_pos := mul_pos (hw_pos i) (gibbsDensity_pos_of_mem hxi (hZ_pos i))
      have hc := multimodal_component_ratio_lower_bound hm hw_pos hw_sum hsep hV hgrad hS hR i hxi
      exact (le_div_iff₀ hbi_pos).mp
        ((mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hc₁_pos.le).trans hc)
    · rw [gibbsDensity_of_notMem hxi, mul_zero, mul_zero]
      exact mul_nonneg (modeWeight_nonneg (fun k ↦ (hπ_mode_pos k).le) S i)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ i) (S i) x)
  obtain ⟨j₀, _⟩ := hm
  have hsupp_ne : (multimodalSupport R μ).Nonempty := ⟨μ j₀,
    (mem_multimodalSupport_iff R μ (μ j₀)).mpr
      ⟨j₀, Metric.mem_ball_self (lt_of_le_of_lt (Real.sqrt_nonneg _) (hR j₀))⟩⟩
  exact ⟨hpt, le_csInf (hsupp_ne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hpt x hx⟩

/-- **Explicit exponential multimodal Gaussian mixture approximation lower bound (Eq. (26))**:
combining `multimodal_gaussian_approximation_lower_bound` with
$\Phi(R; L_j) \le \exp(-L_j (R - \sqrt{d / L_j})^2 / 2)$ yields
$\inf_{x \in \Omega} (\hat{\rho}(x) / \pi(x)) \ge
(\min_{j \in [m]} (M_j / L_j)^{d/2} [1 - \exp(-(L_j / 2)(R - \sqrt{d / L_j})^2)])
\cdot \min_{i \in [m]} \exp(-(L_i - M_i) R^2 / 2) > 0$. -/
theorem multimodal_gaussian_approximation_exp_lower_bound {m : ℕ}
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) {R : ℝ}
    {w M L : Fin m → ℝ} {μ : Fin m → EuclideanSpace ℝ (Fin d)}
    {V : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hw_pos : ∀ j : Fin m, 0 < w j) (hw_sum : ∑ j : Fin m, w j = 1)
    (hsep : ∀ i k : Fin m, k ≠ i → μ i ∉ Metric.ball (μ k) R)
    (hV : ∀ j : Fin m, IsStronglyConvexSmoothPotential (M j) (L j) (V j))
    (hgrad : ∀ j : Fin m, ProbabilityTheory.eucGrad (V j) (μ j) = 0)
    (hS : ∀ j : Fin m, IsBoundedPrecisionMatrix (M j) (L j) (S j))
    (hR : ∀ j : Fin m, Real.sqrt ((d : ℝ) / L j) < R) :
    (Finset.univ.inf' hm fun j ↦
        (M j / L j) ^ ((d : ℝ) / 2) *
          (1 - Real.exp (-(L j / 2) * (R - Real.sqrt ((d : ℝ) / L j)) ^ 2))) *
      (Finset.univ.inf' hm fun i ↦ Real.exp (-((L i - M i) * R ^ 2) / 2)) ≤
      sInf ((fun x ↦ gaussianMixtureProposal
        (canonicalModeInfo (multimodalTargetDensity R w μ V) μ S) x /
        multimodalTargetDensity R w μ V x) '' multimodalSupport R μ) := by
  have hinf_le : (Finset.univ.inf' hm fun j ↦ (M j / L j) ^ ((d : ℝ) / 2) *
        (1 - Real.exp (-(L j / 2) * (R - Real.sqrt ((d : ℝ) / L j)) ^ 2))) ≤
      (Finset.univ.inf' hm fun j ↦
        (M j / L j) ^ ((d : ℝ) / 2) * (1 - scaledGaussianTailProb d (L j) R)) :=
    (Finset.le_inf'_iff hm _).mpr fun j _ ↦ (Finset.inf'_le _ (Finset.mem_univ j)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (scaledGaussianTailProb_le_exp d (hV j).L_pos (hR j).le) 1)
        (Real.rpow_nonneg (div_nonneg (hV j).M_pos.le (hV j).L_pos.le) _))
  exact (mul_le_mul_of_nonneg_right hinf_le
    ((Finset.le_inf'_iff hm _).mpr fun _ _ ↦ Real.exp_nonneg _)).trans
    (multimodal_gaussian_approximation_lower_bound hm hw_pos hw_sum hsep hV hgrad hS hR).2

/-- Concrete non-degenerate 2-mode intended-domain witness on `EuclideanSpace ℝ (Fin 2)` ($d = 2$,
$m = 2$): exhibits separated mode centers $\mu_1 = (0, 0)$ and $\mu_2 = (10, 0)$ with radius
$R = 3 > \sqrt{2}$, equal mixture weights $w_1 = w_2 = 1/2$, quadratic potentials
$V_i(x) = \frac{1}{2}\|x - \mu_i\|_2^2$ ($M_i = L_i = 1$), and covariances $\Sigma_i = \mathbf{I}_2$
satisfying all hypotheses of `multimodal_gaussian_approximation_lower_bound` simultaneously with a
strictly positive uniform density-ratio lower bound $c > 0$. -/
theorem exists_multimodal_gaussian_approximation_witness :
    ∃ (R : ℝ) (w M L : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
      (∀ j : Fin 2, 0 < w j) ∧ (∑ j : Fin 2, w j = 1) ∧
      (∀ i k : Fin 2, k ≠ i → μ i ∉ Metric.ball (μ k) R) ∧
      (∀ j : Fin 2, IsStronglyConvexSmoothPotential (M j) (L j) (V j)) ∧
      (∀ j : Fin 2, ProbabilityTheory.eucGrad (V j) (μ j) = 0) ∧
      (∀ j : Fin 2, IsBoundedPrecisionMatrix (M j) (L j) (S j)) ∧
      (∀ j : Fin 2, Real.sqrt ((2 : ℝ) / L j) < R) ∧ 0 < c ∧
      c ≤ sInf ((fun x ↦ gaussianMixtureProposal
        (canonicalModeInfo (multimodalTargetDensity R w μ V) μ S) x /
        multimodalTargetDensity R w μ V x) '' multimodalSupport R μ) := by
  let hm : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  let R : ℝ := 3; let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let M : Fin 2 → ℝ := fun _ ↦ 1; let L : Fin 2 → ℝ := fun _ ↦ 1
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![toLp 2 ![0, 0], toLp 2 ![10, 0]]
  let V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ ((1 : ℝ) / 2) * ‖x - μ i‖ ^ 2
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hw_pos : ∀ j : Fin 2, 0 < w j := fun _ ↦ by norm_num [w]
  have hw_sum : ∑ j : Fin 2, w j = 1 := by simp [w]
  have hsep : ∀ i k : Fin 2, k ≠ i → μ i ∉ Metric.ball (μ k) R := fun i k hki hmem ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hsq := pow_lt_pow_left₀ hmem (norm_nonneg _) two_ne_zero
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    fin_cases i <;> fin_cases k <;> first | exact hki rfl | norm_num [μ, R] at hsq
  have hV : ∀ j : Fin 2, IsStronglyConvexSmoothPotential (M j) (L j) (V j) :=
    fun j ↦ isStronglyConvexSmoothPotential_half_mul_norm_sub_sq zero_lt_one le_rfl le_rfl (μ j)
  have hgrad : ∀ j : Fin 2, ProbabilityTheory.eucGrad (V j) (μ j) = 0 := fun j ↦ by
    dsimp [V]; rw [eucGrad_half_mul_norm_sub_sq, sub_self, smul_zero]
  have hS : ∀ j : Fin 2, IsBoundedPrecisionMatrix (M j) (L j) (S j) :=
    fun _ ↦ isBoundedPrecisionMatrix_one zero_lt_one le_rfl le_rfl
  have hR : ∀ j : Fin 2, Real.sqrt ((2 : ℝ) / L j) < R := fun _ ↦ by
    dsimp [L, R]; rw [div_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let c : ℝ := (Finset.univ.inf' hm fun j ↦ (M j / L j) ^ ((2 : ℝ) / 2) *
      (1 - Real.exp (-(L j / 2) * (R - Real.sqrt ((2 : ℝ) / L j)) ^ 2))) *
    (Finset.univ.inf' hm fun i ↦ Real.exp (-((L i - M i) * R ^ 2) / 2))
  have hc_pos : 0 < c :=
    mul_pos ((Finset.lt_inf'_iff hm).mpr fun j _ ↦ by
      have hexp_lt : Real.exp (-(L j / 2) * (R - Real.sqrt ((2 : ℝ) / L j)) ^ 2) < 1 := by
        rw [Real.exp_lt_one_iff]; dsimp [L]; nlinarith [sq_pos_of_pos (sub_pos.mpr (hR j))]
      dsimp [M, L]; exact mul_pos (by positivity) (sub_pos.mpr hexp_lt))
      ((Finset.lt_inf'_iff hm).mpr fun _ _ ↦ Real.exp_pos _)
  exact ⟨R, w, M, L, μ, V, S, c, hw_pos, hw_sum, hsep, hV, hgrad, hS, hR, hc_pos,
    multimodal_gaussian_approximation_exp_lower_bound hm hw_pos hw_sum hsep hV hgrad hS hR⟩

end MultimodalApproximation

end Papers.arxiv_2305_05529
