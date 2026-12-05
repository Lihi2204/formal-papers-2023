module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import Papers.arxiv_2310_07817.ObjectSpaces
public import Papers.arxiv_2310_07817.OperatorRates
public import Papers.arxiv_2310_07817.WeakFrechetExistence

/-!
# Consistency and Unconditional Convergence Rates for Weak Conditional Fréchet Estimation

This module formalizes Section 5.2 and Appendix A of Bhattacharjee, Li, and Xue, *Nonlinear
global Fréchet regression for random
objects via weak conditional expectation* (`draft3.tex`,
lines 770–794 and 1152–1179). The sharp linear $O_P(\alpha_n)$ peeling theorem under difference
smoothness lives in `EstimatorRatesPeeling.lean`, and the unconditional Hilbert-isometric
$O_P(\alpha_n)$ theorem lives in `EstimatorRatesIsometry.lean`.

Specifically:
1. **Appendix A M-estimator conditions**: well-separated uniqueness `IsWellSeparatedMinimizer`,
   uniformly bounded local Dudley metric entropy `HasBoundedLocalDudleyEntropy`, and local
   polynomial curvature `HasLocalCurvature`.
2. **Uniform empirical-to-population objective convergence**: $O_P(\alpha_n)$ uniform supremum
   tightness of $\sup_y |J_n(y; x) - J(y; x)|$ (`sup_empTikhonovObjective_sub_isTight`), obtained by
   combining empirical distance-square empirical-process tightness, empirical feature-mean
   tightness, and uniform Tikhonov regression-operator convergence
   (`sup_empRegOp_distSq_sub_isTight`).
3. **Theorem 7**: convergence in probability
   $d_Y(\hat{f}_\oplus(x), f_\oplus(x)) = o_P(1)$ (`tendstoInMeasure_empFrechetEstimator`) when
   $\alpha_n \to 0$.
4. **Theorem 8 — unconditional $O_P(\alpha_n^{1/\gamma})$ rate**:
   under Assumptions 1–13 ($\gamma > 1$), $d_Y(\hat{f}_\oplus(x), f_\oplus(x))$ is
   $O_P(\alpha_n^{1/\gamma})$ (`empFrechetEstimator_rate_rpow_isTight`), specializing at
   $\gamma = 2$ to $O_P(\sqrt{\alpha_n})$ (`empFrechetEstimator_rate_sqrt_isTight`; optimal for
   general metric spaces by `exists_theorem8_rate_not_linear_counterexample` in `ErrataRates.lean`).

## Main declarations

* `IsWellSeparatedMinimizer`, `isWellSeparatedMinimizer_def`, `isWellSeparatedMinimizer_iff`,
  `isWellSeparatedMinimizer_of_compact`, `HasBoundedLocalDudleyEntropy`,
  `hasBoundedLocalDudleyEntropy_def`, `hasBoundedLocalDudleyEntropy_iff_metricEntropyIntegral`,
  `HasLocalCurvature`, `hasLocalCurvature_def`.
* `bddAbove_range_abs_empTikhonovObjective_sub`, `sup_empTikhonovObjective_sub_isTight`.
* `tendstoInMeasure_empFrechetEstimator`.
* `empFrechetEstimator_rate_rpow_isTight`, `empFrechetEstimator_rate_sqrt_isTight`.

## Source correspondence

In `draft3.tex`:
* Appendix A (`\label{ass:exists}`, lines 1153–1175):
  `IsWellSeparatedMinimizer`, `HasBoundedLocalDudleyEntropy`, `HasLocalCurvature`.
* Section 5.2 Theorem 7 (`\label{thm:probConv}`, lines 773–780):
  `sup_empTikhonovObjective_sub_isTight`, `tendstoInMeasure_empFrechetEstimator`.
* Section 5.2 Theorem 8 (`\label{thm:rate}`, lines 782–792):
  `empFrechetEstimator_rate_rpow_isTight`, `empFrechetEstimator_rate_sqrt_isTight`.

## Formalization Notes

* Theorem 8 (`draft3.tex` lines 782–792): under uniform $O_P(\alpha_n)$ objective error and
  quadratic curvature ($\gamma = 2$) alone, the sharp rate on general metric spaces is
  $O_P(\alpha_n^{1/2})$ (`empFrechetEstimator_rate_sqrt_isTight`, sharp by
  `exists_theorem8_rate_not_linear_counterexample` in `ErrataRates.lean`); the repaired
  $O_P(\alpha_n)$ rate under difference smoothness is proved in `EstimatorRatesPeeling.lean` and on
  Hilbert-isometric spaces in `EstimatorRatesIsometry.lean`.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 1. Appendix A M-Estimator Regularity Conditions -/

section MEstimatorAssumptions

/-- **Assumption 11 (`\label{ass:exists}`, `draft3.tex` lines 1153–1159)**:
`y₀` is a well-separated global minimizer of `J : Ω_Y → ℝ` if `J y₀ ≤ J y` everywhere and on every
exterior shell `{y | ε < dist y y₀}` (`ε > 0`) `J y - J y₀` is bounded below by a positive gap. -/
def IsWellSeparatedMinimizer {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] (J : Ω_Y → ℝ)
    (y₀ : Ω_Y) : Prop :=
  (∀ y : Ω_Y, J y₀ ≤ J y) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : Ω_Y, ε < dist y y₀ → δ ≤ J y - J y₀

/-- Definitional unfolding of `IsWellSeparatedMinimizer`. -/
theorem isWellSeparatedMinimizer_def {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] (J : Ω_Y → ℝ)
    (y₀ : Ω_Y) :
    IsWellSeparatedMinimizer J y₀ =
      ((∀ y : Ω_Y, J y₀ ≤ J y) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : Ω_Y, ε < dist y y₀ → δ ≤ J y - J y₀) := by rfl

/-- Equivalence characterization of `IsWellSeparatedMinimizer`. -/
@[simp, grind =]
theorem isWellSeparatedMinimizer_iff {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] {J : Ω_Y → ℝ}
    {y₀ : Ω_Y} :
    IsWellSeparatedMinimizer J y₀ ↔
      (∀ y : Ω_Y, J y₀ ≤ J y) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : Ω_Y, ε < dist y y₀ → δ ≤ J y - J y₀ := Iff.rfl

/-- Compactness implies `IsWellSeparatedMinimizer` for any continuous objective with a strict
unique global minimizer. -/
theorem isWellSeparatedMinimizer_of_compact {Ω_Y : Type*} [MetricSpace Ω_Y] [CompactSpace Ω_Y]
    {J : Ω_Y → ℝ} {y₀ : Ω_Y} (hcont : Continuous J) (hstrict : ∀ y ≠ y₀, J y₀ < J y) :
    IsWellSeparatedMinimizer J y₀ := by
  refine ⟨fun y ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases h : y = y₀
    · subst h; exact le_rfl
    · exact (hstrict y h).le
  let K : Set Ω_Y := {y : Ω_Y | ε ≤ dist y y₀}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  by_cases hne : K.Nonempty
  · obtain ⟨y_star, hy_in, hy_min⟩ := hK.exists_isMinOn hne hcont.continuousOn
    have hy_ne : y_star ≠ y₀ := fun heq ↦ by
      subst heq; have hge : ε ≤ dist y_star y_star := hy_in; rw [dist_self] at hge; linarith
    refine ⟨J y_star - J y₀, sub_pos.mpr (hstrict y_star hy_ne), fun y hy ↦ ?_⟩
    have hle : J y_star ≤ J y := isMinOn_iff.mp hy_min y hy.le
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    have hmem : y ∈ K := hy.le
    rw [hne] at hmem; exact False.elim hmem

/-- **Assumption 12 (`\label{ass:entropy}`, `draft3.tex` lines 1160–1166)**:
uniformly bounded local Dudley metric entropy integral around `y₀` as `δ → 0⁺`, formulated via
`ProbabilityTheory.shiftedMetricEntropyIntegrand`. -/
def HasBoundedLocalDudleyEntropy {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] (y₀ : Ω_Y) : Prop :=
  ∃ δ₀ > 0, ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    TotallyBounded (Metric.ball y₀ δ) ∧
    IntegrableOn (fun ε : ℝ ↦
      ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ) (δ * ε))
      (Set.Ioc 0 1) volume ∧
    (∫ ε in Set.Ioc 0 1,
      ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ) (δ * ε)) ≤ C

/-- Definitional unfolding of `HasBoundedLocalDudleyEntropy`. -/
theorem hasBoundedLocalDudleyEntropy_def {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] (y₀ : Ω_Y) :
    HasBoundedLocalDudleyEntropy y₀ =
      (∃ δ₀ > 0, ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        TotallyBounded (Metric.ball y₀ δ) ∧
        IntegrableOn (fun ε : ℝ ↦
          ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ) (δ * ε))
          (Set.Ioc 0 1) volume ∧
        (∫ ε in Set.Ioc 0 1,
          ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ) (δ * ε)) ≤ C) := by
  rw [HasBoundedLocalDudleyEntropy]

/-- Equivalence between `HasBoundedLocalDudleyEntropy y₀` and boundedness of the rescaled
`ProbabilityTheory.metricEntropyIntegral δ (Metric.ball y₀ δ)` on `(0, δ₀]`. -/
theorem hasBoundedLocalDudleyEntropy_iff_metricEntropyIntegral {Ω_Y : Type*}
    [PseudoMetricSpace Ω_Y] (y₀ : Ω_Y) :
    HasBoundedLocalDudleyEntropy y₀ ↔
      ∃ δ₀ > 0, ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        TotallyBounded (Metric.ball y₀ δ) ∧
        IntegrableOn (ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ))
          (Set.Ioc 0 δ) volume ∧
        ProbabilityTheory.metricEntropyIntegral δ (Metric.ball y₀ δ) ≤ C * δ := by
  rw [hasBoundedLocalDudleyEntropy_def]
  constructor
  · rintro ⟨δ₀, hδ₀, C, hC, h⟩
    refine ⟨δ₀, hδ₀, C, hC, fun δ hδ0 hδ1 ↦ ?_⟩
    obtain ⟨htb, hint, hle⟩ := h δ hδ0 hδ1
    refine ⟨htb,
      (ProbabilityTheory.integrableOn_shiftedMetricEntropyIntegrand_mul_left_iff hδ0
        (Metric.ball y₀ δ)).mp hint, ?_⟩
    rw [ProbabilityTheory.metricEntropyIntegral_eq_mul_integral_rescale hδ0.le]
    nlinarith
  · rintro ⟨δ₀, hδ₀, C, hC, h⟩
    refine ⟨δ₀, hδ₀, C, hC, fun δ hδ0 hδ1 ↦ ?_⟩
    obtain ⟨htb, hint, hle⟩ := h δ hδ0 hδ1
    refine ⟨htb,
      (ProbabilityTheory.integrableOn_shiftedMetricEntropyIntegrand_mul_left_iff hδ0
        (Metric.ball y₀ δ)).mpr hint, ?_⟩
    rw [ProbabilityTheory.metricEntropyIntegral_eq_mul_integral_rescale hδ0.le] at hle
    exact (mul_le_mul_iff_right₀ hδ0).mp (by nlinarith)

/-- **Assumption 13 (`\label{ass:curv}`, `draft3.tex` lines 1167–1175)**:
local lower curvature bound `C * dist y y₀ ^ γ ≤ J y - J y₀` on `dist y y₀ < η` with `η > 0`,
`C > 0`, and `1 < γ`. -/
def HasLocalCurvature {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] (J : Ω_Y → ℝ) (y₀ : Ω_Y)
    (γ : ℝ) : Prop :=
  1 < γ ∧ ∃ η > 0, ∃ C > 0, ∀ y : Ω_Y, dist y y₀ < η → C * dist y y₀ ^ γ ≤ J y - J y₀

/-- Definitional unfolding of `HasLocalCurvature`. -/
theorem hasLocalCurvature_def {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] (J : Ω_Y → ℝ) (y₀ : Ω_Y)
    (γ : ℝ) :
    HasLocalCurvature J y₀ γ =
      (1 < γ ∧ ∃ η > 0, ∃ C > 0, ∀ y : Ω_Y, dist y y₀ < η → C * dist y y₀ ^ γ ≤ J y - J y₀) := by
  rfl

end MEstimatorAssumptions

/-! ### 2. Uniform Objective Error Bound (`sup_y |J_n(y; x) - J(y; x)| = O_P(α_n)`) -/

section ObjectiveError

private lemma dist_bdd_lip_of_totallyBounded {Ω_Y : Type*} [PseudoMetricSpace Ω_Y]
    (hTB : TotallyBounded (Set.univ : Set Ω_Y)) (y₀ : Ω_Y) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ y z : Ω_Y, |dist z y ^ 2| ≤ C ^ 2) ∧
      (∀ y₁ y₂ z : Ω_Y, |dist z y₁ ^ 2 - dist z y₂ ^ 2| ≤ (2 * C) * dist y₁ y₂) ∧
      (∀ y z : Ω_Y, dist z y ≤ C) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hTB.isBounded
  have hbd : ∀ a b : Ω_Y, dist a b ≤ C := fun a b ↦ hC (Set.mem_univ a) (Set.mem_univ b)
  have hC0 : 0 ≤ C := (dist_self y₀).symm.trans_le (hbd y₀ y₀)
  have hlip : ∀ y₁ y₂ z : Ω_Y, |dist z y₁ - dist z y₂| ≤ dist y₁ y₂ := fun y₁ y₂ z ↦ by
    rw [dist_comm z y₁, dist_comm z y₂]; exact abs_dist_sub_le y₁ y₂ z
  refine ⟨C, hC0,
    fun y z ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ dist_nonneg (hbd z y) 2),
    fun y₁ y₂ z ↦ ?_, fun y z ↦ hbd z y⟩
  rw [show dist z y₁ ^ 2 - dist z y₂ ^ 2 =
      (dist z y₁ - dist z y₂) * (dist z y₁ + dist z y₂) by ring,
    abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact (mul_le_mul (hlip y₁ y₂ z) (add_le_add (hbd z y₁) (hbd z y₂))
    (add_nonneg dist_nonneg dist_nonneg) dist_nonneg).trans_eq (by ring)

/-- Guarded upper-boundedness of `y ↦ |empTikhonovObjective ... y - weakFrechetObj ... y|` when
`Ω_Y` is bounded and `r y` is uniformly bounded in norm. -/
theorem bddAbove_range_abs_empTikhonovObjective_sub {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [PseudoMetricSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    (hTB : TotallyBounded (Set.univ : Set Ω_Y))
    {C_r : ℝ} (hr_bd : ∀ y : Ω_Y,
      ‖centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1‖ ≤ C_r)
    {n : ℕ} (X_emp : Fin n → Ω_X) (Y_emp : Fin n → Ω_Y) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) :
    BddAbove (Set.range fun y : Ω_Y ↦
      |empTikhonovObjective M X_emp Y_emp hε x y -
        weakFrechetObj M X_0 Y_0 P hself hran x y|) := by
  rcases isEmpty_or_nonempty Ω_Y with hEmpty | hNE
  · exact ⟨0, by rintro _ ⟨y, _⟩; exact hEmpty.elim y⟩
  obtain ⟨y₀⟩ := hNE
  obtain ⟨C, _, hsq_bd, -, -⟩ := dist_bdd_lip_of_totallyBounded hTB y₀
  let v_emp : M := RKHS.kerFun M x 1 - empFeatureMean M X_emp
  let v_pop : M := RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P
  refine ⟨C ^ 2 + C ^ 2 + ‖v_emp‖ * (ε⁻¹ * (C ^ 2 * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, ‖empCenteredFeature M X_emp i‖))) + ‖v_pop‖ * max C_r 0, ?_⟩
  rintro _ ⟨y, rfl⟩; dsimp only
  rw [empTikhonovObjective_def, weakFrechetObj_def]
  have h1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2| ≤ C ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [sq_nonneg C]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_le_iff₀ hn_pos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hsq_bd y (Y_emp i)).trans_eq (by simp))
  have h2 : |∫ ω, dist (Y_0 ω) y ^ 2 ∂P| ≤ C ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ ω, ‖dist (Y_0 ω) y ^ 2‖ ≤ C ^ 2 := fun ω ↦ hsq_bd y (Y_0 ω)
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const (C ^ 2)) (Eventually.of_forall hle)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have h3 : |⟪v_emp, (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X_emp)
        (isPositive_empCenteredCovOp M X_emp) hε).symm
        (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2))⟫_ℝ| ≤
      ‖v_emp‖ * (ε⁻¹ * (C ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖empCenteredFeature M X_emp i‖))) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (((ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X_emp)
      (isPositive_empCenteredCovOp M X_emp) hε).symm.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le _ _ hε) (norm_nonneg _)).trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
    rw [empCenteredCrossCovVec_def, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hsq_bd y (Y_emp i)) (norm_nonneg _))) (by positivity)
  have h4 : |⟪v_pop, centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1⟫_ℝ| ≤
      ‖v_pop‖ * max C_r 0 :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hr_bd y).trans (le_max_left _ _)) (norm_nonneg _))
  have htri : |(n : ℝ)⁻¹ * (∑ i : Fin n, dist (Y_emp i) y ^ 2) +
        ⟪v_emp, (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X_emp)
          (isPositive_empCenteredCovOp M X_emp) hε).symm
          (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2))⟫_ℝ -
        ((∫ ω, dist (Y_0 ω) y ^ 2 ∂P) +
          ⟪v_pop, centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1⟫_ℝ)| ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2| + |∫ ω, dist (Y_0 ω) y ^ 2 ∂P| +
      |⟪v_emp, (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X_emp)
        (isPositive_empCenteredCovOp M X_emp) hε).symm
        (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2))⟫_ℝ| +
      |⟪v_pop, centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1⟫_ℝ| := by
    calc _ = |((n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2 - ∫ ω, dist (Y_0 ω) y ^ 2 ∂P) +
            (⟪v_emp, _⟫_ℝ - ⟪v_pop, _⟫_ℝ)| := by ring_nf
      _ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2 - ∫ ω, dist (Y_0 ω) y ^ 2 ∂P| +
            |⟪v_emp, _⟫_ℝ - ⟪v_pop, _⟫_ℝ| := abs_add_le _ _
      _ ≤ (|(n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2| + |∫ ω, dist (Y_0 ω) y ^ 2 ∂P|) +
            (|⟪v_emp, _⟫_ℝ| + |⟪v_pop, _⟫_ℝ|) :=
          add_le_add (abs_sub _ _) (abs_sub _ _)
      _ = _ := by ring
  linarith

private lemma sqrt_inv_le_tikhonovRate {β : ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (√(n : ℝ))⁻¹ ≤ ε ^ β + ε⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (√(n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  calc (√(n : ℝ))⁻¹ = 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [one_mul, hrpow]
    _ ≤ ε⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
    _ ≤ ε ^ β + ε⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        le_add_of_nonneg_left (Real.rpow_nonneg hε0.le β)

/-- **Uniform `O_P(α_n)` convergence of the empirical Tikhonov objective**:
under Assumptions 1–10 (with `E[κ_X(X_0, X_0)^2] < ∞` and `0 < ε_n ≤ 1`), for every `x : Ω_X`,
`sup_{y ∈ Ω_Y} |J_n(y; x) - J(y; x)| = O_P(α_n)`. -/
theorem sup_empTikhonovObjective_sub_isTight {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y}
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    (hdud : HasFiniteDudleyEntropy Ω_Y)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n) (hε_le : ∀ᶠ n in atTop, ε n ≤ 1) (x : Ω_X) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ (tikhonovRate β ε n)⁻¹ *
      ⨆ y : Ω_Y, |empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ Y_seq i ω) (hε n) x y -
        weakFrechetObj M X_0 Y_0 P hself hran x y|) := by
  have hdud' := (hasFiniteDudleyEntropy_def Ω_Y).mp hdud
  have hsm' := (isMercerSourceSmooth_def M X_0 _ P b lam r β).mp hsmooth
  let y₀ : Ω_Y := Y_0 (nonempty_of_isProbabilityMeasure P).some
  have : Nonempty Ω_Y := ⟨y₀⟩
  obtain ⟨C, hC0, hsq_bd, hsq_lip, hdist_bd⟩ := dist_bdd_lip_of_totallyBounded hdud'.1 y₀
  let D : ℝ := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hdiam : ∀ y ∈ (Set.univ : Set Ω_Y), dist y y₀ ≤ D := fun y _ ↦
    (hdist_bd y₀ y).trans (le_max_left C 1)
  let μ := P.map (fun ω ↦ (X_0 ω, Y_0 ω))
  have hXY0_m := (hXY_ident 0).aemeasurable_snd
  have hX_id : ∀ i, IdentDistrib (X_seq i) X_0 P P := fun i ↦ (hXY_ident i).comp measurable_fst
  have hdiag1 := integrable_kernel_diag_of_sq M hker_meas (hX_id 0).aemeasurable_snd hdiag2
  have hintD := integrableOn_metricEntropyIntegrand_of_one hdud'.1 hdud'.2 D
  have hg_m : ∀ y ∈ (Set.univ : Set Ω_Y), AEMeasurable (fun p : Ω_X × Ω_Y ↦ dist p.2 y ^ 2) μ :=
    fun y _ ↦ (((continuous_id.dist continuous_const).pow 2).measurable.comp
      measurable_snd).aemeasurable
  have hT_meanY := isTightFamily_sqrt_mul_iSup_norm_hilbertEmpiricalProcess (P := P) (μ := μ)
    (φ := fun _ : Ω_X ↦ (1 : ℝ)) hdud'.1 (Set.mem_univ y₀) hD hdiam hintD
    (fun i ↦ (hXY_ident i).aemeasurable_fst) hXY_indep (fun i ↦ (hXY_ident i).map_eq)
    (memLp_const (1 : ℝ)) (sq_nonneg C) (mul_nonneg zero_le_two hC0) hg_m
    (fun z ↦ hsq_bd y₀ z) (fun y₁ _ y₂ _ z ↦ hsq_lip y₁ y₂ z)
  have hT_feat := (isTightFamily_norm_iff P atTop _).mpr
    (empFeatureMean_norm_sub_isTight M hker_meas
      (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag1)
  have hT_reg := sup_empRegOp_distSq_sub_isTight M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hsmooth hε
  have hr_eq : ∀ y : Ω_Y,
      r y = centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1 := fun y ↦
    eq_centeredRegOp_of_mem_closure_of_apply_eq M X_0 _ P hself (hran y)
      (hsm'.2.2.2.2.2.1 y) (hsm'.2.2.2.2.2.2.1 y)
  let C_r : ℝ := (√(∑' j : ℕ, lam j ^ 2)) ^ β * √(∑' j : ℕ, lam j ^ 2)
  have hCr_nn : 0 ≤ C_r := by positivity
  have hr_bd : ∀ y : Ω_Y, ‖r y‖ ≤ C_r := norm_le_of_isMercerSourceSmooth M hsmooth
  have hc_reg_bd : ∀ y : Ω_Y,
      ‖centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1‖ ≤ C_r :=
    fun y ↦ hr_eq y ▸ hr_bd y
  let v_pop : M := RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P
  have hT_prod : IsTightFamily P atTop (fun (n : ℕ) ω ↦
      ‖empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P‖ *
      ((tikhonovRate β ε n)⁻¹ * ⨆ y : Ω_Y, ‖empRegOp M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ dist (Y_seq i ω) y ^ 2) (hε n) -
        InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖)) := by
    have hfeat_unscaled : IsTightFamily P atTop (fun (n : ℕ) ω ↦
        ‖empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P‖) :=
      hT_feat.of_norm_le_mul (C := 1) zero_le_one
        (eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ by
          have h1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
          simp only [one_mul, norm_norm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Function.comp_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
          exact le_mul_of_one_le_left
            (norm_nonneg (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) -
              RKHS.featureMean M X_0 P)) h1⟩)
    intro η hη
    obtain ⟨M₁, hM₁, hev₁⟩ := hfeat_unscaled (η / 2) (half_pos hη)
    obtain ⟨M₂, hM₂, hev₂⟩ := hT_reg (η / 2) (half_pos hη)
    refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
    have hsub : {ω | M₁ * M₂ < ‖‖empFeatureMean M (fun i : Fin n ↦ X_seq i ω) -
          RKHS.featureMean M X_0 P‖ * ((tikhonovRate β ε n)⁻¹ *
          ⨆ y : Ω_Y, ‖empRegOp M (fun i : Fin n ↦ X_seq i ω)
            (fun i : Fin n ↦ dist (Y_seq i ω) y ^ 2) (hε n) -
            InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖)‖} ⊆
        {ω | M₁ < ‖‖empFeatureMean M (fun i : Fin n ↦ X_seq i ω) -
          RKHS.featureMean M X_0 P‖‖} ∪
        {ω | M₂ < ‖(tikhonovRate β ε n)⁻¹ *
          ⨆ y : Ω_Y, ‖empRegOp M (fun i : Fin n ↦ X_seq i ω)
            (fun i : Fin n ↦ dist (Y_seq i ω) y ^ 2) (hε n) -
            InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖‖} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [norm_mul] at hω
      by_contra! hle
      exact not_lt_of_ge (mul_le_mul hle.1 hle.2 (norm_nonneg _) hM₁) hω
    calc P _ ≤ P _ + P _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn₁ hn₂
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]; ring_nf
  refine (((hT_meanY.add (hT_reg.const_smul ‖v_pop‖)).add
      (hT_feat.const_smul C_r)).add hT_prod).of_norm_le_mul (C := 1) zero_le_one
    ((eventually_ge_atTop 1).and hε_le |>.mono fun n ⟨hn, hεn_le⟩ ↦
      Eventually.of_forall fun ω ↦ ?_)
  let X_emp := fun i : Fin n ↦ X_seq i ω
  let Y_emp := fun i : Fin n ↦ Y_seq i ω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hα_pos : 0 < tikhonovRate β ε n := by
    rw [tikhonovRate_def]; have := hε n; positivity
  have hcoef : (tikhonovRate β ε n)⁻¹ ≤ √(n : ℝ) := by
    rw [inv_le_comm₀ hα_pos hsqrt_pos, tikhonovRate_def]
    exact sqrt_inv_le_tikhonovRate (hε n) hεn_le hn
  have hint_eq : ∀ y : Ω_Y, ∫ p : Ω_X × Ω_Y, dist p.2 y ^ 2 • (1 : ℝ) ∂μ =
      ∫ ω', dist (Y_0 ω') y ^ 2 • (1 : ℝ) ∂P := fun y ↦
    integral_map hXY0_m ((hg_m y (Set.mem_univ y)).aestronglyMeasurable.smul
      aestronglyMeasurable_const)
  have hbdd_meanY : BddAbove (Set.range fun t : (Set.univ : Set Ω_Y) ↦
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, dist (Y_emp i) t.1 ^ 2 • (1 : ℝ) -
        ∫ p : Ω_X × Ω_Y, dist p.2 t.1 ^ 2 • (1 : ℝ) ∂μ‖) := by
    refine ⟨C ^ 2 + C ^ 2, ?_⟩
    rintro _ ⟨t, rfl⟩; dsimp only; rw [hint_eq t.1]
    simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
    have h1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) t.1 ^ 2| ≤ C ^ 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_le_iff₀ hn_pos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hsq_bd t.1 (Y_emp i)).trans_eq (by simp))
    have h2 : |∫ ω', dist (Y_0 ω') t.1 ^ 2 ∂P| ≤ C ^ 2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const (C ^ 2)) (Eventually.of_forall fun ω' ↦ hsq_bd t.1 (Y_0 ω'))).trans_eq
          (by rw [integral_const, probReal_univ, one_smul]))
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hbdd_reg := bddAbove_range_norm_empRegOp_sub X_emp
    (fun y i ↦ dist (Y_emp i) y ^ 2) (hε n) (fun y i ↦ hsq_bd y (Y_emp i)) r hr_bd
  have hbdd_obj := bddAbove_range_abs_empTikhonovObjective_sub M hself hran hdud'.1 hc_reg_bd
    X_emp Y_emp (hε n) x
  let supMeanY := ⨆ t : (Set.univ : Set Ω_Y),
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, dist (Y_emp i) t.1 ^ 2 • (1 : ℝ) -
      ∫ p : Ω_X × Ω_Y, dist p.2 t.1 ^ 2 • (1 : ℝ) ∂μ‖
  let supReg := ⨆ y : Ω_Y, ‖empRegOp M X_emp (fun i ↦ dist (Y_emp i) y ^ 2) (hε n) -
    InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖
  let dFeat := ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖
  have hsupMeanY_nn : 0 ≤ supMeanY :=
    (norm_nonneg _).trans (le_ciSup hbdd_meanY ⟨y₀, Set.mem_univ y₀⟩)
  have hsupReg_nn : 0 ≤ supReg := (norm_nonneg _).trans (le_ciSup hbdd_reg y₀)
  have hsupObj_nn : 0 ≤ ⨆ y : Ω_Y, |empTikhonovObjective M X_emp Y_emp (hε n) x y -
      weakFrechetObj M X_0 Y_0 P hself hran x y| :=
    (abs_nonneg _).trans (le_ciSup hbdd_obj y₀)
  have hpointwise : ∀ y : Ω_Y,
      |empTikhonovObjective M X_emp Y_emp (hε n) x y -
        weakFrechetObj M X_0 Y_0 P hself hran x y| ≤
        supMeanY + ‖v_pop‖ * supReg + C_r * dFeat + dFeat * supReg := fun y ↦ by
    rw [empTikhonovObjective_def, weakFrechetObj_def, ← hr_eq y, ← empRegOp_apply_one]
    set u_n : M := empRegOp M X_emp (fun i ↦ dist (Y_emp i) y ^ 2) (hε n) 1
    have hmean_diff : |(n : ℝ)⁻¹ * (∑ i : Fin n, dist (Y_emp i) y ^ 2) -
        ∫ ω', dist (Y_0 ω') y ^ 2 ∂P| ≤ supMeanY := by
      have heq : |(n : ℝ)⁻¹ * (∑ i : Fin n, dist (Y_emp i) y ^ 2) -
          ∫ ω', dist (Y_0 ω') y ^ 2 ∂P| =
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, dist (Y_emp i) y ^ 2 • (1 : ℝ) -
            ∫ p : Ω_X × Ω_Y, dist p.2 y ^ 2 • (1 : ℝ) ∂μ‖ := by
        rw [hint_eq y]; simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
      exact heq.trans_le (le_ciSup hbdd_meanY ⟨y, Set.mem_univ y⟩)
    have hreg_diff : ‖u_n - r y‖ ≤ supReg := by
      rw [← norm_empRegOp_sub_rankOne_eq]; exact le_ciSup hbdd_reg y
    have hinner_split : ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_n⟫_ℝ - ⟪v_pop, r y⟫_ℝ =
        ⟪v_pop, u_n - r y⟫_ℝ +
        ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y⟫_ℝ +
        ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, u_n - r y⟫_ℝ := by
      have hv : RKHS.kerFun M x 1 - empFeatureMean M X_emp =
          v_pop + (RKHS.featureMean M X_0 P - empFeatureMean M X_emp) := by
        dsimp only [v_pop]; abel
      have hu : u_n = r y + (u_n - r y) := by abel
      conv_lhs => rw [hv, hu]
      simp only [inner_add_left, inner_add_right]; ring
    have hinner_bd : |⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_n⟫_ℝ - ⟪v_pop, r y⟫_ℝ| ≤
        ‖v_pop‖ * supReg + C_r * dFeat + dFeat * supReg := by
      rw [hinner_split]
      have hfn_eq : ‖RKHS.featureMean M X_0 P - empFeatureMean M X_emp‖ = dFeat :=
        norm_sub_rev _ _
      calc |⟪v_pop, u_n - r y⟫_ℝ + ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y⟫_ℝ +
              ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, u_n - r y⟫_ℝ|
          ≤ |⟪v_pop, u_n - r y⟫_ℝ| +
              |⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y⟫_ℝ| +
              |⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, u_n - r y⟫_ℝ| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ ‖v_pop‖ * ‖u_n - r y‖ + dFeat * ‖r y‖ + dFeat * ‖u_n - r y‖ := by
            refine add_le_add (add_le_add (abs_real_inner_le_norm _ _) ?_) ?_
            · simpa only [hfn_eq] using abs_real_inner_le_norm
                (RKHS.featureMean M X_0 P - empFeatureMean M X_emp) (r y)
            · simpa only [hfn_eq] using abs_real_inner_le_norm
                (RKHS.featureMean M X_0 P - empFeatureMean M X_emp) (u_n - r y)
        _ ≤ ‖v_pop‖ * supReg + C_r * dFeat + dFeat * supReg := by
            refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hreg_diff (norm_nonneg _)) ?_)
              (mul_le_mul_of_nonneg_left hreg_diff (norm_nonneg _))
            rw [mul_comm C_r]; exact mul_le_mul_of_nonneg_left (hr_bd y) (norm_nonneg _)
    calc |((n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2 +
            ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_n⟫_ℝ) -
            ((∫ ω', dist (Y_0 ω') y ^ 2 ∂P) + ⟪v_pop, r y⟫_ℝ)|
        = |((n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2 - ∫ ω', dist (Y_0 ω') y ^ 2 ∂P) +
            (⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_n⟫_ℝ - ⟪v_pop, r y⟫_ℝ)| := by ring_nf
      _ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2 - ∫ ω', dist (Y_0 ω') y ^ 2 ∂P| +
            |⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_n⟫_ℝ - ⟪v_pop, r y⟫_ℝ| :=
          abs_add_le _ _
      _ ≤ supMeanY + (‖v_pop‖ * supReg + C_r * dFeat + dFeat * supReg) :=
          add_le_add hmean_diff hinner_bd
      _ = supMeanY + ‖v_pop‖ * supReg + C_r * dFeat + dFeat * supReg := by ring
  have hsup_le := ciSup_le hpointwise
  have hprod_nn : 0 ≤ dFeat * ((tikhonovRate β ε n)⁻¹ * supReg) := by positivity
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) hsupObj_nn)]
  change (tikhonovRate β ε n)⁻¹ * ⨆ y : Ω_Y,
      |empTikhonovObjective M X_emp Y_emp (hε n) x y -
        weakFrechetObj M X_0 Y_0 P hself hran x y| ≤
    ‖√(n : ℝ) * supMeanY + ‖v_pop‖ • ((tikhonovRate β ε n)⁻¹ * supReg) +
      C_r • ‖√(n : ℝ) • (empFeatureMean M X_emp - RKHS.featureMean M X_0 P)‖ +
      dFeat * ((tikhonovRate β ε n)⁻¹ * supReg)‖
  have hrhs_nn : 0 ≤ √(n : ℝ) * supMeanY + ‖v_pop‖ • ((tikhonovRate β ε n)⁻¹ * supReg) +
      C_r • ‖√(n : ℝ) • (empFeatureMean M X_emp - RKHS.featureMean M X_0 P)‖ +
      dFeat * ((tikhonovRate β ε n)⁻¹ * supReg) := by
    simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    positivity
  rw [Real.norm_of_nonneg hrhs_nn]
  simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
  calc (tikhonovRate β ε n)⁻¹ * ⨆ y : Ω_Y, |empTikhonovObjective M X_emp Y_emp (hε n) x y -
          weakFrechetObj M X_0 Y_0 P hself hran x y|
      ≤ (tikhonovRate β ε n)⁻¹ *
          (supMeanY + ‖v_pop‖ * supReg + C_r * dFeat + dFeat * supReg) :=
        mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hα_pos.le)
    _ = (tikhonovRate β ε n)⁻¹ * supMeanY + ‖v_pop‖ * ((tikhonovRate β ε n)⁻¹ * supReg) +
          C_r * ((tikhonovRate β ε n)⁻¹ * dFeat) + dFeat * ((tikhonovRate β ε n)⁻¹ * supReg) := by
        ring
    _ ≤ √(n : ℝ) * supMeanY + ‖v_pop‖ * ((tikhonovRate β ε n)⁻¹ * supReg) +
          C_r * (√(n : ℝ) * dFeat) + dFeat * ((tikhonovRate β ε n)⁻¹ * supReg) := by
        refine add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) le_rfl
        · exact mul_le_mul_of_nonneg_right hcoef hsupMeanY_nn
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) hCr_nn

end ObjectiveError

/-! ### 3. Theorem 7: Consistency in Probability -/

section Consistency

/-- **Theorem 7 (`\label{thm:probConv}`, `draft3.tex` lines 773–780)**:
under Assumptions 1–10 (with `E[κ_X(X_0, X_0)^2] < ∞`), well-separated uniqueness of the
population minimizer `f_x = f_\oplus(x)`, almost-sure minimization by `\hat{f}_n`, and
`\alpha_n \to 0` (i.e. `\epsilon_n \to 0` and `\epsilon_n^{-1} n^{-1/2} \to 0`),
`d_Y(\hat{f}_n, f_\oplus(x)) = o_P(1)` (`TendstoInMeasure P \hat{f}_n atTop (fun _ ↦ f_x)`). -/
theorem tendstoInMeasure_empFrechetEstimator {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y}
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    (hdud : HasFiniteDudleyEntropy Ω_Y)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n)
    (hα_tend : Tendsto (tikhonovRate β ε) atTop (𝓝 0))
    (x : Ω_X) {f_x : Ω_Y}
    (hsep : IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 P hself hran x) f_x)
    {f_hat : ℕ → Ω → Ω_Y}
    (hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)) :
    TendstoInMeasure P f_hat atTop (fun _ ↦ f_x) := by
  have hdud' := (hasFiniteDudleyEntropy_def Ω_Y).mp hdud
  have hsm' := (isMercerSourceSmooth_def M X_0 _ P b lam r β).mp hsmooth
  have hε_le : ∀ᶠ n in atTop, ε n ≤ 1 := by
    have hβ0 : 0 < β := hsm'.1
    have hlt : ∀ᶠ n in atTop, tikhonovRate β ε n < 1 :=
      hα_tend.eventually (gt_mem_nhds zero_lt_one)
    refine hlt.mono fun n hn ↦ ?_
    rw [tikhonovRate_def] at hn
    have hnn : 0 ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (inv_nonneg.mpr (hε n).le) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hrpow_lt : ε n ^ β < 1 := by linarith
    by_contra! hgt
    have hge1 : (1 : ℝ) ≤ ε n ^ β := Real.one_le_rpow hgt.le hβ0.le
    linarith
  have hT_obj := sup_empTikhonovObjective_sub_isTight M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hself hran hsmooth hε hε_le x
  have hsup_zero := hT_obj.tendstoInMeasure_smul_zero hα_tend
  have hr_bd : ∀ y : Ω_Y,
      ‖centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1‖ ≤
        (√(∑' j : ℕ, lam j ^ 2)) ^ β * √(∑' j : ℕ, lam j ^ 2) := fun y ↦ by
    have hr_eq := eq_centeredRegOp_of_mem_closure_of_apply_eq M X_0 _ P hself (hran y)
      (hsm'.2.2.2.2.2.1 y) (hsm'.2.2.2.2.2.2.1 y)
    exact hr_eq ▸ norm_le_of_isMercerSourceSmooth M hsmooth y
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hsep.2 (η / 2) (half_pos hη)
  have htend_sup := (tendstoInMeasure_iff_norm.mp hsup_zero) (δ / 2) (half_pos hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_sup
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine (Eventually.of_forall fun n ↦ ?_)
  have hα_pos : 0 < tikhonovRate β ε n := by
    rw [tikhonovRate_def]; have := hε n; positivity
  let supDiff (ω : Ω) : ℝ := ⨆ y : Ω_Y,
    |empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω) (fun i : Fin n ↦ Y_seq i ω) (hε n) x y -
      weakFrechetObj M X_0 Y_0 P hself hran x y|
  have hsub_ae : {ω | η ≤ dist (f_hat n ω) f_x} ⊆
      {ω | ¬ IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)} ∪
      {ω | δ / 2 ≤ ‖tikhonovRate β ε n • ((tikhonovRate β ε n)⁻¹ * supDiff ω) - 0‖} := by
    intro ω hω
    by_cases hmin : IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)
    · right
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hgt : η / 2 < dist (f_hat n ω) f_x := by linarith
      have hgap := hδ_sep (f_hat n ω) hgt
      have hbdd := bddAbove_range_abs_empTikhonovObjective_sub M hself hran hdud'.1 hr_bd
        (fun i : Fin n ↦ X_seq i ω) (fun i : Fin n ↦ Y_seq i ω) (hε n) x
      have he1 := (abs_le.mp (le_ciSup hbdd (f_hat n ω))).1
      have he2 := (abs_le.mp (le_ciSup hbdd f_x)).2
      have hopt : empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ Y_seq i ω) (hε n) x (f_hat n ω) ≤
          empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
            (fun i : Fin n ↦ Y_seq i ω) (hε n) x f_x :=
        isMinOn_univ_iff.mp hmin f_x
      have hsup_ge : δ / 2 ≤ supDiff ω := by dsimp [supDiff]; linarith
      have hsup_nn : 0 ≤ supDiff ω := (half_pos hδ_pos).le.trans hsup_ge
      rw [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul,
        Real.norm_of_nonneg hsup_nn]
      exact hsup_ge
    · exact Or.inl hmin
  have hnull : P {ω | ¬ IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
      (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)} = 0 :=
    ae_iff.mp (hf_min n)
  calc P {ω | η ≤ dist (f_hat n ω) f_x}
      ≤ P _ + P _ := (measure_mono hsub_ae).trans (measure_union_le _ _)
    _ = P {ω | δ / 2 ≤ ‖tikhonovRate β ε n • ((tikhonovRate β ε n)⁻¹ * supDiff ω) - 0‖} := by
        rw [hnull, zero_add]

end Consistency

/-! ### 4. Theorem 8: Unconditional General-Metric Rate -/

section ConvergenceRates

/-- **Theorem 8 — General Metric-Space Rate (`O_P(α_n^{1/γ})`)**:
under Assumptions 1–13 (`\label{ass:exists}`–`\label{ass:curv}` with curvature exponent `γ > 1`
and `\alpha_n \to 0`), the M-estimator achieves
`d_Y(\hat{f}_n, f_\oplus(x)) = O_P(\alpha_n^{1/\gamma})`. -/
theorem empFrechetEstimator_rate_rpow_isTight {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y}
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    (hdud : HasFiniteDudleyEntropy Ω_Y)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n)
    (hα_tend : Tendsto (tikhonovRate β ε) atTop (𝓝 0))
    (x : Ω_X) {f_x : Ω_Y}
    (hsep : IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 P hself hran x) f_x)
    {γ : ℝ} (hcurv : HasLocalCurvature (weakFrechetObj M X_0 Y_0 P hself hran x) f_x γ)
    {f_hat : ℕ → Ω → Ω_Y}
    (hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦
      (tikhonovRate β ε n) ^ (-(1 / γ)) * dist (f_hat n ω) f_x) := by
  have hdud' := (hasFiniteDudleyEntropy_def Ω_Y).mp hdud
  have hsm' := (isMercerSourceSmooth_def M X_0 _ P b lam r β).mp hsmooth
  rcases hcurv with ⟨hγ1, η_c, hη_c, C_c, hC_c, hcurv_bd⟩
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hcons := tendstoInMeasure_empFrechetEstimator M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hself hran hsmooth hε hα_tend x hsep hf_min
  have hε_le : ∀ᶠ n in atTop, ε n ≤ 1 := by
    have hβ0 : 0 < β := hsm'.1
    refine (hα_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
    rw [tikhonovRate_def] at hn
    have hnn : 0 ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (inv_nonneg.mpr (hε n).le) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    by_contra! hgt
    linarith [Real.one_le_rpow hgt.le hβ0.le]
  have hT_obj := sup_empTikhonovObjective_sub_isTight M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hself hran hsmooth hε hε_le x
  have hr_bd : ∀ y : Ω_Y,
      ‖centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1‖ ≤
        (√(∑' j : ℕ, lam j ^ 2)) ^ β * √(∑' j : ℕ, lam j ^ 2) := fun y ↦ by
    have hr_eq := eq_centeredRegOp_of_mem_closure_of_apply_eq M X_0 _ P hself (hran y)
      (hsm'.2.2.2.2.2.1 y) (hsm'.2.2.2.2.2.2.1 y)
    exact hr_eq ▸ norm_le_of_isMercerSourceSmooth M hsmooth y
  intro δ_prob hδ_prob
  obtain ⟨K, hK_nn, hev_K⟩ := hT_obj (δ_prob / 2) (half_pos hδ_prob)
  have htend_cons := (tendstoInMeasure_iff_dist.mp hcons) (η_c / 2) (half_pos hη_c)
  have hev_cons := (ENNReal.tendsto_nhds_zero.mp htend_cons)
    (ENNReal.ofReal (δ_prob / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδ_prob))
  let M_bd : ℝ := ((2 * (K + 1)) / C_c) ^ (1 / γ)
  have hM_pos : 0 < M_bd := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨M_bd, hM_pos.le, (hev_K.and hev_cons).mono fun n ⟨hn_K, hn_cons⟩ ↦ ?_⟩
  have hα_pos : 0 < tikhonovRate β ε n := by
    rw [tikhonovRate_def]; have := hε n; positivity
  let supDiff (ω : Ω) : ℝ := ⨆ y : Ω_Y,
    |empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω) (fun i : Fin n ↦ Y_seq i ω) (hε n) x y -
      weakFrechetObj M X_0 Y_0 P hself hran x y|
  have hsub : {ω | M_bd < ‖(tikhonovRate β ε n) ^ (-(1 / γ)) * dist (f_hat n ω) f_x‖} ⊆
      {ω | ¬ IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)} ∪
      ({ω | K < ‖(tikhonovRate β ε n)⁻¹ * supDiff ω‖} ∪
       {ω | η_c / 2 ≤ dist (f_hat n ω) f_x}) := by
    intro ω hω
    by_cases hmin : IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)
    · right
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hgood
      obtain ⟨hK_le, hdist_lt⟩ := hgood
      have hdist_η : dist (f_hat n ω) f_x < η_c := by linarith
      have hcurv_ω := hcurv_bd (f_hat n ω) hdist_η
      have hbdd := bddAbove_range_abs_empTikhonovObjective_sub M hself hran hdud'.1 hr_bd
        (fun i : Fin n ↦ X_seq i ω) (fun i : Fin n ↦ Y_seq i ω) (hε n) x
      have he1 := (abs_le.mp (le_ciSup hbdd (f_hat n ω))).1
      have he2 := (abs_le.mp (le_ciSup hbdd f_x)).2
      have hopt := isMinOn_univ_iff.mp hmin f_x
      have hdiff_le : weakFrechetObj M X_0 Y_0 P hself hran x (f_hat n ω) -
          weakFrechetObj M X_0 Y_0 P hself hran x f_x ≤ 2 * supDiff ω := by
        dsimp [supDiff]; linarith
      have hsup_nn : 0 ≤ supDiff ω :=
        (abs_nonneg _).trans (le_ciSup hbdd f_x)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) hsup_nn)] at hK_le
      have hsup_le : supDiff ω ≤ K * tikhonovRate β ε n :=
        ((inv_mul_le_iff₀ hα_pos).mp hK_le).trans_eq (mul_comm _ _)
      have hd_pow : dist (f_hat n ω) f_x ^ γ ≤
          ((2 * (K + 1)) / C_c) * tikhonovRate β ε n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hC_c, mul_comm _ C_c]
        nlinarith [hcurv_ω, hdiff_le, hsup_le, hα_pos]
      have hd_le : dist (f_hat n ω) f_x ≤ M_bd * (tikhonovRate β ε n) ^ (1 / γ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg γ) hd_pow
          (one_div_nonneg.mpr hγ_pos.le)
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hγ_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) hα_pos.le] at h1
        exact h1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα_pos.le _) dist_nonneg)] at hω
      have hprod_le : (tikhonovRate β ε n) ^ (-(1 / γ)) * dist (f_hat n ω) f_x ≤ M_bd := by
        calc (tikhonovRate β ε n) ^ (-(1 / γ)) * dist (f_hat n ω) f_x
            ≤ (tikhonovRate β ε n) ^ (-(1 / γ)) * (M_bd * (tikhonovRate β ε n) ^ (1 / γ)) :=
              mul_le_mul_of_nonneg_left hd_le (Real.rpow_nonneg hα_pos.le _)
          _ = M_bd * ((tikhonovRate β ε n) ^ (-(1 / γ)) * (tikhonovRate β ε n) ^ (1 / γ)) := by
              ring
          _ = M_bd := by
              rw [← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      exact not_lt_of_ge hprod_le hω
    · exact Or.inl hmin
  have hnull : P {ω | ¬ IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
      (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)} = 0 :=
    ae_iff.mp (hf_min n)
  calc P {ω | M_bd < ‖(tikhonovRate β ε n) ^ (-(1 / γ)) * dist (f_hat n ω) f_x‖}
      ≤ P {ω | ¬ IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)} +
        P ({ω | K < ‖(tikhonovRate β ε n)⁻¹ * supDiff ω‖} ∪
           {ω | η_c / 2 ≤ dist (f_hat n ω) f_x}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 0 + (P {ω | K < ‖(tikhonovRate β ε n)⁻¹ * supDiff ω‖} +
          P {ω | η_c / 2 ≤ dist (f_hat n ω) f_x}) := by
        rw [hnull]; exact add_le_add_right (measure_union_le _ _) 0
    _ = P {ω | K < ‖(tikhonovRate β ε n)⁻¹ * supDiff ω‖} +
          P {ω | η_c / 2 ≤ dist (f_hat n ω) f_x} := zero_add _
    _ ≤ ENNReal.ofReal (δ_prob / 2) + ENNReal.ofReal (δ_prob / 2) := add_le_add hn_K hn_cons
    _ = ENNReal.ofReal δ_prob := by
        rw [← ENNReal.ofReal_add (half_pos hδ_prob).le (half_pos hδ_prob).le]; ring_nf

/-- **Theorem 8 at `β_curv = 2` (Unconditional `O_P(√α_n)` Rate on General Metric Spaces)**:
specializes `empFrechetEstimator_rate_rpow_isTight` to `γ = 2` (matching the sharp counterexample
`exists_theorem8_rate_not_linear_counterexample` in `ErrataRates.lean`). -/
theorem empFrechetEstimator_rate_sqrt_isTight {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y}
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    (hdud : HasFiniteDudleyEntropy Ω_Y)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n)
    (hα_tend : Tendsto (tikhonovRate β ε) atTop (𝓝 0))
    (x : Ω_X) {f_x : Ω_Y}
    (hsep : IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 P hself hran x) f_x)
    (hcurv : HasLocalCurvature (weakFrechetObj M X_0 Y_0 P hself hran x) f_x 2)
    {f_hat : ℕ → Ω → Ω_Y}
    (hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦
      (√(tikhonovRate β ε n))⁻¹ * dist (f_hat n ω) f_x) := by
  refine (empFrechetEstimator_rate_rpow_isTight M hker_meas hXY_indep hXY_ident hdiag2 hdud hself
    hran hsmooth hε hα_tend x hsep hcurv hf_min).congr'
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hα_nn : 0 ≤ tikhonovRate β ε n := by
    rw [tikhonovRate_def]; have := hε n; positivity
  rw [Real.rpow_neg hα_nn, ← Real.sqrt_eq_rpow]

end ConvergenceRates

end Papers.arxiv_2310_07817
