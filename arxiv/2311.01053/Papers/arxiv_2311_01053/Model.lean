module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v4),
   https://arxiv.org/abs/2311.01053v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.SimpleOLS

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Airborne Fraction Statistical Models, Least-Squares Estimators, and Cointegrated System

This module formalizes under standard Lean axioms the ratio-based and regression-based airborne
fraction estimators, homoskedastic finite-sample variance comparison, multiple-regression models
controlling for El Niño-Southern Oscillation (ENSO) and volcanic activity (VAI), the formal
cointegration relation, the least-squares variance estimator, the random-walk-with-drift emissions
trajectory, and the normalized càdlàg partial-sum process in Skorokhod space $\mathcal{D}[0, 1]$.

## Main declarations

- **Core ratio and regression estimators**: `ratioEstimator` ($\hat{\alpha}_1$),
  `regressionEstimator` ($\hat{\alpha}_2$), `ratioResidual` ($u_t^{(1)}$),
  `regressionResidual` ($u_t^{(2)}$), `ratioResidual_eq_regressionResidual_div`,
  `ratioObjective`, `isMinOn_ratioObjective`, `isMinOn_ratioObjective_iff`, `olsR2_const_zero`,
  `regressionObjective`, `sum_mul_regressionResidual_regressionEstimator_eq_zero`,
  `regressionObjective_eq_add`, `isMinOn_regressionObjective`, `isMinOn_regressionObjective_iff`,
  `ratioEstimator_sub_eq`, `regressionEstimator_sub_eq`,
  `regressionEstimator_eq_olsSlope_of_sum_eq_zero`, and
  `variance_regressionEstimator_le_variance_ratioEstimator`.
- **Covariate models with ENSO and VAI**: `totalEmissions`, `covariateRatioDesign`,
  `covariateRegressionDesign`, `covariateRatioEstimate` ($\hat{\alpha}_3$),
  `covariateRegressionEstimate` ($\hat{\alpha}_4$), `covariateRatioEstimate_isMinOn`,
  `covariateRegressionEstimate_isMinOn`, and `olsObjective_covariateRegression_le`.
- **Cointegration, variance estimator, emissions random walk, and Skorokhod partial sums**:
  `IsCointegratedWith`, `regressionVarianceEstimate` ($\widehat{\mathrm{Var}}(\hat{\alpha}_2)$),
  `randomWalkLevel` ($x_t$), `randomWalkLevel_literal_typo_counterexample`,
  `driftEmissionLevel` ($z_t = z_0 + b t + x_t$), `driftEmissionLevel_succ_sub`, `cadlagPartialSum`
  ($B_n(r) = n^{-1/2} \sum_{i=1}^{\lfloor n r \rfloor} X_i$), and `aemeasurable_cadlagPartialSum`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v4`, strictly before `\end{document}`):
- Main text  (lines 252–255): `IsCointegratedWith`.
- Main text  and , `\eqref{eq:AForig}`–`\eqref{eq:AFnew}`
  (lines 285–319): `ratioEstimator`, `regressionEstimator`, `ratioResidual`, `regressionResidual`,
  `ratioResidual_eq_regressionResidual_div`, `ratioObjective`, `isMinOn_ratioObjective`,
  `isMinOn_ratioObjective_iff`, `regressionObjective`,
  `sum_mul_regressionResidual_regressionEstimator_eq_zero`, `regressionObjective_eq_add`,
  `isMinOn_regressionObjective`, `isMinOn_regressionObjective_iff`, `ratioEstimator_sub_eq`,
  `regressionEstimator_sub_eq`, `regressionEstimator_eq_olsSlope_of_sum_eq_zero`,
  `variance_regressionEstimator_le_variance_ratioEstimator`.
- Main text , `\eqref{eq:AForig2}`–`\eqref{eq:AFnew2}` and Footnote 2
  (lines 351, 402–435): `totalEmissions`, `olsR2_const_zero`, `covariateRatioDesign`,
  `covariateRegressionDesign`, `covariateRatioEstimate`, `covariateRegressionEstimate`,
  `covariateRatioEstimate_isMinOn`, `covariateRegressionEstimate_isMinOn`,
  `olsObjective_covariateRegression_le`.
- Supplementary Information  and  (lines 636–668,
  865–871): `regressionVarianceEstimate`, `randomWalkLevel`,
  `randomWalkLevel_literal_typo_counterexample`, `driftEmissionLevel`,
  `driftEmissionLevel_succ_sub`, `cadlagPartialSum`, `aemeasurable_cadlagPartialSum`.

## Formalization Notes

- Section S1, line 641 prints $x_t = \sum_{\tau=1}^t \xi_t$ with upper limit $t$ in place of the
  summation index $\tau$ (cf. Section S2.2, line 868); see
  `randomWalkLevel_literal_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Topology unitInterval

/-! ### Ratio and Regression Estimators of the Airborne Fraction -/

section CoreEstimators

/-- Conventional ratio-based airborne fraction estimator
$\hat{\alpha}_1 = \frac{1}{T} \sum_{t=1}^T \frac{G_t}{E_t}$. -/
noncomputable def ratioEstimator (G E : ℕ → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t / E t

/-- Definitional expansion of `ratioEstimator`. -/
theorem ratioEstimator_def (G E : ℕ → ℝ) (T : ℕ) :
    ratioEstimator G E T = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t / E t := by rfl

@[simp]
theorem ratioEstimator_zero (G E : ℕ → ℝ) : ratioEstimator G E 0 = 0 := by
  simp [ratioEstimator_def]

/-- Regression-based through-the-origin least-squares airborne fraction estimator
$\hat{\alpha}_2 = \left(\sum_{t=1}^T E_t^2\right)^{-1} \sum_{t=1}^T E_t G_t$. -/
noncomputable def regressionEstimator (G E : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, (E t) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, E t * G t

/-- Definitional expansion of `regressionEstimator`. -/
theorem regressionEstimator_def (G E : ℕ → ℝ) (T : ℕ) :
    regressionEstimator G E T =
      (∑ t ∈ Finset.Icc 1 T, (E t) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, E t * G t := by rfl

@[simp]
theorem regressionEstimator_zero (G E : ℕ → ℝ) : regressionEstimator G E 0 = 0 := by
  simp [regressionEstimator_def]

/-- Ratio-model disturbance $u_t^{(1)} = G_t / E_t - \alpha$. -/
noncomputable def ratioResidual (G E : ℕ → ℝ) (α : ℝ) (t : ℕ) : ℝ :=
  G t / E t - α

/-- Definitional expansion of `ratioResidual`. -/
theorem ratioResidual_def (G E : ℕ → ℝ) (α : ℝ) (t : ℕ) :
    ratioResidual G E α t = G t / E t - α := by rfl

/-- Regression-model disturbance $u_t^{(2)} = G_t - \alpha E_t$. -/
def regressionResidual (G E : ℕ → ℝ) (α : ℝ) (t : ℕ) : ℝ :=
  G t - α * E t

/-- Definitional expansion of `regressionResidual`. -/
theorem regressionResidual_def (G E : ℕ → ℝ) (α : ℝ) (t : ℕ) :
    regressionResidual G E α t = G t - α * E t := by rfl

/-- Exact disturbance identity $u_t^{(1)} = u_t^{(2)} / E_t$ whenever $E_t \neq 0$. -/
@[simp, grind =]
theorem ratioResidual_eq_regressionResidual_div {G E : ℕ → ℝ} {t : ℕ} (hE : E t ≠ 0) (α : ℝ) :
    ratioResidual G E α t = regressionResidual G E α t / E t := by
  rw [ratioResidual_def, regressionResidual_def, sub_div, mul_div_cancel_right₀ α hE]

/-- Intercept-only least-squares objective $\sum_{t=1}^T (G_t / E_t - a)^2$ for the ratio model. -/
noncomputable def ratioObjective (G E : ℕ → ℝ) (T : ℕ) (a : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (G t / E t - a) ^ 2

/-- Definitional expansion of `ratioObjective`. -/
theorem ratioObjective_def (G E : ℕ → ℝ) (T : ℕ) (a : ℝ) :
    ratioObjective G E T a = ∑ t ∈ Finset.Icc 1 T, (G t / E t - a) ^ 2 := by rfl

/-- Orthogonal sum-of-squares decomposition for `ratioObjective` around `ratioEstimator` when
$0 < T$. -/
theorem ratioObjective_eq_add {G E : ℕ → ℝ} {T : ℕ} (hT : 0 < T) (a : ℝ) :
    ratioObjective G E T a =
      ratioObjective G E T (ratioEstimator G E T) +
        (T : ℝ) * (a - ratioEstimator G E T) ^ 2 := by
  set αhat := ratioEstimator G E T
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hsum_zero : ∑ t ∈ Finset.Icc 1 T, (G t / E t - αhat) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, αhat,
      ratioEstimator_def, mul_inv_cancel_left₀ hT_ne, sub_self]
  calc
    ratioObjective G E T a
        = ∑ t ∈ Finset.Icc 1 T, ((G t / E t - αhat) - (a - αhat)) ^ 2 :=
          Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (∑ t ∈ Finset.Icc 1 T, (G t / E t - αhat) ^ 2) -
          2 * (a - αhat) * (∑ t ∈ Finset.Icc 1 T, (G t / E t - αhat)) +
          (T : ℝ) * (a - αhat) ^ 2 := by
          have hexp : ∀ t ∈ Finset.Icc 1 T, ((G t / E t - αhat) - (a - αhat)) ^ 2 =
              ((G t / E t - αhat) ^ 2 - 2 * (a - αhat) * (G t / E t - αhat)) +
                (a - αhat) ^ 2 := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
    _ = ratioObjective G E T αhat + (T : ℝ) * (a - αhat) ^ 2 := by
          rw [hsum_zero, mul_zero, sub_zero, ratioObjective_def]

/-- Global least-squares optimality of `ratioEstimator` for `ratioObjective` over `ℝ`. -/
theorem isMinOn_ratioObjective (G E : ℕ → ℝ) (T : ℕ) :
    IsMinOn (ratioObjective G E T) Set.univ (ratioEstimator G E T) := by
  intro a _
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [ratioObjective_def]
  · change ratioObjective G E T (ratioEstimator G E T) ≤ ratioObjective G E T a
    rw [ratioObjective_eq_add hT a]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg _))

/-- Unique global least-squares minimizer characterization of `ratioEstimator` when $0 < T$. -/
theorem isMinOn_ratioObjective_iff {G E : ℕ → ℝ} {T : ℕ} (hT : 0 < T) (a : ℝ) :
    IsMinOn (ratioObjective G E T) Set.univ a ↔ a = ratioEstimator G E T := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ isMinOn_ratioObjective G E T⟩
  have hle : ratioObjective G E T a ≤ ratioObjective G E T (ratioEstimator G E T) :=
    ha (Set.mem_univ _)
  rw [ratioObjective_eq_add hT a] at hle
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsq_le : (a - ratioEstimator G E T) ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- An intercept-only specification (constant regressor) has coefficient of determination
`ProbabilityTheory.olsR2` equal to `0` whenever total sum of squares is nonzero. -/
theorem olsR2_const_zero {ι : Type*} [Fintype ι] (c : ℝ) {y : ι → ℝ}
    (hy : ProbabilityTheory.olsTSS y ≠ 0) :
    ProbabilityTheory.olsR2 (fun _ : ι ↦ c) y = 0 := by
  have hvar : ProbabilityTheory.sampleVariance (fun _ : ι ↦ c) = 0 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
    rcases isEmpty_or_nonempty ι with hI | hI
    · simp
    · have hmean : ProbabilityTheory.sampleMean (fun _ : ι ↦ c) = c := by
        rw [ProbabilityTheory.sampleMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      rw [hmean]
      simp
  have hslope : ProbabilityTheory.olsSlope (fun _ : ι ↦ c) y = 0 := by
    rw [ProbabilityTheory.olsSlope_def, hvar, div_zero]
  have hfit : ∀ i : ι, ProbabilityTheory.olsFitted (fun _ : ι ↦ c) y i =
      ProbabilityTheory.sampleMean y := fun i ↦ by
    simp [ProbabilityTheory.olsFitted_apply, ProbabilityTheory.olsPredict_apply,
      ProbabilityTheory.olsIntercept_def, hslope]
  have hrss : ProbabilityTheory.olsRSS (fun _ : ι ↦ c) y = ProbabilityTheory.olsTSS y := by
    rw [ProbabilityTheory.olsRSS_def, ProbabilityTheory.olsTSS_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ProbabilityTheory.olsResidual_apply, hfit i]
  rw [ProbabilityTheory.olsR2_def, hrss, div_self hy, sub_self]

/-- Sum-of-squares objective $\sum_{t=1}^T (G_t - a E_t)^2$ for regression through the origin. -/
def regressionObjective (G E : ℕ → ℝ) (T : ℕ) (a : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (G t - a * E t) ^ 2

/-- Definitional expansion of `regressionObjective`. -/
theorem regressionObjective_def (G E : ℕ → ℝ) (T : ℕ) (a : ℝ) :
    regressionObjective G E T a = ∑ t ∈ Finset.Icc 1 T, (G t - a * E t) ^ 2 := by rfl

@[simp]
theorem regressionObjective_nonneg (G E : ℕ → ℝ) (T : ℕ) (a : ℝ) :
    0 ≤ regressionObjective G E T a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact centering decomposition
$\hat{\alpha}_1 - \alpha = \frac{1}{T} \sum_{t=1}^T \frac{u_t^{(2)}}{E_t}$ when $0 < T$ and
$E_t \neq 0$ for every $t \in \{1, \dots, T\}$. -/
theorem ratioEstimator_sub_eq {G E : ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hE : ∀ t ∈ Finset.Icc 1 T, E t ≠ 0) (α : ℝ) :
    ratioEstimator G E T - α =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, regressionResidual G E α t / E t := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hcongr : ∑ t ∈ Finset.Icc 1 T, ratioResidual G E α t =
      ∑ t ∈ Finset.Icc 1 T, regressionResidual G E α t / E t :=
    Finset.sum_congr rfl fun t ht ↦ ratioResidual_eq_regressionResidual_div (hE t ht) α
  rw [ratioEstimator_def, ← hcongr]
  simp only [ratioResidual_def, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hT_ne, one_mul]

/-- Exact centering decomposition
$\hat{\alpha}_2 - \alpha = \left(\sum_{t=1}^T E_t^2\right)^{-1} \sum_{t=1}^T E_t u_t^{(2)}$
whenever $\sum_{t=1}^T E_t^2 \neq 0$. -/
theorem regressionEstimator_sub_eq {G E : ℕ → ℝ} {T : ℕ}
    (hE : ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 ≠ 0) (α : ℝ) :
    regressionEstimator G E T - α =
      (∑ t ∈ Finset.Icc 1 T, (E t) ^ 2)⁻¹ *
        ∑ t ∈ Finset.Icc 1 T, E t * regressionResidual G E α t := by
  rw [regressionEstimator_def]
  have hsum : ∑ t ∈ Finset.Icc 1 T, E t * regressionResidual G E α t =
      (∑ t ∈ Finset.Icc 1 T, E t * G t) - α * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 := by
    simp only [regressionResidual_def, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum, mul_sub, ← mul_assoc]
  have hinv_cancel :
      (∑ t ∈ Finset.Icc 1 T, (E t) ^ 2)⁻¹ * α * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 = α := by
    rw [mul_right_comm, inv_mul_cancel₀ hE, one_mul]
  rw [hinv_cancel]

private lemma sum_sq_eq_zero_iff_forall {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i) ^ 2 = 0) ↔ ∀ i ∈ s, f i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (f i)]
  simp only [sq_eq_zero_iff]

/-- Normal-equation orthogonality $\sum_{t=1}^T E_t \hat{u}_t = 0$ for the estimated least-squares
residuals $\hat{u}_t = G_t - \hat{\alpha}_2 E_t$. -/
@[simp]
theorem sum_mul_regressionResidual_regressionEstimator_eq_zero (G E : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, E t * regressionResidual G E (regressionEstimator G E T) t = 0 := by
  by_cases hE : ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 = 0
  · have hEt : ∀ t ∈ Finset.Icc 1 T, E t = 0 := (sum_sq_eq_zero_iff_forall _ E).mp hE
    exact Finset.sum_eq_zero fun t ht ↦ by rw [hEt t ht, zero_mul]
  · have hsub := regressionEstimator_sub_eq (G := G) hE (regressionEstimator G E T)
    rw [sub_self] at hsub
    rcases mul_eq_zero.mp hsub.symm with hinv | hzero
    · exact absurd (inv_eq_zero.mp hinv) hE
    · exact hzero

/-- Orthogonal sum-of-squares decomposition
$\sum_{t=1}^T (G_t - a E_t)^2 = \sum_{t=1}^T (G_t - \hat{\alpha}_2 E_t)^2 +
(a - \hat{\alpha}_2)^2 \sum_{t=1}^T E_t^2$. -/
theorem regressionObjective_eq_add (G E : ℕ → ℝ) (T : ℕ) (a : ℝ) :
    regressionObjective G E T a =
      regressionObjective G E T (regressionEstimator G E T) +
        (a - regressionEstimator G E T) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 := by
  set αhat := regressionEstimator G E T
  have hcross : ∑ t ∈ Finset.Icc 1 T, E t * (G t - αhat * E t) = 0 := by
    simpa only [regressionResidual_def] using
      sum_mul_regressionResidual_regressionEstimator_eq_zero G E T
  calc
    regressionObjective G E T a
        = ∑ t ∈ Finset.Icc 1 T, ((G t - αhat * E t) - (a - αhat) * E t) ^ 2 :=
          Finset.sum_congr rfl fun t _ ↦ by ring
    _ = ∑ t ∈ Finset.Icc 1 T, ((G t - αhat * E t) ^ 2 -
          2 * (a - αhat) * (E t * (G t - αhat * E t)) + (a - αhat) ^ 2 * (E t) ^ 2) :=
          Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (∑ t ∈ Finset.Icc 1 T, (G t - αhat * E t) ^ 2) -
          2 * (a - αhat) * (∑ t ∈ Finset.Icc 1 T, E t * (G t - αhat * E t)) +
          (a - αhat) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = regressionObjective G E T αhat +
          (a - αhat) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 := by
          rw [hcross, mul_zero, sub_zero, regressionObjective_def]

/-- Global least-squares optimality of `regressionEstimator` for `regressionObjective` over `ℝ`. -/
theorem isMinOn_regressionObjective (G E : ℕ → ℝ) (T : ℕ) :
    IsMinOn (regressionObjective G E T) Set.univ (regressionEstimator G E T) := by
  intro a _
  change regressionObjective G E T (regressionEstimator G E T) ≤ regressionObjective G E T a
  rw [regressionObjective_eq_add G E T a]
  exact le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Unique global least-squares minimizer characterization when $\sum_{t=1}^T E_t^2 \neq 0$. -/
theorem isMinOn_regressionObjective_iff {G E : ℕ → ℝ} {T : ℕ}
    (hE : ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 ≠ 0) (a : ℝ) :
    IsMinOn (regressionObjective G E T) Set.univ a ↔ a = regressionEstimator G E T := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ isMinOn_regressionObjective G E T⟩
  have hle : regressionObjective G E T a ≤
      regressionObjective G E T (regressionEstimator G E T) :=
    ha (Set.mem_univ _)
  rw [regressionObjective_eq_add G E T a] at hle
  have hprod_le : (a - regressionEstimator G E T) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 ≤ 0 := by
    linarith
  have hprod_nonneg :
      0 ≤ (a - regressionEstimator G E T) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases mul_eq_zero.mp (le_antisymm hprod_le hprod_nonneg) with hsq | hsum
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · exact absurd hsum hE

/-- When $E_t$ has zero sample sum over $\{1, \dots, T\}$ ($0 < T$), `regressionEstimator G E T`
coincides with `ProbabilityTheory.olsSlope` on `Fin T`. -/
theorem regressionEstimator_eq_olsSlope_of_sum_eq_zero {G E : ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hmean : ∑ t ∈ Finset.Icc 1 T, E t = 0) :
    regressionEstimator G E T =
      ProbabilityTheory.olsSlope (fun i : Fin T ↦ E (i.1 + 1)) (fun i : Fin T ↦ G (i.1 + 1)) := by
  have hIcc : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 T, f t = ∑ i : Fin T, f (i.1 + 1) := by
    intro f
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1)) T, ← Nat.Ico_zero_eq_range]
    have hset : Finset.Icc 1 T = (Finset.Ico 0 T).image (· + 1) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨t - 1, ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩
        omega
    rw [hset, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hE_fin : ∑ i : Fin T, E (i.1 + 1) = 0 := (hIcc E).symm.trans hmean
  have hμE : ProbabilityTheory.sampleMean (fun i : Fin T ↦ E (i.1 + 1)) = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, hE_fin, zero_div]
  have hcov : ProbabilityTheory.sampleCovariance
      (fun i : Fin T ↦ E (i.1 + 1)) (fun i : Fin T ↦ G (i.1 + 1)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, E t * G t := by
    rw [ProbabilityTheory.sampleCovariance_def, hμE]
    simp only [Fintype.card_fin, sub_zero]
    have hsplit : ∑ i : Fin T, E (i.1 + 1) *
        (G (i.1 + 1) - ProbabilityTheory.sampleMean fun j : Fin T ↦ G (j.1 + 1)) =
        ∑ i : Fin T, E (i.1 + 1) * G (i.1 + 1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hE_fin, zero_mul, sub_zero]
    rw [hsplit, ← hIcc (fun t ↦ E t * G t), div_eq_inv_mul]
  have hvar : ProbabilityTheory.sampleVariance (fun i : Fin T ↦ E (i.1 + 1)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hμE]
    simp only [Fintype.card_fin, sub_zero]
    rw [← hIcc (fun t ↦ (E t) ^ 2), div_eq_inv_mul]
  rw [ProbabilityTheory.olsSlope_def, hcov, hvar, regressionEstimator_def]
  field_simp [hT_ne]

/-- Finite-sample efficiency of `regressionEstimator` over `ratioEstimator` for independent
homoskedastic regression disturbances $u_t$ and nonzero deterministic emissions $E_1, \dots, E_T$:
$\mathrm{Var}(\hat{\alpha}_2) \le \mathrm{Var}(\hat{\alpha}_1)$. -/
theorem variance_regressionEstimator_le_variance_ratioEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {E : ℕ → ℝ} {α σSq : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hE : ∀ t ∈ Finset.Icc 1 T, E t ≠ 0)
    (hu_indep : iIndepFun u P)
    (hu_L2 : ∀ t ∈ Finset.Icc 1 T, MemLp (u t) 2 P)
    (hu_var : ∀ t ∈ Finset.Icc 1 T, Var[u t; P] = σSq) :
    Var[fun ω ↦ regressionEstimator (fun t ↦ α * E t + u t ω) E T; P] ≤
      Var[fun ω ↦ ratioEstimator (fun t ↦ α * E t + u t ω) E T; P] := by
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hσ_nonneg : 0 ≤ σSq := hu_var 1 h1_mem ▸ variance_nonneg (u 1) P
  have hsum_pos : 0 < ∑ t ∈ Finset.Icc 1 T, (E t) ^ 2 :=
    Finset.sum_pos' (fun t _ ↦ sq_nonneg (E t)) ⟨1, h1_mem, sq_pos_of_ne_zero (hE 1 h1_mem)⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hreg_eq : (fun ω ↦ regressionEstimator (fun t ↦ α * E t + u t ω) E T) =
      fun ω ↦ α + ∑ t ∈ Finset.Icc 1 T,
        ((∑ s ∈ Finset.Icc 1 T, (E s) ^ 2)⁻¹ * E t) * u t ω := by
    ext ω
    have hsub := regressionEstimator_sub_eq
      (G := fun t ↦ α * E t + u t ω) (E := E) hsum_pos.ne' α
    have hres : ∑ t ∈ Finset.Icc 1 T,
        E t * regressionResidual (fun s ↦ α * E s + u s ω) E α t =
        ∑ t ∈ Finset.Icc 1 T, E t * u t ω :=
      Finset.sum_congr rfl fun t _ ↦ by rw [regressionResidual_def]; ring
    have hmul : ∑ t ∈ Finset.Icc 1 T,
        (∑ s ∈ Finset.Icc 1 T, (E s) ^ 2)⁻¹ * (E t * u t ω) =
        ∑ t ∈ Finset.Icc 1 T, ((∑ s ∈ Finset.Icc 1 T, (E s) ^ 2)⁻¹ * E t) * u t ω :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hres, Finset.mul_sum, hmul] at hsub
    linarith
  have hrat_eq : (fun ω ↦ ratioEstimator (fun t ↦ α * E t + u t ω) E T) =
      fun ω ↦ α + ∑ t ∈ Finset.Icc 1 T, ((T : ℝ)⁻¹ * (E t)⁻¹) * u t ω := by
    ext ω
    have hsub := ratioEstimator_sub_eq
      (G := fun t ↦ α * E t + u t ω) (E := E) hT hE α
    have hres : ∑ t ∈ Finset.Icc 1 T,
        regressionResidual (fun s ↦ α * E s + u s ω) E α t / E t =
        ∑ t ∈ Finset.Icc 1 T, (E t)⁻¹ * u t ω :=
      Finset.sum_congr rfl fun t _ ↦ by rw [regressionResidual_def]; ring
    have hmul : ∑ t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ * ((E t)⁻¹ * u t ω) =
        ∑ t ∈ Finset.Icc 1 T, ((T : ℝ)⁻¹ * (E t)⁻¹) * u t ω :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hres, Finset.mul_sum, hmul] at hsub
    linarith
  have hvar_reg : Var[fun ω ↦ regressionEstimator (fun t ↦ α * E t + u t ω) E T; P] =
      σSq * (∑ t ∈ Finset.Icc 1 T, (E t) ^ 2)⁻¹ := by
    rw [hreg_eq, variance_const_add (Finset.aestronglyMeasurable_fun_sum _ fun t ht ↦
        (hu_L2 t ht).aestronglyMeasurable.const_mul _) α, ← Finset.sum_fn,
      IndepFun.variance_sum (fun t ht ↦ (hu_L2 t ht).const_mul _)
        (fun i _ j _ hij ↦ (hu_indep.indepFun hij).comp
          (continuous_const_mul _).measurable (continuous_const_mul _).measurable)]
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        Var[fun ω ↦ ((∑ s ∈ Finset.Icc 1 T, (E s) ^ 2)⁻¹ * E t) * u t ω; P] =
          (σSq * ((∑ s ∈ Finset.Icc 1 T, (E s) ^ 2)⁻¹) ^ 2) * (E t) ^ 2 :=
      fun t ht ↦ by rw [variance_const_mul, hu_var t ht]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    field_simp [hsum_pos.ne']
  have hvar_rat : Var[fun ω ↦ ratioEstimator (fun t ↦ α * E t + u t ω) E T; P] =
      σSq * ((T : ℝ)⁻¹ ^ 2 * ∑ t ∈ Finset.Icc 1 T, ((E t) ^ 2)⁻¹) := by
    rw [hrat_eq, variance_const_add (Finset.aestronglyMeasurable_fun_sum _ fun t ht ↦
        (hu_L2 t ht).aestronglyMeasurable.const_mul _) α, ← Finset.sum_fn,
      IndepFun.variance_sum (fun t ht ↦ (hu_L2 t ht).const_mul _)
        (fun i _ j _ hij ↦ (hu_indep.indepFun hij).comp
          (continuous_const_mul _).measurable (continuous_const_mul _).measurable)]
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        Var[fun ω ↦ ((T : ℝ)⁻¹ * (E t)⁻¹) * u t ω; P] =
          (σSq * (T : ℝ)⁻¹ ^ 2) * ((E t) ^ 2)⁻¹ :=
      fun t ht ↦ by rw [variance_const_mul, hu_var t ht]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]
  rw [hvar_reg, hvar_rat]
  refine mul_le_mul_of_nonneg_left ?_ hσ_nonneg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) E (fun t ↦ (E t)⁻¹)
  have hones : ∑ t ∈ Finset.Icc 1 T, E t * (E t)⁻¹ = (T : ℝ) := by
    have h1 : ∑ t ∈ Finset.Icc 1 T, E t * (E t)⁻¹ = ∑ _t ∈ Finset.Icc 1 T, (1 : ℝ) :=
      Finset.sum_congr rfl fun t ht ↦ mul_inv_cancel₀ (hE t ht)
    rw [h1, Finset.sum_const, show (Finset.Icc 1 T).card = T by simp, nsmul_eq_mul, mul_one]
  have hinv_sq : ∑ t ∈ Finset.Icc 1 T, ((E t)⁻¹) ^ 2 = ∑ t ∈ Finset.Icc 1 T, ((E t) ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ inv_pow _ 2
  rw [hones, hinv_sq] at hcs
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hT_pos)]
  exact (inv_mul_le_iff₀ hsum_pos).mpr (by linarith)

end CoreEstimators

/-! ### Covariate Models Including ENSO and Volcanic Activity -/

section CovariateModels

/-- Total anthropogenic $\mathrm{CO}_2$ emissions $E_t = E_t^{\mathrm{FF}} + E_t^{\mathrm{LULCC}}$
as the sum of fossil-fuel and land-use / land-cover change emissions. -/
def totalEmissions (eff elulcc : ℕ → ℝ) (t : ℕ) : ℝ :=
  eff t + elulcc t

/-- Definitional expansion of `totalEmissions`. -/
theorem totalEmissions_def (eff elulcc : ℕ → ℝ) (t : ℕ) :
    totalEmissions eff elulcc t = eff t + elulcc t := by rfl

@[simp]
theorem totalEmissions_apply (eff elulcc : ℕ → ℝ) (t : ℕ) :
    totalEmissions eff elulcc t = eff t + elulcc t := by rfl

/-- Three-column design matrix $[1, \mathrm{ENSO}_t, \mathrm{VAI}_t]$ for the ratio regression
model $G_t / E_t = \alpha + \tilde{\gamma}_1 \mathrm{ENSO}_t + \tilde{\gamma}_2 \mathrm{VAI}_t +
u_t^{(3)}$. -/
def covariateRatioDesign (ENSO VAI : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => 1
    | 1 => ENSO (i.1 + 1)
    | 2 => VAI (i.1 + 1)

@[simp]
theorem covariateRatioDesign_apply_zero (ENSO VAI : ℕ → ℝ) (T : ℕ) (i : Fin T) :
    covariateRatioDesign ENSO VAI T i 0 = 1 := by rfl

@[simp]
theorem covariateRatioDesign_apply_one (ENSO VAI : ℕ → ℝ) (T : ℕ) (i : Fin T) :
    covariateRatioDesign ENSO VAI T i 1 = ENSO (i.1 + 1) := by rfl

@[simp]
theorem covariateRatioDesign_apply_two (ENSO VAI : ℕ → ℝ) (T : ℕ) (i : Fin T) :
    covariateRatioDesign ENSO VAI T i 2 = VAI (i.1 + 1) := by rfl

/-- Three-column design matrix $[E_t, \mathrm{ENSO}_t, \mathrm{VAI}_t]$ for the regression model
$G_t = \alpha E_t + \gamma_1 \mathrm{ENSO}_t + \gamma_2 \mathrm{VAI}_t + u_t^{(4)}$. -/
def covariateRegressionDesign (E ENSO VAI : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => E (i.1 + 1)
    | 1 => ENSO (i.1 + 1)
    | 2 => VAI (i.1 + 1)

@[simp]
theorem covariateRegressionDesign_apply_zero (E ENSO VAI : ℕ → ℝ) (T : ℕ) (i : Fin T) :
    covariateRegressionDesign E ENSO VAI T i 0 = E (i.1 + 1) := by rfl

@[simp]
theorem covariateRegressionDesign_apply_one (E ENSO VAI : ℕ → ℝ) (T : ℕ) (i : Fin T) :
    covariateRegressionDesign E ENSO VAI T i 1 = ENSO (i.1 + 1) := by rfl

@[simp]
theorem covariateRegressionDesign_apply_two (E ENSO VAI : ℕ → ℝ) (T : ℕ) (i : Fin T) :
    covariateRegressionDesign E ENSO VAI T i 2 = VAI (i.1 + 1) := by rfl

/-- Least-squares airborne fraction estimator $\hat{\alpha}_3$ from the ratio model controlling
for ENSO and volcanic activity. -/
noncomputable def covariateRatioEstimate (G E ENSO VAI : ℕ → ℝ) (T : ℕ) : ℝ :=
  ProbabilityTheory.multipleOlsEstimate
    (covariateRatioDesign ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1) / E (i.1 + 1)) 0

/-- Least-squares airborne fraction estimator $\hat{\alpha}_4$ from the regression model
controlling for ENSO and volcanic activity. -/
noncomputable def covariateRegressionEstimate (G E ENSO VAI : ℕ → ℝ) (T : ℕ) : ℝ :=
  ProbabilityTheory.multipleOlsEstimate
    (covariateRegressionDesign E ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1)) 0

/-- Definitional expansion of `covariateRatioEstimate`. -/
theorem covariateRatioEstimate_def (G E ENSO VAI : ℕ → ℝ) (T : ℕ) :
    covariateRatioEstimate G E ENSO VAI T =
      ProbabilityTheory.multipleOlsEstimate
        (covariateRatioDesign ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1) / E (i.1 + 1)) 0 := by rfl

/-- Definitional expansion of `covariateRegressionEstimate`. -/
theorem covariateRegressionEstimate_def (G E ENSO VAI : ℕ → ℝ) (T : ℕ) :
    covariateRegressionEstimate G E ENSO VAI T =
      ProbabilityTheory.multipleOlsEstimate
        (covariateRegressionDesign E ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1)) 0 := by rfl

/-- Under full column rank of `covariateRatioDesign ENSO VAI T`, any global minimizer of the
covariate ratio sum-of-squares objective has intercept coordinate equal to
`covariateRatioEstimate G E ENSO VAI T`. -/
theorem covariateRatioEstimate_isMinOn {G E ENSO VAI : ℕ → ℝ} {T : ℕ}
    (hinj : Function.Injective (covariateRatioDesign ENSO VAI T).mulVec)
    {β : Fin 3 → ℝ}
    (hmin : IsMinOn
      (ProbabilityTheory.olsObjective
        (covariateRatioDesign ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1) / E (i.1 + 1)))
      Set.univ β) :
    β 0 = covariateRatioEstimate G E ENSO VAI T := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix (covariateRatioDesign ENSO VAI T)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective
      (covariateRatioDesign ENSO VAI T)).mpr hinj
  have hβ := (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    hdet (fun i : Fin T ↦ G (i.1 + 1) / E (i.1 + 1)) β).mp hmin
  rw [hβ, covariateRatioEstimate_def]

/-- Under full column rank of `covariateRegressionDesign E ENSO VAI T`, any global minimizer of
the covariate regression sum-of-squares objective has first coordinate equal to
`covariateRegressionEstimate G E ENSO VAI T`. -/
theorem covariateRegressionEstimate_isMinOn {G E ENSO VAI : ℕ → ℝ} {T : ℕ}
    (hinj : Function.Injective (covariateRegressionDesign E ENSO VAI T).mulVec)
    {β : Fin 3 → ℝ}
    (hmin : IsMinOn
      (ProbabilityTheory.olsObjective
        (covariateRegressionDesign E ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1)))
      Set.univ β) :
    β 0 = covariateRegressionEstimate G E ENSO VAI T := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix (covariateRegressionDesign E ENSO VAI T)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective
      (covariateRegressionDesign E ENSO VAI T)).mpr hinj
  have hβ := (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    hdet (fun i : Fin T ↦ G (i.1 + 1)) β).mp hmin
  rw [hβ, covariateRegressionEstimate_def]

/-- Including ENSO and volcanic-activity covariates under full column rank never increases the
residual sum of squares relative to `regressionObjective` at `regressionEstimator`. -/
theorem olsObjective_covariateRegression_le {G E ENSO VAI : ℕ → ℝ} {T : ℕ}
    (hinj : Function.Injective (covariateRegressionDesign E ENSO VAI T).mulVec) :
    ProbabilityTheory.olsObjective (covariateRegressionDesign E ENSO VAI T)
        (fun i : Fin T ↦ G (i.1 + 1))
        (ProbabilityTheory.multipleOlsEstimate
          (covariateRegressionDesign E ENSO VAI T) (fun i : Fin T ↦ G (i.1 + 1))) ≤
      regressionObjective G E T (regressionEstimator G E T) := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix (covariateRegressionDesign E ENSO VAI T)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective
      (covariateRegressionDesign E ENSO VAI T)).mpr hinj
  let β₀ : Fin 3 → ℝ := ![regressionEstimator G E T, 0, 0]
  refine (ProbabilityTheory.olsObjective_multipleOlsEstimate_le hdet
    (fun i : Fin T ↦ G (i.1 + 1)) β₀).trans_eq ?_
  have hmul : ∀ i : Fin T, (covariateRegressionDesign E ENSO VAI T *ᵥ β₀) i =
      regressionEstimator G E T * E (i.1 + 1) := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, β₀, mul_comm]
  simp_rw [ProbabilityTheory.olsObjective_def, hmul, regressionObjective_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (G (k + 1) - regressionEstimator G E T * E (k + 1)) ^ 2) T,
    ← Nat.Ico_zero_eq_range]
  have hset : Finset.Icc 1 T = (Finset.Ico 0 T).image (· + 1) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨t - 1, ⟨Nat.zero_le _, by omega⟩, by omega⟩,
      by rintro ⟨k, ⟨_, _⟩, rfl⟩; omega⟩
  rw [hset, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]

end CovariateModels

/-! ### Cointegration, Variance Estimator, Emissions Random Walk, and Skorokhod Partial Sums -/

section CointegratedProcess

/-- Formal cointegration relation between two positive-time series $(G_t)_{t \ge 1}$ and
$(E_t)_{t \ge 1}$ with cointegrating slope $\alpha \in \mathbb{R}$: both $(G_t)_{t \ge 1}$ and
$(E_t)_{t \ge 1}$ are non-stationary under `P`, while the regression disturbance
$u_t = G_t - \alpha E_t$ ($t \ge 1$) is strictly stationary under `P`. -/
def IsCointegratedWith {Ω : Type*} [MeasurableSpace Ω]
    (G E : ℕ → Ω → ℝ) (α : ℝ) (P : Measure Ω) : Prop :=
  ¬ ProbabilityTheory.IsStationaryProcess (fun k ω ↦ G (k + 1) ω) P ∧
    ¬ ProbabilityTheory.IsStationaryProcess (fun k ω ↦ E (k + 1) ω) P ∧
    ProbabilityTheory.IsStationaryProcess
      (fun k ω ↦ regressionResidual (fun t ↦ G t ω) (fun t ↦ E t ω) α (k + 1)) P

/-- Definitional expansion of `IsCointegratedWith`. -/
theorem isCointegratedWith_def {Ω : Type*} [MeasurableSpace Ω]
    (G E : ℕ → Ω → ℝ) (α : ℝ) (P : Measure Ω) :
    IsCointegratedWith G E α P ↔
      ¬ ProbabilityTheory.IsStationaryProcess (fun k ω ↦ G (k + 1) ω) P ∧
        ¬ ProbabilityTheory.IsStationaryProcess (fun k ω ↦ E (k + 1) ω) P ∧
        ProbabilityTheory.IsStationaryProcess
          (fun k ω ↦ regressionResidual (fun t ↦ G t ω) (fun t ↦ E t ω) α (k + 1)) P := by
  rfl

/-- Least-squares variance estimator
$\widehat{\mathrm{Var}}(\hat{\alpha}_2) =
\left(\sum_{t=1}^T z_t^2\right)^{-1} T^{-1} \sum_{t=1}^T (y_t - \hat{\alpha}_2 z_t)^2$. -/
noncomputable def regressionVarianceEstimate (y z : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, (z t) ^ 2)⁻¹ *
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (y t - regressionEstimator y z T * z t) ^ 2)

/-- Definitional expansion of `regressionVarianceEstimate`. -/
theorem regressionVarianceEstimate_def (y z : ℕ → ℝ) (T : ℕ) :
    regressionVarianceEstimate y z T =
      (∑ t ∈ Finset.Icc 1 T, (z t) ^ 2)⁻¹ *
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (y t - regressionEstimator y z T * z t) ^ 2) := by
  rfl

/-- Nonnegativity of `regressionVarianceEstimate`. -/
@[simp]
theorem regressionVarianceEstimate_nonneg (y z : ℕ → ℝ) (T : ℕ) :
    0 ≤ regressionVarianceEstimate y z T := by
  rw [regressionVarianceEstimate_def]
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Stochastic-trend random-walk component $x_t(\omega) = \sum_{\tau=1}^t \xi_\tau(\omega)$
with $x_0(\omega) = 0$. -/
def randomWalkLevel {Ω : Type*} (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ τ ∈ Finset.Icc 1 t, ξ τ ω

/-- Definitional expansion of `randomWalkLevel`. -/
theorem randomWalkLevel_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    randomWalkLevel ξ t ω = ∑ τ ∈ Finset.Icc 1 t, ξ τ ω := by rfl

/-- Initial value $x_0(\omega) = 0$ of `randomWalkLevel`. -/
@[simp, grind =]
theorem randomWalkLevel_zero {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    randomWalkLevel ξ 0 ω = 0 := by
  simp [randomWalkLevel_def]

/-- One-step recursion $x_{t+1}(\omega) = x_t(\omega) + \xi_{t+1}(\omega)$ of `randomWalkLevel`. -/
@[simp, grind =]
theorem randomWalkLevel_succ {Ω : Type*} (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    randomWalkLevel ξ (t + 1) ω = randomWalkLevel ξ t ω + ξ (t + 1) ω := by
  rw [randomWalkLevel_def, randomWalkLevel_def, show Finset.Icc 1 (t + 1) =
    insert (t + 1) (Finset.Icc 1 t) by ext τ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

/-- Counterexample to the literal summand index on line 641 of Section S1
($\sum_{\tau=1}^t \xi_t$ with summand $\xi_t$ instead of $\xi_\tau$): there exists a sequence
$\xi : \mathbb{N} \to \mathbb{R}$ for which the literal expression $x^{\mathrm{lit}}_t =
\sum_{\tau=1}^t \xi_t$ violates the random-walk increment relation
$x^{\mathrm{lit}}_2 - x^{\mathrm{lit}}_1 = \xi_2$. -/
theorem randomWalkLevel_literal_typo_counterexample :
    ∃ ξ : ℕ → ℝ,
      (∑ _τ ∈ Finset.Icc 1 2, ξ 2) - (∑ _τ ∈ Finset.Icc 1 1, ξ 1) ≠ ξ 2 :=
  ⟨fun k ↦ if k = 1 then 1 else 0, by norm_num⟩

/-- Random-walk-with-drift emissions trajectory
$z_t(\omega) = z_0 + b t + x_t(\omega)$. -/
def driftEmissionLevel {Ω : Type*} (z₀ b : ℝ) (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  z₀ + b * (t : ℝ) + randomWalkLevel ξ t ω

/-- Definitional expansion of `driftEmissionLevel`. -/
theorem driftEmissionLevel_def {Ω : Type*} (z₀ b : ℝ) (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    driftEmissionLevel z₀ b ξ t ω = z₀ + b * (t : ℝ) + randomWalkLevel ξ t ω := by rfl

@[simp, grind =]
theorem driftEmissionLevel_zero {Ω : Type*} (z₀ b : ℝ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    driftEmissionLevel z₀ b ξ 0 ω = z₀ := by
  simp [driftEmissionLevel_def]

/-- Equivalence between the level equation $z_t = z_0 + b t + x_t$ and the first-difference
equation $\Delta z_{t+1} = z_{t+1} - z_t = b + \xi_{t+1}$. -/
@[simp, grind =]
theorem driftEmissionLevel_succ_sub {Ω : Type*} (z₀ b : ℝ) (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    driftEmissionLevel z₀ b ξ (t + 1) ω - driftEmissionLevel z₀ b ξ t ω =
      b + ξ (t + 1) ω := by
  simp only [driftEmissionLevel_def, randomWalkLevel_succ, Nat.cast_add_one]
  ring

/-- Normalized càdlàg partial-sum process
$B_n(r) = n^{-1/2} \sum_{i=1}^{\lfloor n r \rfloor} X_i$ in `ProbabilityTheory.SkorokhodD01`
for $r \in [0, 1]$. -/
noncomputable def cadlagPartialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ProbabilityTheory.SkorokhodD01 :=
  ProbabilityTheory.flatRightInterpD01
    (fun k ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 k, X i ω) n

/-- Definitional expansion of `cadlagPartialSum`. -/
theorem cadlagPartialSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cadlagPartialSum X n ω =
      ProbabilityTheory.flatRightInterpD01
        (fun k ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 k, X i ω) n := by
  rfl

@[simp, grind =]
theorem cadlagPartialSum_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (r : I) :
    cadlagPartialSum X n ω r =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 ⌊(n : ℝ) * (r : ℝ)⌋₊, X i ω := by
  rfl

theorem cadlagPartialSum_zero_right {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cadlagPartialSum X n ω 0 = 0 := by
  simp [cadlagPartialSum_apply]

theorem cadlagPartialSum_one_right {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cadlagPartialSum X n ω 1 = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 n, X i ω := by
  simp [cadlagPartialSum_apply]

/-- Borel measurability of `cadlagPartialSum X n` into `ProbabilityTheory.SkorokhodD01`. -/
theorem measurable_cadlagPartialSum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i)) :
    Measurable (cadlagPartialSum X n) := by
  refine ProbabilityTheory.measurable_flatRightInterpD01 fun k hk ↦ ?_
  exact (Finset.measurable_sum (Finset.Icc 1 k) fun i hi ↦
    hX i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans hk⟩)).const_mul _

/-- Almost-everywhere measurability of `cadlagPartialSum X n` into
`ProbabilityTheory.SkorokhodD01`. -/
theorem aemeasurable_cadlagPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i ∈ Finset.Icc 1 n, AEMeasurable (X i) P) :
    AEMeasurable (cadlagPartialSum X n) P := by
  refine ProbabilityTheory.aemeasurable_flatRightInterpD01 fun k hk ↦ ?_
  exact (Finset.aemeasurable_fun_sum (Finset.Icc 1 k) fun i hi ↦
    hX i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans hk⟩)).const_mul _

end CointegratedProcess

end Papers.arxiv_2311_01053

end
