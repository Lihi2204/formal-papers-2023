module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2311_16693.AcceptanceSamplingPlan
public import Papers.arxiv_2311_16693.BayesianEstimators
public import Papers.arxiv_2311_16693.ChildsExactMoments
public import Papers.arxiv_2311_16693.HybridCensoring

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Delta-Method Normal Approximations and $P_1, P_2$ Optimization Plans

Formalization of the delta-method normal approximations for the SEL and Linex Bayesian estimators
and optimization problems $P_1, P_2$ from Section 3 (Eqs. (19)--(34)) of Mathai and Kumar
(`main.tex`, `arXiv:2311.16693v1`).

## Main declarations

* **Transformations & bridge** (Eqs. (19)--(22)): `Papers.arxiv_2311_16693.selTransform`,
  `selTransformDeriv`, `hasDerivAt_selTransform`, `linexTransform`, `linexTransformDeriv`,
  `hasDerivAt_linexTransform`, `hybridSelEstimate`, `hybridLinexEstimate`.
* **Delta-method approximations & convergence** (Eqs. (19)--(22)):
  `Papers.arxiv_2311_16693.selApproxMean`, `selApproxVar`, `selApproxLaw`, `linexApproxMean`,
  `linexApproxVar`, `linexApproxLaw`, `map_selTransform_gaussianReal`,
  `map_linexLinearization_gaussianReal`, `tendstoInProb_deltaMethod_of_hasDerivAt`,
  `tendsto_selTransform_deltaMethod_inProb`, `tendsto_linexTransform_deltaMethod_inProb`,
  `tendsto_linexTransform_deltaMethod_inProb_of_gaussian`,
  `tendstoInDistribution_deltaMethod_of_hasDerivAt`,
  `tendsto_linexTransform_deltaMethod_inDistribution`.
* **Plans $P_1, P_2$** (Eqs. (26)--(28), (32)--(34)): `Papers.arxiv_2311_16693.IsFeasibleSELPlan`,
  `selExpectedTestingCost`, `isFeasibleSELPlan_iff_stdCdf`,
  `no_minimizer_selPlan_of_interior_single_threshold`, `exists_minimizer_nat_selPlan`,
  `IsFeasibleLinexPlan`, `linexExpectedTestingCost`, `isFeasibleLinexPlan_iff_stdCdf`,
  `no_minimizer_linexPlan_of_interior_single_threshold`, `exists_minimizer_nat_linexPlan`.
* **Erratum separation & non-vacuity**: `Papers.arxiv_2311_16693.erratum_random_D_sel_not_affine`,
  `exists_same_condMLE_ne_random_selHybridEstimate`, `childsMleVar_two_one_pos`,
  `exists_nonvacuous_selPlan_witness`, `exists_nonvacuous_linexPlan_witness`.

## Source correspondence

From `main.tex` (Section 3, lines 242--398):
* Eqs. (19)--(20): `selTransform`, `selTransformDeriv`,
  `hasDerivAt_selTransform`, `selApproxMean`, `selApproxVar`, `selApproxLaw`,
  `map_selTransform_gaussianReal`.
* Eqs. (21)--(22): `linexTransform`, `linexTransformDeriv`,
  `hasDerivAt_linexTransform`, `linexApproxMean`, `linexApproxVar`, `linexApproxLaw`,
  `map_linexLinearization_gaussianReal`, `tendsto_linexTransform_deltaMethod_inProb`,
  `tendsto_linexTransform_deltaMethod_inDistribution`.
* Eqs. (26)--(28) (`\label{eq26}`--`\label{eq28}`): `IsFeasibleSELPlan`, `selExpectedTestingCost`,
  `isFeasibleSELPlan_iff_stdCdf`, `no_minimizer_selPlan_of_interior_single_threshold`,
  `exists_minimizer_nat_selPlan`.
* Eqs. (32)--(34) (`\label{eq32}`--`\label{eq34}`): `IsFeasibleLinexPlan`,
  `linexExpectedTestingCost`, `isFeasibleLinexPlan_iff_stdCdf`,
  `no_minimizer_linexPlan_of_interior_single_threshold`, `exists_minimizer_nat_linexPlan`.

## Formalization Notes

1. Section 3.1 (`lines 242--266`, Eqs. (19)--(22)) treats `\mathcal{D}` as fixed in `U_1`, `U_2`,
   whereas Section 2 (`line 97`, Eqs. (9), (14)) defines `\mathcal{D}` as the random failure count
   prior to `\mathcal{T}^*`. For `d₁ ≠ d₂`, `selTransform` depends genuinely on `d`
   (`erratum_random_D_sel_not_affine`), and positive samples can share `hybridExpCondMLE` while
   having distinct `hybridFailureCount` (`exists_same_condMLE_ne_random_selHybridEstimate`). -/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_16693

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Estimator Transformations $U_1, U_2$, Derivatives, and Hybrid-Censoring Bridge -/

section EstimatorTransformations

/-- Univariate SEL transformation `U₁(y) = (d * y + a) / (d + b - 1)` (Eq. (19)). -/
def selTransform (d a b y : ℝ) : ℝ := selHybridEstimate d a b y
/-- Definitional expansion of `Papers.arxiv_2311_16693.selTransform`. -/
theorem selTransform_def (d a b y : ℝ) : selTransform d a b y = selHybridEstimate d a b y := rfl
/-- Closed rational expression `(d * y + a) / (d + b - 1)` for `selTransform`. -/
theorem selTransform_eq (d a b y : ℝ) :
    selTransform d a b y = (d * y + a) / (d + b - 1) := selHybridEstimate_def d a b y

/-- Exact derivative `U₁'(y) = d / (d + b - 1)` of `selTransform` (Eq. (20)). -/
def selTransformDeriv (d b : ℝ) : ℝ := d / (d + b - 1)
/-- Definitional expansion of `Papers.arxiv_2311_16693.selTransformDeriv`. -/
theorem selTransformDeriv_def (d b : ℝ) : selTransformDeriv d b = d / (d + b - 1) := rfl
/-- Affine decomposition `a / (d + b - 1) + selTransformDeriv d b * y` of `selTransform`. -/
theorem selTransform_eq_affine (d a b y : ℝ) :
    selTransform d a b y = a / (d + b - 1) + selTransformDeriv d b * y := by
  rw [selTransform_eq, selTransformDeriv_def]; ring

/-- `selTransform d a b` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_selTransform (d a b : ℝ) : Measurable (selTransform d a b) := by
  rw [show selTransform d a b = fun y ↦ a / (d + b - 1) + selTransformDeriv d b * y from
    funext (selTransform_eq_affine d a b)]
  fun_prop

/-- Exact derivative of `selTransform d a b` at any `y : ℝ` (Eq. (20)). -/
theorem hasDerivAt_selTransform (d a b y : ℝ) :
    HasDerivAt (selTransform d a b) (selTransformDeriv d b) y := by
  rw [show selTransform d a b = fun t ↦ a / (d + b - 1) + selTransformDeriv d b * t from
    funext (selTransform_eq_affine d a b)]
  simpa using ((hasDerivAt_id y).const_mul (selTransformDeriv d b)).const_add (a / (d + b - 1))

/-- Univariate Linex transformation `U₂(y)` from Lindley's approximation (Eq. (21)). -/
def linexTransform (d a b c y : ℝ) : ℝ := lindleyLinexEstimate d a b c y
/-- Definitional expansion of `Papers.arxiv_2311_16693.linexTransform`. -/
theorem linexTransform_def (d a b c y : ℝ) :
    linexTransform d a b c y = lindleyLinexEstimate d a b c y := rfl
/-- Closed logarithmic expression for `linexTransform`. -/
theorem linexTransform_eq (d a b c y : ℝ) :
    linexTransform d a b c y =
      y - (1 / c) * Real.log (1 + (c / (2 * d)) * (c * y ^ 2 - 2 * a + 2 * y * (b - 1))) :=
  lindleyLinexEstimate_def d a b c y

/-- `linexTransform d a b c` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_linexTransform (d a b c : ℝ) : Measurable (linexTransform d a b c) := by
  rw [show linexTransform d a b c = fun y ↦
      y - (1 / c) * Real.log (1 + (c / (2 * d)) * (c * y ^ 2 - 2 * a + 2 * y * (b - 1))) from
    funext (linexTransform_eq d a b c)]
  fun_prop

/-- Exact derivative `U₂'(y)` of `linexTransform` (Eq. (22)). -/
def linexTransformDeriv (d a b c y : ℝ) : ℝ :=
  1 - (2 * c * y + 2 * b - 2) / (2 * d + c * (c * y ^ 2 - 2 * a + 2 * y * (b - 1)))
/-- Definitional expansion of `Papers.arxiv_2311_16693.linexTransformDeriv`. -/
theorem linexTransformDeriv_def (d a b c y : ℝ) :
    linexTransformDeriv d a b c y =
      1 - (2 * c * y + 2 * b - 2) / (2 * d + c * (c * y ^ 2 - 2 * a + 2 * y * (b - 1))) := rfl

/-- Exact derivative of `linexTransform d a b c` at `y` when `c ≠ 0`, `d ≠ 0`, and
`0 < 1 + (c / (2 * d)) * (c * y ^ 2 - 2 * a + 2 * y * (b - 1))` (Eq. (22)). -/
theorem hasDerivAt_linexTransform {d a b c y : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hq : 0 < 1 + (c / (2 * d)) * (c * y ^ 2 - 2 * a + 2 * y * (b - 1))) :
    HasDerivAt (linexTransform d a b c) (linexTransformDeriv d a b c y) y := by
  rw [show linexTransform d a b c = fun t ↦
      t - (1 / c) * Real.log (1 + (c / (2 * d)) * (c * t ^ 2 - 2 * a + 2 * t * (b - 1))) from
    funext (linexTransform_eq d a b c)]
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul c
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * (b - 1)) (2 * (b - 1)) y := by
    simpa [mul_assoc] using ((hasDerivAt_id y).const_mul 2).mul_const (b - 1)
  have harg := (((h1.sub_const (2 * a)).fun_add h2).const_mul (c / (2 * d))).const_add 1
  refine ((hasDerivAt_id y).fun_sub ((harg.log hq.ne').const_mul (1 / c))).congr_deriv ?_
  have hden : 2 * d + c * (c * y ^ 2 - 2 * a + 2 * y * (b - 1)) ≠ 0 := by
    rw [show 2 * d + c * (c * y ^ 2 - 2 * a + 2 * y * (b - 1)) =
        2 * d * (1 + (c / (2 * d)) * (c * y ^ 2 - 2 * a + 2 * y * (b - 1))) by field_simp [hd]]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hd) hq.ne'
  rw [linexTransformDeriv_def]; field_simp [hc, hd, hq.ne', hden]; ring

/-- SEL Bayesian estimator applied to `hybridExpCondMLE γ T x` for fixed count `d`. -/
def hybridSelEstimate {n : ℕ} (d a b : ℝ) (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) : ℝ :=
  selTransform d a b (hybridExpCondMLE γ T x)
/-- Definitional expansion of `Papers.arxiv_2311_16693.hybridSelEstimate`. -/
theorem hybridSelEstimate_def {n : ℕ} (d a b : ℝ) (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridSelEstimate d a b γ T x = selTransform d a b (hybridExpCondMLE γ T x) := rfl
/-- Compatibility of `hybridSelEstimate` with `selHybridEstimate`. -/
theorem hybridSelEstimate_eq_selHybridEstimate {n : ℕ} (d a b : ℝ) (γ : ℕ) (T : ℝ)
    (x : Fin n → ℝ) :
    hybridSelEstimate d a b γ T x = selHybridEstimate d a b (hybridExpCondMLE γ T x) := by
  rw [hybridSelEstimate_def, selTransform_def]
/-- `hybridSelEstimate` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridSelEstimate {n : ℕ} (d a b : ℝ) (γ : ℕ) (T : ℝ) :
    Measurable (hybridSelEstimate (n := n) d a b γ T) := by
  rw [show hybridSelEstimate (n := n) d a b γ T =
      fun x ↦ selTransform d a b (hybridExpCondMLE γ T x) from
    funext (hybridSelEstimate_def d a b γ T)]
  exact (measurable_selTransform d a b).comp (measurable_hybridExpCondMLE γ T)
/-- Permuting sample entries preserves `hybridSelEstimate`. -/
@[simp, grind =]
theorem hybridSelEstimate_comp_perm {n : ℕ} (d a b : ℝ) (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hybridSelEstimate d a b γ T (x ∘ σ) = hybridSelEstimate d a b γ T x := by
  rw [hybridSelEstimate_def, hybridSelEstimate_def, hybridExpCondMLE_comp_perm]
/-- Nonnegativity of `hybridSelEstimate` under `0 ≤ T`, `∀ i, 0 ≤ x i`, `0 ≤ d`, `0 ≤ a`,
and `1 < d + b`. -/
theorem hybridSelEstimate_nonneg {n : ℕ} {d a b : ℝ} {γ : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hT : 0 ≤ T) (hx : ∀ i, 0 ≤ x i) (hd : 0 ≤ d) (ha : 0 ≤ a) (hdb : 1 < d + b) :
    0 ≤ hybridSelEstimate d a b γ T x := by
  rw [hybridSelEstimate_def, selTransform_eq]
  exact div_nonneg (add_nonneg (mul_nonneg hd (hybridExpCondMLE_nonneg hT hx)) ha)
    (sub_pos.mpr hdb).le

/-- Linex Bayesian estimator applied to `hybridExpCondMLE γ T x` for fixed count `d`. -/
def hybridLinexEstimate {n : ℕ} (d a b c : ℝ) (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) : ℝ :=
  linexTransform d a b c (hybridExpCondMLE γ T x)
/-- Definitional expansion of `Papers.arxiv_2311_16693.hybridLinexEstimate`. -/
theorem hybridLinexEstimate_def {n : ℕ} (d a b c : ℝ) (γ : ℕ) (T : ℝ) (x : Fin n → ℝ) :
    hybridLinexEstimate d a b c γ T x = linexTransform d a b c (hybridExpCondMLE γ T x) := rfl
/-- Compatibility of `hybridLinexEstimate` with `lindleyLinexEstimate`. -/
theorem hybridLinexEstimate_eq_lindleyLinexEstimate {n : ℕ} (d a b c : ℝ) (γ : ℕ) (T : ℝ)
    (x : Fin n → ℝ) :
    hybridLinexEstimate d a b c γ T x = lindleyLinexEstimate d a b c (hybridExpCondMLE γ T x) := by
  rw [hybridLinexEstimate_def, linexTransform_def]
/-- `hybridLinexEstimate` is measurable in the sample vector. -/
@[fun_prop]
theorem measurable_hybridLinexEstimate {n : ℕ} (d a b c : ℝ) (γ : ℕ) (T : ℝ) :
    Measurable (hybridLinexEstimate (n := n) d a b c γ T) := by
  rw [show hybridLinexEstimate (n := n) d a b c γ T =
      fun x ↦ linexTransform d a b c (hybridExpCondMLE γ T x) from
    funext (hybridLinexEstimate_def d a b c γ T)]
  exact (measurable_linexTransform d a b c).comp (measurable_hybridExpCondMLE γ T)
/-- Permuting sample entries preserves `hybridLinexEstimate`. -/
@[simp, grind =]
theorem hybridLinexEstimate_comp_perm {n : ℕ} (d a b c : ℝ) (γ : ℕ) (T : ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hybridLinexEstimate d a b c γ T (x ∘ σ) = hybridLinexEstimate d a b c γ T x := by
  rw [hybridLinexEstimate_def, hybridLinexEstimate_def, hybridExpCondMLE_comp_perm]

/-- Algebraic non-constancy in `d`: when `d₁ ≠ d₂`, `d₁ + b - 1 ≠ 0`, `d₂ + b - 1 ≠ 0`, and
`(b - 1) * y ≠ a`, `selTransform d₁ a b y ≠ selTransform d₂ a b y`. -/
theorem erratum_random_D_sel_not_affine {d₁ d₂ a b y : ℝ}
    (hd : d₁ ≠ d₂) (hd₁ : d₁ + b - 1 ≠ 0) (hd₂ : d₂ + b - 1 ≠ 0) (hne : (b - 1) * y ≠ a) :
    selTransform d₁ a b y ≠ selTransform d₂ a b y := by
  rw [selTransform_eq, selTransform_eq, ne_eq, div_eq_div_iff hd₁ hd₂]; intro heq
  have hprod : (d₁ - d₂) * ((b - 1) * y - a) = 0 := by
    rw [show (d₁ - d₂) * ((b - 1) * y - a) =
      (d₁ * y + a) * (d₂ + b - 1) - (d₂ * y + a) * (d₁ + b - 1) by ring, sub_eq_zero.mpr heq]
  exact (mul_eq_zero.mp hprod).elim (fun h ↦ hd (sub_eq_zero.mp h)) fun h ↦ hne (sub_eq_zero.mp h)

/-- Sample-space witness (`n = 4`, `γ = 3`, `T = 12`, `a = 5 / 4`, `b = 5 / 2`): two positive
samples share `hybridExpCondMLE` yet have distinct `hybridFailureCount` (`2` vs `3`) and distinct
random-`D` SEL estimates. -/
theorem exists_same_condMLE_ne_random_selHybridEstimate :
    ∃ (n γ : ℕ) (T : ℝ) (x₁ x₂ : Fin n → ℝ), 1 ≤ γ ∧ γ < n ∧ 0 < T ∧
      (∀ i, 0 < x₁ i) ∧ (∀ i, 0 < x₂ i) ∧
      hybridFailureCount γ T x₁ ≠ hybridFailureCount γ T x₂ ∧
      hybridExpCondMLE γ T x₁ = hybridExpCondMLE γ T x₂ ∧
      selHybridEstimate (hybridFailureCount γ T x₁ : ℝ) (5 / 4) (5 / 2) (hybridExpCondMLE γ T x₁) ≠
        selHybridEstimate (hybridFailureCount γ T x₂ : ℝ) (5 / 4) (5 / 2)
          (hybridExpCondMLE γ T x₂) := by
  let x₁ : Fin 4 → ℝ := ![2, 4, 15, 16]; let x₂ : Fin 4 → ℝ := ![10, 11, 12, 13]
  have hD1 : hybridFailureCount 3 12 x₁ = 2 := by
    rw [hybridFailureCount_def, show (Finset.univ.filter fun i : Fin 4 ↦ x₁ i ≤ 12) = {0, 1} by
      ext i; fin_cases i <;> simp [x₁] <;> norm_num]; decide
  have hD2 : hybridFailureCount 3 12 x₂ = 3 := by
    rw [hybridFailureCount_def, show (Finset.univ.filter fun i : Fin 4 ↦ x₂ i ≤ 12) = {0, 1, 2} by
      ext i; fin_cases i <;> simp [x₂] <;> norm_num]; decide
  have hT2 : hybridTerminationTime 3 12 x₂ = 12 := by
    have hm : Monotone x₂ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [x₂] <;> norm_num
    rw [hybridTerminationTime_eq_orderStatistic_of_le (by omega) (by omega) hD2,
      TauCeti.orderStatistic_def, Tuple.sort_eq_refl_iff_monotone.mpr hm]; rfl
  have hmle1 : hybridExpCondMLE 3 12 x₁ = 15 := by
    rw [hybridExpCondMLE_of_count_ne_zero (by omega), hD1, hybridTotalTimeOnTest_def,
      hybridTerminationTime_eq_of_lt (by omega), Fin.sum_univ_four]; norm_num [x₁]
  have hmle2 : hybridExpCondMLE 3 12 x₂ = 15 := by
    rw [hybridExpCondMLE_of_count_ne_zero (by omega), hD2, hybridTotalTimeOnTest_def, hT2,
      Fin.sum_univ_four]; norm_num [x₂]
  refine ⟨4, 3, 12, x₁, x₂, by omega, by omega, by norm_num,
    fun i ↦ by fin_cases i <;> norm_num [x₁], fun i ↦ by fin_cases i <;> norm_num [x₂],
    by omega, hmle1.trans hmle2.symm, ?_⟩
  rw [hmle1, hmle2, hD1, hD2, ← selTransform_def, ← selTransform_def]
  exact erratum_random_D_sel_not_affine (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end EstimatorTransformations

/-! ### Delta-Method Normal Approximations and Convergence (Eqs. (19)--(22)) -/

section DeltaMethodApproximations

/-- Delta-method approximate mean of the SEL Bayesian estimator (Eq. (19)): `U₁(E(ϑ̂_MLE))`. -/
def selApproxMean (n γ : ℕ) (T θ d a b : ℝ) : ℝ := selTransform d a b (childsMleMean n γ T θ)
/-- Definitional expansion of `Papers.arxiv_2311_16693.selApproxMean`. -/
theorem selApproxMean_def (n γ : ℕ) (T θ d a b : ℝ) :
    selApproxMean n γ T θ d a b = selTransform d a b (childsMleMean n γ T θ) := rfl
/-- Closed rational form of `selApproxMean` matching Eq. (19). -/
theorem selApproxMean_eq (n γ : ℕ) (T θ d a b : ℝ) :
    selApproxMean n γ T θ d a b = (d * childsMleMean n γ T θ + a) / (d + b - 1) := by
  rw [selApproxMean_def, selTransform_eq]
/-- Delta-method approximate variance of the SEL estimator (Eq. (20)). -/
def selApproxVar (n γ : ℕ) (T θ d b : ℝ) : ℝ := (selTransformDeriv d b) ^ 2 * childsMleVar n γ T θ
/-- Definitional expansion of `Papers.arxiv_2311_16693.selApproxVar`. -/
theorem selApproxVar_def (n γ : ℕ) (T θ d b : ℝ) :
    selApproxVar n γ T θ d b = (selTransformDeriv d b) ^ 2 * childsMleVar n γ T θ := rfl
/-- Closed rational form of `selApproxVar` matching Eq. (20). -/
theorem selApproxVar_eq (n γ : ℕ) (T θ d b : ℝ) :
    selApproxVar n γ T θ d b = (d / (d + b - 1)) ^ 2 * childsMleVar n γ T θ := by
  rw [selApproxVar_def, selTransformDeriv_def]
/-- Nonnegativity of `selApproxVar` whenever `0 ≤ childsMleVar n γ T θ`. -/
theorem selApproxVar_nonneg {n γ : ℕ} {T θ d b : ℝ} (hvar : 0 ≤ childsMleVar n γ T θ) :
    0 ≤ selApproxVar n γ T θ d b := mul_nonneg (sq_nonneg _) hvar
/-- Positivity of `selApproxVar` when `d ≠ 0`, `d + b - 1 ≠ 0`, and `0 < childsMleVar`. -/
theorem selApproxVar_pos {n γ : ℕ} {T θ d b : ℝ} (hd : d ≠ 0) (hdb : d + b - 1 ≠ 0)
    (hvar : 0 < childsMleVar n γ T θ) : 0 < selApproxVar n γ T θ d b := by
  rw [selApproxVar_eq]; exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hd hdb)) hvar
/-- Delta-method Gaussian approximation law of the SEL Bayesian estimator (Eqs. (19)--(20)). -/
def selApproxLaw (n γ : ℕ) (T θ d a b : ℝ) : Measure ℝ :=
  gaussianReal (selApproxMean n γ T θ d a b) (selApproxVar n γ T θ d b).toNNReal
/-- Definitional expansion of `Papers.arxiv_2311_16693.selApproxLaw`. -/
theorem selApproxLaw_def (n γ : ℕ) (T θ d a b : ℝ) :
    selApproxLaw n γ T θ d a b =
      gaussianReal (selApproxMean n γ T θ d a b) (selApproxVar n γ T θ d b).toNNReal := rfl
/-- `selApproxLaw` is a probability measure. -/
instance instIsProbabilityMeasureSelApproxLaw (n γ : ℕ) (T θ d a b : ℝ) :
    IsProbabilityMeasure (selApproxLaw n γ T θ d a b) := by
  rw [selApproxLaw_def]; infer_instance

/-- Delta-method approximate mean of the Linex Bayesian estimator (Eq. (21)): `U₂(E(ϑ̂_MLE))`. -/
def linexApproxMean (n γ : ℕ) (T θ d a b c : ℝ) : ℝ :=
  linexTransform d a b c (childsMleMean n γ T θ)
/-- Definitional expansion of `Papers.arxiv_2311_16693.linexApproxMean`. -/
theorem linexApproxMean_def (n γ : ℕ) (T θ d a b c : ℝ) :
    linexApproxMean n γ T θ d a b c = linexTransform d a b c (childsMleMean n γ T θ) := rfl
/-- Closed logarithmic form of `linexApproxMean` matching Eq. (21). -/
theorem linexApproxMean_eq (n γ : ℕ) (T θ d a b c : ℝ) :
    linexApproxMean n γ T θ d a b c =
      childsMleMean n γ T θ - (1 / c) * Real.log (1 + (c / (2 * d)) *
        (c * (childsMleMean n γ T θ) ^ 2 - 2 * a + 2 * childsMleMean n γ T θ * (b - 1))) := by
  rw [linexApproxMean_def, linexTransform_eq]
/-- Delta-method approximate variance of the Linex estimator (Eq. (22)). -/
def linexApproxVar (n γ : ℕ) (T θ d a b c : ℝ) : ℝ :=
  (linexTransformDeriv d a b c (childsMleMean n γ T θ)) ^ 2 * childsMleVar n γ T θ
/-- Definitional expansion of `Papers.arxiv_2311_16693.linexApproxVar`. -/
theorem linexApproxVar_def (n γ : ℕ) (T θ d a b c : ℝ) :
    linexApproxVar n γ T θ d a b c =
      (linexTransformDeriv d a b c (childsMleMean n γ T θ)) ^ 2 * childsMleVar n γ T θ := rfl
/-- Closed rational-squared form of `linexApproxVar` matching Eq. (22). -/
theorem linexApproxVar_eq (n γ : ℕ) (T θ d a b c : ℝ) :
    linexApproxVar n γ T θ d a b c =
      (1 - (2 * c * childsMleMean n γ T θ + 2 * b - 2) /
        (2 * d + c * (c * (childsMleMean n γ T θ) ^ 2 - 2 * a +
          2 * childsMleMean n γ T θ * (b - 1)))) ^ 2 * childsMleVar n γ T θ := by
  rw [linexApproxVar_def, linexTransformDeriv_def]
/-- Nonnegativity of `linexApproxVar` whenever `0 ≤ childsMleVar n γ T θ`. -/
theorem linexApproxVar_nonneg {n γ : ℕ} {T θ d a b c : ℝ} (hvar : 0 ≤ childsMleVar n γ T θ) :
    0 ≤ linexApproxVar n γ T θ d a b c := mul_nonneg (sq_nonneg _) hvar
/-- Positivity of `linexApproxVar` when `linexTransformDeriv ≠ 0` and `0 < childsMleVar`. -/
theorem linexApproxVar_pos {n γ : ℕ} {T θ d a b c : ℝ}
    (hderiv : linexTransformDeriv d a b c (childsMleMean n γ T θ) ≠ 0)
    (hvar : 0 < childsMleVar n γ T θ) : 0 < linexApproxVar n γ T θ d a b c :=
  mul_pos (sq_pos_of_ne_zero hderiv) hvar
/-- Delta-method Gaussian approximation law of the Linex Bayesian estimator (Eqs. (21)--(22)). -/
def linexApproxLaw (n γ : ℕ) (T θ d a b c : ℝ) : Measure ℝ :=
  gaussianReal (linexApproxMean n γ T θ d a b c) (linexApproxVar n γ T θ d a b c).toNNReal
/-- Definitional expansion of `Papers.arxiv_2311_16693.linexApproxLaw`. -/
theorem linexApproxLaw_def (n γ : ℕ) (T θ d a b c : ℝ) :
    linexApproxLaw n γ T θ d a b c =
      gaussianReal (linexApproxMean n γ T θ d a b c)
        (linexApproxVar n γ T θ d a b c).toNNReal := rfl
/-- `linexApproxLaw` is a probability measure. -/
instance instIsProbabilityMeasureLinexApproxLaw (n γ : ℕ) (T θ d a b c : ℝ) :
    IsProbabilityMeasure (linexApproxLaw n γ T θ d a b c) := by
  rw [linexApproxLaw_def]; infer_instance

private lemma nnreal_sq_mul_toNNReal (s w : ℝ) :
    NNReal.mk (s ^ 2) (sq_nonneg s) * w.toNNReal = (s ^ 2 * w).toNNReal := by
  apply NNReal.coe_injective; simp [mul_max_of_nonneg w 0 (sq_nonneg s)]

/-- Exact affine Gaussian pushforward for `selTransform` (Eqs. (19)--(20)). -/
theorem map_selTransform_gaussianReal (n γ : ℕ) (T θ d a b : ℝ) :
    (gaussianReal (childsMleMean n γ T θ) (childsMleVar n γ T θ).toNNReal).map
        (selTransform d a b) = selApproxLaw n γ T θ d a b := by
  rw [show selTransform d a b = fun y ↦ a / (d + b - 1) + selTransformDeriv d b * y from
      funext (selTransform_eq_affine d a b),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, selApproxLaw_def,
    ← selTransform_eq_affine, ← selApproxMean_def, nnreal_sq_mul_toNNReal, ← selApproxVar_def]

/-- Exact Gaussian pushforward of the first-order Taylor linearization of `linexTransform` around
`μ₀ = childsMleMean n γ T θ` (Eqs. (21)--(22)). -/
theorem map_linexLinearization_gaussianReal (n γ : ℕ) (T θ d a b c : ℝ) :
    (gaussianReal (childsMleMean n γ T θ) (childsMleVar n γ T θ).toNNReal).map
        (fun y ↦ linexTransform d a b c (childsMleMean n γ T θ) +
          linexTransformDeriv d a b c (childsMleMean n γ T θ) * (y - childsMleMean n γ T θ)) =
      linexApproxLaw n γ T θ d a b c := by
  set μ₀ := childsMleMean n γ T θ; set u₀ := linexTransform d a b c μ₀
  set u' := linexTransformDeriv d a b c μ₀
  rw [show (fun y ↦ u₀ + u' * (y - μ₀)) = fun y ↦ (u₀ - u' * μ₀) + u' * y by ext y; ring,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, linexApproxLaw_def,
    show u₀ - u' * μ₀ + u' * μ₀ = linexApproxMean n γ T θ d a b c by
      rw [linexApproxMean_def]; ring,
    nnreal_sq_mul_toNNReal, ← linexApproxVar_def]

/-- General first-order delta-method approximation in probability: whenever `HasDerivAt g g' μ₀`
and `Y k → μ₀` in measure along `l`, the relative linearization error
`|g (Y k ω) - (g μ₀ + g' * (Y k ω - μ₀))| / |Y k ω - μ₀|` converges to `0` in measure. -/
theorem tendstoInProb_deltaMethod_of_hasDerivAt
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {g : ℝ → ℝ} {g' μ₀ : ℝ} (hg : HasDerivAt g g' μ₀)
    {Y : ι → Ω → ℝ} (hY : TendstoInMeasure P Y l (fun _ ↦ μ₀)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ |g (Y k ω) - (g μ₀ + g' * (Y k ω - μ₀))| / |Y k ω - μ₀|})
      l (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound (half_pos hε))
  rw [tendstoInMeasure_iff_dist] at hY
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ_pos)
    (fun _ ↦ zero_le) fun k ↦ measure_mono fun ω hω ↦ ?_
  change δ ≤ dist (Y k ω) μ₀; by_contra! hlt
  have hbound : |g (Y k ω) - (g μ₀ + g' * (Y k ω - μ₀))| ≤ (ε / 2) * |Y k ω - μ₀| := by
    rw [show g μ₀ + g' * (Y k ω - μ₀) = g μ₀ + (Y k ω - μ₀) * g' by ring, ← sub_sub]
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hδ hlt
  rcases eq_or_ne (Y k ω) μ₀ with heq | hne
  · exact not_le_of_gt hε (by simpa [heq] using hω)
  · exact not_le_of_gt (((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
      hbound).trans_lt (half_lt_self hε)) hω

/-- Shrinking-variance Gaussian laws `gaussianReal μ₀ (σSq k)` with `σSq k → 0` converge in
probability to `μ₀`. -/
theorem tendstoInProb_of_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {Y : ι → Ω → ℝ} {μ₀ : ℝ} {σSq : ι → ℝ≥0}
    (hY : ∀ k, HasLaw (Y k) (gaussianReal μ₀ (σSq k)) P)
    (hσ : Tendsto (fun k ↦ (σSq k : ℝ)) l (𝓝 0)) :
    TendstoInMeasure P Y l (fun _ ↦ μ₀) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  have hle (k : ι) : P {ω | ε ≤ dist (Y k ω) μ₀} ≤ ENNReal.ofReal ((σSq k : ℝ) / ε ^ 2) := by
    have hm1 : P {ω | ε ≤ dist (Y k ω) μ₀} = (P.map (Y k)) {y : ℝ | ε ≤ |y - μ₀|} :=
      (Measure.map_apply_of_aemeasurable (hY k).aemeasurable
        (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet).symm
    have hpre : P {ω | ε ≤ dist (Y k ω) μ₀} = (gaussianReal 0 (σSq k)) {z : ℝ | ε ≤ |z|} := by
      rw [hm1, (hY k).map_eq, ← sub_self μ₀, ← gaussianReal_map_sub_const μ₀,
        Measure.map_apply (by fun_prop) (isClosed_le continuous_const continuous_abs).measurableSet]
      rfl
    have hvar : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 (σSq k) = (σSq k : ℝ) := by
      simpa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] using
        variance_fun_id_gaussianReal (μ := 0) (v := σSq k)
    have hreal : (gaussianReal 0 (σSq k)).real {z : ℝ | ε ^ 2 ≤ z ^ 2} ≤ (σSq k : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm, ← hvar]
      exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun z ↦ sq_nonneg z)
        (by simpa only [Pi.pow_apply, id_eq] using
          (memLp_id_gaussianReal (μ := 0) (v := σSq k) 2).integrable_sq) (ε ^ 2)
    rw [hpre]
    calc (gaussianReal 0 (σSq k)) {z : ℝ | ε ≤ |z|}
        ≤ (gaussianReal 0 (σSq k)) {z : ℝ | ε ^ 2 ≤ z ^ 2} := measure_mono fun z hz ↦ by
          dsimp only [Set.mem_ofPred_eq] at hz ⊢; rw [← sq_abs z]; exact pow_le_pow_left₀ hε.le hz 2
      _ = ENNReal.ofReal ((gaussianReal 0 (σSq k)).real {z : ℝ | ε ^ 2 ≤ z ^ 2}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((σSq k : ℝ) / ε ^ 2) := ENNReal.ofReal_le_ofReal hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa [zero_div] using hσ.div_const (ε ^ 2))

/-- Exact linearization identity for `selTransform`: the remainder vanishes identically. -/
theorem selTransform_sub_linearization (d a b μ₀ y : ℝ) :
    selTransform d a b y - (selTransform d a b μ₀ + selTransformDeriv d b * (y - μ₀)) = 0 := by
  rw [selTransform_eq_affine, selTransform_eq_affine]; ring

/-- Specialization of the delta-method convergence to `selTransform`: the remainder vanishes
everywhere. -/
theorem tendsto_selTransform_deltaMethod_inProb
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    (d a b μ₀ : ℝ) (Y : ι → Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ |selTransform d a b (Y k ω) -
        (selTransform d a b μ₀ + selTransformDeriv d b * (Y k ω - μ₀))| / |Y k ω - μ₀|})
      l (𝓝 0) := by
  simp only [selTransform_sub_linearization, abs_zero, zero_div]
  have hzero : {ω : Ω | ε ≤ (0 : ℝ)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hε
  simp_rw [hzero, measure_empty]; exact tendsto_const_nhds

/-- First-order delta-method approximation in probability for `linexTransform` (Eqs. (21)--(22)).
-/
theorem tendsto_linexTransform_deltaMethod_inProb
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {d a b c μ₀ : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hq : 0 < 1 + (c / (2 * d)) * (c * μ₀ ^ 2 - 2 * a + 2 * μ₀ * (b - 1)))
    {Y : ι → Ω → ℝ} (hY : TendstoInMeasure P Y l (fun _ ↦ μ₀)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ |linexTransform d a b c (Y k ω) -
        (linexTransform d a b c μ₀ + linexTransformDeriv d a b c μ₀ * (Y k ω - μ₀))| /
        |Y k ω - μ₀|}) l (𝓝 0) :=
  tendstoInProb_deltaMethod_of_hasDerivAt (hasDerivAt_linexTransform hc hd hq) hY hε

/-- First-order delta-method approximation in probability for `linexTransform` along Gaussian
random variables `Y k ∼ N(μ₀, σSq k)` with `σSq k → 0`. -/
theorem tendsto_linexTransform_deltaMethod_inProb_of_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {d a b c μ₀ : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hq : 0 < 1 + (c / (2 * d)) * (c * μ₀ ^ 2 - 2 * a + 2 * μ₀ * (b - 1)))
    {Y : ι → Ω → ℝ} {σSq : ι → ℝ≥0}
    (hY : ∀ k, HasLaw (Y k) (gaussianReal μ₀ (σSq k)) P)
    (hσ : Tendsto (fun k ↦ (σSq k : ℝ)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ |linexTransform d a b c (Y k ω) -
        (linexTransform d a b c μ₀ + linexTransformDeriv d a b c μ₀ * (Y k ω - μ₀))| /
        |Y k ω - μ₀|}) l (𝓝 0) :=
  tendsto_linexTransform_deltaMethod_inProb hc hd hq (tendstoInProb_of_gaussianReal hY hσ) hε

private lemma exists_eventually_measureReal_abs_ge_lt
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X l Z (fun _ ↦ P) P') {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ k in l, P.real {ω | R ≤ |X k ω|} < η := by
  have hZ := hXZ.aemeasurable_limit
  let C : ℕ → Set ℝ := fun M ↦ {x : ℝ | ((M : ℝ) + 1) ≤ |x|}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_abs
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt |x|; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (P'.map Z) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet)
        (fun a b hab x (hx : (b : ℝ) + 1 ≤ |x|) ↦ show (a : ℝ) + 1 ≤ |x| from by
          linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab])
        ⟨0, measure_ne_top (P'.map Z) _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hlt : (l.limsup fun k ↦ (P.map (X k)) (C M)) < ENNReal.ofReal η :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (μ := ⟨P'.map Z, inferInstance⟩)
      hXZ.tendsto (hC_closed M)).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  rw [Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable k)
    (hC_closed M).measurableSet] at hk
  exact ENNReal.toReal_lt_of_lt_ofReal hk

/-- One-dimensional distributional delta method: if `r k → +∞`, `r k * (Y k - μ₀) → Z` in
distribution, `g ∘ Y k` is `P`-a.e. measurable, and `HasDerivAt g g' μ₀`, then
`r k * (g (Y k) - g μ₀) → g' * Z` in distribution. -/
theorem tendstoInDistribution_deltaMethod_of_hasDerivAt
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} {g : ℝ → ℝ} {g' μ₀ : ℝ}
    {Y : ι → Ω → ℝ} {Z : Ω' → ℝ} (hr : Tendsto r l atTop)
    (hXZ : TendstoInDistribution (fun k ω ↦ r k * (Y k ω - μ₀)) l Z (fun _ ↦ P) P')
    (hgY : ∀ k, AEMeasurable (fun ω ↦ g (Y k ω)) P) (hg : HasDerivAt g g' μ₀) :
    TendstoInDistribution (fun k ω ↦ r k * (g (Y k ω) - g μ₀)) l
      (fun ω' ↦ g' * Z ω') (fun _ ↦ P) P' := by
  have hlin := hXZ.continuous_comp (g := fun z ↦ g' * z) (continuous_const.mul continuous_id)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hlin ?_
    fun k ↦ ((hgY k).sub_const _).const_mul _
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_abs_ge_lt hXZ hη
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hg.isLittleO.bound (by positivity : 0 < ε / (2 * R)))
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (R / δ))] with k hk hrk
  have hrk_pos : 0 < r k := (div_pos hR_pos hδ_pos).trans hrk
  have hsub : {ω : Ω | ε ≤ ‖((fun k ω ↦ r k * (g (Y k ω) - g μ₀)) -
      (fun k ω ↦ g' * (r k * (Y k ω - μ₀)))) k ω - 0‖} ⊆
      {ω : Ω | R ≤ |r k * (Y k ω - μ₀)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra! hlt
    have hY_lt : dist (Y k ω) μ₀ < δ := by
      rw [Real.dist_eq]
      exact lt_of_mul_lt_mul_left ((by simpa [abs_mul, abs_of_pos hrk_pos] using hlt :
        r k * |Y k ω - μ₀| < R).trans ((div_lt_iff₀ hδ_pos).mp hrk)) hrk_pos.le
    have hder : |g (Y k ω) - g μ₀ - g' * (Y k ω - μ₀)| ≤ ε / (2 * R) * |Y k ω - μ₀| := by
      rw [mul_comm g']; simpa only [Real.norm_eq_abs, smul_eq_mul] using hδ hY_lt
    have hcalc : |r k * (g (Y k ω) - g μ₀) - g' * (r k * (Y k ω - μ₀))| < ε := by
      rw [show r k * (g (Y k ω) - g μ₀) - g' * (r k * (Y k ω - μ₀)) =
          r k * (g (Y k ω) - g μ₀ - g' * (Y k ω - μ₀)) by ring, abs_mul, abs_of_pos hrk_pos]
      calc r k * |g (Y k ω) - g μ₀ - g' * (Y k ω - μ₀)|
          ≤ ε / (2 * R) * (r k * |Y k ω - μ₀|) := by
            nlinarith [mul_le_mul_of_nonneg_left hder hrk_pos.le]
        _ = ε / (2 * R) * |r k * (Y k ω - μ₀)| := by rw [abs_mul, abs_of_pos hrk_pos]
        _ ≤ ε / (2 * R) * R := mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ = ε / 2 := by field_simp [hR_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hcalc hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hk

/-- Distributional Gaussian delta method for `linexTransform` (Eqs. (21)--(22)). -/
theorem tendsto_linexTransform_deltaMethod_inDistribution
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} {d a b c μ₀ : ℝ} {v : ℝ≥0}
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hq : 0 < 1 + (c / (2 * d)) * (c * μ₀ ^ 2 - 2 * a + 2 * μ₀ * (b - 1)))
    {Y : ι → Ω → ℝ} (hr : Tendsto r l atTop) (hY_meas : ∀ k, AEMeasurable (Y k) P)
    (hXZ : TendstoInDistribution (fun k ω ↦ r k * (Y k ω - μ₀)) l (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 v)) :
    TendstoInDistribution
      (fun k ω ↦ r k * (linexTransform d a b c (Y k ω) - linexTransform d a b c μ₀))
      l (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk ((linexTransformDeriv d a b c μ₀) ^ 2) (sq_nonneg _) * v)) := by
  have hdelta := tendstoInDistribution_deltaMethod_of_hasDerivAt hr hXZ
    (fun k ↦ (measurable_linexTransform d a b c).comp_aemeasurable (hY_meas k))
    (hasDerivAt_linexTransform hc hd hq)
  let u' := linexTransformDeriv d a b c μ₀
  have hlaw : (gaussianReal 0 v).map (fun z : ℝ ↦ u' * z) =
      gaussianReal 0 (NNReal.mk (u' ^ 2) (sq_nonneg u') * v) := by
    simpa only [mul_zero] using gaussianReal_map_const_mul (μ := 0) (v := v) u'
  have hpm : (⟨(gaussianReal 0 v).map (fun z : ℝ ↦ u' * z), inferInstance⟩ :
        ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk (u' ^ 2) (sq_nonneg u') * v)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw.trans Measure.map_id.symm)
  exact ⟨hdelta.forall_aemeasurable, aemeasurable_id, hpm ▸ hdelta.tendsto⟩

end DeltaMethodApproximations

/-! ### Optimization Problems $P_1$ (SEL, Eqs. (26)--(28)) and $P_2$ (Linex, Eqs. (32)--(34)) -/

section OptimizationPlans

/-- Feasibility predicate for the SEL acceptance sampling plan $P_1(n, t_1, t_2)$
(Eqs. (26)--(27)). -/
def IsFeasibleSELPlan (n γ : ℕ) (T ϑA ϑU d a b α β t₁ t₂ : ℝ) : Prop :=
  1 ≤ γ ∧ γ < n ∧
    IsFeasibleThresholds (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal
      (selApproxMean n γ T ϑU d a b) (selApproxVar n γ T ϑU d b).toNNReal α β t₁ t₂
/-- Definitional expansion of `Papers.arxiv_2311_16693.IsFeasibleSELPlan`. -/
theorem isFeasibleSELPlan_def (n γ : ℕ) (T ϑA ϑU d a b α β t₁ t₂ : ℝ) :
    IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧
      IsFeasibleThresholds (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal
        (selApproxMean n γ T ϑU d a b) (selApproxVar n γ T ϑU d b).toNNReal α β t₁ t₂ := Iff.rfl

/-- Expected testing cost objective `ETC` at `ϑA` for the SEL plan $P_1$ (Eqs. (26)--(28)). -/
def selExpectedTestingCost (C : ℝ) (n γ : ℕ) (T ϑA d a b t₁ t₂ : ℝ) : ℝ :=
  expectedTestingCost C (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal t₁ t₂
/-- Definitional expansion of `Papers.arxiv_2311_16693.selExpectedTestingCost`. -/
theorem selExpectedTestingCost_def (C : ℝ) (n γ : ℕ) (T ϑA d a b t₁ t₂ : ℝ) :
    selExpectedTestingCost C n γ T ϑA d a b t₁ t₂ =
      expectedTestingCost C (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal
        t₁ t₂ := rfl

/-- Equivalence between Eqs. (26) and (27) for the SEL plan $P_1$. -/
theorem isFeasibleSELPlan_iff_samplingProb (n γ : ℕ) (T ϑA ϑU d a b α β t₁ t₂ : ℝ) :
    IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧ 0 < t₁ ∧ t₁ < t₂ ∧
      samplingRejectProb (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal t₁ /
        (1 - samplingContinueProb (selApproxMean n γ T ϑA d a b)
          (selApproxVar n γ T ϑA d b).toNNReal t₁ t₂) ≤ α ∧
      samplingAcceptProb (selApproxMean n γ T ϑU d a b) (selApproxVar n γ T ϑU d b).toNNReal t₂ /
        (1 - samplingContinueProb (selApproxMean n γ T ϑU d a b)
          (selApproxVar n γ T ϑU d b).toNNReal t₁ t₂) ≤ β := by
  rw [isFeasibleSELPlan_def, isFeasibleThresholds_def, longRunRejectProb_def, longRunAcceptProb_def]

/-- Equivalence between `IsFeasibleSELPlan` (Eq. (26)) and `IsFeasibleStdThresholds` (Eq. (28)
standard-normal set-probability ratios) for positive approximate variances. -/
theorem isFeasibleSELPlan_iff_stdThresholds {n γ : ℕ} {T ϑA ϑU d a b α β t₁ t₂ : ℝ}
    (hvA : 0 < selApproxVar n γ T ϑA d b) (hvU : 0 < selApproxVar n γ T ϑU d b) :
    IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧
      IsFeasibleStdThresholds (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal
        (selApproxMean n γ T ϑU d a b) (selApproxVar n γ T ϑU d b).toNNReal α β t₁ t₂ := by
  rw [isFeasibleSELPlan_def, isFeasibleThresholds_iff_isFeasibleStdThresholds
    (selApproxMean n γ T ϑA d a b) (Real.toNNReal_pos.2 hvA).ne'
    (selApproxMean n γ T ϑU d a b) (Real.toNNReal_pos.2 hvU).ne']

/-- Equivalence matching Eqs. (26) ↔ (27) ↔ (28) in explicit standard Gaussian CDF form for
$P_1$ whenever `0 < selApproxVar` at both `ϑA` and `ϑU`. -/
theorem isFeasibleSELPlan_iff_stdCdf {n γ : ℕ} {T ϑA ϑU d a b α β t₁ t₂ : ℝ}
    (hvA : 0 < selApproxVar n γ T ϑA d b) (hvU : 0 < selApproxVar n γ T ϑU d b) :
    IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧ 0 < t₁ ∧ t₁ < t₂ ∧
      cdf (gaussianReal 0 1)
          ((t₁ - selApproxMean n γ T ϑA d a b) / √(selApproxVar n γ T ϑA d b)) /
        (1 - (cdf (gaussianReal 0 1)
            ((t₂ - selApproxMean n γ T ϑA d a b) / √(selApproxVar n γ T ϑA d b)) -
          cdf (gaussianReal 0 1)
            ((t₁ - selApproxMean n γ T ϑA d a b) / √(selApproxVar n γ T ϑA d b)))) ≤ α ∧
      (1 - cdf (gaussianReal 0 1)
          ((t₂ - selApproxMean n γ T ϑU d a b) / √(selApproxVar n γ T ϑU d b))) /
        (1 - (cdf (gaussianReal 0 1)
            ((t₂ - selApproxMean n γ T ϑU d a b) / √(selApproxVar n γ T ϑU d b)) -
          cdf (gaussianReal 0 1)
            ((t₁ - selApproxMean n γ T ϑU d a b) / √(selApproxVar n γ T ϑU d b)))) ≤ β := by
  rw [isFeasibleSELPlan_def, isFeasibleThresholds_iff_stdCdf
      (selApproxMean n γ T ϑA d a b) (Real.toNNReal_pos.2 hvA).ne'
      (selApproxMean n γ T ϑU d a b) (Real.toNNReal_pos.2 hvU).ne',
    Real.coe_toNNReal _ hvA.le, Real.coe_toNNReal _ hvU.le]

/-- Standardized expression for `selExpectedTestingCost` matching Eq. (28). -/
theorem selExpectedTestingCost_eq_std_measureReal_Ico (C : ℝ) {n γ : ℕ}
    {T ϑA d a b t₁ t₂ : ℝ} (hvA : 0 < selApproxVar n γ T ϑA d b) (ht : t₁ ≤ t₂) :
    selExpectedTestingCost C n γ T ϑA d a b t₁ t₂ = C * selApproxMean n γ T ϑA d a b /
      (1 - (gaussianReal 0 1).real
        (Set.Ico ((t₁ - selApproxMean n γ T ϑA d a b) / √(selApproxVar n γ T ϑA d b))
          ((t₂ - selApproxMean n γ T ϑA d a b) / √(selApproxVar n γ T ϑA d b)))) := by
  rw [selExpectedTestingCost_def,
    expectedTestingCost_eq_std_measureReal_Ico C (selApproxMean n γ T ϑA d a b)
      (Real.toNNReal_pos.2 hvA).ne' ht, Real.coe_toNNReal _ hvA.le]

/-- Continuous non-attainment for $P_1$ under an interior single-threshold condition. -/
theorem no_minimizer_selPlan_of_interior_single_threshold {n γ : ℕ}
    {T ϑA ϑU d a b α β C : ℝ} (hγ₁ : 1 ≤ γ) (hγn : γ < n)
    (hvA : 0 < selApproxVar n γ T ϑA d b) (hvU : 0 < selApproxVar n γ T ϑU d b)
    (hC : 0 < C) (hμA : 0 < selApproxMean n γ T ϑA d a b)
    (ht₀ : ∃ t₀ > 0,
      samplingRejectProb (selApproxMean n γ T ϑA d a b) (selApproxVar n γ T ϑA d b).toNNReal t₀ <
        α ∧
      samplingAcceptProb (selApproxMean n γ T ϑU d a b) (selApproxVar n γ T ϑU d b).toNNReal t₀ <
        β) :
    ∀ t₁ t₂ : ℝ, IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁ t₂ →
      ∃ t₁' t₂' : ℝ, IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁' t₂' ∧
        selExpectedTestingCost C n γ T ϑA d a b t₁' t₂' <
          selExpectedTestingCost C n γ T ϑA d a b t₁ t₂ := by
  intro t₁ t₂ hfeas
  obtain ⟨t₁', t₂', hfeas', hlt⟩ := no_minimizer_of_interior_single_threshold
    (Real.toNNReal_pos.2 hvA).ne' (Real.toNNReal_pos.2 hvU).ne' hC hμA ht₀ t₁ t₂ hfeas.2.2
  exact ⟨t₁', t₂', ⟨hγ₁, hγn, hfeas'⟩, hlt⟩

/-- Integer-threshold attainment for $P_1$. -/
theorem exists_minimizer_nat_selPlan {n γ : ℕ} {T ϑA ϑU d a b α β C : ℝ}
    (hvA : 0 < selApproxVar n γ T ϑA d b) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hne : ∃ k₁ k₂ : ℕ, IsFeasibleSELPlan n γ T ϑA ϑU d a b α β k₁ k₂) :
    ∃ k₁Opt k₂Opt : ℕ, IsFeasibleSELPlan n γ T ϑA ϑU d a b α β k₁Opt k₂Opt ∧
      ∀ k₁ k₂ : ℕ, IsFeasibleSELPlan n γ T ϑA ϑU d a b α β k₁ k₂ →
        selExpectedTestingCost C n γ T ϑA d a b k₁Opt k₂Opt ≤
          selExpectedTestingCost C n γ T ϑA d a b k₁ k₂ := by
  obtain ⟨k₁₀, k₂₀, hγ₁, hγn, hfeas₀⟩ := hne
  obtain ⟨k₁Opt, k₂Opt, hfeasOpt, hmin⟩ := exists_minimizer_nat_thresholds (C := C)
    (Real.toNNReal_pos.2 hvA).ne' hα₀ hα₁ ⟨k₁₀, k₂₀, hfeas₀⟩
  exact ⟨k₁Opt, k₂Opt, ⟨hγ₁, hγn, hfeasOpt⟩, fun k₁ k₂ hfeas ↦ hmin k₁ k₂ hfeas.2.2⟩

/-- Feasibility predicate for the Linex acceptance sampling plan $P_2(n, t_1, t_2)$
(Eqs. (32)--(33)). -/
def IsFeasibleLinexPlan (n γ : ℕ) (T ϑA ϑU d a b c α β t₁ t₂ : ℝ) : Prop :=
  1 ≤ γ ∧ γ < n ∧
    IsFeasibleThresholds (linexApproxMean n γ T ϑA d a b c)
      (linexApproxVar n γ T ϑA d a b c).toNNReal (linexApproxMean n γ T ϑU d a b c)
      (linexApproxVar n γ T ϑU d a b c).toNNReal α β t₁ t₂
/-- Definitional expansion of `Papers.arxiv_2311_16693.IsFeasibleLinexPlan`. -/
theorem isFeasibleLinexPlan_def (n γ : ℕ) (T ϑA ϑU d a b c α β t₁ t₂ : ℝ) :
    IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧
      IsFeasibleThresholds (linexApproxMean n γ T ϑA d a b c)
        (linexApproxVar n γ T ϑA d a b c).toNNReal (linexApproxMean n γ T ϑU d a b c)
        (linexApproxVar n γ T ϑU d a b c).toNNReal α β t₁ t₂ := Iff.rfl

/-- Expected testing cost objective `ETC` at `ϑA` for the Linex plan $P_2$ (Eqs. (32)--(34)). -/
def linexExpectedTestingCost (C : ℝ) (n γ : ℕ) (T ϑA d a b c t₁ t₂ : ℝ) : ℝ :=
  expectedTestingCost C (linexApproxMean n γ T ϑA d a b c)
    (linexApproxVar n γ T ϑA d a b c).toNNReal t₁ t₂
/-- Definitional expansion of `Papers.arxiv_2311_16693.linexExpectedTestingCost`. -/
theorem linexExpectedTestingCost_def (C : ℝ) (n γ : ℕ) (T ϑA d a b c t₁ t₂ : ℝ) :
    linexExpectedTestingCost C n γ T ϑA d a b c t₁ t₂ =
      expectedTestingCost C (linexApproxMean n γ T ϑA d a b c)
        (linexApproxVar n γ T ϑA d a b c).toNNReal t₁ t₂ := rfl

/-- Equivalence between Eqs. (32) and (33) for the Linex plan $P_2$. -/
theorem isFeasibleLinexPlan_iff_samplingProb (n γ : ℕ) (T ϑA ϑU d a b c α β t₁ t₂ : ℝ) :
    IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧ 0 < t₁ ∧ t₁ < t₂ ∧
      samplingRejectProb (linexApproxMean n γ T ϑA d a b c)
          (linexApproxVar n γ T ϑA d a b c).toNNReal t₁ /
        (1 - samplingContinueProb (linexApproxMean n γ T ϑA d a b c)
          (linexApproxVar n γ T ϑA d a b c).toNNReal t₁ t₂) ≤ α ∧
      samplingAcceptProb (linexApproxMean n γ T ϑU d a b c)
          (linexApproxVar n γ T ϑU d a b c).toNNReal t₂ /
        (1 - samplingContinueProb (linexApproxMean n γ T ϑU d a b c)
          (linexApproxVar n γ T ϑU d a b c).toNNReal t₁ t₂) ≤ β := by
  rw [isFeasibleLinexPlan_def, isFeasibleThresholds_def, longRunRejectProb_def,
    longRunAcceptProb_def]

/-- Equivalence between `IsFeasibleLinexPlan` (Eq. (32)) and `IsFeasibleStdThresholds` (Eq. (34)
standard-normal set-probability ratios) for positive approximate variances. -/
theorem isFeasibleLinexPlan_iff_stdThresholds {n γ : ℕ} {T ϑA ϑU d a b c α β t₁ t₂ : ℝ}
    (hvA : 0 < linexApproxVar n γ T ϑA d a b c) (hvU : 0 < linexApproxVar n γ T ϑU d a b c) :
    IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧
      IsFeasibleStdThresholds (linexApproxMean n γ T ϑA d a b c)
        (linexApproxVar n γ T ϑA d a b c).toNNReal (linexApproxMean n γ T ϑU d a b c)
        (linexApproxVar n γ T ϑU d a b c).toNNReal α β t₁ t₂ := by
  rw [isFeasibleLinexPlan_def, isFeasibleThresholds_iff_isFeasibleStdThresholds
    (linexApproxMean n γ T ϑA d a b c) (Real.toNNReal_pos.2 hvA).ne'
    (linexApproxMean n γ T ϑU d a b c) (Real.toNNReal_pos.2 hvU).ne']

/-- Equivalence matching Eqs. (32) ↔ (33) ↔ (34) in explicit standard Gaussian CDF form for
$P_2$ whenever `0 < linexApproxVar` at both `ϑA` and `ϑU`. -/
theorem isFeasibleLinexPlan_iff_stdCdf {n γ : ℕ} {T ϑA ϑU d a b c α β t₁ t₂ : ℝ}
    (hvA : 0 < linexApproxVar n γ T ϑA d a b c) (hvU : 0 < linexApproxVar n γ T ϑU d a b c) :
    IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁ t₂ ↔ 1 ≤ γ ∧ γ < n ∧ 0 < t₁ ∧ t₁ < t₂ ∧
      cdf (gaussianReal 0 1)
          ((t₁ - linexApproxMean n γ T ϑA d a b c) / √(linexApproxVar n γ T ϑA d a b c)) /
        (1 - (cdf (gaussianReal 0 1)
            ((t₂ - linexApproxMean n γ T ϑA d a b c) / √(linexApproxVar n γ T ϑA d a b c)) -
          cdf (gaussianReal 0 1)
            ((t₁ - linexApproxMean n γ T ϑA d a b c) /
              √(linexApproxVar n γ T ϑA d a b c)))) ≤ α ∧
      (1 - cdf (gaussianReal 0 1)
          ((t₂ - linexApproxMean n γ T ϑU d a b c) / √(linexApproxVar n γ T ϑU d a b c))) /
        (1 - (cdf (gaussianReal 0 1)
            ((t₂ - linexApproxMean n γ T ϑU d a b c) / √(linexApproxVar n γ T ϑU d a b c)) -
          cdf (gaussianReal 0 1)
            ((t₁ - linexApproxMean n γ T ϑU d a b c) /
              √(linexApproxVar n γ T ϑU d a b c)))) ≤ β := by
  rw [isFeasibleLinexPlan_def, isFeasibleThresholds_iff_stdCdf
      (linexApproxMean n γ T ϑA d a b c) (Real.toNNReal_pos.2 hvA).ne'
      (linexApproxMean n γ T ϑU d a b c) (Real.toNNReal_pos.2 hvU).ne',
    Real.coe_toNNReal _ hvA.le, Real.coe_toNNReal _ hvU.le]

/-- Standardized expression for `linexExpectedTestingCost` matching Eq. (34). -/
theorem linexExpectedTestingCost_eq_std_measureReal_Ico (C : ℝ) {n γ : ℕ}
    {T ϑA d a b c t₁ t₂ : ℝ} (hvA : 0 < linexApproxVar n γ T ϑA d a b c) (ht : t₁ ≤ t₂) :
    linexExpectedTestingCost C n γ T ϑA d a b c t₁ t₂ = C * linexApproxMean n γ T ϑA d a b c /
      (1 - (gaussianReal 0 1).real
        (Set.Ico ((t₁ - linexApproxMean n γ T ϑA d a b c) / √(linexApproxVar n γ T ϑA d a b c))
          ((t₂ - linexApproxMean n γ T ϑA d a b c) / √(linexApproxVar n γ T ϑA d a b c)))) := by
  rw [linexExpectedTestingCost_def,
    expectedTestingCost_eq_std_measureReal_Ico C (linexApproxMean n γ T ϑA d a b c)
      (Real.toNNReal_pos.2 hvA).ne' ht, Real.coe_toNNReal _ hvA.le]

/-- Continuous non-attainment for $P_2$ under an interior single-threshold condition. -/
theorem no_minimizer_linexPlan_of_interior_single_threshold {n γ : ℕ}
    {T ϑA ϑU d a b c α β C : ℝ} (hγ₁ : 1 ≤ γ) (hγn : γ < n)
    (hvA : 0 < linexApproxVar n γ T ϑA d a b c) (hvU : 0 < linexApproxVar n γ T ϑU d a b c)
    (hC : 0 < C) (hμA : 0 < linexApproxMean n γ T ϑA d a b c)
    (ht₀ : ∃ t₀ > 0,
      samplingRejectProb (linexApproxMean n γ T ϑA d a b c)
          (linexApproxVar n γ T ϑA d a b c).toNNReal t₀ < α ∧
      samplingAcceptProb (linexApproxMean n γ T ϑU d a b c)
          (linexApproxVar n γ T ϑU d a b c).toNNReal t₀ < β) :
    ∀ t₁ t₂ : ℝ, IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁ t₂ →
      ∃ t₁' t₂' : ℝ, IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁' t₂' ∧
        linexExpectedTestingCost C n γ T ϑA d a b c t₁' t₂' <
          linexExpectedTestingCost C n γ T ϑA d a b c t₁ t₂ := by
  intro t₁ t₂ hfeas
  obtain ⟨t₁', t₂', hfeas', hlt⟩ := no_minimizer_of_interior_single_threshold
    (Real.toNNReal_pos.2 hvA).ne' (Real.toNNReal_pos.2 hvU).ne' hC hμA ht₀ t₁ t₂ hfeas.2.2
  exact ⟨t₁', t₂', ⟨hγ₁, hγn, hfeas'⟩, hlt⟩

/-- Integer-threshold attainment for $P_2$. -/
theorem exists_minimizer_nat_linexPlan {n γ : ℕ} {T ϑA ϑU d a b c α β C : ℝ}
    (hvA : 0 < linexApproxVar n γ T ϑA d a b c) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hne : ∃ k₁ k₂ : ℕ, IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β k₁ k₂) :
    ∃ k₁Opt k₂Opt : ℕ, IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β k₁Opt k₂Opt ∧
      ∀ k₁ k₂ : ℕ, IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β k₁ k₂ →
        linexExpectedTestingCost C n γ T ϑA d a b c k₁Opt k₂Opt ≤
          linexExpectedTestingCost C n γ T ϑA d a b c k₁ k₂ := by
  obtain ⟨k₁₀, k₂₀, hγ₁, hγn, hfeas₀⟩ := hne
  obtain ⟨k₁Opt, k₂Opt, hfeasOpt, hmin⟩ := exists_minimizer_nat_thresholds (C := C)
    (Real.toNNReal_pos.2 hvA).ne' hα₀ hα₁ ⟨k₁₀, k₂₀, hfeas₀⟩
  exact ⟨k₁Opt, k₂Opt, ⟨hγ₁, hγn, hfeasOpt⟩, fun k₁ k₂ hfeas ↦ hmin k₁ k₂ hfeas.2.2⟩

end OptimizationPlans

/-! ### Non-Vacuity Witnesses on Genuine Type-I Hybrid Censoring Parameters -/

section NonVacuity

private lemma childsMleMean_two_one_eq (T θ : ℝ) :
    childsMleMean 2 1 T θ =
      (1 - Real.exp (-T / θ) ^ 2)⁻¹ * (θ - Real.exp (-T / θ) ^ 2 * (θ + 2 * T)) := by
  rw [childsMleMean_def, show Finset.Ico 1 1 = ∅ by decide, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_empty, zero_add, Finset.sum_singleton, childsTerm3Coeff_def, childsShift_def]
  congr 1; simp [Nat.choose_self]; ring

private lemma childsMleSecondMoment_two_one_eq (T θ : ℝ) :
    childsMleSecondMoment 2 1 T θ = (1 - Real.exp (-T / θ) ^ 2)⁻¹ *
      (2 * θ ^ 2 - Real.exp (-T / θ) ^ 2 * (2 * θ ^ 2 + 4 * T * θ + 4 * T ^ 2)) := by
  rw [childsMleSecondMoment_def, show Finset.Ico 1 1 = ∅ by decide,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_empty, zero_add, Finset.sum_singleton,
    childsTerm3Coeff_def, childsShift_def]
  congr 1; simp [Nat.choose_self]; ring

/-- Strict positivity of `childsMleVar 2 1 T θ` for all `0 < T` and `0 < θ`. -/
theorem childsMleVar_two_one_pos {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) :
    0 < childsMleVar 2 1 T θ := by
  set w := Real.exp (-T / θ) ^ 2; set t : ℝ := T / θ
  have hw_lt : w < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hθ)) two_ne_zero
  have hvar_eq : childsMleVar 2 1 T θ =
      (1 - w) ^ (-2 : ℤ) * ((1 - w) ^ 2 * θ ^ 2 - 4 * T ^ 2 * w) := by
    rw [childsMleVar_def, childsMleSecondMoment_two_one_eq, childsMleMean_two_one_eq]
    change (1 - w)⁻¹ * (2 * θ ^ 2 - w * (2 * θ ^ 2 + 4 * T * θ + 4 * T ^ 2)) -
        ((1 - w)⁻¹ * (θ - w * (θ + 2 * T))) ^ 2 =
      (1 - w) ^ (-2 : ℤ) * ((1 - w) ^ 2 * θ ^ 2 - 4 * T ^ 2 * w)
    rw [zpow_neg, zpow_two]; field_simp [(sub_pos.mpr hw_lt).ne']; ring
  let h : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hmono : StrictMonoOn h (Set.Ici (0 : ℝ)) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
      (continuous_const.mul continuous_id)).continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    have hd : HasDerivAt h (Real.exp x + Real.exp (-x) - 2) x :=
      (((Real.hasDerivAt_exp x).fun_sub (by simpa using (hasDerivAt_id x).neg.exp)).fun_sub
        (by simpa using (hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    linarith [Real.add_one_lt_exp hx.ne', Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  have hlt_sinh := hmono (le_refl 0) (div_pos hT hθ).le (div_pos hT hθ)
  have hsq : (2 * t) ^ 2 < (Real.exp t - Real.exp (-t)) ^ 2 := pow_lt_pow_left₀
    (by dsimp [h] at hlt_sinh; simp only [neg_zero, Real.exp_zero, mul_zero, sub_self] at hlt_sinh
        linarith) (by positivity) two_ne_zero
  have hw_eq : w = Real.exp (-(2 * t)) := by dsimp [w, t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsplit : (Real.exp t - Real.exp (-t)) ^ 2 = Real.exp (2 * t) - 2 + Real.exp (-(2 * t)) := by
    rw [sub_sq, show Real.exp t ^ 2 = Real.exp (2 * t) by rw [sq, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) by rw [sq, ← Real.exp_add]; congr 1; ring,
      mul_assoc 2, show Real.exp t * Real.exp (-t) = 1 by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]; ring
  have hfactor : (1 - w) ^ 2 * θ ^ 2 - 4 * T ^ 2 * w =
      θ ^ 2 * Real.exp (-(2 * t)) * ((Real.exp t - Real.exp (-t)) ^ 2 - (2 * t) ^ 2) := by
    rw [hw_eq, show T = θ * t by dsimp [t]; field_simp [hθ.ne'], hsplit]
    have hmul1 : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (1 - Real.exp (-(2 * t))) ^ 2 * θ ^ 2 - 4 * (θ * t) ^ 2 * Real.exp (-(2 * t))
        = θ ^ 2 * (Real.exp (-(2 * t)) * Real.exp (2 * t) - 2 * Real.exp (-(2 * t)) +
            Real.exp (-(2 * t)) ^ 2 - (2 * t) ^ 2 * Real.exp (-(2 * t))) := by rw [hmul1]; ring
      _ = θ ^ 2 * Real.exp (-(2 * t)) *
            (Real.exp (2 * t) - 2 + Real.exp (-(2 * t)) - (2 * t) ^ 2) := by ring
  rw [hvar_eq, hfactor]
  exact mul_pos (zpow_pos (sub_pos.mpr hw_lt) _)
    (mul_pos (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) (sub_pos.mpr hsq))

private lemma feasible_midpoint_of_lt (μA μU : ℝ) {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0)
    (k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hU : μU ≤ ((k₁ : ℝ) + (k₂ : ℝ)) / 2) (hA : ((k₁ : ℝ) + (k₂ : ℝ)) / 2 ≤ μA) :
    IsFeasibleThresholds μA vA μU vU (1 / 2) (1 / 2) k₁ k₂ := by
  have hcdf_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
      cdf (gaussianReal μ v) k₁ ≤ 1 - cdf (gaussianReal μ v) k₂ ↔
        ((k₁ : ℝ) + (k₂ : ℝ)) / 2 ≤ μ := by
    rw [cdf_gaussianReal_eq_cdf_zero_one μ hv k₁, cdf_gaussianReal_eq_cdf_zero_one μ hv k₂,
      ← cdf_gaussianReal_zero_one_neg, ← neg_div,
      (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨by exact_mod_cast hk₁, by exact_mod_cast hk₁₂, ?_, ?_⟩
  · have hden := one_sub_samplingContinueProb_pos μA hvA k₁ k₂
    rw [longRunRejectProb_def, samplingRejectProb_def, div_le_iff₀ hden,
      one_sub_samplingContinueProb_eq, samplingAcceptProb_def, samplingRejectProb_def]
    linarith [(hcdf_eq μA hvA).2 hA]
  · have hden := one_sub_samplingContinueProb_pos μU hvU k₁ k₂
    rw [longRunAcceptProb_def, samplingAcceptProb_def, div_le_iff₀ hden,
      one_sub_samplingContinueProb_eq, samplingAcceptProb_def, samplingRejectProb_def]
    have hcdf : 1 - cdf (gaussianReal μU vU) k₂ ≤ cdf (gaussianReal μU vU) k₁ := by
      rw [cdf_gaussianReal_eq_cdf_zero_one μU hvU k₁, cdf_gaussianReal_eq_cdf_zero_one μU hvU k₂,
        ← cdf_gaussianReal_zero_one_neg, ← neg_div]
      exact (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    linarith

private lemma exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  have hv : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma childsMleMean_two_one_lt_theta {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) :
    childsMleMean 2 1 T θ < θ := by
  rw [childsMleMean_two_one_eq]; set w := Real.exp (-T / θ) ^ 2
  have hw_pos : 0 < w := pow_pos (Real.exp_pos _) 2
  have hw_lt : w < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hθ)) two_ne_zero
  rw [inv_mul_lt_iff₀ (sub_pos.mpr hw_lt)]; nlinarith

private lemma childsMleMean_two_one_gt_of_T_eq_theta {T : ℝ} (hT : 0 < T) :
    4 / 7 * T < childsMleMean 2 1 T T := by
  rw [childsMleMean_two_one_eq, show Real.exp (-T / T) ^ 2 = Real.exp (-2) by
    rw [neg_div, div_self hT.ne', ← Real.exp_nat_mul]; norm_num]
  have hexp2 : (64 / 9 : ℝ) ≤ Real.exp 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) exp_one_ge_eight_thirds 2
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; exact hsq
  have hw_ub : Real.exp (-2) ≤ 9 / 64 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hexp2).trans (by norm_num)
  rw [lt_inv_mul_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))]; nlinarith

private lemma childsMleMean_two_one_pos_of_large {T : ℝ} (hT : 10 ≤ T) :
    1 / 2 < childsMleMean 2 1 T 1 := by
  rw [childsMleMean_two_one_eq]; set w := Real.exp (-T / 1) ^ 2
  have hw_eq : w = Real.exp (-(2 * T)) := by dsimp [w]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hw_lt1 : w < 1 := by rw [hw_eq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : 1 + (2 * T) + (2 * T) ^ 2 / 2 ≤ Real.exp (2 * T) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * T) 3
  have hw_mul : w * (1 + 4 * T) < 1 := by
    rw [hw_eq, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]; nlinarith
  rw [lt_inv_mul_iff₀ (sub_pos.mpr hw_lt1)]; linarith

/-- Non-vacuity witness for $P_1$ (SEL) at `n = 2`, `γ = 1`, `T = 10`, `ϑA = 10`, `ϑU = 1`,
`d = 1`, `a = 5 / 4`, `b = 5 / 2`, `α = 1 / 2`, `β = 1 / 2`, `C = 1`. -/
theorem exists_nonvacuous_selPlan_witness :
    0 < selApproxVar 2 1 10 10 1 (5 / 2) ∧ 0 < selApproxVar 2 1 10 1 1 (5 / 2) ∧
      0 < selApproxMean 2 1 10 10 1 (5 / 4) (5 / 2) ∧
      (∃ k₁Opt k₂Opt : ℕ, IsFeasibleSELPlan 2 1 10 10 1 1 (5 / 4) (5 / 2) (1 / 2) (1 / 2)
          k₁Opt k₂Opt ∧
        ∀ k₁ k₂ : ℕ, IsFeasibleSELPlan 2 1 10 10 1 1 (5 / 4) (5 / 2) (1 / 2) (1 / 2) k₁ k₂ →
          selExpectedTestingCost 1 2 1 10 10 1 (5 / 4) (5 / 2) k₁Opt k₂Opt ≤
            selExpectedTestingCost 1 2 1 10 10 1 (5 / 4) (5 / 2) k₁ k₂) ∧
      (∀ t₁ t₂ : ℝ, IsFeasibleSELPlan 2 1 10 10 1 1 (5 / 4) (5 / 2) (1 / 2) (1 / 2) t₁ t₂ →
        ∃ t₁' t₂' : ℝ, IsFeasibleSELPlan 2 1 10 10 1 1 (5 / 4) (5 / 2) (1 / 2) (1 / 2) t₁' t₂' ∧
          selExpectedTestingCost 1 2 1 10 10 1 (5 / 4) (5 / 2) t₁' t₂' <
            selExpectedTestingCost 1 2 1 10 10 1 (5 / 4) (5 / 2) t₁ t₂) := by
  have hvA : 0 < selApproxVar 2 1 10 10 1 (5 / 2) := selApproxVar_pos (by norm_num) (by norm_num)
    (childsMleVar_two_one_pos (by norm_num) (by norm_num))
  have hvU : 0 < selApproxVar 2 1 10 1 1 (5 / 2) := selApproxVar_pos (by norm_num) (by norm_num)
    (childsMleVar_two_one_pos (by norm_num) one_pos)
  have hmA_gt : 40 / 7 < childsMleMean 2 1 10 10 := by
    have h := childsMleMean_two_one_gt_of_T_eq_theta (T := 10) (by norm_num); linarith
  have hmU_lt := childsMleMean_two_one_lt_theta (T := 10) (θ := 1) (by norm_num) one_pos
  have hmU_gt := childsMleMean_two_one_pos_of_large (T := 10) (by norm_num)
  have hμA_gt : (19 / 7 : ℝ) < selApproxMean 2 1 10 10 1 (5 / 4) (5 / 2) := by
    rw [selApproxMean_eq]; norm_num at *; linarith
  have hμU_lt : selApproxMean 2 1 10 1 1 (5 / 4) (5 / 2) < 9 / 10 := by
    rw [selApproxMean_eq]; norm_num at *; linarith
  have hμU_pos : 0 < selApproxMean 2 1 10 1 1 (5 / 4) (5 / 2) := by
    rw [selApproxMean_eq]; norm_num at *; linarith
  have hfeas12 : IsFeasibleSELPlan 2 1 10 10 1 1 (5 / 4) (5 / 2) (1 / 2) (1 / 2)
      ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) := by
    rw [isFeasibleSELPlan_def]
    exact ⟨by omega, by omega, feasible_midpoint_of_lt _ _ (Real.toNNReal_pos.2 hvA).ne'
      (Real.toNNReal_pos.2 hvU).ne' 1 2 (by decide) (by decide)
      (by norm_num; linarith) (by norm_num; linarith)⟩
  exact ⟨hvA, hvU, by linarith,
    exists_minimizer_nat_selPlan hvA (by norm_num) (by norm_num) ⟨1, 2, hfeas12⟩,
    no_minimizer_selPlan_of_interior_single_threshold (by omega) (by omega) hvA hvU one_pos
      (by linarith) (exists_interior_single_threshold_of_lt hμU_pos (by linarith)
        (Real.toNNReal_pos.2 hvA).ne' (Real.toNNReal_pos.2 hvU).ne')⟩

private lemma linexDeriv_example_ne_zero {m : ℝ}
    (hd : 0 < 2 * 1 + 1 / 2 * (1 / 2 * m ^ 2 - 2 * (5 / 4) + 2 * m * (5 / 2 - 1)))
    (hne : m ^ 2 / 4 + m / 2 - 9 / 4 ≠ 0) :
    linexTransformDeriv 1 (5 / 4) (5 / 2) (1 / 2) m ≠ 0 := by
  rw [linexTransformDeriv_def]; intro h; rw [sub_eq_zero] at h
  have hnum := (div_eq_iff hd.ne').mp h.symm; apply hne; linarith

/-- Non-vacuity witness for $P_2$ (Linex) at `n = 2`, `γ = 1`, `T = 30`, `ϑA = 30`, `ϑU = 1`,
`d = 1`, `a = 5 / 4`, `b = 5 / 2`, `c = 1 / 2`, `α = 1 / 2`, `β = 1 / 2`, `C = 1`. -/
theorem exists_nonvacuous_linexPlan_witness :
    0 < linexApproxVar 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) ∧
      0 < linexApproxVar 2 1 30 1 1 (5 / 4) (5 / 2) (1 / 2) ∧
      0 < linexApproxMean 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) ∧
      (∃ k₁Opt k₂Opt : ℕ, IsFeasibleLinexPlan 2 1 30 30 1 1 (5 / 4) (5 / 2) (1 / 2)
          (1 / 2) (1 / 2) k₁Opt k₂Opt ∧
        ∀ k₁ k₂ : ℕ, IsFeasibleLinexPlan 2 1 30 30 1 1 (5 / 4) (5 / 2) (1 / 2)
            (1 / 2) (1 / 2) k₁ k₂ →
          linexExpectedTestingCost 1 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) k₁Opt k₂Opt ≤
            linexExpectedTestingCost 1 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) k₁ k₂) ∧
      (∀ t₁ t₂ : ℝ, IsFeasibleLinexPlan 2 1 30 30 1 1 (5 / 4) (5 / 2) (1 / 2)
          (1 / 2) (1 / 2) t₁ t₂ →
        ∃ t₁' t₂' : ℝ, IsFeasibleLinexPlan 2 1 30 30 1 1 (5 / 4) (5 / 2) (1 / 2)
            (1 / 2) (1 / 2) t₁' t₂' ∧
          linexExpectedTestingCost 1 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) t₁' t₂' <
            linexExpectedTestingCost 1 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) t₁ t₂) := by
  set mA := childsMleMean 2 1 30 30; set mU := childsMleMean 2 1 30 1
  have hmA_gt : 120 / 7 < mA := by
    have h := childsMleMean_two_one_gt_of_T_eq_theta (T := 30) (by norm_num); linarith
  have hmA_lt : mA < 30 := childsMleMean_two_one_lt_theta (by norm_num) (by norm_num)
  have hmU_lt : mU < 1 := childsMleMean_two_one_lt_theta (by norm_num) one_pos
  have hmU_gt : 1 / 2 < mU := childsMleMean_two_one_pos_of_large (by norm_num)
  let q : ℝ → ℝ := fun y ↦
    1 + (1 / 2 / (2 * 1)) * (1 / 2 * y ^ 2 - 2 * (5 / 4) + 2 * y * (5 / 2 - 1))
  have hvA : 0 < linexApproxVar 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) :=
    linexApproxVar_pos (linexDeriv_example_ne_zero (by nlinarith) (by nlinarith))
      (childsMleVar_two_one_pos (by norm_num) (by norm_num))
  have hvU : 0 < linexApproxVar 2 1 30 1 1 (5 / 4) (5 / 2) (1 / 2) :=
    linexApproxVar_pos (linexDeriv_example_ne_zero (by nlinarith) (by nlinarith))
      (childsMleVar_two_one_pos (by norm_num) one_pos)
  have hlogA : Real.log (q mA) < 6 := by
    have hexp6 : (140 : ℝ) < Real.exp 6 := by
      have h6 := pow_le_pow_left₀ (by norm_num) exp_one_ge_eight_thirds 6
      rw [← Real.exp_nat_mul] at h6
      exact (by norm_num : (140 : ℝ) < (8 / 3 : ℝ) ^ 6).trans_le (by simpa using h6)
    have hq_ub : q mA < 140 := by dsimp [q]; nlinarith
    exact (Real.log_lt_iff_lt_exp (by dsimp [q]; nlinarith)).mpr (hq_ub.trans hexp6)
  have hlogU_lb : -1 < Real.log (q mU) := by
    have hq_lb : 3 / 8 < q mU := by dsimp [q]; nlinarith
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have hexp_neg : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) exp_one_ge_eight_thirds).trans (by norm_num)
    linarith
  have hlogU_ub : Real.log (q mU) < 1 / 4 := by
    have hq_ub : q mU < 5 / 4 := by dsimp [q]; nlinarith
    rw [Real.log_lt_iff_lt_exp (by dsimp [q]; nlinarith)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  have hμA_gt : 5 < linexApproxMean 2 1 30 30 1 (5 / 4) (5 / 2) (1 / 2) := by
    rw [linexApproxMean_eq]; change 5 < mA - 1 / (1 / 2) * Real.log (q mA); linarith
  have hμU_lt : linexApproxMean 2 1 30 1 1 (5 / 4) (5 / 2) (1 / 2) < 3 := by
    rw [linexApproxMean_eq]; change mU - 1 / (1 / 2) * Real.log (q mU) < 3; linarith
  have hμU_pos : 0 < linexApproxMean 2 1 30 1 1 (5 / 4) (5 / 2) (1 / 2) := by
    rw [linexApproxMean_eq]; change 0 < mU - 1 / (1 / 2) * Real.log (q mU); linarith
  have hfeas35 : IsFeasibleLinexPlan 2 1 30 30 1 1 (5 / 4) (5 / 2) (1 / 2) (1 / 2) (1 / 2)
      ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) := by
    rw [isFeasibleLinexPlan_def]
    exact ⟨by omega, by omega, feasible_midpoint_of_lt _ _ (Real.toNNReal_pos.2 hvA).ne'
      (Real.toNNReal_pos.2 hvU).ne' 3 5 (by decide) (by decide)
      (by norm_num; linarith) (by norm_num; linarith)⟩
  exact ⟨hvA, hvU, by linarith,
    exists_minimizer_nat_linexPlan hvA (by norm_num) (by norm_num) ⟨3, 5, hfeas35⟩,
    no_minimizer_linexPlan_of_interior_single_threshold (by omega) (by omega) hvA hvU one_pos
      (by linarith) (exists_interior_single_threshold_of_lt hμU_pos (by linarith)
        (Real.toNNReal_pos.2 hvA).ne' (Real.toNNReal_pos.2 hvU).ne')⟩

end NonVacuity

end Papers.arxiv_2311_16693
