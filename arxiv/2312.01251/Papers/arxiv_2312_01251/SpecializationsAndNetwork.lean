module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Stochastic Resource Allocation via Dual Tail Waterfilling", arXiv:2312.01251 (v2),
   https://arxiv.org/abs/2312.01251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01251.DualDescent
public import TauCeti.Probability.Distributions.Weibull.Quantile

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Utility Specializations, Fading Laws, and 3-Terminal Network Evaluation

This module formalizes Sections III-D and IV of Gokberk Yaylali and Dionysios S. Kalogerias,
*Stochastic Resource Allocation via Dual Tail Waterfilling* (`arXiv:2312.01251v2`):

1. **Section III-D — Common Utilities (`\label{sec:utilities}`)**:
   - Weighted sumrate utility (`sumrateUtility`, `concaveOn_sumrateUtility`,
     `sumrateSubproblemObj`, `isOptimalRiskErgodicRate_sumrate_of_eq`,
     `not_bddAbove_sumrateSubproblemObj_of_ne`).
   - Proportional fairness utility (`propFairnessUtility`, `concaveOn_propFairnessUtility`,
     `propFairnessOptimalRate`, `isOptimalRiskErgodicRate_propFairness`,
     `eq_propFairnessOptimalRate_of_max`).
2. **Section III-D — Weibull & Rayleigh Fading Specializations (`\label{sec:fading}`)**:
   - Weibull fading CDF/continuity/VaR (`nullSingletonClass_weibullMeasure`,
     `continuous_cdf_weibullMeasure`, `cdf_weibullMeasure_of_nonneg`,
     `optimalVaR_weibullMeasure_eq`), Eq. (37) displayed formula (`weibullVaRDisplayedFormula`),
     agreement at $\kappa = 2$ (`optimalVaR_weibullMeasure_two_eq_displayed`), and
     counterexample at $\kappa = 1$ (`optimalVaR_weibullMeasure_ne_displayed_of_kappa_one`).
   - Canonical Rayleigh fading via `ProbabilityTheory.rayleighMeasure` (`OptimalVaR.lean`).
3. **Section IV — Joint 3-Terminal Rayleigh Network Evaluation (`tab:sim_parameters`)**:
   - Table I parameters (`table1SumrateWeights`, `table1SumrateNoiseSq`,
     `table1PropFairnessNoiseSq`, `table1RayleighScale`, `table1PowerBudget`, `table1DualStepsize`,
     `table1PrimalThresholdStepsize`) and joint intended-domain non-vacuity
     (`table1_rayleigh_network_joint_nonvacuity`) on `Measure.pi`, proving strict Slater feasibility
     (`HasPrimalSlaterCVaR`), Slater strong duality $P^* = D^*$, Theorem 1, Theorem 2, utility
     optimality, and `dtwStep` invariants across $\alpha \in \{0.90, 0.45, 0.10\}$.

## Formalization notes

See `Papers/arxiv-2312.01251/README.md` (`## Formalization Notes`, Item 2) for Eq. (37)
(`main.tex:433`) Weibull exponent $2 / \kappa_i$ vs. linear factor $2 / \kappa_i$.
-/

public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Section III-D: Common Utilities -/

/-- Weighted sumrate utility $f_0(\boldsymbol{x}) = \boldsymbol{w}^T \boldsymbol{x}$. -/
@[expose] noncomputable def sumrateUtility {n : ℕ} (w x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * x i

lemma sumrateUtility_def {n : ℕ} (w x : Fin n → ℝ) :
    sumrateUtility w x = ∑ i : Fin n, w i * x i := rfl

@[simp, grind =]
lemma sumrateUtility_apply {n : ℕ} (w x : Fin n → ℝ) :
    sumrateUtility w x = ∑ i : Fin n, w i * x i := rfl

/-- The weighted sumrate utility `sumrateUtility w` is concave on $\mathbb{R}^n$. -/
theorem concaveOn_sumrateUtility {n : ℕ} (w : Fin n → ℝ) :
    ConcaveOn ℝ Set.univ (sumrateUtility w) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, sumrateUtility_apply, Pi.add_apply, Pi.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- Sumrate risk-ergodic rate subproblem objective
$(\boldsymbol{w} - \boldsymbol{\lambda})^T \boldsymbol{x}$. -/
@[expose] noncomputable def sumrateSubproblemObj {n : ℕ} (w lam x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (w i - lam i) * x i

lemma sumrateSubproblemObj_def {n : ℕ} (w lam x : Fin n → ℝ) :
    sumrateSubproblemObj w lam x = ∑ i : Fin n, (w i - lam i) * x i := rfl

@[simp, grind =]
lemma sumrateSubproblemObj_apply {n : ℕ} (w lam x : Fin n → ℝ) :
    sumrateSubproblemObj w lam x = ∑ i : Fin n, (w i - lam i) * x i := rfl

/-- Algebraic reduction of $f_0(\boldsymbol{x}) - \boldsymbol{\lambda}^T \boldsymbol{x}$ for the
weighted sumrate utility. -/
theorem sumrateUtility_sub_dot_eq_sumrateSubproblemObj {n : ℕ} (w lam x : Fin n → ℝ) :
    sumrateUtility w x - (∑ i : Fin n, lam i * x i) = sumrateSubproblemObj w lam x := by
  rw [sumrateUtility_apply, sumrateSubproblemObj_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $\boldsymbol{\lambda} = \boldsymbol{w}$, the sumrate subproblem objective vanishes
identically. -/
theorem sumrateSubproblemObj_eq_zero_of_eq {n : ℕ} {w lam : Fin n → ℝ} (h : lam = w)
    (x : Fin n → ℝ) :
    sumrateSubproblemObj w lam x = 0 := by subst h; simp [sumrateSubproblemObj]

/-- When $\boldsymbol{\lambda} = \boldsymbol{w}$, every rate vector $\boldsymbol{x}^* \in
\mathbb{R}^n$ is optimal for the sumrate risk-ergodic rate subproblem on $\mathbb{R}^n$. -/
theorem isOptimalRiskErgodicRate_sumrate_of_eq {n : ℕ} {w lam : Fin n → ℝ} (h : lam = w)
    (xStar : Fin n → ℝ) :
    IsOptimalRiskErgodicRate Set.univ (sumrateUtility w) lam xStar := by
  refine ⟨Set.mem_univ xStar, fun x _ ↦ ?_⟩
  rw [sumrateUtility_sub_dot_eq_sumrateSubproblemObj,
    sumrateUtility_sub_dot_eq_sumrateSubproblemObj,
    sumrateSubproblemObj_eq_zero_of_eq h, sumrateSubproblemObj_eq_zero_of_eq h]

/-- When $\boldsymbol{\lambda} \ne \boldsymbol{w}$, the sumrate risk-ergodic rate subproblem
objective is unbounded above on $\mathbb{R}^n$. -/
theorem not_bddAbove_sumrateSubproblemObj_of_ne {n : ℕ} {w lam : Fin n → ℝ} (h : lam ≠ w) (M : ℝ) :
    ∃ x : Fin n → ℝ, M < sumrateSubproblemObj w lam x := by
  have hex : ∃ i : Fin n, w i - lam i ≠ 0 := by
    by_contra! hall; exact h (funext fun i ↦ by linarith [hall i])
  rcases hex with ⟨i₀, hi₀⟩; classical
  refine ⟨Function.update (0 : Fin n → ℝ) i₀ ((|M| + 1) / (w i₀ - lam i₀)), ?_⟩
  rw [sumrateSubproblemObj_apply, Finset.sum_eq_single i₀]
  · rw [Function.update_self, mul_div_cancel₀ _ hi₀]; linarith [le_abs_self M]
  · intro j _ hj; rw [Function.update_of_ne hj, Pi.zero_apply, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

/-- Proportional fairness utility $f_0(\boldsymbol{x}) = \sum_{i=1}^n \log(x_i)$. -/
@[expose] noncomputable def propFairnessUtility {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (x i)

lemma propFairnessUtility_def {n : ℕ} (x : Fin n → ℝ) :
    propFairnessUtility x = ∑ i : Fin n, Real.log (x i) := rfl

@[simp, grind =]
lemma propFairnessUtility_apply {n : ℕ} (x : Fin n → ℝ) :
    propFairnessUtility x = ∑ i : Fin n, Real.log (x i) := rfl

/-- The proportional fairness utility `propFairnessUtility` is concave on the positive orthant
$\{x \in \mathbb{R}^n \mid \forall i, 0 < x_i\}$. -/
theorem concaveOn_propFairnessUtility {n : ℕ} :
    ConcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} propFairnessUtility := by
  have hconv : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} := fun x hx y hy a b ha hb hab i ↦ by
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]; exact hy i
    · have ha1 := mul_pos ha_pos (hx i)
      have hb1 : 0 ≤ b * y i := mul_nonneg hb (hy i).le
      linarith
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, propFairnessUtility_apply, Pi.add_apply, Pi.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 (hx i) (hy i) ha hb hab

/-- Closed-form optimal risk-ergodic rate vector $x_i^*(\boldsymbol{\lambda}) = 1 / \lambda_i$ for
the proportional fairness utility. -/
@[expose] noncomputable def propFairnessOptimalRate {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  (lam i)⁻¹

lemma propFairnessOptimalRate_def {n : ℕ} (lam : Fin n → ℝ) :
    propFairnessOptimalRate lam = fun i ↦ (lam i)⁻¹ := rfl

@[simp, grind =]
lemma propFairnessOptimalRate_apply {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    propFairnessOptimalRate lam i = (lam i)⁻¹ := rfl

/-- **Global optimality of `propFairnessOptimalRate` on the positive orthant**:
for $\boldsymbol{\lambda} \succ 0$, $\boldsymbol{x}^* = 1 / \boldsymbol{\lambda}$ maximizes
$\sum_i \log(x_i) - \sum_i \lambda_i x_i$ over $\{x \in \mathbb{R}^n \mid \forall i, 0 < x_i\}$. -/
theorem isOptimalRiskErgodicRate_propFairness {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) :
    IsOptimalRiskErgodicRate {x : Fin n → ℝ | ∀ i, 0 < x i} propFairnessUtility lam
      (propFairnessOptimalRate lam) := by
  refine ⟨fun i ↦ inv_pos.mpr (hlam i), fun x hx ↦ ?_⟩
  rw [propFairnessUtility_apply, propFairnessUtility_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [propFairnessOptimalRate_apply, mul_inv_cancel₀ (hlam i).ne', Real.log_inv]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (hlam i) (hx i))
  rw [Real.log_mul (hlam i).ne' (hx i).ne'] at hlog; linarith

/-- **Strict uniqueness of `propFairnessOptimalRate` on the positive orthant**:
any positive rate vector achieving the proportional fairness subproblem maximum equals
$1 / \boldsymbol{\lambda}$. -/
theorem eq_propFairnessOptimalRate_of_max {n : ℕ} {lam x : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hx : ∀ i : Fin n, 0 < x i)
    (hmax : propFairnessUtility (propFairnessOptimalRate lam) -
        (∑ i : Fin n, lam i * propFairnessOptimalRate lam i) ≤
      propFairnessUtility x - (∑ i : Fin n, lam i * x i)) :
    x = propFairnessOptimalRate lam := by
  rw [propFairnessUtility_apply, propFairnessUtility_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib] at hmax
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (Real.log (propFairnessOptimalRate lam i) - lam i * propFairnessOptimalRate lam i) -
        (Real.log (x i) - lam i * x i) := fun i _ ↦ by
    rw [propFairnessOptimalRate_apply, mul_inv_cancel₀ (hlam i).ne', Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (hlam i) (hx i))
    rw [Real.log_mul (hlam i).ne' (hx i).ne'] at hlog; linarith
  have hsum_zero : ∑ i : Fin n,
      ((Real.log (propFairnessOptimalRate lam i) - lam i * propFairnessOptimalRate lam i) -
        (Real.log (x i) - lam i * x i)) = 0 :=
    le_antisymm (by rw [Finset.sum_sub_distrib]; linarith) (Finset.sum_nonneg hterm_nonneg)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  ext i; have hi := hall i (Finset.mem_univ i)
  rw [propFairnessOptimalRate_apply, mul_inv_cancel₀ (hlam i).ne', Real.log_inv] at hi
  have hlog_eq : Real.log (lam i * x i) = lam i * x i - 1 := by
    rw [Real.log_mul (hlam i).ne' (hx i).ne']; linarith
  have hprod_eq : lam i * x i = 1 := by
    by_contra hne
    have hexp_lt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [sub_add_cancel, ← hlog_eq, Real.exp_log (mul_pos (hlam i) (hx i))] at hexp_lt
    exact lt_irrefl _ hexp_lt
  rw [propFairnessOptimalRate_apply]; exact eq_inv_of_mul_eq_one_right hprod_eq

/-! ### 2. Section III-D: Weibull Fading Distribution and Eq. (36) Repair -/

/-- Every Weibull measure `TauCeti.Probability.weibullMeasure κ ν` is atomless. -/
theorem nullSingletonClass_weibullMeasure (κ ν : ℝ) :
    NullSingletonClass (TauCeti.Probability.weibullMeasure κ ν) :=
  ⟨fun x ↦ by
    rw [TauCeti.Probability.weibullMeasure_def]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- For positive shape $\kappa > 0$ and scale $\nu > 0$, the cumulative distribution function of
`TauCeti.Probability.weibullMeasure κ ν` is continuous on $\mathbb{R}$. -/
theorem continuous_cdf_weibullMeasure {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) :
    Continuous (cdf (TauCeti.Probability.weibullMeasure κ ν)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure κ ν) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hκ hν
  let _ : NullSingletonClass (TauCeti.Probability.weibullMeasure κ ν) :=
    nullSingletonClass_weibullMeasure κ ν
  exact Measure.continuous_cdf_of_noAtoms _

/-- On $[0, \infty)$, the cumulative distribution function of
`TauCeti.Probability.weibullMeasure κ ν` is $1 - e^{-(h / \nu)^\kappa}$. -/
theorem cdf_weibullMeasure_of_nonneg {κ ν h : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hh : 0 ≤ h) :
    cdf (TauCeti.Probability.weibullMeasure κ ν) h = 1 - Real.exp (-(h / ν) ^ κ) := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq hκ hν]
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [Real.zero_rpow hκ.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hh_pos) h).elim]

/-- **Exact closed-form optimal Value-at-Risk under Weibull fading**:
for shape $\kappa > 0$, scale $\nu > 0$, and $\alpha \in (0, 1)$,
$t^*(\lambda, \mu) = \left(\log\left(\nu^2 \frac{\lambda}{\mu \alpha \sigma^2}
(-\log(1 - \alpha))^{2 / \kappa}\right)\right)_+$. -/
theorem optimalVaR_weibullMeasure_eq {κ ν σ α lam μ : ℝ} (hκ : 0 < κ) (hν : 0 < ν)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimalVaR (TauCeti.Probability.weibullMeasure κ ν) σ α lam μ =
      max (Real.log (ν ^ 2 * (lam / (μ * α * σ ^ 2)) * (-Real.log (1 - α)) ^ (2 / κ))) 0 := by
  rw [optimalVaR_apply, optimalVaRFromQuantile_apply,
    TauCeti.Probability.quantile_weibullMeasure hκ hν hα]
  have hlog_pos : 0 < -Real.log (1 - α) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hα.2) (by linarith [hα.1]))
  have hsq : (ν * (-Real.log (1 - α)) ^ (1 / κ)) ^ 2 =
      ν ^ 2 * (-Real.log (1 - α)) ^ (2 / κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((-Real.log (1 - α)) ^ (1 / κ)) 2,
      ← Real.rpow_mul hlog_pos.le]; push_cast; ring_nf
  rw [hsq]; ring_nf

/-- Displayed Eq. (37) from Section III-D of `arXiv:2312.01251v2`, where the exponent
$2 / \kappa$ on $-\log(1 - \alpha)$ was transcribed as a linear prefactor $2 / \kappa$. -/
@[expose] noncomputable def weibullVaRDisplayedFormula (κ ν σ α lam μ : ℝ) : ℝ :=
  max (Real.log (-(2 / κ) * ν ^ 2 * (lam / (μ * α * σ ^ 2)) * Real.log (1 - α))) 0

lemma weibullVaRDisplayedFormula_def (κ ν σ α lam μ : ℝ) :
    weibullVaRDisplayedFormula κ ν σ α lam μ =
      max (Real.log (-(2 / κ) * ν ^ 2 * (lam / (μ * α * σ ^ 2)) * Real.log (1 - α))) 0 := rfl

@[simp, grind =]
lemma weibullVaRDisplayedFormula_apply (κ ν σ α lam μ : ℝ) :
    weibullVaRDisplayedFormula κ ν σ α lam μ =
      max (Real.log (-(2 / κ) * ν ^ 2 * (lam / (μ * α * σ ^ 2)) * Real.log (1 - α))) 0 := rfl

/-- At shape $\kappa = 2$ (the Rayleigh case), `optimalVaR` on `weibullMeasure 2 ν` agrees with
the displayed formula `weibullVaRDisplayedFormula 2 ν`. -/
theorem optimalVaR_weibullMeasure_two_eq_displayed {ν σ α lam μ : ℝ} (hν : 0 < ν)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimalVaR (TauCeti.Probability.weibullMeasure 2 ν) σ α lam μ =
      weibullVaRDisplayedFormula 2 ν σ α lam μ := by
  rw [optimalVaR_weibullMeasure_eq two_pos hν hα, weibullVaRDisplayedFormula_apply]
  have h2 : (2 : ℝ) / 2 = 1 := div_self two_ne_zero
  rw [h2, Real.rpow_one]; ring_nf

/-- Concrete counterexample at shape $\kappa = 1 \ne 2$: for $\kappa = 1$, $\nu = 1$,
$\sigma = 1$, $\alpha = 1 - e^{-1} \in (0, 1)$, $\lambda = 2(1 - e^{-1}) > 0$, and $\mu = 1$, the
exact Weibull optimal VaR equals $\log 2$ whereas `weibullVaRDisplayedFormula` equals
$\log 4 \ne \log 2$. -/
theorem optimalVaR_weibullMeasure_ne_displayed_of_kappa_one :
    let α : ℝ := 1 - Real.exp (-1)
    let lam : ℝ := 2 * (1 - Real.exp (-1))
    optimalVaR (TauCeti.Probability.weibullMeasure 1 1) 1 α lam 1 = Real.log 2 ∧
      weibullVaRDisplayedFormula 1 1 1 α lam 1 = Real.log 4 ∧
      optimalVaR (TauCeti.Probability.weibullMeasure 1 1) 1 α lam 1 ≠
        weibullVaRDisplayedFormula 1 1 1 α lam 1 := by
  dsimp only
  set α : ℝ := 1 - Real.exp (-1)
  set lam : ℝ := 2 * (1 - Real.exp (-1))
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have h1α : 1 - α = Real.exp (-1) := by dsimp [α]; ring
  have hlog1α : Real.log (1 - α) = -1 := by rw [h1α, Real.log_exp]
  have hdiv : lam / (1 * α * 1 ^ 2) = 2 := by
    dsimp [lam, α]; have : 1 - Real.exp (-1) ≠ 0 := by linarith
    field_simp
  have hvar : optimalVaR (TauCeti.Probability.weibullMeasure 1 1) 1 α lam 1 = Real.log 2 := by
    rw [optimalVaR_weibullMeasure_eq one_pos one_pos hα_mem, hlog1α, hdiv]
    have h2 : (1 : ℝ) ^ 2 * 2 * (- -1) ^ (2 / (1 : ℝ)) = 2 := by norm_num
    rw [h2]; exact max_eq_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hdisp : weibullVaRDisplayedFormula 1 1 1 α lam 1 = Real.log 4 := by
    rw [weibullVaRDisplayedFormula_apply, hlog1α, hdiv]
    have h4 : -(2 / (1 : ℝ)) * 1 ^ 2 * 2 * -1 = 4 := by norm_num
    rw [h4]; exact max_eq_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  refine ⟨hvar, hdisp, fun heq ↦ ?_⟩
  rw [hvar, hdisp] at heq
  have h24 : (2 : ℝ) = 4 := by
    have := congrArg Real.exp heq
    rwa [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at this
  norm_num at h24

/-! ### 3. Section IV: Joint 3-Terminal Rayleigh Network Evaluation & Non-Vacuity -/

/-- Table I sumrate weight vector $\boldsymbol{w} = (1/3, 1/3, 1/3)^T$. -/
@[expose] noncomputable def table1SumrateWeights : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

lemma table1SumrateWeights_def : table1SumrateWeights = ![1 / 3, 1 / 3, 1 / 3] := rfl

@[simp, grind =]
lemma table1SumrateWeights_apply (i : Fin 3) :
    table1SumrateWeights i = (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i := rfl

/-- Table I noise variance vector $\boldsymbol{\sigma}^2 = (1, 2, 3)^T$ for sumrate utility. -/
@[expose] def table1SumrateNoiseSq : Fin 3 → ℝ := ![1, 2, 3]

lemma table1SumrateNoiseSq_def : table1SumrateNoiseSq = ![1, 2, 3] := rfl

@[simp, grind =]
lemma table1SumrateNoiseSq_apply (i : Fin 3) :
    table1SumrateNoiseSq i = (![1, 2, 3] : Fin 3 → ℝ) i := rfl

/-- Table I noise variance vector $\boldsymbol{\sigma}^2 = (1, 2, 3/2)^T$ for proportional
fairness utility. -/
@[expose] noncomputable def table1PropFairnessNoiseSq : Fin 3 → ℝ := ![1, 2, 3 / 2]

lemma table1PropFairnessNoiseSq_def : table1PropFairnessNoiseSq = ![1, 2, 3 / 2] := rfl

@[simp, grind =]
lemma table1PropFairnessNoiseSq_apply (i : Fin 3) :
    table1PropFairnessNoiseSq i = (![1, 2, 3 / 2] : Fin 3 → ℝ) i := rfl

/-- Table I Rayleigh scale parameter vector $\boldsymbol{\rho} = (1, 1, 1)^T$. -/
@[expose] def table1RayleighScale : Fin 3 → ℝ := ![1, 1, 1]

lemma table1RayleighScale_def : table1RayleighScale = ![1, 1, 1] := rfl

@[simp, grind =]
lemma table1RayleighScale_apply (i : Fin 3) :
    table1RayleighScale i = (![1, 1, 1] : Fin 3 → ℝ) i := rfl

/-- Table I total average power budget $P_0 = 15$. -/
@[expose] def table1PowerBudget : ℝ := 15

lemma table1PowerBudget_def : table1PowerBudget = 15 := rfl

@[simp, grind =]
lemma table1PowerBudget_apply : table1PowerBudget = 15 := rfl

/-- Table I dual subgradient stepsize $\varepsilon_{\boldsymbol{\Lambda}} = 10^{-6}$. -/
@[expose] noncomputable def table1DualStepsize : ℝ := 1 / 1000000

lemma table1DualStepsize_def : table1DualStepsize = 1 / 1000000 := rfl

@[simp, grind =]
lemma table1DualStepsize_apply : table1DualStepsize = 1 / 1000000 := rfl

/-- Table I primal threshold stepsize $\varepsilon_{\boldsymbol{t}} = 10^{-4}$ (used by PDTW in
Section IV comparisons). -/
@[expose] noncomputable def table1PrimalThresholdStepsize : ℝ := 1 / 10000

lemma table1PrimalThresholdStepsize_def : table1PrimalThresholdStepsize = 1 / 10000 := rfl

@[simp, grind =]
lemma table1PrimalThresholdStepsize_apply : table1PrimalThresholdStepsize = 1 / 10000 := rfl

private lemma isMaxOn_policySubproblemObj_optimalPolicyFormula_aux {σ h α lam μ : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) (t : ℝ) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0)
      (optimalPolicyFormula σ h α lam μ t) :=
  isMaxOn_policySubproblemObj_optimalPolicyFormula_all hσ.ne' hα hlam.le hμ h t

private lemma table1_joint_slater_and_duality
    (σ α : Fin 3 → ℝ) (hσ_pos : ∀ i, 0 < σ i)
    (hα_ge : ∀ i, (1 / 10 : ℝ) ≤ α i) (hα_lt : ∀ i, α i < 1)
    {X : Set (Fin 3 → ℝ)} (hX_conv : Convex ℝ X)
    (hX_pos : ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → x ∈ X)
    {f0 : (Fin 3 → ℝ) → ℝ} (hf0_conc : ConcaveOn ℝ X f0)
    (lam0 : Fin 3 → ℝ) (hlam0_pos : ∀ i, 0 < lam0 i)
    (hlam0_bdd : ∃ C : ℝ, ∀ x ∈ X, f0 x - ∑ i : Fin 3, lam0 i * x i ≤ C) :
    let μH : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun i ↦ ProbabilityTheory.rayleighMeasure (table1RayleighScale i))
    let _ : IsProbabilityMeasure μH := by
      have : ∀ i : Fin 3,
          IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)) :=
        fun i ↦ ProbabilityTheory.isProbabilityMeasure_rayleighMeasure
          (by fin_cases i <;> simp)
      infer_instance
    HasPrimalSlaterCVaR μH X σ α table1PowerBudget ∧
      primalOptimalValueCVaR μH X f0 σ α table1PowerBudget =
        dualOptimalValue μH X f0 σ α table1PowerBudget := by
  dsimp only
  have hρ_pos : ∀ i : Fin 3, 0 < table1RayleighScale i := by
    intro i; fin_cases i <;> simp
  have hprob : ∀ i : Fin 3,
      IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)) :=
    fun i ↦ ProbabilityTheory.isProbabilityMeasure_rayleighMeasure (hρ_pos i)
  set μH : Measure (Fin 3 → ℝ) :=
    Measure.pi (fun i ↦ ProbabilityTheory.rayleighMeasure (table1RayleighScale i))
  have hα_mem : ∀ i : Fin 3, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    ⟨lt_of_lt_of_le (by norm_num) (hα_ge i), hα_lt i⟩
  have hp_int : ∀ i : Fin 3, Integrable (fun _ : Fin 3 → ℝ ↦ (4 : ℝ)) μH := fun _ ↦
    integrable_const _
  have hr_int : ∀ i : Fin 3,
      Integrable (fun h : Fin 3 → ℝ ↦ instRate (σ i) (h i) (4 : ℝ)) μH := by
    intro i
    have hsq_int : Integrable (fun h : Fin 3 → ℝ ↦ (h i) ^ 2) μH := by
      have hmeas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
      have himg : Integrable (fun x : ℝ ↦ x ^ 2) (μH.map (fun h : Fin 3 → ℝ ↦ h i)) := by
        rw [map_eval_pi_fading]
        exact ProbabilityTheory.integrable_pow_rayleighMeasure (table1RayleighScale i) 2
      exact (integrable_map_measure hmeas.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp himg
    have hmeas : Measurable (fun h : Fin 3 → ℝ ↦ instRate (σ i) (h i) (4 : ℝ)) := by
      simp_rw [instRate_apply]; fun_prop
    refine (hsq_int.const_mul (4 / (σ i) ^ 2)).mono hmeas.aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    have hnn : 0 ≤ instRate (σ i) (h i) (4 : ℝ) := instRate_nonneg _ _ (by norm_num)
    have hle : instRate (σ i) (h i) (4 : ℝ) ≤ (4 / (σ i) ^ 2) * (h i) ^ 2 := by
      rw [instRate_apply]
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + (4 : ℝ) * (h i) ^ 2 / (σ i) ^ 2 by positivity)
      have hmul : (4 : ℝ) * (h i) ^ 2 / (σ i) ^ 2 = (4 / (σ i) ^ 2) * (h i) ^ 2 := by ring
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))]
    exact hle
  have hsmall : ∀ i : Fin 3, 1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) < α i := fun i ↦ by
    have hexp_ge : 1 - (1 / 4 : ℝ) ^ 2 / 2 ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ) ^ 2 / 2)
      linarith
    have hlt : 1 - Real.exp (-(1 / 4 : ℝ) ^ 2 / 2) ≤ 1 / 32 := by linarith
    exact lt_of_le_of_lt hlt (lt_of_lt_of_le (by norm_num) (hα_ge i))
  have hcvar_pos : ∀ i : Fin 3,
      0 < cvarRewardAux (ProbabilityTheory.rayleighMeasure 1) (α i)
        (fun u ↦ instRate (σ i) u (4 : ℝ))
        (Real.log (1 + (4 : ℝ) * (1 / 4 : ℝ) ^ 2 / (σ i) ^ 2)) := fun i ↦
    rayleigh_slater_cvarRewardAux_pos (hσ_pos i) (hα_mem i) (by norm_num) (hsmall i)
  let tHat : Fin 3 → ℝ := fun i ↦ Real.log (1 + (4 : ℝ) * (1 / 4 : ℝ) ^ 2 / (σ i) ^ 2)
  let xHat : Fin 3 → ℝ := fun i ↦
    (1 / 2) * cvarRewardAux (ProbabilityTheory.rayleighMeasure 1) (α i)
      (fun u ↦ instRate (σ i) u (4 : ℝ)) (tHat i)
  have hxHat_pos : ∀ i : Fin 3, 0 < xHat i := fun i ↦ by
    dsimp [xHat]; exact mul_pos (by norm_num) (hcvar_pos i)
  have hrate_strict : ∀ i : Fin 3,
      xHat i < -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (4 : ℝ)) := by
    intro i
    rw [← cvarReward_eq_neg_cvarCost]
    have hmeas : Measurable (fun u : ℝ ↦ instRate (σ i) u (4 : ℝ)) := by
      simp_rw [instRate_apply]; fun_prop
    have hcvar_joint :
        cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (4 : ℝ)) (tHat i) =
          cvarRewardAux (ProbabilityTheory.rayleighMeasure 1) (α i)
            (fun u ↦ instRate (σ i) u (4 : ℝ)) (tHat i) := by
      rw [cvarRewardAux_coord_eq_map μH i (α i) hmeas.aestronglyMeasurable (tHat i),
        map_eval_pi_fading]
      have hscale : table1RayleighScale i = 1 := by fin_cases i <;> simp
      rw [hscale]
    refine lt_of_lt_of_le ?_
      (cvarRewardAux_le_cvarReward (hr_int i) ⟨(hα_mem i).1, (hα_mem i).2.le⟩ (tHat i))
    rw [hcvar_joint]
    dsimp only [xHat]
    have hc : 0 < cvarRewardAux (ProbabilityTheory.rayleighMeasure 1) (α i)
        (fun u ↦ instRate (σ i) u (4 : ℝ)) (tHat i) := hcvar_pos i
    linarith
  have hpow_lt : (∑ i : Fin 3, |∫ _ : Fin 3 → ℝ, (4 : ℝ) ∂μH|) < table1PowerBudget := by
    simp only [Fin.sum_univ_three, integral_const, probReal_univ, one_smul, table1PowerBudget_apply]
    norm_num
  have hsl : HasPrimalSlaterCVaR μH X σ α table1PowerBudget :=
    ⟨xHat, fun _ _ ↦ 4, hX_pos xHat hxHat_pos, fun _ _ ↦ by norm_num, hp_int, hr_int,
      hrate_strict, hpow_lt⟩
  rcases hlam0_bdd with ⟨C, hC⟩
  have hdom : (lam0, (1 : ℝ)) ∈ dualDomain μH X f0 σ α table1PowerBudget := by
    refine ⟨fun i ↦ (hlam0_pos i).le, zero_le_one, ?_⟩
    have hbt : ∀ i : Fin 3, ∃ M : ℝ, ∀ ti : ℝ,
        lam0 i * ti + ∫ h : Fin 3 → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam0 i) 1 ti '' Set.Ici 0) ∂μH ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := bddAbove_t_subproblem_of_mem_Ioo μH (hσ_pos i).ne' (hα_mem i)
        (hlam0_pos i).le one_pos i
      exact ⟨M, fun ti ↦ hM ⟨ti, rfl⟩⟩
    choose M hM using hbt
    refine ⟨1 * table1PowerBudget + C + ∑ i : Fin 3, M i, ?_⟩
    rintro _ ⟨x, p, t, hx, hp_nn, hp_int', hr_int', rfl⟩
    have hsep := lagrangian_le_separableDualObjective_of_nonneg μH f0
      (fun i ↦ (hσ_pos i).ne') (fun i ↦ (hα_mem i).1) table1PowerBudget x hp_nn hp_int' hr_int'
      t (fun i ↦ (hlam0_pos i).le) zero_le_one
    rw [separableDualObjective_apply] at hsep
    have hsum_le :
        (∑ i : Fin 3, (lam0 i * t i + ∫ h : Fin 3 → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam0 i) 1 (t i) '' Set.Ici 0) ∂μH)) ≤
          ∑ i : Fin 3, M i := Finset.sum_le_sum fun i _ ↦ hM i (t i)
    linarith [hC x hx]
  have hbdd : BddAbove {v : ℝ | ∃ x p, IsPrimalFeasibleCVaR μH X σ α table1PowerBudget x p ∧
      v = f0 x} := by
    refine ⟨dualFunction μH X f0 σ α table1PowerBudget lam0 1, ?_⟩
    rintro _ ⟨x, p, hfeas, rfl⟩
    obtain ⟨t, ht⟩ := (isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit μH X σ hα_mem
      table1PowerBudget x p).1 hfeas
    exact weak_duality_primal_le_dual ht hdom
  exact ⟨hsl, primalOptimalValueCVaR_eq_dualOptimalValue_of_slater μH hX_conv hf0_conc σ hα_mem
    table1PowerBudget hsl hbdd⟩

/-- **Joint intended-domain non-vacuity on the 3-terminal Rayleigh network of Section IV
(Table I, `tab:sim_parameters`)**:
1. Both the marginal `ProbabilityTheory.rayleighMeasure (table1RayleighScale i)` laws and their
   joint product measure `μH_table1 := Measure.pi (fun i ↦ rayleighMeasure (table1RayleighScale i))`
   are valid probability measures with continuous CDFs.
2. For both Table I noise profiles (`table1SumrateNoiseSq` and `table1PropFairnessNoiseSq`) and
   confidence levels $\alpha \in \{0.90, 0.45, 0.10\}$, the joint 3-terminal network satisfies
   **strict Slater feasibility** (`HasPrimalSlaterCVaR`) and **Slater strong duality**
   ($P^* = D^*$) for both weighted sumrate utility and proportional fairness utility.
3. Simultaneously, every terminal satisfies Theorem 1 (`IsMaxOn` over $[0, \infty)$ for all
   $h \ge 0$), Theorem 2 (`varSubgradient = 0` and `IsMaxOn (fixedWaterfillingSubproblemObj ...)`),
   sumrate / proportional-fairness risk-ergodic rate optimality (`IsOptimalRiskErgodicRate`),
   positivity of Table I stepsizes, and Algorithm 1 `dtwStep` nonnegativity invariants. -/
theorem table1_rayleigh_network_joint_nonvacuity :
    let μH_table1 : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun i ↦ ProbabilityTheory.rayleighMeasure (table1RayleighScale i))
    (∀ i : Fin 3,
      IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure (table1RayleighScale i))) ∧
    IsProbabilityMeasure μH_table1 ∧
    (∀ i : Fin 3, Continuous (cdf (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)))) ∧
    (0 < table1DualStepsize ∧ 0 < table1PrimalThresholdStepsize) ∧
    (∀ α₀ ∈ ({9 / 10, 45 / 100, 1 / 10} : Set ℝ),
      HasPrimalSlaterCVaR μH_table1 Set.univ
        (fun i ↦ Real.sqrt (table1SumrateNoiseSq i)) (fun _ ↦ α₀) table1PowerBudget ∧
      primalOptimalValueCVaR μH_table1 Set.univ (sumrateUtility table1SumrateWeights)
        (fun i ↦ Real.sqrt (table1SumrateNoiseSq i)) (fun _ ↦ α₀) table1PowerBudget =
        dualOptimalValue μH_table1 Set.univ (sumrateUtility table1SumrateWeights)
          (fun i ↦ Real.sqrt (table1SumrateNoiseSq i)) (fun _ ↦ α₀) table1PowerBudget ∧
      HasPrimalSlaterCVaR μH_table1 {x : Fin 3 → ℝ | ∀ i, 0 < x i}
        (fun i ↦ Real.sqrt (table1PropFairnessNoiseSq i)) (fun _ ↦ α₀) table1PowerBudget ∧
      primalOptimalValueCVaR μH_table1 {x : Fin 3 → ℝ | ∀ i, 0 < x i} propFairnessUtility
        (fun i ↦ Real.sqrt (table1PropFairnessNoiseSq i)) (fun _ ↦ α₀) table1PowerBudget =
        dualOptimalValue μH_table1 {x : Fin 3 → ℝ | ∀ i, 0 < x i} propFairnessUtility
          (fun i ↦ Real.sqrt (table1PropFairnessNoiseSq i)) (fun _ ↦ α₀) table1PowerBudget) ∧
    (∀ i : Fin 3, ∀ α ∈ ({9 / 10, 45 / 100, 1 / 10} : Set ℝ), ∀ h ≥ (0 : ℝ),
      let σ := Real.sqrt (table1PropFairnessNoiseSq i)
      let lam := table1SumrateWeights i
      let μ := (1 : ℝ)
      let tStar := optimalVaR (ProbabilityTheory.rayleighMeasure (table1RayleighScale i))
        σ α lam μ
      IsMaxOn (policySubproblemObj σ h α lam μ tStar) (Set.Ici 0)
        (optimalPolicyFormula σ h α lam μ tStar) ∧
      (∃ C ∈ Set.Icc (0 : ℝ) 1,
        varSubgradient (cdf (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)))
          σ α lam μ C tStar = 0) ∧
      IsMaxOn (fixedWaterfillingSubproblemObj
        (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)) σ α lam μ) Set.univ tStar) ∧
    (∀ α₀ ∈ ({9 / 10, 45 / 100, 1 / 10} : Set ℝ), ∀ hObs lam : Fin 3 → ℝ, ∀ μ : ℝ,
      let q : Fin 3 → ℝ := fun i ↦
        (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)).quantile α₀
      let step := dtwStep (fun i ↦ Real.sqrt (table1PropFairnessNoiseSq i)) (fun _ ↦ α₀) q
        table1PowerBudget propFairnessOptimalRate table1DualStepsize lam μ hObs
      (∀ i, 0 ≤ step.1 i) ∧ (∀ i, 0 ≤ step.2.1 i) ∧
        (∀ i, 0 ≤ step.2.2.2.1 i) ∧ 0 ≤ step.2.2.2.2) ∧
    IsOptimalRiskErgodicRate {x : Fin 3 → ℝ | ∀ i, 0 < x i} propFairnessUtility
      table1SumrateWeights (propFairnessOptimalRate table1SumrateWeights) ∧
    IsOptimalRiskErgodicRate Set.univ (sumrateUtility table1SumrateWeights)
      table1SumrateWeights (propFairnessOptimalRate table1SumrateWeights) := by
  have hρ_pos : ∀ i : Fin 3, 0 < table1RayleighScale i := by
    intro i; fin_cases i <;> simp
  have hprob : ∀ i : Fin 3,
      IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)) :=
    fun i ↦ ProbabilityTheory.isProbabilityMeasure_rayleighMeasure (hρ_pos i)
  have hσ_sr_pos : ∀ i : Fin 3, 0 < Real.sqrt (table1SumrateNoiseSq i) := by
    intro i; apply Real.sqrt_pos.mpr; fin_cases i <;> simp
  have hσ_pf_pos : ∀ i : Fin 3, 0 < Real.sqrt (table1PropFairnessNoiseSq i) := by
    intro i; apply Real.sqrt_pos.mpr; fin_cases i <;> simp
  have hlam_pos : ∀ i : Fin 3, 0 < table1SumrateWeights i := by
    intro i; fin_cases i <;> simp
  have hprob_pi : IsProbabilityMeasure
      (Measure.pi (fun i ↦ ProbabilityTheory.rayleighMeasure (table1RayleighScale i))) :=
    inferInstance
  have hsteps_pos : 0 < table1DualStepsize ∧ 0 < table1PrimalThresholdStepsize := by
    simp only [table1DualStepsize_apply, table1PrimalThresholdStepsize_apply]
    norm_num
  refine ⟨hprob, hprob_pi, fun i ↦ ProbabilityTheory.continuous_cdf_rayleighMeasure (hρ_pos i),
    hsteps_pos, ?_, ?_, ?_, isOptimalRiskErgodicRate_propFairness hlam_pos,
    isOptimalRiskErgodicRate_sumrate_of_eq rfl _⟩
  · intro α₀ hα₀
    have hα_ge : ∀ _ : Fin 3, (1 / 10 : ℝ) ≤ α₀ := by
      intro _; rcases hα₀ with rfl | rfl | rfl <;> norm_num
    have hα_lt : ∀ _ : Fin 3, α₀ < 1 := by
      intro _; rcases hα₀ with rfl | rfl | rfl <;> norm_num
    have hsr := table1_joint_slater_and_duality
      (fun i ↦ Real.sqrt (table1SumrateNoiseSq i)) (fun _ ↦ α₀) hσ_sr_pos hα_ge hα_lt
      convex_univ (fun _ _ ↦ Set.mem_univ _) (concaveOn_sumrateUtility table1SumrateWeights)
      table1SumrateWeights hlam_pos ⟨0, fun x _ ↦ by
        simp [sumrateUtility_apply, table1SumrateWeights_apply]⟩
    have hpf := table1_joint_slater_and_duality
      (fun i ↦ Real.sqrt (table1PropFairnessNoiseSq i)) (fun _ ↦ α₀) hσ_pf_pos hα_ge hα_lt
      (concaveOn_propFairnessUtility (n := 3)).1 (fun x hx ↦ hx)
      (concaveOn_propFairnessUtility (n := 3)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
      ⟨-3, fun x hx ↦ by
        simp only [propFairnessUtility_apply, one_mul, Fin.sum_univ_three]
        have h0 := Real.log_le_sub_one_of_pos (hx 0)
        have h1 := Real.log_le_sub_one_of_pos (hx 1)
        have h2 := Real.log_le_sub_one_of_pos (hx 2)
        linarith⟩
    exact ⟨hsr.1, hsr.2, hpf.1, hpf.2⟩
  · intro i α hα h _
    have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := by
      rcases hα with rfl | rfl | rfl <;> constructor <;> norm_num
    have hq_pos : 0 < (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)).quantile α := by
      rw [quantile_rayleighMeasure_eq (hρ_pos i) hα_mem]
      have hlog : 0 < -Real.log (1 - α) :=
        neg_pos.mpr (Real.log_neg (sub_pos.mpr hα_mem.2) (by linarith [hα_mem.1]))
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (hρ_pos i))
        (Real.rpow_pos_of_pos hlog _)
    have hsupp : ProbabilityTheory.rayleighMeasure (table1RayleighScale i) (Set.Iio 0) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self
        (ProbabilityTheory.rayleighMeasure_Iic_zero (table1RayleighScale i))
    refine ⟨isMaxOn_policySubproblemObj_optimalPolicyFormula_aux (hσ_pf_pos i) hα_mem.1
        (hlam_pos i) one_pos _,
      exists_varSubgradient_cdf_eq_zero_optimalVaR
        (ProbabilityTheory.rayleighMeasure (table1RayleighScale i))
        (ProbabilityTheory.continuous_cdf_rayleighMeasure (hρ_pos i)) (hσ_pf_pos i) hα_mem
        (hlam_pos i) one_pos hq_pos,
      isMaxOn_fixedWaterfillingSubproblemObj_optimalVaR
        (ProbabilityTheory.rayleighMeasure (table1RayleighScale i)) hsupp
        (ProbabilityTheory.continuous_cdf_rayleighMeasure (hρ_pos i)) (hσ_pf_pos i) hα_mem
        (hlam_pos i) one_pos hq_pos⟩
  · intro α₀ _ hObs lam μ
    exact ⟨fun i ↦ dtwStep_t_nonneg _ _ _ _ _ _ _ _ _ i,
      fun i ↦ dtwStep_p_nonneg _ _ _ _ _ _ _ _ _ i,
      fun i ↦ dtwStep_lam_nonneg _ _ _ _ _ _ _ _ _ i,
      dtwStep_μ_nonneg _ _ _ _ _ _ _ _ _⟩

end Papers.arxiv_2312_01251
