module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17329.RKHSResolvent

/-!
# MABC Model, $\epsilon$-Greedy Propensities, and Online IPWKR Estimator

This module formalizes the multi-armed bandit with covariates (MABC) reward and regret model,
$\epsilon$-greedy exploration propensities, inverse probability weights, the online Inverse
Probability Weighted Kernel Ridge (IPWKR) regression estimator, its finite-dimensional
implementable Gram-matrix representation, and its operator error factorizations from Sections 2.2,
3.1, 3.2, 3.3, 7.1, and 7.2 of Arya and Sriperumbudur, *Kernel $\epsilon$-Greedy for Multi-Armed
Bandits with Covariates*, under standard Lean axioms on Mathlib's `[RKHS ℝ H X ℝ]` and
`InnerProductSpace.rankOne` carriers.

## Main declarations

* `banditReward`, `IsOptimalArm`, `instantaneousRegret`, `cumulativeRegret`, `armEstimationError`:
  nonparametric MABC reward model, optimal arm characterization, instantaneous/cumulative regret
  (Definition 1), and RKHS arm estimation error.
* `epsGreedyPropensity`, `ipwWeight`: $\epsilon$-greedy arm selection probabilities and inverse
  propensity weights, with conditional first- and second-moment identities.
* `empiricalCovOp`, `ipwSignalVec`, `ipwNoiseVec`, `ipwkrEstimator`, `ipwkrObjective`: empirical
  IPW covariance operator $\hat{\Sigma}_{i,t}$, weighted signal/noise vectors, closed-form online
  IPWKR estimator $\hat{f}_{i,t}$, Tikhonov objective optimality, and error factorizations.
* `samplingOp`, `reconstructionOp`, `gramMatrix`, `weightDiagOp`, `isUnit_dualGramRegOp`,
  `resolventOp_empiricalCovOp_comp_reconstructionOp`, `existsUnique_dualGram_solution`,
  `ipwkrEstimator_apply_eq_implementable_inverse`, `isUnit_scaledGramRegOp`,
  `existsUnique_scaledGram_solution`, `ipwkrEstimator_apply_eq_scaled_gram_inverse`,
  `isUnit_scaledGramMatrix`, `ipwkrEstimator_apply_eq_scaled_gram_matrix_inv`: invertibility,
  push-through inverse identity, and unconditional $t \times t$ Gram-matrix prediction formulas
  (Equation (5)).

## Source correspondence

* Section 2.2:
  `banditReward`, `IsOptimalArm`, `instantaneousRegret`, `cumulativeRegret`, `armEstimationError`.
* Section 3.1:
  `epsGreedyPropensity`, `ipwWeight`, `sum_mul_ipwWeight_eq_one`, `sum_mul_ipwWeight_sq_eq_inv`.
* Section 3.2: `empiricalCovOp`, `ipwSignalVec`, `ipwNoiseVec`, `ipwkrEstimator`,
  `ipwkrObjective`, `ipwkrObjective_sub_eq_inner_regOp`,
  `lam_mul_norm_sub_sq_le_ipwkrObjective_sub`.
* Section 3.3:
  `samplingOp`, `reconstructionOp`, `gramMatrix`, `weightDiagOp`, `isUnit_dualGramRegOp`,
  `resolventOp_empiricalCovOp_comp_reconstructionOp`, `existsUnique_dualGram_solution`,
  `ipwkrEstimator_apply_eq_implementable_inverse`, `isUnit_scaledGramRegOp`,
  `existsUnique_scaledGram_solution`, `ipwkrEstimator_apply_eq_scaled_gram_inverse`,
  `isUnit_scaledGramMatrix`, `ipwkrEstimator_apply_eq_scaled_gram_matrix_inv`.
* Sections 7.1–7.2: `norm_ipwkrEstimator_sub_le_div_sqrt_lam`,
  `norm_ipwkrEstimator_sub_le_div_sqrt_eta`.
-/

public section

open Filter Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2306_17329

/-! ### 1. MABC reward model, regret, and $\epsilon$-greedy propensity weights -/

section MABCModelAndPropensities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [RKHS ℝ H X ℝ]

/-- Nonparametric MABC reward model $y_t = f_a(x_t) + e_t$. -/
def banditReward {L : ℕ} (f : Fin L → H) (x : X) (a : Fin L) (e : ℝ) : ℝ := f a x + e
@[simp, grind =] theorem banditReward_apply {L : ℕ} (f : Fin L → H) (x : X) (a : Fin L) (e : ℝ) :
    banditReward f x a e = f a x + e := by rfl
theorem banditReward_def {L : ℕ} (f : Fin L → H) (x : X) (a : Fin L) (e : ℝ) :
    banditReward f x a e = f a x + e := by rfl

/-- Reproducing-property form: $y_t = \langle f_a, k(\cdot, x_t) \rangle_{\mathcal{H}} + e_t$. -/
theorem banditReward_eq_inner [CompleteSpace H] {L : ℕ} (f : Fin L → H) (x : X) (a : Fin L)
    (e : ℝ) : banditReward f x a e = ⟪f a, rkhsFeature H x⟫_ℝ + e := by
  rw [banditReward_def, inner_rkhsFeature]

/-- An arm $a^* \in \{1, \ldots, L\}$ is optimal at $x$ if $\forall a, f_a(x) \le f_{a^*}(x)$. -/
def IsOptimalArm {L : ℕ} (f : Fin L → H) (x : X) (aStar : Fin L) : Prop :=
  ∀ a : Fin L, f a x ≤ f aStar x
@[simp] theorem isOptimalArm_iff {L : ℕ} (f : Fin L → H) (x : X) (aStar : Fin L) :
    IsOptimalArm f x aStar ↔ ∀ a : Fin L, f a x ≤ f aStar x := by rfl

/-- For any nonempty finite arm set ($L > 0$) and covariate $x$, an optimal arm exists. -/
theorem exists_isOptimalArm {L : ℕ} [NeZero L] (f : Fin L → H) (x : X) :
    ∃ aStar : Fin L, IsOptimalArm f x aStar := by
  obtain ⟨aStar, -, haStar⟩ :=
    Finset.exists_max_image Finset.univ (fun a : Fin L ↦ f a x) Finset.univ_nonempty
  exact ⟨aStar, fun a ↦ haStar a (Finset.mem_univ a)⟩

/-- Instantaneous regret $r_t = f_{a^*_t}(x_t) - f_{a_t}(x_t)$ at covariate $x_t$. -/
def instantaneousRegret {L : ℕ} (f : Fin L → H) (x : X) (aStar a : Fin L) : ℝ := f aStar x - f a x
theorem instantaneousRegret_def {L : ℕ} (f : Fin L → H) (x : X) (aStar a : Fin L) :
    instantaneousRegret f x aStar a = f aStar x - f a x := by rfl
@[simp] theorem instantaneousRegret_self {L : ℕ} (f : Fin L → H) (x : X) (a : Fin L) :
    instantaneousRegret f x a a = 0 := sub_self (f a x)
theorem instantaneousRegret_nonneg_of_isOptimalArm {L : ℕ} {f : Fin L → H} {x : X}
    {aStar : Fin L} (ha : IsOptimalArm f x aStar) (a : Fin L) :
    0 ≤ instantaneousRegret f x aStar a := sub_nonneg.mpr (ha a)
theorem instantaneousRegret_eq_inner [CompleteSpace H] {L : ℕ} (f : Fin L → H) (x : X)
    (aStar a : Fin L) :
    instantaneousRegret f x aStar a = ⟪f aStar - f a, rkhsFeature H x⟫_ℝ := by
  rw [inner_sub_left, inner_rkhsFeature, inner_rkhsFeature, instantaneousRegret_def]
theorem IsBoundedRKHS.instantaneousRegret_le [CompleteSpace H] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    {L : ℕ} (f : Fin L → H) (x : X) (aStar a : Fin L) :
    instantaneousRegret f x aStar a ≤ Real.sqrt κ * ‖f aStar - f a‖ := by
  have h := hκ.abs_apply_le_sqrt_mul_norm (f aStar - f a) x
  have hsub : (f aStar - f a) x = instantaneousRegret f x aStar a := by
    simp [instantaneousRegret_def]
  rw [hsub] at h; exact (le_abs_self _).trans h

/-- Cumulative regret $R_T = \sum_{t=1}^T (f_{a^*_t}(X_t) - f_{a_t}(X_t))$ over horizon $T$. -/
def cumulativeRegret {L T : ℕ} (f : Fin L → H) (X_cov : Fin T → X) (aStar a : Fin T → Fin L) : ℝ :=
  ∑ t : Fin T, instantaneousRegret f (X_cov t) (aStar t) (a t)
theorem cumulativeRegret_def {L T : ℕ} (f : Fin L → H) (X_cov : Fin T → X)
    (aStar a : Fin T → Fin L) :
    cumulativeRegret f X_cov aStar a =
      ∑ t : Fin T, instantaneousRegret f (X_cov t) (aStar t) (a t) := by rfl
theorem cumulativeRegret_nonneg_of_forall_isOptimalArm {L T : ℕ} {f : Fin L → H}
    {X_cov : Fin T → X} {aStar : Fin T → Fin L}
    (ha : ∀ t : Fin T, IsOptimalArm f (X_cov t) (aStar t)) (a : Fin T → Fin L) :
    0 ≤ cumulativeRegret f X_cov aStar a :=
  Finset.sum_nonneg fun t _ ↦ instantaneousRegret_nonneg_of_isOptimalArm (ha t) (a t)

/-- Estimation error $\|\hat{f}_a - f_a\|_{\mathcal{H}}$ for arm $a$. -/
noncomputable def armEstimationError {L : ℕ} (fHat f : Fin L → H) (a : Fin L) : ℝ := ‖fHat a - f a‖
omit [InnerProductSpace ℝ H] in
@[simp, grind =] theorem armEstimationError_apply {L : ℕ} (fHat f : Fin L → H) (a : Fin L) :
    armEstimationError fHat f a = ‖fHat a - f a‖ := by rfl
omit [InnerProductSpace ℝ H] in
theorem armEstimationError_def {L : ℕ} (fHat f : Fin L → H) (a : Fin L) :
    armEstimationError fHat f a = ‖fHat a - f a‖ := by rfl
omit [InnerProductSpace ℝ H] in
theorem armEstimationError_nonneg {L : ℕ} (fHat f : Fin L → H) (a : Fin L) :
    0 ≤ armEstimationError fHat f a := norm_nonneg _

/-- The $\epsilon$-greedy arm selection propensity score when $A_t = A$ is the greedy arm. -/
noncomputable def epsGreedyPropensity (L : ℕ) (ε : ℝ) (A a : Fin L) : ℝ :=
  if a = A then 1 - ε else ε / ((L : ℝ) - 1)
theorem epsGreedyPropensity_def (L : ℕ) (ε : ℝ) (A a : Fin L) :
    epsGreedyPropensity L ε A a = if a = A then 1 - ε else ε / ((L : ℝ) - 1) := by rfl
@[simp, grind =] theorem epsGreedyPropensity_self (L : ℕ) (ε : ℝ) (A : Fin L) :
    epsGreedyPropensity L ε A A = 1 - ε := by simp [epsGreedyPropensity]
theorem epsGreedyPropensity_of_ne {L : ℕ} (ε : ℝ) {A a : Fin L} (h : a ≠ A) :
    epsGreedyPropensity L ε A a = ε / ((L : ℝ) - 1) := by simp [epsGreedyPropensity, h]

/-- For $L \ge 2$ and $\epsilon \le (L - 1) / L$, $\epsilon / (L - 1) \le 1 - \epsilon$. -/
theorem eps_div_sub_one_le_one_sub_eps {L : ℕ} (hL : 2 ≤ L) {ε : ℝ}
    (hε_le : ε ≤ ((L : ℝ) - 1) / (L : ℝ)) : ε / ((L : ℝ) - 1) ≤ 1 - ε := by
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  rw [div_le_iff₀ hL1_pos]
  have hmul : ε * (L : ℝ) ≤ (L : ℝ) - 1 := (le_div_iff₀ hL_pos).mp hε_le
  linarith

/-- Uniform lower bound $\epsilon / (L - 1) \le \pi_t(a)$ on every arm's $\epsilon$-greedy
propensity score when $L \ge 2$ and $\epsilon \le (L - 1) / L$. -/
theorem eps_div_sub_one_le_epsGreedyPropensity {L : ℕ} (hL : 2 ≤ L) {ε : ℝ}
    (hε_le : ε ≤ ((L : ℝ) - 1) / (L : ℝ)) (A a : Fin L) :
    ε / ((L : ℝ) - 1) ≤ epsGreedyPropensity L ε A a := by
  rw [epsGreedyPropensity_def]; split_ifs
  · exact eps_div_sub_one_le_one_sub_eps hL hε_le
  · exact le_rfl

/-- Strict positivity of every arm's $\epsilon$-greedy propensity score for $L \ge 2$ and
$0 < \epsilon \le (L - 1) / L$. -/
theorem epsGreedyPropensity_pos {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ ((L : ℝ) - 1) / (L : ℝ)) (A a : Fin L) :
    0 < epsGreedyPropensity L ε A a := by
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  exact (div_pos hε_pos hL1_pos).trans_le (eps_div_sub_one_le_epsGreedyPropensity hL hε_le A a)

/-- Uniform upper bound $1 / \pi_t(a) \le (L - 1) / \epsilon$ on the inverse $\epsilon$-greedy
propensity score. -/
theorem inv_epsGreedyPropensity_le {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ ((L : ℝ) - 1) / (L : ℝ)) (A a : Fin L) :
    1 / epsGreedyPropensity L ε A a ≤ ((L : ℝ) - 1) / ε := by
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  rw [← one_div_div ε ((L : ℝ) - 1)]
  exact one_div_le_one_div_of_le (div_pos hε_pos hL1_pos)
    (eps_div_sub_one_le_epsGreedyPropensity hL hε_le A a)

/-- The $\epsilon$-greedy propensities over the $L - 1$ non-greedy arms sum to $\epsilon$. -/
theorem sum_epsGreedyPropensity_ne_greedy {L : ℕ} (hL : 2 ≤ L) (ε : ℝ) (A : Fin L) :
    ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity L ε A a = ε := by
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1_ne : (L : ℝ) - 1 ≠ 0 := by linarith
  have hcongr : ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity L ε A a =
      ∑ _a ∈ Finset.univ.erase A, (ε / ((L : ℝ) - 1)) :=
    Finset.sum_congr rfl fun a ha ↦ epsGreedyPropensity_of_ne ε (Finset.ne_of_mem_erase ha)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
    mul_div_cancel₀ _ hL1_ne]

/-- The $\epsilon$-greedy propensities over all $L$ arms sum to $1$. -/
theorem sum_epsGreedyPropensity_eq_one {L : ℕ} (hL : 2 ≤ L) (ε : ℝ) (A : Fin L) :
    ∑ a : Fin L, epsGreedyPropensity L ε A a = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ A), epsGreedyPropensity_self,
    sum_epsGreedyPropensity_ne_greedy hL ε A, sub_add_cancel]

/-- The inverse probability weight (IPW) $\hat{\tau}_{s,i} = I\{\hat{a}_s = i\} / \pi_s(i)$. -/
noncomputable def ipwWeight {L : ℕ} (π : Fin L → ℝ) (aHat i : Fin L) : ℝ :=
  if aHat = i then 1 / π i else 0
theorem ipwWeight_def {L : ℕ} (π : Fin L → ℝ) (aHat i : Fin L) :
    ipwWeight π aHat i = if aHat = i then 1 / π i else 0 := by rfl
@[simp, grind =] theorem ipwWeight_self {L : ℕ} (π : Fin L → ℝ) (i : Fin L) :
    ipwWeight π i i = 1 / π i := by simp [ipwWeight]
theorem ipwWeight_of_ne {L : ℕ} (π : Fin L → ℝ) {aHat i : Fin L} (h : aHat ≠ i) :
    ipwWeight π aHat i = 0 := by simp [ipwWeight, h]
theorem ipwWeight_nonneg {L : ℕ} {π : Fin L → ℝ} {i : Fin L} (hπ : 0 ≤ π i) (aHat : Fin L) :
    0 ≤ ipwWeight π aHat i := by
  rw [ipwWeight_def]; split_ifs
  · exact one_div_nonneg.mpr hπ
  · exact le_rfl

/-- Uniform upper bound $\hat{\tau}_{s,i} \le (L - 1) / \epsilon_s$ under $\epsilon$-greedy
exploration. -/
theorem ipwWeight_le_of_epsGreedy {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ ((L : ℝ) - 1) / (L : ℝ)) (A aHat i : Fin L) :
    ipwWeight (epsGreedyPropensity L ε A) aHat i ≤ ((L : ℝ) - 1) / ε := by
  rw [ipwWeight_def]; split_ifs
  · exact inv_epsGreedyPropensity_le hL hε_pos hε_le A i
  · have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    exact (div_pos hL1_pos hε_pos).le

/-- Conditional first moment of the IPW weight: $\sum_a \pi(a) \hat{\tau}_i(a) = 1$. -/
theorem sum_mul_ipwWeight_eq_one {L : ℕ} {π : Fin L → ℝ} {i : Fin L} (hπ : 0 < π i) :
    ∑ a : Fin L, π a * ipwWeight π a i = 1 := by
  simp only [ipwWeight_def, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ i,
    Finset.mem_univ, ite_true]
  exact mul_one_div_cancel hπ.ne'

/-- Conditional second moment of the IPW weight: $\sum_a \pi(a) \hat{\tau}_i(a)^2 = 1 / \pi(i)$. -/
theorem sum_mul_ipwWeight_sq_eq_inv {L : ℕ} {π : Fin L → ℝ} {i : Fin L} (hπ : 0 < π i) :
    ∑ a : Fin L, π a * (ipwWeight π a i) ^ 2 = 1 / π i := by
  have hterm : ∀ a : Fin L,
      π a * (ipwWeight π a i) ^ 2 = if a = i then π i * (1 / π i) ^ 2 else 0 := fun a ↦ by
    by_cases ha : a = i
    · subst ha; simp [ipwWeight_self]
    · simp [ipwWeight_of_ne π ha, ha]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ite_true, sq, ← mul_assoc, mul_one_div_cancel hπ.ne', one_mul]

/-- Under $\epsilon$-greedy arm selection with $L \ge 2$ and $0 < \epsilon \le (L - 1) / L$,
the conditional second moment of the IPW weight is bounded by $(L - 1) / \epsilon$. -/
theorem sum_mul_ipwWeight_sq_le_of_epsGreedy {L : ℕ} (hL : 2 ≤ L) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ ((L : ℝ) - 1) / (L : ℝ)) (A i : Fin L) :
    ∑ a : Fin L, epsGreedyPropensity L ε A a * (ipwWeight (epsGreedyPropensity L ε A) a i) ^ 2 ≤
      ((L : ℝ) - 1) / ε := by
  rw [sum_mul_ipwWeight_sq_eq_inv (epsGreedyPropensity_pos hL hε_pos hε_le A i)]
  exact inv_epsGreedyPropensity_le hL hε_pos hε_le A i

end MABCModelAndPropensities

/-! ### 2. Online IPWKR estimator, optimality, and operator error decompositions -/

section IPWKREstimator

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {X : Type*} [RKHS ℝ H X ℝ]

/-- The IPW empirical covariance operator
$\hat{\Sigma}_{i,t} = \frac{1}{t} \sum_{s=1}^t w_s k(\cdot, X_s) \otimes k(\cdot, X_s)$,
defined on Mathlib's canonical `InnerProductSpace.rankOne ℝ`. -/
noncomputable def empiricalCovOp {t : ℕ} (X_cov : Fin t → X) (w : Fin t → ℝ) : H →L[ℝ] H :=
  (1 / (t : ℝ)) •
    ∑ s : Fin t, w s • rankOne ℝ (rkhsFeature H (X_cov s)) (rkhsFeature H (X_cov s))

theorem empiricalCovOp_def {t : ℕ} (X_cov : Fin t → X) (w : Fin t → ℝ) :
    empiricalCovOp H X_cov w =
      (1 / (t : ℝ)) •
        ∑ s : Fin t, w s • rankOne ℝ (rkhsFeature H (X_cov s)) (rkhsFeature H (X_cov s)) := by rfl

/-- Action of $\hat{\Sigma}_{i,t}$ on $f \in \mathcal{H}$:
$\hat{\Sigma}_{i,t} f = \frac{1}{t} \sum_{s=1}^t w_s f(X_s) k(\cdot, X_s)$. -/
theorem empiricalCovOp_apply {t : ℕ} (X_cov : Fin t → X) (w : Fin t → ℝ) (f : H) :
    empiricalCovOp H X_cov w f =
      (1 / (t : ℝ)) • ∑ s : Fin t, (w s * f (X_cov s)) • rkhsFeature H (X_cov s) := by
  simp only [empiricalCovOp_def, smul_apply, sum_apply, rankOne_apply,
    rkhsFeature_inner, smul_smul]

/-- Bilinear form of the empirical covariance operator. -/
theorem inner_empiricalCovOp {t : ℕ} (X_cov : Fin t → X) (w : Fin t → ℝ) (f g : H) :
    ⟪empiricalCovOp H X_cov w f, g⟫_ℝ =
      (1 / (t : ℝ)) * ∑ s : Fin t, w s * f (X_cov s) * g (X_cov s) := by
  rw [empiricalCovOp_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, rkhsFeature_inner]

theorem isSelfAdjoint_empiricalCovOp {t : ℕ} (X_cov : Fin t → X) (w : Fin t → ℝ) :
    IsSelfAdjoint (empiricalCovOp H X_cov w) := by
  rw [isSelfAdjoint_iff']
  simp only [empiricalCovOp_def, map_smulₛₗ, map_sum, RCLike.conj_to_real, adjoint_rankOne]

theorem empiricalCovOp_nonneg {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) : 0 ≤ empiricalCovOp H X_cov w := by
  rw [empiricalCovOp_def]
  exact smul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ smul_nonneg (hw s) (rankOne_self_nonneg _))

/-- The IPW response signal vector
$\frac{1}{t} \sum_{s=1}^t w_s Y_s k(\cdot, X_s) \in \mathcal{H}$. -/
noncomputable def ipwSignalVec {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) : H :=
  (1 / (t : ℝ)) • ∑ s : Fin t, (w s * Y s) • rkhsFeature H (X_cov s)

theorem ipwSignalVec_def {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) :
    ipwSignalVec H X_cov w Y =
      (1 / (t : ℝ)) • ∑ s : Fin t, (w s * Y s) • rkhsFeature H (X_cov s) := by rfl

theorem inner_ipwSignalVec {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) (f : H) :
    ⟪ipwSignalVec H X_cov w Y, f⟫_ℝ =
      (1 / (t : ℝ)) * ∑ s : Fin t, w s * Y s * f (X_cov s) := by
  rw [ipwSignalVec_def, inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, rkhsFeature_inner]

/-- The IPW noise vector $\frac{1}{t} \sum_{s=1}^t w_s e_s k(\cdot, X_s) \in \mathcal{H}$. -/
noncomputable def ipwNoiseVec {t : ℕ} (X_cov : Fin t → X) (w e : Fin t → ℝ) : H :=
  (1 / (t : ℝ)) • ∑ s : Fin t, (w s * e s) • rkhsFeature H (X_cov s)

theorem ipwNoiseVec_def {t : ℕ} (X_cov : Fin t → X) (w e : Fin t → ℝ) :
    ipwNoiseVec H X_cov w e =
      (1 / (t : ℝ)) • ∑ s : Fin t, (w s * e s) • rkhsFeature H (X_cov s) := by rfl

theorem inner_ipwNoiseVec {t : ℕ} (X_cov : Fin t → X) (w e : Fin t → ℝ) (f : H) :
    ⟪ipwNoiseVec H X_cov w e, f⟫_ℝ = (1 / (t : ℝ)) * ∑ s : Fin t, w s * e s * f (X_cov s) := by
  rw [ipwNoiseVec_def, inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, rkhsFeature_inner]

/-- The online Inverse Probability Weighted Kernel Ridge (IPWKR) regression estimator
$\hat{f}_{i,t} = (\hat{\Sigma}_{i,t} + \lambda I)^{-1}
\left(\frac{1}{t} \sum_{s=1}^t w_s Y_s k(\cdot, X_s)\right)$. -/
noncomputable def ipwkrEstimator {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) (lam : ℝ) : H :=
  resolventOp (empiricalCovOp H X_cov w) lam (ipwSignalVec H X_cov w Y)

theorem ipwkrEstimator_def {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) (lam : ℝ) :
    ipwkrEstimator H X_cov w Y lam =
      resolventOp (empiricalCovOp H X_cov w) lam (ipwSignalVec H X_cov w Y) := by rfl

theorem regOp_empiricalCovOp_ipwkrEstimator {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    regOp (empiricalCovOp H X_cov w) lam (ipwkrEstimator H X_cov w Y lam) =
      ipwSignalVec H X_cov w Y :=
  regOp_resolventOp_apply (empiricalCovOp_nonneg H X_cov hw) hlam (ipwSignalVec H X_cov w Y)

/-- The normalized Tikhonov weighted least-squares objective
$\mathcal{L}_{i,t}(f) = \frac{1}{t} \sum_{s=1}^t w_s (Y_s - \langle f, k(\cdot, X_s) \rangle)^2
+ \lambda \|f\|_{\mathcal{H}}^2$. -/
noncomputable def ipwkrObjective {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) (lam : ℝ)
    (f : H) : ℝ :=
  (1 / (t : ℝ)) * ∑ s : Fin t, w s * (Y s - ⟪f, rkhsFeature H (X_cov s)⟫_ℝ) ^ 2 + lam * ‖f‖ ^ 2

theorem ipwkrObjective_def {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) (lam : ℝ) (f : H) :
    ipwkrObjective H X_cov w Y lam f =
      (1 / (t : ℝ)) * ∑ s : Fin t, w s * (Y s - ⟪f, rkhsFeature H (X_cov s)⟫_ℝ) ^ 2 +
        lam * ‖f‖ ^ 2 := by rfl

theorem ipwkrObjective_eq_quadratic {t : ℕ} (X_cov : Fin t → X) (w Y : Fin t → ℝ) (lam : ℝ)
    (f : H) :
    ipwkrObjective H X_cov w Y lam f =
      (1 / (t : ℝ)) * ∑ s : Fin t, w s * (Y s) ^ 2 -
        2 * ⟪ipwSignalVec H X_cov w Y, f⟫_ℝ +
        ⟪regOp (empiricalCovOp H X_cov w) lam f, f⟫_ℝ := by
  have hreg : ⟪regOp (empiricalCovOp H X_cov w) lam f, f⟫_ℝ =
      (1 / (t : ℝ)) * ∑ s : Fin t, w s * f (X_cov s) * f (X_cov s) + lam * ‖f‖ ^ 2 := by
    rw [regOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, inner_empiricalCovOp]
  rw [ipwkrObjective_def, hreg, inner_ipwSignalVec]
  have hsum :
      ∑ s : Fin t, w s * (Y s - ⟪f, rkhsFeature H (X_cov s)⟫_ℝ) ^ 2 =
        (∑ s : Fin t, w s * (Y s) ^ 2) - 2 * (∑ s : Fin t, w s * Y s * f (X_cov s)) +
          ∑ s : Fin t, w s * f (X_cov s) * f (X_cov s) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_rkhsFeature]; ring
  rw [hsum]; ring

/-- **Exact quadratic completion of the IPWKR objective.** -/
theorem ipwkrObjective_sub_eq_inner_regOp {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    ipwkrObjective H X_cov w Y lam f -
        ipwkrObjective H X_cov w Y lam (ipwkrEstimator H X_cov w Y lam) =
      ⟪regOp (empiricalCovOp H X_cov w) lam (f - ipwkrEstimator H X_cov w Y lam),
        f - ipwkrEstimator H X_cov w Y lam⟫_ℝ := by
  set A : H →L[ℝ] H := regOp (empiricalCovOp H X_cov w) lam
  set fHat : H := ipwkrEstimator H X_cov w Y lam
  have hAfHat : A fHat = ipwSignalVec H X_cov w Y :=
    regOp_empiricalCovOp_ipwkrEstimator H X_cov hw Y hlam
  have hApos : A.IsPositive :=
    nonneg_iff_isPositive.mp (regOp_nonneg (empiricalCovOp_nonneg H X_cov hw) hlam.le)
  have hsym : ⟪A f, fHat⟫_ℝ = ⟪A fHat, f⟫_ℝ := by
    rw [hApos.inner_left_eq_inner_right, real_inner_comm]
  rw [ipwkrObjective_eq_quadratic H X_cov w Y lam f,
    ipwkrObjective_eq_quadratic H X_cov w Y lam fHat, ← hAfHat]
  simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring

/-- **Strong convexity and global optimality of the online IPWKR estimator.** -/
theorem lam_mul_norm_sub_sq_le_ipwkrObjective_sub {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    lam * ‖f - ipwkrEstimator H X_cov w Y lam‖ ^ 2 ≤
      ipwkrObjective H X_cov w Y lam f -
        ipwkrObjective H X_cov w Y lam (ipwkrEstimator H X_cov w Y lam) := by
  rw [ipwkrObjective_sub_eq_inner_regOp H X_cov hw Y hlam f]
  exact inner_regOp_ge (empiricalCovOp_nonneg H X_cov hw) lam _

theorem ipwkrObjective_ipwkrEstimator_le {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    ipwkrObjective H X_cov w Y lam (ipwkrEstimator H X_cov w Y lam) ≤
      ipwkrObjective H X_cov w Y lam f := by
  have h := lam_mul_norm_sub_sq_le_ipwkrObjective_sub H X_cov hw Y hlam f
  have h0 : 0 ≤ lam * ‖f - ipwkrEstimator H X_cov w Y lam‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the IPWKR global minimizer. -/
theorem ipwkrObjective_eq_iff {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    ipwkrObjective H X_cov w Y lam f =
        ipwkrObjective H X_cov w Y lam (ipwkrEstimator H X_cov w Y lam) ↔
      f = ipwkrEstimator H X_cov w Y lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have h := lam_mul_norm_sub_sq_le_ipwkrObjective_sub H X_cov hw Y hlam f
  rw [heq, sub_self] at h
  have h0 : ‖f - ipwkrEstimator H X_cov w Y lam‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h hlam) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

omit [CompleteSpace H] in
/-- Multiplying $\hat{\tau}_{s,i}$ by $Y_s = f_{\hat{a}_s}(X_s) + e_s$ replaces
$f_{\hat{a}_s}(X_s)$ by $f_i(X_s)$, since $\hat{\tau}_{s,i} = 0$ when $\hat{a}_s \ne i$. -/
theorem ipwWeight_mul_banditReward_eq {L : ℕ} (π : Fin L → ℝ) (fVec : Fin L → H) (x : X)
    (aHat i : Fin L) (e : ℝ) :
    ipwWeight π aHat i * banditReward fVec x aHat e = ipwWeight π aHat i * (fVec i x + e) := by
  by_cases h : aHat = i
  · subst h; rw [banditReward_def]
  · simp [ipwWeight_of_ne π h]

/-- **Resolvent representation of the IPWKR estimation error.** -/
theorem ipwkrEstimator_sub_eq_resolventOp {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y e : Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam) (f : H)
    (hY : ∀ s : Fin t, w s * Y s = w s * (f (X_cov s) + e s)) :
    ipwkrEstimator H X_cov w Y lam - f =
      resolventOp (empiricalCovOp H X_cov w) lam (-(lam • f) + ipwNoiseVec H X_cov w e) := by
  have h1 : ipwSignalVec H X_cov w Y = empiricalCovOp H X_cov w f + ipwNoiseVec H X_cov w e := by
    rw [ipwSignalVec_def, empiricalCovOp_apply, ipwNoiseVec_def, ← smul_add,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ by rw [hY s, mul_add, add_smul]
  have hsig : ipwSignalVec H X_cov w Y =
      regOp (empiricalCovOp H X_cov w) lam f + (-(lam • f) + ipwNoiseVec H X_cov w e) := by
    rw [h1, regOp_apply]; abel
  rw [ipwkrEstimator_def, hsig, map_add,
    resolventOp_regOp_apply (empiricalCovOp_nonneg H X_cov hw) hlam f, add_sub_cancel_left]

/-- **Factorized operator representation of the IPWKR estimation error.** -/
theorem ipwkrEstimator_sub_eq_factorized {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y e : Fin t → ℝ) {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) (f : H)
    (hY : ∀ s : Fin t, w s * Y s = w s * (f (X_cov s) + e s)) :
    ipwkrEstimator H X_cov w Y lam - f = resolventSqrt (empiricalCovOp H X_cov w) lam
        ((resolventSqrt (empiricalCovOp H X_cov w) lam ∘L regSqrt SigmaCov lam)
          (resolventSqrt SigmaCov lam (-(lam • f) + ipwNoiseVec H X_cov w e))) := by
  rw [ipwkrEstimator_sub_eq_resolventOp H X_cov hw Y e hlam f hY,
    resolventOp_eq_factorized (empiricalCovOp_nonneg H X_cov hw) hSigma hlam]

/-- **Infinite-dimensional operator-norm bound on the IPWKR estimation error:**
$\|\hat{f}_{i,t} - f\|_{\mathcal{H}} \le \mathcal{S}_1 \mathcal{S}_2 / \sqrt{\lambda}$. -/
theorem norm_ipwkrEstimator_sub_le_div_sqrt_lam {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y e : Fin t → ℝ) {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) (f : H)
    (hY : ∀ s : Fin t, w s * Y s = w s * (f (X_cov s) + e s)) :
    ‖ipwkrEstimator H X_cov w Y lam - f‖ ≤
      estScaleFactor (empiricalCovOp H X_cov w) SigmaCov lam *
        estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) / Real.sqrt lam := by
  set SigmaHat : H →L[ℝ] H := empiricalCovOp H X_cov w
  set u : H := resolventSqrt SigmaCov lam (-(lam • f) + ipwNoiseVec H X_cov w e)
  have hHat : 0 ≤ SigmaHat := empiricalCovOp_nonneg H X_cov hw
  have hnorm1 : ‖resolventSqrt SigmaHat lam‖ ≤ 1 / Real.sqrt lam := norm_resolventSqrt_le hHat hlam
  have hprod : ‖resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam‖ * ‖u‖ =
      estScaleFactor SigmaHat SigmaCov lam *
        estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) := by
    rw [estScaleFactor_def, estResidualNorm_def]
  rw [ipwkrEstimator_sub_eq_factorized H X_cov hw Y e hSigma hlam f hY]
  calc ‖resolventSqrt SigmaHat lam ((resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) u)‖
      ≤ ‖resolventSqrt SigmaHat lam‖ * ‖(resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) u‖ :=
        (resolventSqrt SigmaHat lam).le_opNorm _
    _ ≤ ‖resolventSqrt SigmaHat lam‖ *
          (‖resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          ((resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam).le_opNorm u) (norm_nonneg _)
    _ ≤ (1 / Real.sqrt lam) * (estScaleFactor SigmaHat SigmaCov lam *
          estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e)) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_right hnorm1
          (mul_nonneg (estScaleFactor_nonneg _ _ _) (estResidualNorm_nonneg _ _ _ _))
    _ = estScaleFactor SigmaHat SigmaCov lam *
          estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) / Real.sqrt lam := by ring

/-- **Finite-dimensional operator-norm bound on the IPWKR estimation error under
$(\mathcal{A}_5)$:** $\|\hat{f}_{i,t} - f\|_{\mathcal{H}} \le
\mathcal{S}_1^2 \mathcal{S}_2 / \sqrt{\eta}$. -/
theorem norm_ipwkrEstimator_sub_le_div_sqrt_eta {t : ℕ} (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) (Y e : Fin t → ℝ) {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (hSigma : HasMinEigenvalue SigmaCov η) {lam : ℝ} (hlam : 0 < lam) (f : H)
    (hY : ∀ s : Fin t, w s * Y s = w s * (f (X_cov s) + e s)) :
    ‖ipwkrEstimator H X_cov w Y lam - f‖ ≤
      (estScaleFactor (empiricalCovOp H X_cov w) SigmaCov lam) ^ 2 *
        estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) / Real.sqrt η := by
  set SigmaHat : H →L[ℝ] H := empiricalCovOp H X_cov w
  set u : H := resolventSqrt SigmaCov lam (-(lam • f) + ipwNoiseVec H X_cov w e)
  have hnorm1 : ‖resolventSqrt SigmaHat lam‖ ≤
      estScaleFactor SigmaHat SigmaCov lam / Real.sqrt η :=
    norm_resolventSqrt_le_estScaleFactor_div_sqrt_eta hSigma hlam
  have hprod : ‖(resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) u‖ ≤
      estScaleFactor SigmaHat SigmaCov lam *
        estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) := by
    rw [estScaleFactor_def, estResidualNorm_def]
    exact (resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam).le_opNorm u
  rw [ipwkrEstimator_sub_eq_factorized H X_cov hw Y e hSigma.SigmaCov_nonneg hlam f hY]
  calc ‖resolventSqrt SigmaHat lam ((resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) u)‖
      ≤ ‖resolventSqrt SigmaHat lam‖ *
          (estScaleFactor SigmaHat SigmaCov lam *
            estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e)) :=
        ((resolventSqrt SigmaHat lam).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ ≤ (estScaleFactor SigmaHat SigmaCov lam / Real.sqrt η) *
          (estScaleFactor SigmaHat SigmaCov lam *
            estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e)) :=
        mul_le_mul_of_nonneg_right hnorm1
          (mul_nonneg (estScaleFactor_nonneg _ _ _) (estResidualNorm_nonneg _ _ _ _))
    _ = (estScaleFactor SigmaHat SigmaCov lam) ^ 2 *
          estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) / Real.sqrt η := by ring

/-! ### 3. Sampling and reconstruction operators and implementable Gram-matrix form -/

/-- The sampling operator $S_{t,X} : \mathcal{H} \to \mathbb{R}^t$ given by
$(S_{t,X} f)_s = \frac{1}{\sqrt{t}} f(X_s)$. -/
noncomputable def samplingOp {t : ℕ} (X_cov : Fin t → X) : H →L[ℝ] EuclideanSpace ℝ (Fin t) :=
  (1 / Real.sqrt (t : ℝ)) •
    ∑ s : Fin t, (RKHS.eval H (X_cov s)).smulRight (EuclideanSpace.single s (1 : ℝ))

omit [CompleteSpace H] in
theorem samplingOp_def {t : ℕ} (X_cov : Fin t → X) :
    samplingOp H X_cov =
      (1 / Real.sqrt (t : ℝ)) •
        ∑ s : Fin t, (RKHS.eval H (X_cov s)).smulRight (EuclideanSpace.single s (1 : ℝ)) := by rfl

omit [CompleteSpace H] in
@[simp, grind =]
theorem samplingOp_apply {t : ℕ} (X_cov : Fin t → X) (f : H) (s : Fin t) :
    samplingOp H X_cov f s = (1 / Real.sqrt (t : ℝ)) * f (X_cov s) := by
  simp [samplingOp_def, Pi.single_apply]

/-- The reconstruction operator $S_{t,X}^* : \mathbb{R}^t \to \mathcal{H}$ given by
$S_{t,X}^* \alpha = \frac{1}{\sqrt{t}} \sum_{s=1}^t \alpha_s k(\cdot, X_s)$. -/
noncomputable def reconstructionOp {t : ℕ} (X_cov : Fin t → X) :
    EuclideanSpace ℝ (Fin t) →L[ℝ] H :=
  (1 / Real.sqrt (t : ℝ)) •
    ∑ s : Fin t, (EuclideanSpace.proj s).smulRight (rkhsFeature H (X_cov s))

theorem reconstructionOp_def {t : ℕ} (X_cov : Fin t → X) :
    reconstructionOp H X_cov =
      (1 / Real.sqrt (t : ℝ)) •
        ∑ s : Fin t, (EuclideanSpace.proj s).smulRight (rkhsFeature H (X_cov s)) := by rfl

@[simp, grind =]
theorem reconstructionOp_apply {t : ℕ} (X_cov : Fin t → X) (α : EuclideanSpace ℝ (Fin t)) :
    reconstructionOp H X_cov α =
      (1 / Real.sqrt (t : ℝ)) • ∑ s : Fin t, α s • rkhsFeature H (X_cov s) := by
  simp [reconstructionOp_def]

/-- The $t \times t$ kernel Gram matrix $[K_t]_{s,\ell} = k(X_s, X_\ell)$. -/
noncomputable def gramMatrix {t : ℕ} (X_cov : Fin t → X) : Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun s ℓ ↦ rkhsScalarKernel H (X_cov s) (X_cov ℓ)

@[simp, grind =]
theorem gramMatrix_apply {t : ℕ} (X_cov : Fin t → X) (s ℓ : Fin t) :
    gramMatrix H X_cov s ℓ = rkhsScalarKernel H (X_cov s) (X_cov ℓ) := by rfl

variable {H} in
/-- The diagonal weight operator $\Lambda_{i,t} : \mathbb{R}^t \to \mathbb{R}^t$ acting by
$(\Lambda_{i,t} \alpha)_s = w_s \alpha_s$. -/
noncomputable def weightDiagOp {t : ℕ} (w : Fin t → ℝ) :
    EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
  ∑ s : Fin t, w s • (EuclideanSpace.proj s).smulRight (EuclideanSpace.single s (1 : ℝ))

variable {H} in
@[simp, grind =]
theorem weightDiagOp_apply {t : ℕ} (w : Fin t → ℝ) (α : EuclideanSpace ℝ (Fin t)) (s : Fin t) :
    weightDiagOp w α s = w s * α s := by simp [weightDiagOp, Pi.single_apply]

@[simp]
theorem adjoint_samplingOp {t : ℕ} (X_cov : Fin t → X) :
    (samplingOp H X_cov)† = reconstructionOp H X_cov := by
  refine ContinuousLinearMap.ext fun α ↦ ext_inner_left ℝ fun f ↦ ?_
  rw [adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp only [samplingOp_apply, reconstructionOp_apply, inner_smul_right, inner_sum,
    inner_rkhsFeature]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; ring

@[simp]
theorem adjoint_reconstructionOp {t : ℕ} (X_cov : Fin t → X) :
    (reconstructionOp H X_cov)† = samplingOp H X_cov := by
  rw [← adjoint_samplingOp, adjoint_adjoint]

/-- $S_{t,X} S_{t,X}^* = \frac{1}{t} K_t$ for $t > 0$. -/
theorem samplingOp_comp_reconstructionOp_apply {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    (α : EuclideanSpace ℝ (Fin t)) (s : Fin t) :
    samplingOp H X_cov (reconstructionOp H X_cov α) s =
      (1 / (t : ℝ)) * ∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * α ℓ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsqrt : (1 / Real.sqrt (t : ℝ)) * (1 / Real.sqrt (t : ℝ)) = 1 / (t : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt ht_pos.le]
  rw [samplingOp_apply, reconstructionOp_apply]
  have heval :
      ((1 / Real.sqrt (t : ℝ)) • ∑ ℓ : Fin t, α ℓ • rkhsFeature H (X_cov ℓ)) (X_cov s) =
        (1 / Real.sqrt (t : ℝ)) * ∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * α ℓ := by
    rw [← inner_rkhsFeature, inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, ← rkhsScalarKernel_def,
      rkhsScalarKernel_symm H (X_cov ℓ) (X_cov s), ← gramMatrix_apply, mul_comm]
  rw [heval, ← mul_assoc, hsqrt]

/-- Factorization $\hat{\Sigma}_{i,t} = S_{t,X}^* \Lambda_{i,t} S_{t,X}$ for $t > 0$. -/
theorem empiricalCovOp_eq_reconstructionOp_comp {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    (w : Fin t → ℝ) :
    empiricalCovOp H X_cov w =
      reconstructionOp H X_cov ∘L weightDiagOp w ∘L samplingOp H X_cov := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsqrt : (1 / Real.sqrt (t : ℝ)) * (1 / Real.sqrt (t : ℝ)) = 1 / (t : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt ht_pos.le]
  ext f
  have hsum :
      ∑ s : Fin t, (weightDiagOp w (samplingOp H X_cov f) s) • rkhsFeature H (X_cov s) =
        (1 / Real.sqrt (t : ℝ)) •
          ∑ s : Fin t, (w s * f (X_cov s)) • rkhsFeature H (X_cov s) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [weightDiagOp_apply, samplingOp_apply, smul_smul]; ring_nf
  rw [comp_apply, comp_apply, empiricalCovOp_apply, reconstructionOp_apply, hsum, smul_smul, hsqrt]

theorem ipwSignalVec_eq_reconstructionOp {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    (w : Fin t → ℝ) (Y : EuclideanSpace ℝ (Fin t)) :
    ipwSignalVec H X_cov w Y =
      (1 / Real.sqrt (t : ℝ)) • reconstructionOp H X_cov (weightDiagOp w Y) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsqrt : (1 / Real.sqrt (t : ℝ)) * (1 / Real.sqrt (t : ℝ)) = 1 / (t : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt ht_pos.le]
  simp only [ipwSignalVec_def, reconstructionOp_apply, weightDiagOp_apply, smul_smul, hsqrt]

/-- Operator push-through identity
$(\hat{\Sigma}_{i,t} + \lambda I) S_{t,X}^* =
S_{t,X}^* (\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I)$ for $t > 0$. -/
theorem regOp_empiricalCovOp_comp_reconstructionOp {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    (w : Fin t → ℝ) (lam : ℝ) :
    regOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov =
      reconstructionOp H X_cov ∘L
        (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) := by
  rw [regOp_def, empiricalCovOp_eq_reconstructionOp_comp H ht X_cov w]; ext α; simp

private theorem reconstructionOp_comp_dualGramInverse_eq {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    {lam : ℝ} (hlam : 0 < lam) :
    let B : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
      lam⁻¹ • ((1 : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t)) -
        weightDiagOp w ∘L samplingOp H X_cov ∘L
          resolventOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov)
    reconstructionOp H X_cov ∘L B =
      resolventOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov := by
  intro B
  refine ContinuousLinearMap.ext fun α ↦ ?_
  set R : H →L[ℝ] H := resolventOp (empiricalCovOp H X_cov w) lam
  set v : H := R (reconstructionOp H X_cov α)
  have hv : empiricalCovOp H X_cov w v + lam • v = reconstructionOp H X_cov α := by
    simpa only [regOp_apply] using
      regOp_resolventOp_apply (empiricalCovOp_nonneg H X_cov hw) hlam (reconstructionOp H X_cov α)
  have hcov : reconstructionOp H X_cov (weightDiagOp w (samplingOp H X_cov v)) =
      empiricalCovOp H X_cov w v := by
    rw [empiricalCovOp_eq_reconstructionOp_comp H ht X_cov w, comp_apply, comp_apply]
  have hsub : reconstructionOp H X_cov α - empiricalCovOp H X_cov w v = lam • v := by
    rw [← hv]; abel
  calc (reconstructionOp H X_cov ∘L B) α
      = reconstructionOp H X_cov
          (lam⁻¹ • (α - weightDiagOp w (samplingOp H X_cov v))) := rfl
    _ = lam⁻¹ • (reconstructionOp H X_cov α -
          reconstructionOp H X_cov (weightDiagOp w (samplingOp H X_cov v))) := by
        rw [map_smul, map_sub]
    _ = lam⁻¹ • (lam • v) := by rw [hcov, hsub]
    _ = v := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

private theorem dualGramRegOp_mul_inv_eq_one {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) {lam : ℝ} (hlam : 0 < lam) :
    let A : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
      weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1
    let B : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
      lam⁻¹ • ((1 : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t)) -
        weightDiagOp w ∘L samplingOp H X_cov ∘L
          resolventOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov)
    A * B = 1 ∧ B * A = 1 := by
  intro A B
  have hSB := reconstructionOp_comp_dualGramInverse_eq H ht X_cov hw hlam
  refine ⟨ContinuousLinearMap.ext fun α ↦ ?_, ContinuousLinearMap.ext fun α ↦ ?_⟩
  · change A (B α) = α
    have hSBα : reconstructionOp H X_cov (B α) =
        resolventOp (empiricalCovOp H X_cov w) lam (reconstructionOp H X_cov α) :=
      congr($hSB α)
    set u : EuclideanSpace ℝ (Fin t) :=
      weightDiagOp w (samplingOp H X_cov
        (resolventOp (empiricalCovOp H X_cov w) lam (reconstructionOp H X_cov α)))
    calc A (B α)
        = weightDiagOp w (samplingOp H X_cov (reconstructionOp H X_cov (B α))) + lam • B α := rfl
      _ = u + lam • (lam⁻¹ • (α - u)) := by rw [hSBα]; rfl
      _ = u + (α - u) := by rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      _ = α := add_sub_cancel u α
  · change B (A α) = α
    have hSA_eq := (regOp_empiricalCovOp_comp_reconstructionOp H ht X_cov w lam).symm
    have hSA : reconstructionOp H X_cov (A α) =
        regOp (empiricalCovOp H X_cov w) lam (reconstructionOp H X_cov α) :=
      congr($hSA_eq α)
    have hRSA : resolventOp (empiricalCovOp H X_cov w) lam (reconstructionOp H X_cov (A α)) =
        reconstructionOp H X_cov α := by
      rw [hSA, resolventOp_regOp_apply (empiricalCovOp_nonneg H X_cov hw) hlam]
    set u : EuclideanSpace ℝ (Fin t) :=
      weightDiagOp w (samplingOp H X_cov (reconstructionOp H X_cov α))
    calc B (A α)
        = lam⁻¹ • (A α - weightDiagOp w (samplingOp H X_cov (resolventOp
            (empiricalCovOp H X_cov w) lam (reconstructionOp H X_cov (A α))))) := rfl
      _ = lam⁻¹ • ((u + lam • α) - u) := by rw [hRSA]; rfl
      _ = lam⁻¹ • (lam • α) := by rw [add_sub_cancel_left]
      _ = α := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Invertibility of the dual Gram system operator
$\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I$ on $\mathbb{R}^t$ for $t > 0$, $w \ge 0$, and
$\lambda > 0$, established via the explicit Woodbury inverse
$\lambda^{-1}(I - \Lambda_{i,t} S_{t,X} (\hat{\Sigma}_{i,t} + \lambda I)^{-1} S_{t,X}^*)$. -/
theorem isUnit_dualGramRegOp {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) := by
  obtain ⟨hAB, hBA⟩ := dualGramRegOp_mul_inv_eq_one H ht X_cov hw hlam
  exact ⟨⟨_, _, hAB, hBA⟩, rfl⟩

private theorem ringInverse_dualGramRegOp {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) {lam : ℝ} (hlam : 0 < lam) :
    Ring.inverse (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) =
      lam⁻¹ • ((1 : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t)) -
        weightDiagOp w ∘L samplingOp H X_cov ∘L
          resolventOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov) := by
  obtain ⟨hAB, hBA⟩ := dualGramRegOp_mul_inv_eq_one H ht X_cov hw hlam
  set A := weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1
  set B := lam⁻¹ • ((1 : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t)) -
    weightDiagOp w ∘L samplingOp H X_cov ∘L
      resolventOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov)
  have hunit : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  calc Ring.inverse A = Ring.inverse A * 1 := (mul_one _).symm
    _ = Ring.inverse A * (A * B) := by rw [hAB]
    _ = (Ring.inverse A * A) * B := (mul_assoc _ _ _).symm
    _ = B := by rw [Ring.inverse_mul_cancel A hunit, one_mul]

/-- **Inverted operator push-through identity**:
$(\hat{\Sigma}_{i,t} + \lambda I)^{-1} S_{t,X}^* =
S_{t,X}^* (\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I)^{-1}$ for $t > 0$, $w \ge 0$, and
$\lambda > 0$. -/
theorem resolventOp_empiricalCovOp_comp_reconstructionOp {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    {lam : ℝ} (hlam : 0 < lam) :
    resolventOp (empiricalCovOp H X_cov w) lam ∘L reconstructionOp H X_cov =
      reconstructionOp H X_cov ∘L Ring.inverse
        (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) := by
  rw [ringInverse_dualGramRegOp H ht X_cov hw hlam]
  exact (reconstructionOp_comp_dualGramInverse_eq H ht X_cov hw hlam).symm

/-- Existence and uniqueness of the dual Gram system solution
$(\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I) \alpha = \Lambda_{i,t} Y_t$. -/
theorem existsUnique_dualGram_solution {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) (Y : EuclideanSpace ℝ (Fin t))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! α : EuclideanSpace ℝ (Fin t),
      (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) α =
        weightDiagOp w Y := by
  set A : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
    weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1
  have hA : IsUnit A := isUnit_dualGramRegOp H ht X_cov hw hlam
  refine ⟨Ring.inverse A (weightDiagOp w Y), ?_, fun α hα ↦ ?_⟩
  · change (A * Ring.inverse A) (weightDiagOp w Y) = weightDiagOp w Y
    rw [Ring.mul_inverse_cancel A hA, one_apply_eq_self]
  · calc α = (1 : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t)) α := rfl
      _ = (Ring.inverse A * A) α := by rw [Ring.inverse_mul_cancel A hA]
      _ = Ring.inverse A (A α) := rfl
      _ = Ring.inverse A (weightDiagOp w Y) := by rw [hα]

theorem ipwkrEstimator_eq_reconstructionOp_of_gram_solution {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y : EuclideanSpace ℝ (Fin t)) {lam : ℝ} (hlam : 0 < lam)
    {α : EuclideanSpace ℝ (Fin t)}
    (hα : (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) α =
      weightDiagOp w Y) :
    ipwkrEstimator H X_cov w Y lam =
      (1 / Real.sqrt (t : ℝ)) • reconstructionOp H X_cov α := by
  have hreg :
      regOp (empiricalCovOp H X_cov w) lam
          ((1 / Real.sqrt (t : ℝ)) • reconstructionOp H X_cov α) =
        ipwSignalVec H X_cov w Y := by
    rw [map_smul, ← comp_apply, regOp_empiricalCovOp_comp_reconstructionOp H ht X_cov w lam,
      comp_apply, hα, ipwSignalVec_eq_reconstructionOp H ht X_cov w Y]
  rw [ipwkrEstimator_def, ← hreg,
    resolventOp_regOp_apply (empiricalCovOp_nonneg H X_cov hw) hlam]

/-- **Implementable prediction formula for the online IPWKR estimator (first form of Eq. (5)).** -/
theorem ipwkrEstimator_apply_eq_implementable {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y : EuclideanSpace ℝ (Fin t)) {lam : ℝ} (hlam : 0 < lam)
    {α : EuclideanSpace ℝ (Fin t)}
    (hα : (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) α =
      weightDiagOp w Y)
    (xNext : X) :
    ipwkrEstimator H X_cov w Y lam xNext =
      (1 / (t : ℝ)) * ∑ s : Fin t, rkhsScalarKernel H (X_cov s) xNext * α s := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsqrt : (1 / Real.sqrt (t : ℝ)) * (1 / Real.sqrt (t : ℝ)) = 1 / (t : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt ht_pos.le]
  rw [ipwkrEstimator_eq_reconstructionOp_of_gram_solution H ht X_cov hw Y hlam hα,
    ← inner_rkhsFeature, reconstructionOp_apply, smul_smul, hsqrt, inner_smul_left,
    RCLike.conj_to_real, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, ← rkhsScalarKernel_def, mul_comm]

/-- **Unconditional implementable prediction formula (first form of Eq. (5)):**
for $t > 0$, $w \ge 0$, and $\lambda > 0$,
$\hat{f}_{i,t}(x_{\mathrm{next}}) = \frac{1}{t} \sum_{s=1}^t k(X_s, x_{\mathrm{next}})
((\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I)^{-1} \Lambda_{i,t} Y_t)_s$. -/
theorem ipwkrEstimator_apply_eq_implementable_inverse {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y : EuclideanSpace ℝ (Fin t)) {lam : ℝ} (hlam : 0 < lam) (xNext : X) :
    ipwkrEstimator H X_cov w Y lam xNext =
      (1 / (t : ℝ)) * ∑ s : Fin t, rkhsScalarKernel H (X_cov s) xNext *
        (Ring.inverse
          (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)
          (weightDiagOp w Y)) s := by
  set A := weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1
  have hα : A (Ring.inverse A (weightDiagOp w Y)) = weightDiagOp w Y := by
    change (A * Ring.inverse A) (weightDiagOp w Y) = weightDiagOp w Y
    rw [Ring.mul_inverse_cancel A (isUnit_dualGramRegOp H ht X_cov hw hlam), one_apply_eq_self]
  exact ipwkrEstimator_apply_eq_implementable H ht X_cov hw Y hlam hα xNext

/-- Invertibility of the $t$-scaled dual Gram system operator
$t (\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I) = \Lambda_{i,t} K_t + t \lambda I$ for
$t > 0$, $w \ge 0$, and $\lambda > 0$. -/
theorem isUnit_scaledGramRegOp {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit ((t : ℝ) •
      (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)) := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [← Units.smul_mk0 ht_ne]
  exact (isUnit_dualGramRegOp H ht X_cov hw hlam).smul (Units.mk0 (t : ℝ) ht_ne)

private theorem scaledGramRegOp_apply_eq_iff {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    (w : Fin t → ℝ) (Y β : EuclideanSpace ℝ (Fin t)) (lam : ℝ) :
    ((t : ℝ) •
        (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)) β =
        weightDiagOp w Y ↔
      ∀ s : Fin t, w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) +
        (t : ℝ) * lam * β s = w s * Y s := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [PiLp.ext_iff]
  refine forall_congr' fun s ↦ ?_
  have hcoord :
      (((t : ℝ) •
          (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)) β).ofLp s =
        w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) + (t : ℝ) * lam * β s := by
    simp only [smul_apply, add_apply, comp_apply, one_apply_eq_self, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, weightDiagOp_apply,
      samplingOp_comp_reconstructionOp_apply H ht X_cov β s]
    change (t : ℝ) * (w s * (1 / (t : ℝ) * ∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) +
      lam * β s) = _
    field_simp [ht_ne]
  rw [hcoord, show (weightDiagOp w Y).ofLp s = w s * Y s from weightDiagOp_apply w Y s]

/-- Existence and uniqueness of the unscaled Gram system solution
$(\Lambda_{i,t} K_t + t \lambda I) \beta = \Lambda_{i,t} Y_t$. -/
theorem existsUnique_scaledGram_solution {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) (Y : EuclideanSpace ℝ (Fin t))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! β : EuclideanSpace ℝ (Fin t),
      ∀ s : Fin t, w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) +
        (t : ℝ) * lam * β s = w s * Y s := by
  set L : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
    (t : ℝ) • (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)
  have hL : IsUnit L := isUnit_scaledGramRegOp H ht X_cov hw hlam
  simp_rw [← scaledGramRegOp_apply_eq_iff H ht X_cov w Y _ lam]
  refine ⟨Ring.inverse L (weightDiagOp w Y), ?_, fun β hβ ↦ ?_⟩
  · change (L * Ring.inverse L) (weightDiagOp w Y) = weightDiagOp w Y
    rw [Ring.mul_inverse_cancel L hL, one_apply_eq_self]
  · calc β = (1 : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t)) β := rfl
      _ = (Ring.inverse L * L) β := by rw [Ring.inverse_mul_cancel L hL]
      _ = Ring.inverse L (L β) := rfl
      _ = Ring.inverse L (weightDiagOp w Y) := by rw [hβ]

/-- **Implementable prediction formula in the unscaled Gram system form (second form of Eq. (5)):**
if $\beta \in \mathbb{R}^t$ solves $(\Lambda_{i,t} K_t + t \lambda I) \beta = \Lambda_{i,t} Y_t$,
then $\hat{f}_{i,t}(x_{\mathrm{next}}) = \sum_{s=1}^t k(X_s, x_{\mathrm{next}}) \beta_s$. -/
theorem ipwkrEstimator_apply_eq_scaled_gram {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y : EuclideanSpace ℝ (Fin t)) {lam : ℝ} (hlam : 0 < lam)
    {β : EuclideanSpace ℝ (Fin t)}
    (hβ : ∀ s : Fin t, w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) +
        (t : ℝ) * lam * β s = w s * Y s)
    (xNext : X) :
    ipwkrEstimator H X_cov w Y lam xNext =
      ∑ s : Fin t, rkhsScalarKernel H (X_cov s) xNext * β s := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  set α : EuclideanSpace ℝ (Fin t) := (t : ℝ) • β
  have hα : (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1) α =
      weightDiagOp w Y := by
    ext s
    simp only [add_apply, comp_apply, smul_apply, one_apply_eq_self, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, weightDiagOp_apply,
      samplingOp_comp_reconstructionOp_apply H ht X_cov α s]
    have hα_sum : (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * α ℓ) =
        (t : ℝ) * ∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change gramMatrix H X_cov s ℓ * ((t : ℝ) * β ℓ) = _; ring
    rw [hα_sum]
    calc w s * (1 / (t : ℝ) * ((t : ℝ) * ∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ)) +
          lam * ((t : ℝ) * β s)
        = w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) + (t : ℝ) * lam * β s := by
          field_simp [ht_ne]
      _ = w s * Y s := hβ s
  rw [ipwkrEstimator_apply_eq_implementable H ht X_cov hw Y hlam hα xNext, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change 1 / (t : ℝ) * (rkhsScalarKernel H (X_cov s) xNext * ((t : ℝ) * β s)) = _
  field_simp [ht_ne]

/-- **Unconditional implementable prediction formula in the unscaled Gram system form
(second form of Eq. (5)):** for $t > 0$, $w \ge 0$, and $\lambda > 0$,
$\hat{f}_{i,t}(x_{\mathrm{next}}) = \sum_{s=1}^t k(X_s, x_{\mathrm{next}})
((t (\Lambda_{i,t} S_{t,X} S_{t,X}^* + \lambda I))^{-1} \Lambda_{i,t} Y_t)_s$. -/
theorem ipwkrEstimator_apply_eq_scaled_gram_inverse {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y : EuclideanSpace ℝ (Fin t)) {lam : ℝ} (hlam : 0 < lam) (xNext : X) :
    ipwkrEstimator H X_cov w Y lam xNext =
      ∑ s : Fin t, rkhsScalarKernel H (X_cov s) xNext *
        (Ring.inverse ((t : ℝ) •
          (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1))
          (weightDiagOp w Y)) s := by
  set L : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
    (t : ℝ) • (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)
  have hβ_op : L (Ring.inverse L (weightDiagOp w Y)) = weightDiagOp w Y := by
    change (L * Ring.inverse L) (weightDiagOp w Y) = weightDiagOp w Y
    rw [Ring.mul_inverse_cancel L (isUnit_scaledGramRegOp H ht X_cov hw hlam), one_apply_eq_self]
  have hβ := (scaledGramRegOp_apply_eq_iff H ht X_cov w Y _ lam).mp hβ_op
  exact ipwkrEstimator_apply_eq_scaled_gram H ht X_cov hw Y hlam hβ xNext

private theorem scaledGramMatrix_mulVec_eq {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X)
    (w : Fin t → ℝ) (lam : ℝ) (v : Fin t → ℝ) (s : Fin t) :
    ((Matrix.diagonal w * gramMatrix H X_cov +
        ((t : ℝ) * lam) • (1 : Matrix (Fin t) (Fin t) ℝ)).mulVec v) s =
      (((t : ℝ) • (weightDiagOp w ∘L samplingOp H X_cov ∘L
        reconstructionOp H X_cov + lam • 1)) (WithLp.toLp 2 v)).ofLp s := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, smul_apply, add_apply, comp_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, weightDiagOp_apply,
    samplingOp_comp_reconstructionOp_apply H ht X_cov (WithLp.toLp 2 v) s]
  change w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * v ℓ) + (t : ℝ) * lam * v s =
    (t : ℝ) * (w s * (1 / (t : ℝ) * ∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * v ℓ) + lam * v s)
  field_simp [ht_ne]

/-- Invertibility of the $t \times t$ regularized kernel Gram matrix
$\Lambda_{i,t} K_t + t \lambda I_t \in \mathbb{R}^{t \times t}$ for $t > 0$, $w \ge 0$, and
$\lambda > 0$. -/
theorem isUnit_scaledGramMatrix {t : ℕ} (ht : 0 < t) (X_cov : Fin t → X) {w : Fin t → ℝ}
    (hw : ∀ s : Fin t, 0 ≤ w s) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Matrix.diagonal w * gramMatrix H X_cov +
      ((t : ℝ) * lam) • (1 : Matrix (Fin t) (Fin t) ℝ)) := by
  set M : Matrix (Fin t) (Fin t) ℝ :=
    Matrix.diagonal w * gramMatrix H X_cov + ((t : ℝ) * lam) • (1 : Matrix (Fin t) (Fin t) ℝ)
  set L : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
    (t : ℝ) • (weightDiagOp w ∘L samplingOp H X_cov ∘L reconstructionOp H X_cov + lam • 1)
  have hL : IsUnit L := isUnit_scaledGramRegOp H ht X_cov hw hlam
  let N : Matrix (Fin t) (Fin t) ℝ :=
    Matrix.of fun s ℓ ↦ (Ring.inverse L (EuclideanSpace.single ℓ (1 : ℝ))).ofLp s
  have hMN : M * N = 1 := by
    ext i k
    have hmul : (M * N) i k = (M.mulVec (fun j ↦ N j k)) i := rfl
    rw [hmul, scaledGramMatrix_mulVec_eq H ht X_cov w lam,
      show WithLp.toLp 2 (fun j ↦ N j k) = Ring.inverse L (EuclideanSpace.single k (1 : ℝ)) from
        WithLp.toLp_ofLp 2 _]
    have hLinv : L (Ring.inverse L (EuclideanSpace.single k (1 : ℝ))) =
        EuclideanSpace.single k (1 : ℝ) := by
      change (L * Ring.inverse L) (EuclideanSpace.single k (1 : ℝ)) = _
      rw [Ring.mul_inverse_cancel L hL, one_apply_eq_self]
    rw [hLinv, Matrix.one_apply]
    change Pi.single (M := fun _ : Fin t ↦ ℝ) k (1 : ℝ) i = if i = k then 1 else 0
    rw [Pi.single_apply, eq_comm]
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit (Matrix.det_ne_zero_of_right_inverse hMN))

open scoped Matrix in
/-- **Unconditional matrix-inverse form of Eq. (5):** for $t > 0$, $w \ge 0$, and $\lambda > 0$,
$\hat{f}_{i,t}(x_{\mathrm{next}}) = \sum_{s=1}^t k(X_s, x_{\mathrm{next}})
((\Lambda_{i,t} K_t + t \lambda I_t)^{-1} (\Lambda_{i,t} Y_t))_s$. -/
theorem ipwkrEstimator_apply_eq_scaled_gram_matrix_inv {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y : EuclideanSpace ℝ (Fin t)) {lam : ℝ} (hlam : 0 < lam) (xNext : X) :
    ipwkrEstimator H X_cov w Y lam xNext =
      ∑ s : Fin t, rkhsScalarKernel H (X_cov s) xNext *
        ((Matrix.diagonal w * gramMatrix H X_cov +
          ((t : ℝ) * lam) • (1 : Matrix (Fin t) (Fin t) ℝ))⁻¹ *ᵥ
          (fun s ↦ w s * Y s)) s := by
  set M : Matrix (Fin t) (Fin t) ℝ :=
    Matrix.diagonal w * gramMatrix H X_cov + ((t : ℝ) * lam) • (1 : Matrix (Fin t) (Fin t) ℝ)
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_scaledGramMatrix H ht X_cov hw hlam)
  set β : EuclideanSpace ℝ (Fin t) := WithLp.toLp 2 (M⁻¹ *ᵥ (fun s ↦ w s * Y s))
  have hβ_vec : M.mulVec β.ofLp = fun s ↦ w s * Y s := by
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]
  have hβ : ∀ s : Fin t, w s * (∑ ℓ : Fin t, gramMatrix H X_cov s ℓ * β ℓ) +
      (t : ℝ) * lam * β s = w s * Y s := fun s ↦ by
    have hs := congr_fun hβ_vec s
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at hs
    exact hs
  exact ipwkrEstimator_apply_eq_scaled_gram H ht X_cov hw Y hlam hβ xNext

theorem sum_ipwWeight_smul_rankOne_eq {L : ℕ} {π : Fin L → ℝ} {i : Fin L} (hπ : 0 < π i)
    (x : X) :
    ∑ a : Fin L, π a • (ipwWeight π a i • rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)) =
      rankOne ℝ (rkhsFeature H x) (rkhsFeature H x) := by
  simp_rw [smul_smul, ← Finset.sum_smul, sum_mul_ipwWeight_eq_one hπ, one_smul]

end IPWKREstimator

end Papers.arxiv_2306_17329
