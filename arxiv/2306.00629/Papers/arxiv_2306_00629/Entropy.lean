module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Papers.arxiv_2306_00629.OccupancyMap
public import Papers.arxiv_2306_00629.ConvexAnalysis
public import Papers.arxiv_2306_00629.FeasibleGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Entropy Regularizers, Gradients, Essential Smoothness, and Softmax Optimality

Formalization of Shannon and relative entropy regularizers (Section 2 `\eqref{eq:entropy_reg}`,
Appendix B.1 `\eqref{app:eq:entropy_regularization}`,
`\eqref{app:eq:relative_entropy_regularization}`), convexity, strict convexity on $\mathcal{M}$,
continuity on $\mathbb{R}_+^{nm}$, state-dependent occupancy-measure gradients
(`\label{app:prop:entropy_regularization}`, `\eqref{app:eq:reg_grad}`), the vanishing-policy
theorem, essential smoothness, and the softmax optimal policy characterization
(`\eqref{app:eq:soft_opt_policy}`) from Schlaginhaufen and Kamgarpour, *"Identifiability and
Generalizability in Constrained Inverse Reinforcement Learning"* (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.shannonEntropy`,
  `Papers.arxiv_2306_00629.entropyPolicyReg`, `Papers.arxiv_2306_00629.entropyReg`,
  `Papers.arxiv_2306_00629.relEntropyPolicyReg`, `Papers.arxiv_2306_00629.relEntropyReg`,
  `Papers.arxiv_2306_00629.unnormEntropyReg`,
  `Papers.arxiv_2306_00629.unnormRelEntropyReg`: Shannon and relative entropy regularizers.
- `Papers.arxiv_2306_00629.strictConvexOn_entropyPolicyReg`,
  `Papers.arxiv_2306_00629.convexOn_entropyReg_nonnegOrthant`,
  `Papers.arxiv_2306_00629.strictConvexOn_entropyReg_bellmanFlowSet`,
  `Papers.arxiv_2306_00629.continuousOn_entropyReg_nonnegOrthant`,
  `Papers.arxiv_2306_00629.strictConvexOn_relEntropyPolicyReg`,
  `Papers.arxiv_2306_00629.convexOn_relEntropyReg_nonnegOrthant`,
  `Papers.arxiv_2306_00629.strictConvexOn_relEntropyReg_bellmanFlowSet`,
  `Papers.arxiv_2306_00629.continuousOn_relEntropyReg_nonnegOrthant`: convexity, strict
  convexity on $\mathcal{M}$, and continuity on $\mathbb{R}_+^{nm}$.
- `Papers.arxiv_2306_00629.hasGradientAt_statePolicyReg`,
  `Papers.arxiv_2306_00629.gradient_statePolicyReg_apply`,
  `Papers.arxiv_2306_00629.hasGradientAt_entropyReg`,
  `Papers.arxiv_2306_00629.gradient_entropyReg_apply`,
  `Papers.arxiv_2306_00629.hasGradientAt_relEntropyReg`,
  `Papers.arxiv_2306_00629.gradient_relEntropyReg_apply`,
  `Papers.arxiv_2306_00629.hasGradientAt_unnormEntropyReg`,
  `Papers.arxiv_2306_00629.hasGradientAt_unnormRelEntropyReg`,
  `Papers.arxiv_2306_00629.entropyReg_eq_unnormEntropyReg_of_mem_probSimplex`,
  `gradient_unnormEntropyReg_sub_gradient_entropyReg_mem_potentialShapingSubspace`,
  `Papers.arxiv_2306_00629.exists_gradient_entropyReg_ne_unnorm_oneState`: gradients and
  the one-state ($n = 1$) ambient-extension comparison.
- `Papers.arxiv_2306_00629.stepPMF_ne_zero_of_ne_zero`,
  `Papers.arxiv_2306_00629.stateSum_pos_of_forall_extractedPolicy_pos`,
  `Papers.arxiv_2306_00629.exists_extractedPolicy_eq_zero_of_exists_stateSum_eq_zero`,
  `Papers.arxiv_2306_00629.exists_vanishing_policy_fails_without_slater`: vanishing-policy theorem
  and unreachable-state counterexample without strict positivity.
- `Papers.arxiv_2306_00629.EssentialSmoothOn`,
  `Papers.arxiv_2306_00629.essentialSmoothOn_entropyReg`,
  `Papers.arxiv_2306_00629.essentialSmoothOn_relEntropyReg`: essential smoothness on
  $\mathbb{R}_+^{nm}$.
- `Papers.arxiv_2306_00629.softmax_mem_unconstrainedRLSet`,
  `Papers.arxiv_2306_00629.unconstrainedRLSet_entropyReg_eq_gibbs`: softmax optimal policy
  characterization via `ProbabilityTheory.softOptValue` and `ProbabilityTheory.gibbsPMF`.

## Source correspondence

- Section 2 (`\eqref{eq:entropy_reg}`): `shannonEntropy`, `entropyPolicyReg`.
- Section 4.2: `EssentialSmoothOn`.
- Appendix B.1: `\eqref{app:eq:soft_opt_policy}`
  (`softmax_mem_unconstrainedRLSet`, `unconstrainedRLSet_entropyReg_eq_gibbs`),
  `\eqref{app:eq:entropy_regularization}` (`entropyReg`, `entropyReg_eq_sum_mul_log_div`),
  `\eqref{app:eq:relative_entropy_regularization}` (`relEntropyPolicyReg`, `relEntropyReg`),
  `\label{app:prop:entropy_regularization}` / `\eqref{app:eq:reg_grad}`
  (`hasGradientAt_statePolicyReg` through `exists_gradient_entropyReg_ne_unnorm_oneState`),
  `\label{app:prop:vanishing_policy}` (`stepPMF_ne_zero_of_ne_zero` through
  `exists_vanishing_policy_fails_without_slater`), and `\label{app:cor:essential_smoothness}`
  (`essentialSmoothOn_entropyReg`, `essentialSmoothOn_relEntropyReg`).

## Formalization Notes

- Appendix B.1, Proposition B.2(a): for $n = 1$,
  `entropyReg β` agrees with `unnormEntropyReg β` only on $\Delta_{\mathcal{S} \times
  \mathcal{A}}$, not on an open subset of $\mathbb{R}^{1 \times m}$, so the ambient Euclidean
  gradient of `entropyReg β` on $\mathbb{R}_{>0}^{1 \times m}$ remains $\beta \log
  \boldsymbol{\pi}^{\boldsymbol{\mu}}$ (`exists_gradient_entropyReg_ne_unnorm_oneState`); the
  two gradients differ by a constant vector in $\mathcal{U}$ when $\gamma \neq 1$.
- Appendix B.1, Proposition B.3 and Corollary B.1: literal Assumption 3.2
  ($\mathbf{relint}\,\mathcal{F}
  \neq \emptyset$) is insufficient on MDPs with unreachable states
  (`exists_vanishing_policy_fails_without_slater`), and holds under existence of a strictly
  positive occupancy measure in $\mathcal{M}$.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Shannon and Relative Entropy Regularizers -/

section EntropyRegularizers

variable {S A : Type*}

/-- Discrete Shannon entropy $H(\mathbf{d}) = -\sum_{a \in \mathcal{A}} d(a) \log d(a)$,
using Mathlib's `Real.negMulLog` with $0 \log 0 = 0$. -/
def shannonEntropy [Fintype A] (d : EuclideanSpace ℝ A) : ℝ :=
  ∑ a : A, Real.negMulLog (d a)

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def [Fintype A] (d : EuclideanSpace ℝ A) :
    shannonEntropy d = ∑ a : A, Real.negMulLog (d a) := rfl

/-- Evaluation of `shannonEntropy` as `- ∑ a : A, d a * Real.log (d a)`. -/
@[simp, grind =]
lemma shannonEntropy_eq_neg_sum [Fintype A] (d : EuclideanSpace ℝ A) :
    shannonEntropy d = - ∑ a : A, d a * Real.log (d a) := by
  simp [shannonEntropy_def, Real.negMulLog_def, Finset.sum_neg_distrib]

/-- Continuity of `shannonEntropy` on `EuclideanSpace ℝ A`. -/
@[fun_prop]
lemma continuous_shannonEntropy [Fintype A] :
    Continuous (shannonEntropy : EuclideanSpace ℝ A → ℝ) :=
  continuous_finsetSum _ fun a _ ↦ Real.continuous_negMulLog.comp (PiLp.continuous_apply 2 _ a)

/-- Nonnegativity of `shannonEntropy` on the probability simplex $\Delta_{\mathcal{A}}$. -/
lemma shannonEntropy_nonneg [Fintype A] {d : EuclideanSpace ℝ A} (hd : d ∈ probSimplex A) :
    0 ≤ shannonEntropy d :=
  Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg (hd.1 a)
    ((Finset.single_le_sum (fun a' _ ↦ hd.1 a') (Finset.mem_univ a)).trans_eq hd.2)

/-- Negative Shannon entropy policy regularizer $\Omega(\mathbf{d}) = -\beta H(\mathbf{d})$. -/
def entropyPolicyReg [Fintype A] (β : ℝ) (d : EuclideanSpace ℝ A) : ℝ :=
  -β * shannonEntropy d

/-- Definitional unfolding of `entropyPolicyReg`. -/
lemma entropyPolicyReg_def [Fintype A] (β : ℝ) (d : EuclideanSpace ℝ A) :
    entropyPolicyReg β d = -β * shannonEntropy d := rfl

/-- Evaluation of `entropyPolicyReg` as `β * ∑ a : A, d a * Real.log (d a)`. -/
@[simp, grind =]
lemma entropyPolicyReg_eq_sum [Fintype A] (β : ℝ) (d : EuclideanSpace ℝ A) :
    entropyPolicyReg β d = β * ∑ a : A, d a * Real.log (d a) := by
  rw [entropyPolicyReg_def, shannonEntropy_eq_neg_sum]; ring

/-- Continuity of `entropyPolicyReg β` on `EuclideanSpace ℝ A`. -/
@[fun_prop]
lemma continuous_entropyPolicyReg [Fintype A] (β : ℝ) :
    Continuous (entropyPolicyReg β : EuclideanSpace ℝ A → ℝ) :=
  continuous_const.mul continuous_shannonEntropy

/-- Occupancy-measure negative Shannon entropy regularizer
$f_1(\boldsymbol{\mu}) = -\beta\,\mathbb{E}_{(s, a) \sim \boldsymbol{\mu}}
[H(\boldsymbol{\pi}^{\boldsymbol{\mu}}(\cdot \mid s))]$. -/
def entropyReg [Fintype S] [Fintype A] (β : ℝ) (μ : EuclideanSpace ℝ (S × A)) : ℝ :=
  policyReg (entropyPolicyReg β) μ

/-- Definitional unfolding of `entropyReg`. -/
lemma entropyReg_def [Fintype S] [Fintype A] (β : ℝ) (μ : EuclideanSpace ℝ (S × A)) :
    entropyReg β μ = policyReg (entropyPolicyReg β) μ := rfl

/-- Positive $1$-homogeneity of `entropyReg β` for $c > 0$. -/
lemma entropyReg_smul_pos [Fintype S] [Fintype A] (β : ℝ) {c : ℝ} (hc : 0 < c)
    (μ : EuclideanSpace ℝ (S × A)) :
    entropyReg β (c • μ) = c * entropyReg β μ :=
  policyReg_smul_pos (entropyPolicyReg β) hc μ

private lemma zero_coords_of_stateSum_le_zero [Fintype A] {μ : EuclideanSpace ℝ (S × A)}
    (hμ : ∀ sa, 0 ≤ μ sa) {s : S} (hs : ¬ 0 < stateSum μ s) (a : A) : μ (s, a) = 0 := by
  have hs0 : stateSum μ s = 0 :=
    le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun a' _ ↦ hμ (s, a'))
  exact le_antisymm
    ((Finset.single_le_sum (fun a' _ ↦ hμ (s, a')) (Finset.mem_univ a)).trans hs0.le)
    (hμ (s, a))

/-- Explicit log-ratio formula for `entropyReg` on $\mathbb{R}_+^{nm}$. -/
theorem entropyReg_eq_sum_mul_log_div [Fintype S] [Fintype A] (β : ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ nonnegOrthant (S × A)) :
    entropyReg β μ = β * ∑ sa : S × A, μ sa * Real.log (μ sa / stateSum μ sa.1) := by
  rw [entropyReg_def, policyReg_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : 0 < stateSum μ s
  · rw [ite_eq_left hs, entropyPolicyReg_eq_sum, ← mul_assoc, mul_comm (stateSum μ s) β,
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [condActionDist_apply, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
  · rw [ite_eq_right hs]
    simp [zero_coords_of_stateSum_le_zero hμ hs]

/-- Evaluates `entropyReg β` at a policy occupancy measure
$\boldsymbol{\mu}^{\boldsymbol{\pi}}$. -/
theorem entropyReg_occupancyMeasure [Fintype S] [Fintype A] (β : ℝ) (P : S → A → PMF S)
    (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    entropyReg β (occupancyMeasure P ν₀ hγ₀ hγ₁ π) =
      β * ∑ s : S, stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s *
        ∑ a : A, (π s a).toReal * Real.log (π s a).toReal := by
  rw [entropyReg_def, policyReg_occupancyMeasure, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [entropyPolicyReg_eq_sum]; simp only [toEuclid_apply]; ring

/-- Relative entropy (Kullback–Leibler divergence) policy regularizer
$\Omega_{s}(\mathbf{d}) = \beta\,D_{\mathrm{KL}}(\mathbf{d} \parallel \mathbf{q})$. -/
def relEntropyPolicyReg [Fintype A] (β : ℝ) (q : PMF A) (d : EuclideanSpace ℝ A) : ℝ :=
  β * ∑ a : A, d a * Real.log (d a / (q a).toReal)

/-- Definitional unfolding of `relEntropyPolicyReg`. -/
lemma relEntropyPolicyReg_def [Fintype A] (β : ℝ) (q : PMF A) (d : EuclideanSpace ℝ A) :
    relEntropyPolicyReg β q d = β * ∑ a : A, d a * Real.log (d a / (q a).toReal) := rfl

private lemma mul_log_div_eq_sub {x c : ℝ} (hc : c ≠ 0) :
    x * Real.log (x / c) = x * Real.log x - x * Real.log c := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hc, mul_sub])]

/-- Decomposition of `relEntropyPolicyReg β q` as `entropyPolicyReg β` minus a linear functional
when `∀ a, 0 < (q a).toReal`. -/
lemma relEntropyPolicyReg_eq_entropyPolicyReg_sub [Fintype A] (β : ℝ) {q : PMF A}
    (hq : ∀ a : A, 0 < (q a).toReal) (d : EuclideanSpace ℝ A) :
    relEntropyPolicyReg β q d =
      entropyPolicyReg β d - β * ∑ a : A, d a * Real.log (q a).toReal := by
  rw [relEntropyPolicyReg_def, entropyPolicyReg_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ mul_log_div_eq_sub (hq a).ne'

/-- Continuity of `relEntropyPolicyReg β q` on $\Delta_{\mathcal{A}}$ when
`∀ a, 0 < (q a).toReal`. -/
lemma continuousOn_relEntropyPolicyReg [Fintype A] (β : ℝ) {q : PMF A}
    (hq : ∀ a : A, 0 < (q a).toReal) :
    ContinuousOn (relEntropyPolicyReg β q) (probSimplex A) := by
  rw [show (relEntropyPolicyReg β q : EuclideanSpace ℝ A → ℝ) =
      fun d ↦ entropyPolicyReg β d - β * ∑ a : A, d a * Real.log (q a).toReal from
    funext (relEntropyPolicyReg_eq_entropyPolicyReg_sub β hq)]
  exact ((continuous_entropyPolicyReg β).sub
    (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      (PiLp.continuous_apply 2 _ a).mul continuous_const))).continuousOn

/-- Occupancy-measure relative entropy regularizer
$f_2(\boldsymbol{\mu}) = \beta\,\mathbb{E}_{(s, a) \sim \boldsymbol{\mu}}
[D_{\mathrm{KL}}(\boldsymbol{\pi}^{\boldsymbol{\mu}}(\cdot \mid s) \parallel
\boldsymbol{\pi}_0(\cdot \mid s))]$. -/
def relEntropyReg [Fintype S] [Fintype A] (β : ℝ) (π₀ : S → PMF A)
    (μ : EuclideanSpace ℝ (S × A)) : ℝ :=
  statePolicyReg (fun s ↦ relEntropyPolicyReg β (π₀ s)) μ

/-- Definitional unfolding of `relEntropyReg`. -/
lemma relEntropyReg_def [Fintype S] [Fintype A] (β : ℝ) (π₀ : S → PMF A)
    (μ : EuclideanSpace ℝ (S × A)) :
    relEntropyReg β π₀ μ = statePolicyReg (fun s ↦ relEntropyPolicyReg β (π₀ s)) μ := rfl

/-- On $\mathbb{R}_+^{nm}$, when `π₀ > 0`, `relEntropyReg β π₀ μ` equals `entropyReg β μ` minus
the linear cross-entropy term $\beta \sum_{s,a} \mu(s, a)\log \pi_0(a \mid s)$. -/
theorem relEntropyReg_eq_entropyReg_sub [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ nonnegOrthant (S × A)) :
    relEntropyReg β π₀ μ =
      entropyReg β μ - β * ∑ sa : S × A, μ sa * Real.log (π₀ sa.1 sa.2).toReal := by
  rw [relEntropyReg_def, statePolicyReg_def, entropyReg_def, policyReg_def, Fintype.sum_prod_type,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : 0 < stateSum μ s
  · rw [ite_eq_left hs, ite_eq_left hs, relEntropyPolicyReg_eq_entropyPolicyReg_sub β (hπ₀ s),
      mul_sub, sub_right_inj, ← mul_assoc, mul_comm (stateSum μ s) β, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [condActionDist_apply, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
  · rw [ite_eq_right hs, ite_eq_right hs]
    simp [zero_coords_of_stateSum_le_zero hμ hs]

/-- Positive $1$-homogeneity of `relEntropyReg β π₀` for $c > 0$ when
`∀ s a, 0 < (π₀ s a).toReal` and $\boldsymbol{\mu} \in \mathbb{R}_+^{nm}$. -/
lemma relEntropyReg_smul_pos [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) {c : ℝ} (hc : 0 < c)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ nonnegOrthant (S × A)) :
    relEntropyReg β π₀ (c • μ) = c * relEntropyReg β π₀ μ := by
  have hcμ : c • μ ∈ nonnegOrthant (S × A) := fun sa ↦ mul_nonneg hc.le (hμ sa)
  rw [relEntropyReg_eq_entropyReg_sub β hπ₀ hcμ, relEntropyReg_eq_entropyReg_sub β hπ₀ hμ,
    entropyReg_smul_pos β hc μ, mul_sub]
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Explicit log-ratio formula for `relEntropyReg` on $\mathbb{R}_+^{nm}$ when
`∀ s a, 0 < (π₀ s a).toReal`. -/
theorem relEntropyReg_eq_sum_mul_log_div [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ nonnegOrthant (S × A)) :
    relEntropyReg β π₀ μ =
      β * ∑ sa : S × A, μ sa * Real.log (condActionDist μ sa.1 sa.2 / (π₀ sa.1 sa.2).toReal) := by
  rw [relEntropyReg_eq_entropyReg_sub β hπ₀ hμ, entropyReg_eq_sum_mul_log_div β hμ,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ⟨s, a⟩ _ ↦ ?_
  dsimp only
  by_cases hμsa : μ (s, a) = 0
  · simp [hμsa]
  · have hs_pos : 0 < stateSum μ s := by
      rw [stateSum_apply]
      exact (lt_of_le_of_ne (hμ (s, a)) (Ne.symm hμsa)).trans_le
        (Finset.single_le_sum (fun a' _ ↦ hμ (s, a')) (Finset.mem_univ a))
    rw [condActionDist_apply, Real.log_div (div_ne_zero hμsa hs_pos.ne') (hπ₀ s a).ne', mul_sub]

/-- Unnormalized occupancy-measure negative Shannon entropy regularizer
$f(\boldsymbol{\mu}) = -\beta H(\boldsymbol{\mu}) = \beta \sum_{s, a} \mu(s, a) \log \mu(s, a)$. -/
def unnormEntropyReg [Fintype S] [Fintype A] (β : ℝ) (μ : EuclideanSpace ℝ (S × A)) : ℝ :=
  β * ∑ sa : S × A, μ sa * Real.log (μ sa)

/-- Definitional unfolding of `unnormEntropyReg`. -/
lemma unnormEntropyReg_def [Fintype S] [Fintype A] (β : ℝ) (μ : EuclideanSpace ℝ (S × A)) :
    unnormEntropyReg β μ = β * ∑ sa : S × A, μ sa * Real.log (μ sa) := rfl

/-- Evaluation of `unnormEntropyReg`. -/
@[simp, grind =]
lemma unnormEntropyReg_apply [Fintype S] [Fintype A] (β : ℝ) (μ : EuclideanSpace ℝ (S × A)) :
    unnormEntropyReg β μ = β * ∑ sa : S × A, μ sa * Real.log (μ sa) := rfl

/-- Continuity of `unnormEntropyReg β` on `EuclideanSpace ℝ (S × A)`. -/
@[fun_prop]
lemma continuous_unnormEntropyReg [Fintype S] [Fintype A] (β : ℝ) :
    Continuous (unnormEntropyReg β : EuclideanSpace ℝ (S × A) → ℝ) :=
  continuous_const.mul (continuous_finsetSum _ fun sa _ ↦
    Real.continuous_mul_log.comp (PiLp.continuous_apply 2 _ sa))

/-- Unnormalized occupancy-measure relative entropy regularizer
$\beta \sum_{s, a} \mu(s, a) \log(\mu(s, a) / \pi_0(a \mid s))$. -/
def unnormRelEntropyReg [Fintype S] [Fintype A] (β : ℝ) (π₀ : S → PMF A)
    (μ : EuclideanSpace ℝ (S × A)) : ℝ :=
  β * ∑ sa : S × A, μ sa * Real.log (μ sa / (π₀ sa.1 sa.2).toReal)

/-- Definitional unfolding of `unnormRelEntropyReg`. -/
lemma unnormRelEntropyReg_def [Fintype S] [Fintype A] (β : ℝ) (π₀ : S → PMF A)
    (μ : EuclideanSpace ℝ (S × A)) :
    unnormRelEntropyReg β π₀ μ =
      β * ∑ sa : S × A, μ sa * Real.log (μ sa / (π₀ sa.1 sa.2).toReal) := rfl

/-- Evaluation of `unnormRelEntropyReg`. -/
@[simp, grind =]
lemma unnormRelEntropyReg_apply [Fintype S] [Fintype A] (β : ℝ) (π₀ : S → PMF A)
    (μ : EuclideanSpace ℝ (S × A)) :
    unnormRelEntropyReg β π₀ μ =
      β * ∑ sa : S × A, μ sa * Real.log (μ sa / (π₀ sa.1 sa.2).toReal) := rfl

/-- Decomposition of `unnormRelEntropyReg` as `unnormEntropyReg` minus a linear functional when
`π₀ > 0`. -/
lemma unnormRelEntropyReg_eq_unnormEntropyReg_sub [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) (μ : EuclideanSpace ℝ (S × A)) :
    unnormRelEntropyReg β π₀ μ =
      unnormEntropyReg β μ - β * ∑ sa : S × A, μ sa * Real.log (π₀ sa.1 sa.2).toReal := by
  rw [unnormRelEntropyReg_def, unnormEntropyReg_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun sa _ ↦ mul_log_div_eq_sub (hπ₀ sa.1 sa.2).ne'

end EntropyRegularizers

/-! ### Convexity, Strict Convexity on `M`, and Continuity on `nonnegOrthant` -/

section EntropyConvexityAndContinuity

variable {S A : Type*}

private lemma continuousOn_statePolicyReg_nonnegOrthant [Fintype S] [Fintype A]
    {Ω : S → EuclideanSpace ℝ A → ℝ} (hΩ : ∀ s, ContinuousOn (Ω s) (probSimplex A)) :
    ContinuousOn (statePolicyReg Ω) (nonnegOrthant (S × A)) := by
  by_cases hA : IsEmpty A
  · rw [show statePolicyReg Ω = fun _ ↦ 0 from
      funext fun μ ↦ by simp [statePolicyReg_def, stateSum_apply]]
    exact continuousOn_const
  · rw [not_isEmpty_iff] at hA
    classical
    obtain ⟨a₀⟩ := hA
    have hd₀ : toEuclid (fun a ↦ if a = a₀ then (1 : ℝ) else 0) ∈ probSimplex A :=
      ⟨fun a ↦ by simp only [toEuclid_apply]; split_ifs <;> norm_num, by simp⟩
    have hbound : ∀ s : S, ∃ C : ℝ, 0 ≤ C ∧ ∀ d ∈ probSimplex A, |Ω s d| ≤ C := fun s ↦ by
      obtain ⟨C, hC⟩ := isCompact_probSimplex.exists_bound_of_continuousOn (hΩ s)
      exact ⟨C, (norm_nonneg (Ω s _)).trans (hC _ hd₀), fun d hd ↦ hC d hd⟩
    choose C hC_nn hC_bound using hbound
    have hsum_cont : ∀ s : S, Continuous fun μ : EuclideanSpace ℝ (S × A) ↦ stateSum μ s :=
      fun s ↦ continuous_finsetSum _ fun a _ ↦ PiLp.continuous_apply 2 _ (s, a)
    have hterm_cont : ∀ s : S, ContinuousOn
        (fun μ : EuclideanSpace ℝ (S × A) ↦
          if 0 < stateSum μ s then stateSum μ s * Ω s (condActionDist μ s) else 0)
        (nonnegOrthant (S × A)) := fun s μ₀ hμ₀ ↦ by
      by_cases hs₀ : 0 < stateSum μ₀ s
      · let U : Set (EuclideanSpace ℝ (S × A)) := {ν | 0 < stateSum ν s}
        have hU_nhds : U ∈ 𝓝 μ₀ := (isOpen_lt continuous_const (hsum_cont s)).mem_nhds hs₀
        have hev : (fun μ ↦ if 0 < stateSum μ s then stateSum μ s * Ω s (condActionDist μ s)
            else 0) =ᶠ[𝓝 μ₀] fun μ ↦ stateSum μ s * Ω s (condActionDist μ s) :=
          Filter.eventually_of_mem hU_nhds fun _ hν ↦ ite_eq_left hν
        refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hev.filter_mono nhdsWithin_le_nhds)
          (ite_eq_left hs₀)
        have hslice_cont : Continuous fun μ : EuclideanSpace ℝ (S × A) ↦ stateSlice μ s :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ PiLp.continuous_apply 2 _ (s, a))
        have hcond_cont :
            ContinuousWithinAt (fun μ ↦ condActionDist μ s) (nonnegOrthant (S × A)) μ₀ :=
          ((hsum_cont s).continuousWithinAt.inv₀ hs₀.ne').tendsto.smul
            hslice_cont.continuousWithinAt.tendsto
        have hΩ_cont : ContinuousWithinAt (fun μ ↦ Ω s (condActionDist μ s))
            (nonnegOrthant (S × A) ∩ U) μ₀ :=
          (hΩ s _ (condActionDist_mem_probSimplex hμ₀ hs₀)).tendsto.comp
            ((hcond_cont.mono Set.inter_subset_left).tendsto_nhdsWithin fun _ ⟨hν, hνs⟩ ↦
              condActionDist_mem_probSimplex hν hνs)
        exact (hsum_cont s).continuousWithinAt.mul
          (hΩ_cont.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hU_nhds))
      · have hs0 : stateSum μ₀ s = 0 :=
          le_antisymm (not_lt.1 hs₀) (Finset.sum_nonneg fun a _ ↦ hμ₀ (s, a))
        rw [ContinuousWithinAt, ite_eq_right hs₀, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hsum_cont s).continuousAt
          (ε / (C s + 1)) (div_pos hε (by linarith [hC_nn s]))
        refine ⟨δ, hδ, fun {ν} hν hdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero]
        have hsum_dist : stateSum ν s < ε / (C s + 1) := by
          have h := hball hdist
          rw [hs0, Real.dist_eq, sub_zero, stateSum_apply,
            abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ hν (s, a))] at h
          exact h
        by_cases hνs : 0 < stateSum ν s
        · rw [ite_eq_left hνs, abs_mul, abs_of_pos hνs]
          have hle := mul_le_mul_of_nonneg_left
            (hC_bound s _ (condActionDist_mem_probSimplex hν hνs)) hνs.le
          have hlt : stateSum ν s * C s ≤ stateSum ν s * (C s + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hνs.le
          have hε' : stateSum ν s * (C s + 1) < ε :=
            (lt_div_iff₀ (by linarith [hC_nn s] : 0 < C s + 1)).1 hsum_dist
          linarith
        · rwa [ite_eq_right hνs, abs_zero]
    rw [show statePolicyReg Ω = fun μ ↦ ∑ s : S,
        (if 0 < stateSum μ s then stateSum μ s * Ω s (condActionDist μ s) else 0) from
      funext (statePolicyReg_def Ω)]
    exact continuousOn_finsetSum _ fun s _ ↦ hterm_cont s

/-- **Strict convexity of negative Shannon entropy** on $\Delta_{\mathcal{A}}$ for $\beta > 0$. -/
theorem strictConvexOn_entropyPolicyReg [Fintype A] {β : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ (probSimplex A) (entropyPolicyReg β) := by
  refine ⟨convex_probSimplex, fun d₁ hd₁ d₂ hd₂ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ a₀ : A, d₁ a₀ ≠ d₂ a₀ := by
    by_contra h; push Not at h; exact hne (by ext i; exact h i)
  obtain ⟨a₀, ha₀⟩ := hex
  simp only [entropyPolicyReg_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_lt :
      ∑ i : A, (a * d₁ i + b * d₂ i) * Real.log (a * d₁ i + b * d₂ i) <
        a * ∑ i : A, d₁ i * Real.log (d₁ i) + b * ∑ i : A, d₂ i * Real.log (d₂ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · simpa only [smul_eq_mul] using
        Real.convexOn_mul_log.2 (hd₁.1 i) (hd₂.1 i) ha.le hb.le hab
    · simpa only [smul_eq_mul] using
        Real.strictConvexOn_mul_log.2 (hd₁.1 a₀) (hd₂.1 a₀) ha₀ ha hb hab
  linarith [mul_lt_mul_of_pos_left hsum_lt hβ]

private lemma convexOn_entropyPolicyReg_probSimplex [Fintype A] {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (probSimplex A) (entropyPolicyReg β) := by
  refine ⟨convex_probSimplex, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  simp only [entropyPolicyReg_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hle : ∑ i : A, (a * d₁ i + b * d₂ i) * Real.log (a * d₁ i + b * d₂ i) ≤
      a * ∑ i : A, d₁ i * Real.log (d₁ i) + b * ∑ i : A, d₂ i * Real.log (d₂ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using Real.convexOn_mul_log.2 (hd₁.1 i) (hd₂.1 i) ha hb hab
  linarith [mul_le_mul_of_nonneg_left hle hβ]

/-- Convexity of `entropyReg β` on $\mathbb{R}_+^{nm}$ for $\beta \ge 0$. -/
theorem convexOn_entropyReg_nonnegOrthant [Fintype S] [Fintype A] {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (nonnegOrthant (S × A)) (entropyReg β) :=
  convexOn_policyReg_nonnegOrthant (convexOn_entropyPolicyReg_probSimplex hβ)

private lemma strictConvexOn_statePolicyReg_bellmanFlowSet_any [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Ω : S → EuclideanSpace ℝ A → ℝ} (hΩ : ∀ s, StrictConvexOn ℝ (probSimplex A) (Ω s)) :
    StrictConvexOn ℝ (bellmanFlowSet P ν₀ γ) (statePolicyReg Ω) := by
  by_cases hA : Nonempty A
  · exact strictConvexOn_statePolicyReg_bellmanFlowSet P ν₀ hγ₀ hγ₁ hΩ
  · rw [not_nonempty_iff] at hA
    have hemp : bellmanFlowSet P ν₀ γ = ∅ := Set.eq_empty_of_forall_notMem fun μ hμ ↦ by
      have h1 := (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁ hμ).2
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    rw [hemp]
    exact ⟨convex_empty, fun _ hx ↦ False.elim hx⟩

/-- Strict convexity of `entropyReg β` on the Bellman occupancy polytope $\mathcal{M}$ for
$\beta > 0$ and $\gamma \in [0, 1)$. -/
theorem strictConvexOn_entropyReg_bellmanFlowSet [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ (bellmanFlowSet P ν₀ γ) (entropyReg β) :=
  strictConvexOn_statePolicyReg_bellmanFlowSet_any P ν₀ hγ₀ hγ₁
    (fun _ ↦ strictConvexOn_entropyPolicyReg hβ)

/-- Continuity of `entropyReg β` on $\mathbb{R}_+^{nm}$. -/
theorem continuousOn_entropyReg_nonnegOrthant [Fintype S] [Fintype A] (β : ℝ) :
    ContinuousOn (entropyReg β) (nonnegOrthant (S × A)) :=
  continuousOn_statePolicyReg_nonnegOrthant fun _ ↦ (continuous_entropyPolicyReg β).continuousOn

/-- Strict convexity of `relEntropyPolicyReg β q` on $\Delta_{\mathcal{A}}$ for $\beta > 0$ when
`∀ a, 0 < (q a).toReal`. -/
theorem strictConvexOn_relEntropyPolicyReg [Fintype A] {β : ℝ} (hβ : 0 < β) {q : PMF A}
    (hq : ∀ a : A, 0 < (q a).toReal) :
    StrictConvexOn ℝ (probSimplex A) (relEntropyPolicyReg β q) := by
  refine ⟨convex_probSimplex, fun d₁ hd₁ d₂ hd₂ hne a b ha hb hab ↦ ?_⟩
  simp only [relEntropyPolicyReg_eq_entropyPolicyReg_sub β hq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hlt := (strictConvexOn_entropyPolicyReg hβ).2 hd₁ hd₂ hne ha hb hab
  simp only [smul_eq_mul] at hlt
  have hlin : β * ∑ i : A, (a * d₁ i + b * d₂ i) * Real.log (q i).toReal =
      a * (β * ∑ i : A, d₁ i * Real.log (q i).toReal) +
        b * (β * ∑ i : A, d₂ i * Real.log (q i).toReal) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  linarith

/-- Convexity of `relEntropyReg β π₀` on $\mathbb{R}_+^{nm}$ for $\beta \ge 0$ when
`∀ s a, 0 < (π₀ s a).toReal`. -/
theorem convexOn_relEntropyReg_nonnegOrthant [Fintype S] [Fintype A] {β : ℝ} (hβ : 0 ≤ β)
    {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) :
    ConvexOn ℝ (nonnegOrthant (S × A)) (relEntropyReg β π₀) := by
  refine convexOn_statePolicyReg_nonnegOrthant fun s ↦ ⟨convex_probSimplex, fun d₁ hd₁ d₂ hd₂
      a b ha hb hab ↦ ?_⟩
  simp only [relEntropyPolicyReg_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hle : ∑ i : A, (a * d₁ i + b * d₂ i) * Real.log ((a * d₁ i + b * d₂ i) / (π₀ s i).toReal) ≤
      a * ∑ i : A, d₁ i * Real.log (d₁ i / (π₀ s i).toReal) +
        b * ∑ i : A, d₂ i * Real.log (d₂ i / (π₀ s i).toReal) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hπ₀ s i).ne'
    have hconv := Real.convexOn_mul_log.2 (hd₁.1 i) (hd₂.1 i) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [mul_log_div_eq_sub hi, mul_log_div_eq_sub hi, mul_log_div_eq_sub hi]
    linarith
  linarith [mul_le_mul_of_nonneg_left hle hβ]

/-- Strict convexity of `relEntropyReg β π₀` on the Bellman occupancy polytope $\mathcal{M}$ for
$\beta > 0$ and $\gamma \in [0, 1)$ when `∀ s a, 0 < (π₀ s a).toReal`. -/
theorem strictConvexOn_relEntropyReg_bellmanFlowSet [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (hβ : 0 < β) {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) :
    StrictConvexOn ℝ (bellmanFlowSet P ν₀ γ) (relEntropyReg β π₀) :=
  strictConvexOn_statePolicyReg_bellmanFlowSet_any P ν₀ hγ₀ hγ₁
    (fun s ↦ strictConvexOn_relEntropyPolicyReg hβ (hπ₀ s))

/-- Continuity of `relEntropyReg β π₀` on $\mathbb{R}_+^{nm}$ when
`∀ s a, 0 < (π₀ s a).toReal`. -/
theorem continuousOn_relEntropyReg_nonnegOrthant [Fintype S] [Fintype A] (β : ℝ)
    {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) :
    ContinuousOn (relEntropyReg β π₀) (nonnegOrthant (S × A)) :=
  continuousOn_statePolicyReg_nonnegOrthant fun s ↦ continuousOn_relEntropyPolicyReg β (hπ₀ s)

end EntropyConvexityAndContinuity

/-! ### Gradients on `interior (nonnegOrthant (S × A))` and One-State Comparison -/

section EntropyGradients

variable {S A : Type*}

private lemma hasFDerivAt_clm_normed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt L L x :=
  L.hasFDerivAt

private lemma hasGradientAt_const_mul_sum_mul [Fintype S] [Fintype A] (β : ℝ) (c : S × A → ℝ)
    (μ : EuclideanSpace ℝ (S × A)) :
    HasGradientAt (fun ν : EuclideanSpace ℝ (S × A) ↦ β * ∑ sa : S × A, ν sa * c sa)
      (toEuclid fun sa : S × A ↦ β * c sa) μ := by
  let L : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ :=
    { toFun := fun ν ↦ β * ∑ sa : S × A, ν sa * c sa
      map_add' := fun ν₁ ν₂ ↦ by
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun t ν ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring
      cont := by fun_prop }
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (S × A)))
      (toEuclid fun sa : S × A ↦ β * c sa) = L := by
    ext h
    rw [InnerProductSpace.toDual_apply_apply, inner_euclid_eq_sum]
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      toEuclid_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun sa _ ↦ by ring
  rw [hdual]
  exact hasFDerivAt_clm_normed L μ

/-- **General gradient formula for state-dependent policy regularizers**: at any
$\boldsymbol{\mu} \in \mathbf{int}\,\mathbb{R}_+^{nm}$, valid for every finite state space
$\mathcal{S}$ (both $n = 1$ and $n > 1$), if each $\Omega_s$ has gradient $\mathbf{g}_s$ at
$\boldsymbol{\mu}_s / \nu(s)$, then the Euclidean gradient of `statePolicyReg Ω` at
$\boldsymbol{\mu}$ has $(s, a)$-coordinate $\Omega_s(\boldsymbol{\pi}^{\boldsymbol{\mu}}(\cdot
\mid s)) + g_s(a) - \sum_{a'} \pi^{\boldsymbol{\mu}}(a' \mid s)\,g_s(a')$. -/
theorem hasGradientAt_statePolicyReg [Fintype S] [Fintype A]
    {Ω : S → EuclideanSpace ℝ A → ℝ} {g : S → EuclideanSpace ℝ A}
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ interior (nonnegOrthant (S × A)))
    (hΩ : ∀ s : S, HasGradientAt (Ω s) (g s) (condActionDist μ s)) :
    HasGradientAt (statePolicyReg Ω)
      (toEuclid fun sa : S × A ↦
        Ω sa.1 (condActionDist μ sa.1) + g sa.1 sa.2 -
          ∑ a : A, condActionDist μ sa.1 a * g sa.1 a) μ := by
  rw [mem_interior_nonnegOrthant_iff] at hμ
  by_cases hA : IsEmpty A
  · have hsub : Subsingleton (EuclideanSpace ℝ (S × A)) :=
      ⟨fun x y ↦ by ext sa; exact hA.elim sa.2⟩
    have hzero : statePolicyReg Ω = fun _ : EuclideanSpace ℝ (S × A) ↦ (0 : ℝ) := funext fun ν ↦ by
      simp [statePolicyReg_def, stateSum_apply]
    rw [hzero, Subsingleton.elim (toEuclid _) (0 : EuclideanSpace ℝ (S × A))]
    exact hasGradientAt_const μ (0 : ℝ)
  · rw [not_isEmpty_iff] at hA
    have hpos_sum : ∀ ν : EuclideanSpace ℝ (S × A), (∀ sa, 0 < ν sa) → ∀ s : S, 0 < stateSum ν s :=
      fun ν hν s ↦ by
        rw [stateSum_apply]; exact Finset.sum_pos (fun a _ ↦ hν (s, a)) Finset.univ_nonempty
    have hev : statePolicyReg Ω =ᶠ[𝓝 μ]
        fun ν ↦ ∑ s : S, stateSum ν s * Ω s (condActionDist ν s) := by
      refine Filter.eventually_of_mem
          (isOpen_interior.mem_nhds ((mem_interior_nonnegOrthant_iff μ).2 hμ)) fun ν hν ↦ ?_
      rw [mem_interior_nonnegOrthant_iff] at hν
      exact Finset.sum_congr rfl fun s _ ↦ ite_eq_left (hpos_sum ν hν s)
    refine HasGradientAt.congr_of_eventuallyEq ?_ hev
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ s : S, ∃ D : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ,
        HasFDerivAt (fun ν ↦ stateSum ν s * Ω s (condActionDist ν s)) D μ ∧
          ∀ h : EuclideanSpace ℝ (S × A),
            D h = ∑ a : A, h (s, a) * (Ω s (condActionDist μ s) + g s a -
              ∑ a' : A, condActionDist μ s a' * g s a') := fun s ↦ by
      have hs_pos : 0 < stateSum μ s := hpos_sum μ hμ s
      let Lsum : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ :=
        { toFun := fun ν ↦ stateSum ν s
          map_add' := fun ν₁ ν₂ ↦ by simp [stateSum_apply, Finset.sum_add_distrib]
          map_smul' := fun c ν ↦ by simp [stateSum_apply, Finset.mul_sum]
          cont := by simp only [stateSum_apply]; fun_prop }
      let Lslice : EuclideanSpace ℝ (S × A) →L[ℝ] EuclideanSpace ℝ A :=
        { toFun := fun ν ↦ stateSlice ν s
          map_add' := fun ν₁ ν₂ ↦ by ext a; simp
          map_smul' := fun c ν ↦ by ext a; simp
          cont := (PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun a ↦ PiLp.continuous_apply 2 _ (s, a)) }
      have h_sum := hasFDerivAt_clm_normed Lsum μ
      have h_inv := (hasDerivAt_inv hs_pos.ne').hasFDerivAt.comp μ h_sum
      have h_slice := hasFDerivAt_clm_normed Lslice μ
      have h_cond := h_inv.fun_smul h_slice
      have h_comp := (hΩ s).hasFDerivAt.comp μ h_cond
      refine ⟨_, h_sum.mul h_comp, fun h ↦ ?_⟩
      have hLsum : Lsum h = stateSum h s := rfl
      have hLslice : Lslice h = stateSlice h s := rfl
      have hLsum_μ : Lsum μ = stateSum μ s := rfl
      have hLslice_μ : Lslice μ = stateSlice μ s := rfl
      have hcomp_inv : ((fun y : ℝ ↦ y⁻¹) ∘ ⇑Lsum) μ = (stateSum μ s)⁻¹ := rfl
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, hLsum, hLslice, hLsum_μ,
        hLslice_μ, hcomp_inv, inner_add_right, real_inner_smul_right]
      rw [(stateSum_smul_condActionDist hs_pos).symm, real_inner_smul_right]
      have hcancel : stateSum μ s * ((stateSum μ s)⁻¹ * ⟪g s, stateSlice h s⟫_ℝ +
          stateSum h s * -(stateSum μ s ^ 2)⁻¹ * (stateSum μ s * ⟪g s, condActionDist μ s⟫_ℝ)) +
          Ω s (condActionDist μ s) * stateSum h s =
          ⟪g s, stateSlice h s⟫_ℝ - stateSum h s * ⟪g s, condActionDist μ s⟫_ℝ +
          Ω s (condActionDist μ s) * stateSum h s := by
        field_simp [hs_pos.ne']; ring
      rw [hcancel, inner_euclid_eq_sum, inner_euclid_eq_sum, stateSum_apply]
      simp only [stateSlice_apply, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ ↦ mul_comm (g s a) (condActionDist μ s a),
        Finset.sum_congr rfl fun a _ ↦ mul_comm (g s a) (h (s, a))]
      ring
    choose D hD_fderiv hD_apply using hterm
    have hdual_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (S × A)))
        (toEuclid fun sa : S × A ↦
          Ω sa.1 (condActionDist μ sa.1) + g sa.1 sa.2 -
            ∑ a : A, condActionDist μ sa.1 a * g sa.1 a) = ∑ s : S, D s := by
      ext h
      rw [InnerProductSpace.toDual_apply_apply, sum_apply, inner_euclid_eq_sum,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hD_apply s h]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [toEuclid_apply]; ring
    rw [hdual_eq]
    exact HasFDerivAt.fun_sum fun s _ ↦ hD_fderiv s

/-- Coordinate evaluation of `gradient (statePolicyReg Ω) μ`. -/
theorem gradient_statePolicyReg_apply [Fintype S] [Fintype A]
    {Ω : S → EuclideanSpace ℝ A → ℝ} {g : S → EuclideanSpace ℝ A}
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ interior (nonnegOrthant (S × A)))
    (hΩ : ∀ s : S, HasGradientAt (Ω s) (g s) (condActionDist μ s)) (sa : S × A) :
    gradient (statePolicyReg Ω) μ sa =
      Ω sa.1 (condActionDist μ sa.1) + g sa.1 sa.2 -
        ∑ a : A, condActionDist μ sa.1 a * g sa.1 a := by
  have h := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v sa)
    (hasGradientAt_statePolicyReg hμ hΩ).gradient
  rwa [toEuclid_apply] at h

private lemma hasGradientAt_sum_mul_log {ι : Type*} [Fintype ι] (β : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i : ι, x i ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ β * ∑ i : ι, y i * Real.log (y i))
      (toEuclid fun i : ι ↦ β * (Real.log (x i) + 1)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : ι,
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y i * Real.log (y i))
        ((ContinuousLinearMap.toSpanSingleton ℝ (Real.log (x i) + 1)).comp
          (EuclideanSpace.proj i)) x := fun i ↦ by
    have hd := (Real.hasDerivAt_mul_log (hx i)).hasFDerivAt
    exact hd.comp x (hasFDerivAt_clm_normed (EuclideanSpace.proj i) x)
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
      (toEuclid fun i : ι ↦ β * (Real.log (x i) + 1)) =
      β • ∑ i : ι, (ContinuousLinearMap.toSpanSingleton ℝ (Real.log (x i) + 1)).comp
        (EuclideanSpace.proj i) := by
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, inner_euclid_eq_sum, toEuclid_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdual]
  exact (HasFDerivAt.fun_sum fun i _ ↦ hcoord i).const_smul β

/-- **Gradient of Shannon entropy regularizer**: for every finite state space $\mathcal{S}$
(both $n = 1$ and $n > 1$) and $\boldsymbol{\mu} \in \mathbf{int}\,\mathbb{R}_+^{nm}$,
$\nabla f_1(\boldsymbol{\mu})(s, a) = \beta \log \boldsymbol{\pi}^{\boldsymbol{\mu}}(a \mid s)$.
-/
theorem hasGradientAt_entropyReg [Fintype S] [Fintype A] (β : ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ interior (nonnegOrthant (S × A))) :
    HasGradientAt (entropyReg β)
      (toEuclid fun sa : S × A ↦ β * Real.log (condActionDist μ sa.1 sa.2)) μ := by
  by_cases hA : IsEmpty A
  · have hsub : Subsingleton (EuclideanSpace ℝ (S × A)) :=
      ⟨fun x y ↦ by ext sa; exact hA.elim sa.2⟩
    have hzero : entropyReg β = fun _ : EuclideanSpace ℝ (S × A) ↦ (0 : ℝ) := funext fun ν ↦ by
      simp [entropyReg_def, policyReg_def, stateSum_apply]
    rw [hzero, Subsingleton.elim (toEuclid _) (0 : EuclideanSpace ℝ (S × A))]
    exact hasGradientAt_const μ (0 : ℝ)
  · rw [not_isEmpty_iff] at hA
    have hμ_pos : ∀ sa, 0 < μ sa := (mem_interior_nonnegOrthant_iff μ).1 hμ
    have hs_pos : ∀ s : S, 0 < stateSum μ s := fun s ↦ by
      rw [stateSum_apply]; exact Finset.sum_pos (fun a _ ↦ hμ_pos (s, a)) Finset.univ_nonempty
    have hΩ : ∀ s : S, HasGradientAt (entropyPolicyReg β)
        (toEuclid fun a : A ↦ β * (Real.log (condActionDist μ s a) + 1))
        (condActionDist μ s) := fun s ↦ by
      rw [show (entropyPolicyReg β : EuclideanSpace ℝ A → ℝ) =
          fun d ↦ β * ∑ a : A, d a * Real.log (d a) from funext (entropyPolicyReg_eq_sum β)]
      exact hasGradientAt_sum_mul_log β fun a ↦
        (condActionDist_apply μ s a).symm ▸ (div_pos (hμ_pos (s, a)) (hs_pos s)).ne'
    have hgrad := hasGradientAt_statePolicyReg hμ hΩ
    have heq_vec :
        (toEuclid fun sa : S × A ↦
          entropyPolicyReg β (condActionDist μ sa.1) +
            (toEuclid fun a : A ↦ β * (Real.log (condActionDist μ sa.1 a) + 1)) sa.2 -
            ∑ a : A, condActionDist μ sa.1 a *
              (toEuclid fun a' : A ↦ β * (Real.log (condActionDist μ sa.1 a') + 1)) a) =
        toEuclid fun sa : S × A ↦ β * Real.log (condActionDist μ sa.1 sa.2) := by
      ext sa
      simp only [toEuclid_apply, entropyPolicyReg_eq_sum]
      have hsum1 : ∑ a : A, condActionDist μ sa.1 a = 1 :=
        (condActionDist_mem_probSimplex (fun x ↦ (hμ_pos x).le) (hs_pos sa.1)).2
      have hsimp : ∑ a : A, condActionDist μ sa.1 a *
          (β * (Real.log (condActionDist μ sa.1 a) + 1)) =
          β * ∑ a : A, condActionDist μ sa.1 a * Real.log (condActionDist μ sa.1 a) + β := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        have h1 : ∑ a : A, condActionDist μ sa.1 a * (β * Real.log (condActionDist μ sa.1 a)) =
            β * ∑ a : A, condActionDist μ sa.1 a * Real.log (condActionDist μ sa.1 a) := by
          simp_rw [mul_left_comm _ β]; rw [← Finset.mul_sum]
        have h2 : ∑ a : A, condActionDist μ sa.1 a * β = β := by
          rw [← Finset.sum_mul, hsum1, one_mul]
        rw [h1, h2]
      rw [hsimp]; ring
    rw [show entropyReg β = statePolicyReg (fun _ ↦ entropyPolicyReg β) from rfl, ← heq_vec]
    exact hgrad

/-- Coordinate evaluation of `gradient (entropyReg β) μ` on $\mathbf{int}\,\mathbb{R}_+^{nm}$. -/
theorem gradient_entropyReg_apply [Fintype S] [Fintype A] (β : ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ interior (nonnegOrthant (S × A))) (sa : S × A) :
    gradient (entropyReg β) μ sa = β * Real.log (condActionDist μ sa.1 sa.2) := by
  have h := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v sa)
    (hasGradientAt_entropyReg β hμ).gradient
  rwa [toEuclid_apply] at h

/-- **Gradient of relative entropy regularizer**: for
$\boldsymbol{\mu} \in \mathbf{int}\,\mathbb{R}_+^{nm}$ and $\boldsymbol{\pi}_0 > \mathbf{0}$,
$\nabla f_2(\boldsymbol{\mu})(s, a) =
\beta \log(\boldsymbol{\pi}^{\boldsymbol{\mu}}(a \mid s) / \boldsymbol{\pi}_0(a \mid s))$. -/
theorem hasGradientAt_relEntropyReg [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ interior (nonnegOrthant (S × A))) :
    HasGradientAt (relEntropyReg β π₀)
      (toEuclid fun sa : S × A ↦
        β * Real.log (condActionDist μ sa.1 sa.2 / (π₀ sa.1 sa.2).toReal)) μ := by
  by_cases hA : IsEmpty A
  · have hsub : Subsingleton (EuclideanSpace ℝ (S × A)) :=
      ⟨fun x y ↦ by ext sa; exact hA.elim sa.2⟩
    have hzero : relEntropyReg β π₀ = fun _ : EuclideanSpace ℝ (S × A) ↦ (0 : ℝ) :=
      funext fun ν ↦ by simp [relEntropyReg_def, statePolicyReg_def, stateSum_apply]
    rw [hzero, Subsingleton.elim (toEuclid _) (0 : EuclideanSpace ℝ (S × A))]
    exact hasGradientAt_const μ (0 : ℝ)
  · rw [not_isEmpty_iff] at hA
    have hμ_pos : ∀ sa, 0 < μ sa := (mem_interior_nonnegOrthant_iff μ).1 hμ
    have hs_pos : ∀ s : S, 0 < stateSum μ s := fun s ↦ by
      rw [stateSum_apply]; exact Finset.sum_pos (fun a _ ↦ hμ_pos (s, a)) Finset.univ_nonempty
    have hlin := hasGradientAt_const_mul_sum_mul β
      (fun sa : S × A ↦ Real.log (π₀ sa.1 sa.2).toReal) μ
    have hsub : HasGradientAt
        (fun ν ↦ entropyReg β ν - β * ∑ sa : S × A, ν sa * Real.log (π₀ sa.1 sa.2).toReal)
        ((toEuclid fun sa : S × A ↦ β * Real.log (condActionDist μ sa.1 sa.2)) -
          (toEuclid fun sa : S × A ↦ β * Real.log (π₀ sa.1 sa.2).toReal)) μ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hasGradientAt_entropyReg β hμ).hasFDerivAt.fun_sub hlin.hasFDerivAt
    have hev : relEntropyReg β π₀ =ᶠ[𝓝 μ]
        fun ν ↦ entropyReg β ν - β * ∑ sa : S × A, ν sa * Real.log (π₀ sa.1 sa.2).toReal :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hμ) fun _ hν ↦
        relEntropyReg_eq_entropyReg_sub β hπ₀ (interior_subset hν)
    have heq_vec :
        (toEuclid fun sa : S × A ↦ β * Real.log (condActionDist μ sa.1 sa.2)) -
          (toEuclid fun sa : S × A ↦ β * Real.log (π₀ sa.1 sa.2).toReal) =
        toEuclid fun sa : S × A ↦
          β * Real.log (condActionDist μ sa.1 sa.2 / (π₀ sa.1 sa.2).toReal) := by
      ext sa
      simp only [PiLp.sub_apply, toEuclid_apply]
      have hca : condActionDist μ sa.1 sa.2 ≠ 0 := by
        rw [condActionDist_apply]; exact (div_pos (hμ_pos sa) (hs_pos sa.1)).ne'
      rw [Real.log_div hca (hπ₀ sa.1 sa.2).ne', mul_sub]
    rw [← heq_vec]
    exact hsub.congr_of_eventuallyEq hev

/-- Coordinate evaluation of `gradient (relEntropyReg β π₀) μ` on
$\mathbf{int}\,\mathbb{R}_+^{nm}$. -/
theorem gradient_relEntropyReg_apply [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ interior (nonnegOrthant (S × A))) (sa : S × A) :
    gradient (relEntropyReg β π₀) μ sa =
      β * Real.log (condActionDist μ sa.1 sa.2 / (π₀ sa.1 sa.2).toReal) := by
  have h := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v sa)
    (hasGradientAt_relEntropyReg β hπ₀ hμ).gradient
  rwa [toEuclid_apply] at h

/-- Gradient of `unnormEntropyReg β` on $\mathbf{int}\,\mathbb{R}_+^{nm}$:
$\nabla(-\beta H)(\boldsymbol{\mu})(s, a) = \beta (\log \boldsymbol{\mu}(s, a) + 1)$. -/
theorem hasGradientAt_unnormEntropyReg [Fintype S] [Fintype A] (β : ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ interior (nonnegOrthant (S × A))) :
    HasGradientAt (unnormEntropyReg β)
      (toEuclid fun sa : S × A ↦ β * (Real.log (μ sa) + 1)) μ := by
  have hμ_pos : ∀ sa, 0 < μ sa := (mem_interior_nonnegOrthant_iff μ).1 hμ
  rw [show (unnormEntropyReg β : EuclideanSpace ℝ (S × A) → ℝ) =
      fun ν ↦ β * ∑ sa : S × A, ν sa * Real.log (ν sa) from funext (unnormEntropyReg_def β)]
  exact hasGradientAt_sum_mul_log β fun sa ↦ (hμ_pos sa).ne'

/-- Gradient of `unnormRelEntropyReg β π₀` on $\mathbf{int}\,\mathbb{R}_+^{nm}$ when
$\boldsymbol{\pi}_0 > \mathbf{0}$. -/
theorem hasGradientAt_unnormRelEntropyReg [Fintype S] [Fintype A] (β : ℝ) {π₀ : S → PMF A}
    (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ interior (nonnegOrthant (S × A))) :
    HasGradientAt (unnormRelEntropyReg β π₀)
      (toEuclid fun sa : S × A ↦ β * (Real.log (μ sa / (π₀ sa.1 sa.2).toReal) + 1)) μ := by
  have hμ_pos : ∀ sa, 0 < μ sa := (mem_interior_nonnegOrthant_iff μ).1 hμ
  have hlin := hasGradientAt_const_mul_sum_mul β (fun sa : S × A ↦ Real.log (π₀ sa.1 sa.2).toReal) μ
  have hsub : HasGradientAt
      (fun ν ↦ unnormEntropyReg β ν - β * ∑ sa : S × A, ν sa * Real.log (π₀ sa.1 sa.2).toReal)
      ((toEuclid fun sa : S × A ↦ β * (Real.log (μ sa) + 1)) -
        (toEuclid fun sa : S × A ↦ β * Real.log (π₀ sa.1 sa.2).toReal)) μ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_unnormEntropyReg β hμ).hasFDerivAt.fun_sub hlin.hasFDerivAt
  have heq_vec :
      (toEuclid fun sa : S × A ↦ β * (Real.log (μ sa) + 1)) -
        (toEuclid fun sa : S × A ↦ β * Real.log (π₀ sa.1 sa.2).toReal) =
      toEuclid fun sa : S × A ↦ β * (Real.log (μ sa / (π₀ sa.1 sa.2).toReal) + 1) := by
    ext sa
    simp only [PiLp.sub_apply, toEuclid_apply]
    rw [Real.log_div (hμ_pos sa).ne' (hπ₀ sa.1 sa.2).ne']; ring
  rw [show (unnormRelEntropyReg β π₀ : EuclideanSpace ℝ (S × A) → ℝ) =
      fun ν ↦ unnormEntropyReg β ν - β * ∑ sa : S × A, ν sa * Real.log (π₀ sa.1 sa.2).toReal from
    funext (unnormRelEntropyReg_eq_unnormEntropyReg_sub β hπ₀), ← heq_vec]
  exact hsub

/-- When $|\mathcal{S}| = 1$ (`[Subsingleton S]`), `entropyReg β` and `unnormEntropyReg β` agree
on the probability simplex $\Delta_{\mathcal{S} \times \mathcal{A}}$. -/
theorem entropyReg_eq_unnormEntropyReg_of_mem_probSimplex [Fintype S] [Fintype A] [Subsingleton S]
    (β : ℝ) {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ probSimplex (S × A)) :
    entropyReg β μ = unnormEntropyReg β μ := by
  rw [entropyReg_eq_sum_mul_log_div β (probSimplex_subset_nonnegOrthant hμ), unnormEntropyReg_def]
  congr 1
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  have hsum : stateSum μ sa.1 = 1 := by
    rw [← hμ.2, Fintype.sum_prod_type]
    simp_rw [← stateSum_apply]
    exact (Finset.sum_eq_single sa.1
      (fun s _ hs ↦ False.elim (hs (Subsingleton.elim s sa.1)))
      (fun h ↦ False.elim (h (Finset.mem_univ sa.1)))).symm
  rw [hsum, div_one]

/-- When $|\mathcal{S}| = 1$ (`[Subsingleton S]`) and $\gamma \neq 1$, the gradients of
`unnormEntropyReg β` and `entropyReg β` at any $\boldsymbol{\mu} \in
\mathbf{int}\,\mathbb{R}_+^{nm}$ differ by a constant vector in $\mathcal{U}^{\mathbf{P}}$. -/
theorem gradient_unnormEntropyReg_sub_gradient_entropyReg_mem_potentialShapingSubspace
    [Fintype S] [Fintype A] [Subsingleton S] (P : S → A → PMF S) {γ : ℝ} (hγ : γ ≠ 1)
    (β : ℝ) {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ interior (nonnegOrthant (S × A))) :
    gradient (unnormEntropyReg β) μ - gradient (entropyReg β) μ ∈
      potentialShapingSubspace P γ := by
  by_cases hSA : IsEmpty (S × A)
  · have hsub : Subsingleton (EuclideanSpace ℝ (S × A)) := ⟨fun x y ↦ by ext sa; exact hSA.elim sa⟩
    rw [Subsingleton.elim (gradient (unnormEntropyReg β) μ - gradient (entropyReg β) μ) 0]
    exact Submodule.zero_mem _
  · rw [not_isEmpty_iff] at hSA
    obtain ⟨⟨s₀, a₀⟩⟩ := hSA
    have hμ_pos : ∀ sa, 0 < μ sa := (mem_interior_nonnegOrthant_iff μ).1 hμ
    have hs_pos : 0 < stateSum μ s₀ := by
      rw [stateSum_apply]; exact Finset.sum_pos (fun a _ ↦ hμ_pos (s₀, a)) ⟨a₀, Finset.mem_univ a₀⟩
    have hdiff : gradient (unnormEntropyReg β) μ - gradient (entropyReg β) μ =
        (β * (1 + Real.log (stateSum μ s₀))) • onesVec (S × A) := by
      ext sa
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
        (hasGradientAt_unnormEntropyReg β hμ).gradient, toEuclid_apply,
        gradient_entropyReg_apply β hμ sa, condActionDist_apply,
        Real.log_div (hμ_pos sa).ne' (Subsingleton.elim sa.1 s₀ ▸ hs_pos.ne'),
        Subsingleton.elim sa.1 s₀]
      ring
    rw [hdiff]
    exact smul_onesVec_mem_potentialShapingSubspace P hγ _

/-- Explicit counterexample for the ambient-extension discrepancy in the one-state gradient
formula ($n = 1$): on $\mathcal{S} = \{\star\}$ and $\mathcal{A} = \{0, 1\}$, even at the uniform
simplex point $\boldsymbol{\mu} = (1/2, 1/2) \in \mathbf{relint}\,\Delta_{\mathcal{S} \times
\mathcal{A}}$, the ambient Euclidean gradient $\nabla f_1(\boldsymbol{\mu})$ equals
$\log \boldsymbol{\mu}$, not $\log \boldsymbol{\mu} + \mathbf{1}$. -/
theorem exists_gradient_entropyReg_ne_unnorm_oneState :
    ∃ μ : EuclideanSpace ℝ (Unit × Fin 2),
      μ ∈ probSimplex (Unit × Fin 2) ∧ μ ∈ interior (nonnegOrthant (Unit × Fin 2)) ∧
        gradient (entropyReg 1) μ ≠ toEuclid (fun sa : Unit × Fin 2 ↦ Real.log (μ sa) + 1) := by
  let μ : EuclideanSpace ℝ (Unit × Fin 2) := toEuclid fun _ ↦ (1 / 2 : ℝ)
  have hμ_simp : μ ∈ probSimplex (Unit × Fin 2) :=
    ⟨fun _ ↦ by simp [μ], by simp [μ]⟩
  have hμ_int : μ ∈ interior (nonnegOrthant (Unit × Fin 2)) :=
    (mem_interior_nonnegOrthant_iff μ).2 fun _ ↦ by simp [μ]
  refine ⟨μ, hμ_simp, hμ_int, fun heq ↦ ?_⟩
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (0 : Fin 2))) heq
  rw [gradient_entropyReg_apply 1 hμ_int ((), (0 : Fin 2)), toEuclid_apply, condActionDist_apply]
    at hcoord
  have hsum : stateSum μ () = 1 := by simp [μ, stateSum_apply]
  rw [hsum, div_one, one_mul] at hcoord
  linarith

end EntropyGradients

/-! ### Vanishing Policy, Essential Smoothness, and Softmax Optimality -/

section EssentialSmoothnessAndSoftmax

variable {S A : Type*}

/-- Along any horizon `t : ℕ`, if a policy `π₁` assigns nonzero probability to every state-action
pair, then `stepPMF P ν₀ π₁ t` assigns nonzero probability wherever `stepPMF P ν₀ π₀ t` does. -/
theorem stepPMF_ne_zero_of_ne_zero [Finite S] [Finite A] (P : S → A → PMF S) (ν₀ : PMF S)
    {π₀ π₁ : S → PMF A} (hπ₁ : ∀ s' a', π₁ s' a' ≠ 0) :
    ∀ (t : ℕ) (sa : S × A), stepPMF P ν₀ π₀ t sa ≠ 0 → stepPMF P ν₀ π₁ t sa ≠ 0
  | 0, sa, h0 => by
    rw [stepPMF_zero_apply] at h0 ⊢
    exact mul_ne_zero (left_ne_zero_of_mul h0) (hπ₁ sa.1 sa.2)
  | t + 1, sa', hsucc => by
    cases nonempty_fintype S
    cases nonempty_fintype A
    rw [stepPMF_succ_apply] at hsucc ⊢
    obtain ⟨sa, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsucc
    have hih := stepPMF_ne_zero_of_ne_zero P ν₀ hπ₁ t sa
      (left_ne_zero_of_mul (left_ne_zero_of_mul hterm))
    have hterm₁ := mul_ne_zero
      (mul_ne_zero hih (right_ne_zero_of_mul (left_ne_zero_of_mul hterm))) (hπ₁ sa'.1 sa'.2)
    intro hzero
    exact hterm₁ ((Finset.sum_eq_zero_iff.1 hzero) sa (Finset.mem_univ sa))

/-- **Contrapositive vanishing-policy theorem**: if $\mathcal{M}$ contains a strictly positive
occupancy measure $\boldsymbol{\mu}_0$, then every $\boldsymbol{\mu} \in \mathcal{M}$ whose
extracted policy $\boldsymbol{\pi}^{\boldsymbol{\mu}}$ is everywhere strictly positive visits
every state ($0 < \nu(s)$ for all $s \in \mathcal{S}$). -/
theorem stateSum_pos_of_forall_extractedPolicy_pos [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ bellmanFlowSet P ν₀ γ)
    (hπ : ∀ s' a', 0 < (extractedPolicy μ s' a').toReal) (s : S) :
    0 < stateSum μ s := by
  obtain ⟨μ₀, hμ₀, hμ₀_pos⟩ := hpos0
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have htsum₀ : 0 < (1 - γ) * ∑' t : ℕ, γ ^ t *
      (stepPMF P ν₀ (extractedPolicy μ₀) t (s, a₀)).toReal := by
    rw [← occupancyMeasure_apply_eq_tsum P ν₀ hγ₀ hγ₁ (extractedPolicy μ₀) (s, a₀),
      occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ₀]
    exact hμ₀_pos (s, a₀)
  have htsum_pos : 0 < ∑' t : ℕ, γ ^ t *
      (stepPMF P ν₀ (extractedPolicy μ₀) t (s, a₀)).toReal :=
    pos_of_mul_pos_right htsum₀ (sub_pos.2 hγ₁).le
  have hex_t : ∃ t : ℕ, 0 < γ ^ t * (stepPMF P ν₀ (extractedPolicy μ₀) t (s, a₀)).toReal := by
    by_contra h; push Not at h
    have hzero : ∀ t : ℕ, γ ^ t * (stepPMF P ν₀ (extractedPolicy μ₀) t (s, a₀)).toReal = 0 :=
      fun t ↦ le_antisymm (h t) (mul_nonneg (pow_nonneg hγ₀ t) ENNReal.toReal_nonneg)
    simp [hzero] at htsum_pos
  obtain ⟨t, ht⟩ := hex_t
  have hstep₀_nz : stepPMF P ν₀ (extractedPolicy μ₀) t (s, a₀) ≠ 0 := by
    intro hz
    have h1 := pos_of_mul_pos_right ht (pow_nonneg hγ₀ t)
    rw [hz, ENNReal.toReal_zero] at h1
    exact lt_irrefl 0 h1
  have hπ_nz : ∀ s' a', extractedPolicy μ s' a' ≠ 0 := fun s' a' hz ↦ by
    have hp := hπ s' a'; rw [hz, ENNReal.toReal_zero] at hp; exact lt_irrefl 0 hp
  have hstep_pos : 0 < (stepPMF P ν₀ (extractedPolicy μ) t (s, a₀)).toReal :=
    ENNReal.toReal_pos (stepPMF_ne_zero_of_ne_zero P ν₀ hπ_nz t (s, a₀) hstep₀_nz)
      (PMF.apply_ne_top _ _)
  have hsumm : Summable (fun k : ℕ ↦ γ ^ k * (stepPMF P ν₀ (extractedPolicy μ) k (s, a₀)).toReal) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg)
      (fun k ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ k)
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)))
      (summable_geometric_of_lt_one hγ₀ hγ₁)
  have hμ_pos : 0 < μ (s, a₀) := by
    rw [← occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ,
      occupancyMeasure_apply_eq_tsum P ν₀ hγ₀ hγ₁ (extractedPolicy μ) (s, a₀)]
    exact mul_pos (sub_pos.2 hγ₁)
      ((mul_pos (pos_of_mul_pos_left ht ENNReal.toReal_nonneg) hstep_pos).trans_le
        (hsumm.le_tsum t fun k _ ↦ mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg))
  exact hμ_pos.trans_le (Finset.single_le_sum (fun a _ ↦ hμ.1 (s, a)) (Finset.mem_univ a₀))

/-- **Vanishing policy theorem**: under existence of a strictly positive occupancy measure in
$\mathcal{M}$, if $\nu(s) = \sum_a \mu(s, a) = 0$ for some $s$, then
$\pi^{\boldsymbol{\mu}}(a' \mid s') = 0$ for some $(s', a')$. -/
theorem exists_extractedPolicy_eq_zero_of_exists_stateSum_eq_zero [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ bellmanFlowSet P ν₀ γ)
    (hs : ∃ s : S, stateSum μ s = 0) :
    ∃ s' : S, ∃ a' : A, (extractedPolicy μ s' a').toReal = 0 := by
  by_contra h; push Not at h
  obtain ⟨s, hs0⟩ := hs
  have hs_pos := stateSum_pos_of_forall_extractedPolicy_pos P ν₀ hγ₀ hγ₁ hpos0 hμ
    (fun s' a' ↦ lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (h s' a'))) s
  linarith

/-- Unreachable-state counterexample showing that the nonempty relative-interior condition
($\mathbf{relint}\,\mathcal{F} \neq \emptyset$) is insufficient for the vanishing-policy theorem:
even on an unconstrained $2$-state, $2$-action MDP where state $1$ is unreachable,
$\mathbf{relint}\,\mathcal{M} \neq \emptyset$ holds, yet an occupancy measure $\boldsymbol{\mu}
\in \mathcal{M}$ with $\nu(1) = 0$ has everywhere strictly positive extracted policy
$\boldsymbol{\pi}^{\boldsymbol{\mu}} > \mathbf{0}$. -/
theorem exists_vanishing_policy_fails_without_slater :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (ν₀ : PMF (Fin 2)) (γ : ℝ)
      (μ : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      0 < γ ∧ γ < 1 ∧
        (relint (feasibleSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (Fin 2 × Fin 2))
          Empty.elim)).Nonempty ∧
        μ ∈ bellmanFlowSet P ν₀ γ ∧
        (∃ s : Fin 2, stateSum μ s = 0) ∧
        ∀ s' : Fin 2, ∀ a' : Fin 2, 0 < (extractedPolicy μ s' a').toReal := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let ν₀ : PMF (Fin 2) := PMF.pure 0
  let γ : ℝ := 1 / 2
  let μ : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    toEuclid fun sa : Fin 2 × Fin 2 ↦ if sa.1 = 0 then (1 / 2 : ℝ) else 0
  have hμ_mem : μ ∈ bellmanFlowSet P ν₀ γ := by
    refine ⟨fun sa ↦ ?_, fun s' ↦ ?_⟩
    · simp only [μ, toEuclid_apply]; split_ifs <;> norm_num
    · rw [inner_flowCol_eq]
      fin_cases s' <;> simp [P, ν₀, γ, μ, PMF.pure_apply]; norm_num
  refine ⟨P, ν₀, γ, μ, by norm_num, by norm_num, ?_, hμ_mem, ⟨1, by simp [μ, stateSum_apply]⟩,
    fun s' a' ↦ ?_⟩
  · rw [feasibleSet_empty_eq_bellmanFlowSet]
    exact (relint_nonempty_iff_nonempty (convex_bellmanFlowSet P ν₀ γ)).2 ⟨μ, hμ_mem⟩
  · rw [toReal_extractedPolicy_of_nonneg hμ_mem.1]
    by_cases hs0 : s' = 0
    · subst hs0
      have h0 : 0 < stateSum μ 0 := by simp [μ, stateSum_apply]
      rw [ite_eq_left h0]; simp [μ, stateSum_apply]
    · have hs1 : s' = 1 := by omega
      subst hs1
      have h1 : ¬ 0 < stateSum μ 1 := by simp [μ, stateSum_apply]
      rw [ite_eq_right h1]; norm_num

/-- **Essential smoothness predicate**: $f$ is differentiable on $\mathbf{int}\,\mathcal{X}$, and
for every sequence in $\mathbf{int}\,\mathcal{X}$ converging to a point in
$\mathbf{relbd}\,\mathcal{M}$, $\|\nabla f(\boldsymbol{\mu}_k)\| \to \infty$. -/
def EssentialSmoothOn [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (X : Set (EuclideanSpace ℝ (S × A))) (f : EuclideanSpace ℝ (S × A) → ℝ) : Prop :=
  DifferentiableOn ℝ f (interior X) ∧
    ∀ (seq : ℕ → EuclideanSpace ℝ (S × A)) (μ : EuclideanSpace ℝ (S × A)),
      (∀ k, seq k ∈ interior X) → μ ∈ relbd (bellmanFlowSet P ν₀ γ) →
        Tendsto seq atTop (nhds μ) → Tendsto (fun k ↦ ‖gradient f (seq k)‖) atTop atTop

/-- Definitional unfolding of `EssentialSmoothOn`. -/
lemma essentialSmoothOn_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (X : Set (EuclideanSpace ℝ (S × A))) (f : EuclideanSpace ℝ (S × A) → ℝ) :
    EssentialSmoothOn P ν₀ γ X f =
      (DifferentiableOn ℝ f (interior X) ∧
        ∀ (seq : ℕ → EuclideanSpace ℝ (S × A)) (μ : EuclideanSpace ℝ (S × A)),
          (∀ k, seq k ∈ interior X) → μ ∈ relbd (bellmanFlowSet P ν₀ γ) →
            Tendsto seq atTop (nhds μ) → Tendsto (fun k ↦ ‖gradient f (seq k)‖) atTop atTop) :=
  rfl

/-- Characterization of `EssentialSmoothOn`. -/
@[simp, grind =]
lemma essentialSmoothOn_iff [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (X : Set (EuclideanSpace ℝ (S × A))) (f : EuclideanSpace ℝ (S × A) → ℝ) :
    EssentialSmoothOn P ν₀ γ X f ↔
      DifferentiableOn ℝ f (interior X) ∧
        ∀ (seq : ℕ → EuclideanSpace ℝ (S × A)) (μ : EuclideanSpace ℝ (S × A)),
          (∀ k, seq k ∈ interior X) → μ ∈ relbd (bellmanFlowSet P ν₀ γ) →
            Tendsto seq atTop (nhds μ) → Tendsto (fun k ↦ ‖gradient f (seq k)‖) atTop atTop :=
  Iff.rfl

private lemma exists_pos_stateSum_and_coord_eq_zero_of_mem_relbd [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa)
    {μ : EuclideanSpace ℝ (S × A)} (hμ_bd : μ ∈ relbd (bellmanFlowSet P ν₀ γ)) :
    ∃ (s' : S) (a' : A), 0 < stateSum μ s' ∧ μ (s', a') = 0 := by
  obtain ⟨hμ, ⟨s₀, a₀⟩, hzero⟩ := (mem_relbd_bellmanFlowSet_iff_exists_zero hpos0 μ).1 hμ_bd
  have hA : Nonempty A := by
    obtain ⟨μ₀, hμ₀, _⟩ := hpos0
    by_contra h; rw [not_nonempty_iff] at h
    have h1 := (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁ hμ₀).2
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1; exact zero_ne_one h1
  by_cases hs₀ : 0 < stateSum μ s₀
  · exact ⟨s₀, a₀, hs₀, hzero⟩
  · have hs₀_zero : stateSum μ s₀ = 0 :=
      le_antisymm (not_lt.1 hs₀) (Finset.sum_nonneg fun a _ ↦ hμ.1 (s₀, a))
    obtain ⟨s', a', hπ0⟩ := exists_extractedPolicy_eq_zero_of_exists_stateSum_eq_zero
      P ν₀ hγ₀ hγ₁ hpos0 hμ ⟨s₀, hs₀_zero⟩
    rw [toReal_extractedPolicy_of_nonneg hμ.1] at hπ0
    by_cases hs' : 0 < stateSum μ s'
    · rw [ite_eq_left hs', div_eq_zero_iff] at hπ0
      exact ⟨s', a', hs', hπ0.resolve_right hs'.ne'⟩
    · rw [ite_eq_right hs', inv_eq_zero, Nat.cast_eq_zero] at hπ0
      exact False.elim (Fintype.card_ne_zero hπ0)

/-- **Essential smoothness of Shannon entropy regularization**: under existence of a strictly
positive occupancy measure in $\mathcal{M}$, `entropyReg β` ($\beta > 0$) is essentially smooth on
$\mathbb{R}_+^{nm}$. -/
theorem essentialSmoothOn_entropyReg [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (hβ : 0 < β) (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa) :
    EssentialSmoothOn P ν₀ γ (nonnegOrthant (S × A)) (entropyReg β) := by
  refine ⟨fun μ hμ ↦ (hasGradientAt_entropyReg β hμ).differentiableAt.differentiableWithinAt,
    fun seq μ hseq hμ_bd htend ↦ ?_⟩
  obtain ⟨s', a', hs'_pos, hμ_zero⟩ :=
    exists_pos_stateSum_and_coord_eq_zero_of_mem_relbd P ν₀ hγ₀ hγ₁ hpos0 hμ_bd
  have hcond_tend : Tendsto (fun k ↦ condActionDist (seq k) s' a') atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · have hcoord : Tendsto (fun k ↦ seq k (s', a')) atTop (𝓝 0) :=
        hμ_zero ▸ (PiLp.continuous_apply 2 _ (s', a')).continuousAt.tendsto.comp htend
      have hsum_c : Continuous fun ν : EuclideanSpace ℝ (S × A) ↦ stateSum ν s' := by
        simp only [stateSum_apply]; fun_prop
      have hsum : Tendsto (fun k ↦ stateSum (seq k) s') atTop (𝓝 (stateSum μ s')) :=
        hsum_c.continuousAt.tendsto.comp htend
      have hdiv : Tendsto (fun k ↦ seq k (s', a') / stateSum (seq k) s') atTop
          (𝓝 (0 / stateSum μ s')) := hcoord.div hsum hs'_pos.ne'
      simpa only [condActionDist_apply, zero_div] using hdiv
    · have hk := (mem_interior_nonnegOrthant_iff (seq k)).1 (hseq k)
      have hk_sum : 0 < stateSum (seq k) s' := by
        rw [stateSum_apply]; exact Finset.sum_pos (fun a _ ↦ hk (s', a)) ⟨a', Finset.mem_univ a'⟩
      rw [mem_Ioi, condActionDist_apply]
      exact div_pos (hk (s', a')) hk_sum
  have habs_top : Tendsto (fun k ↦ β * |Real.log (condActionDist (seq k) s' a')|) atTop atTop :=
    (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hcond_tend)).const_mul_atTop hβ
  refine tendsto_atTop_mono (fun k ↦ ?_) habs_top
  calc
    β * |Real.log (condActionDist (seq k) s' a')|
      = |β * Real.log (condActionDist (seq k) s' a')| := by rw [abs_mul, abs_of_pos hβ]
    _ = |gradient (entropyReg β) (seq k) (s', a')| := by
        rw [gradient_entropyReg_apply β (hseq k) (s', a')]
    _ ≤ ‖gradient (entropyReg β) (seq k)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (entropyReg β) (seq k)) (s', a')

/-- **Essential smoothness of relative entropy regularization**: under existence of a strictly
positive occupancy measure in $\mathcal{M}$ and $\boldsymbol{\pi}_0 > \mathbf{0}$,
`relEntropyReg β π₀` ($\beta > 0$) is essentially smooth on $\mathbb{R}_+^{nm}$. -/
theorem essentialSmoothOn_relEntropyReg [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (hβ : 0 < β) {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal)
    (hpos0 : ∃ μ₀ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ₀ sa) :
    EssentialSmoothOn P ν₀ γ (nonnegOrthant (S × A)) (relEntropyReg β π₀) := by
  refine ⟨fun μ hμ ↦ (hasGradientAt_relEntropyReg β hπ₀ hμ).differentiableAt.differentiableWithinAt,
    fun seq μ hseq hμ_bd htend ↦ ?_⟩
  let cVec : EuclideanSpace ℝ (S × A) := toEuclid fun sa ↦ β * Real.log (π₀ sa.1 sa.2).toReal
  have hent := (essentialSmoothOn_entropyReg P ν₀ hγ₀ hγ₁ hβ hpos0).2 seq μ hseq hμ_bd htend
  refine tendsto_atTop_mono (fun k ↦ ?_) (hent.atTop_add (tendsto_const_nhds (x := -‖cVec‖)))
  have hgrad_eq : gradient (relEntropyReg β π₀) (seq k) =
      gradient (entropyReg β) (seq k) - cVec := by
    ext sa
    have hk := (mem_interior_nonnegOrthant_iff (seq k)).1 (hseq k)
    have hk_sum : 0 < stateSum (seq k) sa.1 := by
      rw [stateSum_apply]
      exact Finset.sum_pos (fun a _ ↦ hk (sa.1, a)) ⟨sa.2, Finset.mem_univ sa.2⟩
    rw [PiLp.sub_apply, gradient_relEntropyReg_apply β hπ₀ (hseq k) sa,
      gradient_entropyReg_apply β (hseq k) sa, toEuclid_apply, condActionDist_apply,
      Real.log_div (div_pos (hk sa) hk_sum).ne' (hπ₀ sa.1 sa.2).ne', mul_sub]
  have htri := norm_sub_le (gradient (relEntropyReg β π₀) (seq k)) (-cVec)
  rw [show gradient (relEntropyReg β π₀) (seq k) - (-cVec) = gradient (entropyReg β) (seq k) by
    rw [hgrad_eq]; abel, norm_neg] at htri
  linarith

private lemma cmdpObj_entropyReg_sub_softOptValue_eq [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (r : EuclideanSpace ℝ (S × A)) (vStar : S → ℝ)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ bellmanFlowSet P ν₀ γ) (π : S → PMF A)
    (hocc : occupancyMeasure P ν₀ hγ₀ hγ₁ π = μ) :
    cmdpObj (entropyReg β) μ r - (1 - γ) * ∑ s : S, (ν₀ s).toReal * vStar s =
      ∑ s : S, stateSum μ s *
        ((∑ a : A, (π s a).toReal * bellmanActionVal P (fun s' a' ↦ r (s', a')) γ vStar s a +
          β * ∑ a : A, Real.negMulLog (π s a).toReal) - vStar s) := by
  have hmul : ∀ s a, μ (s, a) = stateSum μ s * (π s a).toReal := fun s a ↦ by
    rw [← hocc, stateSum_occupancyMeasure, occupancyMeasure_def, toEuclid_apply,
      policyOccupancyFlow_apply]
  have hent : entropyReg β μ =
      - ∑ s : S, stateSum μ s * (β * ∑ a : A, Real.negMulLog (π s a).toReal) := by
    conv_lhs => rw [← hocc]
    rw [entropyReg_occupancyMeasure, hocc, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]
    ring
  have hq : ∑ s : S, stateSum μ s * ∑ a : A, (π s a).toReal *
      bellmanActionVal P (fun s' a' ↦ r (s', a')) γ vStar s a =
      ⟪r, μ⟫_ℝ + ∑ s' : S, stateSum μ s' * vStar s' -
        (1 - γ) * ∑ s' : S, (ν₀ s').toReal * vStar s' := by
    have hinner_r : ⟪r, μ⟫_ℝ = ∑ s : S, ∑ a : A, μ (s, a) * r (s, a) := by
      rw [inner_euclid_eq_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hflow : ∀ s' : S, γ * ∑ s : S, ∑ a : A, μ (s, a) * (P s a s').toReal =
        stateSum μ s' - (1 - γ) * (ν₀ s').toReal := fun s' ↦ by
      have hf := hμ.2 s'; rw [inner_flowCol_eq, ← stateSum_apply] at hf; linarith
    calc
      ∑ s : S, stateSum μ s * ∑ a : A, (π s a).toReal *
          bellmanActionVal P (fun s' a' ↦ r (s', a')) γ vStar s a
        = ∑ s : S, ∑ a : A, μ (s, a) *
            (r (s, a) + γ * ∑ s' : S, (P s a s').toReal * vStar s') := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [bellmanActionVal_def, ← mul_assoc, ← hmul s a]
      _ = ∑ s : S, ∑ a : A, μ (s, a) * r (s, a) +
            ∑ s : S, ∑ a : A, ∑ s' : S, γ * (μ (s, a) * (P s a s').toReal) * vStar s' := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s' _ ↦ by ring
      _ = ⟪r, μ⟫_ℝ + ∑ s' : S, (γ * ∑ s : S, ∑ a : A, μ (s, a) * (P s a s').toReal) * vStar s' := by
          rw [← hinner_r]; congr 1
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ⟪r, μ⟫_ℝ + ∑ s' : S, (stateSum μ s' - (1 - γ) * (ν₀ s').toReal) * vStar s' := by
          congr 1; exact Finset.sum_congr rfl fun s' _ ↦ by rw [hflow s']
      _ = ⟪r, μ⟫_ℝ + ∑ s' : S, stateSum μ s' * vStar s' -
            (1 - γ) * ∑ s' : S, (ν₀ s').toReal * vStar s' := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hq, cmdpObj_apply, hent]; ring

/-- **Softmax optimal policy membership**: for Shannon entropy regularization `entropyReg β`
($\beta > 0$) and $\gamma \in [0, 1)$, the occupancy measure of the Boltzmann–Gibbs policy
$\boldsymbol{\pi}^*(\cdot \mid s) = \mathrm{gibbsPMF}\,\beta\,(q^*_\beta(s, \cdot))$ associated
with `ProbabilityTheory.softOptValue` belongs to $\mathsf{RL}_{\mathcal{M}}(\mathbf{r})$. -/
theorem softmax_mem_unconstrainedRLSet [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (hβ : 0 < β) (r : EuclideanSpace ℝ (S × A)) :
    occupancyMeasure P ν₀ hγ₀ hγ₁
        (fun s ↦ gibbsPMF β (bellmanActionVal P (fun s' a ↦ r (s', a)) γ
          (softOptValue P (fun s' a ↦ r (s', a)) hγ₀ hγ₁ hβ) s)) ∈
      unconstrainedRLSet P ν₀ γ (entropyReg β) r := by
  let vStar : S → ℝ := softOptValue P (fun s' a ↦ r (s', a)) hγ₀ hγ₁ hβ
  let qStar : S → A → ℝ := fun s a ↦ bellmanActionVal P (fun s' a' ↦ r (s', a')) γ vStar s a
  let πStar : S → PMF A := fun s ↦ gibbsPMF β (qStar s)
  let μStar : EuclideanSpace ℝ (S × A) := occupancyMeasure P ν₀ hγ₀ hγ₁ πStar
  have hvStar_fix : ∀ s : S, vStar s = softMax β (qStar s) := fun s ↦ by
    have hfix := congr_fun (softBellmanOp_softOptValue P (fun s' a ↦ r (s', a)) hγ₀ hγ₁ hβ) s
    rw [softBellmanOp_apply] at hfix; exact hfix.symm
  have hμStar_mem : μStar ∈ bellmanFlowSet P ν₀ γ :=
    occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ πStar
  have heq_star : cmdpObj (entropyReg β) μStar r =
      (1 - γ) * ∑ s : S, (ν₀ s).toReal * vStar s := by
    have hid := cmdpObj_entropyReg_sub_softOptValue_eq (β := β) P ν₀ hγ₀ hγ₁ r vStar
      hμStar_mem πStar rfl
    have hzero : ∀ s : S, (∑ a : A, (πStar s a).toReal * qStar s a +
        β * ∑ a : A, Real.negMulLog (πStar s a).toReal) - vStar s = 0 := fun s ↦ by
      have hgap := (softMax_sub_expectation_add_entropy_eq_zero_iff hβ (qStar s) (πStar s)).2 rfl
      rw [← hvStar_fix s] at hgap; linarith
    have hid0 :
        cmdpObj (entropyReg β) μStar r - (1 - γ) * ∑ s : S, (ν₀ s).toReal * vStar s = 0 := by
      rw [hid]; exact Finset.sum_eq_zero fun s _ ↦ by rw [hzero s, mul_zero]
    exact sub_eq_zero.mp hid0
  refine (mem_unconstrainedRLSet_iff P ν₀ γ (entropyReg β) r μStar).2 ⟨hμStar_mem, fun μ hμ ↦ ?_⟩
  have hid := cmdpObj_entropyReg_sub_softOptValue_eq (β := β) P ν₀ hγ₀ hγ₁ r vStar hμ
    (extractedPolicy μ) (occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ)
  have hle : ∑ s : S, stateSum μ s *
      ((∑ a : A, (extractedPolicy μ s a).toReal * qStar s a +
        β * ∑ a : A, Real.negMulLog (extractedPolicy μ s a).toReal) - vStar s) ≤ 0 := by
    refine Finset.sum_nonpos fun s _ ↦
      mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun a _ ↦ hμ.1 (s, a)) ?_
    rw [hvStar_fix s, sub_nonpos]
    exact expectation_add_entropy_le_softMax hβ (qStar s) (extractedPolicy μ s)
  linarith

/-- **Unique softmax optimal occupancy measure**: for Shannon entropy regularization `entropyReg β`
($\beta > 0$) and $\gamma \in [0, 1)$, $\mathsf{RL}_{\mathcal{M}}(\mathbf{r})$ is the singleton
of the Boltzmann–Gibbs occupancy measure associated with `ProbabilityTheory.softOptValue` and
`ProbabilityTheory.gibbsPMF`. -/
theorem unconstrainedRLSet_entropyReg_eq_gibbs [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : ℝ} (hβ : 0 < β) (r : EuclideanSpace ℝ (S × A)) :
    unconstrainedRLSet P ν₀ γ (entropyReg β) r =
      {occupancyMeasure P ν₀ hγ₀ hγ₁
        (fun s ↦ gibbsPMF β (bellmanActionVal P (fun s' a ↦ r (s', a)) γ
          (softOptValue P (fun s' a ↦ r (s', a)) hγ₀ hγ₁ hβ) s))} := by
  have hmem := softmax_mem_unconstrainedRLSet P ν₀ hγ₀ hγ₁ hβ r
  have hsub : (unconstrainedRLSet P ν₀ γ (entropyReg β) r).Subsingleton := by
    simpa only [unconstrainedRLSet_def, feasibleSet_empty_eq_bellmanFlowSet] using
      subsingleton_rlSet_of_strictConvexOn P ν₀ γ Empty.elim Empty.elim
        (by simpa only [feasibleSet_empty_eq_bellmanFlowSet] using
          strictConvexOn_entropyReg_bellmanFlowSet P ν₀ hγ₀ hγ₁ hβ) r
  exact hsub.eq_singleton_of_mem hmem

end EssentialSmoothnessAndSoftmax

end Papers.arxiv_2306_00629
end
