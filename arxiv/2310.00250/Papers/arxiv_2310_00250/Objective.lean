module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaila Baldé, "The oracle property of the
   generalized outcome adaptive lasso", arXiv:2310.00250, https://arxiv.org/abs/2310.00250v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2310_00250.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Generalized Outcome-Adaptive Lasso: Penalized Objective, Minimizers, and Fisher Information

Propensity negative log-likelihood $\ell_n(\alpha; A, \mathbf{X})$, outcome OLS adaptive weights
$\hat{w}_j = |\hat{\beta}_j^{\mathrm{ols}}|^{-\gamma}$, GOAL penalized objective, deterministic
inactive-coordinate sparsity criterion, and Fisher information block structure with the binary
Bartlett identity from Ismaila Baldé, *"The oracle property of the generalized outcome adaptive
lasso"*, `arXiv:2310.00250v1` (Sections 1 and 2).

## Main declarations

- `Papers.arxiv_2310_00250.propensityNegLogLik`,
  `Papers.arxiv_2310_00250.convexOn_univ_propensityNegLogLik`,
  `Papers.arxiv_2310_00250.continuous_propensityNegLogLik`,
  `Papers.arxiv_2310_00250.propensityNegLogLik_nonneg`,
  `Papers.arxiv_2310_00250.abs_propensityNegLogLik_sub_goalActiveEmbed_le`.
- `Papers.arxiv_2310_00250.goalOutcomeDesign`, `Papers.arxiv_2310_00250.goalOlsTreatment`,
  `Papers.arxiv_2310_00250.goalOlsCovariate`,
  `Papers.arxiv_2310_00250.isMinOn_goalOutcomeOls_iff`,
  `Papers.arxiv_2310_00250.existsUnique_isMinOn_goalOutcomeOls`,
  `Papers.arxiv_2310_00250.goalAdaptiveWeights`, `Papers.arxiv_2310_00250.goalObjective`,
  `Papers.arxiv_2310_00250.IsGoalMinimizer`,
  `Papers.arxiv_2310_00250.goalObjective_sub_goalActiveEmbed`,
  `Papers.arxiv_2310_00250.strongConvexOn_univ_goalObjective`,
  `Papers.arxiv_2310_00250.convexOn_univ_goalObjective`,
  `Papers.arxiv_2310_00250.strictConvexOn_univ_goalObjective`,
  `Papers.arxiv_2310_00250.existsUnique_isGoalMinimizer`,
  `Papers.arxiv_2310_00250.exists_isGoalMinimizer_of_pos_weights`,
  `Papers.arxiv_2310_00250.eq_goalActiveEmbed_goalActiveProj_of_isGoalMinimizer`.
- `Papers.arxiv_2310_00250.propensityFisherMatrix`,
  `Papers.arxiv_2310_00250.propensityFisherBlock11`,
  `Papers.arxiv_2310_00250.propensityFisherBlock12`,
  `Papers.arxiv_2310_00250.propensityFisherBlock21`,
  `Papers.arxiv_2310_00250.propensityFisherBlock22`,
  `Papers.arxiv_2310_00250.propensityFisherMatrix_posSemidef`,
  `Papers.arxiv_2310_00250.propensityFisherBlock11_posDef_of_posDef`,
  `Papers.arxiv_2310_00250.parsimoniousFisherMatrix`,
  `Papers.arxiv_2310_00250.parsimoniousScoreCovMatrix`,
  `Papers.arxiv_2310_00250.parsimoniousFisherMatrix_eq_propensityFisherBlock11`,
  `Papers.arxiv_2310_00250.parsimoniousScoreCovMatrix_eq_parsimoniousFisherMatrix`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.00250v1`):
- Section 1 (, lines 120–126): empirical negative log-likelihood $\ell_n$, outcome
  OLS estimator $(\hat{\beta}_A^{\mathrm{ols}}, \hat{\beta}^{\mathrm{ols}})$, adaptive weights
  $\hat{w}_j = |\hat{\beta}_j^{\mathrm{ols}}|^{-\gamma}$, and GOAL penalized criterion.
- Section 2 (, lines 134–142, Eq. , and lines 250–321): Fisher
  information block matrix $\mathbf{F}(\alpha^*)$, parsimonious block $\mathbf{F}_{11}$, and the
  active-inactive penalized likelihood difference $\tilde{\ell}_n(\alpha_{\mathcal{A}},
  \alpha_{\mathcal{A}^c}) - \tilde{\ell}_n(\hat{\alpha}_{\mathcal{A}}, 0) > 0$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2310_00250

/-! ### 1. Propensity Negative Log-Likelihood and Inactive-Coordinate Lipschitz Bound -/

section PropensityNegLogLik

variable {p₀ p : ℕ}

private lemma inner_toLp_row_eq_dotProduct (x : Fin p → ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p)) α = x ⬝ᵥ α.ofLp := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum_sq (α : EuclideanSpace ℝ (Fin p)) :
    ‖α‖ ^ 2 = ∑ j : Fin p, (α.ofLp j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Empirical negative log-likelihood $\ell_n(\alpha; A, \mathbf{X})$ of the propensity model. -/
noncomputable def propensityNegLogLik (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n, (-a i * (X i ⬝ᵥ α.ofLp) + logisticCumulant (X i ⬝ᵥ α.ofLp))

theorem propensityNegLogLik_def (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) : propensityNegLogLik n a X α =
      ∑ i : Fin n, (-a i * (X i ⬝ᵥ α.ofLp) + logisticCumulant (X i ⬝ᵥ α.ofLp)) := rfl

/-- Bridge from `propensityNegLogLik` to `ProbabilityTheory.bernoulliNLL`. -/
theorem propensityNegLogLik_eq_sum_bernoulliNLL (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    propensityNegLogLik n a X α = ∑ i : Fin n, bernoulliNLL (a i) (X i ⬝ᵥ α.ofLp) :=
  Finset.sum_congr rfl fun i _ ↦
    (bernoulliNLL_eq_neg_mul_add_log_one_add_exp (a i) (X i ⬝ᵥ α.ofLp)).symm

/-- Bridge from `propensityNegLogLik` to `ridgeSumBernoulliNLL` at `ρ = 0`. -/
theorem propensityNegLogLik_eq_ridgeSumBernoulliNLL_zero (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    propensityNegLogLik n a X α =
      ridgeSumBernoulliNLL Finset.univ a (fun i ↦ WithLp.toLp 2 (X i)) 0 α := by
  rw [propensityNegLogLik_eq_sum_bernoulliNLL, ridgeSumBernoulliNLL_def, zero_div, zero_mul,
    add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_toLp_row_eq_dotProduct]

/-- Global convexity of `propensityNegLogLik n a X` on `EuclideanSpace ℝ (Fin p)`. -/
theorem convexOn_univ_propensityNegLogLik (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ConvexOn ℝ Set.univ (propensityNegLogLik n a X) := by
  rw [funext (propensityNegLogLik_eq_ridgeSumBernoulliNLL_zero n a X)]
  exact convexOn_univ_ridgeSumBernoulliNLL Finset.univ a _ le_rfl

/-- Continuity of `propensityNegLogLik n a X` on `EuclideanSpace ℝ (Fin p)`. -/
@[fun_prop]
theorem continuous_propensityNegLogLik (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Continuous (propensityNegLogLik n a X) := by
  rw [funext (propensityNegLogLik_eq_ridgeSumBernoulliNLL_zero n a X)]
  exact continuous_ridgeSumBernoulliNLL Finset.univ a _ 0

/-- Nonnegativity of `propensityNegLogLik` when `∀ i, a i ∈ Set.Icc 0 1`. -/
theorem propensityNegLogLik_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    0 ≤ propensityNegLogLik n a X α := by
  rw [propensityNegLogLik_eq_sum_bernoulliNLL]
  exact Finset.sum_nonneg fun i _ ↦ bernoulliNLL_nonneg (ha i) _

private lemma abs_bernoulliNLL_sub_le {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (η₁ η₂ : ℝ) :
    |bernoulliNLL y η₁ - bernoulliNLL y η₂| ≤ |η₁ - η₂| := by
  have hbd : ∀ t : ℝ, ‖deriv (bernoulliNLL y) t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [(hasDerivAt_bernoulliNLL y t).deriv, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Real.sigmoid_pos t, hy.2],
      by linarith [Real.sigmoid_lt_one t, hy.1]⟩
  simpa only [Real.norm_eq_abs, one_mul] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_bernoulliNLL y t).differentiableAt) (fun t _ ↦ hbd t)
    convex_univ (Set.mem_univ η₂) (Set.mem_univ η₁)

/-- **Global inactive-coordinate Lipschitz bound for `propensityNegLogLik`**:
when `∀ i, a i ∈ Set.Icc 0 1` and `hp₀ : p₀ ≤ p`, zeroing out inactive coordinates changes
`propensityNegLogLik` by at most $\sum_{j : p_0 \le j} (\sum_{i=1}^n |X_{ij}|) |\alpha_j|$. -/
theorem abs_propensityNegLogLik_sub_goalActiveEmbed_le {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ≤ p) (X : Matrix (Fin n) (Fin p) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) :
    |propensityNegLogLik n a X α -
        propensityNegLogLik n a X (goalActiveEmbed hp₀ (goalActiveProj hp₀ α))| ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ p₀ ≤ j.1),
        (∑ i : Fin n, |X i j|) * |α.ofLp j| := by
  let α₀ := goalActiveEmbed hp₀ (goalActiveProj hp₀ α)
  let Sc := Finset.univ.filter (fun j : Fin p ↦ p₀ ≤ j.1)
  have hlin (i : Fin n) : X i ⬝ᵥ α.ofLp - X i ⬝ᵥ α₀.ofLp = ∑ j ∈ Sc, X i j * α.ofLp j := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p)) (fun j ↦ p₀ ≤ j.1)]
    have hact : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ p₀ ≤ j.1),
        (X i j * α.ofLp j - X i j * α₀.ofLp j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [α₀, not_le.mp (Finset.mem_filter.mp hj).2]
    rw [hact, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [α₀, not_lt.mpr (Finset.mem_filter.mp hj).2]
  rw [propensityNegLogLik_eq_sum_bernoulliNLL, propensityNegLogLik_eq_sum_bernoulliNLL,
    ← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin n, (bernoulliNLL (a i) (X i ⬝ᵥ α.ofLp) - bernoulliNLL (a i) (X i ⬝ᵥ α₀.ofLp))|
      ≤ ∑ i : Fin n, |X i ⬝ᵥ α.ofLp - X i ⬝ᵥ α₀.ofLp| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_bernoulliNLL_sub_le (ha i) _ _)
    _ ≤ ∑ i : Fin n, ∑ j ∈ Sc, |X i j| * |α.ofLp j| :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hlin i]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
    _ = ∑ j ∈ Sc, (∑ i : Fin n, |X i j|) * |α.ofLp j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

end PropensityNegLogLik

/-! ### 2. Outcome OLS Adaptive Weights, GOAL Penalized Objective, and Minimizer Properties -/

section OutcomeOlsAndGoal

variable {p₀ p : ℕ}

/-- Augmented outcome design matrix $[A \mid \mathbf{X}]$ indexed by `Option (Fin p)`. -/
def goalOutcomeDesign (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Option (Fin p)) ℝ := fun i o ↦ Option.casesOn o (a i) (fun j ↦ X i j)

theorem goalOutcomeDesign_def (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    goalOutcomeDesign n a X = fun i o ↦ Option.casesOn o (a i) (fun j ↦ X i j) := rfl

@[simp, grind =]
theorem goalOutcomeDesign_apply_none (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : goalOutcomeDesign n a X i none = a i := rfl

@[simp, grind =]
theorem goalOutcomeDesign_apply_some (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    goalOutcomeDesign n a X i (some j) = X i j := rfl

@[simp, grind =]
theorem goalOutcomeDesign_mulVec (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β_A : ℝ) (β : Fin p → ℝ) (i : Fin n) :
    (goalOutcomeDesign n a X *ᵥ fun o ↦ Option.casesOn o β_A β) i = β_A * a i + X i ⬝ᵥ β := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option, dotProduct]; simp; ring

/-- Outcome OLS treatment-effect estimator $\hat{\beta}_A^{\mathrm{ols}}$. -/
noncomputable def goalOlsTreatment (n : ℕ) (y a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  multipleOlsEstimate (goalOutcomeDesign n a X) y none

theorem goalOlsTreatment_def (n : ℕ) (y a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    goalOlsTreatment n y a X = multipleOlsEstimate (goalOutcomeDesign n a X) y none := rfl

/-- Outcome OLS covariate estimator $\hat{\beta}_j^{\mathrm{ols}}$. -/
noncomputable def goalOlsCovariate (n : ℕ) (y a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : ℝ := multipleOlsEstimate (goalOutcomeDesign n a X) y (some j)

theorem goalOlsCovariate_def (n : ℕ) (y a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    goalOlsCovariate n y a X j = multipleOlsEstimate (goalOutcomeDesign n a X) y (some j) := rfl

/-- Exact variational link between `olsObjective (goalOutcomeDesign n a X) y` and
$\sum_{i=1}^n (y_i - \beta_A a_i - x_i^{\mathsf{T}} \beta)^2$. -/
theorem olsObjective_goalOutcomeDesign (n : ℕ) (y a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β_A : ℝ) (β : Fin p → ℝ) :
    olsObjective (goalOutcomeDesign n a X) y (fun o ↦ Option.casesOn o β_A β) =
      ∑ i : Fin n, (y i - β_A * a i - X i ⬝ᵥ β) ^ 2 := by
  rw [olsObjective_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [goalOutcomeDesign_mulVec, sub_sub]

/-- Full-rank characterization of the global outcome OLS minimizer. -/
theorem isMinOn_goalOutcomeOls_iff {n : ℕ} (y : Fin n → ℝ) {a : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hpos : (gramMatrix (goalOutcomeDesign n a X)).PosDef)
    (q : ℝ × (Fin p → ℝ)) :
    IsMinOn (fun r : ℝ × (Fin p → ℝ) ↦ ∑ i : Fin n, (y i - r.1 * a i - X i ⬝ᵥ r.2) ^ 2)
        Set.univ q ↔ q = (goalOlsTreatment n y a X, goalOlsCovariate n y a X) := by
  have hunit : IsUnit (gramMatrix (goalOutcomeDesign n a X)).det :=
    (isUnit_det_gramMatrix_iff_injective _).mpr ((posDef_gramMatrix_iff_injective _).mp hpos)
  have hmin_iff : IsMinOn
      (fun r : ℝ × (Fin p → ℝ) ↦ ∑ i : Fin n, (y i - r.1 * a i - X i ⬝ᵥ r.2) ^ 2) Set.univ q ↔
      IsMinOn (olsObjective (goalOutcomeDesign n a X) y) Set.univ
        (fun o ↦ Option.casesOn o q.1 q.2) := by
    simp only [isMinOn_iff, Set.mem_univ, forall_const]
    refine ⟨fun h θ ↦ ?_, fun h r ↦ ?_⟩
    · have hθ : θ = fun o ↦ Option.casesOn o (θ none) (fun j ↦ θ (some j)) := by
        ext o; cases o <;> rfl
      rw [olsObjective_goalOutcomeDesign, hθ, olsObjective_goalOutcomeDesign]
      exact h (θ none, fun j ↦ θ (some j))
    · simpa only [← olsObjective_goalOutcomeDesign] using h (fun o ↦ Option.casesOn o r.1 r.2)
  rw [hmin_iff, isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit]
  refine ⟨fun heq ↦ Prod.ext (congrFun heq none) (funext fun j ↦ congrFun heq (some j)), ?_⟩
  rintro rfl; ext o; cases o <;> rfl

/-- Unique global minimizer of $\|Y - \beta_A A - \mathbf{X}\beta\|_2^2$ under full column rank. -/
theorem existsUnique_isMinOn_goalOutcomeOls {n : ℕ} (y : Fin n → ℝ) {a : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hpos : (gramMatrix (goalOutcomeDesign n a X)).PosDef) :
    ∃! q : ℝ × (Fin p → ℝ),
      IsMinOn (fun r : ℝ × (Fin p → ℝ) ↦ ∑ i : Fin n, (y i - r.1 * a i - X i ⬝ᵥ r.2) ^ 2)
        Set.univ q :=
  ⟨(goalOlsTreatment n y a X, goalOlsCovariate n y a X),
    (isMinOn_goalOutcomeOls_iff y hpos _).mpr rfl,
    fun q hq ↦ (isMinOn_goalOutcomeOls_iff y hpos q).mp hq⟩

/-- Outcome-adaptive penalty weights $\hat{w}_j = |\hat{\beta}_j^{\mathrm{ols}}|^{-\gamma}$. -/
noncomputable def goalAdaptiveWeights (γ : ℝ) (n : ℕ) (y a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ := |goalOlsCovariate n y a X j| ^ (-γ)

theorem goalAdaptiveWeights_def (γ : ℝ) (n : ℕ) (y a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    goalAdaptiveWeights γ n y a X j = |goalOlsCovariate n y a X j| ^ (-γ) := rfl

/-- Unconditional nonnegativity $0 \le \hat{w}_j$ of `goalAdaptiveWeights`. -/
theorem goalAdaptiveWeights_nonneg (γ : ℝ) (n : ℕ) (y a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : 0 ≤ goalAdaptiveWeights γ n y a X j :=
  Real.rpow_nonneg (abs_nonneg _) (-γ)

/-- Strict positivity $0 < \hat{w}_j$ whenever $\hat{\beta}_j^{\mathrm{ols}} \ne 0$. -/
theorem goalAdaptiveWeights_pos (γ : ℝ) {n : ℕ} {y a : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {j : Fin p} (hne : goalOlsCovariate n y a X j ≠ 0) :
    0 < goalAdaptiveWeights γ n y a X j := Real.rpow_pos_of_pos (abs_pos.mpr hne) (-γ)

/-- Generalized outcome-adaptive lasso (GOAL) penalized negative log-likelihood. -/
noncomputable def goalObjective (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam₁ lam₂ : ℝ) (w : Fin p → ℝ) (α : EuclideanSpace ℝ (Fin p)) : ℝ :=
  propensityNegLogLik n a X α + lam₁ * ∑ j : Fin p, w j * |α.ofLp j| +
    lam₂ * ∑ j : Fin p, (α.ofLp j) ^ 2

theorem goalObjective_def (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam₁ lam₂ : ℝ) (w : Fin p → ℝ) (α : EuclideanSpace ℝ (Fin p)) :
    goalObjective n a X lam₁ lam₂ w α =
      propensityNegLogLik n a X α + lam₁ * ∑ j : Fin p, w j * |α.ofLp j| +
        lam₂ * ∑ j : Fin p, (α.ofLp j) ^ 2 := rfl

/-- Predicate asserting that `α_hat` globally minimizes `goalObjective n a X lam₁ lam₂ w`. -/
def IsGoalMinimizer (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam₁ lam₂ : ℝ) (w : Fin p → ℝ) (α_hat : EuclideanSpace ℝ (Fin p)) : Prop :=
  IsMinOn (goalObjective n a X lam₁ lam₂ w) Set.univ α_hat

theorem isGoalMinimizer_def (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam₁ lam₂ : ℝ) (w : Fin p → ℝ) (α_hat : EuclideanSpace ℝ (Fin p)) :
    IsGoalMinimizer n a X lam₁ lam₂ w α_hat =
      IsMinOn (goalObjective n a X lam₁ lam₂ w) Set.univ α_hat := rfl

@[simp, grind =]
theorem isGoalMinimizer_iff {n : ℕ} {a : Fin n → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {lam₁ lam₂ : ℝ} {w : Fin p → ℝ} {α_hat : EuclideanSpace ℝ (Fin p)} :
    IsGoalMinimizer n a X lam₁ lam₂ w α_hat ↔
      IsMinOn (goalObjective n a X lam₁ lam₂ w) Set.univ α_hat := Iff.rfl

/-- Bridge from `goalObjective` to `ridgeSumBernoulliNLL` with ridge parameter `2 * lam₂`. -/
theorem goalObjective_eq_ridgeSumBernoulliNLL_add_l1 (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α : EuclideanSpace ℝ (Fin p)) :
    goalObjective n a X lam₁ lam₂ w α =
      ridgeSumBernoulliNLL Finset.univ a (fun i ↦ WithLp.toLp 2 (X i)) (2 * lam₂) α +
        lam₁ * ∑ j : Fin p, w j * |α.ofLp j| := by
  rw [goalObjective_def, propensityNegLogLik_eq_sum_bernoulliNLL, ridgeSumBernoulliNLL_def,
    norm_sq_euclideanSpace_eq_sum_sq]
  have hsum : (∑ i : Fin n, bernoulliNLL (a i) (X i ⬝ᵥ α.ofLp)) =
      ∑ i : Fin n, bernoulliNLL (a i) (inner ℝ (WithLp.toLp 2 (X i)) α) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [inner_toLp_row_eq_dotProduct]
  rw [hsum]; ring

/-- Active-inactive penalty decomposition of `goalObjective`. -/
theorem goalObjective_sub_goalActiveEmbed (hp₀ : p₀ ≤ p) (n : ℕ) (a : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam₁ lam₂ : ℝ) (w : Fin p → ℝ)
    (α : EuclideanSpace ℝ (Fin p)) :
    goalObjective n a X lam₁ lam₂ w α -
        goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ (goalActiveProj hp₀ α)) =
      (propensityNegLogLik n a X α -
          propensityNegLogLik n a X (goalActiveEmbed hp₀ (goalActiveProj hp₀ α))) +
        lam₁ * (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ p₀ ≤ j.1), w j * |α.ofLp j|) +
        lam₂ * ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ p₀ ≤ j.1), (α.ofLp j) ^ 2 := by
  let α₀ := goalActiveEmbed hp₀ (goalActiveProj hp₀ α)
  have hpart (g : Fin p → ℝ → ℝ) (hg0 : ∀ j, g j 0 = 0) :
      (∑ j : Fin p, g j (α.ofLp j)) - (∑ j : Fin p, g j (α₀.ofLp j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ p₀ ≤ j.1), g j (α.ofLp j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin p)) (fun j : Fin p ↦ p₀ ≤ j.1)]
    have hact : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ p₀ ≤ j.1),
        (g j (α.ofLp j) - g j (α₀.ofLp j))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [α₀, not_le.mp (Finset.mem_filter.mp hj).2]
    rw [hact, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [α₀, not_lt.mpr (Finset.mem_filter.mp hj).2, hg0 j]
  rw [goalObjective_def, goalObjective_def, ← hpart (fun j t ↦ w j * |t|) (by simp),
    ← hpart (fun _ t ↦ t ^ 2) (by simp)]; ring

/-- **Deterministic inactive-coordinate sparsity domination**: whenever `∀ i, a i ∈ [0, 1]`,
`0 ≤ lam₂`, and `∑ i, |X i j| < lam₁ * w j` for every inactive index `j` (`p₀ ≤ j.1`), any vector
`α` with a nonzero inactive coordinate has strictly larger `goalObjective` than its active
zero-padded projection `goalActiveEmbed hp₀ (goalActiveProj hp₀ α)`. -/
theorem goalObjective_goalActiveEmbed_lt_of_inactive_ne_zero {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ≤ p) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) {w : Fin p → ℝ}
    (hdom : ∀ j : Fin p, p₀ ≤ j.1 → (∑ i : Fin n, |X i j|) < lam₁ * w j)
    {α : EuclideanSpace ℝ (Fin p)} (hne : ∃ j : Fin p, p₀ ≤ j.1 ∧ α.ofLp j ≠ 0) :
    goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ (goalActiveProj hp₀ α)) <
      goalObjective n a X lam₁ lam₂ w α := by
  let Sc := Finset.univ.filter (fun j : Fin p ↦ p₀ ≤ j.1)
  have hlip := (abs_le.mp (abs_propensityNegLogLik_sub_goalActiveEmbed_le ha hp₀ X α)).1
  have hsub := goalObjective_sub_goalActiveEmbed hp₀ n a X lam₁ lam₂ w α
  have hl2_nn : 0 ≤ lam₂ * ∑ j ∈ Sc, (α.ofLp j) ^ 2 :=
    mul_nonneg hlam₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hne
  have hj₀_mem : j₀ ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ge⟩
  have hsum_strict :
      (∑ j ∈ Sc, (∑ i : Fin n, |X i j|) * |α.ofLp j|) <
        ∑ j ∈ Sc, (lam₁ * w j) * |α.ofLp j| :=
    Finset.sum_lt_sum
      (fun j hj ↦ mul_le_mul_of_nonneg_right
        (hdom j (Finset.mem_filter.mp hj).2).le (abs_nonneg _))
      ⟨j₀, hj₀_mem, mul_lt_mul_of_pos_right (hdom j₀ hj₀_ge) (abs_pos.mpr hj₀_ne)⟩
  have hpen_eq : lam₁ * (∑ j ∈ Sc, w j * |α.ofLp j|) =
      ∑ j ∈ Sc, (lam₁ * w j) * |α.ofLp j| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Any global minimizer of `goalObjective` under strict inactive penalty domination vanishes on
all inactive coordinates and restricts to a global minimizer on the active subspace. -/
theorem eq_goalActiveEmbed_goalActiveProj_of_isGoalMinimizer {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ≤ p) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) {w : Fin p → ℝ}
    (hdom : ∀ j : Fin p, p₀ ≤ j.1 → (∑ i : Fin n, |X i j|) < lam₁ * w j)
    {α_hat : EuclideanSpace ℝ (Fin p)} (hmin : IsGoalMinimizer n a X lam₁ lam₂ w α_hat) :
    (∀ j : Fin p, p₀ ≤ j.1 → α_hat.ofLp j = 0) ∧
      goalActiveEmbed hp₀ (goalActiveProj hp₀ α_hat) = α_hat ∧
      IsMinOn (fun α_A : EuclideanSpace ℝ (Fin p₀) ↦
        goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ α_A)) Set.univ
          (goalActiveProj hp₀ α_hat) := by
  have hzero : ∀ j : Fin p, p₀ ≤ j.1 → α_hat.ofLp j = 0 := by
    intro j hj; by_contra hne
    have hlt := goalObjective_goalActiveEmbed_lt_of_inactive_ne_zero ha hp₀ X hlam₂ hdom
      ⟨j, hj, hne⟩
    exact not_lt_of_ge (isMinOn_iff.mp (isGoalMinimizer_iff.mp hmin)
      (goalActiveEmbed hp₀ (goalActiveProj hp₀ α_hat)) (Set.mem_univ _)) hlt
  have hemb : goalActiveEmbed hp₀ (goalActiveProj hp₀ α_hat) = α_hat :=
    (goalActiveEmbed_goalActiveProj_eq_iff hp₀ α_hat).mpr hzero
  refine ⟨hzero, hemb, fun α_A _ ↦ ?_⟩
  change goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ (goalActiveProj hp₀ α_hat)) ≤
    goalObjective n a X lam₁ lam₂ w (goalActiveEmbed hp₀ α_A)
  rw [hemb]
  exact isMinOn_iff.mp (isGoalMinimizer_iff.mp hmin) (goalActiveEmbed hp₀ α_A) (Set.mem_univ _)

/-- Continuity of `goalObjective n a X lam₁ lam₂ w` on `EuclideanSpace ℝ (Fin p)`. -/
@[fun_prop]
theorem continuous_goalObjective (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (lam₁ lam₂ : ℝ) (w : Fin p → ℝ) : Continuous (goalObjective n a X lam₁ lam₂ w) := by
  have hl1 : Continuous (fun α : EuclideanSpace ℝ (Fin p) ↦
      ∑ j ∈ (Finset.univ : Finset (Fin p)), w j * |α.ofLp j|) := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul
        (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).abs)).add ih
  rw [funext (goalObjective_eq_ridgeSumBernoulliNLL_add_l1 n a X lam₁ lam₂ w)]
  exact (continuous_ridgeSumBernoulliNLL Finset.univ a _ (2 * lam₂)).add (continuous_const.mul hl1)

/-- Nonnegativity of `goalObjective` when `a i ∈ [0, 1]`, `0 ≤ lam₁`, `0 ≤ lam₂`, and `0 ≤ w j`. -/
theorem goalObjective_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (α : EuclideanSpace ℝ (Fin p)) :
    0 ≤ goalObjective n a X lam₁ lam₂ w α := by
  rw [goalObjective_def]
  exact add_nonneg (add_nonneg (propensityNegLogLik_nonneg ha X α)
    (mul_nonneg hlam₁ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _))))
    (mul_nonneg hlam₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma convexOn_univ_weighted_l1 {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) {w : Fin p → ℝ}
    (hw : ∀ j, 0 ≤ w j) : ConvexOn ℝ Set.univ
      (fun α : EuclideanSpace ℝ (Fin p) ↦ lam₁ * ∑ j : Fin p, w j * |α.ofLp j|) :=
  ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ _ ↦ by
    simp only [smul_eq_mul]
    calc
      lam₁ * ∑ j : Fin p, w j * |(c₁ • u + c₂ • v).ofLp j|
        ≤ lam₁ * ∑ j : Fin p, (c₁ * (w j * |u.ofLp j|) + c₂ * (w j * |v.ofLp j|)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            have habs : |(c₁ • u + c₂ • v).ofLp j| ≤ c₁ * |u.ofLp j| + c₂ * |v.ofLp j| := by
              simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
                abs_of_nonneg hc₁, abs_of_nonneg hc₂] using
                abs_add_le (c₁ * u.ofLp j) (c₂ * v.ofLp j)
            linarith [mul_le_mul_of_nonneg_left habs (hw j)]) hlam₁
      _ = c₁ * (lam₁ * ∑ j : Fin p, w j * |u.ofLp j|) +
            c₂ * (lam₁ * ∑ j : Fin p, w j * |v.ofLp j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring⟩

/-- Global `(2 * lam₂)`-strong convexity of `goalObjective` when `0 ≤ lam₁` and `∀ j, 0 ≤ w j`. -/
theorem strongConvexOn_univ_goalObjective (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) :
    StrongConvexOn Set.univ (2 * lam₂) (goalObjective n a X lam₁ lam₂ w) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun α : EuclideanSpace ℝ (Fin p) ↦
      goalObjective n a X lam₁ lam₂ w α - 2 * lam₂ / 2 * ‖α‖ ^ 2) =
      propensityNegLogLik n a X + fun α ↦ lam₁ * ∑ j : Fin p, w j * |α.ofLp j| := by
    ext α; rw [goalObjective_def, norm_sq_euclideanSpace_eq_sum_sq, Pi.add_apply]; ring
  rw [heq]; exact (convexOn_univ_propensityNegLogLik n a X).add (convexOn_univ_weighted_l1 hlam₁ hw)

/-- Global convexity of `goalObjective` whenever `0 ≤ lam₁`, `0 ≤ lam₂`, and `∀ j, 0 ≤ w j`. -/
theorem convexOn_univ_goalObjective (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ConvexOn ℝ Set.univ (goalObjective n a X lam₁ lam₂ w) :=
  strongConvexOn_zero.mp
    ((strongConvexOn_univ_goalObjective n a X hlam₁ lam₂ hw).mono (by positivity))

/-- Global strict convexity of `goalObjective` whenever `0 ≤ lam₁`, `0 < lam₂`, and `0 ≤ w j`. -/
theorem strictConvexOn_univ_goalObjective (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) :
    StrictConvexOn ℝ Set.univ (goalObjective n a X lam₁ lam₂ w) :=
  (strongConvexOn_univ_goalObjective n a X hlam₁ lam₂ hw).strictConvexOn (by positivity)

private lemma exists_isGoalMinimizer_of_coercive_ball {n : ℕ} {a : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {lam₁ lam₂ R : ℝ} {w : Fin p → ℝ} (hR : 0 ≤ R)
    (hcoerc : ∀ α : EuclideanSpace ℝ (Fin p), R < ‖α‖ →
      goalObjective n a X lam₁ lam₂ w 0 ≤ goalObjective n a X lam₁ lam₂ w α) :
    ∃ α_hat : EuclideanSpace ℝ (Fin p), IsGoalMinimizer n a X lam₁ lam₂ w α_hat := by
  obtain ⟨α_hat, _, hmin_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR)
      (continuous_goalObjective n a X lam₁ lam₂ w).continuousOn
  refine ⟨α_hat, isMinOn_iff.mpr fun α _ ↦ ?_⟩
  by_cases hα : α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R
  · exact isMinOn_iff.mp hmin_ball α hα
  · exact (isMinOn_iff.mp hmin_ball 0 (Metric.mem_closedBall_self hR)).trans
      (hcoerc α (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hα))

/-- **Unique global minimizer existence for GOAL (`0 < lam₂`)**:
whenever `0 ≤ lam₁`, `0 < lam₂`, and `∀ j, 0 ≤ w j`, `goalObjective n a X lam₁ lam₂ w` admits a
unique global minimizer in `EuclideanSpace ℝ (Fin p)`. -/
theorem existsUnique_isGoalMinimizer (n : ℕ) (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∃! α_hat : EuclideanSpace ℝ (Fin p), IsGoalMinimizer n a X lam₁ lam₂ w α_hat := by
  let L : ℝ := ∑ i : Fin n, |a i| * ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin p))‖
  set F0 : ℝ := goalObjective n a X lam₁ lam₂ w 0
  let M0 : ℝ := max 0 F0
  let R : ℝ := max 1 ((L + M0) / lam₂)
  have hlow : ∀ α : EuclideanSpace ℝ (Fin p),
      lam₂ * ‖α‖ ^ 2 - L * ‖α‖ ≤ goalObjective n a X lam₁ lam₂ w α := fun α ↦ by
    have hnll : -(L * ‖α‖) ≤ propensityNegLogLik n a X α := by
      rw [propensityNegLogLik_def]
      have hsum : (∑ i : Fin n,
          -(|a i| * ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin p))‖ * ‖α‖)) ≤
          ∑ i : Fin n, (-a i * (X i ⬝ᵥ α.ofLp) + logisticCumulant (X i ⬝ᵥ α.ofLp)) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hcs : |X i ⬝ᵥ α.ofLp| ≤
              ‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin p))‖ * ‖α‖ := by
            rw [← inner_toLp_row_eq_dotProduct]
            simpa only [Real.norm_eq_abs] using
              norm_inner_le_norm (𝕜 := ℝ) (WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin p)) α
          have hprod : |a i * (X i ⬝ᵥ α.ofLp)| ≤
              |a i| * (‖(WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin p))‖ * ‖α‖) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
          linarith [(abs_le.mp hprod).2, logisticCumulant_pos (X i ⬝ᵥ α.ofLp)]
      simpa only [L, Finset.sum_neg_distrib, Finset.sum_mul] using hsum
    have hl1 : 0 ≤ lam₁ * ∑ j : Fin p, w j * |α.ofLp j| :=
      mul_nonneg hlam₁ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _))
    rw [goalObjective_def, ← norm_sq_euclideanSpace_eq_sum_sq]; linarith
  obtain ⟨α_hat, hmin⟩ := exists_isGoalMinimizer_of_coercive_ball
      (R := R) (zero_le_one.trans (le_max_left _ _)) fun α hα ↦ by
    have h1 : 1 < ‖α‖ := lt_of_le_of_lt (le_max_left _ _) hα
    have h3 : L + M0 < ‖α‖ * lam₂ := (div_lt_iff₀ hlam₂).mp (lt_of_le_of_lt (le_max_right _ _) hα)
    have h4 : M0 ≤ lam₂ * ‖α‖ - L :=
      le_sub_iff_add_le.mpr ((add_comm M0 L).trans_lt (h3.trans_eq (mul_comm _ _))).le
    calc
      F0 ≤ M0 := le_max_right 0 F0
      _ ≤ M0 * ‖α‖ := le_mul_of_one_le_right (le_max_left 0 F0) h1.le
      _ ≤ (lam₂ * ‖α‖ - L) * ‖α‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg α)
      _ = lam₂ * ‖α‖ ^ 2 - L * ‖α‖ := by ring
      _ ≤ goalObjective n a X lam₁ lam₂ w α := hlow α
  refine ⟨α_hat, hmin, fun β hβ ↦ ?_⟩
  by_contra hne
  have hsc := strictConvexOn_univ_goalObjective n a X hlam₁ hlam₂ hw
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hstrict := hsc.2 (Set.mem_univ β) (Set.mem_univ α_hat) hne h12 h12 (by norm_num)
  have hmid := isMinOn_iff.mp (isGoalMinimizer_iff.mp hmin)
    ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • α_hat) (Set.mem_univ _)
  have hle_β := isMinOn_iff.mp (isGoalMinimizer_iff.mp hmin) β (Set.mem_univ _)
  have hle_α := isMinOn_iff.mp (isGoalMinimizer_iff.mp hβ) α_hat (Set.mem_univ _)
  simp only [smul_eq_mul] at hstrict hmid; linarith

/-- **Global minimizer existence for GOAL under positive adaptive weights (`0 ≤ lam₂`)**:
whenever `0 < lam₁`, `0 ≤ lam₂`, `∀ j, 0 < w j`, and `∀ i, a i ∈ Set.Icc 0 1`,
`goalObjective n a X lam₁ lam₂ w` attains a global minimum on `EuclideanSpace ℝ (Fin p)`. -/
theorem exists_isGoalMinimizer_of_pos_weights {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin n) (Fin p) ℝ) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 ≤ lam₂) {w : Fin p → ℝ} (hw : ∀ j, 0 < w j) :
    ∃ α_hat : EuclideanSpace ℝ (Fin p), IsGoalMinimizer n a X lam₁ lam₂ w α_hat := by
  by_cases hp : IsEmpty (Fin p)
  · refine ⟨0, isMinOn_iff.mpr fun α _ ↦ ?_⟩
    rw [show α = 0 by ext j; exact (hp.false j).elim]
  · obtain ⟨j₀⟩ := not_isEmpty_iff.mp hp
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
    let wMin : ℝ := Finset.univ.inf' hne w
    have hprod_pos : 0 < lam₁ * wMin := mul_pos hlam₁ ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ hw j)
    set F0 : ℝ := goalObjective n a X lam₁ lam₂ w 0
    have hR_nn : 0 ≤ F0 / (lam₁ * wMin) :=
      div_nonneg (goalObjective_nonneg ha X hlam₁.le hlam₂ (fun j ↦ (hw j).le) 0) hprod_pos.le
    refine exists_isGoalMinimizer_of_coercive_ball (R := F0 / (lam₁ * wMin)) hR_nn fun α hα ↦ ?_
    have hnorm_l1 : ‖α‖ ≤ ∑ j : Fin p, |α.ofLp j| := by
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      exact (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]).trans_le
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)
    have hl1_low : (lam₁ * wMin) * ‖α‖ ≤ lam₁ * ∑ j : Fin p, w j * |α.ofLp j| := by
      calc
        (lam₁ * wMin) * ‖α‖ ≤ (lam₁ * wMin) * ∑ j : Fin p, |α.ofLp j| :=
          mul_le_mul_of_nonneg_left hnorm_l1 hprod_pos.le
        _ = lam₁ * ∑ j : Fin p, wMin * |α.ofLp j| := by rw [mul_assoc, Finset.mul_sum]
        _ ≤ lam₁ * ∑ j : Fin p, w j * |α.ofLp j| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ j)) (abs_nonneg _))
            hlam₁.le
    have hF0_lt : F0 < (lam₁ * wMin) * ‖α‖ := by
      simpa only [mul_comm ‖α‖] using (div_lt_iff₀ hprod_pos).mp hα
    have hnll_nn := propensityNegLogLik_nonneg ha X α
    have hl2_nn : 0 ≤ lam₂ * ∑ j : Fin p, (α.ofLp j) ^ 2 :=
      mul_nonneg hlam₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change F0 ≤ goalObjective n a X lam₁ lam₂ w α
    rw [goalObjective_def]; linarith

end OutcomeOlsAndGoal

/-! ### 3. Fisher Information Matrix Block Structure and Binary Bartlett Identity -/

section FisherInformationAndBartlett

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p₀ p : ℕ}

/-- Population Fisher information matrix $\mathbf{F}(\alpha^*)$ of the full propensity model. -/
noncomputable def propensityFisherMatrix (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun j k ↦ ∫ ω, Real.sigmoid (X₀ ω ⬝ᵥ α_star) *
    (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) * X₀ ω j * X₀ ω k ∂P

theorem propensityFisherMatrix_def (P : Measure Ω) (X₀ : Ω → Fin p → ℝ) (α_star : Fin p → ℝ) :
    propensityFisherMatrix P X₀ α_star = fun j k ↦ ∫ ω, Real.sigmoid (X₀ ω ⬝ᵥ α_star) *
      (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) * X₀ ω j * X₀ ω k ∂P := rfl

@[simp, grind =]
theorem propensityFisherMatrix_apply (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) (j k : Fin p) : propensityFisherMatrix P X₀ α_star j k =
      ∫ ω, Real.sigmoid (X₀ ω ⬝ᵥ α_star) *
        (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) * X₀ ω j * X₀ ω k ∂P := rfl

/-- Active-active $(1, 1)$ Fisher information block $\mathbf{F}_{11}$. -/
noncomputable def propensityFisherBlock11 (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : Matrix (Fin p₀) (Fin p₀) ℝ :=
  fun j k ↦ propensityFisherMatrix P X₀ α_star ⟨j.1, j.2.trans_le hp₀⟩ ⟨k.1, k.2.trans_le hp₀⟩

theorem propensityFisherBlock11_def (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : propensityFisherBlock11 hp₀ P X₀ α_star =
      fun j k ↦ propensityFisherMatrix P X₀ α_star
        ⟨j.1, j.2.trans_le hp₀⟩ ⟨k.1, k.2.trans_le hp₀⟩ := rfl

@[simp, grind =]
theorem propensityFisherBlock11_apply (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (X₀ : Ω → Fin p → ℝ) (α_star : Fin p → ℝ) (j k : Fin p₀) :
    propensityFisherBlock11 hp₀ P X₀ α_star j k =
      propensityFisherMatrix P X₀ α_star ⟨j.1, j.2.trans_le hp₀⟩ ⟨k.1, k.2.trans_le hp₀⟩ := rfl

/-- Active-inactive $(1, 2)$ Fisher information block $\mathbf{F}_{12}$. -/
noncomputable def propensityFisherBlock12 (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : Matrix (Fin p₀) (Fin (p - p₀)) ℝ :=
  fun j k ↦ propensityFisherMatrix P X₀ α_star ⟨j.1, j.2.trans_le hp₀⟩
    ⟨p₀ + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.2 p₀) (Nat.add_sub_of_le hp₀).le⟩

theorem propensityFisherBlock12_def (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : propensityFisherBlock12 hp₀ P X₀ α_star =
      fun j k ↦ propensityFisherMatrix P X₀ α_star ⟨j.1, j.2.trans_le hp₀⟩
        ⟨p₀ + k.1, Nat.add_lt_of_lt_sub' k.2⟩ := rfl

@[simp, grind =]
theorem propensityFisherBlock12_apply (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (X₀ : Ω → Fin p → ℝ) (α_star : Fin p → ℝ) (j : Fin p₀) (k : Fin (p - p₀)) :
    propensityFisherBlock12 hp₀ P X₀ α_star j k =
      propensityFisherMatrix P X₀ α_star ⟨j.1, j.2.trans_le hp₀⟩
        ⟨p₀ + k.1, Nat.add_lt_of_lt_sub' k.2⟩ := rfl

/-- Inactive-active $(2, 1)$ Fisher information block $\mathbf{F}_{21}$. -/
noncomputable def propensityFisherBlock21 (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : Matrix (Fin (p - p₀)) (Fin p₀) ℝ :=
  fun j k ↦ propensityFisherMatrix P X₀ α_star
    ⟨p₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 p₀) (Nat.add_sub_of_le hp₀).le⟩
    ⟨k.1, k.2.trans_le hp₀⟩

theorem propensityFisherBlock21_def (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : propensityFisherBlock21 hp₀ P X₀ α_star =
      fun j k ↦ propensityFisherMatrix P X₀ α_star
        ⟨p₀ + j.1, Nat.add_lt_of_lt_sub' j.2⟩ ⟨k.1, k.2.trans_le hp₀⟩ := rfl

@[simp, grind =]
theorem propensityFisherBlock21_apply (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (X₀ : Ω → Fin p → ℝ) (α_star : Fin p → ℝ) (j : Fin (p - p₀)) (k : Fin p₀) :
    propensityFisherBlock21 hp₀ P X₀ α_star j k = propensityFisherMatrix P X₀ α_star
      ⟨p₀ + j.1, Nat.add_lt_of_lt_sub' j.2⟩ ⟨k.1, k.2.trans_le hp₀⟩ := rfl

/-- Inactive-inactive $(2, 2)$ Fisher information block $\mathbf{F}_{22}$. -/
noncomputable def propensityFisherBlock22 (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : Matrix (Fin (p - p₀)) (Fin (p - p₀)) ℝ :=
  fun j k ↦ propensityFisherMatrix P X₀ α_star
    ⟨p₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 p₀) (Nat.add_sub_of_le hp₀).le⟩
    ⟨p₀ + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.2 p₀) (Nat.add_sub_of_le hp₀).le⟩

theorem propensityFisherBlock22_def (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_star : Fin p → ℝ) : propensityFisherBlock22 hp₀ P X₀ α_star =
      fun j k ↦ propensityFisherMatrix P X₀ α_star
        ⟨p₀ + j.1, Nat.add_lt_of_lt_sub' j.2⟩ ⟨p₀ + k.1, Nat.add_lt_of_lt_sub' k.2⟩ := rfl

@[simp, grind =]
theorem propensityFisherBlock22_apply (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (X₀ : Ω → Fin p → ℝ) (α_star : Fin p → ℝ) (j k : Fin (p - p₀)) :
    propensityFisherBlock22 hp₀ P X₀ α_star j k = propensityFisherMatrix P X₀ α_star
      ⟨p₀ + j.1, Nat.add_lt_of_lt_sub' j.2⟩ ⟨p₀ + k.1, Nat.add_lt_of_lt_sub' k.2⟩ := rfl

/-- Symmetry of `propensityFisherMatrix P X₀ α_star`. -/
theorem propensityFisherMatrix_isSymm (P : Measure Ω) (X₀ : Ω → Fin p → ℝ) (α_star : Fin p → ℝ) :
    (propensityFisherMatrix P X₀ α_star).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, propensityFisherMatrix_apply]; congr 1; ext ω; ring

private lemma integrable_bdd_mul_covar {P : Measure Ω} {X₀ : Ω → Fin p → ℝ}
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X₀ ω j) 2 P) {w : Ω → ℝ} {C : ℝ}
    (hw_aesm : AEStronglyMeasurable w P) (hw_bd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ C) (j k : Fin p) :
    Integrable (fun ω ↦ w ω * X₀ ω j * X₀ ω k) P :=
  (((hX j).integrable_mul (hX k)).bdd_mul hw_aesm hw_bd).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

private lemma integrable_fisher_entry {P : Measure Ω} {X₀ : Ω → Fin p → ℝ}
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X₀ ω j) 2 P) (α_star : Fin p → ℝ) (j k : Fin p) :
    Integrable (fun ω ↦ Real.sigmoid (X₀ ω ⬝ᵥ α_star) *
      (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) * X₀ ω j * X₀ ω k) P := by
  have hsig : AEStronglyMeasurable (fun ω ↦ Real.sigmoid (X₀ ω ⬝ᵥ α_star)) P :=
    continuous_sigmoid.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
        (hX l).aestronglyMeasurable.mul_const (α_star l))
  refine integrable_bdd_mul_covar hX
    (w := fun ω ↦ Real.sigmoid (X₀ ω ⬝ᵥ α_star) * (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)))
    (C := 1 / 4) (hsig.mul (aestronglyMeasurable_const.sub hsig))
    (Eventually.of_forall fun _ ↦ ?_) j k
  rw [Real.norm_eq_abs, abs_of_pos (sigmoid_mul_one_sub_mem_Ioc _).1]
  exact (sigmoid_mul_one_sub_mem_Ioc _).2

/-- Quadratic-form integral representation of `propensityFisherMatrix P X₀ α_star`. -/
theorem dotProduct_propensityFisherMatrix_mulVec {P : Measure Ω} {X₀ : Ω → Fin p → ℝ}
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X₀ ω j) 2 P) (α_star v : Fin p → ℝ) :
    v ⬝ᵥ (propensityFisherMatrix P X₀ α_star *ᵥ v) =
      ∫ ω, Real.sigmoid (X₀ ω ⬝ᵥ α_star) * (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) *
        (X₀ ω ⬝ᵥ v) ^ 2 ∂P := by
  change (∑ j : Fin p, v j * ∑ k : Fin p, propensityFisherMatrix P X₀ α_star j k * v k) = _
  simp_rw [propensityFisherMatrix_apply, Finset.mul_sum]
  have hrow : ∀ j : Fin p,
      (∑ k : Fin p, v j * ((∫ ω, Real.sigmoid (X₀ ω ⬝ᵥ α_star) *
          (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) * X₀ ω j * X₀ ω k ∂P) * v k)) =
        ∫ ω, ∑ k : Fin p, v j * (Real.sigmoid (X₀ ω ⬝ᵥ α_star) *
          (1 - Real.sigmoid (X₀ ω ⬝ᵥ α_star)) * X₀ ω j * X₀ ω k * v k) ∂P := fun j ↦ by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((integrable_fisher_entry hX α_star j k).mul_const (v k)).const_mul (v j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← integral_mul_const, ← integral_const_mul]
  simp_rw [hrow]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    ((integrable_fisher_entry hX α_star j k).mul_const (v k)).const_mul (v j)]
  congr 1; ext ω; rw [show X₀ ω ⬝ᵥ v = ∑ j : Fin p, X₀ ω j * v j from rfl, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `propensityFisherMatrix P X₀ α_star` under $L^2(P)$ covariates. -/
theorem propensityFisherMatrix_posSemidef {P : Measure Ω} {X₀ : Ω → Fin p → ℝ}
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X₀ ω j) 2 P) (α_star : Fin p → ℝ) :
    (propensityFisherMatrix P X₀ α_star).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact propensityFisherMatrix_isSymm P X₀ α_star
  · rw [star_trivial, dotProduct_propensityFisherMatrix_mulVec hX α_star v]
    exact integral_nonneg fun _ ↦ mul_nonneg (sigmoid_mul_one_sub_mem_Ioc _).1.le (sq_nonneg _)

/-- Positive definiteness of `propensityFisherMatrix` passes to `propensityFisherBlock11`. -/
theorem propensityFisherBlock11_posDef_of_posDef (hp₀ : p₀ ≤ p) {P : Measure Ω}
    {X₀ : Ω → Fin p → ℝ} {α_star : Fin p → ℝ} (hF : (propensityFisherMatrix P X₀ α_star).PosDef) :
    (propensityFisherBlock11 hp₀ P X₀ α_star).PosDef := hF.submatrix (prefixFinEmb hp₀).injective

/-- Fisher information matrix of the parsimonious propensity model on `{0, ..., p₀ - 1}`. -/
noncomputable def parsimoniousFisherMatrix (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_A : Fin p₀ → ℝ) : Matrix (Fin p₀) (Fin p₀) ℝ :=
  fun j k ↦ ∫ ω, Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l) *
    (1 - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) *
    X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ * X₀ ω ⟨k.1, k.2.trans_le hp₀⟩ ∂P

theorem parsimoniousFisherMatrix_def (hp₀ : p₀ ≤ p) (P : Measure Ω) (X₀ : Ω → Fin p → ℝ)
    (α_A : Fin p₀ → ℝ) : parsimoniousFisherMatrix hp₀ P X₀ α_A = fun j k ↦ ∫ ω,
      Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l) *
        (1 - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) *
        X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ * X₀ ω ⟨k.1, k.2.trans_le hp₀⟩ ∂P := rfl

@[simp, grind =]
theorem parsimoniousFisherMatrix_apply (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (X₀ : Ω → Fin p → ℝ) (α_A : Fin p₀ → ℝ) (j k : Fin p₀) :
    parsimoniousFisherMatrix hp₀ P X₀ α_A j k =
      ∫ ω, Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l) *
        (1 - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) *
        X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ * X₀ ω ⟨k.1, k.2.trans_le hp₀⟩ ∂P := rfl

/-- Second-moment outer-product matrix of the parsimonious logistic score vector. -/
noncomputable def parsimoniousScoreCovMatrix (hp₀ : p₀ ≤ p) (P : Measure Ω) (A₀ : Ω → ℝ)
    (X₀ : Ω → Fin p → ℝ) (α_A : Fin p₀ → ℝ) : Matrix (Fin p₀) (Fin p₀) ℝ :=
  fun j k ↦ ∫ ω, (A₀ ω - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) ^ 2 *
    X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ * X₀ ω ⟨k.1, k.2.trans_le hp₀⟩ ∂P

theorem parsimoniousScoreCovMatrix_def (hp₀ : p₀ ≤ p) (P : Measure Ω) (A₀ : Ω → ℝ)
    (X₀ : Ω → Fin p → ℝ) (α_A : Fin p₀ → ℝ) : parsimoniousScoreCovMatrix hp₀ P A₀ X₀ α_A =
      fun j k ↦ ∫ ω,
        (A₀ ω - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) ^ 2 *
          X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ * X₀ ω ⟨k.1, k.2.trans_le hp₀⟩ ∂P := rfl

@[simp, grind =]
theorem parsimoniousScoreCovMatrix_apply (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (A₀ : Ω → ℝ) (X₀ : Ω → Fin p → ℝ) (α_A : Fin p₀ → ℝ) (j k : Fin p₀) :
    parsimoniousScoreCovMatrix hp₀ P A₀ X₀ α_A j k =
      ∫ ω, (A₀ ω - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) ^ 2 *
        X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ * X₀ ω ⟨k.1, k.2.trans_le hp₀⟩ ∂P := rfl

/-- When all inactive coordinates of `α_star` vanish, `parsimoniousFisherMatrix` equals
`propensityFisherBlock11`. -/
theorem parsimoniousFisherMatrix_eq_propensityFisherBlock11 (hp₀ : p₀ ≤ p) (P : Measure Ω)
    (X₀ : Ω → Fin p → ℝ) {α_star : Fin p → ℝ} (hzero : ∀ j : Fin p, p₀ ≤ j.1 → α_star j = 0) :
    parsimoniousFisherMatrix hp₀ P X₀ (fun j ↦ α_star ⟨j.1, j.2.trans_le hp₀⟩) =
      propensityFisherBlock11 hp₀ P X₀ α_star := by
  ext j k; simp only [parsimoniousFisherMatrix_apply, propensityFisherBlock11_apply,
    propensityFisherMatrix_apply]; congr 1; ext ω
  have hdot : (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star ⟨l.1, l.2.trans_le hp₀⟩) =
      X₀ ω ⬝ᵥ α_star := by
    have hsum : (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star ⟨l.1, l.2.trans_le hp₀⟩) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin p ↦ l.1 < p₀), X₀ ω l * α_star l := by
      rw [← map_prefixFinEmb_eq_filter hp₀, Finset.sum_map]; rfl
    rw [hsum, dotProduct,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p)) (fun l ↦ l.1 < p₀)]
    have htail : (∑ l ∈ Finset.univ.filter (fun l : Fin p ↦ ¬ l.1 < p₀), X₀ ω l * α_star l) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [hzero l (not_lt.mp (Finset.mem_filter.mp hl).2)]; simp
    rw [htail, add_zero]
  rw [hdot]

/-- **Binary residual-square algebraic identity**:
for $a \in \{0, 1\}$ and $q \in \mathbb{R}$, $(a - q)^2 = q(1 - q) + (a - q)(1 - 2q)$. -/
theorem binary_residual_sq_eq {a : ℝ} (ha : a = 0 ∨ a = 1) (q : ℝ) :
    (a - q) ^ 2 = q * (1 - q) + (a - q) * (1 - 2 * q) := by rcases ha with rfl | rfl <;> ring

@[instance_reducible]
private def activeSigma {Ω : Type*} (hp₀ : p₀ ≤ p) (X₀ : Ω → Fin p → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (j : Fin p₀) ↦ X₀ ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance

private lemma stronglyMeasurable_activeCoord {Ω : Type*} (hp₀ : p₀ ≤ p) (X₀ : Ω → Fin p → ℝ)
    (j : Fin p₀) : StronglyMeasurable[activeSigma hp₀ X₀] (fun ω ↦ X₀ ω ⟨j.1, j.2.trans_le hp₀⟩) :=
  ((measurable_pi_apply j).comp
    (comap_measurable (fun ω (l : Fin p₀) ↦ X₀ ω ⟨l.1, l.2.trans_le hp₀⟩))).stronglyMeasurable

private lemma condExp_activeSigma_props (hp₀ : p₀ ≤ p) {P : Measure Ω} (hP : P ≠ 0)
    {A₀ : Ω → ℝ} (hA : ∀ᵐ ω ∂P, A₀ ω = 0 ∨ A₀ ω = 1) {X₀ : Ω → Fin p → ℝ} {α_A : Fin p₀ → ℝ}
    (hce : P[A₀ | activeSigma hp₀ X₀] =ᵐ[P]
      fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) :
    ∃ hm : activeSigma hp₀ X₀ ≤ mΩ, SigmaFinite (P.trim hm) ∧ Integrable A₀ P ∧ MemLp A₀ 2 P ∧
      MemLp (fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) 2 P := by
  have hne : (ae P).NeBot := ae_neBot.mpr hP
  obtain ⟨ω₀, hω₀⟩ := hce.exists
  have hce_ne : P[A₀ | activeSigma hp₀ X₀] ≠ 0 := fun h0 ↦ by
    have hpos := Real.sigmoid_pos (∑ l : Fin p₀, X₀ ω₀ ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)
    dsimp only at hω₀; rw [← hω₀, h0, Pi.zero_apply] at hpos; exact lt_irrefl 0 hpos
  have hm : activeSigma hp₀ X₀ ≤ mΩ := by by_contra h; exact hce_ne (condExp_of_not_le h)
  have hσ : SigmaFinite (P.trim hm) := by
    by_contra h; exact hce_ne (condExp_of_not_sigmaFinite hm h)
  have hA_int : Integrable A₀ P := by by_contra h; exact hce_ne (condExp_of_not_integrable h)
  have hq_int : Integrable
      (fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) P :=
    integrable_condExp.congr hce
  have hA_sq : Integrable (fun ω ↦ A₀ ω ^ 2) P := hA_int.congr (by
    filter_upwards [hA] with ω hω; exact hω.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]))
  have hq_sq : Integrable
      (fun ω ↦ (Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) ^ 2) P :=
    hq_int.mono' (hq_int.aestronglyMeasurable.pow 2) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_right (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _))
  exact ⟨hm, hσ, hA_int, (memLp_two_iff_integrable_sq hA_int.aestronglyMeasurable).mpr hA_sq,
    (memLp_two_iff_integrable_sq hq_int.aestronglyMeasurable).mpr hq_sq⟩

private lemma integral_sub_sigmoid_mul_eq_zero (hp₀ : p₀ ≤ p) {P : Measure Ω} (hP : P ≠ 0)
    {A₀ : Ω → ℝ} (hA : ∀ᵐ ω ∂P, A₀ ω = 0 ∨ A₀ ω = 1) {X₀ : Ω → Fin p → ℝ} {α_A : Fin p₀ → ℝ}
    {g : Ω → ℝ} (hce : P[A₀ | activeSigma hp₀ X₀] =ᵐ[P]
      fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l))
    (hg_sm : StronglyMeasurable[activeSigma hp₀ X₀] g)
    (hAg_int : Integrable (fun ω ↦ A₀ ω * g ω) P)
    (hqg_int : Integrable (fun ω ↦
      Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l) * g ω) P) :
    ∫ ω, (A₀ ω - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) * g ω ∂P =
      0 := by
  obtain ⟨hm, hσ, hA_int, _, _⟩ := condExp_activeSigma_props hp₀ hP hA hce
  let q : Ω → ℝ := fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)
  have hpull : P[A₀ * g | activeSigma hp₀ X₀] =ᵐ[P] q * g := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right hg_sm hAg_int hA_int, hce]
      with ω h₁ h₂
    change P[A₀ * g | activeSigma hp₀ X₀] ω = P[A₀ | activeSigma hp₀ X₀] ω * g ω at h₁
    rw [h₁, h₂]; rfl
  have heq_int : ∫ ω, A₀ ω * g ω ∂P = ∫ ω, q ω * g ω ∂P := by
    rw [← integral_condExp hm]; exact integral_congr_ae hpull
  have hsub : (fun ω ↦ (A₀ ω - q ω) * g ω) = fun ω ↦ A₀ ω * g ω - q ω * g ω := by ext ω; ring
  change ∫ ω, (A₀ ω - q ω) * g ω ∂P = 0
  rw [hsub, integral_sub hAg_int hqg_int, heq_int, sub_self]

/-- **Zero mean of the parsimonious logistic score**:
when $A_0 \in \{0, 1\}$ $P$-a.e., $X_{0j} \in L^2(P)$, and
$P[A_0 \mid X_{0,\mathcal{A}}] = \sigma(X_{0,\mathcal{A}}^{\mathsf{T}} \alpha_{\mathcal{A}})$
$P$-a.e., every active score coordinate has integral zero. -/
theorem integral_parsimoniousScore_eq_zero (hp₀ : p₀ ≤ p) {P : Measure Ω} {A₀ : Ω → ℝ}
    {X₀ : Ω → Fin p → ℝ} {α_A : Fin p₀ → ℝ} (hA : ∀ᵐ ω ∂P, A₀ ω = 0 ∨ A₀ ω = 1)
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X₀ ω j) 2 P)
    (hce : P[A₀ | MeasurableSpace.comap
        (fun ω (j : Fin p₀) ↦ X₀ ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance] =ᵐ[P]
      fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) (j : Fin p₀) :
    ∫ ω, (A₀ ω - Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) *
      X₀ ω ⟨j.1, j.2.trans_le hp₀⟩ ∂P = 0 := by
  by_cases hP : P = 0
  · subst hP; simp
  · obtain ⟨_, _, _, hA_L2, hq_L2⟩ := condExp_activeSigma_props hp₀ hP hA hce
    exact integral_sub_sigmoid_mul_eq_zero hp₀ hP hA hce (stronglyMeasurable_activeCoord hp₀ X₀ j)
      (hA_L2.integrable_mul (hX ⟨j.1, j.2.trans_le hp₀⟩))
      (hq_L2.integrable_mul (hX ⟨j.1, j.2.trans_le hp₀⟩))

/-- **Parsimonious binary Bartlett identity**:
under $A_0 \in \{0, 1\}$ $P$-a.e., $X_{0j} \in L^2(P)$, and
$P[A_0 \mid X_{0,\mathcal{A}}] = \sigma(X_{0,\mathcal{A}}^{\mathsf{T}} \alpha_{\mathcal{A}})$
$P$-a.e., `parsimoniousScoreCovMatrix hp₀ P A₀ X₀ α_A = parsimoniousFisherMatrix hp₀ P X₀ α_A`. -/
theorem parsimoniousScoreCovMatrix_eq_parsimoniousFisherMatrix (hp₀ : p₀ ≤ p) {P : Measure Ω}
    {A₀ : Ω → ℝ} {X₀ : Ω → Fin p → ℝ} {α_A : Fin p₀ → ℝ} (hA : ∀ᵐ ω ∂P, A₀ ω = 0 ∨ A₀ ω = 1)
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X₀ ω j) 2 P)
    (hce : P[A₀ | MeasurableSpace.comap
        (fun ω (j : Fin p₀) ↦ X₀ ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance] =ᵐ[P]
      fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)) :
    parsimoniousScoreCovMatrix hp₀ P A₀ X₀ α_A = parsimoniousFisherMatrix hp₀ P X₀ α_A := by
  ext j k; simp only [parsimoniousScoreCovMatrix_apply, parsimoniousFisherMatrix_apply]
  by_cases hP : P = 0
  · subst hP; simp
  · let q : Ω → ℝ := fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X₀ ω ⟨l.1, l.2.trans_le hp₀⟩ * α_A l)
    let j' : Fin p := ⟨j.1, j.2.trans_le hp₀⟩
    let k' : Fin p := ⟨k.1, k.2.trans_le hp₀⟩
    let g : Ω → ℝ := fun ω ↦ (1 - 2 * q ω) * X₀ ω j' * X₀ ω k'
    obtain ⟨_, _, _, hA_L2, hq_L2⟩ := condExp_activeSigma_props hp₀ hP hA hce
    have hq_sm : StronglyMeasurable[activeSigma hp₀ X₀] q :=
      continuous_sigmoid.comp_stronglyMeasurable
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
          (stronglyMeasurable_activeCoord hp₀ X₀ l).mul_const (α_A l))
    have hg_sm : StronglyMeasurable[activeSigma hp₀ X₀] g :=
      ((stronglyMeasurable_const.sub (hq_sm.const_mul 2)).mul
        (stronglyMeasurable_activeCoord hp₀ X₀ j)).mul (stronglyMeasurable_activeCoord hp₀ X₀ k)
    have h12q_bd : ∀ ω, |1 - 2 * q ω| ≤ 1 := fun ω ↦ by
      have hs0 : 0 ≤ q ω := Real.sigmoid_nonneg _
      have hs1 : q ω ≤ 1 := Real.sigmoid_le_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hAg_int : Integrable (fun ω ↦ A₀ ω * g ω) P :=
      (integrable_bdd_mul_covar hX (w := fun ω ↦ A₀ ω * (1 - 2 * q ω)) (C := 1)
        (hA_L2.aestronglyMeasurable.mul
          (aestronglyMeasurable_const.sub (hq_L2.aestronglyMeasurable.const_mul 2)))
        (by filter_upwards [hA] with ω hω
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have hA1 : |A₀ ω| ≤ 1 := hω.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])
            nlinarith [h12q_bd ω, abs_nonneg (1 - 2 * q ω)]) j' k').congr
        (Eventually.of_forall fun _ ↦ by simp [g]; ring)
    have hqg_int : Integrable (fun ω ↦ q ω * g ω) P :=
      (integrable_bdd_mul_covar hX (w := fun ω ↦ q ω * (1 - 2 * q ω)) (C := 1)
        (hq_L2.aestronglyMeasurable.mul
          (aestronglyMeasurable_const.sub (hq_L2.aestronglyMeasurable.const_mul 2)))
        (Eventually.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hs0 : 0 ≤ q ω := Real.sigmoid_nonneg _
          have hs1 : q ω ≤ 1 := Real.sigmoid_le_one _
          have hq1 : |q ω| ≤ 1 := abs_le.mpr ⟨by linarith, hs1⟩
          nlinarith [h12q_bd ω, abs_nonneg (1 - 2 * q ω)]) j' k').congr
        (Eventually.of_forall fun _ ↦ by simp [g]; ring)
    have hfish_int : Integrable (fun ω ↦ q ω * (1 - q ω) * X₀ ω j' * X₀ ω k') P :=
      integrable_bdd_mul_covar hX (w := fun ω ↦ q ω * (1 - q ω)) (C := 1 / 4)
        (hq_L2.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub hq_L2.aestronglyMeasurable))
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (sigmoid_mul_one_sub_mem_Ioc _).1]
          exact (sigmoid_mul_one_sub_mem_Ioc _).2) j' k'
    have hrem_int : Integrable (fun ω ↦ (A₀ ω - q ω) * g ω) P :=
      (hAg_int.sub hqg_int).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have hrem_zero := integral_sub_sigmoid_mul_eq_zero hp₀ hP hA hce hg_sm hAg_int hqg_int
    have hae_decomp : (fun ω ↦ (A₀ ω - q ω) ^ 2 * X₀ ω j' * X₀ ω k') =ᵐ[P]
        fun ω ↦ q ω * (1 - q ω) * X₀ ω j' * X₀ ω k' + (A₀ ω - q ω) * g ω := by
      filter_upwards [hA] with ω hω; rw [binary_residual_sq_eq hω (q ω)]; simp only [g]; ring
    change ∫ ω, (A₀ ω - q ω) ^ 2 * X₀ ω j' * X₀ ω k' ∂P =
      ∫ ω, q ω * (1 - q ω) * X₀ ω j' * X₀ ω k' ∂P
    rw [integral_congr_ae hae_decomp, integral_add hfish_int hrem_int, hrem_zero, add_zero]

end FisherInformationAndBartlett

end Papers.arxiv_2310_00250
