module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.DualityAndProperties

import Mathlib.Tactic.Linter.Style

/-!
# Primal-Dual Ascent-Descent Recursion and Telescoping Stationarity Bounds

Deterministic primal-dual projection recursion and telescoping stationarity analysis from Section
3.3, Appendix D (Eq. (32)), and Appendix G of `arXiv:2305.17568v1`: projected primal/dual
update steps and product-set
splitting, regularized dual sub-problems, one-step primal and dual stationarity bounds, consecutive
ascent-descent recursion, and finite-horizon average/best-iterate stationarity bounds.
-/

public section
noncomputable section
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_17568

private theorem neg_smul_sub_eq_neg_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η : ℝ} (hη : η ≠ 0) (g p : E) : -(η • g) - p = (-η) • (g + (1 / η) • p) := by
  rw [smul_add, neg_smul, neg_smul, smul_smul, mul_one_div_cancel hη, one_smul]
  abel

private theorem quad_diff_eq_inner_add_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η : ℝ} (hη : η ≠ 0) (μ μ' : E) :
    (1 / (2 * η)) * ‖μ'‖ ^ 2 - (1 / (2 * η)) * ‖μ‖ ^ 2 =
      ⟪(1 / η) • μ, μ' - μ⟫_ℝ + (1 / (2 * η)) * ‖μ' - μ‖ ^ 2 := by
  rw [real_inner_smul_left, inner_sub_right, norm_sub_sq_real, real_inner_comm μ μ',
    real_inner_self_eq_norm_sq μ]
  field_simp [hη]; ring

private theorem neg_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (x y : E) :
    -⟪x, y⟫_ℝ ≤ α * ‖x‖ ^ 2 + (1 / (4 * α)) * ‖y‖ ^ 2 := by
  have hcs : -⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := by linarith [neg_le_of_abs_le (abs_real_inner_le_norm x y)]
  have hq : 0 ≤ (2 * α * ‖x‖ - ‖y‖) ^ 2 / (4 * α) := div_nonneg (sq_nonneg _) (by positivity)
  have heq : (2 * α * ‖x‖ - ‖y‖) ^ 2 / (4 * α) =
      α * ‖x‖ ^ 2 + (1 / (4 * α)) * ‖y‖ ^ 2 - ‖x‖ * ‖y‖ := by field_simp [hα.ne']; ring
  linarith

private theorem inner_split_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) : ⟪x, z⟫_ℝ = ⟪y, z⟫_ℝ + ⟪x - y, z⟫_ℝ := by
  rw [← inner_add_left]; congr 1; abel

private theorem norm_le_add_sqrt_of_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} {M ε : ℝ} (hε : ‖x - y‖ ^ 2 ≤ ε) (hM : ‖y‖ ≤ M) : ‖x‖ ≤ M + Real.sqrt ε := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
  linarith [Real.le_sqrt_of_sq_le hε]

section UpdateSteps

/-- Coordinatewise metric projection splitting on `GlobalParam Θ`:
when `ThetaSet = Optimization.productSet ThetaSets` with nonempty closed convex factors, global
projection restricts coordinatewise to each local projection. -/
theorem metricProj_globalParam_productSet_apply {n : ℕ} {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] {ThetaSets : ∀ i : Fin n, Set (Θ i)}
    (hne : ∀ i, (ThetaSets i).Nonempty) (hclosed : ∀ i, IsClosed (ThetaSets i))
    (hconv : ∀ i, Convex ℝ (ThetaSets i)) (z : GlobalParam Θ) (i : Fin n) :
    Optimization.metricProj (Optimization.productSet ThetaSets) z i =
      Optimization.metricProj (ThetaSets i) (z i) :=
  Optimization.metricProj_productSet hne hclosed hconv z i

/-- One projected dual update step:
$\mu^{t+1} = \mathcal{P}_{\mathcal{U}}(-\eta_\mu g_\mu)$. -/
def dualUpdateStep {n : ℕ} (μBar η_μ : ℝ) (g_μ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (dualBox n μBar) (-(η_μ • g_μ))

/-- Definitional unfolding of `dualUpdateStep`. -/
theorem dualUpdateStep_def {n : ℕ} (μBar η_μ : ℝ) (g_μ : EuclideanSpace ℝ (Fin n)) :
    dualUpdateStep μBar η_μ g_μ = Optimization.metricProj (dualBox n μBar) (-(η_μ • g_μ)) :=
  (rfl)

/-- For `0 ≤ μBar`, `dualUpdateStep μBar η_μ g_μ` lies in `dualBox n μBar`. -/
theorem dualUpdateStep_mem {n : ℕ} {μBar : ℝ} (hμBar : 0 ≤ μBar) (η_μ : ℝ)
    (g_μ : EuclideanSpace ℝ (Fin n)) : dualUpdateStep μBar η_μ g_μ ∈ dualBox n μBar :=
  Optimization.metricProj_mem (nonempty_dualBox hμBar) (isClosed_dualBox n μBar)
    (convex_dualBox n μBar) _

/-- One projected primal gradient ascent step:
$\theta^{t+1} = \mathcal{P}_{\Theta}(\theta^t + \eta_\theta g_\theta)$. -/
def primalUpdateStep {n : ℕ} {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)]
    (ThetaSet : Set (GlobalParam Θ)) (η_θ : ℝ) (θ g_θ : GlobalParam Θ) : GlobalParam Θ :=
  Optimization.metricProj ThetaSet (θ + η_θ • g_θ)

/-- Definitional unfolding of `primalUpdateStep`. -/
theorem primalUpdateStep_def {n : ℕ} {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)]
    (ThetaSet : Set (GlobalParam Θ)) (η_θ : ℝ) (θ g_θ : GlobalParam Θ) :
    primalUpdateStep ThetaSet η_θ θ g_θ = Optimization.metricProj ThetaSet (θ + η_θ • g_θ) :=
  (rfl)

/-- For nonempty closed convex `ThetaSet`, `primalUpdateStep` lies in `ThetaSet`. -/
theorem primalUpdateStep_mem {n : ℕ} {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] {ThetaSet : Set (GlobalParam Θ)} (hne : ThetaSet.Nonempty)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (η_θ : ℝ)
    (θ g_θ : GlobalParam Θ) : primalUpdateStep ThetaSet η_θ θ g_θ ∈ ThetaSet :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- Coordinatewise splitting of `primalUpdateStep` on a product parameter domain
Eq. (32) (Algorithm 1, `app/appendix2.tex:33`). -/
theorem primalUpdateStep_productSet_apply {n : ℕ} {Θ : Fin n → Type*}
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)] {ThetaSets : ∀ i : Fin n, Set (Θ i)}
    (hne : ∀ i, (ThetaSets i).Nonempty) (hclosed : ∀ i, IsClosed (ThetaSets i))
    (hconv : ∀ i, Convex ℝ (ThetaSets i)) (η_θ : ℝ) (θ g_θ : GlobalParam Θ) (i : Fin n) :
    primalUpdateStep (Optimization.productSet ThetaSets) η_θ θ g_θ i =
      Optimization.metricProj (ThetaSets i) (θ i + η_θ • g_θ i) := by
  rw [primalUpdateStep_def, metricProj_globalParam_productSet_apply hne hclosed hconv]; rfl

end UpdateSteps

section RegularizedDualSubproblem

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Exact regularized dual objective:
$\mathcal{L}^t(\mu) \coloneqq \mathcal{L}(\theta^t, \mu) + \frac{1}{2\eta_\mu}\|\mu\|_2^2$. -/
def regLagrangianDual (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (η_μ : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  prob.lagrangian mdp (evalParamPolicy π θ) μ.ofLp + (1 / (2 * η_μ)) * ‖μ‖ ^ 2

/-- Definitional unfolding of `regLagrangianDual`. -/
theorem regLagrangianDual_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (η_μ : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    regLagrangianDual mdp prob π θ η_μ μ =
      prob.lagrangian mdp (evalParamPolicy π θ) μ.ofLp + (1 / (2 * η_μ)) * ‖μ‖ ^ 2 := by rfl

/-- Surrogate regularized dual objective:
$\widetilde{\mathcal{L}}^t(\mu) \coloneqq \langle g_\mu, \mu \rangle +
\frac{1}{2\eta_\mu}\|\mu\|_2^2$. -/
def regSurrogateDual {n : ℕ} (g_μ : EuclideanSpace ℝ (Fin n)) (η_μ : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪g_μ, μ⟫_ℝ + (1 / (2 * η_μ)) * ‖μ‖ ^ 2

/-- Definitional unfolding of `regSurrogateDual`. -/
theorem regSurrogateDual_def {n : ℕ} (g_μ : EuclideanSpace ℝ (Fin n)) (η_μ : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    regSurrogateDual g_μ η_μ μ = ⟪g_μ, μ⟫_ℝ + (1 / (2 * η_μ)) * ‖μ‖ ^ 2 := (rfl)

private theorem regSurrogateDual_sub_eq {n : ℕ} (g_μ : EuclideanSpace ℝ (Fin n)) {η_μ : ℝ}
    (hη : η_μ ≠ 0) (μ μ' : EuclideanSpace ℝ (Fin n)) :
    regSurrogateDual g_μ η_μ μ' - regSurrogateDual g_μ η_μ μ =
      ⟪g_μ + (1 / η_μ) • μ, μ' - μ⟫_ℝ + (1 / (2 * η_μ)) * ‖μ' - μ‖ ^ 2 := by
  have hq := quad_diff_eq_inner_add_sq hη μ μ'
  rw [regSurrogateDual_def, regSurrogateDual_def, inner_add_left, inner_sub_right]; linarith

/-- The projected dual update `dualUpdateStep μBar η_μ g_μ` minimizes `regSurrogateDual g_μ η_μ`
over `dualBox n μBar` whenever `0 < η_μ` and `0 ≤ μBar`. -/
theorem metricProj_neg_smul_isMinOn {n : ℕ} {μBar η_μ : ℝ} (hμBar : 0 ≤ μBar) (hη : 0 < η_μ)
    (g_μ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (regSurrogateDual g_μ η_μ) (dualBox n μBar) (dualUpdateStep μBar η_μ g_μ) := by
  intro μ hμ
  let p := dualUpdateStep μBar η_μ g_μ
  have hvi : ⟪-(η_μ • g_μ) - p, μ - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero (nonempty_dualBox hμBar) (isClosed_dualBox n μBar)
      (convex_dualBox n μBar) (-(η_μ • g_μ)) hμ
  rw [neg_smul_sub_eq_neg_smul hη.ne' g_μ p, real_inner_smul_left] at hvi
  have hinner : 0 ≤ ⟪g_μ + (1 / η_μ) • p, μ - p⟫_ℝ := by nlinarith
  have hdiff := regSurrogateDual_sub_eq g_μ hη.ne' p μ
  have hquad : 0 ≤ (1 / (2 * η_μ)) * ‖μ - p‖ ^ 2 := by positivity
  exact le_of_sub_nonneg (by linarith)

private theorem gradient_lagrangianParam_dual_eq (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ₁ =
      gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ₂ := by
  rw [(hasGradientAt_lagrangianParam_dual mdp prob π θ μ₁).gradient,
    (hasGradientAt_lagrangianParam_dual mdp prob π θ μ₂).gradient]

/-- Exact $1 / \eta_\mu$-strong-convexity quadratic identity for `regLagrangianDual`. -/
theorem regLagrangianDual_sub_eq (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) {η_μ : ℝ} (hη : η_μ ≠ 0)
    (μ μ' : EuclideanSpace ℝ (Fin n)) :
    regLagrangianDual mdp prob π θ η_μ μ' - regLagrangianDual mdp prob π θ η_μ μ =
      ⟪gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
            prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ + (1 / η_μ) • μ,
        μ' - μ⟫_ℝ + (1 / (2 * η_μ)) * ‖μ' - μ‖ ^ 2 := by
  rw [(hasGradientAt_lagrangianParam_dual mdp prob π θ μ).gradient]
  have hlin : prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp -
      prob.lagrangian mdp (evalParamPolicy π θ) μ.ofLp =
      ⟪WithLp.toLp 2 (fun i ↦ (1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i),
        μ' - μ⟫_ℝ := by
    rw [SafeMARLProblem.lagrangian_def, SafeMARLProblem.lagrangian_def, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have hsum :
        (1 / (n : ℝ)) * ∑ i : Fin n, μ'.ofLp i * prob.constraintValue mdp (evalParamPolicy π θ) i -
          (1 / (n : ℝ)) * ∑ i : Fin n, μ.ofLp i * prob.constraintValue mdp (evalParamPolicy π θ) i =
        ∑ i : Fin n, (μ' i - μ i) *
          ((1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (1 / (n : ℝ)) * (μ' i * _ - μ i * _) = _; ring
    linarith
  have hq := quad_diff_eq_inner_add_sq hη μ μ'
  rw [regLagrangianDual_def, regLagrangianDual_def, inner_add_left]; linarith

end RegularizedDualSubproblem

section PrimalOneStepBound

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- One-step projection bound for the primal gradient surrogate:
for `θ, θ'' ∈ ThetaSet` with `‖θ'' - θ‖ ≤ 1`,
`⟪g_θ, θ'' - θ⟫_ℝ ≤ (1 / η_θ + ‖g_θ‖) * ‖primalUpdateStep ThetaSet η_θ θ g_θ - θ‖`. -/
theorem primalStationarity_surrogate_le {ThetaSet : Set (GlobalParam Θ)}
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) {η_θ : ℝ} (hη : 0 < η_θ)
    {θ θ'' : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (hθ'' : θ'' ∈ ThetaSet)
    (hnorm : ‖θ'' - θ‖ ≤ 1) (g_θ : GlobalParam Θ) :
    ⟪g_θ, θ'' - θ⟫_ℝ ≤ (1 / η_θ + ‖g_θ‖) * ‖primalUpdateStep ThetaSet η_θ θ g_θ - θ‖ := by
  let θ' := primalUpdateStep ThetaSet η_θ θ g_θ
  have hvi : ⟪(θ + η_θ • g_θ) - θ', θ'' - θ'⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero ⟨θ, hθ⟩ hclosed hconv (θ + η_θ • g_θ) hθ''
  rw [show (θ + η_θ • g_θ) - θ' = η_θ • g_θ - (θ' - θ) by abel,
    inner_sub_left, real_inner_smul_left] at hvi
  have hstep1 : ⟪g_θ, θ'' - θ'⟫_ℝ ≤ (1 / η_θ) * ⟪θ' - θ, θ'' - θ'⟫_ℝ :=
    ((div_le_div_of_nonneg_right (by linarith : η_θ * ⟪g_θ, θ'' - θ'⟫_ℝ ≤ ⟪θ' - θ, θ'' - θ'⟫_ℝ)
      hη.le).trans_eq (by ring)).trans_eq' (by field_simp [hη.ne'])
  have h2 : ⟪θ' - θ, θ'' - θ'⟫_ℝ = ⟪θ' - θ, θ'' - θ⟫_ℝ - ‖θ' - θ‖ ^ 2 := by
    rw [show θ'' - θ' = (θ'' - θ) - (θ' - θ) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [h2, mul_sub] at hstep1
  have h1 : ⟪g_θ, θ'' - θ⟫_ℝ = ⟪g_θ, θ'' - θ'⟫_ℝ + ⟪g_θ, θ' - θ⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hmul : (1 / η_θ) * ⟪θ' - θ, θ'' - θ⟫_ℝ ≤ (1 / η_θ) * ‖θ' - θ‖ := mul_le_mul_of_nonneg_left
    ((real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)) (by positivity)
  have hcs2 : ⟪g_θ, θ' - θ⟫_ℝ ≤ ‖g_θ‖ * ‖θ' - θ‖ := real_inner_le_norm _ _
  have hsq : 0 ≤ (1 / η_θ) * ‖θ' - θ‖ ^ 2 := by positivity
  exact (by linarith : ⟪g_θ, θ'' - θ⟫_ℝ ≤ (1 / η_θ) * ‖θ' - θ‖ + ‖g_θ‖ * ‖θ' - θ‖).trans_eq
    (by ring)

/-- Squared primal stationarity metric bound from one projected primal ascent step. -/
theorem primalStationarityMetric_sq_le_of_step (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    {η_θ ε_θ : ℝ} (hη : 0 < η_θ) {θ g_θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    {μ' : EuclideanSpace ℝ (Fin n)}
    (hε : ‖g_θ - gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ‖ ^ 2 ≤
      ε_θ) :
    (primalStationarityMetric mdp prob π ThetaSet θ μ'.ofLp) ^ 2 ≤
      2 * (1 / η_θ + ‖g_θ‖) ^ 2 * ‖primalUpdateStep ThetaSet η_θ θ g_θ - θ‖ ^ 2 + 2 * ε_θ := by
  let g_exact := gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ
  let θ' := primalUpdateStep ThetaSet η_θ θ g_θ
  have hNe : ({ v : ℝ | ∃ θ'' ∈ ThetaSet, ‖θ'' - θ‖ ≤ 1 ∧ v = ⟪g_exact, θ'' - θ⟫_ℝ }).Nonempty :=
    ⟨0, θ, hθ, by simp, by simp⟩
  have hle : primalStationarityMetric mdp prob π ThetaSet θ μ'.ofLp ≤
      (1 / η_θ + ‖g_θ‖) * ‖θ' - θ‖ + ‖g_exact - g_θ‖ := by
    rw [primalStationarityMetric_def]
    refine csSup_le hNe ?_
    rintro _ ⟨θ'', hθ'', hnorm, rfl⟩
    have hsplit := inner_split_sub g_exact g_θ (θ'' - θ)
    have hsur := primalStationarity_surrogate_le hclosed hconv hη hθ hθ'' hnorm g_θ
    have herr : ⟪g_exact - g_θ, θ'' - θ⟫_ℝ ≤ ‖g_exact - g_θ‖ :=
      (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)
    linarith
  have hsq := pow_le_pow_left₀ (primalStationarityMetric_nonneg mdp prob π hθ μ'.ofLp) hle 2
  have hnorm_rev : ‖g_exact - g_θ‖ ^ 2 ≤ ε_θ := by rwa [norm_sub_rev]
  nlinarith [sq_nonneg ((1 / η_θ + ‖g_θ‖) * ‖θ' - θ‖ - ‖g_exact - g_θ‖)]

/-- Corollary of `primalStationarityMetric_sq_le_of_step` when `‖g_θ‖ ≤ G_θ`. -/
theorem primalStationarityMetric_sq_le_of_norm_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    {η_θ ε_θ G_θ : ℝ} (hη : 0 < η_θ) {θ g_θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    {μ' : EuclideanSpace ℝ (Fin n)}
    (hε : ‖g_θ - gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ‖ ^ 2 ≤
      ε_θ)
    (hG : ‖g_θ‖ ≤ G_θ) :
    (primalStationarityMetric mdp prob π ThetaSet θ μ'.ofLp) ^ 2 ≤
      2 * (1 / η_θ + G_θ) ^ 2 * ‖primalUpdateStep ThetaSet η_θ θ g_θ - θ‖ ^ 2 + 2 * ε_θ := by
  have hbase := primalStationarityMetric_sq_le_of_step mdp prob π hclosed hconv hη hθ hε
  have hsq : (1 / η_θ + ‖g_θ‖) ^ 2 ≤ (1 / η_θ + G_θ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [sq_nonneg ‖primalUpdateStep ThetaSet η_θ θ g_θ - θ‖]

/-- Triangle-inequality specialization of `primalStationarityMetric_sq_le_of_norm_le` with
`G_θ = M_θ + Real.sqrt ε_θ` when `‖∇_θ L(θ, μ')‖ ≤ M_θ`. -/
theorem primalStationarityMetric_sq_le_of_grad_bound (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    {η_θ ε_θ M_θ : ℝ} (hη : 0 < η_θ) {θ g_θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    {μ' : EuclideanSpace ℝ (Fin n)}
    (hε : ‖g_θ - gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ‖ ^ 2 ≤
      ε_θ)
    (hMθ : ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ‖ ≤ M_θ) :
    (primalStationarityMetric mdp prob π ThetaSet θ μ'.ofLp) ^ 2 ≤
      2 * (1 / η_θ + (M_θ + Real.sqrt ε_θ)) ^ 2 *
        ‖primalUpdateStep ThetaSet η_θ θ g_θ - θ‖ ^ 2 + 2 * ε_θ :=
  primalStationarityMetric_sq_le_of_norm_le mdp prob π hclosed hconv hη hθ hε
    (norm_le_add_sqrt_of_sq_le hε hMθ)

end PrimalOneStepBound

section ConsecutiveRecursion

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Consecutive dual strong-convexity recursion:
$\mathcal{L}^t(\mu_2) - \mathcal{L}^t(\mu_1) \ge -\eta_\mu \varepsilon_\mu +
\frac{1}{4\eta_\mu}\|\mu_2 - \mu_1\|_2^2$. -/
theorem regLagrangianDual_step_lower (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ₀ : GlobalParam Θ) {μBar η_μ ε_μ : ℝ}
    (hμBar : 0 ≤ μBar) (hη : 0 < η_μ)
    {μ₀ μ₁ μ₂ g_μ : EuclideanSpace ℝ (Fin n)} (hμ₁ : μ₁ = dualUpdateStep μBar η_μ g_μ)
    (hμ₂ : μ₂ ∈ dualBox n μBar)
    (hε : ‖gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₀ - g_μ‖ ^ 2 ≤ ε_μ) :
    -η_μ * ε_μ + (1 / (4 * η_μ)) * ‖μ₂ - μ₁‖ ^ 2 ≤
      regLagrangianDual mdp prob π θ₀ η_μ μ₂ - regLagrangianDual mdp prob π θ₀ η_μ μ₁ := by
  let grad₁ := gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
    prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₁
  have hgrad_eq : grad₁ = gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
      prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₀ :=
    gradient_lagrangianParam_dual_eq mdp prob π θ₀ μ₁ μ₀
  have hvi : ⟪-(η_μ • g_μ) - μ₁, μ₂ - μ₁⟫_ℝ ≤ 0 :=
    hμ₁ ▸ Optimization.inner_sub_metricProj_le_zero (nonempty_dualBox hμBar)
      (isClosed_dualBox n μBar) (convex_dualBox n μBar) (-(η_μ • g_μ)) hμ₂
  rw [neg_smul_sub_eq_neg_smul hη.ne' g_μ μ₁, real_inner_smul_left] at hvi
  have hproj : 0 ≤ ⟪g_μ + (1 / η_μ) • μ₁, μ₂ - μ₁⟫_ℝ := by nlinarith
  have hsplit : ⟪grad₁ + (1 / η_μ) • μ₁, μ₂ - μ₁⟫_ℝ =
      ⟪grad₁ - g_μ, μ₂ - μ₁⟫_ℝ + ⟪g_μ + (1 / η_μ) • μ₁, μ₂ - μ₁⟫_ℝ := by
    rw [← inner_add_left]; congr 1; abel
  have hy := neg_inner_le_young hη (grad₁ - g_μ) (μ₂ - μ₁)
  have hmul : η_μ * ‖grad₁ - g_μ‖ ^ 2 ≤ η_μ * ε_μ :=
    mul_le_mul_of_nonneg_left (by rwa [hgrad_eq]) hη.le
  have hsub : regLagrangianDual mdp prob π θ₀ η_μ μ₂ - regLagrangianDual mdp prob π θ₀ η_μ μ₁ =
      ⟪grad₁ + (1 / η_μ) • μ₁, μ₂ - μ₁⟫_ℝ + (1 / (2 * η_μ)) * ‖μ₂ - μ₁‖ ^ 2 :=
    regLagrangianDual_sub_eq mdp prob π θ₀ hη.ne' μ₁ μ₂
  have hquarter : (1 / (2 * η_μ)) * ‖μ₂ - μ₁‖ ^ 2 - (1 / (4 * η_μ)) * ‖μ₂ - μ₁‖ ^ 2 =
      (1 / (4 * η_μ)) * ‖μ₂ - μ₁‖ ^ 2 := by field_simp [hη.ne']; ring
  rw [hsplit] at hsub; linarith

section WithParamSpace

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Primal ascent inner-product lower bound:
$\langle g_{\mathrm{exact}}, \theta_1 - \theta_0 \rangle \ge
\frac{1}{2\eta_\theta}\|\theta_1 - \theta_0\|_2^2 - \frac{\eta_\theta}{2}\varepsilon_\theta$. -/
theorem inner_gradTheta_step_lower {ThetaSet : Set (GlobalParam Θ)}
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) {η_θ ε_θ : ℝ} (hη : 0 < η_θ)
    {θ₀ θ₁ g_exact g_θ : GlobalParam Θ} (hθ₀ : θ₀ ∈ ThetaSet)
    (hθ₁ : θ₁ = primalUpdateStep ThetaSet η_θ θ₀ g_θ)
    (hε : ‖g_exact - g_θ‖ ^ 2 ≤ ε_θ) :
    (1 / (2 * η_θ)) * ‖θ₁ - θ₀‖ ^ 2 - (η_θ / 2) * ε_θ ≤ ⟪g_exact, θ₁ - θ₀⟫_ℝ := by
  have hdesc := Optimization.inner_neg_smul_metricProj_le hclosed hconv hθ₀ (-g_θ) hη
  rw [show Optimization.metricProj ThetaSet (θ₀ - η_θ • (-g_θ)) = θ₁ by
    rw [hθ₁, primalUpdateStep_def, smul_neg, sub_neg_eq_add], inner_neg_left] at hdesc
  have hsplit := inner_split_sub g_exact g_θ (θ₁ - θ₀)
  have hy := neg_inner_le_young (by positivity : 0 < η_θ / 2) (g_exact - g_θ) (θ₁ - θ₀)
  have hdiv : 1 / (4 * (η_θ / 2)) = 1 / (2 * η_θ) := by field_simp [hη.ne']; ring
  have hhalf : (1 / η_θ) * ‖θ₁ - θ₀‖ ^ 2 - (1 / (2 * η_θ)) * ‖θ₁ - θ₀‖ ^ 2 =
      (1 / (2 * η_θ)) * ‖θ₁ - θ₀‖ ^ 2 := by field_simp [hη.ne']; ring
  have hmul : (η_θ / 2) * ‖g_exact - g_θ‖ ^ 2 ≤ (η_θ / 2) * ε_θ :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  rw [hdiv] at hy; linarith

/-- One-step primal iterate norm bound combining
$L_{\theta\theta}$-smoothness in $\theta$, $L_{\theta\mu}$-smoothness in $\mu$,
`regLagrangianDual_step_lower`, and `inner_gradTheta_step_lower`. -/
theorem norm_theta_step_sq_le (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) {ThetaSet : Set (GlobalParam Θ)}
    {L_lam M_π L_θ μBar M_r η_μ η_θ ε_μ ε_θ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hη_μ : 0 < η_μ)
    (hη_θ : η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ))
    {θ₀ θ₁ g_θ : GlobalParam Θ} {μ₀ μ₁ μ₂ g_μ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ ThetaSet) (hθ₁ : θ₁ = primalUpdateStep ThetaSet η_θ θ₀ g_θ)
    (hμ₁ : μ₁ = dualUpdateStep μBar η_μ g_μ) (hμ₂ : μ₂ ∈ dualBox n μBar)
    (hε_μ : ‖gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₀ - g_μ‖ ^ 2 ≤ ε_μ)
    (hε_θ : ‖gradient (fun θ'' ↦
        prob.lagrangian mdp (evalParamPolicy π θ'') μ₁.ofLp) θ₀ - g_θ‖ ^ 2 ≤ ε_θ) :
    let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
    ‖θ₁ - θ₀‖ ^ 2 ≤
      (1 / (L_θμ ^ 2 * η_μ)) *
        (regLagrangianDual mdp prob π θ₁ η_μ μ₂ - regLagrangianDual mdp prob π θ₀ η_μ μ₁ +
          (η_θ / 2) * ε_θ + η_μ * ε_μ) := by
  intro L_θμ
  let L_θθ : ℝ := (1 + μBar) * L_θ
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  obtain ⟨hMπ, hLθ, _⟩ := (hasBoundedScoreAndSmoothUtilities_iff _ _ _ _ _ _).mp hpol
  have hLθμ_pos : 0 < L_θμ := by dsimp only [L_θμ]; positivity
  have hη_θ_pos : 0 < η_θ := by rw [hη_θ]; positivity
  have hθ₁_mem : θ₁ ∈ ThetaSet := hθ₁ ▸ primalUpdateStep_mem ⟨θ₀, hθ₀⟩ hclosed hconv η_θ θ₀ g_θ
  have hsmooth := lagrangian_smooth_ineq mdp prob π hconv hpol hμBar.le hθ₀ hθ₁_mem hμ₂
  let g₁ := gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ₁.ofLp) θ₀
  let g₂ := gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ₂.ofLp) θ₀
  have hL_diff : ⟪g₂, θ₁ - θ₀⟫_ℝ - (L_θθ / 2) * ‖θ₁ - θ₀‖ ^ 2 ≤
      regLagrangianDual mdp prob π θ₁ η_μ μ₂ - regLagrangianDual mdp prob π θ₀ η_μ μ₂ := by
    have hneg : ⟪g₂, θ₀ - θ₁⟫_ℝ = -⟪g₂, θ₁ - θ₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hsm : prob.lagrangian mdp (evalParamPolicy π θ₀) μ₂.ofLp -
        prob.lagrangian mdp (evalParamPolicy π θ₁) μ₂.ofLp ≤
        ⟪g₂, θ₀ - θ₁⟫_ℝ + (L_θθ / 2) * ‖θ₁ - θ₀‖ ^ 2 := hsmooth
    rw [regLagrangianDual_def, regLagrangianDual_def]; linarith
  rw [inner_split_sub g₂ g₁ (θ₁ - θ₀)] at hL_diff
  have hlip : ‖g₂ - g₁‖ ^ 2 ≤ (L_θμ * ‖μ₂ - μ₁‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_gradient_lagrangian_sub_mu_le mdp prob π hutil hpol hMr_pos.le hMr hθ₀ μ₂ μ₁) 2
  have hy := neg_inner_le_young (by positivity : 0 < L_θμ ^ 2 * η_μ) (θ₁ - θ₀) (g₂ - g₁)
  rw [real_inner_comm] at hy
  have hlip_y : (1 / (4 * (L_θμ ^ 2 * η_μ))) * ‖g₂ - g₁‖ ^ 2 ≤ (1 / (4 * η_μ)) * ‖μ₂ - μ₁‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq
      (by field_simp [hLθμ_pos.ne', hη_μ.ne'])
  have hprimal := inner_gradTheta_step_lower hclosed hconv hη_θ_pos hθ₀ hθ₁ hε_θ
  have hdual := regLagrangianDual_step_lower mdp prob π θ₀ hμBar.le hη_μ hμ₁ hμ₂ hε_μ
  have hcoeff : 1 / (2 * η_θ) - L_θθ / 2 - L_θμ ^ 2 * η_μ = L_θμ ^ 2 * η_μ := by
    have hden0 : L_θθ + 4 * L_θμ ^ 2 * η_μ ≠ 0 := by positivity
    dsimp only [L_θθ, L_θμ] at hden0 ⊢; rw [hη_θ]; field_simp [hden0]; ring
  have hcoeff_sq : (1 / (2 * η_θ)) * ‖θ₁ - θ₀‖ ^ 2 - (L_θθ / 2) * ‖θ₁ - θ₀‖ ^ 2 -
      L_θμ ^ 2 * η_μ * ‖θ₁ - θ₀‖ ^ 2 = L_θμ ^ 2 * η_μ * ‖θ₁ - θ₀‖ ^ 2 := by
    rw [← sub_mul, ← sub_mul, hcoeff]
  have hmain : L_θμ ^ 2 * η_μ * ‖θ₁ - θ₀‖ ^ 2 ≤
      regLagrangianDual mdp prob π θ₁ η_μ μ₂ - regLagrangianDual mdp prob π θ₀ η_μ μ₁ +
        (η_θ / 2) * ε_θ + η_μ * ε_μ := by linarith
  have hden : 0 < L_θμ ^ 2 * η_μ := by positivity
  exact ((div_le_div_of_nonneg_right hmain hden.le).trans_eq (by ring)).trans_eq'
    (by field_simp [hden.ne'])

end WithParamSpace

end ConsecutiveRecursion

section TelescopedBounds

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Uniform bound on the dual stationarity metric after one projected dual step:
$\mathcal{Y}(\theta_0, \mu_1) \le \frac{\sqrt{n}\,\overline{\mu}}{\eta_\mu} +
\sqrt{\varepsilon_\mu}$. -/
theorem dualStationarityMetric_step_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ₀ : GlobalParam Θ)
    {μBar η_μ ε_μ : ℝ} (hμBar : 0 ≤ μBar) (hη : 0 < η_μ)
    {μ₀ μ₁ g_μ : EuclideanSpace ℝ (Fin n)} (hμ₁ : μ₁ = dualUpdateStep μBar η_μ g_μ)
    (hε : ‖gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₀ - g_μ‖ ^ 2 ≤ ε_μ) :
    dualStationarityMetric mdp prob π μBar θ₀ μ₁ ≤ Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ := by
  have hμ₁_mem : μ₁ ∈ dualBox n μBar := hμ₁ ▸ dualUpdateStep_mem hμBar η_μ g_μ
  let grad₁ := gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
    prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₁
  have hgrad_eq : grad₁ = gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
      prob.lagrangian mdp (evalParamPolicy π θ₀) μ''.ofLp) μ₀ :=
    gradient_lagrangianParam_dual_eq mdp prob π θ₀ μ₁ μ₀
  have hNe : ({ v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ₁‖ ≤ 1 ∧ v = ⟪grad₁, μ₁ - μ'⟫_ℝ }).Nonempty :=
    ⟨0, μ₁, hμ₁_mem, by simp, by simp⟩
  rw [dualStationarityMetric_eq_sSup]
  refine csSup_le hNe ?_
  rintro _ ⟨μ', hμ', hnorm, rfl⟩
  have hvi : ⟪-(η_μ • g_μ) - μ₁, μ' - μ₁⟫_ℝ ≤ 0 :=
    hμ₁ ▸ Optimization.inner_sub_metricProj_le_zero (nonempty_dualBox hμBar)
      (isClosed_dualBox n μBar) (convex_dualBox n μBar) (-(η_μ • g_μ)) hμ'
  have hrew : ⟪-(η_μ • g_μ) - μ₁, μ' - μ₁⟫_ℝ = η_μ * ⟪g_μ, μ₁ - μ'⟫_ℝ + ⟪μ₁, μ₁ - μ'⟫_ℝ := by
    rw [show -(η_μ • g_μ) - μ₁ = -(η_μ • g_μ + μ₁) by abel,
      show μ' - μ₁ = -(μ₁ - μ') by abel, inner_neg_left, inner_neg_right, neg_neg,
      inner_add_left, real_inner_smul_left]
  rw [hrew] at hvi
  have hneg : -⟪μ₁, μ₁ - μ'⟫_ℝ = ⟪μ₁, μ' - μ₁⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hg_le : ⟪g_μ, μ₁ - μ'⟫_ℝ ≤ (1 / η_μ) * ⟪μ₁, μ' - μ₁⟫_ℝ :=
    ((div_le_div_of_nonneg_right (by linarith : η_μ * ⟪g_μ, μ₁ - μ'⟫_ℝ ≤ ⟪μ₁, μ' - μ₁⟫_ℝ)
      hη.le).trans_eq (by ring)).trans_eq' (by field_simp [hη.ne'])
  have hsplit := inner_split_sub grad₁ g_μ (μ₁ - μ')
  have hinner1 : ⟪μ₁, μ' - μ₁⟫_ℝ ≤ Real.sqrt n * μBar :=
    (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hnorm).trans
      (norm_le_sqrt_card_mul_of_mem_dualBox hμBar hμ₁_mem))
  have hinner2 : ⟪grad₁ - g_μ, μ₁ - μ'⟫_ℝ ≤ Real.sqrt ε_μ :=
    (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (by rwa [norm_sub_rev] : ‖μ₁ - μ'‖ ≤ 1)).trans (Real.le_sqrt_of_sq_le (by rwa [hgrad_eq])))
  have hmul : (1 / η_μ) * ⟪μ₁, μ' - μ₁⟫_ℝ ≤ Real.sqrt n * μBar / η_μ :=
    (mul_le_mul_of_nonneg_left hinner1 (by positivity)).trans_eq (by ring)
  linarith

section WithParamSpace

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

private theorem primal_mem_of_updates {ThetaSet : Set (GlobalParam Θ)}
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) {η_θ : ℝ}
    {θ g_θ : ℕ → GlobalParam Θ} {T : ℕ} (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t)) :
    ∀ t ≤ T, θ t ∈ ThetaSet := by
  intro t ht
  induction t with
  | zero => exact hθ₀
  | succ t ih =>
    rw [hθ_upd t (Nat.lt_of_succ_le ht)]
    exact primalUpdateStep_mem ⟨θ 0, hθ₀⟩ hclosed hconv η_θ (θ t) (g_θ t)

private theorem grad_norm_le_add_sqrt_of_updates (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    {μBar η_μ η_θ M_θ ε_θ : ℝ} (hμBar : 0 ≤ μBar)
    (hMθ : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ'‖ ≤ M_θ)
    {T : ℕ} {θ g_θ : ℕ → GlobalParam Θ} {μ g_μ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t))
    (hμ_upd : ∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (g_μ t))
    (hε_θ : ∀ t < T, ‖g_θ t - gradient (fun θ'' ↦
        prob.lagrangian mdp (evalParamPolicy π θ'') (μ (t + 1)).ofLp) (θ t)‖ ^ 2 ≤ ε_θ) :
    ∀ t < T, ‖g_θ t‖ ≤ M_θ + Real.sqrt ε_θ := fun t ht ↦
  norm_le_add_sqrt_of_sq_le (hε_θ t ht) (hMθ (θ t)
    (primal_mem_of_updates hclosed hconv hθ₀ hθ_upd t ht.le) (μ (t + 1))
    (hμ_upd t ht ▸ dualUpdateStep_mem hμBar η_μ (g_μ t)))

/-- Telescoped average squared primal stationarity bound. -/
theorem avg_primalStationarityMetric_sq_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r η_μ η_θ M_L ε_μ ε_θ G_θ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hη_μ : 0 < η_μ)
    (hη_θ : η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ))
    (hML : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      |prob.lagrangian mdp (evalParamPolicy π θ') μ'.ofLp| ≤ M_L)
    {T : ℕ} (hT : 0 < T) {θ g_θ : ℕ → GlobalParam Θ} {μ g_μ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t))
    (hμ_upd : ∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (g_μ t))
    (hμ_last : μ (T + 1) ∈ dualBox n μBar)
    (hε_μ : ∀ t < T, ‖g_μ t - gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ t)‖ ^ 2 ≤ ε_μ)
    (hε_θ : ∀ t < T, ‖g_θ t - gradient (fun θ'' ↦
        prob.lagrangian mdp (evalParamPolicy π θ'') (μ (t + 1)).ofLp) (θ t)‖ ^ 2 ≤ ε_θ)
    (hG_θ : ∀ t < T, ‖g_θ t‖ ≤ G_θ) :
    let L_θθ : ℝ := (1 + μBar) * L_θ
    let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (primalStationarityMetric mdp prob π ThetaSet (θ t) (μ (t + 1)).ofLp) ^ 2 ≤
      2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ) *
        (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
          ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) + 2 * ε_θ := by
  intro L_θθ L_θμ
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  obtain ⟨hMπ, hLθ, _⟩ := (hasBoundedScoreAndSmoothUtilities_iff _ _ _ _ _ _).mp hpol
  have hLθμ_pos : 0 < L_θμ := by dsimp only [L_θμ]; positivity
  have hη_θ_pos : 0 < η_θ := by rw [hη_θ]; positivity
  have hθ_mem := primal_mem_of_updates hclosed hconv hθ₀ hθ_upd
  have hμ_mem : ∀ t, 1 ≤ t → t ≤ T + 1 → μ t ∈ dualBox n μBar := fun t ht1 ht2 ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_succ_iff.mp ht2) with hk | rfl
    · rw [hμ_upd k hk]; exact dualUpdateStep_mem hμBar.le η_μ (g_μ k)
    · exact hμ_last
  let Φ : ℕ → ℝ := fun t ↦ regLagrangianDual mdp prob π (θ t) η_μ (μ (t + 1))
  let C : ℝ := 2 * (1 / η_θ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ)
  have hC_nonneg : 0 ≤ C := by positivity
  have hterm : ∀ t ∈ Finset.range T,
      (primalStationarityMetric mdp prob π ThetaSet (θ t) (μ (t + 1)).ofLp) ^ 2 ≤
        C * (Φ (t + 1) - Φ t + (η_θ / 2) * ε_θ + η_μ * ε_μ) + 2 * ε_θ := fun t ht ↦ by
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hpr := primalStationarityMetric_sq_le_of_norm_le mdp prob π hclosed hconv hη_θ_pos
      (hθ_mem t ht_lt.le) (hε_θ t ht_lt) (hG_θ t ht_lt)
    have hε_μ' := hε_μ t ht_lt; rw [norm_sub_rev] at hε_μ'
    have hε_θ' := hε_θ t ht_lt; rw [norm_sub_rev] at hε_θ'
    have hstep := norm_theta_step_sq_le mdp prob π hutil hpol hμBar hMr_pos hMr hclosed hconv
      hη_μ hη_θ (hθ_mem t ht_lt.le) (hθ_upd t ht_lt) (hμ_upd t ht_lt)
      (hμ_mem (t + 2) (by omega) (by omega)) hε_μ' hε_θ'
    dsimp only at hstep
    rw [← hθ_upd t ht_lt] at hpr
    have hmul : 2 * (1 / η_θ + G_θ) ^ 2 * ‖θ (t + 1) - θ t‖ ^ 2 ≤
        C * (Φ (t + 1) - Φ t + (η_θ / 2) * ε_θ + η_μ * ε_μ) :=
      (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by dsimp only [C, L_θμ]; ring)
    linarith
  have hsum_le : ∑ t ∈ Finset.range T,
        (primalStationarityMetric mdp prob π ThetaSet (θ t) (μ (t + 1)).ofLp) ^ 2 ≤
      C * ((Φ T - Φ 0) + (T : ℝ) * ((η_θ / 2) * ε_θ + η_μ * ε_μ)) + (T : ℝ) * (2 * ε_θ) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp_rw [Finset.sum_add_distrib]; rw [← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub Φ T]; ring
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hΦ_bound : Φ T - Φ 0 ≤ 2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * η_μ) := by
    have hL_T := abs_le.mp (hML (θ T) (hθ_mem T le_rfl) (μ (T + 1)) hμ_last)
    have hL_0 := abs_le.mp (hML (θ 0) hθ₀ (μ 1) (hμ_mem 1 (by omega) (by omega)))
    have hnorm_T : ‖μ (T + 1)‖ ^ 2 ≤ (n : ℝ) * μBar ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_sqrt_card_mul_of_mem_dualBox hμBar.le hμ_last) 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
    have hquad_T : (1 / (2 * η_μ)) * ‖μ (T + 1)‖ ^ 2 ≤ (n : ℝ) * μBar ^ 2 / (2 * η_μ) :=
      (mul_le_mul_of_nonneg_left hnorm_T (by positivity)).trans_eq (by ring)
    have hquad_0 : 0 ≤ (1 / (2 * η_μ)) * ‖μ 1‖ ^ 2 := by positivity
    dsimp only [Φ]; rw [regLagrangianDual_def, regLagrangianDual_def]; linarith
  have havg1 : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (primalStationarityMetric mdp prob π ThetaSet (θ t) (μ (t + 1)).ofLp) ^ 2 ≤
      C * (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
        (η_θ / 2) * ε_θ + η_μ * ε_μ) + 2 * ε_θ := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (T : ℝ))
    have h2 : C * ((Φ T - Φ 0) + (T : ℝ) * ((η_θ / 2) * ε_θ + η_μ * ε_μ)) + (T : ℝ) * (2 * ε_θ) ≤
        C * ((2 * M_L + (n : ℝ) * μBar ^ 2 / (2 * η_μ)) +
          (T : ℝ) * ((η_θ / 2) * ε_θ + η_μ * ε_μ)) + (T : ℝ) * (2 * ε_θ) :=
      by gcongr
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
      (by field_simp [hT_pos.ne', hη_μ.ne']; ring)
  have hden0 : L_θθ + 4 * L_θμ ^ 2 * η_μ ≠ 0 := by dsimp only [L_θθ, L_θμ]; positivity
  have hC_eq : C =
      2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ) := by
    dsimp only [C]; rw [hη_θ]; dsimp only [L_θθ, L_θμ] at hden0 ⊢
    field_simp [hden0, hLθμ_pos.ne', hη_μ.ne']; ring
  have hε_eq : (η_θ / 2) * ε_θ = ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) := by
    rw [hη_θ]; dsimp only [L_θθ, L_θμ] at hden0 ⊢; field_simp [hden0]; ring
  rwa [hC_eq, hε_eq] at havg1

/-- Specialization of `avg_primalStationarityMetric_sq_le` with `G_θ = M_θ + Real.sqrt ε_θ`
from a uniform primal gradient norm bound `‖∇_θ L(θ, μ)‖ ≤ M_θ`. -/
theorem avg_primalStationarityMetric_sq_le_of_grad_bound (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r η_μ η_θ M_L M_θ ε_μ ε_θ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hη_μ : 0 < η_μ)
    (hη_θ : η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ))
    (hML : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      |prob.lagrangian mdp (evalParamPolicy π θ') μ'.ofLp| ≤ M_L)
    (hMθ : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ'‖ ≤ M_θ)
    {T : ℕ} (hT : 0 < T) {θ g_θ : ℕ → GlobalParam Θ} {μ g_μ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t))
    (hμ_upd : ∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (g_μ t))
    (hμ_last : μ (T + 1) ∈ dualBox n μBar)
    (hε_μ : ∀ t < T, ‖g_μ t - gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ t)‖ ^ 2 ≤ ε_μ)
    (hε_θ : ∀ t < T, ‖g_θ t - gradient (fun θ'' ↦
        prob.lagrangian mdp (evalParamPolicy π θ'') (μ (t + 1)).ofLp) (θ t)‖ ^ 2 ≤ ε_θ) :
    let L_θθ : ℝ := (1 + μBar) * L_θ
    let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
    let G_θ : ℝ := M_θ + Real.sqrt ε_θ
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (primalStationarityMetric mdp prob π ThetaSet (θ t) (μ (t + 1)).ofLp) ^ 2 ≤
      2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ) *
        (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
          ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) + 2 * ε_θ :=
  avg_primalStationarityMetric_sq_le mdp prob π hutil hpol hμBar hMr_pos hMr hclosed hconv
    hη_μ hη_θ hML hT hθ₀ hθ_upd hμ_upd hμ_last hε_μ hε_θ
    (grad_norm_le_add_sqrt_of_updates mdp prob π hclosed hconv hμBar.le hMθ hθ₀ hθ_upd hμ_upd hε_θ)

/-- Existence of an iterate `tStar < T` with combined stationarity gap
$\mathcal{E}(\theta^{t^\star}, \mu^{t^\star+1})$ bounded by the average primal stationarity
plus the uniform dual stationarity bound. -/
theorem exists_time_stationarityGap_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r η_μ η_θ M_L ε_μ ε_θ G_θ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hη_μ : 0 < η_μ)
    (hη_θ : η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ))
    (hML : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      |prob.lagrangian mdp (evalParamPolicy π θ') μ'.ofLp| ≤ M_L)
    {T : ℕ} (hT : 0 < T) {θ g_θ : ℕ → GlobalParam Θ} {μ g_μ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t))
    (hμ_upd : ∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (g_μ t))
    (hμ_last : μ (T + 1) ∈ dualBox n μBar)
    (hε_μ : ∀ t < T, ‖g_μ t - gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ t)‖ ^ 2 ≤ ε_μ)
    (hε_θ : ∀ t < T, ‖g_θ t - gradient (fun θ'' ↦
        prob.lagrangian mdp (evalParamPolicy π θ'') (μ (t + 1)).ofLp) (θ t)‖ ^ 2 ≤ ε_θ)
    (hG_θ : ∀ t < T, ‖g_θ t‖ ≤ G_θ) :
    let L_θθ : ℝ := (1 + μBar) * L_θ
    let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
    ∃ tStar < T, θ tStar ∈ ThetaSet ∧ μ (tStar + 1) ∈ dualBox n μBar ∧
      stationarityGap mdp prob π ThetaSet μBar (θ tStar) (μ (tStar + 1)) ≤
        2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ) *
          (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
            ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) +
          2 * ε_θ + (Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ) ^ 2 := by
  have havg := avg_primalStationarityMetric_sq_le mdp prob π hutil hpol hμBar hMr_pos hMr hclosed
    hconv hη_μ hη_θ hML hT hθ₀ hθ_upd hμ_upd hμ_last hε_μ hε_θ hG_θ
  dsimp only at havg
  let Xsq : ℕ → ℝ := fun t ↦
    (primalStationarityMetric mdp prob π ThetaSet (θ t) (μ (t + 1)).ofLp) ^ 2
  obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
    (Finset.range T).exists_min_image Xsq (Finset.nonempty_range_iff.mpr hT.ne')
  have htStar_lt : tStar < T := Finset.mem_range.mp htStar_mem
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum : (T : ℝ) * Xsq tStar ≤ ∑ t ∈ Finset.range T, Xsq t := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun t ht ↦ htStar_min t ht
  have hmin_avg : Xsq tStar ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Xsq t :=
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (T : ℝ))).trans_eq'
      (by field_simp [hT_pos.ne'])
  have hθ_mem := primal_mem_of_updates hclosed hconv hθ₀ hθ_upd tStar htStar_lt.le
  have hμ_mem : μ (tStar + 1) ∈ dualBox n μBar :=
    hμ_upd tStar htStar_lt ▸ dualUpdateStep_mem hμBar.le η_μ (g_μ tStar)
  have hε_μ' := hε_μ tStar htStar_lt; rw [norm_sub_rev] at hε_μ'
  have hY := dualStationarityMetric_step_le mdp prob π (θ tStar) hμBar.le hη_μ
    (hμ_upd tStar htStar_lt) hε_μ'
  have hY_sq := pow_le_pow_left₀ (dualStationarityMetric_nonneg mdp prob π (θ tStar) hμ_mem) hY 2
  refine ⟨tStar, htStar_lt, hθ_mem, hμ_mem, ?_⟩
  rw [stationarityGap_def]
  change Xsq tStar + (dualStationarityMetric mdp prob π μBar (θ tStar) (μ (tStar + 1))) ^ 2 ≤ _
  linarith

/-- Specialization of `exists_time_stationarityGap_le` with `G_θ = M_θ + Real.sqrt ε_θ` from a
uniform primal gradient norm bound `‖∇_θ L(θ, μ)‖ ≤ M_θ`. -/
theorem exists_time_stationarityGap_le_of_grad_bound (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r η_μ η_θ M_L M_θ ε_μ ε_θ : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ j lam, lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
      localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet) (hη_μ : 0 < η_μ)
    (hη_θ : η_θ = 1 / ((1 + μBar) * L_θ + 4 * (M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 * η_μ))
    (hML : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      |prob.lagrangian mdp (evalParamPolicy π θ') μ'.ofLp| ≤ M_L)
    (hMθ : ∀ θ' ∈ ThetaSet, ∀ μ' ∈ dualBox n μBar,
      ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ'‖ ≤ M_θ)
    {T : ℕ} (hT : 0 < T) {θ g_θ : ℕ → GlobalParam Θ} {μ g_μ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ 0 ∈ ThetaSet)
    (hθ_upd : ∀ t < T, θ (t + 1) = primalUpdateStep ThetaSet η_θ (θ t) (g_θ t))
    (hμ_upd : ∀ t < T, μ (t + 1) = dualUpdateStep μBar η_μ (g_μ t))
    (hμ_last : μ (T + 1) ∈ dualBox n μBar)
    (hε_μ : ∀ t < T, ‖g_μ t - gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π (θ t)) μ''.ofLp) (μ t)‖ ^ 2 ≤ ε_μ)
    (hε_θ : ∀ t < T, ‖g_θ t - gradient (fun θ'' ↦
        prob.lagrangian mdp (evalParamPolicy π θ'') (μ (t + 1)).ofLp) (θ t)‖ ^ 2 ≤ ε_θ) :
    let L_θθ : ℝ := (1 + μBar) * L_θ
    let L_θμ : ℝ := M_r * M_π / (1 - mdp.discount) ^ 2
    let G_θ : ℝ := M_θ + Real.sqrt ε_θ
    ∃ tStar < T, θ tStar ∈ ThetaSet ∧ μ (tStar + 1) ∈ dualBox n μBar ∧
      stationarityGap mdp prob π ThetaSet μBar (θ tStar) (μ (tStar + 1)) ≤
        2 * ((L_θθ + G_θ) ^ 2 / (L_θμ ^ 2 * η_μ) + 8 * (L_θθ + G_θ) + 16 * L_θμ ^ 2 * η_μ) *
          (2 * M_L / (T : ℝ) + (n : ℝ) * μBar ^ 2 / (2 * η_μ * (T : ℝ)) +
            ε_θ / (2 * L_θθ + 8 * L_θμ ^ 2 * η_μ) + η_μ * ε_μ) +
          2 * ε_θ + (Real.sqrt n * μBar / η_μ + Real.sqrt ε_μ) ^ 2 :=
  exists_time_stationarityGap_le mdp prob π hutil hpol hμBar hMr_pos hMr hclosed hconv
    hη_μ hη_θ hML hT hθ₀ hθ_upd hμ_upd hμ_last hε_μ hε_θ
    (grad_norm_le_add_sqrt_of_updates mdp prob π hclosed hconv hμBar.le hMθ hθ₀ hθ_upd hμ_upd hε_θ)

end WithParamSpace

end TelescopedBounds

attribute [nolint defsWithUnderscore] dualUpdateStep primalUpdateStep regLagrangianDual
  regSurrogateDual

end Papers.arxiv_2305_17568
