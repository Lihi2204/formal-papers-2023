module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Robust and Reliable Stochastic Resource Allocation via Tail Waterfilling", arXiv:2305.01053
   (v1), https://arxiv.org/abs/2305.01053, DOI:
   https://doi.org/10.1109/SPAWC53906.2023.10304463. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01053.Defs
public import Papers.arxiv_2305_01053.OptimalPolicy
public import Papers.arxiv_2305_01053.PrimalAscent
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Dual Estimation and Recursive Tail Waterfilling Algorithm

This module formalizes Section IV-C (`\label{subsec:dual_estimation}`, Equations 19–20) and
Algorithm 1 (`\label{alg:gen_alg}`, Tail Waterfilling) of Gokberk Yaylali and Dionysios S.
Kalogerias, *"Robust and Reliable Stochastic Resource Allocation via Tail Waterfilling"*
(`arXiv:2305.01053v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_01053.muConstraintGap`, `Papers.arxiv_2305_01053.muDescentStep`,
  `Papers.arxiv_2305_01053.muDescentStep_eq_optimalResourcePolicy`: Power-budget constraint gap,
  projected stochastic subgradient descent step for $\mu$, and agreement with
  `optimalResourcePolicy`.
- `Papers.arxiv_2305_01053.lambdaConstraintGap`, `Papers.arxiv_2305_01053.lambdaDescentStep`,
  `Papers.arxiv_2305_01053.lambdaDescentStep_eq_optimalResourcePolicy`: Per-user CVaR rate
  constraint gap, projected stochastic subgradient descent step for $\lambda_i$, and agreement
  with `optimalResourcePolicy`.
- `Papers.arxiv_2305_01053.dualPairing`,
  `Papers.arxiv_2305_01053.lagrangian_add_constraintGap_le_dualFunction`,
  `Papers.arxiv_2305_01053.mem_subdifferential_dualFunction_of_attained`,
  `Papers.arxiv_2305_01053.integral_muConstraintGap_eq`,
  `Papers.arxiv_2305_01053.integral_lambdaConstraintGap_eq`,
  `Papers.arxiv_2305_01053.mem_subdifferential_dualFunction_of_expectedConstraintGaps`: Dual
  subdifferential justification and single-sample unbiasedness of the projected dual updates.
- `Papers.arxiv_2305_01053.tailWaterfillingStep`,
  `Papers.arxiv_2305_01053.tailWaterfillingStep_eq_optimalResourcePolicy`,
  `Papers.arxiv_2305_01053.tailWaterfillingSeq`,
  `Papers.arxiv_2305_01053.tailWaterfillingSeq_p_nonneg`,
  `Papers.arxiv_2305_01053.tailWaterfillingSeq_isDualFeasible`,
  `Papers.arxiv_2305_01053.tailWaterfillingSeq_x_mem`: Recursive Tail Waterfilling primal-dual
  updates and feasibility invariants.

## Source correspondence

- `\label{eq:mu_grad_descent}`, `\label{eq:lambda_grad_descent}` (Equations 19–20,
  `main.tex:422-435`): `muConstraintGap`, `muDescentStep`, `muDescentStep_nonneg`,
  `muDescentStep_eq_optimalResourcePolicy`, `lambdaConstraintGap`, `lambdaDescentStep`,
  `lambdaDescentStep_nonneg`, `lambdaDescentStep_eq_optimalResourcePolicy`, `dualPairing`,
  `lagrangian_add_constraintGap_le_dualFunction`, `mem_subdifferential_dualFunction_of_attained`,
  `integral_muConstraintGap_eq`, `integral_lambdaConstraintGap_eq`,
  `mem_subdifferential_dualFunction_of_expectedConstraintGaps`.
- `\label{alg:gen_alg}` (Algorithm 1, `main.tex:447-465`): `tailWaterfillingStep`,
  `tailWaterfillingStep_eq_optimalResourcePolicy`, `tailWaterfillingSeq`,
  `tailWaterfillingSeq_p_nonneg`, `tailWaterfillingSeq_isDualFeasible`,
  `tailWaterfillingSeq_x_mem`.

## Formalization Notes

None beyond inheriting `clampedOptimalResourcePolicy` from Section IV-A for unconstrained iterates
$t_i^n \in \mathbb{R}$ (agreeing with `optimalResourcePolicy` whenever $h_i > 0$ and $t_i \ge 0$).
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory BigOperators

/-! ### Dual Subgradient Updates and Constraint Gaps -/

/-- Instantaneous power-budget constraint gap $P_0 - \sum_{i=1}^n p_i$. -/
def muConstraintGap {n : ℕ} (P₀ : ℝ) (pVec : Fin n → ℝ) : ℝ := P₀ - ∑ i, pVec i

theorem muConstraintGap_def {n : ℕ} (P₀ : ℝ) (pVec : Fin n → ℝ) :
    muConstraintGap P₀ pVec = P₀ - ∑ i, pVec i := by rfl

@[simp, grind =] theorem muConstraintGap_apply {n : ℕ} (P₀ : ℝ) (pVec : Fin n → ℝ) :
    muConstraintGap P₀ pVec = P₀ - ∑ i, pVec i := by rfl

/-- Projected stochastic subgradient descent step for the power-budget multiplier $\mu$. -/
noncomputable def muDescentStep {n : ℕ} (P₀ : ℝ) (σSq hv α Λ t : Fin n → ℝ) (μ ε_μ : ℝ) : ℝ :=
  max (μ - ε_μ * (P₀ - ∑ i, clampedOptimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i))) 0

theorem muDescentStep_def {n : ℕ} (P₀ : ℝ) (σSq hv α Λ t : Fin n → ℝ) (μ ε_μ : ℝ) :
    muDescentStep P₀ σSq hv α Λ t μ ε_μ = max (μ - ε_μ *
      (P₀ - ∑ i, clampedOptimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i))) 0 := by rfl

@[simp, grind =] theorem muDescentStep_apply {n : ℕ} (P₀ : ℝ) (σSq hv α Λ t : Fin n → ℝ)
    (μ ε_μ : ℝ) :
    muDescentStep P₀ σSq hv α Λ t μ ε_μ = max (μ - ε_μ *
      (P₀ - ∑ i, clampedOptimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i))) 0 := by rfl

/-- Nonnegativity of `muDescentStep`. -/
theorem muDescentStep_nonneg {n : ℕ} (P₀ : ℝ) (σSq hv α Λ t : Fin n → ℝ) (μ ε_μ : ℝ) :
    0 ≤ muDescentStep P₀ σSq hv α Λ t μ ε_μ := le_max_right _ _

/-- Agreement of `muDescentStep` with `optimalResourcePolicy` for $h_i > 0$ and $t_i \ge 0$. -/
theorem muDescentStep_eq_optimalResourcePolicy {n : ℕ} {P₀ : ℝ} {σSq hv α Λ t : Fin n → ℝ}
    {μ ε_μ : ℝ} (hσ : ∀ i, 0 < σSq i) (hh : ∀ i, 0 < hv i) (ht : ∀ i, 0 ≤ t i) :
    muDescentStep P₀ σSq hv α Λ t μ ε_μ =
      max (μ - ε_μ * (P₀ - ∑ i, optimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i))) 0 := by
  have hsum : (∑ i, clampedOptimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i)) =
      ∑ i, optimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i) :=
    Finset.sum_congr rfl fun i _ ↦
      clampedOptimalResourcePolicy_eq_optimalResourcePolicy (hσ i) (hh i) (ht i)
  rw [muDescentStep_apply, hsum]

/-- Single-sample per-user CVaR rate constraint gap. -/
noncomputable def lambdaConstraintGap (σSq h α xStar_i t_i p_i : ℝ) : ℝ :=
  -xStar_i + t_i - (1 / α) * max (t_i - channelRate σSq p_i h) 0

theorem lambdaConstraintGap_def (σSq h α xStar_i t_i p_i : ℝ) :
    lambdaConstraintGap σSq h α xStar_i t_i p_i =
      -xStar_i + t_i - (1 / α) * max (t_i - channelRate σSq p_i h) 0 := by rfl

@[simp, grind =] theorem lambdaConstraintGap_apply (σSq h α xStar_i t_i p_i : ℝ) :
    lambdaConstraintGap σSq h α xStar_i t_i p_i =
      -xStar_i + t_i - (1 / α) * max (t_i - channelRate σSq p_i h) 0 := by rfl

/-- Projected stochastic subgradient descent step for the per-user rate multiplier $\lambda_i$. -/
noncomputable def lambdaDescentStep (σSq h α xStar_i μ lam t ε_Λ : ℝ) : ℝ :=
  max (lam - ε_Λ * lambdaConstraintGap σSq h α xStar_i t
    (clampedOptimalResourcePolicy σSq h α μ lam t)) 0

theorem lambdaDescentStep_def (σSq h α xStar_i μ lam t ε_Λ : ℝ) :
    lambdaDescentStep σSq h α xStar_i μ lam t ε_Λ = max (lam - ε_Λ * lambdaConstraintGap σSq h α
      xStar_i t (clampedOptimalResourcePolicy σSq h α μ lam t)) 0 := by rfl

@[simp, grind =] theorem lambdaDescentStep_apply (σSq h α xStar_i μ lam t ε_Λ : ℝ) :
    lambdaDescentStep σSq h α xStar_i μ lam t ε_Λ = max (lam - ε_Λ * lambdaConstraintGap σSq h α
      xStar_i t (clampedOptimalResourcePolicy σSq h α μ lam t)) 0 := by rfl

/-- Nonnegativity of `lambdaDescentStep`. -/
theorem lambdaDescentStep_nonneg (σSq h α xStar_i μ lam t ε_Λ : ℝ) :
    0 ≤ lambdaDescentStep σSq h α xStar_i μ lam t ε_Λ := le_max_right _ _

/-- Agreement of `lambdaDescentStep` with `optimalResourcePolicy` for $h > 0$ and $t \ge 0$. -/
theorem lambdaDescentStep_eq_optimalResourcePolicy {σSq h α xStar_i μ lam t ε_Λ : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (ht : 0 ≤ t) :
    lambdaDescentStep σSq h α xStar_i μ lam t ε_Λ =
      max (lam - ε_Λ * lambdaConstraintGap σSq h α xStar_i t
        (optimalResourcePolicy σSq h α μ lam t)) 0 := by
  rw [lambdaDescentStep_apply, clampedOptimalResourcePolicy_eq_optimalResourcePolicy hσ hh ht]

/-- Standard Euclidean bilinear pairing on dual pairs $(\Lambda, \mu) \in \mathbb{R}^n \times
\mathbb{R}$. -/
def dualPairing (n : ℕ) : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (∑ i, u.1 i * v.1 i) + u.2 * v.2)
    (fun u₁ u₂ v ↦ by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by simp [mul_assoc, ← Finset.mul_sum]; ring)
    (fun u v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by
      have : ∑ i, u.1 i * (c * v.1 i) = c * ∑ i, u.1 i * v.1 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, this]; ring)

@[simp, grind =] theorem dualPairing_apply {n : ℕ} (u v : (Fin n → ℝ) × ℝ) :
    dualPairing n u v = (∑ i, u.1 i * v.1 i) + u.2 * v.2 := by rfl

section DualSubgradient

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}

/-- Supporting hyperplane inequality for `dualFunction` via expected constraint gaps. -/
theorem lagrangian_add_constraintGap_le_dualFunction {σSq α : Fin n → ℝ}
    {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {xStar tStar Λ₀ Λ : Fin n → ℝ} {pStar : (Fin n → ℝ) → Fin n → ℝ} {μ₀ μ : ℝ}
    (hx : xStar ∈ X) (hp : IsAdmissiblePolicy ℙ h pStar) :
    ((lagrangian ℙ h σSq α f₀ P₀ xStar pStar tStar Λ₀ μ₀ +
        ((∑ i, (Λ i - Λ₀ i) * (rewardCVaRAuxObj ℙ (α i)
            (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i)) +
          (μ - μ₀) * (P₀ - meanPowerL1Norm ℙ h pStar)) : ℝ) : EReal) ≤
      dualFunction ℙ h σSq α f₀ X P₀ Λ μ := by
  have hlin : lagrangian ℙ h σSq α f₀ P₀ xStar pStar tStar Λ₀ μ₀ +
        ((∑ i, (Λ i - Λ₀ i) * (rewardCVaRAuxObj ℙ (α i)
            (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i)) +
          (μ - μ₀) * (P₀ - meanPowerL1Norm ℙ h pStar)) =
      lagrangian ℙ h σSq α f₀ P₀ xStar pStar tStar Λ μ := by
    rw [lagrangian_apply, lagrangian_apply]
    have hsum : (∑ i, Λ₀ i * (rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i)) +
        (∑ i, (Λ i - Λ₀ i) * (rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i)) =
        ∑ i, Λ i * (rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hlin, dualFunction_def]; exact le_sSup ⟨xStar, pStar, tStar, hx, hp, rfl⟩

/-- Convex subdifferential membership of the expected constraint-gap vector for `dualFunction`
whenever $(\boldsymbol{x}^*, \boldsymbol{p}^*, \boldsymbol{t}^*)$ attains $D(\Lambda_0, \mu_0)$. -/
theorem mem_subdifferential_dualFunction_of_attained {σSq α : Fin n → ℝ}
    {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {xStar tStar Λ₀ : Fin n → ℝ} {pStar : (Fin n → ℝ) → Fin n → ℝ} {μ₀ : ℝ}
    (hx : xStar ∈ X) (hp : IsAdmissiblePolicy ℙ h pStar)
    (hAttain : dualFunction ℙ h σSq α f₀ X P₀ Λ₀ μ₀ =
      (lagrangian ℙ h σSq α f₀ P₀ xStar pStar tStar Λ₀ μ₀ : EReal)) :
    ((fun i ↦ rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i),
      P₀ - meanPowerL1Norm ℙ h pStar) ∈
      TauCeti.subdifferential (dualPairing n)
        (fun d ↦ dualFunction ℙ h σSq α f₀ X P₀ d.1 d.2) (Λ₀, μ₀) := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by rw [hAttain]; exact EReal.coe_ne_bot _, by rw [hAttain]; exact EReal.coe_ne_top _,
    fun d ↦ ?_⟩
  rw [hAttain, ← EReal.coe_add]; exact lagrangian_add_constraintGap_le_dualFunction hx hp

/-- Unbiasedness of the single-sample power-budget descent direction on a probability space. -/
theorem integral_muConstraintGap_eq [IsProbabilityMeasure ℙ]
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) {P₀ μ : ℝ} {σSq α Λ t : Fin n → ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hμ : 0 < μ) (hΛ : ∀ i, 0 ≤ Λ i) :
    let pStar : (Fin n → ℝ) → Fin n → ℝ :=
      fun hv i ↦ clampedOptimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i)
    (∫ ω, muConstraintGap P₀ (fun i ↦ pStar (h ω) i) ∂ℙ) = P₀ - meanPowerL1Norm ℙ h pStar := by
  intro pStar
  rcases isAdmissiblePolicy_iff.mp
    (isAdmissiblePolicy_clampedOptimalResourcePolicy (t := t) hh_meas hσ hα hμ hΛ) with
    ⟨hp_nonneg, hp_int⟩
  have hsum_int : ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∑ i ∈ s, pStar (h ω) i) ℙ := by
    classical
    refine Finset.induction (by simp) fun i s hi hs ↦ ?_
    simp only [Finset.sum_insert hi]; exact (hp_int i).add hs
  simp only [muConstraintGap_apply]
  rw [integral_sub (integrable_const P₀) (hsum_int Finset.univ), integral_const, probReal_univ,
    one_smul, integral_finsetSum Finset.univ fun i _ ↦ hp_int i,
    meanPowerL1Norm_eq_sum ℙ h hp_nonneg]

/-- Unbiasedness of the single-sample rate-multiplier descent direction on a probability space. -/
theorem integral_lambdaConstraintGap_eq [IsProbabilityMeasure ℙ]
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    {μ : ℝ} {σSq α xStar Λ t : Fin n → ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hμ : 0 < μ) (hΛ : ∀ i, 0 ≤ Λ i) (i : Fin n) :
    let pStar : (Fin n → ℝ) → Fin n → ℝ :=
      fun hv j ↦ clampedOptimalResourcePolicy (σSq j) (hv j) (α j) μ (Λ j) (t j)
    (∫ ω, lambdaConstraintGap (σSq i) (h ω i) (α i) (xStar i) (t i) (pStar (h ω) i) ∂ℙ) =
      rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (t i) - xStar i := by
  intro pStar
  have hp := isAdmissiblePolicy_clampedOptimalResourcePolicy (t := t) hh_meas hσ hα hμ hΛ
  have hshort := integrable_rateShortfall (hσ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) hp (t i)
  simp only [lambdaConstraintGap_apply, rewardCVaRAuxObj_apply]
  rw [integral_sub (integrable_const (-xStar i + t i)) (hshort.const_mul (1 / α i)),
    integral_const, probReal_univ, one_smul, integral_const_mul]; ring

/-- End-to-end dual subdifferential justification: when $\boldsymbol{x}^*$ maximizes the rate
subproblem, $\boldsymbol{t}^*$ maximizes each per-user `targetExpectedObj`, and $\boldsymbol{p}^*$
is `clampedOptimalResourcePolicy` for $\mu_0 > 0$ and $\Lambda_0 \succeq \boldsymbol{0}$, then
$(\boldsymbol{x}^*, \boldsymbol{p}^*, \boldsymbol{t}^*)$ attains $D(\Lambda_0, \mu_0)$ and the
expected single-sample constraint-gap vector lies in `TauCeti.subdifferential` of `dualFunction`.
-/
theorem mem_subdifferential_dualFunction_of_expectedConstraintGaps [IsProbabilityMeasure ℙ]
    {σSq α : Fin n → ℝ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {xStar tStar Λ₀ : Fin n → ℝ} {μ₀ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hμ : 0 < μ₀) (hΛ : ∀ i, 0 ≤ Λ₀ i)
    (hx : IsRateSubproblemMaximizer f₀ X Λ₀ xStar)
    (ht : ∀ i t, targetExpectedObj ℙ (fun ω ↦ h ω i) (σSq i) (α i) μ₀ (Λ₀ i) t ≤
      targetExpectedObj ℙ (fun ω ↦ h ω i) (σSq i) (α i) μ₀ (Λ₀ i) (tStar i)) :
    let pStar : (Fin n → ℝ) → Fin n → ℝ :=
      fun hv j ↦ clampedOptimalResourcePolicy (σSq j) (hv j) (α j) μ₀ (Λ₀ j) (tStar j)
    dualFunction ℙ h σSq α f₀ X P₀ Λ₀ μ₀ =
        (lagrangian ℙ h σSq α f₀ P₀ xStar pStar tStar Λ₀ μ₀ : EReal) ∧
      ((fun i ↦ ∫ ω, lambdaConstraintGap (σSq i) (h ω i) (α i) (xStar i) (tStar i)
          (pStar (h ω) i) ∂ℙ),
        ∫ ω, muConstraintGap P₀ (fun i ↦ pStar (h ω) i) ∂ℙ) ∈
        TauCeti.subdifferential (dualPairing n)
          (fun d ↦ dualFunction ℙ h σSq α f₀ X P₀ d.1 d.2) (Λ₀, μ₀) := by
  intro pStar
  have hpStar : IsAdmissiblePolicy ℙ h pStar :=
    isAdmissiblePolicy_clampedOptimalResourcePolicy (t := tStar) hh_meas hσ hα hμ hΛ
  have htarget : targetSubproblemVal ℙ h σSq α Λ₀ μ₀ ≤
      ((∑ i : Fin n, targetExpectedObj ℙ (fun ω ↦ h ω i) (σSq i) (α i) μ₀ (Λ₀ i)
        (tStar i) : ℝ) : EReal) := by
    rw [targetSubproblemVal_def]; refine sSup_le ?_; rintro _ ⟨t, rfl⟩
    refine EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [add_integral_policySubproblemVal_eq_targetExpectedObj
      (hσ i) (hα i) hμ.le (hΛ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) (t i)]
    exact ht i (t i)
  have hsum_eq :
      (∑ i : Fin n, targetExpectedObj ℙ (fun ω ↦ h ω i) (σSq i) (α i) μ₀ (Λ₀ i) (tStar i)) =
        ∑ i : Fin n, (Λ₀ i * tStar i +
          ∫ ω, policySubproblemObj (σSq i) (h ω i) (α i) μ₀ (Λ₀ i) (tStar i)
            (pStar (h ω) i) ∂ℙ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_integral_policySubproblemVal_eq_targetExpectedObj
      (hσ i) (hα i) hμ.le (hΛ i) (hh_meas i) (fun ω ↦ hh_nonneg ω i) (tStar i)]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      policySubproblemVal_eq_clampedOptimalResourcePolicy
        (hσ i) (hh_nonneg ω i) (hα i) hμ.le (hΛ i))
  have hAttain : dualFunction ℙ h σSq α f₀ X P₀ Λ₀ μ₀ =
      (lagrangian ℙ h σSq α f₀ P₀ xStar pStar tStar Λ₀ μ₀ : EReal) := by
    refine le_antisymm ?_ (lagrangian_le_dualFunction tStar Λ₀ μ₀ hx.mem hpStar)
    rw [dualFunction_eq_separated f₀ P₀ hσ hα hh_meas hh_nonneg ⟨xStar, hx.mem⟩
      (isDualFeasible_iff.mpr ⟨hΛ, hμ.le⟩), hx.utilityConjugateVal_eq]
    refine le_trans (add_le_add le_rfl htarget) ?_
    rw [hsum_eq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      lagrangian_eq_policySubproblemObj_sum f₀ P₀ xStar tStar Λ₀ μ₀ hσ hh_meas hh_nonneg hpStar]
    linarith
  refine ⟨hAttain, ?_⟩
  have hlam_eq :
      (fun i ↦ ∫ ω, lambdaConstraintGap (σSq i) (h ω i) (α i) (xStar i) (tStar i)
        (pStar (h ω) i) ∂ℙ) =
      fun i ↦ rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (pStar (h ω) i) (h ω i)) (tStar i) - xStar i :=
    funext fun i ↦ integral_lambdaConstraintGap_eq hh_meas hh_nonneg hσ hα hμ hΛ i
  have hmu_eq :
      (∫ ω, muConstraintGap P₀ (fun i ↦ pStar (h ω) i) ∂ℙ) =
      P₀ - meanPowerL1Norm ℙ h pStar :=
    integral_muConstraintGap_eq hh_meas hσ hα hμ hΛ
  rw [hlam_eq, hmu_eq]
  exact mem_subdifferential_dualFunction_of_attained hx.mem hpStar hAttain

end DualSubgradient

/-! ### Recursive Tail Waterfilling Primal-Dual Algorithm -/

section Algorithm

variable {n : ℕ} (P₀ : ℝ) (σSq α : Fin n → ℝ) (ε_t ε_μ ε_Λ : ℝ)
  (xStar : (Fin n → ℝ) → Fin n → ℝ)

/-- Single online primal-dual Tail Waterfilling iteration driven by a channel realization. -/
noncomputable def tailWaterfillingStep (prev : PrimalDualIterate n) (hv : Fin n → ℝ) :
    PrimalDualIterate n where
  t := fun i ↦ targetAscentStep (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i) ε_t
  p := fun i ↦ clampedOptimalResourcePolicy (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i)
  x := xStar prev.Λ
  μ := muDescentStep P₀ σSq hv α prev.Λ prev.t prev.μ ε_μ
  Λ := fun i ↦ lambdaDescentStep (σSq i) (hv i) (α i) (xStar prev.Λ i) prev.μ (prev.Λ i)
    (prev.t i) ε_Λ

theorem tailWaterfillingStep_def (prev : PrimalDualIterate n) (hv : Fin n → ℝ) :
    tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv =
      { t := fun i ↦ targetAscentStep (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i) ε_t
        p := fun i ↦ clampedOptimalResourcePolicy (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i)
        x := xStar prev.Λ
        μ := muDescentStep P₀ σSq hv α prev.Λ prev.t prev.μ ε_μ
        Λ := fun i ↦ lambdaDescentStep (σSq i) (hv i) (α i) (xStar prev.Λ i) prev.μ (prev.Λ i)
          (prev.t i) ε_Λ } := by rfl

@[simp, grind =] theorem tailWaterfillingStep_t (prev : PrimalDualIterate n) (hv : Fin n → ℝ)
    (i : Fin n) :
    (tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv).t i =
      targetAscentStep (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i) ε_t := by rfl

@[simp, grind =] theorem tailWaterfillingStep_p (prev : PrimalDualIterate n) (hv : Fin n → ℝ)
    (i : Fin n) :
    (tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv).p i =
      clampedOptimalResourcePolicy (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i) := by rfl

@[simp, grind =] theorem tailWaterfillingStep_x (prev : PrimalDualIterate n) (hv : Fin n → ℝ) :
    (tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv).x = xStar prev.Λ := by rfl

@[simp, grind =] theorem tailWaterfillingStep_μ (prev : PrimalDualIterate n) (hv : Fin n → ℝ) :
    (tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv).μ =
      muDescentStep P₀ σSq hv α prev.Λ prev.t prev.μ ε_μ := by rfl

@[simp, grind =] theorem tailWaterfillingStep_Λ (prev : PrimalDualIterate n) (hv : Fin n → ℝ)
    (i : Fin n) :
    (tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv).Λ i =
      lambdaDescentStep (σSq i) (hv i) (α i) (xStar prev.Λ i) prev.μ (prev.Λ i)
        (prev.t i) ε_Λ := by rfl

/-- Recursive Tail Waterfilling iterate sequence driven by channel stream `hSeq : ℕ → Fin n → ℝ`. -/
noncomputable def tailWaterfillingSeq (init : PrimalDualIterate n) (hSeq : ℕ → Fin n → ℝ) :
    ℕ → PrimalDualIterate n
  | 0 => init
  | k + 1 => tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar
      (tailWaterfillingSeq init hSeq k) (hSeq k)

theorem tailWaterfillingSeq_def (init : PrimalDualIterate n) (hSeq : ℕ → Fin n → ℝ) (k : ℕ) :
    tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq k =
      match k with
      | 0 => init
      | m + 1 => tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar
          (tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq m) (hSeq m) := by
  cases k <;> rfl

@[simp, grind =] theorem tailWaterfillingSeq_zero (init : PrimalDualIterate n)
    (hSeq : ℕ → Fin n → ℝ) :
    tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq 0 = init := by rfl

@[simp, grind =] theorem tailWaterfillingSeq_succ (init : PrimalDualIterate n)
    (hSeq : ℕ → Fin n → ℝ) (k : ℕ) :
    tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq (k + 1) =
      tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar
        (tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq k) (hSeq k) := by rfl

/-- Every positive iterate ($k \ge 1$) of `tailWaterfillingSeq` allocates nonnegative power. -/
theorem tailWaterfillingSeq_p_nonneg (init : PrimalDualIterate n) (hSeq : ℕ → Fin n → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    0 ≤ (tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq k).p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [tailWaterfillingSeq_succ, tailWaterfillingStep_p]
  exact clampedOptimalResourcePolicy_nonneg _ _ _ _ _ _

/-- Every positive iterate ($k \ge 1$) of `tailWaterfillingSeq` satisfies `IsDualFeasible`. -/
theorem tailWaterfillingSeq_isDualFeasible (init : PrimalDualIterate n) (hSeq : ℕ → Fin n → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    IsDualFeasible (tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq k).Λ
      (tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq k).μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [isDualFeasible_iff]
  exact ⟨fun _ ↦ lambdaDescentStep_nonneg _ _ _ _ _ _ _ _, muDescentStep_nonneg _ _ _ _ _ _ _ _⟩

end Algorithm

/-- Agreement of the power-allocation policy in `tailWaterfillingStep` with `optimalResourcePolicy`
for $h_i > 0$ and $t_i \ge 0$. -/
theorem tailWaterfillingStep_eq_optimalResourcePolicy {n : ℕ} {P₀ : ℝ} {σSq α : Fin n → ℝ}
    {ε_t ε_μ ε_Λ : ℝ} {xStar : (Fin n → ℝ) → Fin n → ℝ}
    {prev : PrimalDualIterate n} {hv : Fin n → ℝ}
    (hσ : ∀ i, 0 < σSq i) (hh : ∀ i, 0 < hv i) (ht : ∀ i, 0 ≤ prev.t i) :
    (tailWaterfillingStep P₀ σSq α ε_t ε_μ ε_Λ xStar prev hv).p =
      fun i ↦ optimalResourcePolicy (σSq i) (hv i) (α i) prev.μ (prev.Λ i) (prev.t i) := by
  ext i
  rw [tailWaterfillingStep_p,
    clampedOptimalResourcePolicy_eq_optimalResourcePolicy (hσ i) (hh i) (ht i)]

/-- Whenever `xStar` solves the rate subproblem over $\mathcal{X}$ for every $\Lambda$, every
positive iterate ($k \ge 1$) of `tailWaterfillingSeq` maintains $\boldsymbol{x}^k \in \mathcal{X}$.
-/
theorem tailWaterfillingSeq_x_mem {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)}
    (P₀ : ℝ) (σSq α : Fin n → ℝ) (ε_t ε_μ ε_Λ : ℝ)
    {xStar : (Fin n → ℝ) → Fin n → ℝ} (hxStar : ∀ Λ, IsRateSubproblemMaximizer f₀ X Λ (xStar Λ))
    (init : PrimalDualIterate n) (hSeq : ℕ → Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (tailWaterfillingSeq P₀ σSq α ε_t ε_μ ε_Λ xStar init hSeq k).x ∈ X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [tailWaterfillingSeq_succ, tailWaterfillingStep_x]
  exact (hxStar _).mem

end Papers.arxiv_2305_01053
