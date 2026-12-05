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
import Mathlib.Analysis.Convex.Basic

/-!
# Closed-Form Risk-Aware Resource Allocation Policy

This module formalizes Section IV-A, Equations (12)–(14), and
Theorem 1 of Gokberk Yaylali and Dionysios S. Kalogerias, *"Robust and Reliable
Stochastic Resource Allocation via Tail Waterfilling"* (`arXiv:2305.01053v1`).

For each terminal $i$, the Lagrangian policy subproblem (Equation 12)
maximizes the concave objective
$$-\mu p_i - \frac{\lambda_i}{\alpha_i}
  \left(t_i - \log\left(1 + \frac{h_i p_i}{\sigma_i^2}\right)\right)_+$$
over $p_i \ge 0$. We establish concavity of the subproblem objective, prove global optimality of
the closed-form risk-aware waterfilling policy (Theorem 1, Equation 13)
for all $\mu \ge 0$, $\lambda_i \ge 0$, and $t_i \ge 0$, provide the universally feasible clamped
policy covering all $h_i \ge 0$, $\mu \ge 0$, $\lambda_i \ge 0$, and $t_i \in \mathbb{R}$ together
with Borel measurability and the uniform bound $p_i^*(h_i) \le \lambda_i / (\mu \alpha_i)$ for
$\mu > 0$, and verify the asymptotic reduction to classical risk-neutral waterfilling (Equation 14)
as $t_i \to +\infty$ at $\alpha_i = 1$.

## Main declarations

- `Papers.arxiv_2305_01053.policySubproblemObj`: Per-user Lagrangian policy subproblem objective.
- `Papers.arxiv_2305_01053.policySubproblemVal`: Optimal value of the per-user policy subproblem
  over $p \ge 0$.
- `Papers.arxiv_2305_01053.concaveOn_policySubproblemObj`: Concavity of `policySubproblemObj` on
  $[0, \infty)$.
- `Papers.arxiv_2305_01053.policyBranchVal`: Branch threshold
  $\frac{\lambda_i}{\mu \alpha_i e^{t_i}} - \frac{\sigma_i^2}{h_i}$.
- `Papers.arxiv_2305_01053.optimalResourcePolicy`: Closed-form risk-aware resource allocation
  policy $p_i^*$.
- `Papers.arxiv_2305_01053.isGreatest_policySubproblemObj_optimalResourcePolicy`: Global maximum
  attainment of `optimalResourcePolicy` on $[0, \infty)$ for $\mu \ge 0$, $\lambda \ge 0$, and
  $t \ge 0$.
- `Papers.arxiv_2305_01053.clampedOptimalResourcePolicy`: Universally feasible clamped resource
  allocation policy valid for all $h \ge 0$, $\mu \ge 0$, $\lambda \ge 0$, and $t \in \mathbb{R}$.
- `Papers.arxiv_2305_01053.isGreatest_policySubproblemObj_clampedOptimalResourcePolicy`: Global
  optimality of `clampedOptimalResourcePolicy` on $[0, \infty)$ for all $h \ge 0$, $\mu \ge 0$,
  $\lambda \ge 0$, and $t \in \mathbb{R}$.
- `Papers.arxiv_2305_01053.isAdmissiblePolicy_clampedOptimalResourcePolicy`: Admissibility
  (pointwise nonnegativity and $\mathbb{P}$-integrability) of the multi-user clamped policy when
  $\mu > 0$.
- `Papers.arxiv_2305_01053.optimalResourcePolicy_neg_of_neg_target`: Boundary evaluation at
  $t = -\log 2 < 0$ and $\alpha = 1/2$ where the unclamped second branch is negative while
  `clampedOptimalResourcePolicy` attains the global maximum on $[0, \infty)$ at $0$.
- `Papers.arxiv_2305_01053.riskNeutralSubproblemObj`,
  `Papers.arxiv_2305_01053.riskNeutralPolicy`,
  `Papers.arxiv_2305_01053.tendsto_optimalResourcePolicy_atTop`: Classical risk-neutral
  waterfilling policy and asymptotic reduction as $t \to +\infty$ at $\alpha = 1$.
- `Papers.arxiv_2305_01053.riskNeutralPolicy_le_optimalResourcePolicy_of_branch_lt`,
  `Papers.arxiv_2305_01053.antitoneOn_waterfillingBranch_alpha`,
  `Papers.arxiv_2305_01053.strictMono_channelInversion_target`,
  `Papers.arxiv_2305_01053.antitoneOn_channelInversion_fading`,
  `Papers.arxiv_2305_01053.optimalResourcePolicy_pos_threshold_lt_riskNeutral`: Qualitative
  comparison with risk-neutral waterfilling and monotonicity in confidence level $\alpha$, rate
  target $t$, and channel fading $h$.

## Source correspondence

- `\label{eq:p_subproblem}` (Equation 12): `policySubproblemObj`, `policySubproblemVal`,
  `concaveOn_policySubproblemObj`.
- `\label{Theorem}`, `\label{eq:p_sol_full}` (Theorem 1, Equation 13): `policyBranchVal`,
  `optimalResourcePolicy`, `optimalResourcePolicy_nonneg`,
  `optimalResourcePolicy_branch_boundary_eq`, `policySubproblemObj_le_optimalResourcePolicy`,
  `isGreatest_policySubproblemObj_optimalResourcePolicy`,
  `policySubproblemVal_eq_optimalResourcePolicy`, `isGreatest_policySubproblemObj_zero_zero`,
  `clampedOptimalResourcePolicy`, `isGreatest_policySubproblemObj_clampedOptimalResourcePolicy`.
- Equation (14) (`main.tex:302-307`, Risk-neutral waterfilling reduction):
  `riskNeutralSubproblemObj`, `riskNeutralPolicy`,
  `isGreatest_riskNeutralSubproblemObj_riskNeutralPolicy`,
  `optimalResourcePolicy_eq_riskNeutralPolicy_of_lt`, `tendsto_optimalResourcePolicy_atTop`.
- Section IV-A (`main.tex:308-310`, Qualitative comparison and monotonicity of Theorem 1):
  `riskNeutralPolicy_le_optimalResourcePolicy_of_branch_lt`,
  `antitoneOn_waterfillingBranch_alpha`, `strictMono_channelInversion_target`,
  `antitoneOn_channelInversion_fading`, `optimalResourcePolicy_pos_threshold_lt_riskNeutral`.

## Formalization Notes

In Theorem 1 (Equation 13), the second branch
$\sigma_i^2 (e^{t_i} - 1) / h_i$ is written without a nonnegative projection $[\cdot]_+$. While
the optimal CVaR target for nonnegative rates satisfies $t_i \ge 0$, Equations (5), (7), and (11)
quantify over unconstrained $t_i \in \mathbb{R}$ (and primal ascent steps in Equation 17 can enter
$t_i < 0$). When $t_i < 0$ with $\sigma_i^2 > 0$, $h_i > 0$, $\alpha_i \in (0, 1)$, $\mu > 0$, and
$\lambda_i > 0$ (for instance $\sigma_i^2 = h_i = \mu = \lambda_i = 1$, $\alpha_i = 1/2$, and
$t_i = -\log 2$), the branch condition $\frac{\lambda_i}{\mu \alpha_i e^{t_i}} -
\frac{\sigma_i^2}{h_i} \ge 0$ holds while $\frac{\sigma_i^2 (e^{t_i} - 1)}{h_i} = -1/2 < 0$
violates the constraint $p_i \ge 0$ of Equation (12) (`optimalResourcePolicy_neg_of_neg_target`).
Projecting the second branch to $[\sigma_i^2 (e^{t_i} - 1) / h_i]_+$ in
`clampedOptimalResourcePolicy` restores feasibility and global optimality for all $t_i \in
\mathbb{R}$ while agreeing identically with `optimalResourcePolicy` whenever $t_i \ge 0$.
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory

/-! ### Per-User Policy Subproblem Objective -/

/-- Per-user Lagrangian policy subproblem objective:
$$-\mu p - \frac{\lambda}{\alpha}
  \max\left(t - \log\left(1 + \frac{h p}{\sigma^2}\right), 0\right).$$ -/
noncomputable def policySubproblemObj (σSq h α μ lam t p : ℝ) : ℝ :=
  -μ * p - (lam / α) * max (t - channelRate σSq p h) 0

theorem policySubproblemObj_def (σSq h α μ lam t p : ℝ) :
    policySubproblemObj σSq h α μ lam t p =
      -μ * p - (lam / α) * max (t - channelRate σSq p h) 0 := by rfl

@[simp, grind =]
theorem policySubproblemObj_apply (σSq h α μ lam t p : ℝ) :
    policySubproblemObj σSq h α μ lam t p =
      -μ * p - (lam / α) * max (t - channelRate σSq p h) 0 := by rfl

/-- Optimal value of the per-user Lagrangian policy subproblem over nonnegative power allocations
$p \in [0, \infty)$. -/
noncomputable def policySubproblemVal (σSq h α μ lam t : ℝ) : ℝ :=
  sSup (policySubproblemObj σSq h α μ lam t '' Set.Ici 0)

theorem policySubproblemVal_def (σSq h α μ lam t : ℝ) :
    policySubproblemVal σSq h α μ lam t =
      sSup (policySubproblemObj σSq h α μ lam t '' Set.Ici 0) := by rfl

@[simp, grind =]
theorem policySubproblemVal_apply (σSq h α μ lam t : ℝ) :
    policySubproblemVal σSq h α μ lam t =
      sSup (policySubproblemObj σSq h α μ lam t '' Set.Ici 0) := by rfl

/-- Concavity of `policySubproblemObj` in the allocated power $p$ on $[0, \infty)$ whenever
$\sigma^2 > 0$, $h \ge 0$, $\alpha > 0$, and $\lambda \ge 0$. -/
theorem concaveOn_policySubproblemObj {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Set.Ici 0) (policySubproblemObj σSq h α μ lam t) := by
  have hrate := concaveOn_channelRate hσ hh
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlog := hrate.2 hx hy ha hb hab
  simp only [smul_eq_mul, policySubproblemObj_apply] at hlog ⊢
  have hmax :
      max (t - channelRate σSq (a * x + b * y) h) 0 ≤
        a * max (t - channelRate σSq x h) 0 + b * max (t - channelRate σSq y h) 0 := by
    have ha_le := mul_le_mul_of_nonneg_left (le_max_left (t - channelRate σSq x h) 0) ha
    have hb_le := mul_le_mul_of_nonneg_left (le_max_left (t - channelRate σSq y h) 0) hb
    have h0x : 0 ≤ max (t - channelRate σSq x h) 0 := le_max_right _ _
    have h0y : 0 ≤ max (t - channelRate σSq y h) 0 := le_max_right _ _
    have ht_eq : t = (a + b) * t := by rw [hab, one_mul]
    exact max_le (by linarith) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hmax (div_nonneg hlam hα.le)
  linarith

/-! ### Closed-Form Optimal Resource Policy -/

/-- Branch-switching threshold $\frac{\lambda}{\mu \alpha e^t} - \frac{\sigma^2}{h}$ governing the
regime transition between risk-scaled waterfilling and channel inversion. -/
noncomputable def policyBranchVal (σSq h α μ lam t : ℝ) : ℝ :=
  lam / (μ * α * Real.exp t) - σSq / h

theorem policyBranchVal_def (σSq h α μ lam t : ℝ) :
    policyBranchVal σSq h α μ lam t = lam / (μ * α * Real.exp t) - σSq / h := by rfl

@[simp, grind =]
theorem policyBranchVal_apply (σSq h α μ lam t : ℝ) :
    policyBranchVal σSq h α μ lam t = lam / (μ * α * Real.exp t) - σSq / h := by rfl

/-- Closed-form risk-aware resource allocation policy $p_i^*(h_i, \cdot)$ solving the per-user
policy subproblem. When $\mu = 0$ and $\lambda > 0$, the extended-real ratio
$\lambda / (\mu \alpha e^t) = +\infty$ enters the channel-inversion branch $\ge 0$. -/
noncomputable def optimalResourcePolicy (σSq h α μ lam t : ℝ) : ℝ :=
  if μ = 0 ∧ lam = 0 then 0
  else if μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0 then
    max (lam / (μ * α) - σSq / h) 0
  else
    σSq * (Real.exp t - 1) / h

theorem optimalResourcePolicy_def (σSq h α μ lam t : ℝ) :
    optimalResourcePolicy σSq h α μ lam t =
      if μ = 0 ∧ lam = 0 then 0
      else if μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0 then
        max (lam / (μ * α) - σSq / h) 0
      else
        σSq * (Real.exp t - 1) / h := by rfl

@[simp, grind =]
theorem optimalResourcePolicy_apply (σSq h α μ lam t : ℝ) :
    optimalResourcePolicy σSq h α μ lam t =
      if μ = 0 ∧ lam = 0 then 0
      else if μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0 then
        max (lam / (μ * α) - σSq / h) 0
      else
        σSq * (Real.exp t - 1) / h := by rfl

/-- When both multipliers vanish ($\mu = 0, \lambda = 0$), `optimalResourcePolicy` evaluates to
zero. -/
theorem optimalResourcePolicy_zero_zero (σSq h α t : ℝ) :
    optimalResourcePolicy σSq h α 0 0 t = 0 := by simp

/-- When $\mu \ne 0$ and `policyBranchVal σSq h α μ lam t < 0`, `optimalResourcePolicy` selects
the risk-scaled waterfilling branch $\max(\lambda / (\mu \alpha) - \sigma^2 / h, 0)$. -/
theorem optimalResourcePolicy_of_branch_lt {σSq h α μ lam t : ℝ}
    (hμ : μ ≠ 0) (hlt : policyBranchVal σSq h α μ lam t < 0) :
    optimalResourcePolicy σSq h α μ lam t = max (lam / (μ * α) - σSq / h) 0 := by
  rw [optimalResourcePolicy_def]
  split_ifs with h0 hcond
  · exact absurd h0.1 hμ
  · rfl
  · exact absurd ⟨hμ, hlt⟩ hcond

/-- When $(\mu, \lambda) \ne (0, 0)$ and either $\mu = 0$ or `0 ≤ policyBranchVal σSq h α μ lam t`,
`optimalResourcePolicy` selects the channel-inversion branch $\sigma^2 (e^t - 1) / h$. -/
theorem optimalResourcePolicy_of_branch_ge {σSq h α μ lam t : ℝ}
    (hnot : ¬(μ = 0 ∧ lam = 0)) (hge : μ = 0 ∨ 0 ≤ policyBranchVal σSq h α μ lam t) :
    optimalResourcePolicy σSq h α μ lam t = σSq * (Real.exp t - 1) / h := by
  have hnot_lt : ¬(μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0) := by
    rintro ⟨hμ, hlt⟩
    rcases hge with rfl | hge'
    · exact hμ rfl
    · exact not_lt.mpr hge' hlt
  rw [optimalResourcePolicy_def]
  split_ifs
  rfl

/-- For $\sigma^2 > 0$, $h \ge 0$, and $t \ge 0$, `optimalResourcePolicy` is nonnegative. -/
theorem optimalResourcePolicy_nonneg {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    0 ≤ optimalResourcePolicy σSq h α μ lam t := by
  rw [optimalResourcePolicy_def]
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _
  · have hexp : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    positivity

/-- At the branch threshold `policyBranchVal σSq h α μ lam t = 0`, the two policy branches coincide
whenever $\sigma^2 > 0$, $h > 0$, and $t \ge 0$. -/
theorem optimalResourcePolicy_branch_boundary_eq {σSq h α μ lam t : ℝ}
    (hbranch : policyBranchVal σSq h α μ lam t = 0)
    (hσ : 0 < σSq) (hh : 0 < h) (ht : 0 ≤ t) :
    max (lam / (μ * α) - σSq / h) 0 = σSq * (Real.exp t - 1) / h := by
  rw [policyBranchVal_apply, sub_eq_zero, ← div_div] at hbranch
  have hdiv : lam / (μ * α) = σSq / h * Real.exp t :=
    (div_eq_iff (Real.exp_pos t).ne').mp hbranch
  have hdiff : lam / (μ * α) - σSq / h = σSq * (Real.exp t - 1) / h := by rw [hdiv]; ring
  have hexp : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  rw [hdiff, max_eq_left (by positivity)]

/-! ### Universal Clamped Resource Policy, Global Optimality, and Admissibility -/

/-- Universally feasible closed-form optimal resource allocation policy on $[0, \infty)$, valid for
all $h \ge 0$, $\mu \ge 0$, $\lambda \ge 0$, and $t \in \mathbb{R}$. It coincides with
`optimalResourcePolicy` whenever $\sigma^2 > 0$, $h > 0$, and $t \ge 0$, while clamping the
channel-inversion branch to $[0, \infty)$ for $t < 0$ and setting power to $0$ at $h \le 0$. -/
noncomputable def clampedOptimalResourcePolicy (σSq h α μ lam t : ℝ) : ℝ :=
  if h ≤ 0 then 0
  else if μ = 0 then
    if lam = 0 then 0 else max (σSq * (Real.exp t - 1) / h) 0
  else if policyBranchVal σSq h α μ lam t < 0 then
    max (lam / (μ * α) - σSq / h) 0
  else
    max (σSq * (Real.exp t - 1) / h) 0

theorem clampedOptimalResourcePolicy_def (σSq h α μ lam t : ℝ) :
    clampedOptimalResourcePolicy σSq h α μ lam t =
      if h ≤ 0 then 0
      else if μ = 0 then
        if lam = 0 then 0 else max (σSq * (Real.exp t - 1) / h) 0
      else if policyBranchVal σSq h α μ lam t < 0 then
        max (lam / (μ * α) - σSq / h) 0
      else
        max (σSq * (Real.exp t - 1) / h) 0 := by
  rfl

@[simp, grind =]
theorem clampedOptimalResourcePolicy_apply (σSq h α μ lam t : ℝ) :
    clampedOptimalResourcePolicy σSq h α μ lam t =
      if h ≤ 0 then 0
      else if μ = 0 then
        if lam = 0 then 0 else max (σSq * (Real.exp t - 1) / h) 0
      else if policyBranchVal σSq h α μ lam t < 0 then
        max (lam / (μ * α) - σSq / h) 0
      else
        max (σSq * (Real.exp t - 1) / h) 0 := by
  rfl

/-- `clampedOptimalResourcePolicy` is nonnegative for all parameter values. -/
theorem clampedOptimalResourcePolicy_nonneg (σSq h α μ lam t : ℝ) :
    0 ≤ clampedOptimalResourcePolicy σSq h α μ lam t := by
  rw [clampedOptimalResourcePolicy_def]
  repeat' split_ifs <;> positivity

/-- Whenever $\sigma^2 > 0$, $h > 0$, and $t \ge 0$, `clampedOptimalResourcePolicy` coincides with
`optimalResourcePolicy` for all $\mu, \lambda \in \mathbb{R}$. -/
theorem clampedOptimalResourcePolicy_eq_optimalResourcePolicy {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (ht : 0 ≤ t) :
    clampedOptimalResourcePolicy σSq h α μ lam t =
      optimalResourcePolicy σSq h α μ lam t := by
  have hnot_le : ¬h ≤ 0 := not_le.mpr hh
  have hexp : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have hkink : 0 ≤ σSq * (Real.exp t - 1) / h := by positivity
  rw [clampedOptimalResourcePolicy_def, optimalResourcePolicy_def]
  by_cases hμ : μ = 0
  · subst hμ
    by_cases hlam : lam = 0 <;> simp [hnot_le, hlam, max_eq_left hkink]
  · by_cases hlt : policyBranchVal σSq h α μ lam t < 0
    · have h0 : ¬(μ = 0 ∧ lam = 0) := fun hc ↦ hμ hc.1
      have hc : μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0 := ⟨hμ, hlt⟩
      split_ifs
      rfl
    · have h0 : ¬(μ = 0 ∧ lam = 0) := fun hc ↦ hμ hc.1
      have hc : ¬(μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0) := fun h' ↦ hlt h'.2
      split_ifs
      exact max_eq_left hkink

/-- Uniform upper bound $p_i^*(h) \le \frac{\lambda}{\mu \alpha}$ across all channel realizations
$h \in \mathbb{R}$ whenever $\sigma^2 > 0$, $\alpha > 0$, $\mu > 0$, and $\lambda \ge 0$. -/
theorem clampedOptimalResourcePolicy_le_div {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    clampedOptimalResourcePolicy σSq h α μ lam t ≤ lam / (μ * α) := by
  have hbound_nonneg : 0 ≤ lam / (μ * α) := by positivity
  rw [clampedOptimalResourcePolicy_def]
  split_ifs with hh hμ0 hlam0 hbranch
  · exact hbound_nonneg
  · exact absurd hμ0 hμ.ne'
  · exact absurd hμ0 hμ.ne'
  · have hh_pos : 0 < h := not_le.mp hh
    have hdiv_pos : 0 ≤ σSq / h := by positivity
    exact max_le (by linarith) hbound_nonneg
  · have hh_pos : 0 < h := not_le.mp hh
    push Not at hbranch
    refine max_le ?_ hbound_nonneg
    by_cases ht : t ≤ 0
    · have hexp : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
      have hneg : σSq * (Real.exp t - 1) / h ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ.le hexp) hh_pos.le
      linarith
    · push Not at ht
      rw [policyBranchVal_apply, sub_nonneg] at hbranch
      have hratio : σSq / h ≤ lam / (μ * α * Real.exp t) := hbranch
      have hexp_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
      calc σSq * (Real.exp t - 1) / h
          = (σSq / h) * (Real.exp t - 1) := by ring
        _ ≤ (lam / (μ * α * Real.exp t)) * (Real.exp t - 1) :=
          mul_le_mul_of_nonneg_right hratio hexp_pos.le
        _ = (lam / (μ * α)) * ((Real.exp t - 1) / Real.exp t) := by ring
        _ ≤ (lam / (μ * α)) * 1 := by
          apply mul_le_mul_of_nonneg_left _ hbound_nonneg
          rw [div_le_one (Real.exp_pos t)]
          linarith
        _ = lam / (μ * α) := mul_one _

/-- Borel measurability of `h ↦ clampedOptimalResourcePolicy σSq h α μ lam t`. -/
theorem measurable_clampedOptimalResourcePolicy (σSq α μ lam t : ℝ) :
    Measurable (fun h ↦ clampedOptimalResourcePolicy σSq h α μ lam t) := by
  have hbranch_meas : Measurable (fun h : ℝ ↦ policyBranchVal σSq h α μ lam t) :=
    measurable_const.sub (measurable_const.div measurable_id)
  have h1_meas : Measurable (fun h : ℝ ↦ max (lam / (μ * α) - σSq / h) 0) :=
    (measurable_const.sub (measurable_const.div measurable_id)).max measurable_const
  have h2_meas : Measurable (fun h : ℝ ↦ max (σSq * (Real.exp t - 1) / h) 0) :=
    ((measurable_const.div measurable_id)).max measurable_const
  have dinner : Measurable (fun h : ℝ ↦
      if policyBranchVal σSq h α μ lam t < 0 then max (lam / (μ * α) - σSq / h) 0
      else max (σSq * (Real.exp t - 1) / h) 0) :=
    Measurable.ite (measurableSet_lt hbranch_meas measurable_const) h1_meas h2_meas
  have dmu : Measurable (fun h : ℝ ↦
      if μ = 0 then (if lam = 0 then (0 : ℝ) else max (σSq * (Real.exp t - 1) / h) 0)
      else if policyBranchVal σSq h α μ lam t < 0 then max (lam / (μ * α) - σSq / h) 0
      else max (σSq * (Real.exp t - 1) / h) 0) := by
    by_cases hμ : μ = 0
    · by_cases hlam : lam = 0 <;> simp [hμ, hlam, measurable_const, h2_meas]
    · simpa [hμ] using dinner
  exact Measurable.ite measurableSet_Iic measurable_const dmu

/-- On any finite measure space $(\Omega, \mathbb{P})$ with a.e.-measurable channel fading
$\boldsymbol{h}$, the multi-user clamped policy induced by $\mu > 0$, $\Lambda \succeq 0$,
$\boldsymbol{\alpha} \succ 0$, and $\boldsymbol{\sigma}^2 \succ 0$ is admissible
(`IsAdmissiblePolicy`). -/
theorem isAdmissiblePolicy_clampedOptimalResourcePolicy
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} (hh : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ)
    {σSq α Λ t : Fin n → ℝ} {μ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i) (hμ : 0 < μ) (hΛ : ∀ i, 0 ≤ Λ i) :
    IsAdmissiblePolicy ℙ h
      (fun hv i ↦ clampedOptimalResourcePolicy (σSq i) (hv i) (α i) μ (Λ i) (t i)) := by
  rw [isAdmissiblePolicy_iff]
  refine ⟨fun hv i ↦ clampedOptimalResourcePolicy_nonneg _ _ _ _ _ _, fun i ↦ ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ clampedOptimalResourcePolicy (σSq i) (h ω i) (α i) μ (Λ i) (t i)) ℙ :=
    (measurable_clampedOptimalResourcePolicy (σSq i) (α i) μ (Λ i) (t i)).comp_aemeasurable
      (hh i) |>.aestronglyMeasurable
  refine Integrable.mono' (integrable_const (Λ i / (μ * α i))) hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (clampedOptimalResourcePolicy_nonneg _ _ _ _ _ _)]
  exact clampedOptimalResourcePolicy_le_div (hσ i) (hα i) hμ (hΛ i)

private lemma log_ratio_sub_le {σSq h p q : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.log (1 + h * p / σSq) - Real.log (1 + h * q / σSq) ≤
      (h / σSq) * (p - q) / (1 + h * q / σSq) := by
  have hp1 : 0 < 1 + h * p / σSq := by positivity
  have hq1 : 0 < 1 + h * q / σSq := by positivity
  rw [← Real.log_div hp1.ne' hq1.ne']
  have hlog : Real.log ((1 + h * p / σSq) / (1 + h * q / σSq)) ≤
      (1 + h * p / σSq) / (1 + h * q / σSq) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp1 hq1)
  have h_eq :
      (1 + h * p / σSq) / (1 + h * q / σSq) - 1 =
        (h / σSq) * (p - q) / (1 + h * q / σSq) := by
    rw [div_sub_one hq1.ne']
    ring
  linarith

private lemma max_target_sub_log_eq_zero_of_kink_le {σSq h t p : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hp : max (σSq * (Real.exp t - 1) / h) 0 ≤ p) :
    max (t - Real.log (1 + h * p / σSq)) 0 = 0 := by
  have hp0 : 0 ≤ p := le_trans (le_max_right _ _) hp
  have hp_kink : σSq * (Real.exp t - 1) / h ≤ p := le_trans (le_max_left _ _) hp
  have hexp_le : Real.exp t ≤ 1 + h * p / σSq := by
    have h1 : σSq * (Real.exp t - 1) ≤ p * h := (div_le_iff₀ hh).mp hp_kink
    have h2 : Real.exp t - 1 ≤ h * p / σSq := by
      rw [le_div_iff₀ hσ]
      linarith
    linarith
  have hlog : t ≤ Real.log (1 + h * p / σSq) := by
    rw [← Real.log_exp t]
    exact Real.log_le_log (Real.exp_pos t) hexp_le
  exact max_eq_right (sub_nonpos.mpr hlog)

/-- For all $\sigma^2 > 0$, $h \ge 0$, $\alpha > 0$, $\mu \ge 0$, $\lambda \ge 0$, $t \in
\mathbb{R}$, and every feasible power $p \ge 0$, `clampedOptimalResourcePolicy` achieves at least
as large a subproblem objective value as $p$. -/
theorem policySubproblemObj_le_clampedOptimalResourcePolicy {σSq h α μ lam t p : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hp : 0 ≤ p) :
    policySubproblemObj σSq h α μ lam t p ≤
      policySubproblemObj σSq h α μ lam t (clampedOptimalResourcePolicy σSq h α μ lam t) := by
  have hcoef : 0 ≤ lam / α := div_nonneg hlam hα.le
  rcases hh.eq_or_lt with rfl | hh_pos
  · have h0 : clampedOptimalResourcePolicy σSq 0 α μ lam t = 0 := by
      simp
    rw [h0, policySubproblemObj_apply, policySubproblemObj_apply, channelRate_zero_right,
      channelRate_zero_right]
    have hμp : 0 ≤ μ * p := mul_nonneg hμ hp
    linarith
  have hnot_le : ¬h ≤ 0 := not_le.mpr hh_pos
  rw [clampedOptimalResourcePolicy_def]
  simp only [hnot_le, ↓reduceIte]
  split_ifs with hμ0 hlam0 hbranch
  · subst hμ0 hlam0
    simp
  · subst hμ0
    have hmax0 :
        max (t - Real.log (1 + h * max (σSq * (Real.exp t - 1) / h) 0 / σSq)) 0 = 0 :=
      max_target_sub_log_eq_zero_of_kink_le hσ hh_pos le_rfl
    rw [policySubproblemObj_apply, policySubproblemObj_apply, channelRate_apply, channelRate_apply,
      hmax0]
    have hmax_nonneg : 0 ≤ max (t - Real.log (1 + h * p / σSq)) 0 := le_max_right _ _
    have hprod : 0 ≤ (lam / α) * max (t - Real.log (1 + h * p / σSq)) 0 :=
      mul_nonneg hcoef hmax_nonneg
    linarith
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    by_cases hwater : lam / (μ * α) - σSq / h ≤ 0
    · have hmax_eq : max (lam / (μ * α) - σSq / h) 0 = 0 := max_eq_right hwater
      rw [hmax_eq]
      simp only [policySubproblemObj_apply, channelRate_apply, mul_zero, add_zero, zero_div,
        Real.log_one, sub_zero]
      by_cases ht : t ≤ 0
      · rw [max_eq_right ht]
        have hmax_nonneg : 0 ≤ max (t - Real.log (1 + h * p / σSq)) 0 := le_max_right _ _
        have hprod : 0 ≤ (lam / α) * max (t - Real.log (1 + h * p / σSq)) 0 :=
          mul_nonneg hcoef hmax_nonneg
        have hμp : 0 ≤ μ * p := mul_nonneg hμ hp
        linarith
      · push Not at ht
        rw [max_eq_left ht.le]
        have hlog0 : Real.log (1 + h * p / σSq) ≤ (h / σSq) * p := by
          simpa using log_ratio_sub_le hσ hh_pos hp le_rfl
        have h_cross : lam * h ≤ σSq * (μ * α) :=
          (div_le_div_iff₀ (mul_pos hμ_pos hα) hh_pos).mp (sub_nonpos.mp hwater)
        have h_slope : (lam / α) * (h / σSq) ≤ μ := by
          rw [div_mul_div_comm, div_le_iff₀ (mul_pos hα hσ)]
          linarith
        have h_mul_p : (lam / α) * ((h / σSq) * p) ≤ μ * p := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h_slope hp
        have h_log_mul : (lam / α) * Real.log (1 + h * p / σSq) ≤ μ * p :=
          le_trans (mul_le_mul_of_nonneg_left hlog0 hcoef) h_mul_p
        have h_max_ge :
            (lam / α) * (t - Real.log (1 + h * p / σSq)) ≤
              (lam / α) * max (t - Real.log (1 + h * p / σSq)) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef
        linarith
    · push Not at hwater
      set q := lam / (μ * α) - σSq / h
      have hmax_eq : max (lam / (μ * α) - σSq / h) 0 = q := max_eq_left hwater.le
      rw [hmax_eq]
      have hlam_pos : 0 < lam := by
        have h1 : σSq / h < lam / (μ * α) := sub_pos.mp hwater
        have h2 : 0 < lam / (μ * α) := lt_trans (div_pos hσ hh_pos) h1
        exact (div_pos_iff_of_pos_right (mul_pos hμ_pos hα)).mp h2
      have h1q : 1 + h * q / σSq = (h * lam) / (σSq * (μ * α)) := by
        dsimp [q]
        have hσ_ne : σSq ≠ 0 := hσ.ne'
        have hh_ne : h ≠ 0 := hh_pos.ne'
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        have hα_ne : α ≠ 0 := hα.ne'
        field_simp
        ring
      have h1q_pos : 0 < 1 + h * q / σSq := by positivity
      have h1q_lt_exp : 1 + h * q / σSq < Real.exp t := by
        rw [policyBranchVal_apply, sub_lt_zero] at hbranch
        have h_cross : lam * h < σSq * (μ * α * Real.exp t) :=
          (div_lt_div_iff₀ (mul_pos (mul_pos hμ_pos hα) (Real.exp_pos t)) hh_pos).mp hbranch
        rw [h1q, div_lt_iff₀ (mul_pos hσ (mul_pos hμ_pos hα))]
        linarith
      have hlog_q_lt : Real.log (1 + h * q / σSq) < t := by
        rw [← Real.log_exp t]
        exact Real.log_lt_log h1q_pos h1q_lt_exp
      have hmax_q : max (t - Real.log (1 + h * q / σSq)) 0 = t - Real.log (1 + h * q / σSq) :=
        max_eq_left (sub_nonneg.mpr hlog_q_lt.le)
      rw [policySubproblemObj_apply, policySubproblemObj_apply, channelRate_apply,
        channelRate_apply, hmax_q]
      have hlog_diff := log_ratio_sub_le hσ hh_pos hp hwater.le
      have h_mul_diff :
          (lam / α) * (Real.log (1 + h * p / σSq) - Real.log (1 + h * q / σSq)) ≤
            (lam / α) * ((h / σSq) * (p - q) / (1 + h * q / σSq)) :=
        mul_le_mul_of_nonneg_left hlog_diff hcoef
      have h_cancel :
          (lam / α) * ((h / σSq) * (p - q) / (1 + h * q / σSq)) = μ * (p - q) := by
        rw [h1q]
        have hσ_ne : σSq ≠ 0 := hσ.ne'
        have hh_ne : h ≠ 0 := hh_pos.ne'
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        have hα_ne : α ≠ 0 := hα.ne'
        have hlam_ne : lam ≠ 0 := hlam_pos.ne'
        field_simp
      have h_max_ge :
          (lam / α) * (t - Real.log (1 + h * p / σSq)) ≤
            (lam / α) * max (t - Real.log (1 + h * p / σSq)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef
      linarith
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    push Not at hbranch
    set q := max (σSq * (Real.exp t - 1) / h) 0
    have hq_nonneg : 0 ≤ q := le_max_right _ _
    have hmax_q : max (t - Real.log (1 + h * q / σSq)) 0 = 0 :=
      max_target_sub_log_eq_zero_of_kink_le hσ hh_pos le_rfl
    by_cases hpq : q ≤ p
    · have hmax_p : max (t - Real.log (1 + h * p / σSq)) 0 = 0 :=
        max_target_sub_log_eq_zero_of_kink_le hσ hh_pos hpq
      rw [policySubproblemObj_apply, policySubproblemObj_apply, channelRate_apply,
        channelRate_apply, hmax_p, hmax_q]
      have : μ * q ≤ μ * p := mul_le_mul_of_nonneg_left hpq hμ
      linarith
    · push Not at hpq
      have hq_pos : 0 < q := lt_of_le_of_lt hp hpq
      have hkink_pos : 0 < σSq * (Real.exp t - 1) / h := by
        by_contra hle
        push Not at hle
        have : q = 0 := max_eq_right hle
        linarith
      have hq_eq : q = σSq * (Real.exp t - 1) / h := max_eq_left hkink_pos.le
      have h1q : 1 + h * q / σSq = Real.exp t := by
        rw [hq_eq]
        have hσ_ne : σSq ≠ 0 := hσ.ne'
        have hh_ne : h ≠ 0 := hh_pos.ne'
        field_simp
        ring
      have hlog_q : Real.log (1 + h * q / σSq) = t := by
        rw [h1q, Real.log_exp]
      have hlog_diff := log_ratio_sub_le hσ hh_pos hp hq_nonneg
      rw [hlog_q, h1q] at hlog_diff
      have h_mul_diff :
          (lam / α) * (Real.log (1 + h * p / σSq) - t) ≤
            (lam / α) * ((h / σSq) * (p - q) / Real.exp t) :=
        mul_le_mul_of_nonneg_left hlog_diff hcoef
      have h_cross : σSq * (μ * α * Real.exp t) ≤ lam * h := by
        rw [policyBranchVal_apply, sub_nonneg] at hbranch
        exact (div_le_div_iff₀ hh_pos (mul_pos (mul_pos hμ_pos hα) (Real.exp_pos t))).mp hbranch
      have h_mu_le : μ ≤ (lam / α) * ((h / σSq) / Real.exp t) := by
        have h_denom : 0 < α * (σSq * Real.exp t) :=
          mul_pos hα (mul_pos hσ (Real.exp_pos t))
        have h_eq :
            (lam / α) * ((h / σSq) / Real.exp t) = (lam * h) / (α * (σSq * Real.exp t)) := by
          ring
        rw [h_eq, le_div_iff₀ h_denom]
        linarith
      have h_slope_pq :
          (lam / α) * ((h / σSq) * (p - q) / Real.exp t) ≤ μ * (p - q) := by
        have h_re :
            (lam / α) * ((h / σSq) * (p - q) / Real.exp t) =
              ((lam / α) * ((h / σSq) / Real.exp t)) * (p - q) := by
          ring
        rw [h_re]
        exact mul_le_mul_of_nonpos_right h_mu_le (sub_nonpos.mpr hpq.le)
      rw [policySubproblemObj_apply, policySubproblemObj_apply, channelRate_apply,
        channelRate_apply, hmax_q]
      have h_max_ge :
          (lam / α) * (t - Real.log (1 + h * p / σSq)) ≤
            (lam / α) * max (t - Real.log (1 + h * p / σSq)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef
      linarith

/-- `clampedOptimalResourcePolicy` attains the global maximum of `policySubproblemObj` over
$p \in [0, \infty)$ for all $\sigma^2 > 0$, $h \ge 0$, $\alpha > 0$, $\mu \ge 0$, $\lambda \ge 0$,
and $t \in \mathbb{R}$. -/
theorem isGreatest_policySubproblemObj_clampedOptimalResourcePolicy {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    IsGreatest (policySubproblemObj σSq h α μ lam t '' Set.Ici 0)
      (policySubproblemObj σSq h α μ lam t
        (clampedOptimalResourcePolicy σSq h α μ lam t)) := by
  refine ⟨⟨clampedOptimalResourcePolicy σSq h α μ lam t,
    clampedOptimalResourcePolicy_nonneg σSq h α μ lam t, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact policySubproblemObj_le_clampedOptimalResourcePolicy hσ hh hα hμ hlam hp

/-- The optimal value `policySubproblemVal` equals `policySubproblemObj` evaluated at
`clampedOptimalResourcePolicy` for all $\sigma^2 > 0$, $h \ge 0$, $\alpha > 0$, $\mu \ge 0$,
$\lambda \ge 0$, and $t \in \mathbb{R}$. -/
theorem policySubproblemVal_eq_clampedOptimalResourcePolicy {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    policySubproblemVal σSq h α μ lam t =
      policySubproblemObj σSq h α μ lam t (clampedOptimalResourcePolicy σSq h α μ lam t) :=
  (isGreatest_policySubproblemObj_clampedOptimalResourcePolicy hσ hh hα hμ hlam).csSup_eq

/-- For $\sigma^2 > 0$, $h > 0$, $\alpha > 0$, $\mu \ge 0$, $\lambda \ge 0$, and $t \ge 0$,
`optimalResourcePolicy` maximizes `policySubproblemObj` over all $p \ge 0$. -/
theorem policySubproblemObj_le_optimalResourcePolicy {σSq h α μ lam t p : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (hp : 0 ≤ p) :
    policySubproblemObj σSq h α μ lam t p ≤
      policySubproblemObj σSq h α μ lam t (optimalResourcePolicy σSq h α μ lam t) := by
  rw [← clampedOptimalResourcePolicy_eq_optimalResourcePolicy hσ hh ht]
  exact policySubproblemObj_le_clampedOptimalResourcePolicy hσ hh.le hα hμ hlam hp

/-- For $\sigma^2 > 0$, $h > 0$, $\alpha > 0$, $\mu \ge 0$, $\lambda \ge 0$, and $t \ge 0$,
`optimalResourcePolicy` attains the greatest value of `policySubproblemObj` over $[0, \infty)$. -/
theorem isGreatest_policySubproblemObj_optimalResourcePolicy {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    IsGreatest (policySubproblemObj σSq h α μ lam t '' Set.Ici 0)
      (policySubproblemObj σSq h α μ lam t (optimalResourcePolicy σSq h α μ lam t)) := by
  rw [← clampedOptimalResourcePolicy_eq_optimalResourcePolicy hσ hh ht]
  exact isGreatest_policySubproblemObj_clampedOptimalResourcePolicy hσ hh.le hα hμ hlam

/-- For $\sigma^2 > 0$, $h > 0$, $\alpha > 0$, $\mu \ge 0$, $\lambda \ge 0$, and $t \ge 0$, the
supremum `policySubproblemVal` is attained by `optimalResourcePolicy`. -/
theorem policySubproblemVal_eq_optimalResourcePolicy {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    policySubproblemVal σSq h α μ lam t =
      policySubproblemObj σSq h α μ lam t (optimalResourcePolicy σSq h α μ lam t) :=
  (isGreatest_policySubproblemObj_optimalResourcePolicy hσ hh hα hμ hlam ht).csSup_eq

/-- When $\mu = 0$ and $\lambda = 0$, choosing $p^* = 0$ attains the global maximum of
`policySubproblemObj` over $[0, \infty)$. -/
theorem isGreatest_policySubproblemObj_zero_zero (σSq h α t : ℝ) :
    IsGreatest (policySubproblemObj σSq h α 0 0 t '' Set.Ici 0)
      (policySubproblemObj σSq h α 0 0 t 0) := by
  refine ⟨⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  simp

/-! ### Negative-Target Boundary Counterexample (`t < 0`) -/

/-- At $\sigma^2 = h = \mu = \lambda = 1$, $\alpha = 1/2 \in (0, 1)$, and $t = -\log 2 < 0$, the
branch indicator is `policyBranchVal 1 1 (1 / 2) 1 1 (-Real.log 2) = 3 ≥ 0`, so the unclamped
channel-inversion branch evaluates to `-1 / 2 < 0` (violating $p \ge 0$), whereas
`clampedOptimalResourcePolicy` evaluates to `0` and attains the global maximum on $[0, \infty)$. -/
theorem optimalResourcePolicy_neg_of_neg_target :
    policyBranchVal 1 1 (1 / 2) 1 1 (-Real.log 2) = 3 ∧
      optimalResourcePolicy 1 1 (1 / 2) 1 1 (-Real.log 2) = -1 / 2 ∧
      optimalResourcePolicy 1 1 (1 / 2) 1 1 (-Real.log 2) < 0 ∧
      clampedOptimalResourcePolicy 1 1 (1 / 2) 1 1 (-Real.log 2) = 0 ∧
      IsGreatest (policySubproblemObj 1 1 (1 / 2) 1 1 (-Real.log 2) '' Set.Ici 0)
        (policySubproblemObj 1 1 (1 / 2) 1 1 (-Real.log 2)
          (clampedOptimalResourcePolicy 1 1 (1 / 2) 1 1 (-Real.log 2))) := by
  have hexp : Real.exp (-Real.log 2) = 2⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hbranch : policyBranchVal 1 1 (1 / 2) 1 1 (-Real.log 2) = 3 := by
    rw [policyBranchVal_apply, hexp]; norm_num
  have hopt : optimalResourcePolicy 1 1 (1 / 2) 1 1 (-Real.log 2) = -1 / 2 := by
    rw [optimalResourcePolicy_def, hbranch]; simp [hexp]; norm_num
  have hclamp : clampedOptimalResourcePolicy 1 1 (1 / 2) 1 1 (-Real.log 2) = 0 := by
    rw [clampedOptimalResourcePolicy_def, hbranch]; simp [hexp]; norm_num
  exact ⟨hbranch, hopt, by linarith, hclamp,
    isGreatest_policySubproblemObj_clampedOptimalResourcePolicy
      zero_lt_one zero_le_one (by norm_num) zero_le_one zero_le_one⟩

/-! ### Classical Risk-Neutral Waterfilling Policy and Asymptotic Reduction -/

/-- Classical ergodic (risk-neutral) per-user Lagrangian subproblem objective:
$$-\mu p + \lambda \log\left(1 + \frac{h p}{\sigma^2}\right).$$ -/
noncomputable def riskNeutralSubproblemObj (σSq h μ lam p : ℝ) : ℝ :=
  -μ * p + lam * channelRate σSq p h

theorem riskNeutralSubproblemObj_def (σSq h μ lam p : ℝ) :
    riskNeutralSubproblemObj σSq h μ lam p = -μ * p + lam * channelRate σSq p h := by
  rfl

@[simp, grind =]
theorem riskNeutralSubproblemObj_apply (σSq h μ lam p : ℝ) :
    riskNeutralSubproblemObj σSq h μ lam p = -μ * p + lam * channelRate σSq p h := by
  rfl

/-- Classical risk-neutral waterfilling power allocation policy
$p_i^N(h_i, \cdot) = \max(\lambda_i / \mu - \sigma_i^2 / h_i, 0)$. -/
noncomputable def riskNeutralPolicy (σSq h μ lam : ℝ) : ℝ :=
  max (lam / μ - σSq / h) 0

theorem riskNeutralPolicy_def (σSq h μ lam : ℝ) :
    riskNeutralPolicy σSq h μ lam = max (lam / μ - σSq / h) 0 := by
  rfl

@[simp, grind =]
theorem riskNeutralPolicy_apply (σSq h μ lam : ℝ) :
    riskNeutralPolicy σSq h μ lam = max (lam / μ - σSq / h) 0 := by
  rfl

/-- Nonnegativity of `riskNeutralPolicy`. -/
theorem riskNeutralPolicy_nonneg (σSq h μ lam : ℝ) :
    0 ≤ riskNeutralPolicy σSq h μ lam :=
  le_max_right _ _

/-- `riskNeutralPolicy` attains the global maximum of `riskNeutralSubproblemObj` over $[0, \infty)$
whenever $\sigma^2 > 0$, $h > 0$, $\mu > 0$, and $\lambda \ge 0$. -/
theorem isGreatest_riskNeutralSubproblemObj_riskNeutralPolicy {σSq h μ lam : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    IsGreatest (riskNeutralSubproblemObj σSq h μ lam '' Set.Ici 0)
      (riskNeutralSubproblemObj σSq h μ lam (riskNeutralPolicy σSq h μ lam)) := by
  refine ⟨⟨riskNeutralPolicy σSq h μ lam, riskNeutralPolicy_nonneg σSq h μ lam, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  simp only [Set.mem_Ici] at hp
  rw [riskNeutralPolicy_def]
  by_cases hwater : lam / μ - σSq / h ≤ 0
  · rw [max_eq_right hwater, riskNeutralSubproblemObj_apply, riskNeutralSubproblemObj_apply,
      channelRate_zero_left, channelRate_apply, mul_zero, mul_zero, add_zero]
    have hlog0 : Real.log (1 + h * p / σSq) ≤ (h / σSq) * p := by
      simpa using log_ratio_sub_le hσ hh hp le_rfl
    have h_cross : lam * h ≤ σSq * μ :=
      (div_le_div_iff₀ hμ hh).mp (sub_nonpos.mp hwater)
    have h_slope : lam * (h / σSq) ≤ μ := by
      rw [mul_div_assoc', div_le_iff₀ hσ]; linarith
    have h_mul_p : lam * ((h / σSq) * p) ≤ μ * p := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_slope hp
    have h_log_mul : lam * Real.log (1 + h * p / σSq) ≤ μ * p :=
      le_trans (mul_le_mul_of_nonneg_left hlog0 hlam) h_mul_p
    linarith
  · push Not at hwater
    set q := lam / μ - σSq / h
    rw [max_eq_left hwater.le, riskNeutralSubproblemObj_apply, riskNeutralSubproblemObj_apply,
      channelRate_apply, channelRate_apply]
    have hlam_pos : 0 < lam :=
      (div_pos_iff_of_pos_right hμ).mp (lt_trans (div_pos hσ hh) (sub_pos.mp hwater))
    have h1q : 1 + h * q / σSq = (h * lam) / (σSq * μ) := by
      dsimp [q]
      have := hσ.ne'; have := hh.ne'; have := hμ.ne'
      field_simp; ring
    have h_mul_diff := mul_le_mul_of_nonneg_left (log_ratio_sub_le hσ hh hp hwater.le) hlam
    have h_cancel :
        lam * ((h / σSq) * (p - q) / (1 + h * q / σSq)) = μ * (p - q) := by
      rw [h1q]
      have := hσ.ne'; have := hh.ne'; have := hμ.ne'; have := hlam_pos.ne'
      field_simp
    linarith

/-- At $\alpha = 1$, whenever $\mu > 0$ and $\frac{\lambda}{\mu e^t} < \frac{\sigma^2}{h}$,
`optimalResourcePolicy` coincides with `riskNeutralPolicy`. -/
theorem optimalResourcePolicy_eq_riskNeutralPolicy_of_lt {σSq h μ lam t : ℝ}
    (hμ : 0 < μ) (hlt : lam / (μ * Real.exp t) < σSq / h) :
    optimalResourcePolicy σSq h 1 μ lam t = riskNeutralPolicy σSq h μ lam := by
  have hbranch : policyBranchVal σSq h 1 μ lam t < 0 := by
    rw [policyBranchVal_apply, mul_one, sub_lt_zero]
    exact hlt
  rw [optimalResourcePolicy_of_branch_lt hμ.ne' hbranch, mul_one, riskNeutralPolicy_def]

/-- Setting $\alpha = 1$ and sending the threshold $t \to +\infty$ reduces `optimalResourcePolicy`
to the classical risk-neutral waterfilling policy `riskNeutralPolicy`. -/
theorem tendsto_optimalResourcePolicy_atTop {σSq h μ lam : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hμ : 0 < μ) :
    Filter.Tendsto (fun t ↦ optimalResourcePolicy σSq h 1 μ lam t)
      Filter.atTop (nhds (riskNeutralPolicy σSq h μ lam)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨Real.log (max (lam * h / (μ * σSq)) 0 + 1), fun t ht ↦ ?_⟩
  symm
  refine optimalResourcePolicy_eq_riskNeutralPolicy_of_lt hμ ?_
  have hpos : 0 < max (lam * h / (μ * σSq)) 0 + 1 := by positivity
  have hexp_ge : max (lam * h / (μ * σSq)) 0 + 1 ≤ Real.exp t := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr ht
  have hexp_gt : lam * h / (μ * σSq) < Real.exp t := by
    have : lam * h / (μ * σSq) ≤ max (lam * h / (μ * σSq)) 0 := le_max_left _ _
    linarith
  rw [div_lt_div_iff₀ (mul_pos hμ (Real.exp_pos t)) hh]
  have h1 : lam * h < Real.exp t * (μ * σSq) := (div_lt_iff₀ (mul_pos hμ hσ)).mp hexp_gt
  linarith

/-! ### Qualitative Comparison and Monotonicity Properties -/

/-- On the risk-scaled waterfilling branch (`policyBranchVal < 0`) with confidence level
$\alpha \in (0, 1]$, $\mu > 0$, and $\lambda \ge 0$, the risk-aware policy allocates at least as
much power as classical risk-neutral waterfilling. -/
theorem riskNeutralPolicy_le_optimalResourcePolicy_of_branch_lt {σSq h α μ lam t : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hlt : policyBranchVal σSq h α μ lam t < 0) :
    riskNeutralPolicy σSq h μ lam ≤ optimalResourcePolicy σSq h α μ lam t := by
  rw [optimalResourcePolicy_of_branch_lt hμ.ne' hlt, riskNeutralPolicy_def]
  refine max_le_max_right 0 (sub_le_sub_right ?_ _)
  exact div_le_div_of_nonneg_left hlam (mul_pos hμ hα) (mul_le_of_le_one_right hμ.le hα1)

/-- For $\mu > 0$ and $\lambda \ge 0$, the waterfilling branch
$\alpha \mapsto \max(\lambda / (\mu \alpha) - \sigma^2 / h, 0)$ is antitone on $(0, \infty)$:
decreasing the confidence level $\alpha$ allocates power more aggressively. -/
theorem antitoneOn_waterfillingBranch_alpha {σSq h μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    AntitoneOn (fun α ↦ max (lam / (μ * α) - σSq / h) 0) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hle
  simp only [Set.mem_Ioi] at hα₁ hα₂
  refine max_le_max_right 0 (sub_le_sub_right ?_ _)
  exact div_le_div_of_nonneg_left hlam (mul_pos hμ hα₁) (mul_le_mul_of_nonneg_left hle hμ.le)

/-- For $\sigma^2 > 0$ and $h > 0$, the channel-inversion branch
$t \mapsto \sigma^2 (e^t - 1) / h$ is strictly increasing in the rate target $t$. -/
theorem strictMono_channelInversion_target {σSq h : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) :
    StrictMono (fun t ↦ σSq * (Real.exp t - 1) / h) := by
  intro t₁ t₂ hlt
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hlt) 1) hσ) hh

/-- For $\sigma^2 > 0$ and $t \ge 0$, the channel-inversion branch
$h \mapsto \sigma^2 (e^t - 1) / h$ is antitone on $(0, \infty)$: more power is allocated to more
severely faded channels (smaller $h > 0$). -/
theorem antitoneOn_channelInversion_fading {σSq t : ℝ}
    (hσ : 0 < σSq) (ht : 0 ≤ t) :
    AntitoneOn (fun h ↦ σSq * (Real.exp t - 1) / h) (Set.Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  simp only [Set.mem_Ioi] at hh₁ hh₂
  have hnum : 0 ≤ σSq * (Real.exp t - 1) :=
    mul_nonneg hσ.le (sub_nonneg.mpr (Real.one_le_exp ht))
  exact div_le_div_of_nonneg_left hnum hh₁ hle

/-- For $\sigma^2 > 0$, $\alpha \in (0, 1)$, $\mu > 0$, and $\lambda > 0$, the risk-aware
waterfilling turn-on fading threshold $\mu \alpha \sigma^2 / \lambda$ is strictly lower than the
classical risk-neutral threshold $\mu \sigma^2 / \lambda$, and every channel fading gain exceeding
$\mu \alpha \sigma^2 / \lambda$ yields a strictly positive waterfilling power allocation. -/
theorem optimalResourcePolicy_pos_threshold_lt_riskNeutral {σSq α μ lam : ℝ}
    (hσ : 0 < σSq) (hα : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) :
    μ * α * σSq / lam < μ * σSq / lam ∧
      ∀ h, μ * α * σSq / lam < h → 0 < lam / (μ * α) - σSq / h := by
  refine ⟨div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hμ hα1) hσ) hlam, fun h hh ↦ ?_⟩
  have hthresh_pos : 0 < μ * α * σSq / lam := by positivity
  have hh_pos : 0 < h := lt_trans hthresh_pos hh
  have hcross : μ * α * σSq < h * lam := (div_lt_iff₀ hlam).mp hh
  rw [sub_pos, div_lt_div_iff₀ hh_pos (mul_pos hμ hα)]
  linarith

end Papers.arxiv_2305_01053
