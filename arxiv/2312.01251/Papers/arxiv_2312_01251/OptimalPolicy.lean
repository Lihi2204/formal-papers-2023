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

public import Papers.arxiv_2312_01251.Formulation

/-!
# CV@R-Optimal Risk-Aware Resource Allocation Policy

This module formalizes Section III-A (Theorem 1 and its subgradient proof, plus the risk-neutral
waterfilling specialization) of Gokberk Yaylali and Dionysios S. Kalogerias,
*Stochastic Resource Allocation via Dual Tail Waterfilling* (`arXiv:2312.01251v2`):

1. **Structural properties of the policy components** (`waterfillingPower`, `quantileCapPower`,
   `optimalPolicyFormula`, `optimalPolicy`): nonnegativity, boundary multiplier regimes, and
   instantaneous transmission rates at the uncapped waterfilling level and quantile-cap level.
2. **Heaviside step multifunction and concave supergradient calculus** (`heavisideStepWith`,
   `policySubgradient`, `maxSubgradientAtZero`, `policySubproblemObj_le_add_policySubgradient_mul`,
   `policySubproblemObj_lt_add_policySubgradient_mul`,
   `isMaxOn_policySubproblemObj_of_policySubgradient_eq_zero`).
3. **Three-branch subgradient optimality analysis** (`optimalPolicyFormula_eq_zero_of_sub_nonpos`,
   `optimalPolicyFormula_eq_waterfillingPower`, `sub_instRate_waterfillingPower_pos`,
   `policySubgradient_waterfillingPower_eq_zero`, `optimalPolicyFormula_eq_quantileCapPower`,
   `sub_instRate_quantileCapPower_eq_zero`, `quantileCapHeavisideMultiplier`,
   `policySubgradient_quantileCapPower_eq_zero`).
4. **Theorem 1: CV@R-Optimal Risk-Aware Policy**
   (`isMaxOn_policySubproblemObj_optimalPolicyFormula`,
   `isMaxOn_policySubproblemObj_optimalPolicy`, `csSup_policySubproblemObj_eq_optimalPolicy`, and
   strict uniqueness `eq_optimalPolicyFormula_of_isMaxOn` for $\mu > 0$).
5. **Instantaneous rate under the optimal policy and risk-neutral waterfilling specialization**
   (`instRate_waterfillingPower`, `instRate_optimalPolicyFormula_eq_min`, `riskNeutralPolicy`,
   `optimalPolicyFormula_one_le_riskNeutralPolicy`,
   `optimalPolicyFormula_one_eq_riskNeutralPolicy`,
   `eventually_optimalPolicyFormula_one_eq_riskNeutralPolicy`).

## Source correspondence

* `\label{eqn:p_subproblem}`, `\label{thr:optimal_p_cvar}`, `\label{eqn:p_closed_form}`
  (`main.tex:173-193`):
  `isMaxOn_policySubproblemObj_optimalPolicyFormula`,
  `isMaxOn_policySubproblemObj_optimalPolicy`,
  `csSup_policySubproblemObj_eq_optimalPolicy`,
  `eq_optimalPolicyFormula_of_isMaxOn`.
* `\label{eqn:p_subgradient}` and maximum subgradient at $p_i = 0$
  (`main.tex:194-208`):
  `heavisideStepWith`, `policySubgradient`, `maxSubgradientAtZero`,
  `policySubgradient_zero_eq_maxSubgradientAtZero`,
  `maxSubgradientAtZero_nonpos_iff`, `maxSubgradientAtZero_pos_iff`,
  `policySubproblemObj_le_add_policySubgradient_mul`.
* `\label{eqn:p_heaviside_1}`, `\label{eqn:p_soln_first}`, `\label{eqn:p_branch_condition}`,
  `\label{eqn:p_heaviside_2}`, `\label{eqn:p_soln_second}`, `\label{eqn:p_comp_brach_condition}`
  (`main.tex:209-268`):
  `optimalPolicyFormula_eq_waterfillingPower`, `sub_instRate_waterfillingPower_pos`,
  `policySubgradient_waterfillingPower_eq_zero`, `optimalPolicyFormula_eq_quantileCapPower`,
  `sub_instRate_quantileCapPower_eq_zero`, `quantileCapHeavisideMultiplier`,
  `policySubgradient_quantileCapPower_eq_zero`.
* Classical risk-neutral waterfilling recovery at $\alpha = 1$ as $t_i \to \infty$
  (`main.tex:270-275`):
  `riskNeutralPolicy`, `optimalPolicyFormula_one_le_riskNeutralPolicy`,
  `optimalPolicyFormula_one_eq_riskNeutralPolicy`,
  `eventually_optimalPolicyFormula_one_eq_riskNeutralPolicy`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01251

open Filter Real Set
open scoped Topology

/-! ### 1. Basic properties of policy components and boundary regimes -/

/-- The uncapped waterfilling power allocation is always nonnegative. -/
theorem waterfillingPower_nonneg (σ h α lam μ : ℝ) :
    0 ≤ waterfillingPower σ h α lam μ := by
  rw [waterfillingPower_apply]
  exact le_max_right _ _

/-- The quantile-threshold power cap is always nonnegative. -/
theorem quantileCapPower_nonneg (σ h t : ℝ) :
    0 ≤ quantileCapPower σ h t := by
  rw [quantileCapPower_apply]
  have hexp : 0 ≤ Real.exp (max t 0) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (le_max_right t 0))
  exact div_nonneg (mul_nonneg (sq_nonneg σ) hexp) (sq_nonneg h)

/-- The closed-form CV@R policy formula is always nonnegative. -/
theorem optimalPolicyFormula_nonneg (σ h α lam μ t : ℝ) :
    0 ≤ optimalPolicyFormula σ h α lam μ t := by
  rw [optimalPolicyFormula_apply]
  exact le_min (waterfillingPower_nonneg σ h α lam μ) (quantileCapPower_nonneg σ h t)

/-- The total CV@R-optimal policy across all multiplier regimes is always nonnegative. -/
theorem optimalPolicy_nonneg (σ h α lam μ t : ℝ) :
    0 ≤ optimalPolicy σ h α lam μ t := by
  rw [optimalPolicy_apply]
  split_ifs
  · exact le_rfl
  · exact quantileCapPower_nonneg σ h t
  · exact optimalPolicyFormula_nonneg σ h α lam μ t

theorem optimalPolicy_zero_zero (σ h α t : ℝ) :
    optimalPolicy σ h α 0 0 t = 0 := by
  simp [optimalPolicy_apply]

theorem optimalPolicy_of_μ_pos (σ h α lam : ℝ) {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    optimalPolicy σ h α lam μ t = optimalPolicyFormula σ h α lam μ t := by
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  simp [optimalPolicy_apply, hμ0]

theorem optimalPolicy_of_lam_pos_μ_zero (σ h α : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    optimalPolicy σ h α lam 0 t = quantileCapPower σ h t := by
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  simp [optimalPolicy_apply, hlam0]

theorem waterfillingPower_of_lam_nonpos (σ h : ℝ) {α lam μ : ℝ}
    (hlam : lam ≤ 0) (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    waterfillingPower σ h α lam μ = 0 := by
  rw [waterfillingPower_apply, max_eq_right_iff]
  have h1 : lam / (μ * α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlam (mul_nonneg hμ hα)
  have h2 : 0 ≤ σ ^ 2 / h ^ 2 := div_nonneg (sq_nonneg σ) (sq_nonneg h)
  linarith

theorem quantileCapPower_of_t_nonpos (σ h : ℝ) {t : ℝ} (ht : t ≤ 0) :
    quantileCapPower σ h t = 0 := by
  rw [quantileCapPower_apply, max_eq_right ht, Real.exp_zero, sub_self, mul_zero, zero_div]

theorem optimalPolicyFormula_of_lam_eq_zero (σ h : ℝ) {α μ : ℝ}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (t : ℝ) :
    optimalPolicyFormula σ h α 0 μ t = 0 := by
  rw [optimalPolicyFormula_apply, waterfillingPower_of_lam_nonpos σ h le_rfl hα hμ,
    min_eq_left (quantileCapPower_nonneg σ h t)]

theorem optimalPolicyFormula_of_t_nonpos (σ h α lam μ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    optimalPolicyFormula σ h α lam μ t = 0 := by
  rw [optimalPolicyFormula_apply, quantileCapPower_of_t_nonpos σ h ht,
    min_eq_right (waterfillingPower_nonneg σ h α lam μ)]

/-- Evaluating the instantaneous transmission rate at `quantileCapPower σ h t` recovers
$(t)_+ = \max(t, 0)$. -/
theorem instRate_quantileCapPower {σ h : ℝ} (hσ : σ ≠ 0) (hh : h ≠ 0) (t : ℝ) :
    instRate σ h (quantileCapPower σ h t) = max t 0 := by
  rw [quantileCapPower_apply]
  exact instRate_of_exp_sub_one hσ hh (max t 0)

/-- When the waterfilling term $\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2}$ is positive, the
instantaneous rate at `waterfillingPower` equals
$\log\left(\frac{\lambda h^2}{\mu \alpha \sigma^2}\right)$. -/
theorem instRate_waterfillingPower_of_pos {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ)
    (hwf : σ ^ 2 / h ^ 2 < lam / (μ * α)) :
    instRate σ h (waterfillingPower σ h α lam μ) =
      Real.log (lam * h ^ 2 / (μ * α * σ ^ 2)) := by
  have hsub : 0 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2 := sub_nonneg.mpr (le_of_lt hwf)
  rw [waterfillingPower_apply, max_eq_left hsub, instRate_apply]
  have hsq_σ : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hsq_h : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  congr 1
  field_simp
  ring

/-! ### 2. Heaviside step multifunction and concave supergradient calculus -/

/-- Canonical selection of the Heaviside step multifunction taking value $C$ at $u = 0$. -/
noncomputable def heavisideStepWith (C u : ℝ) : ℝ :=
  if u < 0 then 0 else if u = 0 then C else 1

lemma heavisideStepWith_def (C u : ℝ) :
    heavisideStepWith C u = if u < 0 then 0 else if u = 0 then C else 1 := rfl

@[simp, grind =]
lemma heavisideStepWith_apply (C u : ℝ) :
    heavisideStepWith C u = if u < 0 then 0 else if u = 0 then C else 1 := rfl

lemma heavisideStepWith_of_neg (C : ℝ) {u : ℝ} (hu : u < 0) :
    heavisideStepWith C u = 0 := by
  rw [heavisideStepWith_apply, ite_eq_left_iff]
  intro hnot
  exact (hnot hu).elim

lemma heavisideStepWith_zero (C : ℝ) :
    heavisideStepWith C 0 = C := by
  simp [heavisideStepWith]

lemma heavisideStepWith_of_pos (C : ℝ) {u : ℝ} (hu : 0 < u) :
    heavisideStepWith C u = 1 := by
  rw [heavisideStepWith_apply]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

/-- For every $C \in [0, 1]$, `heavisideStepWith C` is a valid Heaviside step selection. -/
theorem isHeavisideStep_heavisideStepWith {C : ℝ} (hC : C ∈ Set.Icc (0 : ℝ) 1) :
    IsHeavisideStep (heavisideStepWith C) := by
  refine ⟨fun u hu ↦ heavisideStepWith_of_neg C hu, ?_, fun u hu ↦ heavisideStepWith_of_pos C hu⟩
  simpa using hC

/-- Every selection $H$ of the Heaviside step multifunction takes values in $[0, 1]$. -/
theorem mem_Icc_of_isHeavisideStep {H : ℝ → ℝ} (hH : IsHeavisideStep H) (u : ℝ) :
    H u ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [hH.1 u hu]
    exact ⟨le_rfl, zero_le_one⟩
  · exact hH.2.1
  · rw [hH.2.2 u hu]
    exact ⟨zero_le_one, le_rfl⟩

/-- Every selection $H$ of the Heaviside step multifunction is monotone on $\mathbb{R}$. -/
theorem monotone_of_isHeavisideStep {H : ℝ → ℝ} (hH : IsHeavisideStep H) : Monotone H := by
  intro u v huv
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [hH.1 u hu]
    exact (mem_Icc_of_isHeavisideStep hH v).1
  · rcases eq_or_lt_of_le huv with rfl | hv
    · exact le_rfl
    · rw [hH.2.2 v hv]
      exact hH.2.1.2
  · rw [hH.2.2 u hu, hH.2.2 v (lt_of_lt_of_le hu huv)]

/-- Subgradient inequality for the positive-part function $u \mapsto \max(u, 0)$ with respect to
any Heaviside selection $H$: $H(u) (v - u) \le \max(v, 0) - \max(u, 0)$. -/
theorem mul_sub_le_max_zero_sub_of_isHeavisideStep {H : ℝ → ℝ} (hH : IsHeavisideStep H)
    (u v : ℝ) :
    H u * (v - u) ≤ max v 0 - max u 0 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [hH.1 u hu, zero_mul, max_eq_right (le_of_lt hu), sub_zero]
    exact le_max_right v 0
  · rw [sub_zero, max_self, sub_zero]
    have hH0 : H 0 ∈ Set.Icc (0 : ℝ) 1 := hH.2.1
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv]
      calc H 0 * v ≤ 1 * v := mul_le_mul_of_nonneg_right hH0.2 hv
        _ = v := one_mul v
    · rw [max_eq_right hv]
      exact mul_nonpos_of_nonneg_of_nonpos hH0.1 hv
  · rw [hH.2.2 u hu, one_mul, max_eq_left (le_of_lt hu)]
    exact sub_le_sub_right (le_max_left v 0) u

/-- Subgradient expression $g(p_i, \cdot) = -\mu + \frac{\lambda_i}{\alpha_i}
H[t_i - r_i(p_i, h_i)] \frac{h_i^2}{\sigma_i^2 + p_i h_i^2}$ for the per-terminal policy
subproblem objective. -/
noncomputable def policySubgradient (σ h α lam μ t : ℝ) (H : ℝ → ℝ) (p : ℝ) : ℝ :=
  -μ + (lam / α) * H (t - instRate σ h p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2))

lemma policySubgradient_def (σ h α lam μ t : ℝ) (H : ℝ → ℝ) (p : ℝ) :
    policySubgradient σ h α lam μ t H p =
      -μ + (lam / α) * H (t - instRate σ h p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) := rfl

@[simp, grind =]
lemma policySubgradient_apply (σ h α lam μ t : ℝ) (H : ℝ → ℝ) (p : ℝ) :
    policySubgradient σ h α lam μ t H p =
      -μ + (lam / α) * H (t - instRate σ h p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) := rfl

/-- For $\sigma \ne 0$, $\alpha > 0$, $\lambda \ge 0$, and any Heaviside step selection $H$,
the subgradient $p \mapsto g(p, \cdot)$ is decreasing (antitone) on $[0, \infty)$. -/
theorem antitoneOn_policySubgradient {σ : ℝ} (hσ : σ ≠ 0) (h : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (μ t : ℝ) {H : ℝ → ℝ} (hH : IsHeavisideStep H) :
    AntitoneOn (policySubgradient σ h α lam μ t H) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  rw [policySubgradient_apply, policySubgradient_apply]
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hH_le : H (t - instRate σ h p₂) ≤ H (t - instRate σ h p₁) :=
    monotone_of_isHeavisideStep hH (sub_le_sub_left (monotoneOn_instRate σ h hp₁ hp₂ hp) t)
  have hH_nonneg : 0 ≤ H (t - instRate σ h p₂) :=
    (mem_Icc_of_isHeavisideStep hH (t - instRate σ h p₂)).1
  have hdenom₁ : 0 < σ ^ 2 + p₁ * h ^ 2 :=
    add_pos_of_pos_of_nonneg hsq_σ (mul_nonneg hp₁ (sq_nonneg h))
  have hdenom_le : σ ^ 2 + p₁ * h ^ 2 ≤ σ ^ 2 + p₂ * h ^ 2 :=
    add_le_add_right (mul_le_mul_of_nonneg_right hp (sq_nonneg h)) (σ ^ 2)
  have hfrac_le : h ^ 2 / (σ ^ 2 + p₂ * h ^ 2) ≤ h ^ 2 / (σ ^ 2 + p₁ * h ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg h) hdenom₁ hdenom_le
  have hfrac_nonneg : 0 ≤ h ^ 2 / (σ ^ 2 + p₂ * h ^ 2) :=
    div_nonneg (sq_nonneg h) (le_of_lt (lt_of_lt_of_le hdenom₁ hdenom_le))
  have hprod : H (t - instRate σ h p₂) * (h ^ 2 / (σ ^ 2 + p₂ * h ^ 2)) ≤
      H (t - instRate σ h p₁) * (h ^ 2 / (σ ^ 2 + p₁ * h ^ 2)) :=
    mul_le_mul hH_le hfrac_le hfrac_nonneg
      ((mem_Icc_of_isHeavisideStep hH (t - instRate σ h p₁)).1)
  have hscaled : (lam / α) * (H (t - instRate σ h p₂) * (h ^ 2 / (σ ^ 2 + p₂ * h ^ 2))) ≤
      (lam / α) * (H (t - instRate σ h p₁) * (h ^ 2 / (σ ^ 2 + p₁ * h ^ 2))) :=
    mul_le_mul_of_nonneg_left hprod (div_nonneg hlam (le_of_lt hα))
  linarith

/-- Maximum subgradient value $\bar{g} = -\mu + \frac{\lambda_i}{\alpha_i} \frac{h_i^2}{\sigma_i^2}$
at $p_i = 0$ when $t_i > 0$. -/
noncomputable def maxSubgradientAtZero (σ h α lam μ : ℝ) : ℝ :=
  -μ + (lam / α) * (h ^ 2 / σ ^ 2)

lemma maxSubgradientAtZero_def (σ h α lam μ : ℝ) :
    maxSubgradientAtZero σ h α lam μ = -μ + (lam / α) * (h ^ 2 / σ ^ 2) := rfl

@[simp, grind =]
lemma maxSubgradientAtZero_apply (σ h α lam μ : ℝ) :
    maxSubgradientAtZero σ h α lam μ = -μ + (lam / α) * (h ^ 2 / σ ^ 2) := rfl

/-- When $t > 0$ and $H$ is any Heaviside step selection, the subgradient at $p = 0$ equals
`maxSubgradientAtZero`. -/
theorem policySubgradient_zero_eq_maxSubgradientAtZero (σ h α lam μ : ℝ) {t : ℝ}
    (ht : 0 < t) {H : ℝ → ℝ} (hH : IsHeavisideStep H) :
    policySubgradient σ h α lam μ t H 0 = maxSubgradientAtZero σ h α lam μ := by
  rw [policySubgradient_apply, maxSubgradientAtZero_apply, instRate_zero_power, sub_zero,
    hH.2.2 t ht, mul_one, zero_mul, add_zero]

/-- For every $p \ge 0$, `policySubgradient` is bounded above by `maxSubgradientAtZero`. -/
theorem policySubgradient_le_maxSubgradientAtZero {σ : ℝ} (hσ : σ ≠ 0) (h : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (μ t : ℝ) {H : ℝ → ℝ} (hH : IsHeavisideStep H)
    {p : ℝ} (hp : 0 ≤ p) :
    policySubgradient σ h α lam μ t H p ≤ maxSubgradientAtZero σ h α lam μ := by
  rw [policySubgradient_apply, maxSubgradientAtZero_apply]
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hH_le : H (t - instRate σ h p) ≤ 1 :=
    (mem_Icc_of_isHeavisideStep hH (t - instRate σ h p)).2
  have hdenom_le : σ ^ 2 ≤ σ ^ 2 + p * h ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg h))
  have hfrac_le : h ^ 2 / (σ ^ 2 + p * h ^ 2) ≤ h ^ 2 / σ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg h) hsq_σ hdenom_le
  have hfrac_nonneg : 0 ≤ h ^ 2 / (σ ^ 2 + p * h ^ 2) :=
    div_nonneg (sq_nonneg h) (le_of_lt (lt_of_lt_of_le hsq_σ hdenom_le))
  have hprod : H (t - instRate σ h p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) ≤ h ^ 2 / σ ^ 2 := by
    calc H (t - instRate σ h p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2))
        ≤ 1 * (h ^ 2 / σ ^ 2) := mul_le_mul hH_le hfrac_le hfrac_nonneg zero_le_one
      _ = h ^ 2 / σ ^ 2 := one_mul _
  have hscaled := mul_le_mul_of_nonneg_left hprod (div_nonneg hlam (le_of_lt hα))
  linarith

/-- Algebraic factorization relating `maxSubgradientAtZero` to the waterfilling threshold
$\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2}$. -/
theorem maxSubgradientAtZero_eq_mul_sub {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ) :
    maxSubgradientAtZero σ h α lam μ =
      (μ * h ^ 2 / σ ^ 2) * (lam / (μ * α) - σ ^ 2 / h ^ 2) := by
  have hsq_σ : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hsq_h : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  rw [maxSubgradientAtZero_apply]
  field_simp
  ring

/-- The maximum subgradient at $p = 0$ is nonpositive if and only if
$\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} \le 0$. -/
theorem maxSubgradientAtZero_nonpos_iff {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ) :
    maxSubgradientAtZero σ h α lam μ ≤ 0 ↔ lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ 0 := by
  rw [maxSubgradientAtZero_eq_mul_sub hσ hh hα hμ]
  have hpos : 0 < μ * h ^ 2 / σ ^ 2 :=
    div_pos (mul_pos hμ (sq_pos_of_ne_zero hh)) (sq_pos_of_ne_zero hσ)
  exact mul_nonpos_iff.trans
    ⟨fun h ↦ (h.resolve_right (fun ⟨h1, _⟩ ↦ not_le_of_gt hpos h1)).2,
      fun h ↦ Or.inl ⟨le_of_lt hpos, h⟩⟩

/-- The maximum subgradient at $p = 0$ is strictly positive if and only if
$0 < \frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2}$. -/
theorem maxSubgradientAtZero_pos_iff {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ) :
    0 < maxSubgradientAtZero σ h α lam μ ↔ 0 < lam / (μ * α) - σ ^ 2 / h ^ 2 := by
  rw [← not_iff_not, not_lt, not_lt]
  exact maxSubgradientAtZero_nonpos_iff hσ hh hα hμ

/-- First-order concave upper bound for the instantaneous rate:
$r(q, h) - r(p, h) \le (q - p) \frac{h^2}{\sigma^2 + p h^2}$ for $p, q \ge 0$. -/
theorem instRate_sub_le {σ : ℝ} (hσ : σ ≠ 0) (h : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    instRate σ h q - instRate σ h p ≤ (q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) := by
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hA : 0 < σ ^ 2 + p * h ^ 2 :=
    add_pos_of_pos_of_nonneg hsq_σ (mul_nonneg hp (sq_nonneg h))
  have hB : 0 < σ ^ 2 + q * h ^ 2 :=
    add_pos_of_pos_of_nonneg hsq_σ (mul_nonneg hq (sq_nonneg h))
  have h1p : 1 + p * h ^ 2 / σ ^ 2 = (σ ^ 2 + p * h ^ 2) / σ ^ 2 := by
    rw [add_div, div_self (ne_of_gt hsq_σ)]
  have h1q : 1 + q * h ^ 2 / σ ^ 2 = (σ ^ 2 + q * h ^ 2) / σ ^ 2 := by
    rw [add_div, div_self (ne_of_gt hsq_σ)]
  have hlog : instRate σ h q - instRate σ h p =
      Real.log ((σ ^ 2 + q * h ^ 2) / (σ ^ 2 + p * h ^ 2)) := by
    rw [instRate_apply, instRate_apply, h1q, h1p,
      ← Real.log_div (ne_of_gt (div_pos hB hsq_σ)) (ne_of_gt (div_pos hA hsq_σ)),
      div_div_div_cancel_right₀ (ne_of_gt hsq_σ)]
  have halg : (σ ^ 2 + q * h ^ 2) / (σ ^ 2 + p * h ^ 2) - 1 =
      (q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) := by
    have hA0 : σ ^ 2 + p * h ^ 2 ≠ 0 := ne_of_gt hA
    field_simp
    ring
  rw [hlog, ← halg]
  exact Real.log_le_sub_one_of_pos (div_pos hB hA)

/-- Strict first-order concave upper bound for the instantaneous rate when $q \ne p$,
$\sigma \ne 0$, and $h \ne 0$. -/
theorem instRate_sub_lt {σ h : ℝ} (hσ : σ ≠ 0) (hh : h ≠ 0) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hne : q ≠ p) :
    instRate σ h q - instRate σ h p < (q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) := by
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hA : 0 < σ ^ 2 + p * h ^ 2 := add_pos_of_pos_of_nonneg hsq_σ (mul_nonneg hp (le_of_lt hsq_h))
  have hB : 0 < σ ^ 2 + q * h ^ 2 := add_pos_of_pos_of_nonneg hsq_σ (mul_nonneg hq (le_of_lt hsq_h))
  have h1p : 1 + p * h ^ 2 / σ ^ 2 = (σ ^ 2 + p * h ^ 2) / σ ^ 2 := by
    rw [add_div, div_self (ne_of_gt hsq_σ)]
  have h1q : 1 + q * h ^ 2 / σ ^ 2 = (σ ^ 2 + q * h ^ 2) / σ ^ 2 := by
    rw [add_div, div_self (ne_of_gt hsq_σ)]
  have hlog : instRate σ h q - instRate σ h p =
      Real.log ((σ ^ 2 + q * h ^ 2) / (σ ^ 2 + p * h ^ 2)) := by
    rw [instRate_apply, instRate_apply, h1q, h1p,
      ← Real.log_div (ne_of_gt (div_pos hB hsq_σ)) (ne_of_gt (div_pos hA hsq_σ)),
      div_div_div_cancel_right₀ (ne_of_gt hsq_σ)]
  have halg : (σ ^ 2 + q * h ^ 2) / (σ ^ 2 + p * h ^ 2) - 1 =
      (q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) := by
    have hA0 : σ ^ 2 + p * h ^ 2 ≠ 0 := ne_of_gt hA
    field_simp
    ring
  have hdiv_ne : (σ ^ 2 + q * h ^ 2) / (σ ^ 2 + p * h ^ 2) ≠ 1 := by
    intro heq
    have hBA : σ ^ 2 + q * h ^ 2 = σ ^ 2 + p * h ^ 2 :=
      (div_eq_one_iff_eq (ne_of_gt hA)).mp heq
    have hqp : q * h ^ 2 = p * h ^ 2 := add_left_cancel hBA
    exact hne (mul_right_cancel₀ (ne_of_gt hsq_h) hqp)
  rw [hlog, ← halg]
  exact Real.log_lt_sub_one_of_pos (div_pos hB hA) hdiv_ne

/-- Concave supergradient inequality for `policySubproblemObj`: for any Heaviside step selection
$H$ and any $p, q \ge 0$,
$\mathrm{obj}(q) \le \mathrm{obj}(p) + g(p) (q - p)$. -/
theorem policySubproblemObj_le_add_policySubgradient_mul {σ : ℝ} (hσ : σ ≠ 0) (h : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (μ t : ℝ) {H : ℝ → ℝ}
    (hH : IsHeavisideStep H) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    policySubproblemObj σ h α lam μ t q ≤
      policySubproblemObj σ h α lam μ t p + policySubgradient σ h α lam μ t H p * (q - p) := by
  set u := t - instRate σ h p
  set v := t - instRate σ h q
  have hH_nonneg : 0 ≤ H u := (mem_Icc_of_isHeavisideStep hH u).1
  have hrate : -(q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) ≤ v - u := by
    have h1 := instRate_sub_le hσ h hp hq
    have huv : v - u = -(instRate σ h q - instRate σ h p) := by ring
    linarith
  have hstep : -(H u * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) * (q - p)) ≤ max v 0 - max u 0 := by
    calc -(H u * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) * (q - p))
        = H u * (-(q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2))) := by ring
      _ ≤ H u * (v - u) := mul_le_mul_of_nonneg_left hrate hH_nonneg
      _ ≤ max v 0 - max u 0 := mul_sub_le_max_zero_sub_of_isHeavisideStep hH u v
  have hcoef : 0 ≤ lam / α := div_nonneg hlam (le_of_lt hα)
  have hscaled := mul_le_mul_of_nonneg_left hstep hcoef
  rw [policySubproblemObj_apply, policySubproblemObj_apply, policySubgradient_apply]
  change -(lam / α * max v 0) - μ * q ≤
    -(lam / α * max u 0) - μ * p +
      (-μ + lam / α * H u * (h ^ 2 / (σ ^ 2 + p * h ^ 2))) * (q - p)
  linarith

/-- Strict concave supergradient inequality for `policySubproblemObj` when $\lambda > 0$,
$H(t - r(p, h)) > 0$, and $q \ne p$. -/
theorem policySubproblemObj_lt_add_policySubgradient_mul {σ h α lam : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 < lam) (μ t : ℝ) {H : ℝ → ℝ}
    (hH : IsHeavisideStep H) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hH_pos : 0 < H (t - instRate σ h p)) (hne : q ≠ p) :
    policySubproblemObj σ h α lam μ t q <
      policySubproblemObj σ h α lam μ t p + policySubgradient σ h α lam μ t H p * (q - p) := by
  set u := t - instRate σ h p
  set v := t - instRate σ h q
  have hrate : -(q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) < v - u := by
    have h1 := instRate_sub_lt hσ hh hp hq hne
    have huv : v - u = -(instRate σ h q - instRate σ h p) := by ring
    linarith
  have hstep : -(H u * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) * (q - p)) < max v 0 - max u 0 := by
    calc -(H u * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) * (q - p))
        = H u * (-(q - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2))) := by ring
      _ < H u * (v - u) := mul_lt_mul_of_pos_left hrate hH_pos
      _ ≤ max v 0 - max u 0 := mul_sub_le_max_zero_sub_of_isHeavisideStep hH u v
  have hcoef : 0 < lam / α := div_pos hlam hα
  have hscaled := mul_lt_mul_of_pos_left hstep hcoef
  rw [policySubproblemObj_apply, policySubproblemObj_apply, policySubgradient_apply]
  change -(lam / α * max v 0) - μ * q <
    -(lam / α * max u 0) - μ * p +
      (-μ + lam / α * H u * (h ^ 2 / (σ ^ 2 + p * h ^ 2))) * (q - p)
  linarith

/-- First-order sufficient condition for global optimality on $[0, \infty)$: any $p \ge 0$ at which
a valid supergradient vanishes maximizes `policySubproblemObj` over $[0, \infty)$. -/
theorem isMaxOn_policySubproblemObj_of_policySubgradient_eq_zero {σ : ℝ} (hσ : σ ≠ 0) (h : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (μ t : ℝ) {H : ℝ → ℝ}
    (hH : IsHeavisideStep H) {p : ℝ} (hp : 0 ≤ p)
    (hzero : policySubgradient σ h α lam μ t H p = 0) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0) p := by
  intro q hq
  have hle := policySubproblemObj_le_add_policySubgradient_mul hσ h hα hlam μ t hH hp hq
  rw [hzero, zero_mul, add_zero] at hle
  exact hle

/-! ### 3. Branch analysis in the proof of Theorem 1 -/

/-- Branch 0: when $\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} \le 0$, the uncapped
waterfilling power is $0$. -/
theorem waterfillingPower_eq_zero_of_sub_nonpos (σ h α lam μ : ℝ)
    (hwf : lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ 0) :
    waterfillingPower σ h α lam μ = 0 := by
  rw [waterfillingPower_apply, max_eq_right hwf]

/-- Branch 0: when $\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} \le 0$, the closed-form
policy formula reduces to $0$. -/
theorem optimalPolicyFormula_eq_zero_of_sub_nonpos (σ h α lam μ t : ℝ)
    (hwf : lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ 0) :
    optimalPolicyFormula σ h α lam μ t = 0 := by
  rw [optimalPolicyFormula_apply, waterfillingPower_eq_zero_of_sub_nonpos σ h α lam μ hwf,
    min_eq_left (quantileCapPower_nonneg σ h t)]

/-- Branch 0: when $\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} \le 0$ and $t > 0$, the
subgradient at $p = 0$ is nonpositive. -/
theorem policySubgradient_zero_nonpos_of_sub_nonpos {σ h α lam μ t : ℝ} {H : ℝ → ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ) (ht : 0 < t)
    (hH : IsHeavisideStep H) (hwf : lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ 0) :
    policySubgradient σ h α lam μ t H 0 ≤ 0 := by
  rw [policySubgradient_zero_eq_maxSubgradientAtZero σ h α lam μ ht hH,
    maxSubgradientAtZero_nonpos_iff hσ hh hα hμ]
  exact hwf

/-- Branch 0 optimality: when $\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} \le 0$ and
$t > 0$, $p^* = 0$ maximizes `policySubproblemObj` on $[0, \infty)$. -/
theorem isMaxOn_policySubproblemObj_zero_of_sub_nonpos {σ h α lam μ t : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (ht : 0 < t)
    (hwf : lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ 0) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0) 0 := by
  intro q hq
  change policySubproblemObj σ h α lam μ t q ≤ policySubproblemObj σ h α lam μ t 0
  have hH : IsHeavisideStep (heavisideStepWith 1) :=
    isHeavisideStep_heavisideStepWith ⟨zero_le_one, le_rfl⟩
  have hle := policySubproblemObj_le_add_policySubgradient_mul hσ h hα hlam μ t hH le_rfl hq
  have hg : policySubgradient σ h α lam μ t (heavisideStepWith 1) 0 ≤ 0 :=
    policySubgradient_zero_nonpos_of_sub_nonpos hσ hh hα hμ ht hH hwf
  have hmul : policySubgradient σ h α lam μ t (heavisideStepWith 1) 0 * (q - 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr hq)
  linarith

/-- Branch 1: under the first branch condition
$\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} \le \frac{\sigma^2 (e^t - 1)}{h^2}$ with
$t \ge 0$, `optimalPolicyFormula` equals `waterfillingPower`. -/
theorem optimalPolicyFormula_eq_waterfillingPower {σ h α lam μ t : ℝ}
    (ht : 0 ≤ t) (hwf : 0 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2)
    (hbranch : lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ σ ^ 2 * (Real.exp t - 1) / h ^ 2) :
    optimalPolicyFormula σ h α lam μ t = waterfillingPower σ h α lam μ := by
  rw [optimalPolicyFormula_apply, min_eq_left_iff, waterfillingPower_apply, max_eq_left hwf,
    quantileCapPower_apply, max_eq_left ht]
  exact hbranch

/-- Branch 1 strict threshold margin: when $0 < t$ and
$\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2} < \frac{\sigma^2 (e^t - 1)}{h^2}$, the rate at
`waterfillingPower` is strictly below $t$. -/
theorem sub_instRate_waterfillingPower_pos {σ h α lam μ t : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (ht : 0 < t)
    (hbranch : lam / (μ * α) - σ ^ 2 / h ^ 2 < σ ^ 2 * (Real.exp t - 1) / h ^ 2) :
    0 < t - instRate σ h (waterfillingPower σ h α lam μ) := by
  have hcap_pos : 0 < σ ^ 2 * (Real.exp t - 1) / h ^ 2 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hσ) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
      (sq_pos_of_ne_zero hh)
  have hlt : waterfillingPower σ h α lam μ < quantileCapPower σ h t := by
    rw [waterfillingPower_apply, quantileCapPower_apply, max_eq_left (le_of_lt ht)]
    exact max_lt hbranch hcap_pos
  have hrate_lt : instRate σ h (waterfillingPower σ h α lam μ) <
      instRate σ h (quantileCapPower σ h t) :=
    strictMonoOn_instRate hσ hh (waterfillingPower_nonneg σ h α lam μ)
      (quantileCapPower_nonneg σ h t) hlt
  rw [instRate_quantileCapPower hσ hh t, max_eq_left (le_of_lt ht)] at hrate_lt
  exact sub_pos.mpr hrate_lt

/-- Branch 1 zero-subgradient identity: under the first branch condition, any Heaviside step
selection (in particular `heavisideStepWith 1`) yields zero subgradient at `waterfillingPower`. -/
theorem policySubgradient_waterfillingPower_eq_zero {σ h α lam μ t : ℝ} {H : ℝ → ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ) (ht : 0 < t)
    (hH : IsHeavisideStep H) (hwf_pos : 0 < lam / (μ * α) - σ ^ 2 / h ^ 2)
    (hbranch : lam / (μ * α) - σ ^ 2 / h ^ 2 < σ ^ 2 * (Real.exp t - 1) / h ^ 2) :
    policySubgradient σ h α lam μ t H (waterfillingPower σ h α lam μ) = 0 := by
  have hmargin : 0 < t - instRate σ h (waterfillingPower σ h α lam μ) :=
    sub_instRate_waterfillingPower_pos hσ hh ht hbranch
  rw [policySubgradient_apply, hH.2.2 _ hmargin, mul_one,
    waterfillingPower_apply, max_eq_left (le_of_lt hwf_pos)]
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hdiv_pos : 0 < lam / (μ * α) :=
    lt_trans (div_pos hsq_σ hsq_h) (sub_pos.mp hwf_pos)
  have hlam_pos : 0 < lam :=
    (div_pos_iff_of_pos_right (mul_pos hμ hα)).mp hdiv_pos
  have hsq_h0 : h ^ 2 ≠ 0 := ne_of_gt hsq_h
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
  have hdenom : σ ^ 2 + (lam / (μ * α) - σ ^ 2 / h ^ 2) * h ^ 2 = lam * h ^ 2 / (μ * α) := by
    field_simp
    ring
  rw [hdenom]
  field_simp
  ring

/-- Branch 2: under the complementary branch condition
$\frac{\sigma^2 (e^t - 1)}{h^2} \le \frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2}$ with
$t \ge 0$, `optimalPolicyFormula` equals `quantileCapPower`. -/
theorem optimalPolicyFormula_eq_quantileCapPower {σ h α lam μ t : ℝ}
    (ht : 0 ≤ t)
    (hbranch : σ ^ 2 * (Real.exp t - 1) / h ^ 2 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2) :
    optimalPolicyFormula σ h α lam μ t = quantileCapPower σ h t := by
  rw [optimalPolicyFormula_apply, min_eq_right_iff, quantileCapPower_apply, max_eq_left ht,
    waterfillingPower_apply]
  exact hbranch.trans (le_max_left _ _)

/-- Branch 2 kink identity: for $t \ge 0$, the threshold residual
$t - r(\mathrm{quantileCapPower}(\sigma, h, t), h)$ vanishes identically. -/
theorem sub_instRate_quantileCapPower_eq_zero {σ h t : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (ht : 0 ≤ t) :
    t - instRate σ h (quantileCapPower σ h t) = 0 := by
  rw [instRate_quantileCapPower hσ hh t, max_eq_left ht, sub_self]

/-- Exact Heaviside step multiplier $C = \frac{\mu \alpha \sigma^2 e^t}{\lambda h^2} \in (0, 1]$ at
the kink $t = r(p^*, h)$ in Branch 2. -/
noncomputable def quantileCapHeavisideMultiplier (σ h α lam μ t : ℝ) : ℝ :=
  μ * α * σ ^ 2 * Real.exp t / (lam * h ^ 2)

lemma quantileCapHeavisideMultiplier_def (σ h α lam μ t : ℝ) :
    quantileCapHeavisideMultiplier σ h α lam μ t =
      μ * α * σ ^ 2 * Real.exp t / (lam * h ^ 2) := rfl

@[simp, grind =]
lemma quantileCapHeavisideMultiplier_apply (σ h α lam μ t : ℝ) :
    quantileCapHeavisideMultiplier σ h α lam μ t =
      μ * α * σ ^ 2 * Real.exp t / (lam * h ^ 2) := rfl

/-- Under the complementary branch condition, the Heaviside multiplier
`quantileCapHeavisideMultiplier` is strictly positive and at most $1$. -/
theorem quantileCapHeavisideMultiplier_pos_and_le_one {σ h α lam μ t : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ)
    (hbranch : σ ^ 2 * (Real.exp t - 1) / h ^ 2 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2) :
    0 < quantileCapHeavisideMultiplier σ h α lam μ t ∧
      quantileCapHeavisideMultiplier σ h α lam μ t ≤ 1 := by
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hsum : σ ^ 2 * Real.exp t / h ^ 2 ≤ lam / (μ * α) := by
    have halg : σ ^ 2 * Real.exp t / h ^ 2 =
        σ ^ 2 * (Real.exp t - 1) / h ^ 2 + σ ^ 2 / h ^ 2 := by ring
    linarith
  have hdiv_pos : 0 < lam / (μ * α) :=
    lt_of_lt_of_le (div_pos (mul_pos hsq_σ hexp) hsq_h) hsum
  have hlam_pos : 0 < lam :=
    (div_pos_iff_of_pos_right (mul_pos hμ hα)).mp hdiv_pos
  rw [quantileCapHeavisideMultiplier_apply]
  refine ⟨div_pos (mul_pos (mul_pos (mul_pos hμ hα) hsq_σ) hexp) (mul_pos hlam_pos hsq_h), ?_⟩
  rw [div_le_one (mul_pos hlam_pos hsq_h)]
  have hle1 := (div_le_div_iff₀ hsq_h (mul_pos hμ hα)).mp hsum
  linarith

theorem quantileCapHeavisideMultiplier_mem_Icc {σ h α lam μ t : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ)
    (hbranch : σ ^ 2 * (Real.exp t - 1) / h ^ 2 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2) :
    quantileCapHeavisideMultiplier σ h α lam μ t ∈ Set.Icc (0 : ℝ) 1 := by
  have h := quantileCapHeavisideMultiplier_pos_and_le_one hσ hh hα hμ hbranch
  exact ⟨le_of_lt h.1, h.2⟩

/-- Branch 2 zero-subgradient identity: with $C = \mathrm{quantileCapHeavisideMultiplier}$, the
subgradient vanishes at `quantileCapPower`. -/
theorem policySubgradient_quantileCapPower_eq_zero {σ h α lam μ t : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hbranch : σ ^ 2 * (Real.exp t - 1) / h ^ 2 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2) :
    policySubgradient σ h α lam μ t
      (heavisideStepWith (quantileCapHeavisideMultiplier σ h α lam μ t))
      (quantileCapPower σ h t) = 0 := by
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hsum : σ ^ 2 * Real.exp t / h ^ 2 ≤ lam / (μ * α) := by
    have halg : σ ^ 2 * Real.exp t / h ^ 2 =
        σ ^ 2 * (Real.exp t - 1) / h ^ 2 + σ ^ 2 / h ^ 2 := by ring
    linarith
  have hlam_pos : 0 < lam :=
    (div_pos_iff_of_pos_right (mul_pos hμ hα)).mp
      (lt_of_lt_of_le (div_pos (mul_pos hsq_σ hexp) hsq_h) hsum)
  rw [policySubgradient_apply, sub_instRate_quantileCapPower_eq_zero hσ hh ht,
    heavisideStepWith_zero, quantileCapHeavisideMultiplier_apply,
    quantileCapPower_apply, max_eq_left ht]
  have hsq_σ0 : σ ^ 2 ≠ 0 := ne_of_gt hsq_σ
  have hsq_h0 : h ^ 2 ≠ 0 := ne_of_gt hsq_h
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
  have hexp0 : Real.exp t ≠ 0 := ne_of_gt hexp
  have hdenom : σ ^ 2 + σ ^ 2 * (Real.exp t - 1) / h ^ 2 * h ^ 2 = σ ^ 2 * Real.exp t := by
    field_simp
    ring
  rw [hdenom]
  field_simp
  ring

/-! ### 4. Theorem 1: CV@R-Optimal Risk-Aware Resource Allocation Policy -/

/-- When $t \le 0$ and $\mu \ge 0$, $p^* = 0$ maximizes `policySubproblemObj` over $[0, \infty)$. -/
theorem isMaxOn_policySubproblemObj_zero_of_t_nonpos (σ h α lam : ℝ) {μ t : ℝ}
    (hμ : 0 ≤ μ) (ht : t ≤ 0) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0) 0 := by
  intro q hq
  change policySubproblemObj σ h α lam μ t q ≤ policySubproblemObj σ h α lam μ t 0
  have hq_rate : t - instRate σ h q ≤ 0 :=
    sub_nonpos.mpr (ht.trans (instRate_nonneg σ h hq))
  have h0_rate : t - instRate σ h 0 ≤ 0 := by
    simpa [instRate_zero_power] using ht
  rw [policySubproblemObj_apply, policySubproblemObj_apply,
    max_eq_right hq_rate, max_eq_right h0_rate]
  have hmul : 0 ≤ μ * q := mul_nonneg hμ hq
  linarith

/-- **Theorem 1 (Interior Dual Multiplier Regime $\mu > 0$)**: For $\sigma \ne 0$, $h \ne 0$,
$\alpha > 0$, $\lambda \ge 0$, and $\mu > 0$, `optimalPolicyFormula σ h α lam μ t` maximizes
`policySubproblemObj σ h α lam μ t` over $[0, \infty)$. -/
theorem isMaxOn_policySubproblemObj_optimalPolicyFormula {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (t : ℝ) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0)
      (optimalPolicyFormula σ h α lam μ t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [optimalPolicyFormula_of_t_nonpos σ h α lam μ ht]
    exact isMaxOn_policySubproblemObj_zero_of_t_nonpos σ h α lam (le_of_lt hμ) ht
  · rcases le_or_gt (lam / (μ * α) - σ ^ 2 / h ^ 2) 0 with hwf | hwf
    · rw [optimalPolicyFormula_eq_zero_of_sub_nonpos σ h α lam μ t hwf]
      exact isMaxOn_policySubproblemObj_zero_of_sub_nonpos hσ hh hα hlam hμ ht hwf
    · rcases lt_or_ge (lam / (μ * α) - σ ^ 2 / h ^ 2)
        (σ ^ 2 * (Real.exp t - 1) / h ^ 2) with hbranch | hbranch
      · rw [optimalPolicyFormula_eq_waterfillingPower (le_of_lt ht) (le_of_lt hwf)
          (le_of_lt hbranch)]
        have hH : IsHeavisideStep (heavisideStepWith 1) :=
          isHeavisideStep_heavisideStepWith ⟨zero_le_one, le_rfl⟩
        exact isMaxOn_policySubproblemObj_of_policySubgradient_eq_zero hσ h hα hlam μ t hH
          (waterfillingPower_nonneg σ h α lam μ)
          (policySubgradient_waterfillingPower_eq_zero hσ hh hα hμ ht hH hwf hbranch)
      · rw [optimalPolicyFormula_eq_quantileCapPower (le_of_lt ht) hbranch]
        have hH : IsHeavisideStep
            (heavisideStepWith (quantileCapHeavisideMultiplier σ h α lam μ t)) :=
          isHeavisideStep_heavisideStepWith
            (quantileCapHeavisideMultiplier_mem_Icc hσ hh hα hμ hbranch)
        exact isMaxOn_policySubproblemObj_of_policySubgradient_eq_zero hσ h hα hlam μ t hH
          (quantileCapPower_nonneg σ h t)
          (policySubgradient_quantileCapPower_eq_zero hσ hh hα hμ (le_of_lt ht) hbranch)

/-- **Theorem 1 (All Nonnegative Dual Multiplier Regimes $(\lambda, \mu) \succeq 0$)**: For
$\sigma \ne 0$, $h \ne 0$, $\alpha > 0$, $\lambda \ge 0$, and $\mu \ge 0$,
`optimalPolicy σ h α lam μ t` maximizes `policySubproblemObj σ h α lam μ t` over $[0, \infty)$. -/
theorem isMaxOn_policySubproblemObj_optimalPolicy {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (t : ℝ) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0)
      (optimalPolicy σ h α lam μ t) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [optimalPolicy_zero_zero]
      intro q _
      change policySubproblemObj σ h α 0 0 t q ≤ policySubproblemObj σ h α 0 0 t 0
      simp [policySubproblemObj_apply]
    · rw [optimalPolicy_of_lam_pos_μ_zero σ h α hlam_pos t]
      intro q _
      change policySubproblemObj σ h α lam 0 t q ≤
        policySubproblemObj σ h α lam 0 t (quantileCapPower σ h t)
      rw [policySubproblemObj_apply, policySubproblemObj_apply, zero_mul, sub_zero,
        zero_mul, sub_zero, instRate_quantileCapPower hσ hh t]
      have hres : t - max t 0 ≤ 0 := sub_nonpos.mpr (le_max_left t 0)
      rw [max_eq_right hres, mul_zero, neg_zero, neg_nonpos]
      exact mul_nonneg (div_nonneg (le_of_lt hlam_pos) (le_of_lt hα)) (le_max_right _ _)
  · rw [optimalPolicy_of_μ_pos σ h α lam hμ_pos t]
    exact isMaxOn_policySubproblemObj_optimalPolicyFormula hσ hh hα hlam hμ_pos t

/-- The image of $[0, \infty)$ under `policySubproblemObj` is bounded above for all
$(\lambda, \mu) \succeq 0$. -/
theorem bddAbove_image_policySubproblemObj {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (t : ℝ) :
    BddAbove (policySubproblemObj σ h α lam μ t '' Set.Ici 0) :=
  (isMaxOn_policySubproblemObj_optimalPolicy hσ hh hα hlam hμ t).bddAbove

/-- The optimal value `policySubproblemObj σ h α lam μ t (optimalPolicy σ h α lam μ t)` is the
greatest element of `policySubproblemObj σ h α lam μ t '' Set.Ici 0`. -/
theorem isGreatest_image_policySubproblemObj_optimalPolicy {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (t : ℝ) :
    IsGreatest (policySubproblemObj σ h α lam μ t '' Set.Ici 0)
      (policySubproblemObj σ h α lam μ t (optimalPolicy σ h α lam μ t)) := by
  refine ⟨⟨optimalPolicy σ h α lam μ t, optimalPolicy_nonneg σ h α lam μ t, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact isMaxOn_policySubproblemObj_optimalPolicy hσ hh hα hlam hμ t hq

/-- Closed-form evaluation of the per-terminal policy subproblem supremum
$\sup_{p \ge 0} \mathrm{policySubproblemObj}(\sigma, h, \alpha, \lambda, \mu, t, p)$. -/
theorem csSup_policySubproblemObj_eq_optimalPolicy {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (t : ℝ) :
    sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) =
      policySubproblemObj σ h α lam μ t (optimalPolicy σ h α lam μ t) :=
  (isGreatest_image_policySubproblemObj_optimalPolicy hσ hh hα hlam hμ t).csSup_eq

/-- Strict optimality of `optimalPolicyFormula` when $\mu > 0$: for every $q \ge 0$ distinct from
`optimalPolicyFormula σ h α lam μ t`, the objective value at $q$ is strictly smaller. -/
theorem policySubproblemObj_lt_optimalPolicyFormula_of_ne {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (t : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hne : q ≠ optimalPolicyFormula σ h α lam μ t) :
    policySubproblemObj σ h α lam μ t q <
      policySubproblemObj σ h α lam μ t (optimalPolicyFormula σ h α lam μ t) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [optimalPolicyFormula_of_lam_eq_zero σ h (le_of_lt hα) (le_of_lt hμ) t] at hne ⊢
    have hq_pos : 0 < q := lt_of_le_of_ne hq hne.symm
    rw [policySubproblemObj_apply, policySubproblemObj_apply, zero_div, zero_mul, zero_mul]
    have hmul : 0 < μ * q := mul_pos hμ hq_pos
    linarith
  · rcases le_or_gt t 0 with ht | ht
    · rw [optimalPolicyFormula_of_t_nonpos σ h α lam μ ht] at hne ⊢
      have hq_pos : 0 < q := lt_of_le_of_ne hq hne.symm
      have hq_rate : t - instRate σ h q ≤ 0 :=
        sub_nonpos.mpr (ht.trans (instRate_nonneg σ h hq))
      have h0_rate : t - instRate σ h 0 ≤ 0 := by
        simpa [instRate_zero_power] using ht
      rw [policySubproblemObj_apply, policySubproblemObj_apply,
        max_eq_right hq_rate, max_eq_right h0_rate]
      have hmul : 0 < μ * q := mul_pos hμ hq_pos
      linarith
    · rcases le_or_gt (lam / (μ * α) - σ ^ 2 / h ^ 2) 0 with hwf | hwf
      · rw [optimalPolicyFormula_eq_zero_of_sub_nonpos σ h α lam μ t hwf] at hne ⊢
        have hH : IsHeavisideStep (heavisideStepWith 1) :=
          isHeavisideStep_heavisideStepWith ⟨zero_le_one, le_rfl⟩
        have hH_pos : 0 < heavisideStepWith 1 (t - instRate σ h 0) := by
          rw [instRate_zero_power, sub_zero, heavisideStepWith_of_pos 1 ht]
          exact zero_lt_one
        have hlt := policySubproblemObj_lt_add_policySubgradient_mul hσ hh hα hlam_pos μ t hH
          le_rfl hq hH_pos hne
        have hg : policySubgradient σ h α lam μ t (heavisideStepWith 1) 0 ≤ 0 :=
          policySubgradient_zero_nonpos_of_sub_nonpos hσ hh hα hμ ht hH hwf
        have hmul : policySubgradient σ h α lam μ t (heavisideStepWith 1) 0 * (q - 0) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr hq)
        linarith
      · rcases lt_or_ge (lam / (μ * α) - σ ^ 2 / h ^ 2)
          (σ ^ 2 * (Real.exp t - 1) / h ^ 2) with hbranch | hbranch
        · rw [optimalPolicyFormula_eq_waterfillingPower (le_of_lt ht) (le_of_lt hwf)
            (le_of_lt hbranch)] at hne ⊢
          have hH : IsHeavisideStep (heavisideStepWith 1) :=
            isHeavisideStep_heavisideStepWith ⟨zero_le_one, le_rfl⟩
          have hH_pos : 0 < heavisideStepWith 1
              (t - instRate σ h (waterfillingPower σ h α lam μ)) := by
            rw [heavisideStepWith_of_pos 1
              (sub_instRate_waterfillingPower_pos hσ hh ht hbranch)]
            exact zero_lt_one
          have hlt := policySubproblemObj_lt_add_policySubgradient_mul hσ hh hα hlam_pos μ t hH
            (waterfillingPower_nonneg σ h α lam μ) hq hH_pos hne
          rw [policySubgradient_waterfillingPower_eq_zero hσ hh hα hμ ht hH hwf hbranch,
            zero_mul, add_zero] at hlt
          exact hlt
        · rw [optimalPolicyFormula_eq_quantileCapPower (le_of_lt ht) hbranch] at hne ⊢
          set C := quantileCapHeavisideMultiplier σ h α lam μ t
          have hC := quantileCapHeavisideMultiplier_pos_and_le_one hσ hh hα hμ hbranch
          have hH : IsHeavisideStep (heavisideStepWith C) :=
            isHeavisideStep_heavisideStepWith ⟨le_of_lt hC.1, hC.2⟩
          have hH_pos : 0 < heavisideStepWith C
              (t - instRate σ h (quantileCapPower σ h t)) := by
            rw [sub_instRate_quantileCapPower_eq_zero hσ hh (le_of_lt ht), heavisideStepWith_zero]
            exact hC.1
          have hlt := policySubproblemObj_lt_add_policySubgradient_mul hσ hh hα hlam_pos μ t hH
            (quantileCapPower_nonneg σ h t) hq hH_pos hne
          rw [policySubgradient_quantileCapPower_eq_zero hσ hh hα hμ (le_of_lt ht) hbranch,
            zero_mul, add_zero] at hlt
          exact hlt

/-- **Uniqueness of the CV@R-Optimal Policy for $\mu > 0$**: Any $p \in [0, \infty)$ that maximizes
`policySubproblemObj σ h α lam μ t` over $[0, \infty)$ is equal to
`optimalPolicyFormula σ h α lam μ t`. -/
theorem eq_optimalPolicyFormula_of_isMaxOn {σ h α lam μ t p : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ)
    (hp : p ∈ Set.Ici 0) (hmax : IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0) p) :
    p = optimalPolicyFormula σ h α lam μ t := by
  by_contra hne
  have hlt := policySubproblemObj_lt_optimalPolicyFormula_of_ne hσ hh hα hlam hμ t hp hne
  have hge := hmax (optimalPolicyFormula_nonneg σ h α lam μ t)
  exact not_lt_of_ge hge hlt

/-! ### 5. Optimal rate expression and risk-neutral waterfilling specialization -/

/-- Exact evaluation of the instantaneous rate at `waterfillingPower` for $\lambda > 0$ and
$\mu > 0$:
$r(p^{\mathrm{wf}}(h), h) = \max\left(\log\left(\frac{\lambda h^2}{\mu \alpha \sigma^2}\right),
0\right)$. -/
theorem instRate_waterfillingPower {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) :
    instRate σ h (waterfillingPower σ h α lam μ) =
      max (Real.log (lam * h ^ 2 / (μ * α * σ ^ 2))) 0 := by
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rcases lt_or_ge (σ ^ 2 / h ^ 2) (lam / (μ * α)) with hwf | hwf
  · rw [instRate_waterfillingPower_of_pos hσ hh hα hμ hwf, eq_comm, max_eq_left_iff]
    rw [← instRate_waterfillingPower_of_pos hσ hh hα hμ hwf]
    exact instRate_nonneg σ h (waterfillingPower_nonneg σ h α lam μ)
  · have hsub : lam / (μ * α) - σ ^ 2 / h ^ 2 ≤ 0 := sub_nonpos.mpr hwf
    rw [waterfillingPower_eq_zero_of_sub_nonpos σ h α lam μ hsub, instRate_zero_power,
      eq_comm, max_eq_right_iff]
    have hpos : 0 < lam * h ^ 2 / (μ * α * σ ^ 2) :=
      div_pos (mul_pos hlam hsq_h) (mul_pos (mul_pos hμ hα) hsq_σ)
    have hle_one : lam * h ^ 2 / (μ * α * σ ^ 2) ≤ 1 := by
      rw [div_le_one (mul_pos (mul_pos hμ hα) hsq_σ)]
      have h1 := (div_le_div_iff₀ (mul_pos hμ hα) hsq_h).mp hwf
      linarith
    exact Real.log_nonpos (le_of_lt hpos) hle_one

/-- Exact evaluation of the instantaneous rate under `optimalPolicyFormula`:
$r(p^*(h), h) = \min\left\{\left(\log\left(\frac{\lambda h^2}{\mu \alpha \sigma^2}\right)\right)_+,
(t)_+\right\}$. -/
theorem instRate_optimalPolicyFormula_eq_min {σ h α lam μ : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) (t : ℝ) :
    instRate σ h (optimalPolicyFormula σ h α lam μ t) =
      min (max (Real.log (lam * h ^ 2 / (μ * α * σ ^ 2))) 0) (max t 0) := by
  rw [optimalPolicyFormula_apply]
  have hmin : instRate σ h (min (waterfillingPower σ h α lam μ) (quantileCapPower σ h t)) =
      min (instRate σ h (waterfillingPower σ h α lam μ))
        (instRate σ h (quantileCapPower σ h t)) := by
    rcases le_total (waterfillingPower σ h α lam μ) (quantileCapPower σ h t) with hle | hle
    · rw [min_eq_left hle, min_eq_left
        (monotoneOn_instRate σ h (waterfillingPower_nonneg σ h α lam μ)
          (quantileCapPower_nonneg σ h t) hle)]
    · rw [min_eq_right hle, min_eq_right
        (monotoneOn_instRate σ h (quantileCapPower_nonneg σ h t)
          (waterfillingPower_nonneg σ h α lam μ) hle)]
  rw [hmin, instRate_waterfillingPower hσ hh hα hlam hμ, instRate_quantileCapPower hσ hh t]

/-- Classical risk-neutral waterfilling power policy
$p^N(h, \cdot) = \left(\frac{\lambda}{\mu} - \frac{\sigma^2}{h^2}\right)_+$. -/
noncomputable def riskNeutralPolicy (σ h lam μ : ℝ) : ℝ :=
  max (lam / μ - σ ^ 2 / h ^ 2) 0

lemma riskNeutralPolicy_def (σ h lam μ : ℝ) :
    riskNeutralPolicy σ h lam μ = max (lam / μ - σ ^ 2 / h ^ 2) 0 := rfl

@[simp, grind =]
lemma riskNeutralPolicy_apply (σ h lam μ : ℝ) :
    riskNeutralPolicy σ h lam μ = max (lam / μ - σ ^ 2 / h ^ 2) 0 := rfl

theorem waterfillingPower_one (σ h lam μ : ℝ) :
    waterfillingPower σ h 1 lam μ = riskNeutralPolicy σ h lam μ := by
  simp [waterfillingPower_apply, riskNeutralPolicy_apply]

/-- At $\alpha = 1$, the risk-aware policy is bounded above by the risk-neutral waterfilling
policy `riskNeutralPolicy`. -/
theorem optimalPolicyFormula_one_le_riskNeutralPolicy (σ h lam μ t : ℝ) :
    optimalPolicyFormula σ h 1 lam μ t ≤ riskNeutralPolicy σ h lam μ := by
  rw [optimalPolicyFormula_apply, waterfillingPower_one]
  exact min_le_left _ _

/-- At $\alpha = 1$, whenever the quantile power cap exceeds the risk-neutral waterfilling power,
`optimalPolicyFormula` coincides with `riskNeutralPolicy`. -/
theorem optimalPolicyFormula_one_eq_riskNeutralPolicy {σ h lam μ t : ℝ}
    (ht : riskNeutralPolicy σ h lam μ ≤ quantileCapPower σ h t) :
    optimalPolicyFormula σ h 1 lam μ t = riskNeutralPolicy σ h lam μ := by
  rw [optimalPolicyFormula_apply, waterfillingPower_one]
  exact min_eq_left ht

/-- As the threshold $t \to \infty$ at $\alpha = 1$, `optimalPolicyFormula σ h 1 lam μ t` is
eventually identically equal to the classical risk-neutral waterfilling policy
`riskNeutralPolicy σ h lam μ`. -/
theorem eventually_optimalPolicyFormula_one_eq_riskNeutralPolicy {σ h : ℝ}
    (hσ : σ ≠ 0) (hh : h ≠ 0) (lam μ : ℝ) :
    ∀ᶠ t in atTop, optimalPolicyFormula σ h 1 lam μ t = riskNeutralPolicy σ h lam μ := by
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hrn_nonneg : 0 ≤ riskNeutralPolicy σ h lam μ := le_max_right _ _
  set T := instRate σ h (riskNeutralPolicy σ h lam μ)
  filter_upwards [eventually_ge_atTop T] with t ht
  apply optimalPolicyFormula_one_eq_riskNeutralPolicy
  have hT_nonneg : 0 ≤ T := instRate_nonneg σ h hrn_nonneg
  have ht_nonneg : 0 ≤ t := hT_nonneg.trans ht
  have hrate_le : instRate σ h (riskNeutralPolicy σ h lam μ) ≤
      instRate σ h (quantileCapPower σ h t) := by
    rw [instRate_quantileCapPower hσ hh t, max_eq_left ht_nonneg]
    exact ht
  exact (strictMonoOn_instRate hσ hh).le_iff_le hrn_nonneg (quantileCapPower_nonneg σ h t) |>.mp
    hrate_le

end Papers.arxiv_2312_01251
