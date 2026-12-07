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

public import Papers.arxiv_2312_01251.OptimalPolicy

/-!
# Eq. (10) Interchangeability Principle and Separable Dual Decomposition

This module formalizes the Section III Eq. (10) interchangeability principle and separable dual
decomposition for Gokberk Yaylali and Dionysios S. Kalogerias, *Stochastic Resource Allocation via
Dual Tail Waterfilling* (`arXiv:2312.01251v2`):

1. Extension of Theorem 1 optimality of `optimalPolicyFormula` and `optimalPolicy` to every fading
   realization $h \in \mathbb{R}$ including $h = 0$.
2. Automatic integrability of `optimalPolicyFormula`, instantaneous rates, and the pointwise
   policy-subproblem supremum integrand on any finite measure `μH` (requiring zero moment
   assumptions on `μH`).
3. Unconditional separable Lagrangian upper bound `lagrangian_le_separableDualObjective_of_nonneg`
   and exact realization at $\mu > 0$ (`lagrangian_optimalPolicyFormula_eq_separableDualObjective`).
4. Full interchangeability equality `dualFunction_eq_sSup_separableDualObjective` for all
   $(\lambda, \mu) \succeq 0$ (both when finite and when unbounded above, via dominated-convergence
   truncation at $\mu = 0$).
5. Unconditional upper boundedness of the per-terminal $t_i$-subproblems
   (`bddAbove_t_subproblem_of_mem_Ioo` via inner regularity) and decoupled decomposition
   `dualFunction_eq_add_sSup_subproblems` / `dualOptimalValue_eq_sInf_separable`.

## Source correspondence

* Eq. (10) interchangeability (`\label{eqn:dual_prob_explicit}`,
  `main.tex:162-168`):
  `isMaxOn_policySubproblemObj_optimalPolicy_all`, `csSup_policySubproblemObj_eq_optimalPolicy_all`,
  `lagrangian_le_separableDualObjective_of_nonneg`,
  `dualFunction_eq_sSup_separableDualObjective`, `bddAbove_t_subproblem_of_mem_Ioo`,
  `dualFunction_eq_add_sSup_subproblems`, `dualOptimalValue_eq_sInf_separable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section Interchangeability

variable {n : ℕ}

/-- Extension of Theorem 1 (`optimalPolicyFormula`) to all $h \in \mathbb{R}$ including $h = 0$
when $\mu > 0$. -/
theorem isMaxOn_policySubproblemObj_optimalPolicyFormula_all {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (h t : ℝ) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0)
      (optimalPolicyFormula σ h α lam μ t) := by
  by_cases hh : h = 0
  · subst hh
    intro q hq
    rw [Set.mem_Ici] at hq
    change policySubproblemObj σ 0 α lam μ t q ≤
      policySubproblemObj σ 0 α lam μ t (optimalPolicyFormula σ 0 α lam μ t)
    have hp0 : optimalPolicyFormula σ 0 α lam μ t = 0 := by
      rw [optimalPolicyFormula_apply]
      have hcap0 : quantileCapPower σ 0 t = 0 := by simp [quantileCapPower_apply]
      rw [hcap0]
      exact min_eq_right (waterfillingPower_nonneg σ 0 α lam μ)
    rw [hp0, policySubproblemObj_apply, policySubproblemObj_apply, instRate_zero_fading,
      instRate_zero_fading]
    have hmul : 0 ≤ μ * q := mul_nonneg hμ.le hq
    linarith
  · exact isMaxOn_policySubproblemObj_optimalPolicyFormula hσ hh hα hlam hμ t

/-- Extension of Theorem 1 (`optimalPolicy`) to all $h \in \mathbb{R}$ including $h = 0$ for all
$(\lambda, \mu) \succeq 0$. -/
theorem isMaxOn_policySubproblemObj_optimalPolicy_all {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (h t : ℝ) :
    IsMaxOn (policySubproblemObj σ h α lam μ t) (Set.Ici 0)
      (optimalPolicy σ h α lam μ t) := by
  by_cases hh : h = 0
  · subst hh
    intro q hq
    rw [Set.mem_Ici] at hq
    change policySubproblemObj σ 0 α lam μ t q ≤
      policySubproblemObj σ 0 α lam μ t (optimalPolicy σ 0 α lam μ t)
    have hp0 : optimalPolicy σ 0 α lam μ t = 0 := by
      rw [optimalPolicy_apply]
      split_ifs
      · rfl
      · simp [quantileCapPower_apply]
      · rw [optimalPolicyFormula_apply]
        have hcap0 : quantileCapPower σ 0 t = 0 := by simp [quantileCapPower_apply]
        rw [hcap0]
        exact min_eq_right (waterfillingPower_nonneg σ 0 α lam μ)
    rw [hp0, policySubproblemObj_apply, policySubproblemObj_apply, instRate_zero_fading,
      instRate_zero_fading]
    have hmul : 0 ≤ μ * q := mul_nonneg hμ hq
    linarith
  · exact isMaxOn_policySubproblemObj_optimalPolicy hσ hh hα hlam hμ t

/-- Closed-form evaluation of `sSup (policySubproblemObj ... '' Set.Ici 0)` at every
$h \in \mathbb{R}$ (including $h = 0$) for all $(\lambda, \mu) \succeq 0$. -/
theorem csSup_policySubproblemObj_eq_optimalPolicy_all {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (h t : ℝ) :
    sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) =
      policySubproblemObj σ h α lam μ t (optimalPolicy σ h α lam μ t) := by
  refine IsGreatest.csSup_eq ⟨⟨optimalPolicy σ h α lam μ t,
    optimalPolicy_nonneg σ h α lam μ t, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact isMaxOn_policySubproblemObj_optimalPolicy_all hσ hα hlam hμ h t hq

/-- Closed-form evaluation of `sSup (policySubproblemObj ... '' Set.Ici 0)` at every
$h \in \mathbb{R}$ via `optimalPolicyFormula` when $\mu > 0$. -/
theorem csSup_policySubproblemObj_eq_optimalPolicyFormula_all {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (h t : ℝ) :
    sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) =
      policySubproblemObj σ h α lam μ t (optimalPolicyFormula σ h α lam μ t) := by
  rw [csSup_policySubproblemObj_eq_optimalPolicy_all hσ hα hlam hμ.le h t,
    optimalPolicy_of_μ_pos σ h α lam hμ t]

/-- Uniform pointwise bound on the closed-form policy: for $\mu > 0$, $\alpha > 0$, and
$\lambda \ge 0$, `optimalPolicyFormula σ h α lam μ t ≤ lam / (μ * α)` for every $h \in \mathbb{R}$.
-/
theorem optimalPolicyFormula_le_div {σ h α lam μ : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (t : ℝ) :
    optimalPolicyFormula σ h α lam μ t ≤ lam / (μ * α) := by
  rw [optimalPolicyFormula_apply]
  refine (min_le_left _ _).trans ?_
  rw [waterfillingPower_apply]
  refine max_le ?_ (div_nonneg hlam (mul_pos hμ hα).le)
  linarith [div_nonneg (sq_nonneg σ) (sq_nonneg h)]

/-- Automatic integrability of `optimalPolicyFormula` on any finite measure `μH` when $\mu > 0$,
$\alpha > 0$, and $\lambda \ge 0$ (no moment condition on `μH` is needed). -/
theorem integrable_optimalPolicyFormula (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    (σ : Fin n → ℝ) {α lam : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hlam : ∀ i, 0 ≤ lam i)
    {μ : ℝ} (hμ : 0 < μ) (t : Fin n → ℝ) (i : Fin n) :
    Integrable (fun h ↦ optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i)) μH := by
  have hmeas : Measurable (fun h : Fin n → ℝ ↦
      optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i)) := by
    simp_rw [optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc 0 (lam i / (μ * α i)) hmeas.aemeasurable (ae_of_all _ fun h ↦ ?_)
  exact ⟨optimalPolicyFormula_nonneg _ _ _ _ _ _,
    optimalPolicyFormula_le_div (hα i) (hlam i) hμ (t i)⟩

/-- Automatic integrability of the optimal-policy instantaneous rate on any finite measure `μH`
whenever $\sigma_i \ne 0$. -/
theorem integrable_instRate_optimalPolicyFormula (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (α lam : Fin n → ℝ) (μ : ℝ) (t : Fin n → ℝ)
    (i : Fin n) :
    Integrable (fun h ↦ instRate (σ i) (h i)
      (optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i))) μH := by
  have hmeas : Measurable (fun h : Fin n → ℝ ↦ instRate (σ i) (h i)
      (optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i))) := by
    simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
      quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc 0 (max (t i) 0) hmeas.aemeasurable (ae_of_all _ fun h ↦ ?_)
  refine ⟨instRate_nonneg _ _ (optimalPolicyFormula_nonneg _ _ _ _ _ _), ?_⟩
  by_cases hh : h i = 0
  · rw [hh, instRate_zero_fading]
    exact le_max_right _ _
  · rw [← instRate_quantileCapPower (hσ i) hh (t i)]
    exact monotoneOn_instRate (σ i) (h i) (optimalPolicyFormula_nonneg _ _ _ _ _ _)
      (quantileCapPower_nonneg _ _ _) (min_le_right _ _)

/-- Automatic integrability of the pointwise policy-subproblem supremum on any finite measure
`μH` for all $\sigma_i \ne 0$, $\alpha_i > 0$, $\lambda_i \ge 0$, and $\mu \ge 0$. -/
theorem integrable_sSup_policySubproblemObj (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {σ α lam : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) (hlam : ∀ i, 0 ≤ lam i)
    {μ : ℝ} (hμ : 0 ≤ μ) (t : Fin n → ℝ) (i : Fin n) :
    Integrable (fun h ↦
      sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0)) μH := by
  have heq : (fun h : Fin n → ℝ ↦
      sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0)) =
      fun h ↦ policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i)
        (optimalPolicy (σ i) (h i) (α i) (lam i) μ (t i)) :=
    funext fun h ↦ csSup_policySubproblemObj_eq_optimalPolicy_all (hσ i) (hα i) (hlam i) hμ
      (h i) (t i)
  rw [heq]
  have hmeas : Measurable (fun h : Fin n → ℝ ↦
      policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i)
        (optimalPolicy (σ i) (h i) (α i) (lam i) μ (t i))) := by
    simp_rw [policySubproblemObj_apply, instRate_apply, optimalPolicy_apply,
      optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc (-(lam i / α i * max (t i) 0)) 0 hmeas.aemeasurable
    (ae_of_all _ fun h ↦ ?_)
  refine ⟨?_, ?_⟩
  · have hle : policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) 0 ≤
        policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i)
          (optimalPolicy (σ i) (h i) (α i) (lam i) μ (t i)) :=
      isMaxOn_policySubproblemObj_optimalPolicy_all (hσ i) (hα i) (hlam i) hμ (h i) (t i) le_rfl
    simpa [policySubproblemObj_apply, instRate_zero_power] using hle
  · rw [policySubproblemObj_apply]
    have h1 : 0 ≤ lam i / α i * max (t i - instRate (σ i) (h i)
        (optimalPolicy (σ i) (h i) (α i) (lam i) μ (t i))) 0 :=
      mul_nonneg (div_nonneg (hlam i) (hα i).le) (le_max_right _ _)
    have h2 : 0 ≤ μ * optimalPolicy (σ i) (h i) (α i) (lam i) μ (t i) :=
      mul_nonneg hμ (optimalPolicy_nonneg _ _ _ _ _ _)
    linarith

/-- **Unconditional separable Lagrangian upper bound**: for any nonnegative multipliers
$(\lambda, \mu) \succeq 0$, $\sigma_i \ne 0$, $\alpha_i > 0$, and admissible $(p, t)$,
$\mathcal{L}(x, p, t, \lambda, \mu) \le \mathrm{separableDualObjective}(x, t, \lambda, \mu)$,
requiring no extra boundedness or integrability assumptions on the supremum integrand. -/
theorem lagrangian_le_separableDualObjective_of_nonneg (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] (f0 : (Fin n → ℝ) → ℝ) {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (hα : ∀ i, 0 < α i) (P0 : ℝ) (x : Fin n → ℝ) {p : (Fin n → ℝ) → (Fin n → ℝ)}
    (hp_nonneg : ∀ h i, 0 ≤ p h i) (hp_int : ∀ i, Integrable (fun h ↦ p h i) μH)
    (hr_int : ∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH)
    (t : Fin n → ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ : ℝ} (hμ : 0 ≤ μ) :
    lagrangian μH f0 σ α P0 x p t lam μ ≤
      separableDualObjective μH f0 σ α P0 x t lam μ := by
  rw [lagrangian_eq_separable μH f0 σ α P0 x hp_nonneg hp_int hr_int t lam μ,
    separableDualObjective_apply]
  have hsum : ∑ i : Fin n, (lam i * t i +
      ∫ h, policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) (p h i) ∂μH) ≤
      ∑ i : Fin n, (lam i * t i +
        ∫ h, sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0) ∂μH) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint_p : Integrable
        (fun h ↦ policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) (p h i)) μH := by
      simp_rw [policySubproblemObj_apply]
      have hmax : Integrable (fun h ↦ max (t i - instRate (σ i) (h i) (p h i)) 0) μH :=
        ((integrable_const (t i)).sub (hr_int i)).sup (integrable_zero _ ℝ μH)
      exact ((hmax.const_mul (lam i / α i)).neg).sub ((hp_int i).const_mul μ)
    have hint_sup := integrable_sSup_policySubproblemObj μH hσ hα hlam hμ t i
    have hint_le : ∫ h, policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) (p h i) ∂μH ≤
        ∫ h, sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0) ∂μH := by
      refine integral_mono hint_p hint_sup fun h ↦ ?_
      rw [csSup_policySubproblemObj_eq_optimalPolicy_all (hσ i) (hα i) (hlam i) hμ (h i) (t i)]
      exact isMaxOn_policySubproblemObj_optimalPolicy_all (hσ i) (hα i) (hlam i) hμ (h i) (t i)
        (hp_nonneg h i)
    linarith
  linarith

/-- **Exact realization of `separableDualObjective` at $\mu > 0$**: plugging in
$p_i^*(h_i) = \mathrm{optimalPolicyFormula}(\sigma_i, h_i, \alpha_i, \lambda_i, \mu, t_i)$
yields exact equality $\mathcal{L}(x, p^*, t, \lambda, \mu) =
\mathrm{separableDualObjective}(x, t, \lambda, \mu)$. -/
theorem lagrangian_optimalPolicyFormula_eq_separableDualObjective
    (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH] (f0 : (Fin n → ℝ) → ℝ)
    {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) (P0 : ℝ) (x t : Fin n → ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ : ℝ} (hμ : 0 < μ) :
    lagrangian μH f0 σ α P0 x
        (fun h i ↦ optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i)) t lam μ =
      separableDualObjective μH f0 σ α P0 x t lam μ := by
  let pStar : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun h i ↦ optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i)
  have hp_nn : ∀ h i, 0 ≤ pStar h i := fun h i ↦ optimalPolicyFormula_nonneg _ _ _ _ _ _
  have hp_int := integrable_optimalPolicyFormula μH σ hα hlam hμ t
  have hr_int := integrable_instRate_optimalPolicyFormula μH hσ α lam μ t
  rw [lagrangian_eq_separable μH f0 σ α P0 x hp_nn hp_int hr_int t lam μ,
    separableDualObjective_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  exact (csSup_policySubproblemObj_eq_optimalPolicyFormula_all (hσ i) (hα i) (hlam i) hμ
    (h i) (t i)).symm

private lemma integrable_truncated_optimalPolicy (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    (σ α lam μ t : ℝ) (k : ℕ) (i : Fin n) :
    Integrable (fun h : Fin n → ℝ ↦ min (optimalPolicy σ (h i) α lam μ t) (k : ℝ)) μH := by
  have hmeas : Measurable (fun h : Fin n → ℝ ↦
      min (optimalPolicy σ (h i) α lam μ t) (k : ℝ)) := by
    simp_rw [optimalPolicy_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
      quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc 0 (k : ℝ) hmeas.aemeasurable (ae_of_all _ fun h ↦ ?_)
  exact ⟨le_min (optimalPolicy_nonneg _ _ _ _ _ _) (Nat.cast_nonneg k), min_le_right _ _⟩

private lemma integrable_instRate_truncated_optimalPolicy (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] {σ : ℝ} (hσ : σ ≠ 0) (α lam μ t : ℝ) (k : ℕ) (i : Fin n) :
    Integrable (fun h : Fin n → ℝ ↦ instRate σ (h i)
      (min (optimalPolicy σ (h i) α lam μ t) (k : ℝ))) μH := by
  have hmeas : Measurable (fun h : Fin n → ℝ ↦ instRate σ (h i)
      (min (optimalPolicy σ (h i) α lam μ t) (k : ℝ))) := by
    simp_rw [instRate_apply, optimalPolicy_apply, optimalPolicyFormula_apply,
      waterfillingPower_apply, quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc 0 (max t 0) hmeas.aemeasurable (ae_of_all _ fun h ↦ ?_)
  have hp_nn : 0 ≤ min (optimalPolicy σ (h i) α lam μ t) (k : ℝ) :=
    le_min (optimalPolicy_nonneg _ _ _ _ _ _) (Nat.cast_nonneg k)
  refine ⟨instRate_nonneg _ _ hp_nn, ?_⟩
  by_cases hh : h i = 0
  · rw [hh, instRate_zero_fading]
    exact le_max_right _ _
  · rw [← instRate_quantileCapPower hσ hh t]
    refine monotoneOn_instRate σ (h i) hp_nn (quantileCapPower_nonneg _ _ _)
      ((min_le_left _ _).trans ?_)
    rw [optimalPolicy_apply]
    split_ifs
    · exact quantileCapPower_nonneg _ _ _
    · exact le_rfl
    · rw [optimalPolicyFormula_apply]; exact min_le_right _ _

private lemma tendsto_integral_truncated_policySubproblemObj_zero (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] {σ α lam : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam)
    (t : ℝ) (i : Fin n) :
    Tendsto (fun k : ℕ ↦ ∫ h : Fin n → ℝ,
        policySubproblemObj σ (h i) α lam 0 t (min (optimalPolicy σ (h i) α lam 0 t) (k : ℝ))
          ∂μH)
      atTop (𝓝 (∫ h : Fin n → ℝ,
        sSup (policySubproblemObj σ (h i) α lam 0 t '' Set.Ici 0) ∂μH)) := by
  have heq : (fun h : Fin n → ℝ ↦
      sSup (policySubproblemObj σ (h i) α lam 0 t '' Set.Ici 0)) =
      fun h ↦ policySubproblemObj σ (h i) α lam 0 t (optimalPolicy σ (h i) α lam 0 t) :=
    funext fun h ↦ csSup_policySubproblemObj_eq_optimalPolicy_all hσ hα hlam le_rfl (h i) t
  rw [heq]
  set M : ℝ := lam / α * max t 0
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ by
      have hmeas : Measurable (fun h : Fin n → ℝ ↦
          policySubproblemObj σ (h i) α lam 0 t
            (min (optimalPolicy σ (h i) α lam 0 t) (k : ℝ))) := by
        simp_rw [policySubproblemObj_apply, instRate_apply, optimalPolicy_apply,
          optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
        fun_prop
      exact hmeas.aestronglyMeasurable)
    (integrable_const M) ?_ ?_
  · intro k
    refine ae_of_all _ fun h ↦ ?_
    rw [policySubproblemObj_apply, zero_mul, sub_zero, Real.norm_eq_abs, abs_neg]
    have hcoeff : 0 ≤ lam / α := div_nonneg hlam hα.le
    have hp_nn : 0 ≤ min (optimalPolicy σ (h i) α lam 0 t) (k : ℝ) :=
      le_min (optimalPolicy_nonneg _ _ _ _ _ _) (Nat.cast_nonneg k)
    have hrate_nn : 0 ≤ instRate σ (h i) (min (optimalPolicy σ (h i) α lam 0 t) (k : ℝ)) :=
      instRate_nonneg _ _ hp_nn
    have hmax_nn : 0 ≤ max (t - instRate σ (h i)
        (min (optimalPolicy σ (h i) α lam 0 t) (k : ℝ))) 0 := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg hcoeff hmax_nn)]
    exact mul_le_mul_of_nonneg_left (max_le ((sub_le_self t hrate_nn).trans (le_max_left t 0))
      (le_max_right t 0)) hcoeff
  · refine ae_of_all _ fun h ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (optimalPolicy σ (h i) α lam 0 t)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hle : optimalPolicy σ (h i) α lam 0 t ≤ (k : ℝ) :=
      hN.trans (by exact_mod_cast hk)
    rw [min_eq_left hle]

private lemma exists_admissible_policy_lagrangian_near_separable (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] (f0 : (Fin n → ℝ) → ℝ) {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0)
    (hα : ∀ i, 0 < α i) (P0 : ℝ) (x t : Fin n → ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {μ : ℝ} (hμ : 0 ≤ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      separableDualObjective μH f0 σ α P0 x t lam μ - ε ≤
        lagrangian μH f0 σ α P0 x p t lam μ := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · have hstep : ∀ i : Fin n, ∃ k : ℕ,
        (∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) 0 (t i) '' Set.Ici 0) ∂μH) -
            ε / ((n : ℝ) + 1) ≤
          ∫ h : Fin n → ℝ, policySubproblemObj (σ i) (h i) (α i) (lam i) 0 (t i)
            (min (optimalPolicy (σ i) (h i) (α i) (lam i) 0 (t i)) (k : ℝ)) ∂μH := by
      intro i
      have htend := tendsto_integral_truncated_policySubproblemObj_zero μH
        (hσ i) (hα i) (hlam i) (t i) i
      have hδ : 0 < ε / ((n : ℝ) + 1) := div_pos hε (by positivity)
      rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend).1 _ (sub_lt_self _ hδ)) with
        ⟨k, hk⟩
      exact ⟨k, (hk k le_rfl).le⟩
    choose k hk using hstep
    let p : (Fin n → ℝ) → (Fin n → ℝ) := fun h i ↦
      min (optimalPolicy (σ i) (h i) (α i) (lam i) 0 (t i)) (k i : ℝ)
    have hp_nn : ∀ h i, 0 ≤ p h i := fun h i ↦
      le_min (optimalPolicy_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _)
    have hp_int : ∀ i, Integrable (fun h ↦ p h i) μH := fun i ↦
      integrable_truncated_optimalPolicy μH (σ i) (α i) (lam i) 0 (t i) (k i) i
    have hr_int : ∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH := fun i ↦
      integrable_instRate_truncated_optimalPolicy μH (hσ i) (α i) (lam i) 0 (t i) (k i) i
    refine ⟨p, hp_nn, hp_int, hr_int, ?_⟩
    rw [lagrangian_eq_separable μH f0 σ α P0 x hp_nn hp_int hr_int t lam 0,
      separableDualObjective_apply]
    have hsum_le : ∑ i : Fin n,
        ((lam i * t i + ∫ h, sSup
          (policySubproblemObj (σ i) (h i) (α i) (lam i) 0 (t i) '' Set.Ici 0) ∂μH) -
            ε / ((n : ℝ) + 1)) ≤
        ∑ i : Fin n, (lam i * t i + ∫ h,
          policySubproblemObj (σ i) (h i) (α i) (lam i) 0 (t i) (p h i) ∂μH) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [hk i]
    have hsum_split :
        ∑ i : Fin n, ((lam i * t i + ∫ h, sSup
          (policySubproblemObj (σ i) (h i) (α i) (lam i) 0 (t i) '' Set.Ici 0) ∂μH) -
            ε / ((n : ℝ) + 1)) =
        (∑ i : Fin n, (lam i * t i + ∫ h, sSup
          (policySubproblemObj (σ i) (h i) (α i) (lam i) 0 (t i) '' Set.Ici 0) ∂μH)) -
          (n : ℝ) * (ε / ((n : ℝ) + 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hε_le : (n : ℝ) * (ε / ((n : ℝ) + 1)) ≤ ε := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by nlinarith [hε.le])
    linarith
  · let pStar : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun h i ↦ optimalPolicyFormula (σ i) (h i) (α i) (lam i) μ (t i)
    refine ⟨pStar, fun _ _ ↦ optimalPolicyFormula_nonneg _ _ _ _ _ _,
      integrable_optimalPolicyFormula μH σ hα hlam hμ_pos t,
      integrable_instRate_optimalPolicyFormula μH hσ α lam μ t, ?_⟩
    rw [lagrangian_optimalPolicyFormula_eq_separableDualObjective μH f0 hσ hα P0 x t hlam hμ_pos]
    linarith

/-- **Eq. (10) Interchangeability Principle (`\label{eqn:dual_prob_explicit}`)**:
for any finite measure `μH`, nonempty `X`, $\sigma_i \ne 0$, $\alpha_i > 0$, and
$(\lambda, \mu) \succeq 0$, the dual function equals the supremum over $(x, t)$ of the
pointwise-maximized separable Lagrangian objective `separableDualObjective` (both when finite
and when unbounded above). -/
theorem dualFunction_eq_sSup_separableDualObjective (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] {X : Set (Fin n → ℝ)} (hX : X.Nonempty) (f0 : (Fin n → ℝ) → ℝ)
    {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) (P0 : ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ : ℝ} (hμ : 0 ≤ μ) :
    dualFunction μH X f0 σ α P0 lam μ =
      sSup {v : ℝ | ∃ x ∈ X, ∃ t : Fin n → ℝ,
        v = separableDualObjective μH f0 σ α P0 x t lam μ} := by
  let S₁ : Set ℝ := {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
    x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
    (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
    v = lagrangian μH f0 σ α P0 x p t lam μ}
  let S₂ : Set ℝ := {v : ℝ | ∃ x ∈ X, ∃ t : Fin n → ℝ,
    v = separableDualObjective μH f0 σ α P0 x t lam μ}
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX
    exact ⟨lagrangian μH f0 σ α P0 x₀ (fun _ _ ↦ 0) (fun _ ↦ 0) lam μ,
      x₀, (fun _ _ ↦ 0), (fun _ ↦ 0), hx₀, (fun _ _ ↦ le_rfl),
      (fun _ ↦ integrable_zero _ _ _), (fun _ ↦ by simp), rfl⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX
    exact ⟨separableDualObjective μH f0 σ α P0 x₀ (fun _ ↦ 0) lam μ, x₀, hx₀, (fun _ ↦ 0), rfl⟩
  have h12 : ∀ a ∈ S₁, ∃ b ∈ S₂, a ≤ b := by
    rintro _ ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
    exact ⟨separableDualObjective μH f0 σ α P0 x t lam μ, ⟨x, hx, t, rfl⟩,
      lagrangian_le_separableDualObjective_of_nonneg μH f0 hσ hα P0 x hp_nn hp_int hr_int
        t hlam hμ⟩
  have h21 : ∀ b ∈ S₂, ∀ ε : ℝ, 0 < ε → ∃ a ∈ S₁, b - ε ≤ a := by
    rintro _ ⟨x, hx, t, rfl⟩ ε hε
    obtain ⟨p, hp_nn, hp_int, hr_int, hle⟩ :=
      exists_admissible_policy_lagrangian_near_separable μH f0 hσ hα P0 x t hlam hμ hε
    exact ⟨lagrangian μH f0 σ α P0 x p t lam μ, ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩, hle⟩
  rw [dualFunction_apply]
  change sSup S₁ = sSup S₂
  by_cases hbdd₁ : BddAbove S₁
  · have hbdd₂ : BddAbove S₂ := by
      rcases hbdd₁ with ⟨M, hM⟩
      refine ⟨M, fun b hb ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨a, ha, hba⟩ := h21 b hb ε hε
      linarith [hM ha]
    refine le_antisymm ?_ ?_
    · refine csSup_le hS₁_ne fun a ha ↦ ?_
      obtain ⟨b, hb, hab⟩ := h12 a ha
      exact hab.trans (le_csSup hbdd₂ hb)
    · refine csSup_le hS₂_ne fun b hb ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨a, ha, hba⟩ := h21 b hb ε hε
      linarith [le_csSup hbdd₁ ha]
  · have hnot₂ : ¬ BddAbove S₂ := fun ⟨M, hM⟩ ↦ hbdd₁ ⟨M, fun a ha ↦ by
      obtain ⟨b, hb, hab⟩ := h12 a ha
      exact hab.trans (hM hb)⟩
    rw [Real.sSup_of_not_bddAbove hbdd₁, Real.sSup_of_not_bddAbove hnot₂]

/-- **Unconditional upper boundedness of the per-terminal $t$-subproblem** for any probability
measure `μH`, $\sigma \ne 0$, $\alpha \in (0, 1)$, $\lambda \ge 0$, and $\mu > 0$ (proved via
inner regularity `tendsto_measure_iUnion_atTop` with zero moment assumptions on `μH`). -/
theorem bddAbove_t_subproblem_of_mem_Ioo (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
    {σ α lam μ : ℝ} (hσ : σ ≠ 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) (hμ : 0 < μ)
    (i : Fin n) :
    BddAbove (Set.range (fun ti : ℝ ↦ lam * ti + ∫ h : Fin n → ℝ,
      sSup (policySubproblemObj σ (h i) α lam μ ti '' Set.Ici 0) ∂μH)) := by
  have hα_pos : 0 < α := hα.1
  have hint : ∀ ti : ℝ, Integrable (fun h : Fin n → ℝ ↦
      sSup (policySubproblemObj σ (h i) α lam μ ti '' Set.Ici 0)) μH := fun ti ↦ by
    have h1 := integrable_sSup_policySubproblemObj μH (σ := fun _ ↦ σ) (α := fun _ ↦ α)
      (lam := fun _ ↦ lam) (fun _ ↦ hσ) (fun _ ↦ hα_pos) (fun _ ↦ hlam) hμ.le (fun _ ↦ ti) i
    simpa using h1
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine ⟨0, ?_⟩
    rintro _ ⟨ti, rfl⟩
    dsimp only
    rw [zero_mul, zero_add]
    refine integral_nonpos_of_ae (ae_of_all _ fun h ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα_pos le_rfl hμ (h i) ti,
      policySubproblemObj_apply]
    have h1 : 0 ≤ (0 : ℝ) / α * max (ti - instRate σ (h i)
        (optimalPolicyFormula σ (h i) α 0 μ ti)) 0 := by simp
    have h2 : 0 ≤ μ * optimalPolicyFormula σ (h i) α 0 μ ti :=
      mul_nonneg hμ.le (optimalPolicyFormula_nonneg _ _ _ _ _ _)
    linarith
  · set q : ℝ := (1 + α) / 2
    have hq_lt : q < 1 := by dsimp [q]; linarith [hα.2]
    have hα_lt_q : α < q := by dsimp [q]; linarith [hα.2]
    let A : ℕ → Set (Fin n → ℝ) := fun k ↦ {h : Fin n → ℝ | |h i| ≤ (k : ℝ)}
    have hA_mono : Monotone A := fun k₁ k₂ hk h hh ↦ by
      simp only [A, Set.mem_ofPred_eq] at hh ⊢
      exact hh.trans (by exact_mod_cast hk)
    have hA_univ : (⋃ k : ℕ, A k) = Set.univ := by
      ext h
      simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge |h i|
    have htend : Tendsto (fun k : ℕ ↦ μH (A k)) atTop (𝓝 1) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := μH) hA_mono
      simpa only [Function.comp_def, hA_univ, measure_univ] using h1
    have hq_lt_enn : ENNReal.ofReal q < 1 := ENNReal.ofReal_lt_one.mpr hq_lt
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp htend).1 (ENNReal.ofReal q) hq_lt_enn)
    have hK_meas : ENNReal.ofReal q ≤ μH (A K) := (hK K le_rfl).le
    have hAK_mset : MeasurableSet (A K) :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
    have hK_real : q ≤ μH.real (A K) := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μH (A K))).mp hK_meas
    set R : ℝ := Real.log (1 + lam / (μ * α) * (K : ℝ) ^ 2 / σ ^ 2)
    have hR_nn : 0 ≤ R := by
      apply Real.log_nonneg
      have hdiv : 0 ≤ lam / (μ * α) * (K : ℝ) ^ 2 / σ ^ 2 := by positivity
      linarith
    refine ⟨lam * R, ?_⟩
    rintro _ ⟨ti, rfl⟩
    have hpt : ∀ h : Fin n → ℝ,
        sSup (policySubproblemObj σ (h i) α lam μ ti '' Set.Ici 0) ≤
          (A K).indicator (fun _ ↦ -(lam / α * max (ti - R) 0)) h := by
      intro h
      rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα_pos hlam_pos.le hμ (h i) ti,
        policySubproblemObj_apply]
      by_cases hmem : h ∈ A K
      · rw [Set.indicator_of_mem hmem]
        have hsq : (h i) ^ 2 ≤ (K : ℝ) ^ 2 := by
          rw [← sq_abs (h i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hmem 2
        have hp_le : optimalPolicyFormula σ (h i) α lam μ ti ≤ lam / (μ * α) :=
          optimalPolicyFormula_le_div hα_pos hlam_pos.le hμ ti
        have harg_le : 1 + optimalPolicyFormula σ (h i) α lam μ ti * (h i) ^ 2 / σ ^ 2 ≤
            1 + lam / (μ * α) * (K : ℝ) ^ 2 / σ ^ 2 := by
          have h1 : optimalPolicyFormula σ (h i) α lam μ ti * (h i) ^ 2 ≤
              lam / (μ * α) * (K : ℝ) ^ 2 :=
            mul_le_mul hp_le hsq (sq_nonneg _) (by positivity)
          have h2 : optimalPolicyFormula σ (h i) α lam μ ti * (h i) ^ 2 / σ ^ 2 ≤
              lam / (μ * α) * (K : ℝ) ^ 2 / σ ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg σ)
          linarith
        have harg_pos : 0 < 1 + optimalPolicyFormula σ (h i) α lam μ ti * (h i) ^ 2 / σ ^ 2 := by
          have : 0 ≤ optimalPolicyFormula σ (h i) α lam μ ti * (h i) ^ 2 / σ ^ 2 :=
            div_nonneg (mul_nonneg (optimalPolicyFormula_nonneg _ _ _ _ _ _) (sq_nonneg _))
              (sq_nonneg _)
          linarith
        have hr_le : instRate σ (h i) (optimalPolicyFormula σ (h i) α lam μ ti) ≤ R := by
          rw [instRate_apply]
          exact Real.log_le_log harg_pos harg_le
        have hmax_ge : max (ti - R) 0 ≤
            max (ti - instRate σ (h i) (optimalPolicyFormula σ (h i) α lam μ ti)) 0 :=
          max_le_max (sub_le_sub_left hr_le ti) le_rfl
        have hmul1 : lam / α * max (ti - R) 0 ≤
            lam / α * max (ti - instRate σ (h i) (optimalPolicyFormula σ (h i) α lam μ ti)) 0 :=
          mul_le_mul_of_nonneg_left hmax_ge (div_nonneg hlam_pos.le hα_pos.le)
        have hmul2 : 0 ≤ μ * optimalPolicyFormula σ (h i) α lam μ ti :=
          mul_nonneg hμ.le (optimalPolicyFormula_nonneg _ _ _ _ _ _)
        linarith
      · rw [Set.indicator_of_notMem hmem]
        have h1 : 0 ≤ lam / α *
            max (ti - instRate σ (h i) (optimalPolicyFormula σ (h i) α lam μ ti)) 0 :=
          mul_nonneg (div_nonneg hlam_pos.le hα_pos.le) (le_max_right _ _)
        have h2 : 0 ≤ μ * optimalPolicyFormula σ (h i) α lam μ ti :=
          mul_nonneg hμ.le (optimalPolicyFormula_nonneg _ _ _ _ _ _)
        linarith
    have hind_int : Integrable ((A K).indicator fun _ ↦ -(lam / α * max (ti - R) 0)) μH :=
      (integrable_const _).indicator hAK_mset
    have hint_le := integral_mono (hint ti) hind_int hpt
    rw [integral_indicator_const _ hAK_mset, smul_eq_mul] at hint_le
    have hq_le : μH.real (A K) * -(lam / α * max (ti - R) 0) ≤
        q * -(lam / α * max (ti - R) 0) := by
      have hneg : -(lam / α * max (ti - R) 0) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (div_nonneg hlam_pos.le hα_pos.le) (le_max_right _ _))
      linarith [mul_le_mul_of_nonpos_right hK_real hneg]
    have hfin : lam * ti + q * -(lam / α * max (ti - R) 0) ≤ lam * R := by
      rcases le_or_gt ti R with hti | hti
      · rw [max_eq_right (sub_nonpos.mpr hti)]
        nlinarith [hlam_pos]
      · rw [max_eq_left (sub_nonneg.mpr hti.le)]
        have hq_div : 1 < q / α := (one_lt_div hα_pos).mpr hα_lt_q
        have hmul_pos : 0 < lam * (ti - R) := mul_pos hlam_pos (sub_pos.mpr hti)
        have hid : lam * ti + q * -(lam / α * (ti - R)) =
            lam * R + lam * (ti - R) * (1 - q / α) := by
          have : α ≠ 0 := hα_pos.ne'
          field_simp
          ring
        rw [hid]
        nlinarith
    linarith

/-- Whenever $(\lambda, \mu) \in \mathrm{dualDomain}$ and `X` is nonempty, the risk-ergodic rate
subproblem objective $x \mapsto f_0(x) - \lambda^T x$ is bounded above on `X`. -/
theorem bddAbove_x_subproblem_of_mem_dualDomain (μH : Measure (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} {f0 : (Fin n → ℝ) → ℝ} {σ α : Fin n → ℝ} {P0 : ℝ}
    {lam : Fin n → ℝ} {μ : ℝ} (hdom : (lam, μ) ∈ dualDomain μH X f0 σ α P0) :
    BddAbove ((fun x ↦ f0 x - ∑ i : Fin n, lam i * x i) '' X) := by
  rcases hdom.2.2 with ⟨M, hM⟩
  refine ⟨M - μ * P0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hlag := hM ⟨x, (fun _ _ ↦ 0), (fun _ ↦ 0), hx, (fun _ _ ↦ le_rfl),
    (fun _ ↦ integrable_zero _ _ _), (fun _ ↦ by simp), rfl⟩
  have hval : lagrangian μH f0 σ α P0 x (fun _ _ ↦ 0) (fun _ ↦ 0) lam μ =
      μ * P0 + (f0 x - ∑ i : Fin n, lam i * x i) := by
    simp only [lagrangian_apply, integral_zero, abs_zero, Finset.sum_const_zero, sub_zero,
      cvarRewardAux_apply, instRate_zero_power, max_self, mul_zero, zero_sub]
    have hsum : ∑ i : Fin n, lam i * -x i = -(∑ i : Fin n, lam i * x i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring
  linarith

/-- Whenever $(\lambda, \mu) \in \mathrm{dualDomain}$ and `X` is nonempty, every $i$-th
threshold subproblem objective is bounded above on $\mathbb{R}$. -/
theorem bddAbove_t_subproblem_of_mem_dualDomain (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : X.Nonempty) {f0 : (Fin n → ℝ) → ℝ}
    {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) {P0 : ℝ}
    {lam : Fin n → ℝ} {μ : ℝ} (hdom : (lam, μ) ∈ dualDomain μH X f0 σ α P0) (i : Fin n) :
    BddAbove (Set.range (fun ti : ℝ ↦ lam i * ti + ∫ h : Fin n → ℝ,
      sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH)) := by
  obtain ⟨x₀, hx₀⟩ := hX
  rcases hdom.2.2 with ⟨M, hM⟩
  let Crest : ℝ := μ * P0 + (f0 x₀ - ∑ j : Fin n, lam j * x₀ j) +
    ∑ j ∈ Finset.univ.erase i, (lam j * 0 + ∫ h : Fin n → ℝ,
      sSup (policySubproblemObj (σ j) (h j) (α j) (lam j) μ 0 '' Set.Ici 0) ∂μH)
  refine ⟨M - Crest, ?_⟩
  rintro _ ⟨ti, rfl⟩
  classical
  let tVec : Fin n → ℝ := Function.update (0 : Fin n → ℝ) i ti
  have hsep_le : separableDualObjective μH f0 σ α P0 x₀ tVec lam μ ≤ M := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hp_nn, hp_int, hr_int, hle⟩ :=
      exists_admissible_policy_lagrangian_near_separable μH f0 hσ hα P0 x₀ tVec hdom.1
        hdom.2.1 hε
    have hlag := hM ⟨x₀, p, tVec, hx₀, hp_nn, hp_int, hr_int, rfl⟩
    linarith
  have hsep_eq : separableDualObjective μH f0 σ α P0 x₀ tVec lam μ =
      Crest + (lam i * ti + ∫ h : Fin n → ℝ,
        sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH) := by
    have hsum_split : (∑ j : Fin n, (lam j * tVec j + ∫ h : Fin n → ℝ,
        sSup (policySubproblemObj (σ j) (h j) (α j) (lam j) μ (tVec j) '' Set.Ici 0) ∂μH)) =
        (lam i * ti + ∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH) +
        ∑ j ∈ Finset.univ.erase i, (lam j * 0 + ∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ j) (h j) (α j) (lam j) μ 0 '' Set.Ici 0) ∂μH) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hself : tVec i = ti := Function.update_self i ti (0 : Fin n → ℝ)
      rw [hself]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : tVec j = 0 := Function.update_of_ne (Finset.ne_of_mem_erase hj) ti (0 : Fin n → ℝ)
      rw [hj0]
    rw [separableDualObjective_apply, hsum_split]
    dsimp only [Crest]
    ring
  linarith

/-- **Eq. (10) Full Separable Dual Decomposition (`\label{eqn:dual_prob_explicit}`)**:
for every $(\lambda, \mu) \in \mathrm{dualDomain}$, the dual function decomposes additively into
$\mu P_0$, the risk-ergodic rate supremum, and the sum of per-terminal threshold subproblem
suprema. -/
theorem dualFunction_eq_add_sSup_subproblems (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : X.Nonempty) (f0 : (Fin n → ℝ) → ℝ)
    {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) {P0 : ℝ}
    {lam : Fin n → ℝ} {μ : ℝ} (hdom : (lam, μ) ∈ dualDomain μH X f0 σ α P0) :
    dualFunction μH X f0 σ α P0 lam μ =
      μ * P0 + sSup ((fun x ↦ f0 x - ∑ i : Fin n, lam i * x i) '' X) +
        ∑ i : Fin n, sSup (Set.range (fun ti : ℝ ↦ lam i * ti + ∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH)) := by
  rw [dualFunction_eq_sSup_separableDualObjective μH hX f0 hσ hα P0 hdom.1 hdom.2.1]
  let A : Set ℝ := (fun x ↦ f0 x - ∑ i : Fin n, lam i * x i) '' X
  let B : Fin n → Set ℝ := fun i ↦ Set.range (fun ti : ℝ ↦ lam i * ti + ∫ h : Fin n → ℝ,
    sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH)
  let S : Set ℝ := {v : ℝ | ∃ x ∈ X, ∃ t : Fin n → ℝ,
    v = separableDualObjective μH f0 σ α P0 x t lam μ}
  have hA_ne : A.Nonempty := hX.image _
  have hB_ne : ∀ i, (B i).Nonempty := fun i ↦ Set.range_nonempty _
  have hS_ne : S.Nonempty :=
    let ⟨x₀, hx₀⟩ := hX
    ⟨separableDualObjective μH f0 σ α P0 x₀ (fun _ ↦ 0) lam μ, x₀, hx₀, fun _ ↦ 0, rfl⟩
  have hA_bdd : BddAbove A := bddAbove_x_subproblem_of_mem_dualDomain μH hdom
  have hB_bdd : ∀ i, BddAbove (B i) :=
    bddAbove_t_subproblem_of_mem_dualDomain μH hX hσ hα hdom
  change sSup S = μ * P0 + sSup A + ∑ i : Fin n, sSup (B i)
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro _ ⟨x, hx, t, rfl⟩
    rw [separableDualObjective_apply]
    have hx_le : f0 x - ∑ i : Fin n, lam i * x i ≤ sSup A :=
      le_csSup hA_bdd ⟨x, hx, rfl⟩
    have ht_le : ∑ i : Fin n, (lam i * t i + ∫ h : Fin n → ℝ,
        sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0) ∂μH) ≤
        ∑ i : Fin n, sSup (B i) :=
      Finset.sum_le_sum fun i _ ↦ le_csSup (hB_bdd i) ⟨t i, rfl⟩
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hbddS : BddAbove S := by
      refine ⟨μ * P0 + sSup A + ∑ i : Fin n, sSup (B i), ?_⟩
      rintro _ ⟨x, hx, t, rfl⟩
      rw [separableDualObjective_apply]
      have hx_le := le_csSup hA_bdd ⟨x, hx, rfl⟩
      have ht_le : ∑ i : Fin n, (lam i * t i + ∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0) ∂μH) ≤
          ∑ i : Fin n, sSup (B i) :=
        Finset.sum_le_sum fun i _ ↦ le_csSup (hB_bdd i) ⟨t i, rfl⟩
      linarith
    set δ : ℝ := ε / ((n : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨a, haA, ha_gt⟩ := exists_lt_of_lt_csSup hA_ne (sub_lt_self (sSup A) hδ)
    rcases haA with ⟨x, hx, rfl⟩
    have hbt : ∀ i : Fin n, ∃ ti : ℝ,
        sSup (B i) - δ < lam i * ti + ∫ h : Fin n → ℝ,
          sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ ti '' Set.Ici 0) ∂μH := by
      intro i
      obtain ⟨b, ⟨ti, rfl⟩, hb_gt⟩ := exists_lt_of_lt_csSup (hB_ne i) (sub_lt_self (sSup (B i)) hδ)
      exact ⟨ti, hb_gt⟩
    choose t ht_gt using hbt
    have hsum_gt : ∑ i : Fin n, (sSup (B i) - δ) ≤ ∑ i : Fin n, (lam i * t i + ∫ h : Fin n → ℝ,
        sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0) ∂μH) :=
      Finset.sum_le_sum fun i _ ↦ (ht_gt i).le
    have hsum_split : ∑ i : Fin n, (sSup (B i) - δ) = (∑ i : Fin n, sSup (B i)) - (n : ℝ) * δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hδ_sum : δ + (n : ℝ) * δ = ε := by
      dsimp [δ]
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hmemS : separableDualObjective μH f0 σ α P0 x t lam μ ≤ sSup S :=
      le_csSup hbddS ⟨x, hx, t, rfl⟩
    rw [separableDualObjective_apply] at hmemS
    linarith

/-- **Eq. (10) Dual Optimal Value Formula (`\label{eqn:dual_prob_explicit}`)**:
$D^* = \inf_{(\lambda, \mu) \in \mathrm{dualDomain}} \left\{ \mu P_0 + \sup_{x \in \mathcal{X}}
(f_0(x) - \lambda^T x) + \sum_{i=1}^n \sup_{t_i \in \mathbb{R}} \left(\lambda_i t_i +
\mathbb{E}\left[\sup_{p_i \ge 0} \left\{-\frac{\lambda_i}{\alpha_i}(t_i - r_i(p_i, h_i))_+ -
\mu p_i\right\}\right]\right) \right\}$. -/
theorem dualOptimalValue_eq_sInf_separable (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : X.Nonempty) (f0 : (Fin n → ℝ) → ℝ)
    {σ α : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) (hα : ∀ i, 0 < α i) (P0 : ℝ) :
    dualOptimalValue μH X f0 σ α P0 =
      sInf {v : ℝ | ∃ Λ ∈ dualDomain μH X f0 σ α P0,
        v = Λ.2 * P0 + sSup ((fun x ↦ f0 x - ∑ i : Fin n, Λ.1 i * x i) '' X) +
          ∑ i : Fin n, sSup (Set.range (fun ti : ℝ ↦ Λ.1 i * ti + ∫ h : Fin n → ℝ,
            sSup (policySubproblemObj (σ i) (h i) (α i) (Λ.1 i) Λ.2 ti '' Set.Ici 0) ∂μH))} := by
  rw [dualOptimalValue_apply]
  congr 1
  ext v
  constructor
  · rintro ⟨Λ, hdom, rfl⟩
    exact ⟨Λ, hdom, dualFunction_eq_add_sSup_subproblems μH hX f0 hσ hα hdom⟩
  · rintro ⟨Λ, hdom, rfl⟩
    exact ⟨Λ, hdom, (dualFunction_eq_add_sSup_subproblems μH hX f0 hσ hα hdom).symm⟩

end Interchangeability

end Papers.arxiv_2312_01251
