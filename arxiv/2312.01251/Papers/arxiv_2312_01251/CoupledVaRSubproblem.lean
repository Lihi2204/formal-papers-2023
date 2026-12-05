module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Stochastic Resource Allocation via Dual Tail Waterfilling", arXiv:2312.01251 (v1),
   https://arxiv.org/abs/2312.01251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01251.OptimalVaR

/-!
# Coupled VaR Subproblem, Repaired Supergradient, and Theorem 2 Refutation

This module formalizes the re-optimized coupled Value-at-Risk subproblem from Section III-B and
Eq. (10) of Gokberk Yaylali and Dionysios S. Kalogerias, *Stochastic Resource Allocation via Dual
Tail Waterfilling* (`arXiv:2312.01251v1`), together with the risk-ergodic rate optimality
predicate (`\label{eqn:x_closed_form}`):

1. **Coupled $t$-subproblem objective and Eq. (10) equivalence**:
   - `coupledVarSubproblemObj`, `coupledVarSubproblemObj_zero`,
     `coupledVarSubproblemObj_eq_cvarRewardAux_sub`, and `lam_mul_coupledVarSubproblemObj_eq`.
   - Joint concavity of `policySubproblemObj` (`concaveOn_policySubproblemObj_prod`) and global
     envelope concavity of `coupledVarSubproblemObj` (`concaveOn_coupledVarSubproblemObj`).
2. **Repaired exact coupled envelope supergradient**:
   - `coupledVarSubgradientIntegrand`, `coupledVarSubgradient`,
     `coupledVarSubproblemObj_le_add_coupledVarSubgradient_mul`, and exact Branch-2 decomposition
     `coupledVarSubgradient_of_pos_eq`, isolating the missing term
     $-\frac{\mu}{\lambda}\int_{h > b_t} \frac{\sigma^2 e^t}{h^2}\, dF_h(h)$.
3. **Universal refutation of Theorem 2 on the coupled objective (`\label{thr:optimal_var}`,
   `\label{eqn:t_subproblem}`, `main.tex:278-339`)**:
   - Quantitative upper bound `coupledVarSubproblemObj_rayleigh_upper_bound` and sign separation
     `coupledVarSubproblemObj_lt_at_optimalVaR_example` on `ProbabilityTheory.rayleighMeasure 1`.
   - Non-vacuity `standingHypotheses_theorem2_nonvacuous` and universal disproof
     `not_theorem2_optimalVaR_isMaxOn_coupledVarSubproblemObj` under standard Lean axioms.
4. **Risk-ergodic rate subproblem predicate** (`IsOptimalRiskErgodicRate`).

## Formalization notes

See `Papers/arxiv-2312.01251/README.md` (`## Refuted Key Results` and `## Formalization Notes`,
Item 3) for Theorem 2 (`main.tex:278-339`) on the re-optimized coupled objective
`coupledVarSubproblemObj`.
-/

public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Coupled $t$-Subproblem Objective and Envelope Concavity -/

/-- Coupled $t$-subproblem objective $G^*(t) = t - \frac{1}{\alpha} \mathbb{E}[(t - r(p^*(t, h),
h))_+] - \frac{\mu}{\lambda} \mathbb{E}[p^*(t, h)]$ in which $p^*(t, h)$ varies with $t$. -/
@[expose] noncomputable def coupledVarSubproblemObj (μFading : Measure ℝ)
    (σ α lam μ t : ℝ) : ℝ :=
  t - α⁻¹ * (∫ h, max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0 ∂μFading) -
    (μ / lam) * ∫ h, optimalPolicyFormula σ h α lam μ t ∂μFading

lemma coupledVarSubproblemObj_def (μFading : Measure ℝ) (σ α lam μ t : ℝ) :
    coupledVarSubproblemObj μFading σ α lam μ t =
      t - α⁻¹ * (∫ h, max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0 ∂μFading) -
        (μ / lam) * ∫ h, optimalPolicyFormula σ h α lam μ t ∂μFading := rfl

@[simp, grind =]
lemma coupledVarSubproblemObj_apply (μFading : Measure ℝ) (σ α lam μ t : ℝ) :
    coupledVarSubproblemObj μFading σ α lam μ t =
      t - α⁻¹ * (∫ h, max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0 ∂μFading) -
        (μ / lam) * ∫ h, optimalPolicyFormula σ h α lam μ t ∂μFading := rfl

/-- At $t = 0$, the quantile-cap power and optimal policy vanish identically, so
`coupledVarSubproblemObj μFading σ α lam μ 0 = 0`. -/
theorem coupledVarSubproblemObj_zero (μFading : Measure ℝ) (σ α lam μ : ℝ) :
    coupledVarSubproblemObj μFading σ α lam μ 0 = 0 := by
  have hp0 : ∀ h, optimalPolicyFormula σ h α lam μ 0 = 0 := fun h ↦ by
    rw [optimalPolicyFormula_apply]
    have hcap : quantileCapPower σ h 0 = 0 := by simp [quantileCapPower_apply]
    rw [hcap]
    exact min_eq_right (waterfillingPower_nonneg σ h α lam μ)
  simp_rw [coupledVarSubproblemObj_apply, hp0]
  simp

/-- For every $t \ge 0$ and $\sigma \ne 0$, the shortfall $(t - r(p^*(t, h), h))_+$ coincides
pointwise with the uncapped waterfilling shortfall $(t - r(p^{\mathrm{wf}}(h), h))_+$. -/
theorem max_sub_instRate_optimalPolicyFormula_eq {σ α lam μ : ℝ} (hσ : σ ≠ 0)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0 =
      max (t - instRate σ h (waterfillingPower σ h α lam μ)) 0 := by
  rw [instRate_optimalPolicyFormula_eq_min_optimalVaRFromQuantile hσ hα hlam hμ,
    ← instRate_waterfillingPower_eq_optimalVaRFromQuantile hσ hα hlam hμ, max_eq_left ht]
  rcases le_total (instRate σ h (waterfillingPower σ h α lam μ)) t with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle, sub_self, max_self, max_eq_right (sub_nonpos.mpr hle)]

/-- For $t \ge 0$ and $\sigma \ne 0$, the CV@R reward auxiliary objective of the capped policy
equals that of the uncapped waterfilling policy. -/
theorem cvarRewardAux_instRate_optimalPolicyFormula_eq (μFading : Measure ℝ) {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    cvarRewardAux μFading α (fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t)) t =
      cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t := by
  simp_rw [cvarRewardAux_apply, max_sub_instRate_optimalPolicyFormula_eq hσ hα hlam hμ _ ht]

/-- Decomposition of `coupledVarSubproblemObj` for $t \ge 0$ into the uncapped waterfilling CV@R
reward objective minus the $t$-dependent expected power cost. -/
theorem coupledVarSubproblemObj_eq_cvarRewardAux_sub (μFading : Measure ℝ) {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    coupledVarSubproblemObj μFading σ α lam μ t =
      cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t -
        (μ / lam) * ∫ h, optimalPolicyFormula σ h α lam μ t ∂μFading := by
  rw [coupledVarSubproblemObj_apply, ← cvarRewardAux_apply,
    cvarRewardAux_instRate_optimalPolicyFormula_eq μFading hσ hα hlam hμ ht]

private lemma integrable_optimalPolicyFormula_real (μFading : Measure ℝ) [IsFiniteMeasure μFading]
    (σ : ℝ) {α lam μ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (t : ℝ) :
    Integrable (fun h ↦ optimalPolicyFormula σ h α lam μ t) μFading := by
  have hmeas : Measurable (fun h : ℝ ↦ optimalPolicyFormula σ h α lam μ t) := by
    simp_rw [optimalPolicyFormula_apply, waterfillingPower_apply, quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc 0 (lam / (μ * α)) hmeas.aemeasurable (ae_of_all _ fun h ↦ ?_)
  exact ⟨optimalPolicyFormula_nonneg _ _ _ _ _ _, optimalPolicyFormula_le_div hα hlam hμ t⟩

private lemma integrable_instRate_optimalPolicyFormula_real (μFading : Measure ℝ)
    [IsFiniteMeasure μFading] {σ : ℝ} (hσ : σ ≠ 0) (α lam μ t : ℝ) :
    Integrable (fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t)) μFading := by
  have hmeas : Measurable (fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t)) := by
    simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
      quantileCapPower_apply]
    fun_prop
  refine Integrable.of_mem_Icc 0 (max t 0) hmeas.aemeasurable (ae_of_all _ fun h ↦ ?_)
  exact ⟨instRate_nonneg _ _ (optimalPolicyFormula_nonneg _ _ _ _ _ _),
    instRate_optimalPolicyFormula_le_max hσ h α lam μ t⟩

private lemma integrable_sSup_policySubproblemObj_real (μFading : Measure ℝ)
    [IsFiniteMeasure μFading] {σ α lam μ : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (t : ℝ) :
    Integrable (fun h ↦ sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0)) μFading := by
  have heq : (fun h : ℝ ↦ sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0)) =
      fun h ↦ -(lam / α * max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0) -
        μ * optimalPolicyFormula σ h α lam μ t := by
    ext h
    rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam hμ h t,
      policySubproblemObj_apply]
  rw [heq]
  have hr := integrable_instRate_optimalPolicyFormula_real μFading hσ α lam μ t
  have hmax : Integrable
      (fun h ↦ max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0) μFading :=
    ((integrable_const t).sub hr).sup (integrable_zero ℝ ℝ μFading)
  have hp := integrable_optimalPolicyFormula_real μFading σ hα hlam hμ t
  exact ((hmax.const_mul (lam / α)).neg).sub (hp.const_mul μ)

/-- Exact identification of `lam * coupledVarSubproblemObj` with the Eq. (10) separable threshold
subproblem `lam * t + ∫ h, sSup (policySubproblemObj ... '' Set.Ici 0) ∂μFading`. -/
theorem lam_mul_coupledVarSubproblemObj_eq (μFading : Measure ℝ) [IsFiniteMeasure μFading]
    {σ α lam μ : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 ≤ lam) (hμ : 0 < μ) (t : ℝ) :
    lam * coupledVarSubproblemObj μFading σ α lam μ t =
      lam * t + ∫ h, sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) ∂μFading := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp_rw [zero_mul, zero_add]
    have hzero : (fun h : ℝ ↦ sSup (policySubproblemObj σ h α 0 μ t '' Set.Ici 0)) =
        fun _ ↦ 0 := by
      ext h
      rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα le_rfl hμ h t,
        optimalPolicyFormula_of_lam_eq_zero σ h hα.le hμ.le t, policySubproblemObj_apply]
      simp
    rw [hzero, integral_zero]
  · have hr := integrable_instRate_optimalPolicyFormula_real μFading hσ α lam μ t
    have hmax : Integrable
        (fun h ↦ max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0) μFading :=
      ((integrable_const t).sub hr).sup (integrable_zero ℝ ℝ μFading)
    have hp := integrable_optimalPolicyFormula_real μFading σ hα hlam hμ t
    have hint_eq :
        ∫ h, sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) ∂μFading =
          -(lam / α * ∫ h, max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0 ∂μFading) -
            μ * ∫ h, optimalPolicyFormula σ h α lam μ t ∂μFading := by
      have hfun : (fun h : ℝ ↦ sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0)) =
          fun h ↦ -(lam / α * max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0) -
            μ * optimalPolicyFormula σ h α lam μ t := by
        ext h
        rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam hμ h t,
          policySubproblemObj_apply]
      have hneg : Integrable
          (fun h ↦ -(lam / α * max (t - instRate σ h (optimalPolicyFormula σ h α lam μ t)) 0))
          μFading :=
        (hmax.const_mul (lam / α)).neg
      rw [hfun, integral_sub hneg (hp.const_mul μ), integral_neg,
        integral_const_mul, integral_const_mul]
    rw [hint_eq, coupledVarSubproblemObj_apply]
    have hlam0 : lam ≠ 0 := hlam_pos.ne'
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
    ring

/-- **Joint concavity** of `(t, p) ↦ policySubproblemObj σ h α lam μ t p` on $\mathbb{R} \times
[0, \infty)$. -/
theorem concaveOn_policySubproblemObj_prod (σ h : ℝ) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) (μ : ℝ) :
    ConcaveOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ))
      (fun z : ℝ × ℝ ↦ policySubproblemObj σ h α lam μ z.1 z.2) := by
  refine ⟨convex_univ.prod (convex_Ici 0), ?_⟩
  rintro ⟨t₁, p₁⟩ ⟨_, hp₁⟩ ⟨t₂, p₂⟩ ⟨_, hp₂⟩ a b ha hb hab
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    policySubproblemObj_apply]
  have hconc := (concaveOn_instRate σ h).2 hp₁ hp₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  have hmax_le :
      max (a * t₁ + b * t₂ - instRate σ h (a * p₁ + b * p₂)) 0 ≤
        a * max (t₁ - instRate σ h p₁) 0 + b * max (t₂ - instRate σ h p₂) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have h1 : a * (t₁ - instRate σ h p₁) ≤ a * max (t₁ - instRate σ h p₁) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * (t₂ - instRate σ h p₂) ≤ b * max (t₂ - instRate σ h p₂) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hb
    linarith
  have hcoef : 0 ≤ lam / α := div_nonneg hlam hα.le
  have hscaled := mul_le_mul_of_nonneg_left hmax_le hcoef
  linarith

/-- **Envelope concavity** of `coupledVarSubproblemObj`: under `[IsFiniteMeasure μFading]`,
$\sigma \ne 0$, $\alpha > 0$, $\lambda > 0$, and $\mu > 0$, `t ↦ coupledVarSubproblemObj ... t`
is globally concave on $\mathbb{R}$. -/
theorem concaveOn_coupledVarSubproblemObj (μFading : Measure ℝ) [IsFiniteMeasure μFading]
    {σ α lam μ : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) :
    ConcaveOn ℝ Set.univ (coupledVarSubproblemObj μFading σ α lam μ) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set t : ℝ := a * t₁ + b * t₂
  have hpt : ∀ h : ℝ,
      a * sSup (policySubproblemObj σ h α lam μ t₁ '' Set.Ici 0) +
        b * sSup (policySubproblemObj σ h α lam μ t₂ '' Set.Ici 0) ≤
        sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) := by
    intro h
    rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam.le hμ h t₁,
      csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam.le hμ h t₂,
      csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam.le hμ h t]
    set p₁ := optimalPolicyFormula σ h α lam μ t₁
    set p₂ := optimalPolicyFormula σ h α lam μ t₂
    have hp₁_nn : (0 : ℝ) ≤ p₁ := optimalPolicyFormula_nonneg _ _ _ _ _ _
    have hp₂_nn : (0 : ℝ) ≤ p₂ := optimalPolicyFormula_nonneg _ _ _ _ _ _
    have hconc := (concaveOn_policySubproblemObj_prod σ h hα hlam.le μ).2
      (Set.mk_mem_prod (Set.mem_univ t₁) hp₁_nn)
      (Set.mk_mem_prod (Set.mem_univ t₂) hp₂_nn) ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hconc
    have hmax := isMaxOn_policySubproblemObj_optimalPolicyFormula_all hσ hα hlam.le hμ h t
      (add_nonneg (mul_nonneg ha hp₁_nn) (mul_nonneg hb hp₂_nn))
    exact hconc.trans hmax
  have hint1 := integrable_sSup_policySubproblemObj_real μFading hσ hα hlam.le hμ t₁
  have hint2 := integrable_sSup_policySubproblemObj_real μFading hσ hα hlam.le hμ t₂
  have hint := integrable_sSup_policySubproblemObj_real μFading hσ hα hlam.le hμ t
  have hint_le := integral_mono ((hint1.const_mul a).add (hint2.const_mul b)) hint hpt
  have hint_lhs :
      (∫ h, ((fun h ↦ a * sSup (policySubproblemObj σ h α lam μ t₁ '' Set.Ici 0)) +
        (fun h ↦ b * sSup (policySubproblemObj σ h α lam μ t₂ '' Set.Ici 0))) h ∂μFading) =
        a * (∫ h, sSup (policySubproblemObj σ h α lam μ t₁ '' Set.Ici 0) ∂μFading) +
          b * (∫ h, sSup (policySubproblemObj σ h α lam μ t₂ '' Set.Ici 0) ∂μFading) := by
    dsimp only [Pi.add_apply]
    rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul,
      integral_const_mul]
  rw [hint_lhs] at hint_le
  have heq1 := lam_mul_coupledVarSubproblemObj_eq μFading hσ hα hlam.le hμ t₁
  have heq2 := lam_mul_coupledVarSubproblemObj_eq μFading hσ hα hlam.le hμ t₂
  have heq := lam_mul_coupledVarSubproblemObj_eq μFading hσ hα hlam.le hμ t
  have hmul_le :
      lam * (a * coupledVarSubproblemObj μFading σ α lam μ t₁ +
        b * coupledVarSubproblemObj μFading σ α lam μ t₂) ≤
        lam * coupledVarSubproblemObj μFading σ α lam μ t := by
    have hid :
        lam * (a * coupledVarSubproblemObj μFading σ α lam μ t₁ +
          b * coupledVarSubproblemObj μFading σ α lam μ t₂) =
          a * (lam * coupledVarSubproblemObj μFading σ α lam μ t₁) +
            b * (lam * coupledVarSubproblemObj μFading σ α lam μ t₂) := by ring
    rw [hid, heq1, heq2, heq]
    dsimp only [t]
    linarith
  exact le_of_mul_le_mul_left hmul_le hlam

/-! ### 2. Exact Coupled Envelope Supergradient and Branch-2 Decomposition -/

/-- Pointwise joint-KKT Heaviside selection $H_h[t - r(p^*(t, h), h)]$ in the exact subgradient
of `coupledVarSubproblemObj`: vanishes for $t < 0$, equals $1$ on Branch 0/1 (and at $h = 0$), and
equals `quantileCapHeavisideMultiplier` $\frac{\mu \alpha \sigma^2 e^t}{\lambda h^2} \in (0, 1]$
on the Branch-2 crease $t = r(p^*(t, h), h)$. -/
@[expose] noncomputable def coupledVarSubgradientIntegrand (σ h α lam μ t : ℝ) : ℝ :=
  if t < 0 then 0
  else if h = 0 then 1
  else min 1 (quantileCapHeavisideMultiplier σ h α lam μ t)

lemma coupledVarSubgradientIntegrand_def (σ h α lam μ t : ℝ) :
    coupledVarSubgradientIntegrand σ h α lam μ t =
      if t < 0 then 0
      else if h = 0 then 1
      else min 1 (quantileCapHeavisideMultiplier σ h α lam μ t) := rfl

@[simp, grind =]
lemma coupledVarSubgradientIntegrand_apply (σ h α lam μ t : ℝ) :
    coupledVarSubgradientIntegrand σ h α lam μ t =
      if t < 0 then 0
      else if h = 0 then 1
      else min 1 (quantileCapHeavisideMultiplier σ h α lam μ t) := rfl

/-- Exact concave supergradient of `coupledVarSubproblemObj` at $t \in \mathbb{R}$:
$1 - \frac{1}{\alpha} \mathbb{E}[\mathrm{coupledVarSubgradientIntegrand}(\sigma, h, \alpha,
\lambda, \mu, t)]$. -/
@[expose] noncomputable def coupledVarSubgradient (μFading : Measure ℝ)
    (σ α lam μ t : ℝ) : ℝ :=
  1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading

lemma coupledVarSubgradient_def (μFading : Measure ℝ) (σ α lam μ t : ℝ) :
    coupledVarSubgradient μFading σ α lam μ t =
      1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading := rfl

@[simp, grind =]
lemma coupledVarSubgradient_apply (μFading : Measure ℝ) (σ α lam μ t : ℝ) :
    coupledVarSubgradient μFading σ α lam μ t =
      1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading := rfl

private lemma coupledVarSubgradientIntegrand_mem_Icc {σ h α lam μ t : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    coupledVarSubgradientIntegrand σ h α lam μ t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coupledVarSubgradientIntegrand_apply]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    rw [quantileCapHeavisideMultiplier_apply]
    positivity

private lemma integrable_coupledVarSubgradientIntegrand (μFading : Measure ℝ)
    [IsFiniteMeasure μFading] (σ : ℝ) {α lam μ : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (t : ℝ) :
    Integrable (fun h ↦ coupledVarSubgradientIntegrand σ h α lam μ t) μFading := by
  have hmeas : Measurable (fun h : ℝ ↦ coupledVarSubgradientIntegrand σ h α lam μ t) := by
    simp_rw [coupledVarSubgradientIntegrand_apply]
    by_cases ht : t < 0
    · simp [ht]
    · simp only [ht, ite_false]
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      simp_rw [quantileCapHeavisideMultiplier_apply]
      fun_prop
  exact Integrable.of_mem_Icc 0 1 hmeas.aemeasurable
    (ae_of_all _ fun h ↦ coupledVarSubgradientIntegrand_mem_Icc hα hlam hμ)

private lemma coupledVarSubgradientIntegrand_eq_and_policySubgrad_nonpos {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) (h t : ℝ) :
    let c := coupledVarSubgradientIntegrand σ h α lam μ t
    let H := heavisideStepWith c
    let pStar := optimalPolicyFormula σ h α lam μ t
    H (t - instRate σ h pStar) = c ∧
      ∀ p' ≥ (0 : ℝ), policySubgradient σ h α lam μ t H pStar * (p' - pStar) ≤ 0 := by
  dsimp only
  set c := coupledVarSubgradientIntegrand σ h α lam μ t
  set H := heavisideStepWith c
  set pStar := optimalPolicyFormula σ h α lam μ t
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := coupledVarSubgradientIntegrand_mem_Icc hα.le hlam.le hμ.le
  have hH : IsHeavisideStep H := isHeavisideStep_heavisideStepWith hc
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hc0 : c = 0 := by simp [c, coupledVarSubgradientIntegrand_apply, ht_neg]
    have hp0 : pStar = 0 := optimalPolicyFormula_of_t_nonpos σ h α lam μ ht_neg.le
    have hHu : H (t - instRate σ h pStar) = 0 := by
      rw [hp0, instRate_zero_power, sub_zero]
      exact heavisideStepWith_of_neg c ht_neg
    refine ⟨hHu.trans hc0.symm, fun p' hp' ↦ ?_⟩
    rw [policySubgradient_apply, hHu, hp0, sub_zero, mul_zero, zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp'
  · have hp0 : pStar = 0 := optimalPolicyFormula_of_t_nonpos σ h α lam μ le_rfl
    have hHu : H (0 - instRate σ h pStar) = c := by
      rw [hp0, instRate_zero_power, sub_zero]
      exact heavisideStepWith_zero c
    refine ⟨hHu, fun p' hp' ↦ ?_⟩
    rw [policySubgradient_apply, hHu, hp0, sub_zero]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hp'
    rw [zero_mul, add_zero]
    by_cases hh : h = 0
    · subst hh; simp; linarith
    · have hc_eq : c = min 1 (quantileCapHeavisideMultiplier σ h α lam μ 0) := by
        simp [c, coupledVarSubgradientIntegrand_apply, hh]
      have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
      have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      have hc_le : c ≤ μ * α * σ ^ 2 / (lam * h ^ 2) := by
        rw [hc_eq]
        simp [quantileCapHeavisideMultiplier_apply]
      have hmul_le : (lam / α) * c * (h ^ 2 / σ ^ 2) ≤
          (lam / α) * (μ * α * σ ^ 2 / (lam * h ^ 2)) * (h ^ 2 / σ ^ 2) := by
        have h1 : (lam / α) * c ≤ (lam / α) * (μ * α * σ ^ 2 / (lam * h ^ 2)) :=
          mul_le_mul_of_nonneg_left hc_le (div_nonneg hlam.le hα.le)
        exact mul_le_mul_of_nonneg_right h1 (div_nonneg hsq_h.le hsq_σ.le)
      have hcancel : (lam / α) * (μ * α * σ ^ 2 / (lam * h ^ 2)) * (h ^ 2 / σ ^ 2) = μ := by
        have : σ ^ 2 ≠ 0 := hsq_σ.ne'
        have : h ^ 2 ≠ 0 := hsq_h.ne'
        have : α ≠ 0 := hα.ne'
        have : lam ≠ 0 := hlam.ne'
        field_simp
      linarith
  · by_cases hh : h = 0
    · subst hh
      have hc1 : c = 1 := by
        simp [c, coupledVarSubgradientIntegrand_apply, not_lt.mpr ht_pos.le]
      have hp0 : pStar = 0 := by
        change optimalPolicyFormula σ 0 α lam μ t = 0
        rw [optimalPolicyFormula_apply]
        have hcap : quantileCapPower σ 0 t = 0 := by simp [quantileCapPower_apply]
        rw [hcap]
        exact min_eq_right (waterfillingPower_nonneg σ 0 α lam μ)
      have hHu : H (t - instRate σ 0 pStar) = 1 := by
        rw [hp0, instRate_zero_power, sub_zero]
        exact heavisideStepWith_of_pos c ht_pos
      refine ⟨hHu.trans hc1.symm, fun p' hp' ↦ ?_⟩
      rw [hp0, sub_zero, policySubgradient_apply]
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp'
    · have hc_eq : c = min 1 (quantileCapHeavisideMultiplier σ h α lam μ t) := by
        simp [c, coupledVarSubgradientIntegrand_apply, not_lt.mpr ht_pos.le, hh]
      have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
      have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      rcases le_or_gt (lam / (μ * α) - σ ^ 2 / h ^ 2) 0 with hwf | hwf
      · have hp0 : pStar = 0 := optimalPolicyFormula_eq_zero_of_sub_nonpos σ h α lam μ t hwf
        have hHu : H (t - instRate σ h pStar) = 1 := by
          rw [hp0, instRate_zero_power, sub_zero]
          exact heavisideStepWith_of_pos c ht_pos
        have hge1 : 1 ≤ quantileCapHeavisideMultiplier σ h α lam μ t := by
          rw [quantileCapHeavisideMultiplier_apply, one_le_div (mul_pos hlam hsq_h)]
          have h1 : lam / (μ * α) ≤ σ ^ 2 / h ^ 2 := by linarith
          have h2 : σ ^ 2 / h ^ 2 ≤ σ ^ 2 * Real.exp t / h ^ 2 :=
            div_le_div_of_nonneg_right
              (le_mul_of_one_le_right hsq_σ.le (Real.one_le_exp ht_pos.le)) hsq_h.le
          have h3 := (div_le_div_iff₀ (mul_pos hμ hα) hsq_h).mp (h1.trans h2)
          linarith
        have hc1 : c = 1 := by rw [hc_eq, min_eq_left hge1]
        refine ⟨hHu.trans hc1.symm, fun p' hp' ↦ ?_⟩
        rw [hp0, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (policySubgradient_zero_nonpos_of_sub_nonpos hσ hh hα hμ ht_pos hH hwf) hp'
      · rcases lt_or_ge (lam / (μ * α) - σ ^ 2 / h ^ 2) (σ ^ 2 * (Real.exp t - 1) / h ^ 2) with
            hbranch | hbranch
        · have hpwf : pStar = waterfillingPower σ h α lam μ :=
            optimalPolicyFormula_eq_waterfillingPower ht_pos.le hwf.le hbranch.le
          have hmargin : 0 < t - instRate σ h pStar := by
            rw [hpwf]
            exact sub_instRate_waterfillingPower_pos hσ hh ht_pos hbranch
          have hHu : H (t - instRate σ h pStar) = 1 := heavisideStepWith_of_pos c hmargin
          have hge1 : 1 ≤ quantileCapHeavisideMultiplier σ h α lam μ t := by
            rw [quantileCapHeavisideMultiplier_apply, one_le_div (mul_pos hlam hsq_h)]
            have h1 : lam / (μ * α) ≤ σ ^ 2 * Real.exp t / h ^ 2 := by
              have halg : σ ^ 2 * (Real.exp t - 1) / h ^ 2 + σ ^ 2 / h ^ 2 =
                  σ ^ 2 * Real.exp t / h ^ 2 := by ring
              linarith
            have h2 := (div_le_div_iff₀ (mul_pos hμ hα) hsq_h).mp h1
            linarith
          have hc1 : c = 1 := by rw [hc_eq, min_eq_left hge1]
          refine ⟨hHu.trans hc1.symm, fun p' _ ↦ ?_⟩
          rw [hpwf, policySubgradient_waterfillingPower_eq_zero hσ hh hα hμ ht_pos hH hwf hbranch,
            zero_mul]
        · have hpcap : pStar = quantileCapPower σ h t :=
            optimalPolicyFormula_eq_quantileCapPower ht_pos.le hbranch
          have hkink : t - instRate σ h pStar = 0 := by
            rw [hpcap]
            exact sub_instRate_quantileCapPower_eq_zero hσ hh ht_pos.le
          have hC := quantileCapHeavisideMultiplier_pos_and_le_one hσ hh hα hμ hbranch
          have hc_cap : c = quantileCapHeavisideMultiplier σ h α lam μ t := by
            rw [hc_eq, min_eq_right hC.2]
          have hHu : H (t - instRate σ h pStar) = c := by
            rw [hkink]; exact heavisideStepWith_zero c
          refine ⟨hHu, fun p' _ ↦ ?_⟩
          have hHeq : H = heavisideStepWith (quantileCapHeavisideMultiplier σ h α lam μ t) := by
            dsimp only [H]; rw [hc_cap]
          rw [hpcap, hHeq,
            policySubgradient_quantileCapPower_eq_zero hσ hh hα hμ ht_pos.le hbranch, zero_mul]

/-- **Repaired exact concave supergradient inequality for `coupledVarSubproblemObj`**:
for any probability fading law `μFading`, $\sigma \ne 0$, $\alpha > 0$, $\lambda > 0$, $\mu > 0$,
and $t, t' \in \mathbb{R}$, `coupledVarSubgradient μFading σ α lam μ t` is a true concave
supergradient of `coupledVarSubproblemObj μFading σ α lam μ` at $t$. -/
theorem coupledVarSubproblemObj_le_add_coupledVarSubgradient_mul (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] {σ α lam μ : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (hlam : 0 < lam)
    (hμ : 0 < μ) (t t' : ℝ) :
    coupledVarSubproblemObj μFading σ α lam μ t' ≤
      coupledVarSubproblemObj μFading σ α lam μ t +
        coupledVarSubgradient μFading σ α lam μ t * (t' - t) := by
  have hpt : ∀ h : ℝ,
      lam * t' + sSup (policySubproblemObj σ h α lam μ t' '' Set.Ici 0) ≤
        lam * t + sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) +
          lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) * (t' - t) := by
    intro h
    rw [csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam.le hμ h t',
      csSup_policySubproblemObj_eq_optimalPolicyFormula_all hσ hα hlam.le hμ h t]
    set p := optimalPolicyFormula σ h α lam μ t
    set p' := optimalPolicyFormula σ h α lam μ t'
    set c := coupledVarSubgradientIntegrand σ h α lam μ t
    set H := heavisideStepWith c
    have hH : IsHeavisideStep H :=
      isHeavisideStep_heavisideStepWith (coupledVarSubgradientIntegrand_mem_Icc hα.le hlam.le hμ.le)
    obtain ⟨hHu, hsubgrad⟩ :=
      coupledVarSubgradientIntegrand_eq_and_policySubgrad_nonpos hσ hα hlam hμ h t
    have hsub := hsubgrad p' (optimalPolicyFormula_nonneg _ _ _ _ _ _)
    have hp_nn : 0 ≤ p := optimalPolicyFormula_nonneg _ _ _ _ _ _
    have hp'_nn : 0 ≤ p' := optimalPolicyFormula_nonneg _ _ _ _ _ _
    have hrate_le := instRate_sub_le hσ h hp_nn hp'_nn
    have hstep := mul_sub_le_max_zero_sub_of_isHeavisideStep hH
      (t - instRate σ h p) (t' - instRate σ h p')
    have hHu_nn : 0 ≤ H (t - instRate σ h p) := (mem_Icc_of_isHeavisideStep hH _).1
    have hvu : -(p' - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) + (t' - t) ≤
        (t' - instRate σ h p') - (t - instRate σ h p) := by linarith
    have hmul_step : H (t - instRate σ h p) *
        (-(p' - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) + (t' - t)) ≤
        max (t' - instRate σ h p') 0 - max (t - instRate σ h p) 0 :=
      (mul_le_mul_of_nonneg_left hvu hHu_nn).trans hstep
    have hscaled := mul_le_mul_of_nonneg_left hmul_step (div_nonneg hlam.le hα.le)
    rw [policySubproblemObj_apply, policySubproblemObj_apply]
    rw [policySubgradient_apply, hHu] at hsub
    have hα0 : α ≠ 0 := hα.ne'
    have hid_c : lam * (1 - α⁻¹ * c) * (t' - t) =
        lam * (t' - t) - (lam / α) * (c * (t' - t)) := by field_simp
    have hid_pg :
        (-μ + lam / α * c * (h ^ 2 / (σ ^ 2 + p * h ^ 2))) * (p' - p) =
          lam / α * (c * ((p' - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)))) -
            μ * (p' - p) := by ring
    have hsplit :
        lam / α * (c * (-(p' - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2)) + (t' - t))) =
          -(lam / α * (c * ((p' - p) * (h ^ 2 / (σ ^ 2 + p * h ^ 2))))) +
            (lam / α) * (c * (t' - t)) := by ring
    have hHu' : H (t - instRate σ h p) = c := hHu
    rw [hHu', hsplit] at hscaled
    linarith
  have hint' := integrable_sSup_policySubproblemObj_real μFading hσ hα hlam.le hμ t'
  have hint := integrable_sSup_policySubproblemObj_real μFading hσ hα hlam.le hμ t
  have hint_c := integrable_coupledVarSubgradientIntegrand μFading σ hα.le hlam.le hμ.le t
  have hint_lin_raw : Integrable (fun h : ℝ ↦
      lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) * (t' - t)) μFading := by
    have heq : (fun h : ℝ ↦ lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) *
        (t' - t)) =
        fun h ↦ lam * (t' - t) - (lam * (t' - t) * α⁻¹) *
          coupledVarSubgradientIntegrand σ h α lam μ t := by ext h; ring
    rw [heq]
    exact (integrable_const _).sub (hint_c.const_mul _)
  have hint_rhs : Integrable (fun h : ℝ ↦
      lam * t + sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) +
        lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) * (t' - t)) μFading :=
    ((integrable_const (lam * t)).add hint).add hint_lin_raw
  have hint_lhs : Integrable (fun h : ℝ ↦
      lam * t' + sSup (policySubproblemObj σ h α lam μ t' '' Set.Ici 0)) μFading :=
    (integrable_const (lam * t')).add hint'
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  have h1 : ∫ h, (lam * t' + sSup (policySubproblemObj σ h α lam μ t' '' Set.Ici 0)) ∂μFading =
      lam * t' + ∫ h, sSup (policySubproblemObj σ h α lam μ t' '' Set.Ici 0) ∂μFading := by
    rw [integral_add (integrable_const _) hint', integral_const, probReal_univ, one_smul]
  have h2 : ∫ h, (lam * t + sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) +
      lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) * (t' - t)) ∂μFading =
      lam * t + (∫ h, sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0) ∂μFading) +
        lam * (1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading) *
          (t' - t) := by
    have hlin_int :
        ∫ h, (lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) *
          (t' - t)) ∂μFading =
          lam * (1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading) *
            (t' - t) := by
      have heq : (fun h : ℝ ↦ lam * (1 - α⁻¹ * coupledVarSubgradientIntegrand σ h α lam μ t) *
          (t' - t)) =
          fun h ↦ lam * (t' - t) - (lam * (t' - t) * α⁻¹) *
            coupledVarSubgradientIntegrand σ h α lam μ t := by ext h; ring
      rw [heq, integral_sub (integrable_const _) (hint_c.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      ring
    have hint_t : Integrable (fun h : ℝ ↦
        lam * t + sSup (policySubproblemObj σ h α lam μ t '' Set.Ici 0)) μFading :=
      (integrable_const (lam * t)).add hint
    rw [integral_add hint_t hint_lin_raw, integral_add (integrable_const _) hint,
      integral_const, probReal_univ, one_smul, hlin_int]
  rw [h1, h2] at hint_mono
  have heq' := lam_mul_coupledVarSubproblemObj_eq μFading hσ hα hlam.le hμ t'
  have heq := lam_mul_coupledVarSubproblemObj_eq μFading hσ hα hlam.le hμ t
  have hmul : lam * coupledVarSubproblemObj μFading σ α lam μ t' ≤
      lam * (coupledVarSubproblemObj μFading σ α lam μ t +
        coupledVarSubgradient μFading σ α lam μ t * (t' - t)) := by
    rw [heq', mul_add, heq, coupledVarSubgradient_apply]
    have h_assoc :
        lam * ((1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading) * (t' - t)) =
          lam * (1 - α⁻¹ * ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading) *
            (t' - t) := by ring
    linarith
  exact le_of_mul_le_mul_left hmul hlam

/-- **Exact decomposition of `coupledVarSubgradient` for $t > 0$**:
equals `varSubgradient (cdf μFading) σ α lam μ 1 t` minus the positive Branch-2 derivative
correction term $\frac{\mu}{\lambda}\int_{h > b_t} \frac{\sigma^2 e^t}{h^2}\, dF_h(h)$ omitted
by Theorem 2 / `\eqref{eqn:t_subdiff_t}`. -/
theorem coupledVarSubgradient_of_pos_eq (μFading : Measure ℝ) [IsProbabilityMeasure μFading]
    (hsupp : μFading (Set.Iio 0) = 0) {σ α lam μ t : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hlam : 0 < lam) (hμ : 0 < μ) (ht : 0 < t) :
    let bt := Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t)
    coupledVarSubgradient μFading σ α lam μ t =
      varSubgradient (cdf μFading) σ α lam μ 1 t -
        (μ / lam) * ∫ h in Set.Ioi bt, (σ ^ 2 * Real.exp t / h ^ 2) ∂μFading := by
  dsimp only
  set bt := Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t)
  have hbt_pos : 0 < bt := Real.sqrt_pos.mpr (by positivity)
  have hae : ∀ᵐ h ∂μFading, 0 ≤ h := by
    rw [ae_iff]; have hset : {h : ℝ | ¬ 0 ≤ h} = Set.Iio 0 := by ext h; simp
    rw [hset, hsupp]
  have hbt_sq : bt ^ 2 = μ * α * σ ^ 2 / lam * Real.exp t := Real.sq_sqrt (by positivity)
  have hint1 : Integrable ((Set.Iic bt).indicator (fun _ ↦ (1 : ℝ))) μFading :=
    (integrable_const 1).indicator measurableSet_Iic
  have hint2 :
      Integrable ((Set.Ioi bt).indicator (fun h ↦ σ ^ 2 * Real.exp t / h ^ 2)) μFading := by
    have hmeas : Measurable (fun h : ℝ ↦ σ ^ 2 * Real.exp t / h ^ 2) := by fun_prop
    refine Integrable.of_mem_Icc 0 (lam / (μ * α)) (hmeas.indicator measurableSet_Ioi).aemeasurable
      (ae_of_all _ fun h ↦ ?_)
    by_cases hmem : h ∈ Set.Ioi bt
    · rw [Set.indicator_of_mem hmem]
      refine ⟨by positivity, ?_⟩
      have hh_sq : bt ^ 2 < h ^ 2 := by nlinarith [hbt_pos, hmem.out]
      have h1 : σ ^ 2 * Real.exp t / h ^ 2 ≤ σ ^ 2 * Real.exp t / bt ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hbt_pos) hh_sq.le
      have h2 : σ ^ 2 * Real.exp t / bt ^ 2 = lam / (μ * α) := by
        rw [hbt_sq]
        have : μ ≠ 0 := hμ.ne'
        have : α ≠ 0 := hα.ne'
        have : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
        have : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        have : lam ≠ 0 := hlam.ne'
        field_simp
      exact h1.trans_eq h2
    · rw [Set.indicator_of_notMem hmem]
      exact ⟨le_rfl, by positivity⟩
  have hcongr :
      (fun h ↦ coupledVarSubgradientIntegrand σ h α lam μ t) =ᵐ[μFading]
        fun h ↦ (Set.Iic bt).indicator (fun _ ↦ (1 : ℝ)) h +
          (Set.Ioi bt).indicator (fun h ↦ (μ * α / lam) * (σ ^ 2 * Real.exp t / h ^ 2)) h := by
    filter_upwards [hae] with h hh
    rw [coupledVarSubgradientIntegrand_apply]
    have hnot : ¬ t < 0 := not_lt.mpr ht.le
    simp only [hnot, ite_false]
    by_cases hh0 : h = 0
    · subst hh0
      have hmem : (0 : ℝ) ∈ Set.Iic bt := hbt_pos.le
      have hnotmem : (0 : ℝ) ∉ Set.Ioi bt := not_lt.mpr hbt_pos.le
      simp [hmem, hnotmem]
    · simp only [hh0, ite_false]
      have hq_eq : quantileCapHeavisideMultiplier σ h α lam μ t =
          (μ * α / lam) * (σ ^ 2 * Real.exp t / h ^ 2) := by
        rw [quantileCapHeavisideMultiplier_apply]; ring
      have hsq_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
      by_cases hmem : h ∈ Set.Iic bt
      · have hnotmem : h ∉ Set.Ioi bt := not_lt.mpr hmem
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnotmem, add_zero]
        have hsq_le : h ^ 2 ≤ bt ^ 2 := by nlinarith [hh, hmem.out]
        have hge1 : 1 ≤ quantileCapHeavisideMultiplier σ h α lam μ t := by
          rw [hq_eq]
          have h1 : 1 = (μ * α / lam) * (σ ^ 2 * Real.exp t / bt ^ 2) := by
            rw [hbt_sq]
            have : μ ≠ 0 := hμ.ne'
            have : α ≠ 0 := hα.ne'
            have : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
            have : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
            have : lam ≠ 0 := hlam.ne'
            field_simp
          calc (1 : ℝ)
              = (μ * α / lam) * (σ ^ 2 * Real.exp t / bt ^ 2) := h1
            _ ≤ (μ * α / lam) * (σ ^ 2 * Real.exp t / h ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le) (by positivity)
        exact min_eq_left hge1
      · have hgt : bt < h := not_le.mp hmem
        have hmem_oi : h ∈ Set.Ioi bt := hgt
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmem_oi, zero_add]
        have hsq_gt : bt ^ 2 < h ^ 2 := by nlinarith [hbt_pos, hgt]
        have hle1 : quantileCapHeavisideMultiplier σ h α lam μ t ≤ 1 := by
          rw [hq_eq]
          have h1 : (μ * α / lam) * (σ ^ 2 * Real.exp t / bt ^ 2) = 1 := by
            rw [hbt_sq]
            have : μ ≠ 0 := hμ.ne'
            have : α ≠ 0 := hα.ne'
            have : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
            have : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
            have : lam ≠ 0 := hlam.ne'
            field_simp
          calc (μ * α / lam) * (σ ^ 2 * Real.exp t / h ^ 2)
              ≤ (μ * α / lam) * (σ ^ 2 * Real.exp t / bt ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hbt_pos) hsq_gt.le)
                  (by positivity)
            _ = 1 := h1
        rw [hq_eq] at hle1 ⊢
        exact min_eq_right hle1
  have hint_eq :
      ∫ h, coupledVarSubgradientIntegrand σ h α lam μ t ∂μFading =
        cdf μFading bt +
          (μ * α / lam) * ∫ h in Set.Ioi bt, (σ ^ 2 * Real.exp t / h ^ 2) ∂μFading := by
    rw [integral_congr_ae hcongr]
    have hind2' : (fun h ↦ (Set.Ioi bt).indicator
        (fun h ↦ (μ * α / lam) * (σ ^ 2 * Real.exp t / h ^ 2)) h) =
        fun h ↦ (μ * α / lam) * (Set.Ioi bt).indicator (fun h ↦ σ ^ 2 * Real.exp t / h ^ 2) h := by
      ext h; by_cases hm : h ∈ Set.Ioi bt <;> simp [hm]
    simp_rw [hind2']
    rw [integral_add hint1 (hint2.const_mul (μ * α / lam)),
      integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, ← cdf_eq_real,
      integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [coupledVarSubgradient_apply, hint_eq, varSubgradient_of_pos _ _ _ _ _ _ ht]
  have hbt_def : Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t) = bt := rfl
  rw [hbt_def]
  have hα0 : α ≠ 0 := hα.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-! ### 3. Universal Refutation of Theorem 2 on the Coupled Objective -/

/-- Quantitative upper bound for `coupledVarSubproblemObj` at the Theorem 2 threshold on
`ProbabilityTheory.rayleighMeasure 1` with $\sigma = 1$, $\mu = 1$,
$\alpha = 1 - e^{-1/2} \in (0, 1)$, and $\lambda = \frac{10}{9}\alpha > 0$. -/
theorem coupledVarSubproblemObj_rayleigh_upper_bound :
    let α : ℝ := 1 - Real.exp (-1 / 2)
    let lam : ℝ := 10 / 9 * α
    let μR := ProbabilityTheory.rayleighMeasure 1
    let tStar : ℝ := optimalVaR μR 1 α lam 1
    0 < tStar ∧
      coupledVarSubproblemObj μR 1 α lam 1 tStar ≤ α⁻¹ * ((-313 / 34200) * Real.exp (-1 / 2)) := by
  dsimp only
  set α : ℝ := 1 - Real.exp (-1 / 2)
  set lam : ℝ := 10 / 9 * α
  set μR : Measure ℝ := ProbabilityTheory.rayleighMeasure 1
  let _ : IsProbabilityMeasure μR := ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos (-1 / 2)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlog1α : Real.log (1 - α) = -1 / 2 := by
    have : 1 - α = Real.exp (-1 / 2) := by dsimp [α]; ring
    rw [this, Real.log_exp]
  have htStar_eq : optimalVaR μR 1 α lam 1 = Real.log (10 / 9) := by
    rw [optimalVaR_rayleighMeasure_eq one_pos hα_mem, hlog1α]
    have h1 : -2 * (1 : ℝ) ^ 2 * (lam / (1 * α * 1 ^ 2)) * (-1 / 2) = 10 / 9 := by
      dsimp [lam]; have : α ≠ 0 := hα_pos.ne'; field_simp
    rw [h1]; exact max_eq_left (Real.log_nonneg (by norm_num))
  have htStar_pos : 0 < optimalVaR μR 1 α lam 1 := by
    rw [htStar_eq]; exact Real.log_pos (by norm_num)
  refine ⟨htStar_pos, ?_⟩
  rw [htStar_eq]
  set t0 : ℝ := Real.log (10 / 9)
  have ht0_pos : 0 < t0 := Real.log_pos (by norm_num)
  set h0 : ℝ := Real.sqrt (9 / 10)
  have hh0_pos : 0 < h0 := Real.sqrt_pos.mpr (by norm_num)
  have hshort_int : Integrable
      (fun h ↦ max (t0 - instRate 1 h (optimalPolicyFormula 1 h α lam 1 t0)) 0) μR :=
    ((integrable_const t0).sub
      (integrable_instRate_optimalPolicyFormula_real μR one_ne_zero α lam 1 t0)).sup
        (integrable_zero ℝ ℝ μR)
  have hpow_int : Integrable (fun h ↦ optimalPolicyFormula 1 h α lam 1 t0) μR :=
    integrable_optimalPolicyFormula_real μR 1 hα_pos hlam_pos.le one_pos t0
  have hshort_ge :
      t0 * cdf μR h0 ≤
        ∫ h, max (t0 - instRate 1 h (optimalPolicyFormula 1 h α lam 1 t0)) 0 ∂μR := by
    have hind_int : Integrable ((Set.Ioc 0 h0).indicator fun _ ↦ t0) μR :=
      (integrable_const t0).indicator measurableSet_Ioc
    have hle : ∀ h, (Set.Ioc 0 h0).indicator (fun _ ↦ t0) h ≤
        max (t0 - instRate 1 h (optimalPolicyFormula 1 h α lam 1 t0)) 0 := fun h ↦ by
      by_cases hh : h ∈ Set.Ioc 0 h0
      · rw [Set.indicator_of_mem hh]
        have hsq_le : h ^ 2 ≤ 9 / 10 := by
          calc h ^ 2 ≤ h0 ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hh.1, abs_of_pos hh0_pos]; exact hh.2)
          _ = 9 / 10 := Real.sq_sqrt (by norm_num)
        have hsq_pos : 0 < h ^ 2 := sq_pos_of_pos hh.1
        have hwf0 : waterfillingPower 1 h α lam 1 = 0 := by
          rw [waterfillingPower_apply, max_eq_right_iff]
          have h1 : lam / (1 * α) = 10 / 9 := by dsimp [lam]; have := hα_pos.ne'; field_simp
          have h2 : 10 / 9 ≤ (1 : ℝ) ^ 2 / h ^ 2 := by rw [one_pow, le_div_iff₀ hsq_pos]; linarith
          linarith
        have hp0 : optimalPolicyFormula 1 h α lam 1 t0 = 0 := by
          rw [optimalPolicyFormula_apply, hwf0]; exact min_eq_left (quantileCapPower_nonneg 1 h t0)
        rw [hp0, instRate_zero_power, sub_zero, max_eq_left ht0_pos.le]
      · rw [Set.indicator_of_notMem hh]; exact le_max_right _ _
    have hint := integral_mono hind_int hshort_int hle
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_comm,
      Measure.measureReal_Ioc_eq_cdf_sub μR hh0_pos.le,
      ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg le_rfl] at hint
    simpa using hint
  have hpow_ge :
      (1 / 36 : ℝ) * (cdf μR 2 - cdf μR 1) ≤
        ∫ h, optimalPolicyFormula 1 h α lam 1 t0 ∂μR := by
    have hind_int : Integrable ((Set.Ioc 1 2).indicator fun _ ↦ (1 / 36 : ℝ)) μR :=
      (integrable_const (1 / 36 : ℝ)).indicator measurableSet_Ioc
    have hle : ∀ h, (Set.Ioc 1 2).indicator (fun _ ↦ (1 / 36 : ℝ)) h ≤
        optimalPolicyFormula 1 h α lam 1 t0 := fun h ↦ by
      by_cases hh : h ∈ Set.Ioc 1 2
      · rw [Set.indicator_of_mem hh, optimalPolicyFormula_apply, le_min_iff]
        have hh_pos : 0 < h := zero_lt_one.trans hh.1
        have hsq_ge : (1 : ℝ) ≤ h ^ 2 := by nlinarith [hh.1]
        have hsq_le : h ^ 2 ≤ 4 := by nlinarith [hh.1, hh.2]
        have hsq_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
        refine ⟨?_, ?_⟩
        · rw [waterfillingPower_apply]; refine le_trans ?_ (le_max_left _ _)
          have h1 : lam / (1 * α) = 10 / 9 := by dsimp [lam]; have := hα_pos.ne'; field_simp
          have h2 : (1 : ℝ) ^ 2 / h ^ 2 ≤ 1 := by rw [one_pow, div_le_one hsq_pos]; exact hsq_ge
          linarith
        · rw [quantileCapPower_apply, max_eq_left ht0_pos.le,
            Real.exp_log (by norm_num : (0 : ℝ) < 10 / 9), le_div_iff₀ hsq_pos]; linarith
      · rw [Set.indicator_of_notMem hh]; exact optimalPolicyFormula_nonneg 1 h α lam 1 t0
    have hint := integral_mono hind_int hpow_int hle
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_comm,
      Measure.measureReal_Ioc_eq_cdf_sub μR (by norm_num : (1 : ℝ) ≤ 2)] at hint
    exact hint
  rw [coupledVarSubproblemObj_apply]
  have hcdf_h0 : cdf μR h0 = 1 - Real.exp (-9 / 20) := by
    rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hh0_pos.le,
      Real.sq_sqrt (by norm_num)]; ring_nf
  have hcdf_1 : cdf μR 1 = α := by
    rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg zero_le_one]; dsimp [α]; ring_nf
  have hcdf_2 : cdf μR 2 = 1 - Real.exp (-2) := by
    rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg (by norm_num)]; ring_nf
  have ht0_le : t0 ≤ 1 / 9 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9); dsimp [t0]; linarith
  have hexp_diff1 : Real.exp (-9 / 20) - Real.exp (-1 / 2) ≤ (1 / 19) * Real.exp (-1 / 2) := by
    have hprod : Real.exp (-9 / 20) = Real.exp (1 / 20) * Real.exp (-1 / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by
      have := Real.add_one_le_exp (-(1 / 20) : ℝ); linarith
    have h2 : Real.exp (1 / 20) ≤ 20 / 19 := by
      rw [Real.exp_neg] at h1
      rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1; linarith
    rw [hprod]; nlinarith
  have hexp_diff2 : (3 / 5) * Real.exp (-1 / 2) ≤ Real.exp (-1 / 2) - Real.exp (-2) := by
    have hprod : Real.exp (-2) = Real.exp (-(3 / 2)) * Real.exp (-1 / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : (5 / 2 : ℝ) ≤ Real.exp (3 / 2) := by
      have := Real.add_one_le_exp (3 / 2 : ℝ); linarith
    have h2 : Real.exp (-(3 / 2)) ≤ 2 / 5 := by
      rw [Real.exp_neg]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) h1]
    rw [hprod]; nlinarith
  have hterm1 :
      t0 - α⁻¹ * (∫ h, max (t0 - instRate 1 h (optimalPolicyFormula 1 h α lam 1 t0)) 0 ∂μR) ≤
        α⁻¹ * ((1 / 171) * Real.exp (-1 / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hshort_ge (inv_nonneg.mpr hα_pos.le)
    have hsub : t0 * (α - cdf μR h0) ≤ (1 / 171) * Real.exp (-1 / 2) := by
      have hdiff : α - cdf μR h0 = Real.exp (-9 / 20) - Real.exp (-1 / 2) := by
        rw [hcdf_h0]; dsimp [α]; ring
      have hdiff_nn : 0 ≤ α - cdf μR h0 := by
        rw [hdiff]; linarith [Real.exp_le_exp.mpr (by norm_num : (-1 / 2 : ℝ) ≤ -9 / 20)]
      calc t0 * (α - cdf μR h0) ≤ (1 / 9) * (α - cdf μR h0) :=
        mul_le_mul_of_nonneg_right ht0_le hdiff_nn
      _ = (1 / 9) * (Real.exp (-9 / 20) - Real.exp (-1 / 2)) := by rw [hdiff]
      _ ≤ (1 / 9) * ((1 / 19) * Real.exp (-1 / 2)) :=
        mul_le_mul_of_nonneg_left hexp_diff1 (by norm_num)
      _ = (1 / 171) * Real.exp (-1 / 2) := by ring
    have hmul2 := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hα_pos.le)
    have hident : t0 - α⁻¹ * (t0 * cdf μR h0) = α⁻¹ * (t0 * (α - cdf μR h0)) := by
      have h1 : α⁻¹ * (t0 * (α - cdf μR h0)) = α⁻¹ * α * t0 - α⁻¹ * (t0 * cdf μR h0) := by ring
      rw [h1, inv_mul_cancel₀ hα_pos.ne', one_mul]
    linarith
  have hterm2 : α⁻¹ * ((3 / 200) * Real.exp (-1 / 2)) ≤
      (1 / lam) * ∫ h, optimalPolicyFormula 1 h α lam 1 t0 ∂μR := by
    have h1lam : 1 / lam = α⁻¹ * (9 / 10) := by dsimp [lam]; ring_nf
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (div_nonneg zero_le_one hlam_pos.le)
    have hdiff : cdf μR 2 - cdf μR 1 = Real.exp (-1 / 2) - Real.exp (-2) := by
      rw [hcdf_2, hcdf_1]; dsimp [α]; ring
    rw [hdiff] at hmul
    have hmul2 : α⁻¹ * ((3 / 200) * Real.exp (-1 / 2)) ≤
        (1 / lam) * (1 / 36 * (Real.exp (-1 / 2) - Real.exp (-2))) := by
      have : (1 / lam) * (1 / 36 * (Real.exp (-1 / 2) - Real.exp (-2))) =
          α⁻¹ * ((1 / 40) * (Real.exp (-1 / 2) - Real.exp (-2))) := by rw [h1lam]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα_pos.le)
    exact hmul2.trans hmul
  linarith

/-- **Concrete Rayleigh counterexample for the re-optimized coupled objective**:
on canonical `ProbabilityTheory.rayleighMeasure 1` with $\sigma = 1$, $\mu = 1$,
$\alpha = 1 - e^{-1/2} \in (0, 1)$, and $\lambda = \frac{10}{9}\alpha > 0$, the Theorem 2
threshold $t^* = \log(10/9) > 0$ satisfies
`coupledVarSubproblemObj (rayleighMeasure 1) 1 α lam 1 t^* < 0 =
coupledVarSubproblemObj (rayleighMeasure 1) 1 α lam 1 0`. -/
theorem coupledVarSubproblemObj_lt_at_optimalVaR_example :
    let α : ℝ := 1 - Real.exp (-1 / 2)
    let lam : ℝ := 10 / 9 * α
    let μR := ProbabilityTheory.rayleighMeasure 1
    let tStar : ℝ := optimalVaR μR 1 α lam 1
    0 < tStar ∧
      coupledVarSubproblemObj μR 1 α lam 1 tStar <
        coupledVarSubproblemObj μR 1 α lam 1 0 := by
  dsimp only
  obtain ⟨ht_pos, hle⟩ := coupledVarSubproblemObj_rayleigh_upper_bound
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hα_pos : 0 < 1 - Real.exp (-1 / 2) := by linarith
  have hneg : (1 - Real.exp (-1 / 2))⁻¹ * ((-313 / 34200) * Real.exp (-1 / 2)) < 0 := by
    have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos (-1 / 2)
    have hprod : (-313 / 34200) * Real.exp (-1 / 2) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hα_pos) hprod
  rw [coupledVarSubproblemObj_zero]
  exact ⟨ht_pos, lt_of_le_of_lt hle hneg⟩

/-- **Standing-hypotheses non-vacuity for Theorem 2 (`\label{thr:optimal_var}`)**:
`ProbabilityTheory.rayleighMeasure 1` is a probability measure supported on $[0, \infty)$ with
continuous, strictly increasing CDF on $[0, \infty)$, satisfying all positivity hypotheses of
Theorem 2 together with $0 < \mu_{\mathrm{Fading}}.\mathrm{quantile}(\alpha)$. -/
theorem standingHypotheses_theorem2_nonvacuous :
    ∃ (μFading : Measure ℝ) (_ : IsProbabilityMeasure μFading),
      μFading (Set.Iio 0) = 0 ∧ Continuous (cdf μFading) ∧
        StrictMonoOn (cdf μFading) (Set.Ici 0) ∧
        ∃ (σ α lam μ : ℝ), 0 < σ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lam ∧ 0 < μ ∧
          0 < μFading.quantile α := by
  set μR : Measure ℝ := ProbabilityTheory.rayleighMeasure 1
  have hprob : IsProbabilityMeasure μR :=
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  have hsupp : μR (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (ProbabilityTheory.rayleighMeasure_Iic_zero 1)
  have hcont : Continuous (cdf μR) := ProbabilityTheory.continuous_cdf_rayleighMeasure one_pos
  have hstrict : StrictMonoOn (cdf μR) (Set.Ici 0) := by
    intro x hx y hy hxy
    rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hx,
      ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hy]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.out]
    have hexp : Real.exp (-y ^ 2 / 2) < Real.exp (-x ^ 2 / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  set α : ℝ := 1 - Real.exp (-1 / 2)
  set lam : ℝ := 10 / 9 * α
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos (-1 / 2)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have hq : 0 < μR.quantile α := by
    rw [quantile_rayleighMeasure_eq one_pos hα_mem]
    have hlog_pos : 0 < -Real.log (1 - α) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hα_lt) (by linarith))
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) one_pos)
      (Real.rpow_pos_of_pos hlog_pos _)
  exact ⟨μR, hprob, hsupp, hcont, hstrict, 1, α, lam, 1, one_pos, hα_mem,
    mul_pos (by norm_num) hα_pos, one_pos, hq⟩

/-- **Universal disproof of Theorem 2 (`\label{thr:optimal_var}`, `\label{eqn:t_subproblem}`,
`main.tex:278-298`)**: under ALL standing and local hypotheses of Theorem 2 (probability law on
$[0, \infty)$ with continuous strictly increasing CDF on $[0, \infty)$, $\sigma > 0$,
$\alpha \in (0, 1)$, $\lambda > 0$, $\mu > 0$, and $F_h^{-1}(\alpha) > 0$), `optimalVaR` does
NOT in general maximize the re-optimized coupled objective `coupledVarSubproblemObj` over
$\mathbb{R}$. -/
theorem not_theorem2_optimalVaR_isMaxOn_coupledVarSubproblemObj :
    ¬ (∀ (μFading : Measure ℝ) [IsProbabilityMeasure μFading],
      μFading (Set.Iio 0) = 0 → Continuous (cdf μFading) →
        StrictMonoOn (cdf μFading) (Set.Ici 0) →
        ∀ (σ α lam μ : ℝ), 0 < σ → α ∈ Set.Ioo (0 : ℝ) 1 → 0 < lam → 0 < μ →
          0 < μFading.quantile α →
          IsMaxOn (coupledVarSubproblemObj μFading σ α lam μ) Set.univ
            (optimalVaR μFading σ α lam μ)) := by
  intro hall
  obtain ⟨μR, hprob, hsupp, hcont, hstrict, _, _, _, _, _, _, _, _, _⟩ :=
    standingHypotheses_theorem2_nonvacuous
  set α : ℝ := 1 - Real.exp (-1 / 2)
  set lam : ℝ := 10 / 9 * α
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos (-1 / 2)
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hlam_pos : 0 < lam := mul_pos (by norm_num) hα_mem.1
  have hprobR : IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  have hsuppR : ProbabilityTheory.rayleighMeasure 1 (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (ProbabilityTheory.rayleighMeasure_Iic_zero 1)
  have hcontR : Continuous (cdf (ProbabilityTheory.rayleighMeasure 1)) :=
    ProbabilityTheory.continuous_cdf_rayleighMeasure one_pos
  have hstrictR : StrictMonoOn (cdf (ProbabilityTheory.rayleighMeasure 1)) (Set.Ici 0) := by
    intro x hx y hy hxy
    rw [ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hx,
      ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg hy]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.out]
    linarith [Real.exp_lt_exp.mpr (by linarith : -y ^ 2 / 2 < -x ^ 2 / 2)]
  have hqR : 0 < (ProbabilityTheory.rayleighMeasure 1).quantile α := by
    rw [quantile_rayleighMeasure_eq one_pos hα_mem]
    have hlog_pos : 0 < -Real.log (1 - α) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hα_mem.2) (by linarith [hα_mem.1]))
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) one_pos)
      (Real.rpow_pos_of_pos hlog_pos _)
  have hmax := hall (ProbabilityTheory.rayleighMeasure 1) hsuppR hcontR hstrictR 1 α lam 1
    one_pos hα_mem hlam_pos one_pos hqR
  have hle : coupledVarSubproblemObj (ProbabilityTheory.rayleighMeasure 1) 1 α lam 1 0 ≤
      coupledVarSubproblemObj (ProbabilityTheory.rayleighMeasure 1) 1 α lam 1
        (optimalVaR (ProbabilityTheory.rayleighMeasure 1) 1 α lam 1) :=
    hmax (Set.mem_univ 0)
  have hlt := coupledVarSubproblemObj_lt_at_optimalVaR_example.2
  exact not_lt_of_ge hle hlt

/-! ### 4. Risk-Ergodic Rate Subproblem (`\label{eqn:x_closed_form}`) -/

/-- Risk-ergodic rate subproblem optimality predicate:
$\boldsymbol{x}^* \in \arg\max_{\boldsymbol{x} \in \mathcal{X}} \{f_0(\boldsymbol{x}) -
\boldsymbol{\lambda}^T \boldsymbol{x}\}$. -/
@[expose] def IsOptimalRiskErgodicRate {n : ℕ} (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (lam xStar : Fin n → ℝ) : Prop :=
  xStar ∈ X ∧
    ∀ x ∈ X, f0 x - (∑ i : Fin n, lam i * x i) ≤ f0 xStar - (∑ i : Fin n, lam i * xStar i)

lemma isOptimalRiskErgodicRate_def {n : ℕ} (X : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (lam xStar : Fin n → ℝ) :
    IsOptimalRiskErgodicRate X f0 lam xStar ↔
      xStar ∈ X ∧
        ∀ x ∈ X, f0 x - (∑ i : Fin n, lam i * x i) ≤
          f0 xStar - (∑ i : Fin n, lam i * xStar i) := Iff.rfl

@[simp, grind =]
lemma isOptimalRiskErgodicRate_iff {n : ℕ} {X : Set (Fin n → ℝ)} {f0 : (Fin n → ℝ) → ℝ}
    {lam xStar : Fin n → ℝ} :
    IsOptimalRiskErgodicRate X f0 lam xStar ↔
      xStar ∈ X ∧
        ∀ x ∈ X, f0 x - (∑ i : Fin n, lam i * x i) ≤
          f0 xStar - (∑ i : Fin n, lam i * xStar i) := Iff.rfl

end Papers.arxiv_2312_01251
