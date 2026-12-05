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
public import Papers.arxiv_2305_01053.LagrangianDuality
public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Primal Target Ascent and Rate Subproblem Optimization

Formalizes Section IV-B (`\label{subsec:primal_estimation}`, Eqs. 15–18) and bridges to Eq. (11)
of Gokberk Yaylali and Dionysios S. Kalogerias, *"Robust and Reliable
Stochastic Resource Allocation via Tail Waterfilling"* (`arXiv:2305.01053v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_01053.targetJointObj`, `targetSampleObj`, `targetExpectedObj`: Target
  objectives and concavity (`concaveOn_targetJointObj`, `concaveOn_targetSampleObj`,
  `concaveOn_targetExpectedObj`).
- `Papers.arxiv_2305_01053.heavisideMultifunction`, `targetHeavisideSelection`,
  `targetStochasticSubgrad`: Heaviside multifunction and supergradients
  (`isSupergradient_targetSampleObj`, `isSupergradient_targetExpectedObj`,
  `isSupergradient_targetSampleObj_kink_iff`).
- `Papers.arxiv_2305_01053.targetAscentStep`, `IsRateSubproblemMaximizer.csSup_eq`: Primal
  target ascent and rate subproblem maximizer characterization.
- `Papers.arxiv_2305_01053.add_integral_policySubproblemVal_eq_targetExpectedObj`,
  `targetSubproblemVal_eq_sum_sSup_targetExpectedObj`,
  `IsRateSubproblemMaximizer.utilityConjugateVal_eq`: Eq. (11) separated dual bridges.

## Source correspondence

- `\label{eq:t_subproblem}` (Eq. 15): `targetJointObj`, `targetSampleObj`, `targetExpectedObj`.
- `\label{eq:t_subgradient}` (Eq. 16, Shapiro et al. Thm. 7.52 step): `heavisideMultifunction`,
  `targetHeavisideSelection`, `targetStochasticSubgrad`, `isSupergradient_targetExpectedObj`.
- `\label{eq:t_sub_ascent}`, `\label{eq:x_general}` (Eqs. 17–18) & `\label{Dual_Open}` (Eq. 11):
  `targetAscentStep`, `IsRateSubproblemMaximizer.csSup_eq`,
  `IsRateSubproblemMaximizer.utilityConjugateVal_eq`,
  `add_integral_policySubproblemVal_eq_targetExpectedObj`,
  `targetSubproblemVal_eq_sum_sSup_targetExpectedObj`.

## Formalization Notes

None beyond `clampedOptimalResourcePolicy` for $t_i^n \in \mathbb{R}$ and kink value in Eq. (16).
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory BigOperators PaperLib

/-! ### Primal Target Subproblem and Partial-Maximization Concavity -/

/-- Per-sample joint objective in $(t, p) \in \mathbb{R} \times [0, \infty)$ for the auxiliary
threshold and power subproblem. -/
noncomputable def targetJointObj (σSq h α μ lam : ℝ) (tp : ℝ × ℝ) : ℝ :=
  lam * tp.1 + policySubproblemObj σSq h α μ lam tp.1 tp.2

theorem targetJointObj_def (σSq h α μ lam : ℝ) (tp : ℝ × ℝ) :
    targetJointObj σSq h α μ lam tp = lam * tp.1 + policySubproblemObj σSq h α μ lam tp.1 tp.2 := by
  rfl

@[simp, grind =] theorem targetJointObj_apply (σSq h α μ lam : ℝ) (tp : ℝ × ℝ) :
    targetJointObj σSq h α μ lam tp = lam * tp.1 + policySubproblemObj σSq h α μ lam tp.1 tp.2 := by
  rfl

/-- Joint concavity of `targetJointObj` on $\mathbb{R} \times [0, \infty)$. -/
theorem concaveOn_targetJointObj {σSq h α μ lam : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Set.univ ×ˢ Set.Ici 0) (targetJointObj σSq h α μ lam) := by
  refine ⟨convex_univ.prod (convex_Ici 0), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlog := (concaveOn_channelRate hσ hh).2 hx.2 hy.2 ha hb hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    targetJointObj_apply, policySubproblemObj_apply] at hlog ⊢
  have ha_le := mul_le_mul_of_nonneg_left (le_max_left (x.1 - channelRate σSq x.2 h) 0) ha
  have hb_le := mul_le_mul_of_nonneg_left (le_max_left (y.1 - channelRate σSq y.2 h) 0) hb
  have hmax : max (a * x.1 + b * y.1 - channelRate σSq (a * x.2 + b * y.2) h) 0 ≤
      a * max (x.1 - channelRate σSq x.2 h) 0 + b * max (y.1 - channelRate σSq y.2 h) 0 :=
    max_le (by linarith)
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  linarith [mul_le_mul_of_nonneg_left hmax (div_nonneg hlam hα.le)]

/-- Partially maximized per-sample objective in $t \in \mathbb{R}$ over $p \in [0, \infty)$. -/
noncomputable def targetSampleObj (σSq h α μ lam t : ℝ) : ℝ :=
  lam * t + policySubproblemVal σSq h α μ lam t

theorem targetSampleObj_def (σSq h α μ lam t : ℝ) :
    targetSampleObj σSq h α μ lam t = lam * t + policySubproblemVal σSq h α μ lam t := by rfl

@[simp, grind =] theorem targetSampleObj_apply (σSq h α μ lam t : ℝ) :
    targetSampleObj σSq h α μ lam t = lam * t + policySubproblemVal σSq h α μ lam t := by rfl

/-- Evaluation of `targetSampleObj` via `clampedOptimalResourcePolicy`. -/
theorem targetSampleObj_eq_clamped {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    targetSampleObj σSq h α μ lam t =
      lam * t + policySubproblemObj σSq h α μ lam t
        (clampedOptimalResourcePolicy σSq h α μ lam t) := by
  rw [targetSampleObj_apply, policySubproblemVal_eq_clampedOptimalResourcePolicy hσ hh hα hμ hlam]

/-- Evaluation of `targetSampleObj` via `optimalResourcePolicy` for $h > 0$ and $t \ge 0$. -/
theorem targetSampleObj_eq_optimalResourcePolicy {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 < h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    targetSampleObj σSq h α μ lam t =
      lam * t + policySubproblemObj σSq h α μ lam t (optimalResourcePolicy σSq h α μ lam t) := by
  rw [targetSampleObj_apply, policySubproblemVal_eq_optimalResourcePolicy hσ hh hα hμ hlam ht]

/-- Concavity of `targetSampleObj` on $\mathbb{R}$ under partial maximization over $p \ge 0$. -/
theorem concaveOn_targetSampleObj {σSq h α μ lam : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    ConcaveOn ℝ Set.univ (targetSampleObj σSq h α μ lam) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  set p₁ := clampedOptimalResourcePolicy σSq h α μ lam t₁
  set p₂ := clampedOptimalResourcePolicy σSq h α μ lam t₂
  have hp₁ : 0 ≤ p₁ := clampedOptimalResourcePolicy_nonneg σSq h α μ lam t₁
  have hp₂ : 0 ≤ p₂ := clampedOptimalResourcePolicy_nonneg σSq h α μ lam t₂
  have hj := (concaveOn_targetJointObj (μ := μ) hσ hh hα hlam).2
    (x := (t₁, p₁)) ⟨trivial, hp₁⟩ (y := (t₂, p₂)) ⟨trivial, hp₂⟩ ha hb hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    targetJointObj_apply] at hj ⊢
  have hopt := policySubproblemObj_le_clampedOptimalResourcePolicy hσ hh hα hμ hlam
    (t := a * t₁ + b * t₂) (p := a * p₁ + b * p₂) (by positivity)
  rw [targetSampleObj_eq_clamped hσ hh hα hμ hlam (t := t₁),
    targetSampleObj_eq_clamped hσ hh hα hμ hlam (t := t₂),
    targetSampleObj_eq_clamped hσ hh hα hμ hlam (t := a * t₁ + b * t₂)]
  linarith

private lemma abs_targetSampleObj_le {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    |targetSampleObj σSq h α μ lam t| ≤ |lam * t| + (lam / α) * max t 0 := by
  rw [targetSampleObj_eq_clamped hσ hh hα hμ hlam]
  set pStar := clampedOptimalResourcePolicy σSq h α μ lam t
  have hlow := policySubproblemObj_le_clampedOptimalResourcePolicy hσ hh hα hμ hlam (t := t)
    (p := 0) le_rfl
  rw [policySubproblemObj_apply, channelRate_zero_left, mul_zero, sub_zero, zero_sub] at hlow
  have hhigh : policySubproblemObj σSq h α μ lam t pStar ≤ 0 := by
    rw [policySubproblemObj_apply]
    linarith [mul_nonneg hμ (clampedOptimalResourcePolicy_nonneg σSq h α μ lam t),
      mul_nonneg (div_nonneg hlam hα.le) (le_max_right (t - channelRate σSq pStar h) 0)]
  have habs : |policySubproblemObj σSq h α μ lam t pStar| ≤ (lam / α) * max t 0 :=
    abs_le.mpr ⟨by linarith, by linarith [mul_nonneg (div_nonneg hlam hα.le) (le_max_right t 0)]⟩
  linarith [abs_add_le (lam * t) (policySubproblemObj σSq h α μ lam t pStar)]

section ExpectedTarget

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected target subproblem objective over a fading distribution $(\mathbb{P}, h_i)$. -/
noncomputable def targetExpectedObj (ℙ : Measure Ω) (h_i : Ω → ℝ) (σSq α μ lam t : ℝ) : ℝ :=
  ∫ ω, targetSampleObj σSq (h_i ω) α μ lam t ∂ℙ

theorem targetExpectedObj_def (ℙ : Measure Ω) (h_i : Ω → ℝ) (σSq α μ lam t : ℝ) :
    targetExpectedObj ℙ h_i σSq α μ lam t = ∫ ω, targetSampleObj σSq (h_i ω) α μ lam t ∂ℙ := by rfl

@[simp, grind =] theorem targetExpectedObj_apply (ℙ : Measure Ω) (h_i : Ω → ℝ)
    (σSq α μ lam t : ℝ) :
    targetExpectedObj ℙ h_i σSq α μ lam t = ∫ ω, targetSampleObj σSq (h_i ω) α μ lam t ∂ℙ := by rfl

/-- Integrability of `ω ↦ targetSampleObj σSq (h_i ω) α μ lam t` on any finite measure space. -/
theorem integrable_targetSampleObj {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {h_i : Ω → ℝ}
    {σSq α μ lam : ℝ} (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hh_meas : AEMeasurable h_i ℙ) (hh_nonneg : ∀ ω, 0 ≤ h_i ω) (t : ℝ) :
    Integrable (fun ω ↦ targetSampleObj σSq (h_i ω) α μ lam t) ℙ := by
  have hp_ae : AEMeasurable (fun ω ↦ clampedOptimalResourcePolicy σSq (h_i ω) α μ lam t) ℙ :=
    (measurable_clampedOptimalResourcePolicy σSq α μ lam t).comp_aemeasurable hh_meas
  have hrate_ae : AEMeasurable (fun ω ↦ Real.log
      (1 + h_i ω * clampedOptimalResourcePolicy σSq (h_i ω) α μ lam t / σSq)) ℙ :=
    Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add ((hh_meas.mul hp_ae).div_const σSq))
  have hclamped_ae : AEMeasurable (fun ω ↦ lam * t +
      (-μ * clampedOptimalResourcePolicy σSq (h_i ω) α μ lam t - (lam / α) * max (t - Real.log
        (1 + h_i ω * clampedOptimalResourcePolicy σSq (h_i ω) α μ lam t / σSq)) 0)) ℙ :=
    aemeasurable_const.add ((aemeasurable_const.mul hp_ae).sub
      (aemeasurable_const.mul ((aemeasurable_const.sub hrate_ae).max aemeasurable_const)))
  have heq : (fun ω ↦ targetSampleObj σSq (h_i ω) α μ lam t) = fun ω ↦ lam * t +
      (-μ * clampedOptimalResourcePolicy σSq (h_i ω) α μ lam t - (lam / α) * max (t - Real.log
        (1 + h_i ω * clampedOptimalResourcePolicy σSq (h_i ω) α μ lam t / σSq)) 0) := by
    ext ω; rw [targetSampleObj_eq_clamped hσ (hh_nonneg ω) hα hμ hlam, policySubproblemObj_apply,
      channelRate_apply]
  refine Integrable.mono' (integrable_const (|lam * t| + (lam / α) * max t 0))
    (by rw [heq]; exact hclamped_ae.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_targetSampleObj_le hσ (hh_nonneg ω) hα hμ hlam

/-- Concavity of the expected target subproblem objective `targetExpectedObj` on $\mathbb{R}$. -/
theorem concaveOn_targetExpectedObj {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {h_i : Ω → ℝ}
    {σSq α μ lam : ℝ} (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hh_meas : AEMeasurable h_i ℙ) (hh_nonneg : ∀ ω, 0 ≤ h_i ω) :
    ConcaveOn ℝ Set.univ (targetExpectedObj ℙ h_i σSq α μ lam) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, targetExpectedObj_apply]
  have hint₁ := integrable_targetSampleObj hσ hα hμ hlam hh_meas hh_nonneg t₁
  have hint₂ := integrable_targetSampleObj hσ hα hμ hlam hh_meas hh_nonneg t₂
  have hint₃ := integrable_targetSampleObj hσ hα hμ hlam hh_meas hh_nonneg (a * t₁ + b * t₂)
  rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add (hint₁.const_mul a) (hint₂.const_mul b)]
  exact integral_mono ((hint₁.const_mul a).add (hint₂.const_mul b)) hint₃ fun ω ↦
    (concaveOn_targetSampleObj hσ (hh_nonneg ω) hα hμ hlam).2 trivial trivial ha hb hab

/-- Exact equality between the per-user separated auxiliary-$t$ dual integrand and
`targetExpectedObj` on any probability space. -/
theorem add_integral_policySubproblemVal_eq_targetExpectedObj
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {h_i : Ω → ℝ} {σSq α μ lam : ℝ}
    (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hh_meas : AEMeasurable h_i ℙ) (hh_nonneg : ∀ ω, 0 ≤ h_i ω) (t : ℝ) :
    lam * t + (∫ ω, policySubproblemVal σSq (h_i ω) α μ lam t ∂ℙ) =
      targetExpectedObj ℙ h_i σSq α μ lam t := by
  have hint_val : Integrable (fun ω ↦ policySubproblemVal σSq (h_i ω) α μ lam t) ℙ := by
    have heq : (fun ω ↦ policySubproblemVal σSq (h_i ω) α μ lam t) =
        fun ω ↦ targetSampleObj σSq (h_i ω) α μ lam t - lam * t := by ext ω; simp
    rw [heq]; exact (integrable_targetSampleObj hσ hα hμ hlam hh_meas hh_nonneg t).sub
      (integrable_const _)
  rw [targetExpectedObj_apply]; simp only [targetSampleObj_apply]
  rw [integral_add (integrable_const _) hint_val, integral_const, probReal_univ, one_smul]

end ExpectedTarget

/-! ### Heaviside Multifunction and Stochastic Supergradients -/

/-- Set-valued Heaviside step multifunction mapping negative inputs to $\{0\}$, zero to $[0, 1]$,
and positive inputs to $\{1\}$. -/
noncomputable def heavisideMultifunction (u : ℝ) : Set ℝ :=
  if u < 0 then {0} else if u = 0 then Set.Icc 0 1 else {1}

theorem heavisideMultifunction_def (u : ℝ) :
    heavisideMultifunction u = if u < 0 then {0} else if u = 0 then Set.Icc 0 1 else {1} := by rfl

@[simp, grind =] theorem mem_heavisideMultifunction_of_lt {u c : ℝ} (hu : u < 0) :
    c ∈ heavisideMultifunction u ↔ c = 0 := by
  rw [heavisideMultifunction_def]; split_ifs; exact Set.mem_singleton_iff

@[simp, grind =] theorem mem_heavisideMultifunction_zero {c : ℝ} :
    c ∈ heavisideMultifunction 0 ↔ 0 ≤ c ∧ c ≤ 1 := by rw [heavisideMultifunction_def]; simp

@[simp, grind =] theorem mem_heavisideMultifunction_of_gt {u c : ℝ} (hu : 0 < u) :
    c ∈ heavisideMultifunction u ↔ c = 1 := by
  have h1 : ¬u < 0 := not_lt.mpr hu.le; have h2 : u ≠ 0 := hu.ne'
  rw [heavisideMultifunction_def]; split_ifs; exact Set.mem_singleton_iff

/-- Every element of `heavisideMultifunction u` lies in $[0, 1]$. -/
theorem heavisideMultifunction_subset_Icc (u : ℝ) : heavisideMultifunction u ⊆ Set.Icc 0 1 := by
  intro c hc; rw [heavisideMultifunction_def] at hc; split_ifs at hc
  · rw [Set.mem_singleton_iff] at hc; subst hc; exact ⟨le_rfl, zero_le_one⟩
  · exact hc
  · rw [Set.mem_singleton_iff] at hc; subst hc; exact ⟨zero_le_one, le_rfl⟩

/-- Subgradient inequality for $u \mapsto \max(u, 0)$ via `heavisideMultifunction`. -/
theorem max_zero_add_mul_le_max_zero {u₀ c : ℝ} (hc : c ∈ heavisideMultifunction u₀) (u : ℝ) :
    max u₀ 0 + c * (u - u₀) ≤ max u 0 := by
  rcases lt_trichotomy u₀ 0 with hlt | rfl | hgt
  · rw [mem_heavisideMultifunction_of_lt hlt] at hc; subst hc
    rw [max_eq_right hlt.le, zero_mul, add_zero]; exact le_max_right u 0
  · rw [mem_heavisideMultifunction_zero] at hc; rw [max_self, zero_add, sub_zero]
    rcases le_or_gt u 0 with hu | hu
    · rw [max_eq_right hu]; exact mul_nonpos_of_nonneg_of_nonpos hc.1 hu
    · rw [max_eq_left hu.le]; nlinarith [hc.2]
  · rw [mem_heavisideMultifunction_of_gt hgt] at hc; subst hc
    rw [max_eq_left hgt.le, one_mul, add_sub_cancel]; exact le_max_left u 0

/-- Saddle-compatible selector from `heavisideMultifunction` at the optimal clamped policy $p^*$. -/
noncomputable def targetHeavisideSelection (σSq h α μ lam t : ℝ) : ℝ :=
  let u := t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h
  if u < 0 then 0 else if u = 0 then
    if h ≤ 0 ∨ lam ≤ 0 ∨ t ≤ 0 then 0 else min (μ * α * σSq * Real.exp t / (lam * h)) 1
  else 1

theorem targetHeavisideSelection_def (σSq h α μ lam t : ℝ) :
    targetHeavisideSelection σSq h α μ lam t =
      let u := t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h
      if u < 0 then 0 else if u = 0 then
        if h ≤ 0 ∨ lam ≤ 0 ∨ t ≤ 0 then 0 else min (μ * α * σSq * Real.exp t / (lam * h)) 1
      else 1 := by rfl

/-- Per-sample stochastic supergradient of the partially maximized target objective. -/
noncomputable def targetStochasticSubgrad (σSq h α μ lam t : ℝ) : ℝ :=
  lam - (lam / α) * targetHeavisideSelection σSq h α μ lam t

theorem targetStochasticSubgrad_def (σSq h α μ lam t : ℝ) :
    targetStochasticSubgrad σSq h α μ lam t =
      lam - (lam / α) * targetHeavisideSelection σSq h α μ lam t := by rfl

@[simp, grind =] theorem targetStochasticSubgrad_apply (σSq h α μ lam t : ℝ) :
    targetStochasticSubgrad σSq h α μ lam t =
      lam - (lam / α) * targetHeavisideSelection σSq h α μ lam t := by rfl

/-- `targetHeavisideSelection` belongs to `heavisideMultifunction` at $t - r(p^*, h)$. -/
theorem targetHeavisideSelection_mem_heavisideMultifunction {σSq α μ : ℝ} (h lam t : ℝ)
    (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) :
    targetHeavisideSelection σSq h α μ lam t ∈
      heavisideMultifunction
        (t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h) := by
  set u := t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h
  rw [targetHeavisideSelection_def, heavisideMultifunction_def]
  change (if u < 0 then 0 else if u = 0 then (if h ≤ 0 ∨ lam ≤ 0 ∨ t ≤ 0 then 0
    else min (μ * α * σSq * Real.exp t / (lam * h)) 1) else 1) ∈
    (if u < 0 then {0} else if u = 0 then Set.Icc 0 1 else {1})
  split_ifs with hlt hzero hdeg
  · exact Set.mem_singleton 0
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at hdeg; rcases hdeg with ⟨hh_pos, hlam_pos, _⟩
    exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  · exact Set.mem_singleton 1

/-- Membership of `targetHeavisideSelection` in `heavisideMultifunction` for
`optimalResourcePolicy` when $\sigma^2 > 0$, $h > 0$, and $t \ge 0$. -/
theorem targetHeavisideSelection_mem_heavisideMultifunction_optimalResourcePolicy
    {σSq h α μ lam t : ℝ} (hσ : 0 < σSq) (hh : 0 < h) (hα : 0 < α) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    targetHeavisideSelection σSq h α μ lam t ∈
      heavisideMultifunction (t - channelRate σSq (optimalResourcePolicy σSq h α μ lam t) h) := by
  rw [← clampedOptimalResourcePolicy_eq_optimalResourcePolicy hσ hh ht]
  exact targetHeavisideSelection_mem_heavisideMultifunction h lam t hσ hα hμ

private lemma channelRate_sub_le_linear {σSq h p q : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    channelRate σSq p h - channelRate σSq q h ≤ h * (p - q) / (σSq + h * q) := by
  rw [channelRate_apply, channelRate_apply]
  have hp1 : 1 + h * p / σSq = (σSq + h * p) / σSq := by rw [add_div, div_self hσ.ne']
  have hq1 : 1 + h * q / σSq = (σSq + h * q) / σSq := by rw [add_div, div_self hσ.ne']
  have hDp : 0 < σSq + h * p := by positivity
  have hDq : 0 < σSq + h * q := by positivity
  rw [hp1, hq1, ← Real.log_div (div_pos hDp hσ).ne' (div_pos hDq hσ).ne',
    div_div_div_cancel_right₀ hσ.ne']
  have hsub : (σSq + h * p) / (σSq + h * q) - 1 = h * (p - q) / (σSq + h * q) := by
    rw [div_sub_one hDq.ne']; ring
  linarith [Real.log_le_sub_one_of_pos (div_pos hDp hDq)]

private lemma saddle_power_slope_mul_nonpos {σSq h α μ lam t p' : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hp' : 0 ≤ p') :
    let pStar := clampedOptimalResourcePolicy σSq h α μ lam t
    let c := targetHeavisideSelection σSq h α μ lam t
    (-μ + (lam / α) * c * (h / (σSq + h * pStar))) * (p' - pStar) ≤ 0 := by
  intro pStar c
  suffices hcases : (-μ + (lam / α) * c * (h / (σSq + h * pStar)) = 0) ∨
      (pStar = 0 ∧ -μ + (lam / α) * c * (h / (σSq + h * pStar)) ≤ 0) by
    rcases hcases with hzero | ⟨hp0, hnonpos⟩
    · rw [hzero, zero_mul]
    · rw [hp0] at hnonpos ⊢; rw [sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg hnonpos hp'
  rcases hh.eq_or_lt with rfl | hh_pos
  · exact Or.inr ⟨by simp [pStar], by simp [hμ]⟩
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine Or.inr ⟨?_, by simp [hμ]⟩
    dsimp [pStar]; rw [clampedOptimalResourcePolicy_def]
    split_ifs with h1 h2 h3 h4
    · rfl
    · rfl
    · exact absurd rfl h3
    · exact max_eq_right (by rw [zero_div, zero_sub, neg_nonpos]; positivity)
    · exfalso; rw [policyBranchVal_apply, zero_div, zero_sub, neg_lt_zero] at h4
      exact h4 (div_pos hσ hh_pos)
  have hnot_h : ¬h ≤ 0 := not_le.mpr hh_pos
  by_cases hreg : μ ≠ 0 ∧ policyBranchVal σSq h α μ lam t < 0
  · rcases hreg with ⟨hμ_ne, hbranch⟩
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ_ne)
    have hp_eq : pStar = max (lam / (μ * α) - σSq / h) 0 := by
      dsimp [pStar]; rw [clampedOptimalResourcePolicy_def]
      simp only [hnot_h, hμ_ne, hbranch, ↓reduceIte]
    by_cases hwater : lam / (μ * α) - σSq / h ≤ 0
    · right; have hp0 : pStar = 0 := hp_eq.trans (max_eq_right hwater)
      refine ⟨hp0, ?_⟩
      have hc_le : c ≤ 1 := (heavisideMultifunction_subset_Icc _
        (targetHeavisideSelection_mem_heavisideMultifunction h lam t hσ hα hμ)).2
      have h_cross := (div_le_div_iff₀ (mul_pos hμ_pos hα) hh_pos).mp (sub_nonpos.mp hwater)
      have h_slope : (lam / α) * (h / σSq) ≤ μ := by
        rw [div_mul_div_comm, div_le_iff₀ (mul_pos hα hσ)]; linarith
      rw [hp0, mul_zero, add_zero]
      nlinarith [hc_le, show 0 ≤ (lam / α) * (h / σSq) by positivity]
    · left; push Not at hwater
      have hp_val : pStar = lam / (μ * α) - σSq / h := hp_eq.trans (max_eq_left hwater.le)
      have h1p : 1 + h * pStar / σSq = (h * lam) / (σSq * (μ * α)) := by
        rw [hp_val]; have := hσ.ne'; have := hh_pos.ne'; have := hμ_ne; have := hα.ne'
        field_simp; ring
      have h1p_lt : 1 + h * pStar / σSq < Real.exp t := by
        rw [policyBranchVal_apply, sub_lt_zero] at hbranch
        have h_cross := (div_lt_div_iff₀
          (mul_pos (mul_pos hμ_pos hα) (Real.exp_pos t)) hh_pos).mp hbranch
        rw [h1p, div_lt_iff₀ (mul_pos hσ (mul_pos hμ_pos hα))]; linarith
      have hu_pos : 0 < t - channelRate σSq pStar h := by
        rw [channelRate_apply, sub_pos, ← Real.log_exp t]
        exact Real.log_lt_log (by rw [h1p]; positivity) h1p_lt
      have hc1 : c = 1 := (mem_heavisideMultifunction_of_gt hu_pos).mp
        (targetHeavisideSelection_mem_heavisideMultifunction h lam t hσ hα hμ)
      rw [hc1, mul_one, hp_val]
      have := hσ.ne'; have := hh_pos.ne'; have := hμ_ne; have := hα.ne'; have := hlam_pos.ne'
      have hdenom : σSq + h * (lam / (μ * α) - σSq / h) = h * lam / (μ * α) := by field_simp; ring
      rw [hdenom]; field_simp; ring
  · have hp_eq : pStar = max (σSq * (Real.exp t - 1) / h) 0 := by
      dsimp [pStar]; rw [clampedOptimalResourcePolicy_def]
      by_cases hμ0 : μ = 0
      · simp [hnot_h, hμ0, hlam_pos.ne']
      · have hb : ¬policyBranchVal σSq h α μ lam t < 0 := fun hb ↦ hreg ⟨hμ0, hb⟩
        simp only [hnot_h, hμ0, hb, ↓reduceIte]
    rcases le_or_gt t 0 with ht | ht
    · right
      have hexp : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
      have hp0 : pStar = 0 := hp_eq.trans (max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ.le hexp) hh_pos.le))
      have hc0 : c = 0 := by
        dsimp [c]; rw [targetHeavisideSelection_def]
        set u := t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h
        have hu : u = t := by
          dsimp [u]; change t - channelRate σSq pStar h = t
          rw [hp0, channelRate_zero_left, sub_zero]
        change (if u < 0 then 0 else if u = 0 then _ else 1) = 0
        rw [hu]
        rcases ht.lt_or_eq with hlt | ht0
        · simp only [hlt, ↓reduceIte]
        · simp [ht0]
      exact ⟨hp0, by simp [hc0, hμ]⟩
    · left
      have hexp : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
      have hp_val : pStar = σSq * (Real.exp t - 1) / h := hp_eq.trans (max_eq_left (by positivity))
      have h1p : 1 + h * pStar / σSq = Real.exp t := by
        rw [hp_val]; have := hσ.ne'; have := hh_pos.ne'; field_simp; ring
      have hrate : channelRate σSq pStar h = t := by rw [channelRate_apply, h1p, Real.log_exp]
      have h_cross : σSq * (μ * α * Real.exp t) ≤ lam * h := by
        rcases hμ.eq_or_lt with rfl | hμ_pos
        · simp only [zero_mul, mul_zero]; positivity
        · have hb : 0 ≤ policyBranchVal σSq h α μ lam t :=
            not_lt.mp fun hb ↦ hreg ⟨hμ_pos.ne', hb⟩
          rw [policyBranchVal_apply, sub_nonneg] at hb
          exact (div_le_div_iff₀ hh_pos (mul_pos (mul_pos hμ_pos hα) (Real.exp_pos t))).mp hb
      have hratio_le : μ * α * σSq * Real.exp t / (lam * h) ≤ 1 := by
        rw [div_le_one (mul_pos hlam_pos hh_pos)]; linarith
      have hc_val : c = μ * α * σSq * Real.exp t / (lam * h) := by
        dsimp [c]; rw [targetHeavisideSelection_def]
        change (if t - channelRate σSq pStar h < 0 then 0 else _) = _
        have hcond : ¬(h ≤ 0 ∨ lam ≤ 0 ∨ t ≤ 0) := by push Not; exact ⟨hh_pos, hlam_pos, ht⟩
        rw [hrate, sub_self]; simp [hcond, min_eq_left hratio_le]
      have hdenom : σSq + h * pStar = σSq * Real.exp t := by
        rw [hp_val]; have := hh_pos.ne'; field_simp; ring
      rw [hc_val, hdenom]
      have := hσ.ne'; have := hh_pos.ne'; have := hα.ne'
      have := hlam_pos.ne'; have := (Real.exp_pos t).ne'
      field_simp; ring

/-- Explicit per-sample supergradient inequality for `targetSampleObj`. -/
theorem targetSampleObj_le_add_targetStochasticSubgrad {σSq h α μ lam t t' : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    targetSampleObj σSq h α μ lam t' ≤
      targetSampleObj σSq h α μ lam t + targetStochasticSubgrad σSq h α μ lam t * (t' - t) := by
  set pStar := clampedOptimalResourcePolicy σSq h α μ lam t
  set p' := clampedOptimalResourcePolicy σSq h α μ lam t'
  set c := targetHeavisideSelection σSq h α μ lam t
  have hpStar : 0 ≤ pStar := clampedOptimalResourcePolicy_nonneg σSq h α μ lam t
  have hp' : 0 ≤ p' := clampedOptimalResourcePolicy_nonneg σSq h α μ lam t'
  have hc_mem := targetHeavisideSelection_mem_heavisideMultifunction h lam t hσ hα hμ
  have hmax := max_zero_add_mul_le_max_zero hc_mem (t' - channelRate σSq p' h)
  have hrate := channelRate_sub_le_linear hσ hh hp' hpStar
  have hcmul := mul_le_mul_of_nonneg_left
    (show (t' - t) - h * (p' - pStar) / (σSq + h * pStar) ≤
      (t' - channelRate σSq p' h) - (t - channelRate σSq pStar h) by linarith)
    (heavisideMultifunction_subset_Icc _ hc_mem).1
  have hpen := mul_le_mul_of_nonneg_left
    (show max (t - channelRate σSq pStar h) 0 +
      c * ((t' - t) - h * (p' - pStar) / (σSq + h * pStar)) ≤
      max (t' - channelRate σSq p' h) 0 by linarith) (div_nonneg hlam hα.le)
  have hsaddle := saddle_power_slope_mul_nonpos (t := t) hσ hh hα hμ hlam hp'
  rw [targetSampleObj_eq_clamped hσ hh hα hμ hlam (t := t'),
    targetSampleObj_eq_clamped hσ hh hα hμ hlam (t := t),
    policySubproblemObj_apply, policySubproblemObj_apply, targetStochasticSubgrad_apply]
  have hrearr : (lam / α) * (c * ((t' - t) - h * (p' - pStar) / (σSq + h * pStar))) =
      (lam / α) * c * (t' - t) - ((lam / α) * c * (h / (σSq + h * pStar))) * (p' - pStar) := by
    ring
  linarith

/-- `targetStochasticSubgrad` is a concave supergradient of `targetSampleObj`. -/
theorem isSupergradient_targetSampleObj {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    Optimization.IsSupergradient (targetSampleObj σSq h α μ lam) t
      (targetStochasticSubgrad σSq h α μ lam t) := by
  rw [Optimization.isSupergradient_def]; intro t'
  have hle := targetSampleObj_le_add_targetStochasticSubgrad (t := t) (t' := t') hσ hh hα hμ hlam
  have hinner : inner ℝ (targetStochasticSubgrad σSq h α μ lam t) (t' - t) =
      targetStochasticSubgrad σSq h α μ lam t * (t' - t) := by
    change (t' - t) * star _ = _; simp only [star_trivial]; ring
  linarith

/-- Uniform bound $|`targetStochasticSubgrad`| \le \max(\lambda, \lambda / \alpha)$. -/
theorem abs_targetStochasticSubgrad_le {σSq h α μ lam t : ℝ}
    (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    |targetStochasticSubgrad σSq h α μ lam t| ≤ max lam (lam / α) := by
  rcases heavisideMultifunction_subset_Icc _
    (targetHeavisideSelection_mem_heavisideMultifunction h lam t hσ hα hμ) with ⟨hc0, hc1⟩
  have hcoef : 0 ≤ lam / α := div_nonneg hlam hα.le
  have hlow := mul_nonneg hcoef hc0
  have hhigh : (lam / α) * targetHeavisideSelection σSq h α μ lam t ≤ lam / α := by nlinarith
  rw [targetStochasticSubgrad_apply, abs_le]
  exact ⟨by linarith [le_max_right lam (lam / α)], by linarith [le_max_left lam (lam / α)]⟩

/-- Borel measurability of `h ↦ targetStochasticSubgrad σSq h α μ lam t`. -/
theorem measurable_targetStochasticSubgrad (σSq α μ lam t : ℝ) :
    Measurable (fun h ↦ targetStochasticSubgrad σSq h α μ lam t) := by
  have hp : Measurable (fun h : ℝ ↦ clampedOptimalResourcePolicy σSq h α μ lam t) :=
    measurable_clampedOptimalResourcePolicy σSq α μ lam t
  have hlog : Measurable (fun h : ℝ ↦
      Real.log (1 + h * clampedOptimalResourcePolicy σSq h α μ lam t / σSq)) :=
    Real.measurable_log.comp (measurable_const.add ((measurable_id.mul hp).div_const σSq))
  have hu : Measurable (fun h : ℝ ↦
      t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h) := by
    have heq : (fun h : ℝ ↦ t - channelRate σSq (clampedOptimalResourcePolicy σSq h α μ lam t) h) =
        fun h : ℝ ↦ t - Real.log (1 + h * clampedOptimalResourcePolicy σSq h α μ lam t / σSq) := by
      ext h; rw [channelRate_apply]
    rw [heq]; exact measurable_const.sub hlog
  have hzero : Measurable (fun h : ℝ ↦ if h ≤ 0 ∨ lam ≤ 0 ∨ t ≤ 0 then (0 : ℝ)
      else min (μ * α * σSq * Real.exp t / (lam * h)) 1) :=
    Measurable.ite (measurableSet_Iic.union (MeasurableSet.const _)) measurable_const
      ((measurable_const.div (measurable_const.mul measurable_id)).min measurable_const)
  exact measurable_const.sub (measurable_const.mul
    (Measurable.ite (measurableSet_lt hu measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun hu measurable_const) hzero measurable_const)))

/-- Integrability of `ω ↦ targetStochasticSubgrad σSq (h_i ω) α μ lam t` on any finite measure
space. -/
theorem integrable_targetStochasticSubgrad {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {h_i : Ω → ℝ} {σSq α μ lam : ℝ}
    (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hh_meas : AEMeasurable h_i ℙ) (t : ℝ) :
    Integrable (fun ω ↦ targetStochasticSubgrad σSq (h_i ω) α μ lam t) ℙ := by
  refine Integrable.mono' (integrable_const (max lam (lam / α)))
    ((measurable_targetStochasticSubgrad σSq α μ lam t).comp_aemeasurable hh_meas
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_targetStochasticSubgrad_le hσ hα hμ hlam

/-- Expected stochastic supergradient theorem: integrating `targetStochasticSubgrad` over
$(\Omega, \mathbb{P})$ yields a concave supergradient of `targetExpectedObj`. -/
theorem isSupergradient_targetExpectedObj {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {h_i : Ω → ℝ} {σSq α μ lam t : ℝ}
    (hσ : 0 < σSq) (hα : 0 < α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hh_meas : AEMeasurable h_i ℙ) (hh_nonneg : ∀ ω, 0 ≤ h_i ω) :
    Optimization.IsSupergradient (targetExpectedObj ℙ h_i σSq α μ lam) t
      (∫ ω, targetStochasticSubgrad σSq (h_i ω) α μ lam t ∂ℙ) := by
  rw [Optimization.isSupergradient_def]; intro t'; simp only [targetExpectedObj_apply]
  have hint_t' := integrable_targetSampleObj hσ hα hμ hlam hh_meas hh_nonneg t'
  have hint_t := integrable_targetSampleObj hσ hα hμ hlam hh_meas hh_nonneg t
  have hint_g := integrable_targetStochasticSubgrad hσ hα hμ hlam hh_meas t
  have hmono : ∫ ω, targetSampleObj σSq (h_i ω) α μ lam t' ∂ℙ ≤
      ∫ ω, (targetSampleObj σSq (h_i ω) α μ lam t +
        targetStochasticSubgrad σSq (h_i ω) α μ lam t * (t' - t)) ∂ℙ :=
    integral_mono hint_t' (hint_t.add (hint_g.mul_const (t' - t))) fun ω ↦
      targetSampleObj_le_add_targetStochasticSubgrad hσ (hh_nonneg ω) hα hμ hlam
  rw [integral_add hint_t (hint_g.mul_const (t' - t)), integral_mul_const] at hmono
  have hinner : inner ℝ (∫ ω, targetStochasticSubgrad σSq (h_i ω) α μ lam t ∂ℙ) (t' - t) =
      (∫ ω, targetStochasticSubgrad σSq (h_i ω) α μ lam t ∂ℙ) * (t' - t) := by
    change (t' - t) * star _ = _; simp only [star_trivial]; ring
  linarith

/-- Kink multifunction necessity witness: at $\sigma^2 = h = \mu = \lambda = 1$, $\alpha = 1/2$,
and $t_0 = \log(3/2)$, the kink argument vanishes and $-1/2$ is the unique supergradient of
`targetSampleObj`, while neither Heaviside endpoint ($H = 1 \mapsto -1$ nor $H = 0 \mapsto 1$) is a
supergradient. -/
theorem isSupergradient_targetSampleObj_kink_iff :
    let t₀ := Real.log (3 / 2)
    t₀ - channelRate 1 (optimalResourcePolicy 1 1 (1 / 2) 1 1 t₀) 1 = 0 ∧
      targetStochasticSubgrad 1 1 (1 / 2) 1 1 t₀ = -1 / 2 ∧
      (∀ ξ : ℝ, Optimization.IsSupergradient (targetSampleObj 1 1 (1 / 2) 1 1) t₀ ξ ↔
        ξ = -1 / 2) ∧
      ¬Optimization.IsSupergradient (targetSampleObj 1 1 (1 / 2) 1 1) t₀ (-1) ∧
      ¬Optimization.IsSupergradient (targetSampleObj 1 1 (1 / 2) 1 1) t₀ 1 := by
  intro t₀
  have h32_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have ht₀_pos : 0 < t₀ := Real.log_pos (by norm_num)
  have hexp_t₀ : Real.exp t₀ = 3 / 2 := Real.exp_log h32_pos
  have hbranch_t₀ : policyBranchVal 1 1 (1 / 2) 1 1 t₀ = 1 / 3 := by
    rw [policyBranchVal_apply, hexp_t₀]; norm_num
  have hp_opt : optimalResourcePolicy 1 1 (1 / 2) 1 1 t₀ = 1 / 2 := by
    rw [optimalResourcePolicy_def, hbranch_t₀]; simp [hexp_t₀]; norm_num
  have hkink : t₀ - channelRate 1 (optimalResourcePolicy 1 1 (1 / 2) 1 1 t₀) 1 = 0 := by
    rw [hp_opt, channelRate_apply, show (1 : ℝ) + 1 * (1 / 2) / 1 = 3 / 2 by norm_num, sub_self]
  have hg_val : targetStochasticSubgrad 1 1 (1 / 2) 1 1 t₀ = -1 / 2 := by
    rw [targetStochasticSubgrad_apply, targetHeavisideSelection_def,
      clampedOptimalResourcePolicy_eq_optimalResourcePolicy zero_lt_one zero_lt_one ht₀_pos.le]
    change (1 : ℝ) - (1 / (1 / 2)) *
      (if t₀ - channelRate 1 (optimalResourcePolicy 1 1 (1 / 2) 1 1 t₀) 1 < 0
        then 0 else _) = -1 / 2
    have hcond : ¬((1 : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ 0 ∨ t₀ ≤ 0) := by
      push Not; exact ⟨zero_lt_one, zero_lt_one, ht₀_pos⟩
    rw [hkink]; simp [hcond, hexp_t₀]; norm_num
  have h_eval : ∀ t ∈ Set.Ioo 0 (Real.log 2),
      targetSampleObj 1 1 (1 / 2) 1 1 t = t - Real.exp t + 1 := by
    rintro t ⟨ht0, ht2⟩
    have hexp_gt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht0
    have hexp_lt2 : Real.exp t < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr ht2
    have hb_ge : 0 ≤ policyBranchVal 1 1 (1 / 2) 1 1 t := by
      rw [policyBranchVal_apply, sub_nonneg, div_one, one_le_div (by positivity)]; linarith
    have hp_t : clampedOptimalResourcePolicy 1 1 (1 / 2) 1 1 t = Real.exp t - 1 := by
      rw [clampedOptimalResourcePolicy_def]
      simp only [show ¬(1 : ℝ) ≤ 0 by norm_num, one_ne_zero, not_lt.mpr hb_ge, ↓reduceIte,
        one_mul, div_one]
      exact max_eq_left (sub_nonneg.mpr hexp_gt1.le)
    rw [targetSampleObj_eq_clamped zero_lt_one zero_le_one (by norm_num) zero_le_one zero_le_one,
      hp_t, policySubproblemObj_apply, channelRate_apply,
      show 1 + 1 * (Real.exp t - 1) / 1 = Real.exp t by ring, Real.log_exp, sub_self, max_self]
    ring
  have ht₀_mem : t₀ ∈ Set.Ioo 0 (Real.log 2) := ⟨ht₀_pos, Real.log_lt_log h32_pos (by norm_num)⟩
  have h_iff : ∀ ξ : ℝ,
      Optimization.IsSupergradient (targetSampleObj 1 1 (1 / 2) 1 1) t₀ ξ ↔ ξ = -1 / 2 := by
    intro ξ; constructor
    · intro hsup; rw [Optimization.isSupergradient_def] at hsup
      set ψ : ℝ → ℝ := fun t ↦ (t - Real.exp t + 1) - ((t₀ - 3 / 2 + 1) + (t - t₀) * ξ)
      have hloc : IsLocalMax ψ t₀ := by
        refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) fun t ht ↦ ?_
        have hle := hsup t; rw [h_eval t ht, h_eval t₀ ht₀_mem, hexp_t₀] at hle
        have hinner : inner ℝ ξ (t - t₀) = (t - t₀) * ξ := rfl
        dsimp [ψ]; linarith [hexp_t₀]
      have h1 := ((hasDerivAt_id t₀).sub (Real.hasDerivAt_exp t₀)).add_const 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (t₀ - 3 / 2 + 1) + (t - t₀) * ξ) ξ t₀ := by
        simpa using (((hasDerivAt_id t₀).sub_const t₀).mul_const ξ).const_add (t₀ - 3 / 2 + 1)
      linarith [hloc.hasDerivAt_eq_zero (h1.sub h2), hexp_t₀]
    · rintro rfl; rw [← hg_val]
      exact isSupergradient_targetSampleObj zero_lt_one zero_le_one (by norm_num)
        zero_le_one zero_le_one
  exact ⟨hkink, hg_val, h_iff, by rw [h_iff]; norm_num, by rw [h_iff]; norm_num⟩

/-! ### Primal Ascent, Rate Subproblem Maximizer, and Dual Decomposition Bridges -/

/-- Single-sample primal stochastic supergradient ascent update for $t_i$. -/
noncomputable def targetAscentStep (σSq h α μ lam t ε_t : ℝ) : ℝ :=
  t + ε_t * targetStochasticSubgrad σSq h α μ lam t

theorem targetAscentStep_def (σSq h α μ lam t ε_t : ℝ) :
    targetAscentStep σSq h α μ lam t ε_t =
      t + ε_t * targetStochasticSubgrad σSq h α μ lam t := by rfl

@[simp, grind =] theorem targetAscentStep_apply (σSq h α μ lam t ε_t : ℝ) :
    targetAscentStep σSq h α μ lam t ε_t =
      t + ε_t * targetStochasticSubgrad σSq h α μ lam t := by rfl

/-- Alignment of `targetAscentStep` with `Optimization.supergradientAscentStep`. -/
theorem targetAscentStep_eq_supergradientAscentStep (σSq h α μ lam t ε_t : ℝ) :
    targetAscentStep σSq h α μ lam t ε_t =
      Optimization.supergradientAscentStep t ε_t (targetStochasticSubgrad σSq h α μ lam t) := by
  rw [targetAscentStep_apply, Optimization.supergradientAscentStep_def, smul_eq_mul]

/-- `IsRateSubproblemMaximizer` characterizes greatest-element attainment on $\mathcal{X}$. -/
theorem IsRateSubproblemMaximizer.isGreatest {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ}
    {X : Set (Fin n → ℝ)} {Λ xStar : Fin n → ℝ} (hx : IsRateSubproblemMaximizer f₀ X Λ xStar) :
    IsGreatest ((fun x ↦ f₀ x - ∑ i, Λ i * x i) '' X) (f₀ xStar - ∑ i, Λ i * xStar i) := by
  refine ⟨⟨xStar, hx.mem, rfl⟩, ?_⟩; rintro _ ⟨x, hxX, rfl⟩; exact hx.le hxX

/-- `IsRateSubproblemMaximizer` identifies `sSup` of $f_0(\boldsymbol{x}) - \Lambda^T
\boldsymbol{x}$ over $\mathcal{X}$. -/
theorem IsRateSubproblemMaximizer.csSup_eq {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ}
    {X : Set (Fin n → ℝ)} {Λ xStar : Fin n → ℝ} (hx : IsRateSubproblemMaximizer f₀ X Λ xStar) :
    sSup ((fun x ↦ f₀ x - ∑ i, Λ i * x i) '' X) = f₀ xStar - ∑ i, Λ i * xStar i :=
  hx.isGreatest.csSup_eq

/-- `IsRateSubproblemMaximizer` evaluates the separated rate-utility conjugate optimal value
`utilityConjugateVal` at $\boldsymbol{x}^*(\Lambda)$. -/
theorem IsRateSubproblemMaximizer.utilityConjugateVal_eq {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ}
    {X : Set (Fin n → ℝ)} {Λ xStar : Fin n → ℝ} (hx : IsRateSubproblemMaximizer f₀ X Λ xStar) :
    utilityConjugateVal f₀ X Λ = ((f₀ xStar - ∑ i : Fin n, Λ i * xStar i : ℝ) : EReal) := by
  rw [utilityConjugateVal_def]
  refine IsGreatest.csSup_eq ⟨⟨xStar, hx.mem, rfl⟩, ?_⟩
  rintro _ ⟨x, hxX, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hx.le hxX)

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- Decomposition of the joint auxiliary-$t$ dual subproblem `targetSubproblemVal` into the sum of
decoupled per-user scalar `sSup` subproblems of `targetExpectedObj`. -/
theorem targetSubproblemVal_eq_sum_sSup_targetExpectedObj
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {h : Ω → Fin n → ℝ} {σSq α Λ : Fin n → ℝ} {μ : ℝ}
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hd : IsDualFeasible Λ μ) :
    targetSubproblemVal ℙ h σSq α Λ μ =
      ∑ i : Fin n, sSup {v : EReal | ∃ ti : ℝ,
        v = (targetExpectedObj ℙ (fun ω ↦ h ω i) (σSq i) (α i) μ (Λ i) ti : EReal)} := by
  obtain ⟨hΛ, hμ⟩ := isDualFeasible_iff.mp hd
  let g : Fin n → ℝ → ℝ :=
    fun i ti ↦ targetExpectedObj ℙ (fun ω ↦ h ω i) (σSq i) (α i) μ (Λ i) ti
  let A : Fin n → Set EReal := fun i ↦ {v : EReal | ∃ ti : ℝ, v = (g i ti : EReal)}
  let S : Fin n → EReal := fun i ↦ sSup (A i)
  let B : Set EReal := {v : EReal | ∃ t : Fin n → ℝ, v = ((∑ i : Fin n, g i (t i) : ℝ) : EReal)}
  rw [show targetSubproblemVal ℙ h σSq α Λ μ = sSup B from by
    rw [targetSubproblemVal_def]; congr 1; ext v; refine exists_congr fun t ↦ ?_
    simp only [g, add_integral_policySubproblemVal_eq_targetExpectedObj (hσ _) (hα _) hμ (hΛ _)
      (hh_meas _) (fun ω ↦ hh_nonneg ω _) (t _)]]
  change sSup B = ∑ i : Fin n, S i
  have hS_ne_bot : ∀ i, S i ≠ ⊥ := fun i ↦
    ((EReal.bot_lt_coe (g i 0)).trans_le (le_sSup (s := A i) ⟨0, rfl⟩)).ne'
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨t, rfl⟩; rw [ereal_coe_sum]
    exact Finset.sum_le_sum fun i _ ↦ le_sSup (s := A i) ⟨t i, rfl⟩
  · by_cases htop : ∃ i₀ : Fin n, S i₀ = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      rw [show ∑ i : Fin n, S i = ⊤ from by
        rw [← Finset.add_sum_erase Finset.univ S (Finset.mem_univ i₀), hi₀]
        refine EReal.top_add_of_ne_bot
          ((EReal.bot_lt_coe (∑ j ∈ Finset.univ.erase i₀, g j 0)).trans_le ?_).ne'
        rw [ereal_coe_sum]; exact Finset.sum_le_sum fun j _ ↦ le_sSup (s := A j) ⟨0, rfl⟩,
        top_le_iff, EReal.eq_top_iff_forall_lt]
      intro M; let c₀ : ℝ := ∑ j ∈ Finset.univ.erase i₀, g j 0
      obtain ⟨_, ⟨ti₀, rfl⟩, hvi₀⟩ := lt_sSup_iff.mp
        (by rw [hi₀]; exact EReal.coe_lt_top (M - c₀ + 1) : ((M - c₀ + 1 : ℝ) : EReal) < S i₀)
      let t : Fin n → ℝ := fun j ↦ if j = i₀ then ti₀ else 0
      have hsum_eq : ∑ j : Fin n, g j (t j) = g i₀ ti₀ + c₀ := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g j (t j)) (Finset.mem_univ i₀)]
        simp only [t, ↓reduceIte, Finset.sum_congr rfl fun j hj ↦ congrArg (g j)
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1)]; rfl
      exact (EReal.coe_lt_coe_iff.mpr
        (by linarith [EReal.coe_lt_coe_iff.mp hvi₀])).trans_le (le_sSup (s := B) ⟨t, rfl⟩)
    · push Not at htop; rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show B = {(0 : EReal)} from by ext v; simp [B]]; simp
      have hS_coe : ∀ i, S i = ((S i).toReal : EReal) :=
        fun i ↦ (EReal.coe_toReal (htop i) (hS_ne_bot i)).symm
      rw [show ∑ i : Fin n, S i = ((∑ i : Fin n, (S i).toReal : ℝ) : EReal) from by
        rw [ereal_coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ hS_coe i]
      by_contra hlt; push Not at hlt
      set M := (sSup B).toReal; set ε := (∑ i : Fin n, (S i).toReal) - M
      have hM_eq : (M : EReal) = sSup B := EReal.coe_toReal (hlt.trans (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe (∑ i : Fin n, g i 0)).trans_le (le_sSup (s := B) ⟨0, rfl⟩)).ne'
      have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp (hM_eq.symm ▸ hlt))
      choose t ht using fun i ↦ (by
        obtain ⟨_, ⟨ti, rfl⟩, hv⟩ := lt_sSup_iff.mp
          (show (((S i).toReal - ε / ((n : ℝ) + 1) : ℝ) : EReal) < S i from by
            nth_rw 2 [hS_coe i]; rw [EReal.coe_lt_coe_iff]
            linarith [div_pos hε (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
        exact ⟨ti, EReal.coe_lt_coe_iff.mp hv⟩ : ∃ ti, (S i).toReal - ε / ((n : ℝ) + 1) < g i ti)
      have h1 := Finset.sum_lt_sum_of_nonempty
        (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty) fun i _ ↦ ht i
      have h2 : (n : ℝ) * (ε / ((n : ℝ) + 1)) < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
      refine lt_irrefl (M : EReal) (((EReal.coe_lt_coe_iff.mpr ?_).trans_le
        (le_sSup (s := B) ⟨t, rfl⟩)).trans_eq hM_eq.symm)
      linarith [show M = (∑ i : Fin n, (S i).toReal) - ε by dsimp [ε]; ring]

end Papers.arxiv_2305_01053
