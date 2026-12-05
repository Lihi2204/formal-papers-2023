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
public import Papers.arxiv_2305_01053.CVaRProperties
public import Papers.arxiv_2305_01053.LagrangianDuality
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Common Utilities, Rayleigh Outage Properties, and 3-User Network Non-Vacuity

This module formalizes Section IV-D (`\label{subsec:utilities}`, Equation 21), the unit-scale
Rayleigh tail comparison, the outage CDF (`main.tex:683-685`), and
the 3-user Exponential fading benchmark of Section V from
Gokberk Yaylali and Dionysios S. Kalogerias, *"Robust and Reliable Stochastic Resource Allocation
via Tail Waterfilling"* (`arXiv:2305.01053v1`), proved under standard Lean axioms.

## Source correspondence

- `\label{subsec:utilities}` (`main.tex:440-445`): `sumrateUtility`, `concaveOn_sumrateUtility`,
  `isRateSubproblemMaximizer_sumrateUtility_self`, `utilityConjugateVal_sumrateUtility`,
  `not_exists_isRateSubproblemMaximizer_sumrateUtility_of_ne`,
  `dualFunction_sumrateUtility_eq_top_of_ne`, `dualOptVal_sumrateUtility_eq_sInf_mu`.
- `\label{eq:x_to_lambda}` (`main.tex:467-475`, Eq. 21): `proportionalFairnessDomain`,
  `proportionalFairnessUtility`, `concaveOn_proportionalFairnessUtility`,
  `proportionalFairnessMaximizer`, `isRateSubproblemMaximizer_proportionalFairness`,
  `eq_proportionalFairnessMaximizer_of_isRateSubproblemMaximizer`,
  `utilityConjugateVal_proportionalFairnessUtility_of_pos`,
  `utilityConjugateVal_proportionalFairnessUtility_eq_top_of_exists_nonpos`,
  `pos_of_dualFunction_lt_top_proportionalFairness`,
  `dualOptVal_proportionalFairness_eq_sInf`.
- Outage CDF & `\label{fig:cvar_visual}` (`main.tex:172-200, 683-685`): `rateOutageProb`,
  `rateOutageProb_eq_cdf`, `rateOutageProb_nonneg`, `rateOutageProb_le_one`,
  `monotone_rateOutageProb`, `rateOutageProb_anti_policy`, `unitRayleighMeasure`,
  `isProbabilityMeasure_unitRayleighMeasure`, `measureReal_Ioi_unitRayleighMeasure`,
  `ae_pos_unitRayleighMeasure`, `integrable_id_unitRayleighMeasure`,
  `unitRayleighMeasure_cvar_ordering`, `unitRayleighMeasure_cvar_strict_ordering`.
- `\label{sec:performance_eval}` (`main.tex:494-497, 544, 636`): `threeUserFadingMeasure`,
  `threeUserFadingVec`, `threeUserNoiseVar`, `threeUserSumrateWeights`,
  `threeUser_sumrate_strongDuality_and_nonvacuity`,
  `threeUser_proportionalFairness_strongDuality_and_nonvacuity`.
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory BigOperators

private lemma targetSubproblemVal_ne_bot {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ℙ : Measure Ω) (h : Ω → Fin n → ℝ) (σSq α Λ : Fin n → ℝ) (μ : ℝ) :
    targetSubproblemVal ℙ h σSq α Λ μ ≠ ⊥ := by
  have hle : ((∑ i : Fin n, (Λ i * (0 : ℝ) +
      ∫ ω, policySubproblemVal (σSq i) (h ω i) (α i) μ (Λ i) 0 ∂ℙ) : ℝ) : EReal) ≤
      targetSubproblemVal ℙ h σSq α Λ μ := by
    rw [targetSubproblemVal_def]; exact le_sSup ⟨0, rfl⟩
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'

/-! ### Weighted Sumrate Utility -/

/-- Weighted sumrate utility $f_0(\boldsymbol{x}) = \boldsymbol{w}^\top \boldsymbol{x} =
\sum_{i=1}^n w_i x_i$. -/
def sumrateUtility {n : ℕ} (w x : Fin n → ℝ) : ℝ := ∑ i, w i * x i
theorem sumrateUtility_def {n : ℕ} (w : Fin n → ℝ) :
    sumrateUtility w = fun x ↦ ∑ i, w i * x i := by rfl
@[simp, grind =]
theorem sumrateUtility_apply {n : ℕ} (w x : Fin n → ℝ) :
    sumrateUtility w x = ∑ i, w i * x i := by rfl

/-- Weighted sumrate utility $\boldsymbol{x} \mapsto \boldsymbol{w}^\top \boldsymbol{x}$ is
concave on $\mathbb{R}^n$. -/
theorem concaveOn_sumrateUtility {n : ℕ} (w : Fin n → ℝ) :
    ConcaveOn ℝ Set.univ (sumrateUtility w) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [sumrateUtility_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin n, w i * (a * x i + b * y i)) =
      a * (∑ i : Fin n, w i * x i) + b * (∑ i : Fin n, w i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- When $\Lambda = \boldsymbol{w}$, every rate vector $\boldsymbol{x} \in \mathbb{R}^n$
maximizes the weighted sumrate Lagrangian subproblem. -/
theorem isRateSubproblemMaximizer_sumrateUtility_self {n : ℕ} (w x : Fin n → ℝ) :
    IsRateSubproblemMaximizer (sumrateUtility w) Set.univ w x := by
  rw [isRateSubproblemMaximizer_iff]
  exact ⟨Set.mem_univ x, fun y _ ↦ by simp only [sumrateUtility_apply, sub_self, le_refl]⟩

/-- When $\Lambda \ne \boldsymbol{w}$, the unconstrained weighted sumrate subproblem has no
maximizer on $\mathbb{R}^n$. -/
theorem not_exists_isRateSubproblemMaximizer_sumrateUtility_of_ne {n : ℕ} {w Λ : Fin n → ℝ}
    (hne : Λ ≠ w) : ¬∃ xStar, IsRateSubproblemMaximizer (sumrateUtility w) Set.univ Λ xStar := by
  rintro ⟨xStar, hmax⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  set d : ℝ := w i₀ - Λ i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hi₀.symm
  let x : Fin n → ℝ := fun i ↦ if i = i₀ then xStar i₀ + d⁻¹ else xStar i
  have hle := (isRateSubproblemMaximizer_iff.mp hmax).2 x (Set.mem_univ x)
  have hdiff : (sumrateUtility w x - ∑ i : Fin n, Λ i * x i) -
      (sumrateUtility w xStar - ∑ i : Fin n, Λ i * xStar i) = 1 := by
    simp only [sumrateUtility_apply, ← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin n, (w i * x i - Λ i * x i) - (w i * xStar i - Λ i * xStar i) =
        if i = i₀ then 1 else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [x, ite_true]
        rw [show (w i * (xStar i + d⁻¹) - Λ i * (xStar i + d⁻¹)) -
          (w i * xStar i - Λ i * xStar i) = d * d⁻¹ by dsimp [d]; ring, mul_inv_cancel₀ hd]
      · simp [x, hi]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

/-- Conjugate value $\sup_{\boldsymbol{x} \in \mathbb{R}^n} (\boldsymbol{w}^\top \boldsymbol{x}
- \Lambda^\top \boldsymbol{x})$ equals $0$ when $\Lambda = \boldsymbol{w}$ and $+\infty$
otherwise. -/
theorem utilityConjugateVal_sumrateUtility {n : ℕ} (w Λ : Fin n → ℝ) :
    utilityConjugateVal (sumrateUtility w) Set.univ Λ = if Λ = w then 0 else ⊤ := by
  rw [utilityConjugateVal_def]
  by_cases heq : Λ = w
  · subst heq; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hs : {v : EReal | ∃ x ∈ (Set.univ : Set (Fin n → ℝ)),
        v = ((sumrateUtility Λ x - ∑ i : Fin n, Λ i * x i : ℝ) : EReal)} = {0} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_singleton_iff,
        sumrateUtility_apply, sub_self, EReal.coe_zero]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨0, hv⟩⟩
    rw [hs, sSup_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heq
    set d : ℝ := w i₀ - Λ i₀; have hd : d ≠ 0 := sub_ne_zero.mpr hi₀.symm
    let S : Set EReal := {v : EReal | ∃ x ∈ (Set.univ : Set (Fin n → ℝ)),
      v = ((sumrateUtility w x - ∑ i : Fin n, Λ i * x i : ℝ) : EReal)}
    change sSup S = ⊤
    have h0 : (0 : EReal) ≤ sSup S := le_sSup ⟨0, Set.mem_univ _, by simp [sumrateUtility_apply]⟩
    have hne_bot : sSup S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0).ne'
    by_contra hne_top
    set r : ℝ := (sSup S).toReal
    have hcoe : (r : EReal) = sSup S := EReal.coe_toReal hne_top hne_bot
    let x : Fin n → ℝ := fun i ↦ if i = i₀ then (r + 1) * d⁻¹ else 0
    have hx_val : sumrateUtility w x - ∑ i : Fin n, Λ i * x i = r + 1 := by
      simp only [sumrateUtility_apply, ← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin n, w i * x i - Λ i * x i = if i = i₀ then r + 1 else 0 := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp only [x, ite_true]
          rw [show w i * ((r + 1) * d⁻¹) - Λ i * ((r + 1) * d⁻¹) =
            (r + 1) * (d * d⁻¹) by dsimp [d]; ring, mul_inv_cancel₀ hd, mul_one]
        · simp [x, hi]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hle : ((r + 1 : ℝ) : EReal) ≤ (r : EReal) :=
      hcoe ▸ le_sSup ⟨x, Set.mem_univ _, by rw [hx_val]⟩
    linarith [EReal.coe_le_coe_iff.mp hle]

/-- For weighted sumrate utility, the dual function diverges to $+\infty$ whenever $\Lambda \ne
\boldsymbol{w}$. -/
theorem dualFunction_sumrateUtility_eq_top_of_ne {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {h : Ω → Fin n → ℝ} {σSq α w Λ : Fin n → ℝ}
    {P₀ μ : ℝ} (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hd : IsDualFeasible Λ μ) (hne : Λ ≠ w) :
    dualFunction ℙ h σSq α (sumrateUtility w) Set.univ P₀ Λ μ = ⊤ := by
  rw [dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg Set.univ_nonempty hd,
    utilityConjugateVal_sumrateUtility, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ← EReal.coe_mul, EReal.coe_add_top]
  exact EReal.top_add_of_ne_bot (targetSubproblemVal_ne_bot ℙ h σSq α Λ μ)

/-- Variable elimination for weighted sumrate: minimizing the dual function over $(\Lambda, \mu)
\succeq \boldsymbol{0}$ eliminates both $\boldsymbol{x}$ and $\Lambda = \boldsymbol{w}$,
leaving a scalar infimum over $\mu \ge 0$. -/
theorem dualOptVal_sumrateUtility_eq_sInf_mu {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {h : Ω → Fin n → ℝ} {σSq α w : Fin n → ℝ}
    (P₀ : ℝ) (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hw : ∀ i, 0 ≤ w i) :
    dualOptVal ℙ h σSq α (sumrateUtility w) Set.univ P₀ =
      sInf {v : EReal | ∃ μ : ℝ, 0 ≤ μ ∧
        v = (μ * P₀ : EReal) + targetSubproblemVal ℙ h σSq α w μ} := by
  rw [dualOptVal_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun v ⟨μ, hμ, hv⟩ ↦ sInf_le ⟨w, μ, isDualFeasible_iff.mpr ⟨hw, hμ⟩, ?_⟩
    rw [hv, dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg Set.univ_nonempty
      (isDualFeasible_iff.mpr ⟨hw, hμ⟩), utilityConjugateVal_sumrateUtility,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero]
  · refine le_sInf fun v ⟨Λ, μ, hd, hv⟩ ↦ ?_
    by_cases heq : Λ = w
    · subst heq; refine sInf_le ⟨μ, (isDualFeasible_iff.mp hd).2, ?_⟩
      rw [hv, dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg Set.univ_nonempty hd,
        utilityConjugateVal_sumrateUtility, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero]
    · rw [hv, dualFunction_sumrateUtility_eq_top_of_ne hσ hα hh_meas hh_nonneg hd heq]; exact le_top

/-! ### Proportional Fairness Utility -/

/-- Strict positive orthant domain $\mathcal{X} = \mathbb{R}_{>0}^n$ for the proportional
fairness utility. -/
def proportionalFairnessDomain (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}
theorem proportionalFairnessDomain_def (n : ℕ) :
    proportionalFairnessDomain n = {x | ∀ i, 0 < x i} := by rfl
@[simp, grind =]
theorem mem_proportionalFairnessDomain_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ proportionalFairnessDomain n ↔ ∀ i, 0 < x i := by rfl

/-- Convexity of the proportional fairness positive orthant domain. -/
theorem convex_proportionalFairnessDomain (n : ℕ) :
    Convex ℝ (proportionalFairnessDomain n) := fun _ hx _ hy _ _ ha hb hab i ↦ by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; simp [hab, hy i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- Nonemptiness of the proportional fairness positive orthant domain. -/
theorem nonempty_proportionalFairnessDomain (n : ℕ) :
    (proportionalFairnessDomain n).Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- Proportional fairness logarithmic utility $f_0(\boldsymbol{x}) = \sum_{i=1}^n \log(x_i)$. -/
noncomputable def proportionalFairnessUtility {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, Real.log (x i)
theorem proportionalFairnessUtility_def {n : ℕ} :
    (proportionalFairnessUtility : (Fin n → ℝ) → ℝ) = fun x ↦ ∑ i, Real.log (x i) := by rfl
@[simp, grind =]
theorem proportionalFairnessUtility_apply {n : ℕ} (x : Fin n → ℝ) :
    proportionalFairnessUtility x = ∑ i, Real.log (x i) := by rfl

/-- Concavity of the proportional fairness utility on $\mathbb{R}_{>0}^n$. -/
theorem concaveOn_proportionalFairnessUtility (n : ℕ) :
    ConcaveOn ℝ (proportionalFairnessDomain n) proportionalFairnessUtility := by
  refine ⟨convex_proportionalFairnessDomain n, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [proportionalFairnessUtility_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 (hx i) (hy i) ha hb hab

/-- Closed-form maximizer $x_i^*(\Lambda) = 1 / \lambda_i$ of the proportional fairness rate
subproblem. -/
noncomputable def proportionalFairnessMaximizer {n : ℕ} (Λ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 1 / Λ i
theorem proportionalFairnessMaximizer_def {n : ℕ} (Λ : Fin n → ℝ) :
    proportionalFairnessMaximizer Λ = fun i ↦ 1 / Λ i := by rfl
@[simp, grind =]
theorem proportionalFairnessMaximizer_apply {n : ℕ} (Λ : Fin n → ℝ) (i : Fin n) :
    proportionalFairnessMaximizer Λ i = 1 / Λ i := by rfl

private lemma pf_term_le {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    Real.log x - lam * x ≤ Real.log (1 / lam) - lam * (1 / lam) := by
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hlam hx)
  rw [Real.log_mul hlam.ne' hx.ne'] at hlog
  rw [one_div, Real.log_inv, mul_inv_cancel₀ hlam.ne']; linarith

private lemma eq_one_of_log_eq_sub_one {u : ℝ} (hu : 0 < u) (heq : Real.log u = u - 1) :
    u = 1 := by
  by_contra hne
  have hlt := strictConcaveOn_log_Ioi.2 hu (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hlt
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 / 2 : ℝ) * u + 1 / 2)
  linarith

/-- Whenever $\Lambda \succ \boldsymbol{0}$, the vector $x_i^* = 1 / \lambda_i$ maximizes
$\sum_{i=1}^n \log(x_i) - \Lambda^\top \boldsymbol{x}$ over $\mathbb{R}_{>0}^n$. -/
theorem isRateSubproblemMaximizer_proportionalFairness {n : ℕ} {Λ : Fin n → ℝ}
    (hΛ : ∀ i, 0 < Λ i) :
    IsRateSubproblemMaximizer proportionalFairnessUtility (proportionalFairnessDomain n) Λ
      (proportionalFairnessMaximizer Λ) := by
  rw [isRateSubproblemMaximizer_iff]
  refine ⟨fun i ↦ one_div_pos.mpr (hΛ i), fun x hx ↦ ?_⟩
  simp only [proportionalFairnessUtility_apply, proportionalFairnessMaximizer_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ pf_term_le (hΛ i) (hx i)

/-- Strict uniqueness: when $\Lambda \succ \boldsymbol{0}$, $x_i^* = 1 / \lambda_i$ is the
unique maximizer of the proportional fairness subproblem on $\mathbb{R}_{>0}^n$. -/
theorem eq_proportionalFairnessMaximizer_of_isRateSubproblemMaximizer {n : ℕ} {Λ xStar : Fin n → ℝ}
    (hΛ : ∀ i, 0 < Λ i)
    (hmax : IsRateSubproblemMaximizer proportionalFairnessUtility (proportionalFairnessDomain n)
      Λ xStar) :
    xStar = proportionalFairnessMaximizer Λ := by
  obtain ⟨hxStar, hle⟩ := isRateSubproblemMaximizer_iff.mp hmax
  have hopt_le := hle (proportionalFairnessMaximizer Λ) (fun i ↦ one_div_pos.mpr (hΛ i))
  simp only [proportionalFairnessUtility_apply, proportionalFairnessMaximizer_apply,
    ← Finset.sum_sub_distrib] at hopt_le
  have hterm_le : ∀ i ∈ Finset.univ, Real.log (xStar i) - Λ i * xStar i ≤
      Real.log (1 / Λ i) - Λ i * (1 / Λ i) := fun i _ ↦ pf_term_le (hΛ i) (hxStar i)
  have hall_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp
    (le_antisymm (Finset.sum_le_sum hterm_le) hopt_le)
  ext i
  have hi := hall_eq i (Finset.mem_univ i)
  rw [one_div, Real.log_inv, mul_inv_cancel₀ (hΛ i).ne'] at hi
  have hlog : Real.log (Λ i * xStar i) = Λ i * xStar i - 1 := by
    rw [Real.log_mul (hΛ i).ne' (hxStar i).ne']; linarith
  rw [proportionalFairnessMaximizer_apply, one_div]
  exact eq_inv_of_mul_eq_one_right (eq_one_of_log_eq_sub_one (mul_pos (hΛ i) (hxStar i)) hlog)

/-- For $\Lambda \succ \boldsymbol{0}$, the proportional fairness conjugate evaluates to
$\sum_{i=1}^n (-\log(\lambda_i) - 1)$. -/
theorem utilityConjugateVal_proportionalFairnessUtility_of_pos {n : ℕ} {Λ : Fin n → ℝ}
    (hΛ : ∀ i, 0 < Λ i) :
    utilityConjugateVal proportionalFairnessUtility (proportionalFairnessDomain n) Λ =
      ((∑ i : Fin n, (-Real.log (Λ i) - 1) : ℝ) : EReal) := by
  have hmax := isRateSubproblemMaximizer_proportionalFairness hΛ
  have hval : proportionalFairnessUtility (proportionalFairnessMaximizer Λ) -
      ∑ i : Fin n, Λ i * proportionalFairnessMaximizer Λ i =
      ∑ i : Fin n, (-Real.log (Λ i) - 1) := by
    simp only [proportionalFairnessUtility_apply, proportionalFairnessMaximizer_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_div, Real.log_inv, mul_inv_cancel₀ (hΛ i).ne']
  rw [utilityConjugateVal_def]
  exact le_antisymm
    (sSup_le fun _ ⟨x, hx, hveq⟩ ↦ hveq ▸ EReal.coe_le_coe_iff.mpr (hval ▸ hmax.le hx))
    (le_sSup ⟨proportionalFairnessMaximizer Λ, hmax.mem, by rw [hval]⟩)

/-- If $\lambda_i \le 0$ for some user $i$, the proportional fairness conjugate diverges to
$+\infty$. -/
theorem utilityConjugateVal_proportionalFairnessUtility_eq_top_of_exists_nonpos {n : ℕ}
    {Λ : Fin n → ℝ} (h : ∃ i, Λ i ≤ 0) :
    utilityConjugateVal proportionalFairnessUtility (proportionalFairnessDomain n) Λ = ⊤ := by
  obtain ⟨i₀, hi₀⟩ := h
  rw [utilityConjugateVal_def]
  let S : Set EReal := {v : EReal | ∃ x ∈ proportionalFairnessDomain n,
    v = ((proportionalFairnessUtility x - ∑ i : Fin n, Λ i * x i : ℝ) : EReal)}
  change sSup S = ⊤
  have hne_bot : sSup S ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := nonempty_proportionalFairnessDomain n
    have h0 : ((proportionalFairnessUtility x₀ - ∑ i : Fin n, Λ i * x₀ i : ℝ) : EReal) ≤
        sSup S := le_sSup ⟨x₀, hx₀, rfl⟩
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h0).ne'
  by_contra hne_top
  set r : ℝ := (sSup S).toReal
  have hcoe : (r : EReal) = sSup S := EReal.coe_toReal hne_top hne_bot
  set M : ℝ := (r + 1) + ∑ j ∈ Finset.univ.erase i₀, Λ j
  let x : Fin n → ℝ := fun j ↦ if j = i₀ then Real.exp M else 1
  have hx_mem : x ∈ proportionalFairnessDomain n := fun j ↦ by
    by_cases hj : j = i₀ <;> simp [x, hj, Real.exp_pos]
  have hx_ge : r + 1 ≤ proportionalFairnessUtility x - ∑ j : Fin n, Λ j * x j := by
    simp only [proportionalFairnessUtility_apply, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h1 : Real.log (x i₀) - Λ i₀ * x i₀ = M - Λ i₀ * Real.exp M := by
      have hxi₀ : x i₀ = Real.exp M := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hxi₀, Real.log_exp]
    have h2 : ∑ j ∈ Finset.univ.erase i₀, (Real.log (x j) - Λ j * x j) =
        -∑ j ∈ Finset.univ.erase i₀, Λ j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hxj : x j = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1
        simp [hxj]
    have hnonneg : 0 ≤ -(Λ i₀ * Real.exp M) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hi₀ (Real.exp_pos M).le)
    rw [h1, h2]; dsimp [M]; linarith
  have hle : ((proportionalFairnessUtility x - ∑ j : Fin n, Λ j * x j : ℝ) : EReal) ≤
      (r : EReal) := hcoe ▸ le_sSup ⟨x, hx_mem, rfl⟩
  linarith [EReal.coe_le_coe_iff.mp hle]

/-- Any dual feasible pair $(\Lambda, \mu)$ achieving finite proportional fairness dual value
$D(\Lambda, \mu) < +\infty$ satisfies $\Lambda \succ \boldsymbol{0}$ strictly. -/
theorem pos_of_dualFunction_lt_top_proportionalFairness {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {h : Ω → Fin n → ℝ} {σSq α Λ : Fin n → ℝ}
    {P₀ μ : ℝ} (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i)
    (hd : IsDualFeasible Λ μ)
    (hlt : dualFunction ℙ h σSq α proportionalFairnessUtility
      (proportionalFairnessDomain n) P₀ Λ μ < ⊤) :
    ∀ i, 0 < Λ i := by
  by_contra hnot; push Not at hnot
  have htop : dualFunction ℙ h σSq α proportionalFairnessUtility
      (proportionalFairnessDomain n) P₀ Λ μ = ⊤ := by
    rw [dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg
        (nonempty_proportionalFairnessDomain n) hd,
      utilityConjugateVal_proportionalFairnessUtility_eq_top_of_exists_nonpos hnot,
      ← EReal.coe_mul, EReal.coe_add_top]
    exact EReal.top_add_of_ne_bot (targetSubproblemVal_ne_bot ℙ h σSq α Λ μ)
  rw [htop] at hlt; exact lt_self_iff_false ⊤ |>.mp hlt

/-- Variable elimination for proportional fairness: minimizing the dual function over
$(\Lambda, \mu) \succeq \boldsymbol{0}$ restricts strictly to $\Lambda \succ \boldsymbol{0}$
with conjugate term $\sum_{i=1}^n (-\log(\lambda_i) - 1)$. -/
theorem dualOptVal_proportionalFairness_eq_sInf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ}
    (P₀ : ℝ) (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, 0 < α i)
    (hh_meas : ∀ i, AEMeasurable (fun ω ↦ h ω i) ℙ) (hh_nonneg : ∀ ω i, 0 ≤ h ω i) :
    dualOptVal ℙ h σSq α proportionalFairnessUtility (proportionalFairnessDomain n) P₀ =
      sInf {v : EReal | ∃ (Λ : Fin n → ℝ) (μ : ℝ), (∀ i, 0 < Λ i) ∧ 0 ≤ μ ∧
        v = (μ * P₀ : EReal) + ((∑ i : Fin n, (-Real.log (Λ i) - 1) : ℝ) : EReal) +
          targetSubproblemVal ℙ h σSq α Λ μ} := by
  rw [dualOptVal_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun v ⟨Λ, μ, hΛ, hμ, hv⟩ ↦
      sInf_le ⟨Λ, μ, isDualFeasible_iff.mpr ⟨fun i ↦ (hΛ i).le, hμ⟩, ?_⟩
    rw [hv, dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg
        (nonempty_proportionalFairnessDomain n)
        (isDualFeasible_iff.mpr ⟨fun i ↦ (hΛ i).le, hμ⟩),
      utilityConjugateVal_proportionalFairnessUtility_of_pos hΛ]
  · refine le_sInf fun v ⟨Λ, μ, hd, hv⟩ ↦ ?_
    by_cases hΛ : ∀ i, 0 < Λ i
    · refine sInf_le ⟨Λ, μ, hΛ, (isDualFeasible_iff.mp hd).2, ?_⟩
      rw [hv, dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg
          (nonempty_proportionalFairnessDomain n) hd,
        utilityConjugateVal_proportionalFairnessUtility_of_pos hΛ]
    · push Not at hΛ
      have htop : dualFunction ℙ h σSq α proportionalFairnessUtility
          (proportionalFairnessDomain n) P₀ Λ μ = ⊤ := by
        rw [dualFunction_eq_separated _ _ hσ hα hh_meas hh_nonneg
            (nonempty_proportionalFairnessDomain n) hd,
          utilityConjugateVal_proportionalFairnessUtility_eq_top_of_exists_nonpos hΛ,
          ← EReal.coe_mul, EReal.coe_add_top]
        exact EReal.top_add_of_ne_bot (targetSubproblemVal_ne_bot ℙ h σSq α Λ μ)
      rw [hv, htop]; exact le_top

/-! ### Outage Probability CDF and Unit-Scale Rayleigh Tail Comparison -/

/-- Per-user rate outage probability $P_{\mathrm{out}}(r_0) = \mathbb{P}\{r_i(p_i(\boldsymbol{h}),
h_i) \le r_0\}$. -/
noncomputable def rateOutageProb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ℙ : Measure Ω)
    (h : Ω → Fin n → ℝ) (σSq : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ)
    (i : Fin n) (r₀ : ℝ) : ℝ :=
  ℙ.real {ω | channelRate (σSq i) (p (h ω) i) (h ω i) ≤ r₀}
theorem rateOutageProb_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ℙ : Measure Ω)
    (h : Ω → Fin n → ℝ) (σSq : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) :
    rateOutageProb ℙ h σSq p i =
      fun r₀ ↦ ℙ.real {ω | channelRate (σSq i) (p (h ω) i) (h ω i) ≤ r₀} := by rfl
@[simp, grind =]
theorem rateOutageProb_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ℙ : Measure Ω)
    (h : Ω → Fin n → ℝ) (σSq : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ)
    (i : Fin n) (r₀ : ℝ) :
    rateOutageProb ℙ h σSq p i r₀ =
      ℙ.real {ω | channelRate (σSq i) (p (h ω) i) (h ω i) ≤ r₀} := by rfl

/-- Outage probability equals the cumulative distribution function of the instantaneous channel
rate under $\mathbb{P}$. -/
theorem rateOutageProb_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {h : Ω → Fin n → ℝ} {σSq : Fin n → ℝ}
    {p : (Fin n → ℝ) → Fin n → ℝ} {i : Fin n}
    (hmeas : AEMeasurable (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) ℙ) (r₀ : ℝ) :
    rateOutageProb ℙ h σSq p i r₀ =
      ProbabilityTheory.cdf (ℙ.map (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) r₀ := by
  have _ : IsProbabilityMeasure (ℙ.map (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).mpr ‹_›
  rw [ProbabilityTheory.cdf_eq_real, rateOutageProb_apply, Measure.real_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic]
  rfl

/-- Outage probability is always nonnegative. -/
theorem rateOutageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ℙ : Measure Ω)
    (h : Ω → Fin n → ℝ) (σSq : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ)
    (i : Fin n) (r₀ : ℝ) : 0 ≤ rateOutageProb ℙ h σSq p i r₀ := measureReal_nonneg

/-- On any probability space, outage probability is bounded above by $1$. -/
theorem rateOutageProb_le_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] (h : Ω → Fin n → ℝ) (σSq : Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (r₀ : ℝ) :
    rateOutageProb ℙ h σSq p i r₀ ≤ 1 := measureReal_le_one

/-- Outage probability $r_0 \mapsto P_{\mathrm{out}}(r_0)$ is monotone nondecreasing. -/
theorem monotone_rateOutageProb {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] (h : Ω → Fin n → ℝ) (σSq : Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) :
    Monotone (rateOutageProb ℙ h σSq p i) := fun _ _ hr ↦ by
  rw [rateOutageProb_apply, rateOutageProb_apply]; exact measureReal_mono fun _ hω ↦ le_trans hω hr

/-- Pointwise larger nonnegative power allocation policies reduce outage probability. -/
theorem rateOutageProb_anti_policy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {h : Ω → Fin n → ℝ} {σSq : Fin n → ℝ}
    {p₁ p₂ : (Fin n → ℝ) → Fin n → ℝ} {i : Fin n} (hσ : 0 < σSq i)
    (hh : ∀ ω, 0 ≤ h ω i) (hp₁ : ∀ ω, 0 ≤ p₁ (h ω) i)
    (hle : ∀ ω, p₁ (h ω) i ≤ p₂ (h ω) i) (r₀ : ℝ) :
    rateOutageProb ℙ h σSq p₂ i r₀ ≤ rateOutageProb ℙ h σSq p₁ i r₀ := by
  rw [rateOutageProb_apply, rateOutageProb_apply]
  exact measureReal_mono fun ω hω ↦
    le_trans (channelRate_mono_power hσ (hh ω) (hp₁ ω) (hle ω)) hω

/-- Unit-scale ($\sigma = 1$) Rayleigh distribution constructed as the pushforward of
$\mathrm{Exp}(1/2)$ under $\sqrt{\cdot}$. -/
noncomputable def unitRayleighMeasure : Measure ℝ :=
  (ProbabilityTheory.expMeasure (1 / 2)).map Real.sqrt
theorem unitRayleighMeasure_def :
    unitRayleighMeasure = (ProbabilityTheory.expMeasure (1 / 2)).map Real.sqrt := by rfl

/-- `unitRayleighMeasure` is a probability measure. -/
theorem isProbabilityMeasure_unitRayleighMeasure : IsProbabilityMeasure unitRayleighMeasure := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / 2 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  rw [unitRayleighMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Real.continuous_sqrt.measurable.aemeasurable).mpr ‹_›

/-- Survival tail of the unit-scale Rayleigh distribution: $\mathbb{P}(Z > r) = e^{-r^2 / 2}$ for
every $r \ge 0$. -/
theorem measureReal_Ioi_unitRayleighMeasure {r : ℝ} (hr : 0 ≤ r) :
    unitRayleighMeasure.real (Set.Ioi r) = Real.exp (-r ^ 2 / 2) := by
  have hpre : Real.sqrt ⁻¹' Set.Ioi r = Set.Ioi (r ^ 2) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Real.lt_sqrt hr]
  rw [unitRayleighMeasure_def, Measure.real_def,
    Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Ioi, hpre, ← Measure.real_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) (r ^ 2),
    ite_eq_left_iff.mpr fun h ↦ absurd (sq_nonneg r) h]
  congr 1; ring

/-- The unit-scale Rayleigh distribution is almost surely strictly positive. -/
theorem ae_pos_unitRayleighMeasure : ∀ᵐ z ∂unitRayleighMeasure, 0 < z := by
  rw [unitRayleighMeasure_def,
    ae_map_iff Real.continuous_sqrt.measurable.aemeasurable measurableSet_Ioi]
  exact (TauCeti.Probability.ae_pos_expMeasure (1 / 2)).mono fun _ hx ↦ Real.sqrt_pos.mpr hx

/-- The identity random variable is integrable under the unit-scale Rayleigh law. -/
theorem integrable_id_unitRayleighMeasure : Integrable id unitRayleighMeasure := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / 2 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  rw [unitRayleighMeasure_def,
    integrable_map_measure aestronglyMeasurable_id Real.continuous_sqrt.measurable.aemeasurable]
  have hint_id : Integrable id (ProbabilityTheory.expMeasure (1 / 2 : ℝ)) :=
    (TauCeti.Probability.memLp_id_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)).integrable one_le_two
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_id)
    Real.continuous_sqrt.aestronglyMeasurable ?_
  refine (TauCeti.Probability.ae_pos_expMeasure (1 / 2)).mono fun x hx ↦ ?_
  dsimp only [Function.comp_apply, id_eq, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  have hsq : x ≤ (1 + x) ^ 2 := by nlinarith [hx.le]
  simpa [Real.sqrt_sq (by linarith : 0 ≤ 1 + x)] using Real.sqrt_le_sqrt hsq

/-- Risk ordering for the unit-scale Rayleigh variable at confidence level $\alpha = 3 / 5$:
$0 < -\mathrm{CV@R}^{3/5}[-Z] \le \mathbb{E}[Z] \le \mathrm{CV@R}^{3/5}[Z]$. -/
theorem unitRayleighMeasure_cvar_ordering :
    0 < rewardCVaR unitRayleighMeasure (3 / 5) id ∧
      rewardCVaR unitRayleighMeasure (3 / 5) id ≤ (∫ z, z ∂unitRayleighMeasure) ∧
      (∫ z, z ∂unitRayleighMeasure) ≤ cvar unitRayleighMeasure (3 / 5) id := by
  have _ : IsProbabilityMeasure unitRayleighMeasure := isProbabilityMeasure_unitRayleighMeasure
  have hα : (3 / 5 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨rewardCVaR_pos_of_ae_pos integrable_id_unitRayleighMeasure ae_pos_unitRayleighMeasure hα,
    rewardCVaR_le_integral integrable_id_unitRayleighMeasure hα,
    integral_le_cvar integrable_id_unitRayleighMeasure hα⟩

private lemma integral_lt_cvar_of_not_ae_const {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hnc : ¬ ∃ c : ℝ, ∀ᵐ ω ∂ℙ, z ω = c) :
    (∫ ω, z ω ∂ℙ) < cvar ℙ α z := by
  have hle : (∫ ω, z ω ∂ℙ) ≤ cvar ℙ α z := integral_le_cvar hz ⟨hα.1, hα.2.le⟩
  by_contra hnot
  have heq : cvar ℙ α z = ∫ ω, z ω ∂ℙ := le_antisymm (not_lt.mp hnot) hle
  set t : ℝ := ProbabilityTheory.rvValueAtRisk ℙ (1 - α) z
  have hcvar_t : cvarAuxObj ℙ α z t = ∫ ω, z ω ∂ℙ :=
    (cvarAuxObj_rvValueAtRisk hz hα).trans
      ((cvar_eq_rvExpectedShortfall hz ⟨hα.1, hα.2.le⟩).symm.trans heq)
  have hint1 : Integrable (fun ω ↦ max (z ω - t) 0) ℙ := integrable_max_sub_zero hz t
  have hint2 : Integrable (fun ω ↦ max (t - z ω) 0) ℙ := by
    have hfun : (fun ω ↦ max (t - z ω) 0) = fun ω ↦ max ((-z) ω - -t) 0 := by
      ext ω; simp only [Pi.neg_apply]; congr 1; ring
    rw [hfun]; exact integrable_max_sub_zero hz.neg (-t)
  have hpt : (fun ω ↦ z ω - t) = fun ω ↦ max (z ω - t) 0 - max (t - z ω) 0 := by
    ext ω; rcases le_total t (z ω) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
  have hint_sub : (∫ ω, z ω ∂ℙ) - t =
      (∫ ω, max (z ω - t) 0 ∂ℙ) - ∫ ω, max (t - z ω) 0 ∂ℙ := by
    calc (∫ ω, z ω ∂ℙ) - t
        = ∫ ω, (z ω - t) ∂ℙ := by rw [integral_sub hz (integrable_const t)]; simp
      _ = ∫ ω, (max (z ω - t) 0 - max (t - z ω) 0) ∂ℙ := by rw [hpt]
      _ = (∫ ω, max (z ω - t) 0 ∂ℙ) - ∫ ω, max (t - z ω) 0 ∂ℙ := integral_sub hint1 hint2
  rw [cvarAuxObj_apply] at hcvar_t
  have hsum_zero : ((1 / α) - 1) * (∫ ω, max (z ω - t) 0 ∂ℙ) +
      (∫ ω, max (t - z ω) 0 ∂ℙ) = 0 := by linarith
  have hcoef_pos : 0 < 1 / α - 1 := sub_pos.mpr ((one_lt_div hα.1).mpr hα.2)
  have hI1_nn : 0 ≤ ∫ ω, max (z ω - t) 0 ∂ℙ := integral_nonneg fun _ ↦ le_max_right _ _
  have hI2_nn : 0 ≤ ∫ ω, max (t - z ω) 0 ∂ℙ := integral_nonneg fun _ ↦ le_max_right _ _
  have hmul_zero : ((1 / α) - 1) * (∫ ω, max (z ω - t) 0 ∂ℙ) = 0 := by
    linarith [mul_nonneg hcoef_pos.le hI1_nn]
  have hI1_zero : ∫ ω, max (z ω - t) 0 ∂ℙ = 0 :=
    (mul_eq_zero.mp hmul_zero).resolve_left hcoef_pos.ne'
  have hI2_zero : ∫ ω, max (t - z ω) 0 ∂ℙ = 0 := by linarith
  have hae1 : (fun ω ↦ max (z ω - t) 0) =ᵐ[ℙ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hint1).mp hI1_zero
  have hae2 : (fun ω ↦ max (t - z ω) 0) =ᵐ[ℙ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hint2).mp hI2_zero
  refine hnc ⟨t, ?_⟩
  filter_upwards [hae1, hae2] with ω hω1 hω2
  have h1 : z ω - t ≤ 0 := (le_max_left _ _).trans hω1.le
  have h2 : t - z ω ≤ 0 := (le_max_left _ _).trans hω2.le
  linarith

/-- Strict risk ordering for the unit-scale Rayleigh variable at confidence level $\alpha = 3 / 5$:
$0 < -\mathrm{CV@R}^{3/5}[-Z] < \mathbb{E}[Z] < \mathrm{CV@R}^{3/5}[Z]$ (Figure 2). -/
theorem unitRayleighMeasure_cvar_strict_ordering :
    0 < rewardCVaR unitRayleighMeasure (3 / 5) id ∧
      rewardCVaR unitRayleighMeasure (3 / 5) id < (∫ z, z ∂unitRayleighMeasure) ∧
      (∫ z, z ∂unitRayleighMeasure) < cvar unitRayleighMeasure (3 / 5) id := by
  have _ : IsProbabilityMeasure unitRayleighMeasure := isProbabilityMeasure_unitRayleighMeasure
  have hα : (3 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hnc : ¬ ∃ c : ℝ, ∀ᵐ z ∂unitRayleighMeasure, id z = c := by
    rintro ⟨c, hc⟩
    have htail : unitRayleighMeasure.real (Set.Ioi 1) = Real.exp (-1 ^ 2 / 2) :=
      measureReal_Ioi_unitRayleighMeasure zero_le_one
    rcases le_or_gt c 1 with hle | hgt
    · have hsub : Set.Ioi (1 : ℝ) ⊆ {z | ¬id z = c} := fun z hz hzc ↦ by
        dsimp at hzc; linarith [Set.mem_Ioi.mp hz]
      have hnull : unitRayleighMeasure (Set.Ioi (1 : ℝ)) = 0 :=
        measure_mono_null hsub (ae_iff.mp hc)
      have hreal : unitRayleighMeasure.real (Set.Ioi (1 : ℝ)) = 0 := by
        rw [Measure.real_def, hnull, ENNReal.toReal_zero]
      linarith [Real.exp_pos (-1 ^ 2 / 2 : ℝ)]
    · have hsub : (Set.Ioi (1 : ℝ))ᶜ ⊆ {z | ¬id z = c} := fun z hz hzc ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt, id_eq] at hz hzc ⊢
        linarith
      have hnull : unitRayleighMeasure (Set.Ioi (1 : ℝ))ᶜ = 0 :=
        measure_mono_null hsub (ae_iff.mp hc)
      rw [prob_compl_eq_one_sub measurableSet_Ioi, tsub_eq_zero_iff_le] at hnull
      have hone : unitRayleighMeasure (Set.Ioi (1 : ℝ)) = 1 := le_antisymm prob_le_one hnull
      have hreal : unitRayleighMeasure.real (Set.Ioi (1 : ℝ)) = 1 := by
        rw [Measure.real_def, hone, ENNReal.toReal_one]
      have hexp : Real.exp (-1 ^ 2 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
  have hnc_neg : ¬ ∃ c : ℝ, ∀ᵐ z ∂unitRayleighMeasure, (-id) z = c := fun ⟨c, hc⟩ ↦
    hnc ⟨-c, hc.mono fun z hz ↦ by dsimp only [Pi.neg_apply, id_eq] at hz ⊢; linarith⟩
  have hlt_neg := integral_lt_cvar_of_not_ae_const integrable_id_unitRayleighMeasure.neg hα hnc_neg
  have hint_neg : (∫ z, (-id) z ∂unitRayleighMeasure) = -∫ z, z ∂unitRayleighMeasure :=
    integral_neg (fun z : ℝ ↦ z)
  have hrew : rewardCVaR unitRayleighMeasure (3 / 5) id < ∫ z, z ∂unitRayleighMeasure := by
    rw [rewardCVaR_def]; linarith
  exact ⟨unitRayleighMeasure_cvar_ordering.1, hrew,
    integral_lt_cvar_of_not_ae_const integrable_id_unitRayleighMeasure hα hnc⟩

/-! ### Concrete 3-User Exponential Fading Network and Joint Non-Vacuity -/

/-- Channel fading distribution for the 3-user network with i.i.d. unit-mean Exponential channel
power gains $\boldsymbol{h} \sim \bigotimes_{i=1}^3 \mathrm{Exp}(1)$. -/
noncomputable def threeUserFadingMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 ↦ ProbabilityTheory.expMeasure 1)
theorem threeUserFadingMeasure_def :
    threeUserFadingMeasure = Measure.pi (fun _ : Fin 3 ↦ ProbabilityTheory.expMeasure 1) := by
  rfl

/-- Pointwise nonnegative fading gain map $\omega \mapsto (\max(\omega_i, 0))_{i < 3}$, agreeing
almost everywhere with $\omega$ under `threeUserFadingMeasure`. -/
noncomputable def threeUserFadingVec (ω : Fin 3 → ℝ) (i : Fin 3) : ℝ := max (ω i) 0
theorem threeUserFadingVec_def :
    threeUserFadingVec = fun (ω : Fin 3 → ℝ) (i : Fin 3) ↦ max (ω i) 0 := by rfl
@[simp, grind =]
theorem threeUserFadingVec_apply (ω : Fin 3 → ℝ) (i : Fin 3) :
    threeUserFadingVec ω i = max (ω i) 0 := by rfl

/-- Receiver noise variances $\sigma^2 = (1, 2, 3/2)$ for the 3-user network. -/
noncomputable def threeUserNoiseVar : Fin 3 → ℝ := ![1, 2, 3 / 2]
theorem threeUserNoiseVar_def : threeUserNoiseVar = ![1, 2, 3 / 2] := by rfl

/-- Uniform sumrate weights $w_i = 1 / 3$ for the 3-user network. -/
noncomputable def threeUserSumrateWeights : Fin 3 → ℝ := fun _ ↦ 1 / 3
theorem threeUserSumrateWeights_def :
    threeUserSumrateWeights = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by rfl
@[simp, grind =]
theorem threeUserSumrateWeights_apply (i : Fin 3) : threeUserSumrateWeights i = 1 / 3 := by rfl

/-- `threeUserFadingMeasure` is a probability measure. -/
theorem isProbabilityMeasure_threeUserFadingMeasure :
    IsProbabilityMeasure threeUserFadingMeasure := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [threeUserFadingMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure (fun _ : Fin 3 ↦ ProbabilityTheory.expMeasure 1)

/-- Pointwise nonnegativity of `threeUserFadingVec`. -/
theorem threeUserFadingVec_nonneg (ω : Fin 3 → ℝ) (i : Fin 3) :
    0 ≤ threeUserFadingVec ω i := le_max_right _ _

/-- Positivity of every receiver noise variance in `threeUserNoiseVar`. -/
theorem threeUserNoiseVar_pos (i : Fin 3) : 0 < threeUserNoiseVar i := by
  rw [threeUserNoiseVar_def]; fin_cases i <;> norm_num

private lemma threeUserNoiseVar_ge_one (i : Fin 3) : 1 ≤ threeUserNoiseVar i := by
  rw [threeUserNoiseVar_def]; fin_cases i <;> norm_num

private lemma threeUser_eval_measurePreserving (i : Fin 3) :
    MeasurePreserving (Function.eval i) threeUserFadingMeasure
      (ProbabilityTheory.expMeasure 1) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [threeUserFadingMeasure_def]
  exact MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ ProbabilityTheory.expMeasure 1) i

private lemma threeUser_eval_ae_pos (i : Fin 3) : ∀ᵐ ω ∂threeUserFadingMeasure, 0 < ω i :=
  (threeUser_eval_measurePreserving i).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_pos_expMeasure 1)

/-- Almost-everywhere strict positivity of each user's fading gain under
`threeUserFadingMeasure`. -/
theorem ae_pos_threeUserFadingVec (i : Fin 3) :
    ∀ᵐ ω ∂threeUserFadingMeasure, 0 < threeUserFadingVec ω i :=
  (threeUser_eval_ae_pos i).mono fun _ hω ↦ lt_of_lt_of_le hω (le_max_left _ _)

private lemma threeUserFadingVec_ae_eq_eval (i : Fin 3) :
    (fun ω ↦ threeUserFadingVec ω i) =ᵐ[threeUserFadingMeasure] fun ω ↦ ω i :=
  (threeUser_eval_ae_pos i).mono fun _ hω ↦ by simp [threeUserFadingVec_apply, max_eq_left hω.le]

/-- Integrability of each user's fading gain under `threeUserFadingMeasure`. -/
theorem integrable_threeUserFadingVec (i : Fin 3) :
    Integrable (fun ω ↦ threeUserFadingVec ω i) threeUserFadingMeasure := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hint_id : Integrable id (ProbabilityTheory.expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure zero_lt_one).integrable one_le_two
  have hint_eval : Integrable (fun ω : Fin 3 → ℝ ↦ ω i) threeUserFadingMeasure :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mp
      ((threeUser_eval_measurePreserving i).map_eq.symm ▸ hint_id)
  exact hint_eval.congr (threeUserFadingVec_ae_eq_eval i).symm

private lemma integral_threeUserFadingVec_eq_one (i : Fin 3) :
    ∫ ω, threeUserFadingVec ω i ∂threeUserFadingMeasure = 1 := by
  rw [integral_congr_ae (threeUserFadingVec_ae_eq_eval i)]
  have himap := (integral_map (μ := threeUserFadingMeasure)
    (measurable_pi_apply i).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id).symm
  rw [(threeUser_eval_measurePreserving i).map_eq,
    TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one] at himap
  exact himap

private lemma threeUser_exists_slater_witness (α : Fin 3 → ℝ) (hα : ∀ i, α i ∈ Set.Ioc 0 1) :
    ∃ (x : Fin 3 → ℝ) (p : (Fin 3 → ℝ) → Fin 3 → ℝ),
      x ∈ proportionalFairnessDomain 3 ∧
        IsAdmissiblePolicy threeUserFadingMeasure threeUserFadingVec p ∧
        (∀ i, x i < rewardCVaR threeUserFadingMeasure (α i)
          (fun ω ↦ channelRate (threeUserNoiseVar i) (p (threeUserFadingVec ω) i)
            (threeUserFadingVec ω i))) ∧
        meanPowerL1Norm threeUserFadingMeasure threeUserFadingVec p < 10 := by
  have _ : IsProbabilityMeasure threeUserFadingMeasure :=
    isProbabilityMeasure_threeUserFadingMeasure
  let p₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ _ ↦ 1
  have hp₀ : IsAdmissiblePolicy threeUserFadingMeasure threeUserFadingVec p₀ :=
    isAdmissiblePolicy_iff.mpr ⟨fun _ _ ↦ zero_le_one, fun _ ↦ integrable_const 1⟩
  have hpow : meanPowerL1Norm threeUserFadingMeasure threeUserFadingVec p₀ < 10 := by
    rw [meanPowerL1Norm_eq_sum _ _ (fun _ _ ↦ zero_le_one)]; simp [integral_const]; norm_num
  have hr_pos : ∀ i : Fin 3, 0 < rewardCVaR threeUserFadingMeasure (α i)
      (fun ω ↦ channelRate (threeUserNoiseVar i) (p₀ (threeUserFadingVec ω) i)
        (threeUserFadingVec ω i)) := fun i ↦ by
    have hint := integrable_channelRate (threeUserNoiseVar_pos i)
      (fun ω ↦ threeUserFadingVec_nonneg ω i) (integrable_threeUserFadingVec i) hp₀
    have hae : ∀ᵐ ω ∂threeUserFadingMeasure, 0 < channelRate (threeUserNoiseVar i)
        (p₀ (threeUserFadingVec ω) i) (threeUserFadingVec ω i) :=
      (ae_pos_threeUserFadingVec i).mono fun ω hω ↦ by
        rw [channelRate_apply]; apply Real.log_pos
        linarith [div_pos (mul_pos hω zero_lt_one) (threeUserNoiseVar_pos i)]
    exact rewardCVaR_pos_of_ae_pos hint hae (hα i)
  let x₀ : Fin 3 → ℝ := fun i ↦ (1 / 2) * rewardCVaR threeUserFadingMeasure (α i)
    (fun ω ↦ channelRate (threeUserNoiseVar i) (p₀ (threeUserFadingVec ω) i)
      (threeUserFadingVec ω i))
  exact ⟨x₀, p₀, fun i ↦ mul_pos (by norm_num) (hr_pos i), hp₀,
    fun i ↦ by dsimp [x₀]; linarith [hr_pos i], hpow⟩

private lemma threeUser_feasible_rate_le {α : Fin 3 → ℝ} {X : Set (Fin 3 → ℝ)}
    (hα : ∀ i, α i ∈ Set.Ioc 0 1) {x : Fin 3 → ℝ} {p : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf : IsRiskAwareFeasible threeUserFadingMeasure
      threeUserFadingVec threeUserNoiseVar α X 10 x p)
    (i : Fin 3) : x i ≤ 11 := by
  have _ : IsProbabilityMeasure threeUserFadingMeasure :=
    isProbabilityMeasure_threeUserFadingMeasure
  obtain ⟨_, hp, hr, hP⟩ := isRiskAwareFeasible_iff.mp hf
  obtain ⟨hp_nn, hp_int⟩ := isAdmissiblePolicy_iff.mp hp
  have hrate_int := integrable_channelRate (threeUserNoiseVar_pos i)
    (fun ω ↦ threeUserFadingVec_nonneg ω i) (integrable_threeUserFadingVec i) hp
  have hbound_int : Integrable (fun ω ↦ threeUserFadingVec ω i +
      p (threeUserFadingVec ω) i / threeUserNoiseVar i) threeUserFadingMeasure :=
    (integrable_threeUserFadingVec i).add ((hp_int i).div_const _)
  have h2 := ((hr i).trans (rewardCVaR_le_integral hrate_int (hα i))).trans
    (integral_mono hrate_int hbound_int fun ω ↦
      channelRate_le_add_div (threeUserNoiseVar_pos i) (hp_nn _ i) (threeUserFadingVec_nonneg ω i))
  rw [integral_add (integrable_threeUserFadingVec i) ((hp_int i).div_const _),
    integral_div, integral_threeUserFadingVec_eq_one i] at h2
  have hpow_i : ∫ ω, p (threeUserFadingVec ω) i ∂threeUserFadingMeasure ≤ 10 := by
    have hle_sum : ∫ ω, p (threeUserFadingVec ω) i ∂threeUserFadingMeasure ≤
        ∑ j : Fin 3, ∫ ω, p (threeUserFadingVec ω) j ∂threeUserFadingMeasure :=
      Finset.single_le_sum
        (f := fun j ↦ ∫ ω, p (threeUserFadingVec ω) j ∂threeUserFadingMeasure)
        (fun j _ ↦ integral_nonneg fun ω ↦ hp_nn _ j) (Finset.mem_univ i)
    rw [← meanPowerL1Norm_eq_sum _ _ hp_nn] at hle_sum; exact hle_sum.trans hP
  have hdiv_le :
      (∫ ω, p (threeUserFadingVec ω) i ∂threeUserFadingMeasure) / threeUserNoiseVar i ≤ 10 :=
    (div_le_self (integral_nonneg fun ω ↦ hp_nn _ i) (threeUserNoiseVar_ge_one i)).trans hpow_i
  linarith

private lemma threeUser_strong_duality_base (α : Fin 3 → ℝ) (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    {f₀ : (Fin 3 → ℝ) → ℝ} {X : Set (Fin 3 → ℝ)} (hX : Convex ℝ X) (hf₀ : ConcaveOn ℝ X f₀)
    (hdom : proportionalFairnessDomain 3 ⊆ X)
    {C : ℝ} (hub : ∀ x ∈ X, (∀ i, x i ≤ 11) → f₀ x ≤ C) :
    HasSlaterCondition threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar α X 10 ∧
      (⊥ < riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          α f₀ X 10 ∧
        riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          α f₀ X 10 < ⊤) ∧
      (riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          α f₀ X 10 =
        expandedRiskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          α f₀ X 10 ∧
        riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          α f₀ X 10 =
        dualOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar α f₀ X 10) ∧
      ∃ (Λ : Fin 3 → ℝ) (μ : ℝ), IsDualFeasible Λ μ ∧
        dualFunction threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          α f₀ X 10 Λ μ =
        dualOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar α f₀ X 10 := by
  have _ : IsProbabilityMeasure threeUserFadingMeasure :=
    isProbabilityMeasure_threeUserFadingMeasure
  obtain ⟨x₀, p₀, hx₀, hp₀, hr₀, hpow₀⟩ := threeUser_exists_slater_witness α hα
  have hSlater : HasSlaterCondition threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
      α X 10 := hasSlaterCondition_iff.mpr ⟨x₀, p₀, hdom hx₀, hp₀, hr₀, hpow₀⟩
  have hbot : ⊥ < riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
      α f₀ X 10 := by
    have hfeas₀ := isRiskAwareFeasible_iff.mpr ⟨hdom hx₀, hp₀, fun i ↦ (hr₀ i).le, hpow₀.le⟩
    rw [riskAwarePrimalOptVal_def]
    exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_sSup ⟨x₀, p₀, hfeas₀, rfl⟩)
  have htop : riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
      α f₀ X 10 < ⊤ := by
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top C)
    rw [riskAwarePrimalOptVal_def]
    refine sSup_le fun _ ⟨x, p, hfeas, hveq⟩ ↦ hveq ▸ EReal.coe_le_coe_iff.mpr ?_
    exact hub x (isRiskAwareFeasible_iff.mp hfeas).1 (threeUser_feasible_rate_le hα hfeas)
  have hExpEq := riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal threeUserNoiseVar_pos hα
    threeUserFadingVec_nonneg integrable_threeUserFadingVec hX hf₀ hSlater
  obtain ⟨hDualEq, Λ, μ, hd, hD_eq⟩ := riskAwarePrimalOptVal_eq_dualOptVal threeUserNoiseVar_pos
    hα threeUserFadingVec_nonneg integrable_threeUserFadingVec hX hf₀ hSlater
  exact ⟨hSlater, ⟨hbot, htop⟩, ⟨hExpEq, hDualEq⟩, Λ, μ, hd, hD_eq⟩

/-- Joint intended-domain non-vacuity and strong duality for the concrete 3-user Exponential
fading network under weighted sumrate utility at confidence level $\alpha = 0.53$ and budget
$P_0 = 10$, including exact attainment of $\Lambda^* = \boldsymbol{w}$. -/
theorem threeUser_sumrate_strongDuality_and_nonvacuity :
    HasSlaterCondition threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
        (fun _ ↦ 53 / 100) Set.univ 10 ∧
      (⊥ < riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10 ∧
        riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10 < ⊤) ∧
      (riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10 =
        expandedRiskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10 ∧
        riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10 =
        dualOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10) ∧
      ∃ μ : ℝ, 0 ≤ μ ∧
        dualFunction threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10
          threeUserSumrateWeights μ =
        dualOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 53 / 100) (sumrateUtility threeUserSumrateWeights) Set.univ 10 := by
  have _ : IsProbabilityMeasure threeUserFadingMeasure :=
    isProbabilityMeasure_threeUserFadingMeasure
  have hub : ∀ x ∈ (Set.univ : Set (Fin 3 → ℝ)), (∀ i, x i ≤ 11) →
      sumrateUtility threeUserSumrateWeights x ≤ 11 := fun x _ hx ↦ by
    rw [sumrateUtility_apply]
    calc ∑ i : Fin 3, threeUserSumrateWeights i * x i
        ≤ ∑ _ : Fin 3, (1 / 3 : ℝ) * 11 := Finset.sum_le_sum fun i _ ↦ by
          rw [threeUserSumrateWeights_apply]; exact mul_le_mul_of_nonneg_left (hx i) (by norm_num)
      _ = 11 := by norm_num
  obtain ⟨hSlater, ⟨hbot, htop⟩, ⟨hExpEq, hDualEq⟩, Λ, μ, hd, hD_eq⟩ :=
    threeUser_strong_duality_base (fun _ ↦ 53 / 100) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      convex_univ (concaveOn_sumrateUtility threeUserSumrateWeights) (Set.subset_univ _) hub
  have hΛ_eq : Λ = threeUserSumrateWeights := by
    by_contra hne
    have hD_top := dualFunction_sumrateUtility_eq_top_of_ne (α := fun _ ↦ 53 / 100) (P₀ := 10)
      threeUserNoiseVar_pos (fun _ ↦ by norm_num)
      (fun i ↦ (integrable_threeUserFadingVec i).aemeasurable) threeUserFadingVec_nonneg hd hne
    rw [hD_top, ← hDualEq] at hD_eq; rw [← hD_eq] at htop; exact lt_self_iff_false ⊤ |>.mp htop
  rw [hΛ_eq] at hD_eq
  exact ⟨hSlater, ⟨hbot, htop⟩, ⟨hExpEq, hDualEq⟩, μ, (isDualFeasible_iff.mp hd).2, hD_eq⟩

/-- Joint intended-domain non-vacuity and strong duality for the concrete 3-user Exponential
fading network under proportional fairness utility at confidence level $\alpha = 0.51$ and budget
$P_0 = 10$, including strict positivity of optimal dual rate multipliers $\Lambda^* \succ
\boldsymbol{0}$. -/
theorem threeUser_proportionalFairness_strongDuality_and_nonvacuity :
    HasSlaterCondition threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
        (fun _ ↦ 51 / 100) (proportionalFairnessDomain 3) 10 ∧
      (⊥ < riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 ∧
        riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 < ⊤) ∧
      (riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 =
        expandedRiskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 ∧
        riskAwarePrimalOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 =
        dualOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10) ∧
      ∃ (Λ : Fin 3 → ℝ) (μ : ℝ), IsDualFeasible Λ μ ∧ (∀ i, 0 < Λ i) ∧
        dualFunction threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 Λ μ =
        dualOptVal threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
          (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 := by
  have _ : IsProbabilityMeasure threeUserFadingMeasure :=
    isProbabilityMeasure_threeUserFadingMeasure
  have hub : ∀ x ∈ proportionalFairnessDomain 3, (∀ i, x i ≤ 11) →
      proportionalFairnessUtility x ≤ 30 := fun x hx_pos hx_le ↦ by
    rw [proportionalFairnessUtility_apply]
    calc ∑ i : Fin 3, Real.log (x i)
        ≤ ∑ _ : Fin 3, (10 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          linarith [Real.log_le_sub_one_of_pos (hx_pos i), hx_le i]
      _ = 30 := by norm_num
  obtain ⟨hSlater, ⟨hbot, htop⟩, ⟨hExpEq, hDualEq⟩, Λ, μ, hd, hD_eq⟩ :=
    threeUser_strong_duality_base (fun _ ↦ 51 / 100) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (convex_proportionalFairnessDomain 3) (concaveOn_proportionalFairnessUtility 3)
      Set.Subset.rfl hub
  have hD_lt : dualFunction threeUserFadingMeasure threeUserFadingVec threeUserNoiseVar
      (fun _ ↦ 51 / 100) proportionalFairnessUtility (proportionalFairnessDomain 3) 10 Λ μ < ⊤ := by
    rw [hD_eq, ← hDualEq]; exact htop
  have hΛ_pos := pos_of_dualFunction_lt_top_proportionalFairness threeUserNoiseVar_pos
    (fun _ ↦ by norm_num) (fun i ↦ (integrable_threeUserFadingVec i).aemeasurable)
    threeUserFadingVec_nonneg hd hD_lt
  exact ⟨hSlater, ⟨hbot, htop⟩, ⟨hExpEq, hDualEq⟩, Λ, μ, hd, hΛ_pos, hD_eq⟩

end Papers.arxiv_2305_01053
