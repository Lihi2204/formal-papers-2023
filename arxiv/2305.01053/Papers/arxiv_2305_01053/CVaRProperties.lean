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
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Value-at-Risk Properties and Primal Reformulation Equivalence

Analytical properties of Conditional Value-at-Risk (`cvar`), its reflected reward counterpart
(`rewardCVaR`), and the equivalence of the risk-aware primal program and its auxiliary-$t$
reformulation in Section II, Equations (3)–(7), of Gokberk Yaylali and
Dionysios S. Kalogerias, *"Robust and Reliable Stochastic Resource Allocation via Tail
Waterfilling"* (`arXiv:2305.01053v1`). Proved from standard Lean axioms.

## Main declarations

- `integral_le_cvar`, `cvar_one_eq_integral`, `antitoneOn_cvar`: Expectation lower bound,
  $\alpha = 1$ identity, and confidence-level antitonicity of `cvar`.
- `cvar_eq_rvExpectedShortfall`, `isLeast_range_cvarAuxObj`, `l1CVaR`,
  `isCoherentRiskMeasure_l1CVaR`, `isConvexRiskMeasure_l1CVaR`: Expected Shortfall bridge,
  Value-at-Risk attainment, and coherence/convexity on `Lp ℝ 1 ℙ`.
- `tendsto_cvar_nhdsWithin_zero_ereal`, `tendsto_cvar_nhdsWithin_zero`: Minimax $\alpha \downarrow
  0$ limit to the essential supremum.
- `rewardCVaR_eq_sSup_rewardCVaRAuxObj`, `hasSlaterCondition_iff_hasExpandedSlaterCondition`,
  `riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal`: Reflected supremum formula, Slater
  equivalence, and optimal-value equality of the two risk-aware primal formulations.

## Source correspondence

- Equation (3) (`main.tex:131-133`): `integrable_max_sub_zero`, `bddBelow_range_cvarAuxObj`,
  `cvar_le_cvarAuxObj`, `cvarAuxObj_eq_rockafellarUryasevObj`, `cvarAuxObj_rvValueAtRisk`,
  `isLeast_range_cvarAuxObj`, `cvar_eq_rvExpectedShortfall`.
- Equation (4) (`main.tex:135-142`): `integral_le_cvar`, `cvar_one_eq_integral`, `cvar_le_of_le`,
  `antitoneOn_cvar`, `tendsto_cvar_nhdsWithin_zero_ereal`, `tendsto_cvar_nhdsWithin_zero`.
- `\label{CV@R_sup}` (Equation 5, `main.tex:146-149`): `cvarAuxObj_neg`,
  `rewardCVaR_eq_sSup_rewardCVaRAuxObj`, `rewardCVaRAuxObj_le_rewardCVaR`,
  `rewardCVaR_le_integral`, `rewardCVaR_one_eq_integral`, `monotoneOn_rewardCVaR`,
  `exists_rewardCVaRAuxObj_eq_rewardCVaR`, `rewardCVaR_pos_of_ae_pos`.
- `\label{eq:primal_riskaware}` and `\label{eq:primal_riskaware_2}` (Equations 6–7 and Section II,
  `main.tex:88, 118-125, 152-170, 204`): `l1CVaR`, `isCoherentRiskMeasure_l1CVaR`,
  `isConvexRiskMeasure_l1CVaR`, `isRiskAwareFeasible_one_iff_isRiskNeutralFeasible`,
  `riskAwarePrimalOptVal_one_eq_riskNeutralPrimalOptVal`, `IsRiskAwareFeasible.convex_combo`,
  `IsExpandedRiskAwareFeasible.convex_combo`, `convex_setOf_isRiskAwareFeasible`,
  `convex_setOf_isRiskNeutralFeasible`, `convex_setOf_isExpandedRiskAwareFeasible`,
  `isRiskAwareFeasible_of_isExpandedRiskAwareFeasible`,
  `isRiskAwareFeasible_iff_exists_isExpandedRiskAwareFeasible`,
  `riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal_of_mem_Ioo`,
  `hasSlaterCondition_iff_hasExpandedSlaterCondition`,
  `riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal`.
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}

/-! ### Integrability, Expectation Lower Bound, Risk-Neutral Endpoint, and Antitonicity -/

/-- Excess-loss payoff $\omega \mapsto \max(z(\omega) - t, 0)$ is integrable for integrable $z$. -/
theorem integrable_max_sub_zero [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    (t : ℝ) : Integrable (fun ω ↦ max (z ω - t) 0) ℙ := by
  have hsub : Integrable (fun ω ↦ z ω - t) ℙ := hz.sub (integrable_const t)
  refine Integrable.mono' hsub.norm (hsub.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- Expectation lower bound $\mathbb{E}[z] \le \mathrm{cvarAuxObj}(z, t)$ for
$\alpha \in (0, 1]$. -/
theorem integral_le_cvarAuxObj [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (t : ℝ) : (∫ ω, z ω ∂ℙ) ≤ cvarAuxObj ℙ α z t := by
  rw [cvarAuxObj_apply]
  have hscale : (∫ ω, max (z ω - t) 0 ∂ℙ) ≤ (1 / α) * ∫ ω, max (z ω - t) 0 ∂ℙ :=
    le_mul_of_one_le_left (integral_nonneg fun _ ↦ le_max_right _ _) ((one_le_div hα.1).mpr hα.2)
  have hsub : (∫ ω, z ω ∂ℙ) - t = ∫ ω, (z ω - t) ∂ℙ := by
    rw [integral_sub hz (integrable_const t)]; simp
  linarith [hsub.trans_le (integral_mono (hz.sub (integrable_const t))
    (integrable_max_sub_zero hz t) fun _ ↦ le_max_left _ _)]

/-- The range of `cvarAuxObj ℙ α z` is bounded below for integrable $z$ and $\alpha \in (0, 1]$. -/
theorem bddBelow_range_cvarAuxObj [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : BddBelow (Set.range (cvarAuxObj ℙ α z)) := by
  refine ⟨∫ ω, z ω ∂ℙ, ?_⟩; rintro _ ⟨t, rfl⟩; exact integral_le_cvarAuxObj hz hα t

/-- Pointwise upper bound `cvar ℙ α z ≤ cvarAuxObj ℙ α z t` for $\alpha \in (0, 1]$. -/
theorem cvar_le_cvarAuxObj [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (t : ℝ) : cvar ℙ α z ≤ cvarAuxObj ℙ α z t := by
  rw [cvar_def]; exact csInf_le (bddBelow_range_cvarAuxObj hz hα) ⟨t, rfl⟩

/-- Expectation lower bound $\mathbb{E}[z] \le \mathrm{CV@R}^\alpha[z]$ for $\alpha \in (0, 1]$. -/
theorem integral_le_cvar [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : (∫ ω, z ω ∂ℙ) ≤ cvar ℙ α z := by
  rw [cvar_def]; refine le_csInf (Set.range_nonempty (cvarAuxObj ℙ α z)) ?_
  rintro _ ⟨t, rfl⟩; exact integral_le_cvarAuxObj hz hα t

private lemma cvarAuxObj_one_eq_integral_max [IsProbabilityMeasure ℙ] {z : Ω → ℝ}
    (hz : Integrable z ℙ) (t : ℝ) : cvarAuxObj ℙ 1 z t = ∫ ω, max (z ω) t ∂ℙ := by
  have hpt : (fun ω ↦ max (z ω) t) = fun ω ↦ t + max (z ω - t) 0 := by
    ext ω; rcases le_total t (z ω) with hle | hle
    · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
  rw [cvarAuxObj_apply, div_one, one_mul, hpt,
    integral_add (integrable_const t) (integrable_max_sub_zero hz t)]; simp

/-- At unit confidence level $\alpha = 1$, Conditional Value-at-Risk equals $\mathbb{E}[z]$. -/
theorem cvar_one_eq_integral [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ) :
    cvar ℙ 1 z = ∫ ω, z ω ∂ℙ := by
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine le_antisymm ?_ (integral_le_cvar hz h1)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ cvarAuxObj ℙ 1 z (-(n : ℝ)))
      Filter.atTop (nhds (∫ ω, z ω ∂ℙ)) := by
    simp_rw [cvarAuxObj_one_eq_integral_max hz]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖z ω‖)
      (fun _ ↦ (hz.aemeasurable.max aemeasurable_const).aestronglyMeasurable) hz.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (-(n : ℝ)) (z ω) with hle | hle
      · rw [max_eq_left hle]
      · have hn : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
        rw [max_eq_right hle, abs_of_nonpos hn, abs_of_nonpos (hle.trans hn)]; linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge (-z ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      exact (max_eq_left (by linarith [Nat.cast_le (α := ℝ).mpr hn])).symm
  exact ge_of_tendsto' hlim fun n ↦ cvar_le_cvarAuxObj hz h1 (-(n : ℝ))

/-- Conditional Value-at-Risk decreases monotonically with confidence level $\alpha \in (0, 1]$. -/
theorem cvar_le_of_le [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) :
    cvar ℙ α₂ z ≤ cvar ℙ α₁ z := by
  rw [cvar_def ℙ α₁ z]; refine le_csInf (Set.range_nonempty (cvarAuxObj ℙ α₁ z)) ?_
  rintro _ ⟨t, rfl⟩; refine (cvar_le_cvarAuxObj hz ⟨hα₁.trans_le hle, hα₂⟩ t).trans ?_
  rw [cvarAuxObj_apply, cvarAuxObj_apply]
  linarith [mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hα₁ hle)
    (integral_nonneg (μ := ℙ) fun ω ↦ le_max_right (z ω - t) 0)]

/-- Antitonicity of $\alpha \mapsto \mathrm{CV@R}^\alpha[z]$ on $(0, 1]$. -/
theorem antitoneOn_cvar [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ) :
    AntitoneOn (fun α ↦ cvar ℙ α z) (Set.Ioc 0 1) :=
  fun _ hα₁ _ hα₂ hle ↦ cvar_le_of_le hz hα₁.1 hle hα₂.2

/-! ### Canonical Risk-Measure Bridge, Value-at-Risk Attainment, and Coherence -/

/-- Pushforward compatibility of `cvarAuxObj ℙ α z` with `rockafellarUryasevObj` at $1 - \alpha$. -/
theorem cvarAuxObj_eq_rockafellarUryasevObj {z : Ω → ℝ} (hz : Integrable z ℙ) (α t : ℝ) :
    cvarAuxObj ℙ α z t = ProbabilityTheory.rockafellarUryasevObj (ℙ.map z) (1 - α) t := by
  rw [cvarAuxObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply,
    integral_map hz.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    sub_sub_cancel, one_div]

/-- Attainment of Expected Shortfall at `rvValueAtRisk ℙ (1 - α) z` for $\alpha \in (0, 1)$. -/
theorem cvarAuxObj_rvValueAtRisk [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    cvarAuxObj ℙ α z (ProbabilityTheory.rvValueAtRisk ℙ (1 - α) z) =
      ProbabilityTheory.rvExpectedShortfall ℙ (1 - α) z := by
  let _ : IsProbabilityMeasure (ℙ.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr ‹_›
  rw [cvarAuxObj_eq_rockafellarUryasevObj hz, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.rockafellarUryasevObj_valueAtRisk
    ((integrable_map_measure aestronglyMeasurable_id hz.aemeasurable).mpr hz)
    ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- Least-element characterization of `rvExpectedShortfall ℙ (1 - α) z` for $\alpha \in (0, 1)$. -/
theorem isLeast_range_cvarAuxObj [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsLeast (Set.range (cvarAuxObj ℙ α z)) (ProbabilityTheory.rvExpectedShortfall ℙ (1 - α) z) := by
  let _ : IsProbabilityMeasure (ℙ.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr ‹_›
  rw [funext (cvarAuxObj_eq_rockafellarUryasevObj hz α),
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.isLeast_range_rockafellarUryasevObj
    ((integrable_map_measure aestronglyMeasurable_id hz.aemeasurable).mpr hz)
    ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- Identification of `cvar ℙ α z` with `rvExpectedShortfall ℙ (1 - α) z` on $(0, 1]$. -/
theorem cvar_eq_rvExpectedShortfall [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    cvar ℙ α z = ProbabilityTheory.rvExpectedShortfall ℙ (1 - α) z := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · rw [cvar_def, (isLeast_range_cvarAuxObj hz ⟨hα.1, hlt⟩).csInf_eq]
  · let _ : IsProbabilityMeasure (ℙ.map z) :=
      (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr ‹_›
    rw [cvar_one_eq_integral hz, sub_self, ProbabilityTheory.rvExpectedShortfall_apply,
      ProbabilityTheory.expectedShortfall_zero]
    exact (integral_map hz.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id).symm

/-- Invariance of `cvar` under $\mathbb{P}$-almost-everywhere equality. -/
theorem cvar_congr_ae {α : ℝ} {z₁ z₂ : Ω → ℝ} (h : z₁ =ᵐ[ℙ] z₂) :
    cvar ℙ α z₁ = cvar ℙ α z₂ := by
  have hfun : cvarAuxObj ℙ α z₁ = cvarAuxObj ℙ α z₂ := by
    ext t; rw [cvarAuxObj_apply, cvarAuxObj_apply]; congr 2
    exact integral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])
  rw [cvar_def, cvar_def, hfun]

/-- Almost-everywhere monotonicity of `cvar` for integrable costs and $\alpha \in (0, 1]$. -/
theorem cvar_mono_ae [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {z₁ z₂ : Ω → ℝ} (hz₁ : Integrable z₁ ℙ) (hz₂ : Integrable z₂ ℙ) (hle : z₁ ≤ᵐ[ℙ] z₂) :
    cvar ℙ α z₁ ≤ cvar ℙ α z₂ := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · rw [cvar_eq_rvExpectedShortfall hz₁ hα, cvar_eq_rvExpectedShortfall hz₂ hα]
    exact ProbabilityTheory.rvExpectedShortfall_mono_ae
      ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩ hz₁ hz₂ hle
  · rw [cvar_one_eq_integral hz₁, cvar_one_eq_integral hz₂]; exact integral_mono_ae hz₁ hz₂ hle

/-- Cash-translation equivariance of `cvar` for $\alpha \in (0, 1]$. -/
theorem cvar_add_const [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {z : Ω → ℝ} (hz : Integrable z ℙ) (c : ℝ) :
    cvar ℙ α (fun ω ↦ z ω + c) = cvar ℙ α z + c := by
  have hzc : Integrable (fun ω ↦ z ω + c) ℙ := hz.add (integrable_const c)
  rcases hα.2.lt_or_eq with hlt | rfl
  · rw [cvar_eq_rvExpectedShortfall hzc hα, cvar_eq_rvExpectedShortfall hz hα]
    exact ProbabilityTheory.rvExpectedShortfall_add_const
      ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩ hz c
  · rw [cvar_one_eq_integral hzc, cvar_one_eq_integral hz, integral_add hz (integrable_const c)]
    simp

/-- Conditional Value-at-Risk of a constant $c \in \mathbb{R}$ equals $c$ for
$\alpha \in (0, 1]$. -/
theorem cvar_const [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (c : ℝ) :
    cvar ℙ α (fun _ ↦ c) = c := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · rw [cvar_eq_rvExpectedShortfall (integrable_const c) hα]
    exact ProbabilityTheory.rvExpectedShortfall_const ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩ c
  · rw [cvar_one_eq_integral (integrable_const c)]; simp

/-- Positive homogeneity of `cvar` for nonnegative scalars $c \ge 0$ and $\alpha \in (0, 1]$. -/
theorem cvar_smul_of_nonneg [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {z : Ω → ℝ} (hz : Integrable z ℙ) {c : ℝ} (hc : 0 ≤ c) :
    cvar ℙ α (c • z) = c * cvar ℙ α z := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · rw [cvar_eq_rvExpectedShortfall (hz.smul c) hα, cvar_eq_rvExpectedShortfall hz hα]
    exact ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg
      ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩ hz hc
  · rw [cvar_one_eq_integral (hz.smul c), cvar_one_eq_integral hz]; exact integral_const_mul c z

/-- Subadditivity of `cvar` on integrable random costs for $\alpha \in (0, 1]$. -/
theorem cvar_add_le [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {z₁ z₂ : Ω → ℝ} (hz₁ : Integrable z₁ ℙ) (hz₂ : Integrable z₂ ℙ) :
    cvar ℙ α (z₁ + z₂) ≤ cvar ℙ α z₁ + cvar ℙ α z₂ := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · rw [cvar_eq_rvExpectedShortfall (hz₁.add hz₂) hα, cvar_eq_rvExpectedShortfall hz₁ hα,
      cvar_eq_rvExpectedShortfall hz₂ hα]
    exact ProbabilityTheory.rvExpectedShortfall_add_le
      ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩ hz₁ hz₂
  · rw [cvar_one_eq_integral (hz₁.add hz₂), cvar_one_eq_integral hz₁, cvar_one_eq_integral hz₂]
    exact (integral_add hz₁ hz₂).le

/-- Conditional Value-at-Risk lifted to the Banach lattice `Lp ℝ 1 ℙ`. -/
noncomputable def l1CVaR (ℙ : Measure Ω) (α : ℝ) (f : Lp ℝ 1 ℙ) : ℝ := cvar ℙ α f
theorem l1CVaR_def (ℙ : Measure Ω) (α : ℝ) : l1CVaR ℙ α = fun f : Lp ℝ 1 ℙ ↦ cvar ℙ α f := by rfl
@[simp, grind =]
theorem l1CVaR_apply (ℙ : Measure Ω) (α : ℝ) (f : Lp ℝ 1 ℙ) : l1CVaR ℙ α f = cvar ℙ α f := by rfl

/-- Coherence of `l1CVaR ℙ α` on `Lp ℝ 1 ℙ` for every $\alpha \in (0, 1]$. -/
theorem isCoherentRiskMeasure_l1CVaR [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (Lp.const 1 ℙ (1 : ℝ)) (l1CVaR ℙ α) := by
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ cvar_mono_ae hα (L1.integrable_coeFn f) (L1.integrable_coeFn g)
    ((Lp.coeFn_le f g).mpr hfg), fun f c ↦ ?_⟩,
    fun c hc f ↦ (cvar_congr_ae (Lp.coeFn_smul c f)).trans
      (cvar_smul_of_nonneg hα (L1.integrable_coeFn f) hc),
    fun f g ↦ (cvar_congr_ae (Lp.coeFn_add f g)).trans_le
      (cvar_add_le hα (L1.integrable_coeFn f) (L1.integrable_coeFn g))⟩
  have hae : ((f + c • Lp.const 1 ℙ (1 : ℝ) : Lp ℝ 1 ℙ) : Ω → ℝ) =ᵐ[ℙ] fun ω ↦ f ω + c := by
    filter_upwards [Lp.coeFn_add f (c • Lp.const 1 ℙ (1 : ℝ)),
      Lp.coeFn_smul c (Lp.const 1 ℙ (1 : ℝ)), Lp.coeFn_const 1 ℙ (1 : ℝ)] with ω ha hs hc
    simp only [ha, Pi.add_apply, hs, Pi.smul_apply, hc, Function.const_apply, smul_eq_mul, mul_one]
  exact (cvar_congr_ae hae).trans (cvar_add_const hα (L1.integrable_coeFn f) c)

/-- Convexity of `l1CVaR ℙ α` on `Lp ℝ 1 ℙ` for every $\alpha \in (0, 1]$. -/
theorem isConvexRiskMeasure_l1CVaR [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    ProbabilityTheory.IsConvexRiskMeasure (Lp.const 1 ℙ (1 : ℝ)) (l1CVaR ℙ α) :=
  (isCoherentRiskMeasure_l1CVaR hα).isConvexRiskMeasure

/-! ### Minimax Right-Limit as $\alpha \downarrow 0$ -/

private lemma exists_pos_forall_le_cvar_of_lt_essSup [IsProbabilityMeasure ℙ] {z : Ω → ℝ}
    (hz : Integrable z ℙ) {c₁ : ℝ} (hc₁ : (c₁ : EReal) < essSup (fun ω ↦ (z ω : EReal)) ℙ) :
    ∃ δ > 0, ∀ α ∈ Set.Ioc 0 δ, c₁ ≤ cvar ℙ α z := by
  set z₀ := hz.aemeasurable.mk z
  have hz_ae : z =ᵐ[ℙ] z₀ := hz.aemeasurable.ae_eq_mk
  set S : Set Ω := {ω | c₁ < z₀ ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hz.aemeasurable.measurable_mk
  have hPS : ℙ S ≠ 0 := fun hzero ↦ hc₁.not_ge <| essSup_le_of_ae_le (c₁ : EReal) <| by
    have hae₀ : ∀ᵐ ω ∂ℙ, z₀ ω ≤ c₁ := by rw [ae_iff]; simpa [S, not_le] using hzero
    filter_upwards [hz_ae, hae₀] with ω hω hle; exact EReal.coe_le_coe_iff.mpr (hω.trans_le hle)
  refine ⟨min (ℙ.real S) 1, lt_min (ENNReal.toReal_pos hPS (measure_ne_top ℙ S)) zero_lt_one,
    fun α hα ↦ ?_⟩
  rw [cvar_def]; refine le_csInf (Set.range_nonempty (cvarAuxObj ℙ α z)) ?_
  rintro _ ⟨t, rfl⟩; rw [cvarAuxObj_apply]
  rcases le_or_gt c₁ t with hct | htc
  · linarith [mul_nonneg (div_nonneg zero_le_one hα.1.le)
      (integral_nonneg (μ := ℙ) fun ω ↦ le_max_right (z ω - t) 0)]
  · have hind_le : S.indicator (fun _ ↦ c₁ - t) ≤ᵐ[ℙ] fun ω ↦ max (z ω - t) 0 :=
      hz_ae.mono fun ω hω ↦ by
        dsimp only; by_cases hm : ω ∈ S
        · rw [Set.indicator_of_mem hm, hω]; exact (sub_lt_sub_right hm t).le.trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hm]; exact le_max_right _ _
    have heq : ∫ ω, S.indicator (fun _ ↦ c₁ - t) ω ∂ℙ = ℙ.real S * (c₁ - t) := by
      rw [integral_indicator_const (c₁ - t) hS_meas, smul_eq_mul]
    have hint := heq ▸ integral_mono_ae ((integrable_const (c₁ - t)).indicator hS_meas)
      (integrable_max_sub_zero hz t) hind_le
    have hdiv : 1 ≤ (1 / α) * ℙ.real S := by
      rw [one_div_mul_eq_div]; exact (one_le_div hα.1).mpr (hα.2.trans (min_le_left _ _))
    have h₁ := mul_le_mul_of_nonneg_right hdiv (sub_pos.mpr htc).le
    have h₂ := mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one hα.1.le)
    linarith [mul_assoc (1 / α) (ℙ.real S) (c₁ - t)]

private lemma cvar_le_of_ae_le [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {m : ℝ} (hm : ∀ᵐ ω ∂ℙ, z ω ≤ m) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : cvar ℙ α z ≤ m := by
  refine (cvar_le_cvarAuxObj hz hα m).trans ?_
  have h0 : ∫ ω, max (z ω - m) 0 ∂ℙ = 0 :=
    integral_eq_zero_of_ae (hm.mono fun _ hω ↦ max_eq_right (sub_nonpos.mpr hω))
  rw [cvarAuxObj_apply, h0, mul_zero, add_zero]

/-- Extended-real minimax limit $\lim_{\alpha \downarrow 0} \mathrm{CV@R}^\alpha[z] =
\mathrm{ess\,sup}\,z$ for every integrable $z$. -/
theorem tendsto_cvar_nhdsWithin_zero_ereal [IsProbabilityMeasure ℙ] {z : Ω → ℝ}
    (hz : Integrable z ℙ) :
    Filter.Tendsto (fun α ↦ (cvar ℙ α z : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (essSup (fun ω ↦ (z ω : EReal)) ℙ)) := by
  set M := essSup (fun ω ↦ (z ω : EReal)) ℙ
  have hae_M : ∀ᵐ ω ∂ℙ, (z ω : EReal) ≤ M := ae_le_essSup
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ (ae_neBot.mpr (IsProbabilityMeasure.ne_zero ℙ)).ne <|
    Filter.eventually_false_iff_eq_bot.mp <|
      (hbot ▸ hae_M).mono fun ω hω ↦ not_le_of_gt (EReal.bot_lt_coe (z ω)) hω
  rw [tendsto_order]; refine ⟨fun a' ha' ↦ ?_, fun a' ha' ↦ ?_⟩
  · cases a' with
    | bot => exact Filter.Eventually.of_forall fun α ↦ EReal.bot_lt_coe (cvar ℙ α z)
    | top => exact absurd ha' (not_lt_of_ge le_top)
    | coe c =>
      have hc₁_ex : ∃ c₁ : ℝ, c < c₁ ∧ (c₁ : EReal) < M := by
        cases hM : M with
        | bot => exact absurd hM hM_ne_bot
        | top => exact ⟨c + 1, lt_add_one c, EReal.coe_lt_top (c + 1)⟩
        | coe m =>
          have hcm : c < m := EReal.coe_lt_coe_iff.mp (hM ▸ ha')
          exact ⟨(c + m) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨c₁, hcc₁, hc₁M⟩ := hc₁_ex
      obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_cvar_of_lt_essSup hz hc₁M
      filter_upwards [Ioo_mem_nhdsGT hδ] with α hα
      exact EReal.coe_lt_coe_iff.mpr (hcc₁.trans_le (hle α ⟨hα.1, hα.2.le⟩))
  · cases hM : M with
    | bot => exact absurd hM hM_ne_bot
    | top => exact absurd (hM ▸ ha') (not_lt_of_ge le_top)
    | coe m =>
      rw [hM] at hae_M ha'
      have hae_r : ∀ᵐ ω ∂ℙ, z ω ≤ m := hae_M.mono fun _ hω ↦ EReal.coe_le_coe_iff.mp hω
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      exact (EReal.coe_le_coe_iff.mpr (cvar_le_of_ae_le hz hae_r ⟨hα.1, hα.2.le⟩)).trans_lt ha'

/-- Real-valued minimax limit $\lim_{\alpha \downarrow 0} \mathrm{CV@R}^\alpha[z] =
\mathrm{ess\,sup}\,z$ when $z$ is essentially bounded above. -/
theorem tendsto_cvar_nhdsWithin_zero [IsProbabilityMeasure ℙ] {z : Ω → ℝ}
    (hz : Integrable z ℙ) (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂ℙ, z ω ≤ C) :
    Filter.Tendsto (fun α ↦ cvar ℙ α z) (nhdsWithin 0 (Set.Ioi 0)) (nhds (essSup z ℙ)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (ae ℙ) z :=
    ⟨∫ ω, z ω ∂ℙ, fun a ha ↦ (integral_mono_ae hz (integrable_const a) ha).trans_eq (by simp)⟩
  have hae_le : ∀ᵐ ω ∂ℙ, z ω ≤ essSup z ℙ := ae_le_essSup ⟨C, hC⟩
  have hae_ereal : ∀ᵐ ω ∂ℙ, (z ω : EReal) ≤ essSup (fun ω ↦ (z ω : EReal)) ℙ := ae_le_essSup
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hc_e : (c : EReal) < essSup (fun ω ↦ (z ω : EReal)) ℙ := by
      by_contra hnot; push Not at hnot
      exact hc.not_ge (essSup_le_of_ae_le c
        (hae_ereal.mono fun _ hω ↦ EReal.coe_le_coe_iff.mp (hω.trans hnot)) hcobdd)
    filter_upwards [(tendsto_order.mp (tendsto_cvar_nhdsWithin_zero_ereal hz)).1 _ hc_e] with α hα
    exact EReal.coe_lt_coe_iff.mp hα
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    exact (cvar_le_of_ae_le hz hae_le ⟨hα.1, hα.2.le⟩).trans_lt hc

/-! ### Reflected Reward CVaR, Risk-Neutral Specialization, and Convexity Preservation -/

/-- Reflection identity relating `cvarAuxObj` of $-z$ at $-t$ to negated `rewardCVaRAuxObj`. -/
theorem cvarAuxObj_neg (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    cvarAuxObj ℙ α (-z) (-t) = -rewardCVaRAuxObj ℙ α z t := by
  rw [cvarAuxObj_apply, rewardCVaRAuxObj_apply]
  have hpt : (fun ω ↦ max ((-z) ω - -t) 0) = fun ω ↦ max (t - z ω) 0 := by
    ext ω; simp only [Pi.neg_apply]; congr 1; ring
  rw [hpt]; ring

/-- Supremum variational representation of reflected reward Conditional Value-at-Risk. -/
theorem rewardCVaR_eq_sSup_rewardCVaRAuxObj (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    rewardCVaR ℙ α z = sSup (Set.range (rewardCVaRAuxObj ℙ α z)) := by
  rw [rewardCVaR_def, cvar_def, ← Real.sSup_neg]; congr 1; ext y
  simp only [Set.mem_neg, Set.mem_range]; constructor
  · rintro ⟨s, hs⟩; refine ⟨-s, ?_⟩
    have h := cvarAuxObj_neg ℙ α z (-s); rw [neg_neg] at h; linarith
  · rintro ⟨t, rfl⟩; exact ⟨-t, cvarAuxObj_neg ℙ α z t⟩

/-- Pointwise expectation upper bound `rewardCVaRAuxObj ℙ α z t ≤ ∫ ω, z ω ∂ℙ` on $(0, 1]$. -/
theorem rewardCVaRAuxObj_le_integral [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (t : ℝ) : rewardCVaRAuxObj ℙ α z t ≤ ∫ ω, z ω ∂ℙ := by
  have h := integral_le_cvarAuxObj hz.neg hα (-t)
  simp only [cvarAuxObj_neg, Pi.neg_apply, integral_neg] at h; linarith

/-- The range of `rewardCVaRAuxObj ℙ α z` is bounded above for integrable $z$ on $(0, 1]$. -/
theorem bddAbove_range_rewardCVaRAuxObj [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : BddAbove (Set.range (rewardCVaRAuxObj ℙ α z)) := by
  refine ⟨∫ ω, z ω ∂ℙ, ?_⟩; rintro _ ⟨t, rfl⟩; exact rewardCVaRAuxObj_le_integral hz hα t

/-- Pointwise bound `rewardCVaRAuxObj ℙ α z t ≤ rewardCVaR ℙ α z` for $\alpha \in (0, 1]$. -/
theorem rewardCVaRAuxObj_le_rewardCVaR [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (t : ℝ) : rewardCVaRAuxObj ℙ α z t ≤ rewardCVaR ℙ α z := by
  rw [rewardCVaR_eq_sSup_rewardCVaRAuxObj]
  exact le_csSup (bddAbove_range_rewardCVaRAuxObj hz hα) ⟨t, rfl⟩

/-- Expectation upper bound $-\mathrm{CV@R}^\alpha[-z] \le \mathbb{E}[z]$ for
$\alpha \in (0, 1]$. -/
theorem rewardCVaR_le_integral [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : rewardCVaR ℙ α z ≤ ∫ ω, z ω ∂ℙ := by
  have h := integral_le_cvar hz.neg hα
  simp only [Pi.neg_apply, integral_neg] at h; rw [rewardCVaR_def]; linarith

/-- At unit confidence level $\alpha = 1$, reflected reward CVaR equals $\mathbb{E}[z]$. -/
theorem rewardCVaR_one_eq_integral [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ) :
    rewardCVaR ℙ 1 z = ∫ ω, z ω ∂ℙ := by
  rw [rewardCVaR_def, cvar_one_eq_integral hz.neg]; simp [integral_neg]

/-- Monotonicity of $\alpha \mapsto -\mathrm{CV@R}^\alpha[-z]$ on $(0, 1]$. -/
theorem monotoneOn_rewardCVaR [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ) :
    MonotoneOn (fun α ↦ rewardCVaR ℙ α z) (Set.Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle; dsimp only; rw [rewardCVaR_def, rewardCVaR_def]
  exact neg_le_neg (cvar_le_of_le hz.neg hα₁.1 hle hα₂.2)

/-- Attainment of `rewardCVaR ℙ α z` by a real threshold $t \in \mathbb{R}$ on $(0, 1)$. -/
theorem exists_rewardCVaRAuxObj_eq_rewardCVaR [IsProbabilityMeasure ℙ] {z : Ω → ℝ}
    (hz : Integrable z ℙ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ t : ℝ, rewardCVaRAuxObj ℙ α z t = rewardCVaR ℙ α z := by
  refine ⟨-ProbabilityTheory.rvValueAtRisk ℙ (1 - α) (-z), ?_⟩
  have h := (cvarAuxObj_rvValueAtRisk hz.neg hα).trans
    (cvar_eq_rvExpectedShortfall hz.neg ⟨hα.1, hα.2.le⟩).symm
  have hneg := cvarAuxObj_neg ℙ α z (-ProbabilityTheory.rvValueAtRisk ℙ (1 - α) (-z))
  rw [neg_neg] at hneg; rw [rewardCVaR_def]; linarith

/-- Almost-everywhere monotonicity of `rewardCVaR` for integrable rewards and
$\alpha \in (0, 1]$. -/
theorem rewardCVaR_mono_ae [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {z₁ z₂ : Ω → ℝ} (hz₁ : Integrable z₁ ℙ) (hz₂ : Integrable z₂ ℙ) (hle : z₁ ≤ᵐ[ℙ] z₂) :
    rewardCVaR ℙ α z₁ ≤ rewardCVaR ℙ α z₂ := by
  rw [rewardCVaR_def, rewardCVaR_def]
  exact neg_le_neg (cvar_mono_ae hα hz₂.neg hz₁.neg (hle.mono fun _ hω ↦ neg_le_neg hω))

/-- Strict positivity $-\mathrm{CV@R}^\alpha[-z] > 0$ for any integrable random reward $z$ that is
$\mathbb{P}$-almost-everywhere strictly positive and any confidence level $\alpha \in (0, 1]$. -/
theorem rewardCVaR_pos_of_ae_pos [IsProbabilityMeasure ℙ] {z : Ω → ℝ} (hz : Integrable z ℙ)
    (hpos : ∀ᵐ ω ∂ℙ, 0 < z ω) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : 0 < rewardCVaR ℙ α z := by
  let g : ℕ → Ω → ℝ := fun k ω ↦ ((k : ℝ) + 1) * max (1 / ((k : ℝ) + 1) - z ω) 0
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ∫ ω, g k ω ∂ℙ) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂ℙ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (aemeasurable_const.mul
        ((aemeasurable_const.sub hz.aemeasurable).max aemeasurable_const)).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ hpos.mono fun ω hω ↦ ?_) (hpos.mono fun ω hω ↦ ?_)
    · have hk1 : 0 < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk1.le (le_max_right _ _))]
      exact (mul_le_mul_of_nonneg_left (max_le (by linarith) (by positivity)) hk1.le).trans_eq
        (mul_one_div_cancel hk1.ne')
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / z ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hNk : 1 / z ω < (k : ℝ) + 1 := hN.trans (by linarith [Nat.cast_le (α := ℝ).mpr hk])
      have hlt : 1 / ((k : ℝ) + 1) < z ω :=
        (div_lt_iff₀ hk1).mpr ((div_lt_iff₀ hω).mp hNk |>.trans_eq (mul_comm _ _))
      dsimp [g]; rw [max_eq_right (by linarith), mul_zero]
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (half_pos hα.1))).exists
  set tk : ℝ := 1 / ((k : ℝ) + 1)
  have htk : 0 < tk := by dsimp [tk]; positivity
  have hint_eq : ∫ ω, g k ω ∂ℙ = ((k : ℝ) + 1) * ∫ ω, max (tk - z ω) 0 ∂ℙ :=
    integral_const_mul ((k : ℝ) + 1) _
  have hshort_lt : ∫ ω, max (tk - z ω) 0 ∂ℙ < tk * (α / 2) := by
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    rw [show tk * (α / 2) = (α / 2) / ((k : ℝ) + 1) by dsimp [tk]; ring, lt_div_iff₀ hk1]
    linarith [hint_eq]
  have hmul := mul_lt_mul_of_pos_left hshort_lt (one_div_pos.mpr hα.1)
  have hsimp : (1 / α) * (tk * (α / 2)) = tk / 2 := by field_simp [hα.1.ne']
  refine lt_of_lt_of_le ?_ (rewardCVaRAuxObj_le_rewardCVaR hz hα tk)
  rw [rewardCVaRAuxObj_apply]; linarith

/-- Superlinear conic concavity of `rewardCVaR` for nonnegative scalars and $\alpha \in (0, 1]$. -/
theorem rewardCVaR_combo_ge [IsProbabilityMeasure ℙ] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {z₁ z₂ : Ω → ℝ} (hz₁ : Integrable z₁ ℙ) (hz₂ : Integrable z₂ ℙ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * rewardCVaR ℙ α z₁ + b * rewardCVaR ℙ α z₂ ≤ rewardCVaR ℙ α (a • z₁ + b • z₂) := by
  have hneg_eq : -(a • z₁ + b • z₂) = a • (-z₁) + b • (-z₂) := by
    ext ω; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [rewardCVaR_def, rewardCVaR_def, rewardCVaR_def, hneg_eq]
  have hsub := cvar_add_le hα (hz₁.neg.smul a) (hz₂.neg.smul b)
  rw [cvar_smul_of_nonneg hα hz₁.neg ha, cvar_smul_of_nonneg hα hz₂.neg hb] at hsub; linarith

section AllocationEquivalence

variable {n : ℕ} {h : Ω → Fin n → ℝ} {σSq α : Fin n → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}

/-- At $\boldsymbol{\alpha} = \boldsymbol{1}$, risk-aware feasibility equals ergodic feasibility. -/
theorem isRiskAwareFeasible_one_iff_isRiskNeutralFeasible [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hh_nn : ∀ ω i, 0 ≤ h ω i) (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    (X : Set (Fin n → ℝ)) (P₀ : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) :
    IsRiskAwareFeasible ℙ h σSq 1 X P₀ x p ↔ IsRiskNeutralFeasible ℙ h σSq X P₀ x p := by
  rw [isRiskAwareFeasible_iff, isRiskNeutralFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ and_congr_left fun _ ↦
    forall_congr' fun i ↦ ?_
  rw [Pi.one_apply, rewardCVaR_one_eq_integral
    (integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp)]

/-- At $\boldsymbol{\alpha} = \boldsymbol{1}$, the risk-aware and risk-neutral optimal values
agree. -/
theorem riskAwarePrimalOptVal_one_eq_riskNeutralPrimalOptVal [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hh_nn : ∀ ω i, 0 ≤ h ω i) (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    riskAwarePrimalOptVal ℙ h σSq 1 f₀ X P₀ = riskNeutralPrimalOptVal ℙ h σSq f₀ X P₀ := by
  rw [riskAwarePrimalOptVal_def, riskNeutralPrimalOptVal_def]; congr 1; ext v
  simp only [isRiskAwareFeasible_one_iff_isRiskNeutralFeasible hσ hh_nn hh_int]

private lemma meanPowerL1Norm_combo {p₁ p₂ : (Fin n → ℝ) → Fin n → ℝ}
    (hp₁ : IsAdmissiblePolicy ℙ h p₁) (hp₂ : IsAdmissiblePolicy ℙ h p₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    meanPowerL1Norm ℙ h (a • p₁ + b • p₂) =
      a * meanPowerL1Norm ℙ h p₁ + b * meanPowerL1Norm ℙ h p₂ := by
  have hp_ab := hp₁.combo hp₂ ha hb
  rcases isAdmissiblePolicy_iff.mp hp₁ with ⟨hp₁_nn, hp₁_int⟩
  rcases isAdmissiblePolicy_iff.mp hp₂ with ⟨hp₂_nn, hp₂_int⟩
  rw [meanPowerL1Norm_eq_sum ℙ h (isAdmissiblePolicy_iff.mp hp_ab).1,
    meanPowerL1Norm_eq_sum ℙ h hp₁_nn, meanPowerL1Norm_eq_sum ℙ h hp₂_nn,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((hp₁_int i).const_mul a) ((hp₂_int i).const_mul b),
    integral_const_mul, integral_const_mul]

private lemma channelRate_combo_ge {hv : Fin n → ℝ} {p₁ p₂ : (Fin n → ℝ) → Fin n → ℝ} {i : Fin n}
    (hσ : 0 < σSq i) (hh : 0 ≤ hv i) (hp₁ : 0 ≤ p₁ hv i) (hp₂ : 0 ≤ p₂ hv i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * channelRate (σSq i) (p₁ hv i) (hv i) + b * channelRate (σSq i) (p₂ hv i) (hv i) ≤
      channelRate (σSq i) ((a • p₁ + b • p₂) hv i) (hv i) := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (concaveOn_channelRate hσ hh).2 hp₁ hp₂ ha hb hab

/-- Convex combinations of risk-aware feasible pairs remain feasible when $\mathcal{X}$ is
convex. -/
theorem IsRiskAwareFeasible.convex_combo [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) (hX : Convex ℝ X)
    {x₁ x₂ : Fin n → ℝ} {p₁ p₂ : (Fin n → ℝ) → Fin n → ℝ}
    (hf₁ : IsRiskAwareFeasible ℙ h σSq α X P₀ x₁ p₁)
    (hf₂ : IsRiskAwareFeasible ℙ h σSq α X P₀ x₂ p₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsRiskAwareFeasible ℙ h σSq α X P₀ (a • x₁ + b • x₂) (a • p₁ + b • p₂) := by
  rcases isRiskAwareFeasible_iff.mp hf₁ with ⟨hx₁, hp₁, hr₁, hP₁⟩
  rcases isRiskAwareFeasible_iff.mp hf₂ with ⟨hx₂, hp₂, hr₂, hP₂⟩
  have hp_ab := hp₁.combo hp₂ ha hb
  rw [isRiskAwareFeasible_iff]; refine ⟨hX hx₁ hx₂ ha hb hab, hp_ab, fun i ↦ ?_, ?_⟩
  · have hint₁ := integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp₁
    have hint₂ := integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp₂
    have hint_ab := integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp_ab
    exact (add_le_add (mul_le_mul_of_nonneg_left (hr₁ i) ha)
      (mul_le_mul_of_nonneg_left (hr₂ i) hb)).trans
      ((rewardCVaR_combo_ge (hα i) hint₁ hint₂ ha hb).trans
        (rewardCVaR_mono_ae (hα i) ((hint₁.smul a).add (hint₂.smul b)) hint_ab
          (Filter.Eventually.of_forall fun ω ↦ channelRate_combo_ge (hσ i) (hh_nn ω i)
            ((isAdmissiblePolicy_iff.mp hp₁).1 (h ω) i)
            ((isAdmissiblePolicy_iff.mp hp₂).1 (h ω) i) ha hb hab)))
  · rw [meanPowerL1Norm_combo hp₁ hp₂ ha hb]
    linarith [mul_le_mul_of_nonneg_left hP₁ ha, mul_le_mul_of_nonneg_left hP₂ hb,
      show a * P₀ + b * P₀ = P₀ by rw [← add_mul, hab, one_mul]]

/-- Convexity of the feasible set of $(\boldsymbol{x}, \boldsymbol{p})$ for the risk-aware
program. -/
theorem convex_setOf_isRiskAwareFeasible [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) (hX : Convex ℝ X) :
    Convex ℝ {q : (Fin n → ℝ) × ((Fin n → ℝ) → Fin n → ℝ) |
      IsRiskAwareFeasible ℙ h σSq α X P₀ q.1 q.2} :=
  fun _ hq₁ _ hq₂ _ _ ha hb hab ↦ hq₁.convex_combo hσ hα hh_nn hh_int hX hq₂ ha hb hab

/-- Convexity of the feasible set of $(\boldsymbol{x}, \boldsymbol{p})$ for the risk-neutral
program. -/
theorem convex_setOf_isRiskNeutralFeasible [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) (hX : Convex ℝ X) :
    Convex ℝ {q : (Fin n → ℝ) × ((Fin n → ℝ) → Fin n → ℝ) |
      IsRiskNeutralFeasible ℙ h σSq X P₀ q.1 q.2} := by
  simp_rw [← isRiskAwareFeasible_one_iff_isRiskNeutralFeasible hσ hh_nn hh_int]
  exact convex_setOf_isRiskAwareFeasible hσ (fun _ ↦ ⟨zero_lt_one, le_rfl⟩) hh_nn hh_int hX

/-- Convex combinations of auxiliary-$t$ feasible triplets remain feasible when $\mathcal{X}$ is
convex. -/
theorem IsExpandedRiskAwareFeasible.convex_combo [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) (hX : Convex ℝ X)
    {x₁ x₂ t₁ t₂ : Fin n → ℝ} {p₁ p₂ : (Fin n → ℝ) → Fin n → ℝ}
    (hf₁ : IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x₁ p₁ t₁)
    (hf₂ : IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x₂ p₂ t₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsExpandedRiskAwareFeasible ℙ h σSq α X P₀
      (a • x₁ + b • x₂) (a • p₁ + b • p₂) (a • t₁ + b • t₂) := by
  rcases isExpandedRiskAwareFeasible_iff.mp hf₁ with ⟨hx₁, hp₁, hr₁, hP₁⟩
  rcases isExpandedRiskAwareFeasible_iff.mp hf₂ with ⟨hx₂, hp₂, hr₂, hP₂⟩
  have hp_ab := hp₁.combo hp₂ ha hb
  rw [isExpandedRiskAwareFeasible_iff]; refine ⟨hX hx₁ hx₂ ha hb hab, hp_ab, fun i ↦ ?_, ?_⟩
  · have hmeas := (hh_int i).aemeasurable
    have hsf₁ := integrable_rateShortfall (hσ i) hmeas (fun ω ↦ hh_nn ω i) hp₁ (t₁ i)
    have hsf₂ := integrable_rateShortfall (hσ i) hmeas (fun ω ↦ hh_nn ω i) hp₂ (t₂ i)
    have hsf_ab := integrable_rateShortfall (hσ i) hmeas (fun ω ↦ hh_nn ω i) hp_ab
      ((a • t₁ + b • t₂) i)
    have hshort : ∫ ω, max ((a • t₁ + b • t₂) i -
          channelRate (σSq i) ((a • p₁ + b • p₂) (h ω) i) (h ω i)) 0 ∂ℙ ≤
        a * (∫ ω, max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 ∂ℙ) +
          b * (∫ ω, max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 ∂ℙ) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hsf₁.const_mul a) (hsf₂.const_mul b)]
      refine integral_mono hsf_ab ((hsf₁.const_mul a).add (hsf₂.const_mul b)) fun ω ↦ ?_
      have hconc := channelRate_combo_ge (hσ i) (hh_nn ω i)
        ((isAdmissiblePolicy_iff.mp hp₁).1 (h ω) i)
        ((isAdmissiblePolicy_iff.mp hp₂).1 (h ω) i) ha hb hab
      have hm₁ := mul_le_mul_of_nonneg_left
        (le_max_left (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0) ha
      have hm₂ := mul_le_mul_of_nonneg_left
        (le_max_left (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0) hb
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hshort (div_nonneg zero_le_one (hα i).1.le)
    have h₁ := mul_le_mul_of_nonneg_left (hr₁ i) ha
    have h₂ := mul_le_mul_of_nonneg_left (hr₂ i) hb
    rw [rewardCVaRAuxObj_apply] at h₁ h₂ ⊢
    change a * x₁ i + b * x₂ i ≤ a * t₁ i + b * t₂ i - _
    linarith [show 1 / α i * (a * ∫ ω, max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 ∂ℙ +
        b * ∫ ω, max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 ∂ℙ) =
      a * (1 / α i * ∫ ω, max (t₁ i - channelRate (σSq i) (p₁ (h ω) i) (h ω i)) 0 ∂ℙ) +
        b * (1 / α i * ∫ ω, max (t₂ i - channelRate (σSq i) (p₂ (h ω) i) (h ω i)) 0 ∂ℙ) by ring]
  · rw [meanPowerL1Norm_combo hp₁ hp₂ ha hb]
    linarith [mul_le_mul_of_nonneg_left hP₁ ha, mul_le_mul_of_nonneg_left hP₂ hb,
      show a * P₀ + b * P₀ = P₀ by rw [← add_mul, hab, one_mul]]

/-- Convexity of the feasible set of $(\boldsymbol{x}, \boldsymbol{p}, \boldsymbol{t})$ for the
auxiliary-$t$ program. -/
theorem convex_setOf_isExpandedRiskAwareFeasible [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) (hX : Convex ℝ X) :
    Convex ℝ {q : (Fin n → ℝ) × ((Fin n → ℝ) → Fin n → ℝ) × (Fin n → ℝ) |
      IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ q.1 q.2.1 q.2.2} :=
  fun _ hq₁ _ hq₂ _ _ ha hb hab ↦ hq₁.convex_combo hσ hα hh_nn hh_int hX hq₂ ha hb hab

/-! ### Equivalence of Original and Auxiliary-$t$ Risk-Aware Formulations -/

/-- Projection of any auxiliary-$t$ feasible triplet onto $(\boldsymbol{x}, \boldsymbol{p})$ is
risk-aware feasible for all $\alpha_i \in (0, 1]$. -/
theorem isRiskAwareFeasible_of_isExpandedRiskAwareFeasible [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} {t : Fin n → ℝ}
    (hfeas : IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t) :
    IsRiskAwareFeasible ℙ h σSq α X P₀ x p := by
  rcases isExpandedRiskAwareFeasible_iff.mp hfeas with ⟨hx, hp, hrate, hP⟩
  exact isRiskAwareFeasible_iff.mpr ⟨hx, hp, fun i ↦ (hrate i).trans <|
    rewardCVaRAuxObj_le_rewardCVaR
      (integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp) (hα i) (t i), hP⟩

/-- Exact projection equivalence between risk-aware and auxiliary-$t$ feasibility on $(0, 1)$. -/
theorem isRiskAwareFeasible_iff_exists_isExpandedRiskAwareFeasible [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioo 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} :
    IsRiskAwareFeasible ℙ h σSq α X P₀ x p ↔
      ∃ t : Fin n → ℝ, IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t := by
  refine ⟨fun hfeas ↦ ?_, fun ⟨t, hfeas⟩ ↦ isRiskAwareFeasible_of_isExpandedRiskAwareFeasible
    hσ (fun i ↦ ⟨(hα i).1, (hα i).2.le⟩) hh_nn hh_int hfeas⟩
  rcases isRiskAwareFeasible_iff.mp hfeas with ⟨hx, hp, hrate, hP⟩
  choose t ht using fun i ↦ exists_rewardCVaRAuxObj_eq_rewardCVaR
    (integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp) (hα i)
  exact ⟨t, isExpandedRiskAwareFeasible_iff.mpr ⟨hx, hp, fun i ↦ (hrate i).trans_eq (ht i).symm,
    hP⟩⟩

/-- Optimal value equality between the original and auxiliary-$t$ programs when $\alpha_i \in
(0, 1)$. -/
theorem riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal_of_mem_Ioo [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioo 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    riskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ =
      expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ := by
  rw [riskAwarePrimalOptVal_def, expandedRiskAwarePrimalOptVal_def]; congr 1; ext v
  simp only [Set.mem_ofPred,
    isRiskAwareFeasible_iff_exists_isExpandedRiskAwareFeasible hσ hα hh_nn hh_int]
  exact ⟨fun ⟨x, p, ⟨t, hf⟩, hv⟩ ↦ ⟨x, p, t, hf, hv⟩,
    fun ⟨x, p, t, hf, hv⟩ ↦ ⟨x, p, ⟨t, hf⟩, hv⟩⟩

private lemma exists_aux_lt_of_lt_rewardCVaR [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} (hp : IsAdmissiblePolicy ℙ h p)
    (hlt : ∀ i, x i < rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) :
    ∃ t : Fin n → ℝ, ∀ i,
      x i < rewardCVaRAuxObj ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) := by
  have hex : ∀ i, ∃ ti : ℝ, x i < rewardCVaRAuxObj ℙ (α i)
      (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) ti := fun i ↦ by
    have hlt_i := hlt i; rw [rewardCVaR_eq_sSup_rewardCVaRAuxObj] at hlt_i
    obtain ⟨_, ⟨ti, rfl⟩, hti⟩ := (lt_csSup_iff (bddAbove_range_rewardCVaRAuxObj
      (integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp) (hα i))
      (Set.range_nonempty _)).mp hlt_i
    exact ⟨ti, hti⟩
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

/-- Equivalence of Slater strict feasibility conditions between the two risk-aware programs across
all $\alpha_i \in (0, 1]$. -/
theorem hasSlaterCondition_iff_hasExpandedSlaterCondition [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ) :
    HasSlaterCondition ℙ h σSq α X P₀ ↔ HasExpandedSlaterCondition ℙ h σSq α X P₀ := by
  rw [hasSlaterCondition_iff, hasExpandedSlaterCondition_iff]; constructor
  · rintro ⟨x, p, hx, hp, hrate, hP⟩
    obtain ⟨t, ht⟩ := exists_aux_lt_of_lt_rewardCVaR hσ hα hh_nn hh_int hp hrate
    exact ⟨x, p, t, hx, hp, ht, hP⟩
  · rintro ⟨x, p, t, hx, hp, hrate, hP⟩
    exact ⟨x, p, hx, hp, fun i ↦ (hrate i).trans_le <| rewardCVaRAuxObj_le_rewardCVaR
      (integrable_channelRate (hσ i) (fun ω ↦ hh_nn ω i) (hh_int i) hp) (hα i) (t i), hP⟩

/-- Equality of optimal values between the original and auxiliary-$t$ risk-aware primal programs
for all $\alpha_i \in (0, 1]$ under convexity of $\mathcal{X}$, concavity of $f_0$, and Slater's
condition. -/
theorem riskAwarePrimalOptVal_eq_expandedRiskAwarePrimalOptVal [IsProbabilityMeasure ℙ]
    (hσ : ∀ i, 0 < σSq i) (hα : ∀ i, α i ∈ Set.Ioc 0 1) (hh_nn : ∀ ω i, 0 ≤ h ω i)
    (hh_int : ∀ i, Integrable (fun ω ↦ h ω i) ℙ)
    {f₀ : (Fin n → ℝ) → ℝ} (hX : Convex ℝ X) (hf₀ : ConcaveOn ℝ X f₀)
    (hSlater : HasSlaterCondition ℙ h σSq α X P₀) :
    riskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ =
      expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ := by
  refine le_antisymm ?_ ?_
  · rw [riskAwarePrimalOptVal_def]; refine sSup_le ?_; rintro _ ⟨x, p, hfeas, rfl⟩
    obtain ⟨xHat, pHat, hxHat, hpHat, hrHat, hPHat⟩ := hasSlaterCondition_iff.mp hSlater
    rcases isRiskAwareFeasible_iff.mp hfeas with ⟨hx, hp, hr, hP⟩
    set rVec : ((Fin n → ℝ) → Fin n → ℝ) → Fin n → ℝ := fun q i ↦
      rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (q (h ω) i) (h ω i))
    have hf_r := isRiskAwareFeasible_iff.mpr ⟨Set.mem_univ (rVec p), hp, fun _ ↦ le_rfl, hP⟩
    have hf_rHat :=
      isRiskAwareFeasible_iff.mpr ⟨Set.mem_univ (rVec pHat), hpHat, fun _ ↦ le_rfl, hPHat.le⟩
    have hpert : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, (((1 - θ) * f₀ x + θ * f₀ xHat : ℝ) : EReal) ≤
        expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ := fun θ hθ ↦ by
      have ha : 0 ≤ 1 - θ := (sub_pos.mpr hθ.2).le
      have hb : 0 ≤ θ := hθ.1.le
      have hab : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
      rcases isRiskAwareFeasible_iff.mp
        (hf_r.convex_combo hσ hα hh_nn hh_int convex_univ hf_rHat ha hb hab)
        with ⟨_, hpθ, hrθ, hPθ⟩
      obtain ⟨tθ, htθ⟩ := exists_aux_lt_of_lt_rewardCVaR hσ hα hh_nn hh_int hpθ fun i ↦
        (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hr i) ha)
          (mul_lt_mul_of_pos_left (hrHat i) hθ.1)).trans_le (hrθ i)
      have hfeasθ : IsExpandedRiskAwareFeasible ℙ h σSq α X P₀
          ((1 - θ) • x + θ • xHat) ((1 - θ) • p + θ • pHat) tθ :=
        isExpandedRiskAwareFeasible_iff.mpr ⟨hX hx hxHat ha hb hab, hpθ, fun i ↦ (htθ i).le, hPθ⟩
      have hconc : (1 - θ) * f₀ x + θ * f₀ xHat ≤ f₀ ((1 - θ) • x + θ • xHat) := by
        simpa only [smul_eq_mul] using hf₀.2 hx hxHat ha hb hab
      rw [expandedRiskAwarePrimalOptVal_def]
      exact (EReal.coe_le_coe_iff.mpr hconc).trans (le_sSup ⟨_, _, tθ, hfeasθ, rfl⟩)
    cases hval : expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ with
    | top => exact le_top
    | bot =>
      have hhalf := hpert (1 / 2) ⟨by norm_num, by norm_num⟩; rw [hval] at hhalf
      exact absurd hhalf (not_le_of_gt (EReal.bot_lt_coe _))
    | coe v =>
      refine EReal.coe_le_coe_iff.mpr (by_contra fun hnot ↦ ?_)
      have hlt : v < f₀ x := not_le.mp hnot
      set D := max (f₀ x - f₀ xHat) 1
      have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      set θ := min (1 / 2) ((f₀ x - v) / (2 * D))
      have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
      have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hle_v := EReal.coe_le_coe_iff.mp (hval ▸ hpert θ ⟨hθ0, hθ1⟩)
      have hθD : θ * D ≤ (f₀ x - v) / 2 := by
        have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((f₀ x - v) / (2 * D))) hD_pos.le
        have hsimp : (f₀ x - v) / (2 * D) * D = (f₀ x - v) / 2 := by field_simp [hD_pos.ne']
        linarith
      linarith [mul_le_mul_of_nonneg_left (le_max_left (f₀ x - f₀ xHat) 1) hθ0.le]
  · rw [expandedRiskAwarePrimalOptVal_def, riskAwarePrimalOptVal_def]; refine sSup_le ?_
    rintro _ ⟨x, p, t, hfeas, rfl⟩
    exact le_sSup ⟨x, p,
      isRiskAwareFeasible_of_isExpandedRiskAwareFeasible hσ hα hh_nn hh_int hfeas, rfl⟩

end AllocationEquivalence

end Papers.arxiv_2305_01053
