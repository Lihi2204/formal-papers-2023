module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.Foundations
public import Papers.arxiv_2304_04380.ProbabilityTools

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Simplified Stochastic Nonsmooth SQP with Convex Set Constraint

Formalization of Section 3 (`Sections_journal/Algorithm_convex.tex`) of `arXiv:2304.04380v1`:
`Papers.«arxiv-2304.04380».convex_obj_decrease_ge_model_drop` (Lemma 3.1),
`Papers.«arxiv-2304.04380».convex_norm_sub_dir_le`,
`Papers.«arxiv-2304.04380».convex_obj_decrease_pointwise`,
`Papers.«arxiv-2304.04380».convex_condExp_norm_subgrad_le` (Lemma 3.2),
`Papers.«arxiv-2304.04380».convex_condExp_dir_diff_le` (Lemma 3.3),
`Papers.«arxiv-2304.04380».convex_condExp_obj_decrease_le` (Lemma 3.4),
`Papers.«arxiv-2304.04380».convex_sqp_summable_and_tendsto_zero` (Theorem 3.5),
`Papers.«arxiv-2304.04380».convex_sqp_ae_clusterPt_isConvexKKTPoint` (Theorem 3.6), and
`Papers.«arxiv-2304.04380».exists_nontrivial_convex_sqp_instance`.
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

/-! ### 1. Deterministic Pointwise Bounds for Algorithm 1 -/

section DeterministicConvexBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3.1 (`lem:sto-convex-f-decrease`)**: if `r` is continuous and `ρ`-weakly concave
(upper-$C^2$), `g ∈ ∂_C r(x)`, and `ρ ≤ α`, then for any step `dBar`,
`r x - r (x + dBar) ≥ quadModel (r x) g α 0 - quadModel (r x) g α dBar`. -/
theorem convex_obj_decrease_ge_model_drop [CompleteSpace E] {ρ α : ℝ} {r : E → ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) {x g : E} (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r x) (dBar : E) :
    quadModel (r x) g α 0 - quadModel (r x) g α dBar ≤ r x - r (x + dBar) := by
  have hup := upperC2_ineq hr hcont hg (x + dBar)
  rw [add_sub_cancel_left] at hup
  rw [quadModel_zero_sub, predDecrease_def]
  have hsq : 0 ≤ ‖dBar‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Pointwise direction perturbation bound (eqs. 3.14–3.18 in `lem:sto-convex-dk-diff`):
if `(dBar, vBar)` and `(d, v)` solve the stochastic and true convex-set subproblems at `(x, α)`
with `0 < α`, then `‖dBar - d‖ ≤ α⁻¹ * ‖gBar - g‖` and `⟪gBar - g, dBar - d⟫_ℝ ≤ 0`. -/
theorem convex_norm_sub_dir_le {C : Set E} {x g gBar d dBar v vBar : E} {α : ℝ} (hα : 0 < α)
    (hsto : IsConvexSubproblemKKT C x gBar α dBar vBar)
    (htrue : IsConvexSubproblemKKT C x g α d v) :
    ‖dBar - d‖ ≤ α⁻¹ * ‖gBar - g‖ ∧ ⟪gBar - g, dBar - d⟫_ℝ ≤ 0 := by
  rw [isConvexSubproblemKKT_iff] at hsto htrue
  have hsub : (gBar - g) + α • (dBar - d) + (vBar - v) = 0 := by
    calc (gBar - g) + α • (dBar - d) + (vBar - v)
        = (gBar + α • dBar + vBar) - (g + α • d + v) := by module
      _ = 0 - 0 := by rw [hsto.2.2, htrue.2.2]
      _ = 0 := sub_self 0
  have hdot : ⟪gBar - g, dBar - d⟫_ℝ + α * ‖dBar - d‖ ^ 2 + ⟪vBar - v, dBar - d⟫_ℝ = 0 := by
    have h0 := congrArg (fun z ↦ ⟪z, dBar - d⟫_ℝ) hsub
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] at h0
    exact h0
  have hmono : 0 ≤ ⟪vBar - v, dBar - d⟫_ℝ := by
    have hm := inner_sub_nonneg_of_mem_convexNormalCone hsto.2.1 htrue.2.1
    rwa [show (x + dBar) - (x + d) = dBar - d by abel] at hm
  have hineq : α * ‖dBar - d‖ ^ 2 ≤ -⟪gBar - g, dBar - d⟫_ℝ := by linarith
  have hcs : -⟪gBar - g, dBar - d⟫_ℝ ≤ ‖gBar - g‖ * ‖dBar - d‖ := by
    linarith [abs_real_inner_le_norm (gBar - g) (dBar - d), neg_le_abs ⟪gBar - g, dBar - d⟫_ℝ]
  refine ⟨?_, by nlinarith [sq_nonneg ‖dBar - d‖]⟩
  by_cases h0 : ‖dBar - d‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖dBar - d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : α * ‖dBar - d‖ ≤ ‖gBar - g‖ := by
      have hle : α * ‖dBar - d‖ ^ 2 ≤ ‖gBar - g‖ * ‖dBar - d‖ := hineq.trans hcs
      nlinarith
    rwa [inv_mul_eq_div, le_div_iff₀' hα]

/-- Pointwise quadratic descent lower bound (eqs. 3.21–3.25 in `lem:sto-convex-exp-decrease`):
for `x ∈ C`, `0 < α`, `ρ ≤ α`, `g ∈ ∂_C r(x)`, and `IsConvexSubproblemKKT C x gBar α dBar vBar`,
`r x - r (x + dBar) ≥ ⟪gBar - g, d⟫_ℝ - (1/2) (‖gBar - g‖^2 + ‖dBar - d‖^2) + (α/2) ‖dBar‖^2`. -/
theorem convex_obj_decrease_pointwise [CompleteSpace E] {C : Set E} {ρ α : ℝ} {r : E → ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) {x g gBar d dBar vBar : E} (hx : x ∈ C)
    (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r x)
    (hsto : IsConvexSubproblemKKT C x gBar α dBar vBar) :
    ⟪gBar - g, d⟫_ℝ - (1 / 2) * (‖gBar - g‖ ^ 2 + ‖dBar - d‖ ^ 2) + (α / 2) * ‖dBar‖ ^ 2 ≤
      r x - r (x + dBar) := by
  rw [isConvexSubproblemKKT_iff] at hsto
  have hdec := convex_obj_decrease_ge_model_drop hr hcont hρα hg dBar
  rw [quadModel_zero_sub, predDecrease_def] at hdec
  have hv_ge : 0 ≤ ⟪vBar, dBar⟫_ℝ := by
    have hle := hsto.2.1.2 x hx
    rw [show x - (x + dBar) = -dBar by abel, inner_neg_right] at hle
    linarith
  have hkkt_inner : (α / 2) * ‖dBar‖ ^ 2 ≤ -⟪gBar, dBar⟫_ℝ - (α / 2) * ‖dBar‖ ^ 2 := by
    have hdot := congrArg (fun z ↦ ⟪z, -dBar⟫_ℝ) (eq_neg_of_add_eq_zero_left hsto.2.2)
    simp only [inner_add_left, real_inner_smul_left, inner_neg_right, inner_neg_left,
      real_inner_self_eq_norm_sq, neg_neg] at hdot
    linarith
  have hsplit : -⟪g, dBar⟫_ℝ - (α / 2) * ‖dBar‖ ^ 2 =
      ⟪gBar - g, d⟫_ℝ + ⟪gBar - g, dBar - d⟫_ℝ + (-⟪gBar, dBar⟫_ℝ - (α / 2) * ‖dBar‖ ^ 2) := by
    rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hcs : -⟪gBar - g, dBar - d⟫_ℝ ≤ (1 / 2) * (‖gBar - g‖ ^ 2 + ‖dBar - d‖ ^ 2) := by
    have h1 := abs_real_inner_le_norm (gBar - g) (dBar - d)
    have h2 : 0 ≤ (‖gBar - g‖ - ‖dBar - d‖) ^ 2 := sq_nonneg _
    nlinarith [neg_le_abs ⟪gBar - g, dBar - d⟫_ℝ]
  linarith

end DeterministicConvexBounds

/-! ### 2. Conditional Expectation Bounds (Lemmas 3.2, 3.3, 3.4) -/

section ConditionalConvexNorm

variable {E : Type*} [NormedAddCommGroup E]
variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Lemma 3.2 (`lem:sto-gk-norm`)**: if `μ[‖gBar - g‖^2 | m₀] ≤ᵐ[μ] M` (Assumption 3.3),
then `μ[‖gBar - g‖ | m₀] ≤ᵐ[μ] √M`. -/
theorem convex_condExp_norm_subgrad_le (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {gBar g : Ω → E} {M : ℝ}
    (hint1 : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hint2 : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun _ ↦ M) :
    μ[fun ω ↦ ‖gBar ω - g ω‖ | m₀] ≤ᵐ[μ] fun _ ↦ Real.sqrt M :=
  ae_condExp_norm_le_sqrt hm hint1 hint2 hvar

end ConditionalConvexNorm

section ConditionalConvexBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Lemma 3.3 (`lem:sto-convex-dk-diff`)**: under Assumption 3.3 and subproblem KKT optimality
at step parameter `α > 0`, `μ[‖dBar - d‖ | m₀] ≤ᵐ[μ] α⁻¹ * √M` and
`μ[‖dBar - d‖^2 | m₀] ≤ᵐ[μ] α⁻² * M`. -/
theorem convex_condExp_dir_diff_le (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {C : Set E} {α M : ℝ} (hα : 0 < α)
    {x g gBar d dBar v vBar : Ω → E}
    (hsto : ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x ω) (gBar ω) α (dBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x ω) (g ω) α (d ω) (v ω))
    (hg1 : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hg2 : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hd1 : Integrable (fun ω ↦ ‖dBar ω - d ω‖) μ)
    (hd2 : Integrable (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) μ)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun _ ↦ M) :
    (μ[fun ω ↦ ‖dBar ω - d ω‖ | m₀] ≤ᵐ[μ] fun _ ↦ α⁻¹ * Real.sqrt M) ∧
    (μ[fun ω ↦ ‖dBar ω - d ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun _ ↦ (α ^ 2)⁻¹ * M) := by
  have hpt1 : (fun ω ↦ ‖dBar ω - d ω‖) ≤ᵐ[μ] fun ω ↦ α⁻¹ * ‖gBar ω - g ω‖ := by
    filter_upwards [hsto, htrue] with ω hs ht using (convex_norm_sub_dir_le hα hs ht).1
  have hpt2 : (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦ (α ^ 2)⁻¹ * ‖gBar ω - g ω‖ ^ 2 := by
    filter_upwards [hpt1] with ω hle
    simpa [mul_pow, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨?_, ?_⟩
  · filter_upwards [condExp_mono hd1 (hg1.const_mul α⁻¹) hpt1,
      condExp_smul α⁻¹ (fun ω ↦ ‖gBar ω - g ω‖) m₀,
      convex_condExp_norm_subgrad_le hm hg1 hg2 hvar] with ω hm1 hs1 hng
    simp only [Pi.smul_apply, smul_eq_mul] at hs1
    exact hm1.trans (hs1.le.trans (mul_le_mul_of_nonneg_left hng (inv_nonneg.mpr hα.le)))
  · filter_upwards [condExp_mono hd2 (hg2.const_mul (α ^ 2)⁻¹) hpt2,
      condExp_smul (α ^ 2)⁻¹ (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) m₀, hvar] with ω hm2 hs2 hv
    simp only [Pi.smul_apply, smul_eq_mul] at hs2
    exact hm2.trans (hs2.le.trans (mul_le_mul_of_nonneg_left hv (by positivity)))

variable [CompleteSpace E]

/-- **Lemma 3.4 (`lem:sto-convex-exp-decrease`)**: under Assumptions 3.1, 3.2, and 3.3 with
`0 < α₀ ≤ α` and `ρ ≤ α`, with `c_r = (1/2) * (1 + α₀⁻²) > 0`,
`μ[r x - r (x + dBar) | m₀] ≥ (1/2) * μ[α * ‖dBar‖^2 | m₀] - c_r * M` almost everywhere. -/
theorem convex_condExp_obj_decrease_le [FiniteDimensional ℝ E]
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {C : Set E} {ρ α₀ α M : ℝ} {r : E → ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hα₀ : 0 < α₀) (hα₀α : α₀ ≤ α) (hρα : ρ ≤ α) (hM : 0 ≤ M)
    {x g gBar d dBar v vBar : Ω → E}
    (hx : ∀ᵐ ω ∂μ, x ω ∈ C)
    (hg : ∀ᵐ ω ∂μ, g ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x ω))
    (hsto : ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x ω) (gBar ω) α (dBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x ω) (g ω) α (d ω) (v ω))
    (hd_meas : StronglyMeasurable[m₀] d)
    (hg_meas : StronglyMeasurable[m₀] g)
    (hg_int : Integrable g μ)
    (hgBar_int : Integrable gBar μ)
    (hinner_int : Integrable (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ) μ)
    (hg1 : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hg2 : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hd1 : Integrable (fun ω ↦ ‖dBar ω - d ω‖) μ)
    (hd2 : Integrable (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) μ)
    (hr_diff_int : Integrable (fun ω ↦ r (x ω) - r (x ω + dBar ω)) μ)
    (hdBar2_int : Integrable (fun ω ↦ ‖dBar ω‖ ^ 2) μ)
    (hunbiased : μ[gBar | m₀] =ᵐ[μ] g)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun _ ↦ M) :
    (fun ω ↦ (1 / 2) * μ[fun ω' ↦ α * ‖dBar ω'‖ ^ 2 | m₀] ω -
        ((1 / 2) * (1 + (α₀ ^ 2)⁻¹)) * M) ≤ᵐ[μ]
      μ[fun ω ↦ r (x ω) - r (x ω + dBar ω) | m₀] := by
  have hα : 0 < α := lt_of_lt_of_le hα₀ hα₀α
  have hpt : (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ -
      (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) + (α / 2) * ‖dBar ω‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ r (x ω) - r (x ω + dBar ω) := by
    filter_upwards [hx, hg, hsto] with ω hxω hgω hsω
    exact convex_obj_decrease_pointwise hr hcont hρα hxω hgω hsω
  have hterm2_int : Integrable (fun ω ↦ (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2)) μ :=
    (hg2.add hd2).const_mul (1 / 2)
  have hterm3_int : Integrable (fun ω ↦ (α / 2) * ‖dBar ω‖ ^ 2) μ := hdBar2_int.const_mul (α / 2)
  have hlhs_int : Integrable (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ -
      (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) + (α / 2) * ‖dBar ω‖ ^ 2) μ :=
    (hinner_int.sub hterm2_int).add hterm3_int
  have hce_dbar : μ[fun ω ↦ (α / 2) * ‖dBar ω‖ ^ 2 | m₀] =ᵐ[μ]
      (1 / 2 : ℝ) • μ[fun ω ↦ α * ‖dBar ω‖ ^ 2 | m₀] := by
    rw [show (fun ω ↦ (α / 2) * ‖dBar ω‖ ^ 2) = fun ω ↦ (1 / 2 : ℝ) * (α * ‖dBar ω‖ ^ 2) from
      funext fun ω ↦ by ring]
    exact condExp_smul (1 / 2 : ℝ) (fun ω ↦ α * ‖dBar ω‖ ^ 2) m₀
  have hinv_le : (α ^ 2)⁻¹ ≤ (α₀ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hα₀) (pow_le_pow_left₀ hα₀.le hα₀α 2)
  have hlhs_eq : (fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ -
      (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) + (α / 2) * ‖dBar ω‖ ^ 2) =
      ((fun ω ↦ ⟪gBar ω - g ω, d ω⟫_ℝ) -
        fun ω ↦ (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2)) +
        fun ω ↦ (α / 2) * ‖dBar ω‖ ^ 2 := rfl
  have hsum2_eq : (fun ω ↦ ‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) =
      (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) + fun ω ↦ ‖dBar ω - d ω‖ ^ 2 := rfl
  have hce_half : μ[fun ω ↦ (1 / 2) * (‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2) | m₀] =ᵐ[μ]
      (1 / 2 : ℝ) • μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 + ‖dBar ω - d ω‖ ^ 2 | m₀] :=
    condExp_smul (1 / 2 : ℝ) _ m₀
  filter_upwards [condExp_mono hlhs_int hr_diff_int hpt,
    condExp_add (hinner_int.sub hterm2_int) hterm3_int m₀,
    condExp_sub hinner_int hterm2_int m₀,
    hce_half,
    condExp_add hg2 hd2 m₀,
    ae_condExp_inner_sub_eq_zero hm hd_meas hg_meas hg_int hgBar_int hinner_int hunbiased,
    hvar, (convex_condExp_dir_diff_le hm hα hsto htrue hg1 hg2 hd1 hd2 hvar).2,
    hce_dbar] with ω hm0 ha hs hh hs2 hi hv hd2b hdb
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    at hm0 ha hs hh hs2 hi hv hd2b hdb ⊢
  rw [hlhs_eq] at hm0
  rw [hsum2_eq] at hh
  rw [ha, hs, hh, hs2, hi, hdb] at hm0
  nlinarith

end ConditionalConvexBounds

/-! ### 3. Global Convergence Theorems for Algorithm 1 (Theorems 3.5 and 3.6) -/

section ConvexSQPConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem 3.5 (`thm:sto-convex-convg`)**: if `∑_k M_k < ∞` for Algorithm 1 on a compact
convex set `C` with upper-$C^2$ continuous objective `r`, then:
1. `Summable (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖^2 ∂μ)` (equivalently
   `lim_{k → ∞} E[∑_{i < k} ‖x_{i+1} - x_i‖^2] < ∞`),
2. `Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0)`,
3. `Tendsto (fun k ↦ ∫ ω, ‖gBar k ω + vBar k ω‖ ∂μ) atTop (𝓝 0)`. -/
theorem convex_sqp_summable_and_tendsto_zero [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {C : Set E} {ρ ηα : ℝ} {r : E → ℝ}
    (hC_compact : IsCompact C) (hC_ne : C.Nonempty)
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    {α M : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα_mono : Monotone α) (hρα : ρ ≤ α 0)
    (hα_upper : ∀ k, α k ≤ ηα * ρ)
    (hM_nn : ∀ k, 0 ≤ M k) (hM_sum : Summable M)
    {x g gBar d dBar v vBar : ℕ → Ω → E}
    (hstep : ∀ k ω, x (k + 1) ω = x k ω + dBar k ω)
    (hx_mem : ∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C)
    (hg_mem : ∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω))
    (hsto : ∀ k, ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x k ω) (gBar k ω) (α k) (dBar k ω) (vBar k ω))
    (htrue : ∀ k, ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x k ω) (g k ω) (α k) (d k ω) (v k ω))
    (hd_meas : ∀ k, StronglyMeasurable[ℱ k] (d k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ k] (g k))
    (hg_int : ∀ k, Integrable (g k) μ)
    (hgBar_int : ∀ k, Integrable (gBar k) μ)
    (hinner_int : ∀ k, Integrable (fun ω ↦ ⟪gBar k ω - g k ω, d k ω⟫_ℝ) μ)
    (hg1_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖) μ)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2) μ)
    (hd1_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖) μ)
    (hd2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖ ^ 2) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ r (x k ω)) μ)
    (hdBar1_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖) μ)
    (hdBar2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖ ^ 2) μ)
    (hunbiased : ∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k)
    (hvar : ∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M k) :
    Summable (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
    Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ ω, ‖gBar k ω + vBar k ω‖ ∂μ) atTop (𝓝 0) := by
  let cr : ℝ := (1 / 2) * (1 + (α 0 ^ 2)⁻¹)
  have hcr_nn : 0 ≤ cr := by positivity
  obtain ⟨xmin, _, hrmin⟩ := hC_compact.exists_isMinOn hC_ne hcont.continuousOn
  have hexp_step : ∀ k : ℕ,
      (1 / 2) * α 0 * (∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) ≤
        (∫ ω, r (x k ω) ∂μ) - (∫ ω, r (x (k + 1) ω) ∂μ) + cr * M k := fun k ↦ by
    have hr_eq : (fun ω ↦ r (x k ω) - r (x k ω + dBar k ω)) =
        fun ω ↦ r (x k ω) - r (x (k + 1) ω) := funext fun ω ↦ by rw [hstep k ω]
    have hce := convex_condExp_obj_decrease_le (ℱ.le k) hr hcont hα₀ (hα_mono (Nat.zero_le k))
      (hρα.trans (hα_mono (Nat.zero_le k))) (hM_nn k) (hx_mem k) (hg_mem k) (hsto k) (htrue k)
      (hd_meas k) (hg_meas k) (hg_int k) (hgBar_int k) (hinner_int k) (hg1_int k) (hg2_int k)
      (hd1_int k) (hd2_int k) (hr_eq ▸ (hr_int k).sub (hr_int (k + 1))) (hdBar2_int k)
      (hunbiased k) (hvar k)
    have hint_lhs : Integrable (fun ω ↦ (1 / 2) * μ[fun ω' ↦ α k * ‖dBar k ω'‖ ^ 2 | ℱ k] ω -
        cr * M k) μ := (integrable_condExp.const_mul (1 / 2)).sub (integrable_const _)
    have hint_rhs : Integrable (μ[fun ω ↦ r (x k ω) - r (x k ω + dBar k ω) | ℱ k]) μ :=
      integrable_condExp
    have htot := integral_mono_ae hint_lhs hint_rhs hce
    rw [integral_sub (integrable_condExp.const_mul (1 / 2)) (integrable_const _),
      integral_const_mul, integral_condExp (ℱ.le k), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_condExp (ℱ.le k),
      hr_eq, integral_sub (hr_int k) (hr_int (k + 1))] at htot
    have hα_le : α 0 * (∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) ≤ α k * (∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right (hα_mono (Nat.zero_le k))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hpart : ∀ n : ℕ,
      ∑ i ∈ range n, ∫ ω, ‖dBar i ω‖ ^ 2 ∂μ ≤
        ((∫ ω, r (x 0 ω) ∂μ) - r xmin + cr * ∑' i, M i) / ((1 / 2) * α 0) := fun n ↦ by
    have hsum_step : (1 / 2) * α 0 * ∑ i ∈ range n, ∫ ω, ‖dBar i ω‖ ^ 2 ∂μ ≤
        (∫ ω, r (x 0 ω) ∂μ) - (∫ ω, r (x n ω) ∂μ) + cr * ∑ i ∈ range n, M i := by
      calc (1 / 2) * α 0 * ∑ i ∈ range n, ∫ ω, ‖dBar i ω‖ ^ 2 ∂μ
          = ∑ i ∈ range n, ((1 / 2) * α 0 * ∫ ω, ‖dBar i ω‖ ^ 2 ∂μ) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ range n, ((∫ ω, r (x i ω) ∂μ) - (∫ ω, r (x (i + 1) ω) ∂μ) + cr * M i) :=
            Finset.sum_le_sum fun i _ ↦ hexp_step i
        _ = (∫ ω, r (x 0 ω) ∂μ) - (∫ ω, r (x n ω) ∂μ) + cr * ∑ i ∈ range n, M i := by
            rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i ↦ ∫ ω, r (x i ω) ∂μ) n,
              ← Finset.mul_sum]
    have hrn_ge : r xmin ≤ ∫ ω, r (x n ω) ∂μ := by
      have hge : (fun _ : Ω ↦ r xmin) ≤ᵐ[μ] fun ω ↦ r (x n ω) := by
        filter_upwards [hx_mem n] with ω hω using hrmin hω
      simpa [probReal_univ] using integral_mono_ae (integrable_const _) (hr_int n) hge
    have hM_le : ∑ i ∈ range n, M i ≤ ∑' i, M i :=
      hM_sum.sum_le_tsum (range n) fun i _ ↦ hM_nn i
    rw [le_div_iff₀' (by positivity)]
    nlinarith
  have hsum_dBar2 : Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) :=
    summable_of_sum_range_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hpart
  have hsum_diff2 : Summable (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) := by
    have heq : (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) =
        fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ := funext fun k ↦ by
      congr 1 with ω; rw [hstep k ω, add_sub_cancel_left]
    rwa [heq]
  have hlim_dBar1 : Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsum_dBar2.tendsto_atTop_zero)
    have hce := condExp_sq_ge_sq_condExp (m₀ := ⊥) bot_le (hdBar1_int k) (hdBar2_int k)
    rw [condExp_bot (fun ω ↦ ‖dBar k ω‖), condExp_bot (fun ω ↦ ‖dBar k ω‖ ^ 2)] at hce
    obtain ⟨ω, hω⟩ := hce.exists
    exact Real.le_sqrt_of_sq_le hω
  have hlim_res : Tendsto (fun k ↦ ∫ ω, ‖gBar k ω + vBar k ω‖ ∂μ) atTop (𝓝 0) := by
    let B : ℝ := max (ηα * ρ) 0
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hlim_dBar1.const_mul B)
    have hae_eq : (fun ω ↦ ‖gBar k ω + vBar k ω‖) =ᵐ[μ] fun ω ↦ α k * ‖dBar k ω‖ := by
      filter_upwards [hsto k] with ω hs
      rw [isConvexSubproblemKKT_iff] at hs
      have hsum0 : gBar k ω + vBar k ω = -(α k • dBar k ω) := by
        calc gBar k ω + vBar k ω
            = (gBar k ω + α k • dBar k ω + vBar k ω) - α k • dBar k ω := by abel
          _ = -(α k • dBar k ω) := by rw [hs.2.2, zero_sub]
      have hαk_pos : 0 < α k := lt_of_lt_of_le hα₀ (hα_mono (Nat.zero_le k))
      rw [hsum0, norm_neg, norm_smul, Real.norm_of_nonneg hαk_pos.le]
    rw [integral_congr_ae hae_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_right ((hα_upper k).trans (le_max_left _ _))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  exact ⟨hsum_diff2, hlim_dBar1, hlim_res⟩

/-- **Theorem 3.6 (`thm:sto-convex-convg-KKT`)**: under the conditions of Theorem 3.5 with
globally Lipschitz upper-$C^2$ objective `r`, with probability 1 every accumulation point of
`{x_k}` is a KKT point of `\min_{x ∈ C} r(x)`. -/
theorem convex_sqp_ae_clusterPt_isConvexKKTPoint [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {C : Set E} {ρ ηα : ℝ} {L : ℝ≥0} {r : E → ℝ}
    (hC_compact : IsCompact C) (hC_ne : C.Nonempty)
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hlip : LipschitzWith L r)
    {α M : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα_mono : Monotone α) (hρα : ρ ≤ α 0)
    (hα_upper : ∀ k, α k ≤ ηα * ρ)
    (hM_nn : ∀ k, 0 ≤ M k) (hM_sum : Summable M)
    {x g gBar d dBar v vBar : ℕ → Ω → E}
    (hstep : ∀ k ω, x (k + 1) ω = x k ω + dBar k ω)
    (hx_mem : ∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C)
    (hg_mem : ∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω))
    (hsto : ∀ k, ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x k ω) (gBar k ω) (α k) (dBar k ω) (vBar k ω))
    (htrue : ∀ k, ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x k ω) (g k ω) (α k) (d k ω) (v k ω))
    (hd_meas : ∀ k, StronglyMeasurable[ℱ k] (d k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ k] (g k))
    (hg_int : ∀ k, Integrable (g k) μ)
    (hgBar_int : ∀ k, Integrable (gBar k) μ)
    (hinner_int : ∀ k, Integrable (fun ω ↦ ⟪gBar k ω - g k ω, d k ω⟫_ℝ) μ)
    (hg1_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖) μ)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2) μ)
    (hd1_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖) μ)
    (hd2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω - d k ω‖ ^ 2) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ r (x k ω)) μ)
    (hdBar1_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖) μ)
    (hdBar2_int : ∀ k, Integrable (fun ω ↦ ‖dBar k ω‖ ^ 2) μ)
    (hunbiased : ∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k)
    (hvar : ∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M k) :
    ∀ᵐ ω ∂μ, ∀ xbar : E, MapClusterPt xbar atTop (fun k ↦ x k ω) →
      IsConvexKKTPoint r C xbar := by
  have hsum_diff2 :=
    (convex_sqp_summable_and_tendsto_zero hC_compact hC_ne hr hlip.continuous hα₀ hα_mono hρα
      hα_upper hM_nn hM_sum hstep hx_mem hg_mem hsto htrue hd_meas hg_meas hg_int hgBar_int
      hinner_int hg1_int hg2_int hd1_int hd2_int hr_int hdBar1_int hdBar2_int hunbiased hvar).1
  have hsum_dBar2 : Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) := by
    have heq : (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) =
        fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ := funext fun k ↦ by
      congr 1 with ω; rw [hstep k ω, add_sub_cancel_left]
    rwa [heq] at hsum_diff2
  have hsum_gerr2 : Summable (fun k ↦ ∫ ω, ‖gBar k ω - g k ω‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      hM_sum
    have hle := integral_mono_ae integrable_condExp (integrable_const (M k)) (hvar k)
    rwa [integral_condExp (ℱ.le k), integral_const, probReal_univ, one_smul] at hle
  filter_upwards [ae_tendsto_zero_of_summable_integral_sq hdBar2_int hsum_dBar2,
    ae_tendsto_zero_of_summable_integral_sq hg2_int hsum_gerr2, ae_all_iff.mpr hx_mem,
    ae_all_iff.mpr hg_mem, ae_all_iff.mpr hsto] with
    ω hdBar_lim hgerr_lim hx_all hg_all hsto_all xbar hcluster
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ x (φ n) ω) atTop (𝓝 xbar) := by
    rw [mapClusterPt_iff_frequently] at hcluster
    have hstep_sub : ∀ n : ℕ, ∃ k ≥ n, dist (x k ω) xbar < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      obtain ⟨k, hkn, hkball⟩ := (frequently_atTop.mp (hcluster (Metric.ball xbar (((n : ℝ) + 1)⁻¹))
        (Metric.ball_mem_nhds xbar (by positivity)))) n
      exact ⟨k, hkn, Metric.mem_ball.mp hkball⟩
    choose f hf_ge hf_dist using hstep_sub
    let φ : ℕ → ℕ := Nat.rec (f 0) (fun n prev ↦ f (max (n + 1) (prev + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
        (hf_ge (max (n + 1) (φ n + 1)))
    refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      have hle : ((N : ℝ) + 1) ≤ (max (m + 1) (φ m + 1) : ℕ) + 1 := by
        have hm : N ≤ m + 1 := by omega
        exact_mod_cast Nat.succ_le_succ (hm.trans (le_max_left (m + 1) (φ m + 1)))
      have hinv : (((max (m + 1) (φ m + 1) : ℕ) : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hle
      simpa only [φ, one_div] using
        (hf_dist (max (m + 1) (φ m + 1))).trans (hinv.trans_lt (by simpa only [one_div] using hN))
  obtain ⟨φ, hφ_mono, hx_sub⟩ := hex_sub
  obtain ⟨gbar, _, ψ, hψ_mono, hg_lim⟩ :=
    (isCompact_closedBall (0 : E) (L : ℝ)).tendsto_subseq fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_le_of_mem_clarkeGradSubdiff_of_lipschitzWith hlip (hg_all (φ n))
  let idx : ℕ → ℕ := fun n ↦ φ (ψ n)
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  have hx_lim : Tendsto (fun n ↦ x (idx n) ω) atTop (𝓝 xbar) := hx_sub.comp hψ_mono.tendsto_atTop
  have hxbar_mem : xbar ∈ C :=
    hC_compact.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun n ↦ hx_all (idx n))
  have hlip_at : VariationalAnalysis.IsLocallyLipschitzAt r xbar :=
    ⟨(L : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨Set.univ, univ_mem, hlip.lipschitzOnWith⟩⟩
  have hgbar_mem : gbar ∈ VariationalAnalysis.clarkeGradSubdiff r xbar :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hlip_at hx_lim hg_lim
      (Eventually.of_forall fun n ↦ hg_all (idx n))
  have hdBar_sub : Tendsto (fun n ↦ dBar (idx n) ω) atTop (𝓝 0) :=
    hdBar_lim.comp hidx_mono.tendsto_atTop
  have hgerr_sub : Tendsto (fun n ↦ gBar (idx n) ω - g (idx n) ω) atTop (𝓝 0) :=
    hgerr_lim.comp hidx_mono.tendsto_atTop
  have hαd_sub : Tendsto (fun n ↦ α (idx n) • dBar (idx n) ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℝ := max (ηα * ρ) 0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hdBar_sub).const_mul B)
    have hα_pos : 0 < α (idx n) := lt_of_lt_of_le hα₀ (hα_mono (Nat.zero_le _))
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    exact mul_le_mul_of_nonneg_right ((hα_upper (idx n)).trans (le_max_left _ _)) (norm_nonneg _)
  have hvBar_eq : ∀ n, vBar (idx n) ω =
      -(g (idx n) ω + (gBar (idx n) ω - g (idx n) ω) + α (idx n) • dBar (idx n) ω) := fun n ↦ by
    have hstat := (isConvexSubproblemKKT_iff.mp (hsto_all (idx n))).2.2
    exact eq_neg_of_add_eq_zero_right (by simpa only [add_sub_cancel] using hstat)
  have hvBar_lim : Tendsto (fun n ↦ vBar (idx n) ω) atTop (𝓝 (-gbar)) := by
    have hlim : Tendsto
        (fun n ↦ -(g (idx n) ω + (gBar (idx n) ω - g (idx n) ω) + α (idx n) • dBar (idx n) ω))
        atTop (𝓝 (-(gbar + 0 + 0))) := ((hg_lim.add hgerr_sub).add hαd_sub).neg
    simpa only [hvBar_eq, add_zero] using hlim
  have hxd_lim : Tendsto (fun n ↦ x (idx n) ω + dBar (idx n) ω) atTop (𝓝 xbar) := by
    simpa only [add_zero] using hx_lim.add hdBar_sub
  have hneg_gbar_normal : -gbar ∈ VariationalAnalysis.convexNormalCone C xbar :=
    VariationalAnalysis.convexNormalCone_closed_graph hC_compact.isClosed hxd_lim hvBar_lim
      (Eventually.of_forall fun n ↦ (isConvexSubproblemKKT_iff.mp (hsto_all (idx n))).2.1)
  exact isConvexKKTPoint_iff.mpr
    ⟨hxbar_mem, gbar, hgbar_mem, -gbar, hneg_gbar_normal, add_neg_cancel gbar⟩

end ConvexSQPConvergence

/-! ### 4. Intended-Domain Non-Vacuity Witness for Section 3 -/

section ConvexSQPWitness

/-- Joint intended-domain non-vacuity witness for Theorems 3.5 and 3.6 on `EuclideanSpace ℝ (Fin 2)`
and the fair-coin probability space `Bool`: for `r(x) = -|x 0|` on `C = Metric.closedBall 0 1`,
starting at `x 0 ω = (1/2) • e₀` with `α k = 4`, `M k = (1/2)^k`, and `ℱ 0 = ⊥`, `ℱ (k + 1) = ⊤`,
the stochastic iterates branch into distinct nontrivial steps across `ω = true` and `ω = false`
before reaching the boundary KKT point `e₀`, satisfying all hypotheses and conclusions of
Theorems 3.5 and 3.6. -/
theorem exists_nontrivial_convex_sqp_instance :
    ∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ) (C : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (α M : ℕ → ℝ) (x g gBar d dBar v vBar : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧
      NonsmoothOptimization.IsWeaklyConcave 1 r ∧ LipschitzWith 1 r ∧
      ¬ DifferentiableAt ℝ r 0 ∧
      0 < α 0 ∧ Monotone α ∧ (1 : ℝ) ≤ α 0 ∧ (∀ k, α k ≤ 4 * 1) ∧
      (∀ k, 0 < M k) ∧ Summable M ∧
      (∀ k ω, x (k + 1) ω = x k ω + dBar k ω) ∧
      (∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C) ∧
      (∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω)) ∧
      (∀ k, ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x k ω) (gBar k ω) (α k) (dBar k ω) (vBar k ω)) ∧
      (∀ k, ∀ᵐ ω ∂μ, IsConvexSubproblemKKT C (x k ω) (g k ω) (α k) (d k ω) (v k ω)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (d k)) ∧ (∀ k, StronglyMeasurable[ℱ k] (g k)) ∧
      (∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k) ∧
      (∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M k) ∧
      gBar 0 true ≠ gBar 0 false ∧ dBar 0 true ≠ dBar 0 false ∧
      dBar 0 true ≠ 0 ∧ dBar 0 false ≠ 0 ∧
      x 1 true ≠ x 1 false ∧ x 2 true ≠ x 2 false ∧
      (∀ ω, x 3 ω = EuclideanSpace.single 0 (1 : ℝ)) ∧
      IsConvexKKTPoint r C (EuclideanSpace.single 0 (1 : ℝ)) ∧
      Summable (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖gBar k ω + vBar k ω‖ ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, ∀ xbar, MapClusterPt xbar atTop (fun k ↦ x k ω) →
        IsConvexKKTPoint r C xbar := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let r : E2 → ℝ := fun y ↦ -|y 0|
  let C : Set E2 := Metric.closedBall 0 1
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ match k with | 0 => ⊥ | _ + 1 => ⊤
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ _ => cases j with | zero => omega | succ _ => exact le_top
      le' := fun k ↦ match k with | 0 => bot_le | _ + 1 => le_top }
  let α : ℕ → ℝ := fun _ ↦ 4
  let M : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let xC : ℕ → Bool → ℝ := fun k ω ↦ match k with
    | 0 => 1 / 2 | 1 => if ω then 11 / 16 else 13 / 16 | 2 => if ω then 15 / 16 else 1 | _ + 3 => 1
  let gC : ℕ → Bool → ℝ := fun _ _ ↦ -1
  let gBarC : ℕ → Bool → ℝ := fun k ω ↦ match k with
    | 0 => -1 + if ω then 1 / 4 else -(1 / 4) | _ + 1 => -1
  let dC : ℕ → Bool → ℝ := fun k ω ↦ match k with
    | 0 => 1 / 4 | 1 => if ω then 1 / 4 else 3 / 16 | 2 => if ω then 1 / 16 else 0 | _ + 3 => 0
  let dBarC : ℕ → Bool → ℝ := fun k ω ↦ match k with
    | 0 => 1 / 4 + if ω then -(1 / 16) else 1 / 16
    | 1 => if ω then 1 / 4 else 3 / 16 | 2 => if ω then 1 / 16 else 0 | _ + 3 => 0
  let vC : ℕ → Bool → ℝ := fun k ω ↦ match k with
    | 0 => 0 | 1 => if ω then 0 else 1 / 4 | 2 => if ω then 3 / 4 else 1 | _ + 3 => 1
  let x : ℕ → Bool → E2 := fun k ω ↦ xC k ω • e0
  let g : ℕ → Bool → E2 := fun k ω ↦ gC k ω • e0
  let gBar : ℕ → Bool → E2 := fun k ω ↦ gBarC k ω • e0
  let d : ℕ → Bool → E2 := fun k ω ↦ dC k ω • e0
  let dBar : ℕ → Bool → E2 := fun k ω ↦ dBarC k ω • e0
  let v : ℕ → Bool → E2 := fun k ω ↦ vC k ω • e0
  let vBar : ℕ → Bool → E2 := v
  have he0_0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  have he0_1 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, he0_0, he0_1]
  have hsmul_mem : ∀ {t : ℝ}, |t| ≤ 1 → t • e0 ∈ C := fun {t} ht ↦ by
    simp only [C, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he0_norm,
      mul_one]
    exact ht
  have he0_mem : e0 ∈ C := by simpa using hsmul_mem (t := 1) (by norm_num)
  have he0_normal : e0 ∈ VariationalAnalysis.convexNormalCone C e0 := by
    refine ⟨he0_mem, fun y hy ↦ ?_⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
    have hinner : ⟪e0, y - e0⟫_ℝ = ⟪e0, y⟫_ℝ - ‖e0‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪e0, y⟫_ℝ ≤ ‖e0‖ * ‖y‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm e0 y)
    rw [hinner, he0_norm] at *; linarith
  have hlip : LipschitzWith 1 r := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simp only [r, Real.dist_eq, NNReal.coe_one, one_mul, neg_sub_neg]
    calc |(|z 0| - |y 0|)| ≤ |z 0 - y 0| := abs_abs_sub_abs_le _ _
      _ = ‖(z - y) 0‖ := rfl
      _ ≤ ‖z - y‖ := PiLp.norm_apply_le (z - y) 0
      _ = dist y z := by rw [dist_comm, dist_eq_norm]
  have hwc : NonsmoothOptimization.IsWeaklyConcave 1 r := by
    have hconv : ConvexOn ℝ Set.univ (fun y : E2 ↦ |y 0|) := by
      refine ⟨convex_univ, fun y _ z _ a b ha hb _ ↦ ?_⟩
      change |a * y 0 + b * z 0| ≤ a * |y 0| + b * |z 0|
      calc |a * y 0 + b * z 0| ≤ |a * y 0| + |b * z 0| := abs_add_le _ _
        _ = a * |y 0| + b * |z 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (NonsmoothOptimization.isWeaklyConvex_iff.mpr (by simpa [r] using hconv)).mono zero_le_one
  have hnot_diff : ¬ DifferentiableAt ℝ r 0 := by
    intro hdiff
    have h1d : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
      let γ : ℝ → E2 := fun t ↦ t • e0
      have hcomp := (((show γ 0 = 0 from zero_smul ℝ _).symm ▸ hdiff).comp 0
        (differentiableAt_id.smul_const e0)).neg
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      change |t| = -(-|(t • e0) 0|)
      rw [neg_neg, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
    have hdp : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr (fun _ ht ↦ abs_of_nonneg ht) abs_zero
    have hdn : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Iic (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg.congr (fun _ ht ↦ abs_of_nonpos ht) (by simp)
    linarith [hdp.derivWithin (uniqueDiffWithinAt_Ici 0),
      hdn.derivWithin (uniqueDiffWithinAt_Iic 0),
      h1d.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
      h1d.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
  have hsmul_subgrad : ∀ {t : ℝ}, 0 < t →
      -e0 ∈ VariationalAnalysis.clarkeGradSubdiff r (t • e0) := fun {t} ht ↦ by
    have hstrict : HasStrictFDerivAt r (innerSL ℝ (-e0)) (t • e0) := by
      have hlin : HasStrictFDerivAt (fun y : E2 ↦ -y 0) (innerSL ℝ (-e0)) (t • e0) := by
        rw [show (fun y : E2 ↦ -y 0) = fun y : E2 ↦ (innerSL ℝ (-e0)) y from funext fun y ↦ by
          simp only [innerSL_apply_apply, inner_neg_left, neg_inj, e0]
          rw [EuclideanSpace.inner_single_left]; simp]
        exact (innerSL ℝ (-e0)).hasStrictFDerivAt
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (t • e0) (half_pos ht)] with y hy
      have hdist : ‖y - t • e0‖ < t / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcoord : |y 0 - t| < t / 2 := by
        have hle : |(y - t • e0) 0| ≤ ‖y - t • e0‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - t • e0) 0
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one] at hle
        exact hle.trans_lt hdist
      simp [r, abs_of_nonneg (show 0 ≤ y 0 by linarith [(abs_lt.mp hcoord).1])]
    rw [hstrict.clarkeGradSubdiff_eq_singleton]; rfl
  have hxC_bnd : ∀ k ω, 0 < xC k ω ∧ xC k ω ≤ 1 := fun k ω ↦ by
    rcases k with _ | _ | _ | k <;> cases ω <;> simp only [xC] <;> norm_num
  have hstep : ∀ k ω, x (k + 1) ω = x k ω + dBar k ω := fun k ω ↦ by
    simp only [x, dBar, ← add_smul]; congr 1
    rcases k with _ | _ | _ | k <;> cases ω <;> simp only [xC, dBarC] <;> norm_num
  have hx_mem : ∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C := fun k ↦ ae_of_all _ fun ω ↦
    hsmul_mem (abs_le.mpr ⟨by linarith [(hxC_bnd k ω).1], (hxC_bnd k ω).2⟩)
  have hg_mem : ∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω) :=
    fun k ↦ ae_of_all _ fun ω ↦ by simpa [g, gC] using hsmul_subgrad (hxC_bnd k ω).1
  have hkkt_line : ∀ {a b c w : ℝ}, 0 ≤ a + c → a + c ≤ 1 →
      (a + c = 1 ∧ 0 ≤ w ∨ w = 0) → b + 4 * c + w = 0 →
      IsConvexSubproblemKKT C (a • e0) (b • e0) 4 (c • e0) (w • e0) := by
    intro a b c w h0 h1 hnorm hstat
    rw [isConvexSubproblemKKT_iff]
    have hsum : a • e0 + c • e0 = (a + c) • e0 := (add_smul a c e0).symm
    have hmem : a • e0 + c • e0 ∈ C := hsum ▸ hsmul_mem (abs_le.mpr ⟨by linarith, h1⟩)
    refine ⟨hmem, ?_, ?_⟩
    · rcases hnorm with ⟨heq1, hw⟩ | rfl
      · rw [hsum, heq1, one_smul]
        exact VariationalAnalysis.smul_mem_convexNormalCone hw he0_normal
      · rw [zero_smul]; exact ⟨hmem, fun z _ ↦ by simp⟩
    · calc b • e0 + (4 : ℝ) • (c • e0) + w • e0 = (b + 4 * c + w) • e0 := by module
        _ = 0 := by rw [hstat, zero_smul]
  have hsto : ∀ k, ∀ᵐ ω ∂μ,
      IsConvexSubproblemKKT C (x k ω) (gBar k ω) (α k) (dBar k ω) (vBar k ω) :=
    fun k ↦ ae_of_all _ fun ω ↦ by
      rcases k with _ | _ | _ | k <;> cases ω <;>
        refine hkkt_line ?_ ?_ ?_ ?_ <;> simp only [xC, gBarC, dBarC, vC] <;> norm_num
  have htrue : ∀ k, ∀ᵐ ω ∂μ,
      IsConvexSubproblemKKT C (x k ω) (g k ω) (α k) (d k ω) (v k ω) :=
    fun k ↦ ae_of_all _ fun ω ↦ by
      rcases k with _ | _ | _ | k <;> cases ω <;>
        refine hkkt_line ?_ ?_ ?_ ?_ <;> simp only [xC, gC, dC, vC] <;> norm_num
  have htop_sm : ∀ (f : Bool → E2), StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f := fun f ↦ by
    rw [show f = (SimpleFunc.piecewise ({false} : Set Bool) MeasurableSet.of_discrete
        (SimpleFunc.const Bool (f false)) (SimpleFunc.const Bool (f true))) from
      funext fun ω ↦ by cases ω <;> simp]
    exact SimpleFunc.stronglyMeasurable _
  have hd_meas : ∀ k, StronglyMeasurable[ℱ k] (d k) := fun k ↦ by
    cases k with
    | zero =>
      rw [show d 0 = fun _ ↦ (1 / 4 : ℝ) • e0 from funext fun _ ↦ by simp [d, dC]]
      exact stronglyMeasurable_const
    | succ n => exact htop_sm (d (n + 1))
  have hg_meas : ∀ k, StronglyMeasurable[ℱ k] (g k) := fun k ↦ by
    rw [show g k = fun _ ↦ (-1 : ℝ) • e0 from funext fun _ ↦ by simp [g, gC]]
    exact stronglyMeasurable_const
  have hint_bool_real : ∀ (f : Bool → ℝ), ∫ ω, f ω ∂μ = (1 / 2 : ℝ) * (f false + f true) :=
    fun f ↦ by
      simp only [μ, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable), smul_eq_mul]
  have hint_bool_E2 : ∀ (f : Bool → E2), ∫ ω, f ω ∂μ = (1 / 2 : ℝ) • (f false + f true) :=
    fun f ↦ by
      simp only [μ, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, integral_add_measure Integrable.of_finite Integrable.of_finite]
      rw [integral_dirac' f false (htop_sm f), integral_dirac' f true (htop_sm f)]
  have hunbiased : ∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k := fun k ↦ by
    cases k with
    | zero =>
      change μ[gBar 0 | ⊥] =ᵐ[μ] g 0; rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
      rw [hint_bool_E2]; simp only [gBar, g, gBarC, gC, Bool.false_eq_true, ↓reduceIte]; module
    | succ n =>
      change μ[gBar (n + 1) | ⊤] =ᵐ[μ] g (n + 1)
      rw [condExp_of_stronglyMeasurable le_rfl (htop_sm (gBar (n + 1))) Integrable.of_finite]
  have hvar : ∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M k := fun k ↦ by
    cases k with
    | zero =>
      change μ[fun ω ↦ ‖gBar 0 ω - g 0 ω‖ ^ 2 | ⊥] ≤ᵐ[μ] fun _ ↦ M 0
      rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_; rw [hint_bool_real]
      have hf : gBar 0 false - g 0 false = (-(1 / 4 : ℝ)) • e0 := by
        simp only [gBar, g, gBarC, gC, Bool.false_eq_true, ↓reduceIte]; module
      have ht : gBar 0 true - g 0 true = (1 / 4 : ℝ) • e0 := by
        simp only [gBar, g, gBarC, gC, ↓reduceIte]; module
      rw [hf, ht, norm_smul, norm_smul, he0_norm, mul_one, mul_one]; dsimp only [M]; norm_num
    | succ n =>
      change μ[fun ω ↦ ‖gBar (n + 1) ω - g (n + 1) ω‖ ^ 2 | ⊤] ≤ᵐ[μ] fun _ ↦ M (n + 1)
      rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
        Integrable.of_finite]
      refine ae_of_all _ fun _ ↦ ?_
      simp only [gBar, g, gBarC, gC, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, M]; positivity
  have hα₀ : 0 < α 0 := by dsimp only [α]; norm_num
  have hρα : (1 : ℝ) ≤ α 0 := by dsimp only [α]; norm_num
  have hα_upper : ∀ k, α k ≤ 4 * 1 := fun _ ↦ by dsimp only [α]; norm_num
  have hM_nn : ∀ k, 0 ≤ M k := fun _ ↦ by positivity
  have hM_sum : Summable M := summable_geometric_two
  have hthm35 := convex_sqp_summable_and_tendsto_zero (ηα := 4) (isCompact_closedBall 0 1)
    ⟨e0, he0_mem⟩ hwc hlip.continuous hα₀ monotone_const hρα hα_upper hM_nn hM_sum hstep hx_mem
    hg_mem hsto htrue hd_meas hg_meas (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hunbiased hvar
  have hthm36 := convex_sqp_ae_clusterPt_isConvexKKTPoint (ηα := 4) (isCompact_closedBall 0 1)
    ⟨e0, he0_mem⟩ hwc hlip hα₀ monotone_const hρα hα_upper hM_nn hM_sum hstep hx_mem hg_mem hsto
    htrue hd_meas hg_meas (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hunbiased hvar
  have hkkt_e0 : IsConvexKKTPoint r C e0 :=
    isConvexKKTPoint_iff.mpr ⟨he0_mem, -e0,
      by simpa using hsmul_subgrad (t := 1) (by norm_num), e0, he0_normal, neg_add_cancel e0⟩
  have hsmul_ne : ∀ {a b : ℝ}, a ≠ b → a • e0 ≠ b • e0 := fun {a b} hab hEq ↦ by
    have h0 : (a • e0) 0 = (b • e0) 0 := congrArg (fun z : E2 ↦ z 0) hEq
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, he0_0, mul_one, mul_one] at h0
    exact hab h0
  exact ⟨r, C, μ, ℱ, α, M, x, g, gBar, d, dBar, v, vBar, hprob, isCompact_closedBall 0 1,
    convex_closedBall 0 1, ⟨e0, he0_mem⟩, hwc, hlip, hnot_diff, hα₀, monotone_const, hρα, hα_upper,
    fun k ↦ by positivity, hM_sum, hstep, hx_mem, hg_mem, hsto, htrue, hd_meas, hg_meas, hunbiased,
    hvar,
    hsmul_ne (by simp only [gBarC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    hsmul_ne (by simp only [dBarC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    by simpa [dBar, dBarC] using hsmul_ne (a := 1 / 4 + -(1 / 16)) (b := 0) (by norm_num),
    by simpa [dBar, dBarC] using hsmul_ne (a := 1 / 4 + 1 / 16) (b := 0) (by norm_num),
    hsmul_ne (by simp only [xC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    hsmul_ne (by simp only [xC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    fun _ ↦ by simp [x, xC, e0], hkkt_e0, hthm35.1, hthm35.2.1, hthm35.2.2, hthm36⟩

end ConvexSQPWitness

end Papers.arxiv_2304_04380
