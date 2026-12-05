module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01710.GeometricProgrammingDuality
public import Papers.arxiv_2302_01710.UncertaintyRegularAndProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Operational Law, Chance-Constrained Programming, and Uncertain Geometric Programming

This module formalizes Section 4 of Tapas Mondal, Akshay Kumar Ojha, and Sabyasachi Pani,
*Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty Distributions*
(`arXiv:2302.01710v1`):

1. **Multivariate Operational Law & Theorem 12**: for any nonempty finite family of independent
   measurable uncertain variables with regular uncertainty distributions and any continuous
   monotone (in particular, continuous strictly coordinatewise-increasing) function `g`, we prove
   the lower-tail chance-constraint equivalence `chanceConstrained_le_iff_invUD`, the upper-tail
   equivalence `le_measure_ge_iff_invUD_one_sub`, the expected-value operational law
   `expectedVal_comp_eq_intervalIntegral_invUD` / `expectedVal_comp_eq_integral_invUD`, and the
   complete deterministic equivalence of chance-constrained uncertain optimization problems
   (`isChanceConstrainedFeasible_iff_detQuantile`, `isChanceConstrainedOpt_iff_detQuantile`, and
   `isChanceConstrainedOpt_iff_detQuantile_of_strictMono`).
2. **Sharpness Counterexample without Continuity**:
   `exists_strictMono_discontinuous_counterexample_thm12` constructs an explicit regular
   uncertainty distribution `clamp01` on a genuine uncertainty space and a discontinuous strictly
   increasing constraint function where the global minimizer of the chance-constrained problem
   fails even to be feasible for the quantile-substituted problem.
3. **Uncertain Posynomial Geometric Programming**: positivity of quantiles and mean quantiles for
   positive-supported regular distributions (`invUD_pos_of_apply_zero`,
   `intervalIntegral_invUD_pos_of_apply_zero`), the single-fold chance-constrained geometric program
   (`uncertainPosynomialEval`, `IsUncertainGPFeasible`, `IsUncertainGPOpt`), its deterministic
   posynomial geometric program `detEquivalentGP`, termwise linearity of the expected posynomial
   objective, chance-constraint equivalence, full primal equivalence, Slater primal-dual log-linear
   optimality characterization, and product-space realization `exists_uncertainGP_of_reducedUDs`
   from arbitrary reduced single-fold UDs.

## Main declarations

* `Papers.arxiv_2302_01710.invUDVec`,
  `Papers.arxiv_2302_01710.monotone_of_continuous_of_strictMono_pi`,
  `Papers.arxiv_2302_01710.chanceConstrained_le_iff_invUD`,
  `Papers.arxiv_2302_01710.le_measure_ge_iff_invUD_one_sub`,
  `Papers.arxiv_2302_01710.expectedVal_comp_eq_integral_invUD`,
  `Papers.arxiv_2302_01710.expectedVal_comp_eq_intervalIntegral_invUD`.
* `Papers.arxiv_2302_01710.IsChanceConstrainedFeasible`,
  `Papers.arxiv_2302_01710.IsChanceConstrainedOpt`,
  `Papers.arxiv_2302_01710.IsDetQuantileFeasible`,
  `Papers.arxiv_2302_01710.IsDetQuantileOpt`,
  `Papers.arxiv_2302_01710.isChanceConstrainedFeasible_iff_detQuantile`,
  `Papers.arxiv_2302_01710.isChanceConstrainedOpt_iff_detQuantile`,
  `Papers.arxiv_2302_01710.isChanceConstrainedOpt_iff_detQuantile_of_strictMono`.
* `Papers.arxiv_2302_01710.clamp01`,
  `Papers.arxiv_2302_01710.isRegularUD_clamp01`,
  `Papers.arxiv_2302_01710.exists_strictMono_discontinuous_counterexample_thm12`.
* `Papers.arxiv_2302_01710.invUD_pos_of_apply_zero`,
  `Papers.arxiv_2302_01710.intervalIntegral_invUD_pos_of_apply_zero`,
  `Papers.arxiv_2302_01710.uncertainPosynomialEval`,
  `Papers.arxiv_2302_01710.IsUncertainGPFeasible`,
  `Papers.arxiv_2302_01710.IsUncertainGPOpt`,
  `Papers.arxiv_2302_01710.detEquivalentGP`,
  `Papers.arxiv_2302_01710.expectedVal_uncertainPosynomialEval`,
  `Papers.arxiv_2302_01710.chanceConstrained_posynomial_iff`,
  `Papers.arxiv_2302_01710.isUncertainGPFeasible_iff_detEquivalentGP`,
  `Papers.arxiv_2302_01710.isUncertainGPOpt_iff_detEquivalentGP`,
  `Papers.arxiv_2302_01710.isUncertainGPOpt_iff_exists_gpDualOpt_of_slater`,
  `Papers.arxiv_2302_01710.exists_uncertainGP_of_reducedUDs`.

## Source correspondence

* `\label{thm.12}`, `\label{eq.4}` (`Reduction_of_Type-2_Uncertainty.tex`,
  `arXiv:2302.01710v1`): `chanceConstrained_le_iff_invUD`,
  `expectedVal_comp_eq_intervalIntegral_invUD`, `isChanceConstrainedOpt_iff_detQuantile`,
  `isChanceConstrainedOpt_iff_detQuantile_of_strictMono`, and the sharpness counterexample
  `exists_strictMono_discontinuous_counterexample_thm12`.
* `\label{eq.1}`, `\label{eq.7}`
  (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`): `uncertainPosynomialEval`,
  `IsUncertainGPFeasible`, `IsUncertainGPOpt`, `detEquivalentGP`,
  `isUncertainGPFeasible_iff_detEquivalentGP`, `isUncertainGPOpt_iff_detEquivalentGP`,
  `isUncertainGPOpt_iff_exists_gpDualOpt_of_slater`, and `exists_uncertainGP_of_reducedUDs`.

## Formalization Notes

In `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v1`, lines 971--988),
Theorem 12 is stated assuming only that the objective and constraint functions are strictly
increasing with respect to `\xi_1, \dots, \xi_n`, omitting continuity in `(\xi_1, \dots, \xi_n)`
(and integrability of the quantile integrand for the expected-value objective). When a constraint
function is discontinuous and strictly increasing—as constructed in
`exists_strictMono_discontinuous_counterexample_thm12` using the regular distribution `clamp01`—the
chance-constrained problem attains its minimum at `x = 0`, which is infeasible for
the quantile-substituted deterministic problem (`\label{eq.4}`, whose minimum is `x = 3 / 2`). Under
continuity and strict coordinatewise monotonicity (or monotonicity), the full equivalence holds
(`isChanceConstrainedOpt_iff_detQuantile_of_strictMono`); in particular, for posynomial geometric
programs (`\label{eq.2}` to `\label{eq.5}`), continuity in the uncertain coefficients holds
automatically (`isUncertainGPOpt_iff_detEquivalentGP`).
-/

@[expose] public section

open Set BigOperators

namespace Papers.arxiv_2302_01710

/-! ### 1. Multivariate Operational Law and Chance-Constrained Optimization -/

section OperationalLaw

/-- Vector of marginal quantile inverses `(invUD (uncertaintyDist M (ξ i)) γ)_{i : ι}` for a
family of uncertain variables `ξ : ι → Γ → ℝ`. -/
noncomputable def invUDVec {ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ) (γ : ℝ) : ι → ℝ :=
  fun i ↦ invUD (uncertaintyDist M (ξ i)) γ

/-- Definitional unfolding of `invUDVec`. -/
theorem invUDVec_def {ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ) (γ : ℝ) :
    invUDVec M ξ γ = fun i ↦ invUD (uncertaintyDist M (ξ i)) γ := by rfl

@[simp, grind =]
theorem invUDVec_apply {ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ) (γ : ℝ) (i : ι) :
    invUDVec M ξ γ i = invUD (uncertaintyDist M (ξ i)) γ := by rfl

/-- Any continuous function `g : (ι → ℝ) → ℝ` that is strictly increasing under componentwise strict
inequality `(∀ i, u i < v i) → g u < g v` is monotone on `ι → ℝ`. -/
theorem monotone_of_continuous_of_strictMono_pi {ι : Type*} {g : (ι → ℝ) → ℝ}
    (hg_cont : Continuous g) (hg_strict : ∀ u v : ι → ℝ, (∀ i, u i < v i) → g u < g v) :
    Monotone g := by
  intro u v huv
  have htend_arg : Filter.Tendsto (fun n : ℕ ↦ fun i : ι ↦ v i + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds v) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_val : Filter.Tendsto (fun n : ℕ ↦ g (fun i : ι ↦ v i + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (g v)) :=
    (hg_cont.continuousAt.tendsto).comp htend_arg
  refine ge_of_tendsto htend_val (Filter.Eventually.of_forall fun n ↦ ?_)
  have hlt : g u < g (fun i : ι ↦ v i + 1 / ((n : ℝ) + 1)) :=
    hg_strict u (fun i ↦ v i + 1 / ((n : ℝ) + 1)) fun i ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [huv i]
  exact hlt.le

/-- **Lower-tail operational law (chance-constraint equivalence)**: for independent measurable
uncertain variables `ξ : ι → Γ → ℝ` with regular marginal distributions over a nonempty finite index
type `ι`, a continuous monotone function `g : (ι → ℝ) → ℝ`, any `r : ℝ`, and any `γ ∈ (0, 1)`,
`γ ≤ M {ω | g (fun i ↦ ξ i ω) ≤ r} ↔ g (invUDVec M ξ γ) ≤ r`. -/
theorem chanceConstrained_le_iff_invUD {ι Γ : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Γ]
    {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : ι → Γ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (r : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    γ ≤ M {ω | g (fun i ↦ ξ i ω) ≤ r} ↔ g (invUDVec M ξ γ) ≤ r := by
  have : Countable ι := Finite.to_countable
  have hξ_pi : Measurable (fun ω (i : ι) ↦ ξ i ω) := measurable_pi_iff.mpr hξ
  have hgξ_meas : MeasurableSet {ω | g (fun i ↦ ξ i ω) ≤ r} :=
    (hg_cont.measurable.comp hξ_pi) measurableSet_Iic
  constructor
  · intro hle
    by_contra! hr_lt
    let ψ : ℝ → ℝ := fun β ↦ g (invUDVec M ξ β)
    have hinv_cont : ContinuousOn (fun β ↦ invUDVec M ξ β) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun i ↦
        (hreg i).continuousOn_invUD (uncertaintyDist_mem_Icc (hξ i))
    have hψ_cont : ContinuousWithinAt ψ (Set.Ioo (0 : ℝ) 1) γ :=
      (hg_cont.continuousAt.comp_continuousWithinAt (hinv_cont γ hγ))
    rcases Metric.continuousWithinAt_iff.mp hψ_cont (ψ γ - r) (sub_pos.mpr hr_lt) with
      ⟨δ, hδ_pos, hδ_close⟩
    let β : ℝ := max (γ / 2) (γ - δ / 2)
    have hβ_lt_γ : β < γ := max_lt (by linarith [hγ.1]) (by linarith)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by linarith [hγ.1]) (le_max_left _ _)
    have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ_lt_γ.trans hγ.2⟩
    have hβ_dist : dist β γ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_lt_γ)]
      have hge : γ - δ / 2 ≤ β := le_max_right _ _
      linarith
    have hψβ_dist : dist (ψ β) (ψ γ) < ψ γ - r := hδ_close hβ_mem hβ_dist
    rw [Real.dist_eq] at hψβ_dist
    have hr_lt_ψβ : r < ψ β := by linarith [(abs_lt.mp hψβ_dist).1]
    let A : Set Γ := ⋂ i : ι, {ω | invUDVec M ξ β i ≤ ξ i ω}
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iInter fun i ↦ (hξ i) measurableSet_Ici
    have hsub : {ω | g (fun i ↦ ξ i ω) ≤ r} ⊆ Aᶜ := by
      intro ω hω hωA
      have hcoord : ∀ i, invUDVec M ξ β i ≤ ξ i ω := fun i ↦
        Set.mem_iInter.mp hωA i
      have hle_g : ψ β ≤ g (fun i ↦ ξ i ω) := hg_mono hcoord
      exact (not_lt_of_ge (hle_g.trans hω)) hr_lt_ψβ
    have hindA : M A = ⨅ i : ι, M {ω | invUDVec M ξ β i ≤ ξ i ω} := by
      simpa [A, Set.mem_Ici] using
        hind (fun i ↦ Set.Ici (invUDVec M ξ β i)) (fun _ ↦ measurableSet_Ici)
    have hcoord_val : ∀ i : ι, M {ω | invUDVec M ξ β i ≤ ξ i ω} = 1 - β := fun i ↦ by
      rw [measure_ge_eq_one_sub_uncertaintyDist (hξ i) (hreg i),
        invUDVec_apply, (hreg i).apply_invUD (uncertaintyDist_mem_Icc (hξ i)) hβ_mem]
    have hMA : M A = 1 - β := by
      rw [hindA]
      simp_rw [hcoord_val, ciInf_const]
    have hMAc : M Aᶜ = β := by
      rw [IsUncertainMeasure.compl_eq_one_sub (M := M) hA_meas, hMA]
      ring
    have hle_β : M {ω | g (fun i ↦ ξ i ω) ≤ r} ≤ β :=
      (IsUncertainMeasure.mono hgξ_meas hA_meas.compl hsub).trans_eq hMAc
    linarith
  · intro hg_le
    let A : Set Γ := ⋂ i : ι, {ω | ξ i ω ≤ invUDVec M ξ γ i}
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iInter fun i ↦ (hξ i) measurableSet_Iic
    have hsub : A ⊆ {ω | g (fun i ↦ ξ i ω) ≤ r} := fun ω hω ↦
      (hg_mono (fun i ↦ Set.mem_iInter.mp hω i)).trans hg_le
    have hindA : M A = ⨅ i : ι, M {ω | ξ i ω ≤ invUDVec M ξ γ i} := by
      simpa [A, Set.mem_Iic] using
        hind (fun i ↦ Set.Iic (invUDVec M ξ γ i)) (fun _ ↦ measurableSet_Iic)
    have hcoord_val : ∀ i : ι, M {ω | ξ i ω ≤ invUDVec M ξ γ i} = γ := fun i ↦ by
      rw [← uncertaintyDist_apply M (ξ i), invUDVec_apply,
        (hreg i).apply_invUD (uncertaintyDist_mem_Icc (hξ i)) hγ]
    have hMA : M A = γ := by
      rw [hindA]
      simp_rw [hcoord_val, ciInf_const]
    exact hMA ▸ IsUncertainMeasure.mono hA_meas hgξ_meas hsub

/-- **Upper-tail operational law**: for independent measurable regular uncertain variables
`ξ : ι → Γ → ℝ`, continuous monotone `g : (ι → ℝ) → ℝ`, `r : ℝ`, and `α ∈ (0, 1)`,
`α ≤ M {ω | r ≤ g (fun i ↦ ξ i ω)} ↔ r ≤ g (invUDVec M ξ (1 - α))`. -/
theorem le_measure_ge_iff_invUD_one_sub {ι Γ : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Γ]
    {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : ι → Γ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (r : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α ≤ M {ω | r ≤ g (fun i ↦ ξ i ω)} ↔ r ≤ g (invUDVec M ξ (1 - α)) := by
  have : Countable ι := Finite.to_countable
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hξ_pi : Measurable (fun ω (i : ι) ↦ ξ i ω) := measurable_pi_iff.mpr hξ
  have hgξ_meas : MeasurableSet {ω | r ≤ g (fun i ↦ ξ i ω)} :=
    (hg_cont.measurable.comp hξ_pi) measurableSet_Ici
  constructor
  · intro hle
    by_contra! hlt_r
    let ψ : ℝ → ℝ := fun β ↦ g (invUDVec M ξ β)
    have hinv_cont : ContinuousOn (fun β ↦ invUDVec M ξ β) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun i ↦
        (hreg i).continuousOn_invUD (uncertaintyDist_mem_Icc (hξ i))
    have hψ_cont : ContinuousWithinAt ψ (Set.Ioo (0 : ℝ) 1) (1 - α) :=
      hg_cont.continuousAt.comp_continuousWithinAt (hinv_cont (1 - α) h1α)
    rcases Metric.continuousWithinAt_iff.mp hψ_cont (r - ψ (1 - α)) (sub_pos.mpr hlt_r) with
      ⟨δ, hδ_pos, hδ_close⟩
    let β : ℝ := min ((1 - α + 1) / 2) (1 - α + δ / 2)
    have h1α_lt_β : 1 - α < β := lt_min (by linarith [hα.1]) (by linarith)
    have hβ_lt1 : β < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hα.1])
    have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1α.1.trans h1α_lt_β, hβ_lt1⟩
    have hβ_dist : dist β (1 - α) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1α_lt_β)]
      have hle_b : β ≤ 1 - α + δ / 2 := min_le_right _ _
      linarith
    have hψβ_dist : dist (ψ β) (ψ (1 - α)) < r - ψ (1 - α) := hδ_close hβ_mem hβ_dist
    rw [Real.dist_eq] at hψβ_dist
    have hψβ_lt_r : ψ β < r := by linarith [(abs_lt.mp hψβ_dist).2]
    let A : Set Γ := ⋂ i : ι, {ω | ξ i ω ≤ invUDVec M ξ β i}
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iInter fun i ↦ (hξ i) measurableSet_Iic
    have hsub : {ω | r ≤ g (fun i ↦ ξ i ω)} ⊆ Aᶜ := by
      intro ω hω hωA
      have hcoord : ∀ i, ξ i ω ≤ invUDVec M ξ β i := fun i ↦
        Set.mem_iInter.mp hωA i
      have hle_g : g (fun i ↦ ξ i ω) ≤ ψ β := hg_mono hcoord
      exact (not_lt_of_ge (hω.trans hle_g)) hψβ_lt_r
    have hindA : M A = ⨅ i : ι, M {ω | ξ i ω ≤ invUDVec M ξ β i} := by
      simpa [A, Set.mem_Iic] using
        hind (fun i ↦ Set.Iic (invUDVec M ξ β i)) (fun _ ↦ measurableSet_Iic)
    have hcoord_val : ∀ i : ι, M {ω | ξ i ω ≤ invUDVec M ξ β i} = β := fun i ↦ by
      rw [← uncertaintyDist_apply M (ξ i), invUDVec_apply,
        (hreg i).apply_invUD (uncertaintyDist_mem_Icc (hξ i)) hβ_mem]
    have hMA : M A = β := by
      rw [hindA]
      simp_rw [hcoord_val, ciInf_const]
    have hMAc : M Aᶜ = 1 - β := by
      rw [IsUncertainMeasure.compl_eq_one_sub (M := M) hA_meas, hMA]
    have hle_1β : M {ω | r ≤ g (fun i ↦ ξ i ω)} ≤ 1 - β :=
      (IsUncertainMeasure.mono hgξ_meas hA_meas.compl hsub).trans_eq hMAc
    linarith
  · intro hr_le
    let A : Set Γ := ⋂ i : ι, {ω | invUDVec M ξ (1 - α) i ≤ ξ i ω}
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iInter fun i ↦ (hξ i) measurableSet_Ici
    have hsub : A ⊆ {ω | r ≤ g (fun i ↦ ξ i ω)} := fun ω hω ↦
      hr_le.trans (hg_mono (fun i ↦ Set.mem_iInter.mp hω i))
    have hindA : M A = ⨅ i : ι, M {ω | invUDVec M ξ (1 - α) i ≤ ξ i ω} := by
      simpa [A, Set.mem_Ici] using
        hind (fun i ↦ Set.Ici (invUDVec M ξ (1 - α) i)) (fun _ ↦ measurableSet_Ici)
    have hcoord_val : ∀ i : ι, M {ω | invUDVec M ξ (1 - α) i ≤ ξ i ω} = α := fun i ↦ by
      rw [measure_ge_eq_one_sub_uncertaintyDist (hξ i) (hreg i), invUDVec_apply,
        (hreg i).apply_invUD (uncertaintyDist_mem_Icc (hξ i)) h1α]
      ring
    have hMA : M A = α := by
      rw [hindA]
      simp_rw [hcoord_val, ciInf_const]
    exact hMA ▸ IsUncertainMeasure.mono hA_meas hgξ_meas hsub

private lemma integral_Ioo_indicator_le_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in Set.Ioo (0 : ℝ) 1, (if γ ≤ t then (1 : ℝ) else 0)) = t := by
  have hset : (fun γ : ℝ ↦ if γ ≤ t then (1 : ℝ) else 0) =
      (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext γ; rw [Set.indicator_apply]; rfl
  rw [hset, MeasureTheory.integral_indicator measurableSet_Iic, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Iic]
  by_cases ht1 : t = 1
  · have hinter : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext γ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, ht1]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.le, h1, h2⟩⟩
    rw [hinter, Real.volume_real_Ioo, ht1]; norm_num
  · have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hinter : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) t := by
      ext γ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨hb, ha⟩, fun ⟨hb, ha⟩ ↦ ⟨ha, hb, lt_of_le_of_lt ha hlt1⟩⟩
    rw [hinter, Real.volume_real_Ioc, sub_zero, max_eq_left ht.1]

private lemma integral_Ioo_one_sub_indicator_le_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in Set.Ioo (0 : ℝ) 1, (if 1 - γ ≤ t then (1 : ℝ) else 0)) = t := by
  have hcomp :
      (∫ γ in Set.Ioo (0 : ℝ) 1, (if 1 - γ ≤ t then (1 : ℝ) else 0)) =
        ∫ γ in (0 : ℝ)..1, (if 1 - γ ≤ t then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hcomp, intervalIntegral.integral_comp_sub_left (fun γ ↦ if γ ≤ t then (1 : ℝ) else 0) 1,
    sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_Ioo_indicator_le_eq ht

/-- **Expected-value operational law over `(0, 1)`**: for independent measurable regular uncertain
variables `ξ : ι → Γ → ℝ` over a nonempty finite index type `ι` and a continuous monotone function
`g : (ι → ℝ) → ℝ` such that `γ ↦ g (invUDVec M ξ γ)` is integrable on `(0, 1)`,
`expectedVal M (fun ω ↦ g (fun i ↦ ξ i ω)) = ∫ γ in Set.Ioo 0 1, g (invUDVec M ξ γ)`. -/
theorem expectedVal_comp_eq_integral_invUD {ι Γ : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Γ]
    {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : ι → Γ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hint : MeasureTheory.IntegrableOn (fun γ ↦ g (invUDVec M ξ γ)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume) :
    expectedVal M (fun ω ↦ g (fun i ↦ ξ i ω)) =
      ∫ γ in Set.Ioo (0 : ℝ) 1, g (invUDVec M ξ γ) := by
  let ψ : ℝ → ℝ := fun γ ↦ g (invUDVec M ξ γ)
  have hξ_pi : Measurable (fun ω (i : ι) ↦ ξ i ω) := measurable_pi_iff.mpr hξ
  have hgξ_meas : Measurable (fun ω ↦ g (fun i ↦ ξ i ω)) := hg_cont.measurable.comp hξ_pi
  have hinv_cont : ContinuousOn (fun β ↦ invUDVec M ξ β) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun i ↦
      (hreg i).continuousOn_invUD (uncertaintyDist_mem_Icc (hξ i))
  have hψ_cont : ContinuousOn ψ (Set.Ioo (0 : ℝ) 1) := hg_cont.comp_continuousOn hinv_cont
  have hψ_aem : AEMeasurable ψ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hψ_cont.aemeasurable measurableSet_Ioo
  let ψm : ℝ → ℝ := hψ_aem.mk ψ
  have hψ_ae : ψ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ψm :=
    hψ_aem.ae_eq_mk
  have hψm_meas : Measurable ψm := hψ_aem.measurable_mk
  let μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  let νpos := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ ψm p.1 then 1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le measurable_snd (hψm_meas.comp measurable_fst))
      measurable_const measurable_const
  have hslice_γ : ∀ᵐ γ ∂μ, (∫ r, F (γ, r) ∂νpos) = max (ψ γ) 0 := by
    filter_upwards [hψ_ae] with γ hγ_eq
    have hset : (fun r : ℝ ↦ F (γ, r)) = (Set.Iic (ψm γ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; dsimp [F]; simp only [Set.indicator_apply, Set.mem_Iic]
    rw [hset, MeasureTheory.integral_indicator measurableSet_Iic, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Iic,
      Set.Iic_inter_Ici, Real.volume_real_Icc, sub_zero, hγ_eq]
  have hF_int : MeasureTheory.Integrable F (μ.prod νpos) := by
    refine (MeasureTheory.integrable_prod_iff hF_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with γ
      have hset : (fun r : ℝ ↦ F (γ, r)) = (Set.Iic (ψm γ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext r; dsimp [F]; simp only [Set.indicator_apply, Set.mem_Iic]
      rw [hset, MeasureTheory.integrable_indicator_iff measurableSet_Iic]
      refine MeasureTheory.integrableOn_const ?_
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ici,
        Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    · have hint_max : MeasureTheory.Integrable (fun γ ↦ max (ψ γ) 0) μ :=
        hint.integrable.sup (MeasureTheory.integrable_zero _ _ _)
      refine hint_max.congr ?_
      filter_upwards [hslice_γ] with γ hγ_s
      have hnorm : (∫ r, ‖F (γ, r)‖ ∂νpos) = ∫ r, F (γ, r) ∂νpos := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp [F]; split_ifs <;> simp
      rw [hnorm, hγ_s]
  have hslice_r_pos : ∀ r : ℝ, (∫ γ, F (γ, r) ∂μ) = M {ω | r ≤ g (fun i ↦ ξ i ω)} := by
    intro r
    have h1 : (fun γ ↦ F (γ, r)) =ᵐ[μ] (fun γ ↦ if r ≤ ψ γ then (1 : ℝ) else 0) := by
      filter_upwards [hψ_ae] with γ hγ_eq
      dsimp [F]; rw [hγ_eq]
    have h2 : (fun γ ↦ if r ≤ ψ γ then (1 : ℝ) else 0) =ᵐ[μ]
        (fun γ ↦ if 1 - γ ≤ M {ω | r ≤ g (fun i ↦ ξ i ω)} then (1 : ℝ) else 0) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
      have h1γ : 1 - γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
      have heq := le_measure_ge_iff_invUD_one_sub hξ hind hreg hg_cont hg_mono r h1γ
      have hψ_eq : ψ γ = g (invUDVec M ξ (1 - (1 - γ))) := by simp [ψ]
      by_cases hcond : r ≤ ψ γ
      · have hcond' : 1 - γ ≤ M {ω | r ≤ g (fun i ↦ ξ i ω)} :=
          heq.mpr (hψ_eq ▸ hcond)
        simp [hcond, hcond']
      · have hcond' : ¬ 1 - γ ≤ M {ω | r ≤ g (fun i ↦ ξ i ω)} := fun hy ↦
          hcond (hψ_eq.symm ▸ heq.mp hy)
        simp [hcond, hcond']
    rw [MeasureTheory.integral_congr_ae (h1.trans h2)]
    exact integral_Ioo_one_sub_indicator_le_eq
      (IsUncertainMeasure.mem_Icc (hgξ_meas measurableSet_Ici))
  have hpos_part : (∫ r in Set.Ici (0 : ℝ), M {ω | r ≤ g (fun i ↦ ξ i ω)}) =
      ∫ γ in Set.Ioo (0 : ℝ) 1, max (ψ γ) 0 := by
    calc (∫ r in Set.Ici (0 : ℝ), M {ω | r ≤ g (fun i ↦ ξ i ω)})
      _ = ∫ r, (∫ γ, F (γ, r) ∂μ) ∂νpos := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
          exact (hslice_r_pos r).symm
      _ = ∫ γ, (∫ r, F (γ, r) ∂νpos) ∂μ := (MeasureTheory.integral_integral_swap hF_int).symm
      _ = ∫ γ in Set.Ioo (0 : ℝ) 1, max (ψ γ) 0 :=
          MeasureTheory.integral_congr_ae hslice_γ
  let νneg := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  let G : ℝ × ℝ → ℝ := fun p ↦ if ψm p.1 ≤ p.2 then 1 else 0
  have hG_meas : Measurable G :=
    Measurable.ite (measurableSet_le (hψm_meas.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have hslice_γ_neg : ∀ᵐ γ ∂μ, (∫ r, G (γ, r) ∂νneg) = max (-ψ γ) 0 := by
    filter_upwards [hψ_ae] with γ hγ_eq
    have hset : (fun r : ℝ ↦ G (γ, r)) = (Set.Ici (ψm γ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; dsimp [G]; simp only [Set.indicator_apply, Set.mem_Ici]
    rw [hset, MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Ici,
      Set.Ici_inter_Iic, Real.volume_real_Icc, zero_sub, hγ_eq]
  have hG_int : MeasureTheory.Integrable G (μ.prod νneg) := by
    refine (MeasureTheory.integrable_prod_iff hG_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with γ
      have hset : (fun r : ℝ ↦ G (γ, r)) = (Set.Ici (ψm γ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext r; dsimp [G]; simp only [Set.indicator_apply, Set.mem_Ici]
      rw [hset, MeasureTheory.integrable_indicator_iff measurableSet_Ici]
      refine MeasureTheory.integrableOn_const ?_
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ici, Set.Ici_inter_Iic,
        Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    · have hint_max : MeasureTheory.Integrable (fun γ ↦ max (-ψ γ) 0) μ :=
        hint.integrable.neg.sup (MeasureTheory.integrable_zero _ _ _)
      refine hint_max.congr ?_
      filter_upwards [hslice_γ_neg] with γ hγ_s
      have hnorm : (∫ r, ‖G (γ, r)‖ ∂νneg) = ∫ r, G (γ, r) ∂νneg := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp [G]; split_ifs <;> simp
      rw [hnorm, hγ_s]
  have hslice_r_neg : ∀ r : ℝ, (∫ γ, G (γ, r) ∂μ) = M {ω | g (fun i ↦ ξ i ω) ≤ r} := by
    intro r
    have h1 : (fun γ ↦ G (γ, r)) =ᵐ[μ] (fun γ ↦ if ψ γ ≤ r then (1 : ℝ) else 0) := by
      filter_upwards [hψ_ae] with γ hγ_eq
      dsimp [G]; rw [hγ_eq]
    have h2 : (fun γ ↦ if ψ γ ≤ r then (1 : ℝ) else 0) =ᵐ[μ]
        (fun γ ↦ if γ ≤ M {ω | g (fun i ↦ ξ i ω) ≤ r} then (1 : ℝ) else 0) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with γ hγ
      have heq := chanceConstrained_le_iff_invUD hξ hind hreg hg_cont hg_mono r hγ
      by_cases hcond : ψ γ ≤ r
      · have hcond' : γ ≤ M {ω | g (fun i ↦ ξ i ω) ≤ r} := heq.mpr hcond
        simp [hcond, hcond']
      · have hcond' : ¬ γ ≤ M {ω | g (fun i ↦ ξ i ω) ≤ r} := fun hy ↦ hcond (heq.mp hy)
        simp [hcond, hcond']
    rw [MeasureTheory.integral_congr_ae (h1.trans h2)]
    exact integral_Ioo_indicator_le_eq (IsUncertainMeasure.mem_Icc (hgξ_meas measurableSet_Iic))
  have hneg_part : (∫ r in Set.Iic (0 : ℝ), M {ω | g (fun i ↦ ξ i ω) ≤ r}) =
      ∫ γ in Set.Ioo (0 : ℝ) 1, max (-ψ γ) 0 := by
    calc (∫ r in Set.Iic (0 : ℝ), M {ω | g (fun i ↦ ξ i ω) ≤ r})
      _ = ∫ r, (∫ γ, G (γ, r) ∂μ) ∂νneg := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
          exact (hslice_r_neg r).symm
      _ = ∫ γ, (∫ r, G (γ, r) ∂νneg) ∂μ := (MeasureTheory.integral_integral_swap hG_int).symm
      _ = ∫ γ in Set.Ioo (0 : ℝ) 1, max (-ψ γ) 0 :=
          MeasureTheory.integral_congr_ae hslice_γ_neg
  rw [expectedVal_apply, hpos_part, hneg_part]
  have hint1 : MeasureTheory.IntegrableOn (fun γ ↦ max (ψ γ) 0)
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    hint.integrable.sup (MeasureTheory.integrable_zero _ _ _)
  have hint2 : MeasureTheory.IntegrableOn (fun γ ↦ max (-ψ γ) 0)
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    hint.integrable.neg.sup (MeasureTheory.integrable_zero _ _ _)
  rw [← MeasureTheory.integral_sub hint1 hint2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rcases le_total 0 (ψ γ) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h0, max_eq_left (by linarith)]; ring

/-- **Expected-value operational law (interval integral form)**: under the assumptions of
`expectedVal_comp_eq_integral_invUD`,
`expectedVal M (fun ω ↦ g (fun i ↦ ξ i ω)) = ∫ γ in (0 : ℝ)..1, g (invUDVec M ξ γ)`. -/
theorem expectedVal_comp_eq_intervalIntegral_invUD {ι Γ : Type*} [Finite ι] [Nonempty ι]
    [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : ι → Γ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hint : MeasureTheory.IntegrableOn (fun γ ↦ g (invUDVec M ξ γ)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume) :
    expectedVal M (fun ω ↦ g (fun i ↦ ξ i ω)) =
      ∫ γ in (0 : ℝ)..1, g (invUDVec M ξ γ) := by
  rw [expectedVal_comp_eq_integral_invUD hξ hind hreg hg_cont hg_mono hint,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

section ChanceConstrainedOptimization

/-- Feasibility predicate for the chance-constrained uncertain optimization problem: `x ∈ X` and
each uncertain constraint `f k x (fun i ↦ ξ i ω) ≤ 0` holds with uncertain measure at least `γ`. -/
def IsChanceConstrainedFeasible {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ) (x : αDec) : Prop :=
  x ∈ X ∧ ∀ k : κ, γ ≤ M {ω | f k x (fun i ↦ ξ i ω) ≤ 0}

theorem isChanceConstrainedFeasible_def {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ) (x : αDec) :
    IsChanceConstrainedFeasible M ξ X f γ x =
      (x ∈ X ∧ ∀ k : κ, γ ≤ M {ω | f k x (fun i ↦ ξ i ω) ≤ 0}) := by rfl

@[simp, grind =]
theorem isChanceConstrainedFeasible_iff {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ) (x : αDec) :
    IsChanceConstrainedFeasible M ξ X f γ x ↔
      x ∈ X ∧ ∀ k : κ, γ ≤ M {ω | f k x (fun i ↦ ξ i ω) ≤ 0} := by rfl

/-- Global optimality predicate for the chance-constrained uncertain optimization problem
minimizing `expectedVal M (fun ω ↦ f₀ x (fun i ↦ ξ i ω))` over `IsChanceConstrainedFeasible`. -/
def IsChanceConstrainedOpt {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f₀ : αDec → (ι → ℝ) → ℝ) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ)
    (x : αDec) : Prop :=
  IsChanceConstrainedFeasible M ξ X f γ x ∧
    ∀ x', IsChanceConstrainedFeasible M ξ X f γ x' →
      expectedVal M (fun ω ↦ f₀ x (fun i ↦ ξ i ω)) ≤
        expectedVal M (fun ω ↦ f₀ x' (fun i ↦ ξ i ω))

theorem isChanceConstrainedOpt_def {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f₀ : αDec → (ι → ℝ) → ℝ) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ)
    (x : αDec) :
    IsChanceConstrainedOpt M ξ X f₀ f γ x =
      (IsChanceConstrainedFeasible M ξ X f γ x ∧
        ∀ x', IsChanceConstrainedFeasible M ξ X f γ x' →
          expectedVal M (fun ω ↦ f₀ x (fun i ↦ ξ i ω)) ≤
            expectedVal M (fun ω ↦ f₀ x' (fun i ↦ ξ i ω))) := by rfl

@[simp, grind =]
theorem isChanceConstrainedOpt_iff {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f₀ : αDec → (ι → ℝ) → ℝ) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ)
    (x : αDec) :
    IsChanceConstrainedOpt M ξ X f₀ f γ x ↔
      IsChanceConstrainedFeasible M ξ X f γ x ∧
        ∀ x', IsChanceConstrainedFeasible M ξ X f γ x' →
          expectedVal M (fun ω ↦ f₀ x (fun i ↦ ξ i ω)) ≤
            expectedVal M (fun ω ↦ f₀ x' (fun i ↦ ξ i ω)) := by rfl

/-- Feasibility predicate for the quantile-substituted deterministic equivalent of the
chance-constrained uncertain optimization problem: `x ∈ X` and `f k x (invUDVec M ξ γ) ≤ 0`. -/
def IsDetQuantileFeasible {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ) (x : αDec) : Prop :=
  x ∈ X ∧ ∀ k : κ, f k x (invUDVec M ξ γ) ≤ 0

theorem isDetQuantileFeasible_def {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ) (x : αDec) :
    IsDetQuantileFeasible M ξ X f γ x =
      (x ∈ X ∧ ∀ k : κ, f k x (invUDVec M ξ γ) ≤ 0) := by rfl

@[simp, grind =]
theorem isDetQuantileFeasible_iff {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ) (x : αDec) :
    IsDetQuantileFeasible M ξ X f γ x ↔
      x ∈ X ∧ ∀ k : κ, f k x (invUDVec M ξ γ) ≤ 0 := by rfl

/-- Global optimality predicate for the quantile-substituted deterministic equivalent problem
minimizing `∫ τ in (0 : ℝ)..1, f₀ x (invUDVec M ξ τ)` over `IsDetQuantileFeasible`. -/
noncomputable def IsDetQuantileOpt {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f₀ : αDec → (ι → ℝ) → ℝ) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ)
    (x : αDec) : Prop :=
  IsDetQuantileFeasible M ξ X f γ x ∧
    ∀ x', IsDetQuantileFeasible M ξ X f γ x' →
      (∫ τ in (0 : ℝ)..1, f₀ x (invUDVec M ξ τ)) ≤
        ∫ τ in (0 : ℝ)..1, f₀ x' (invUDVec M ξ τ)

theorem isDetQuantileOpt_def {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f₀ : αDec → (ι → ℝ) → ℝ) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ)
    (x : αDec) :
    IsDetQuantileOpt M ξ X f₀ f γ x =
      (IsDetQuantileFeasible M ξ X f γ x ∧
        ∀ x', IsDetQuantileFeasible M ξ X f γ x' →
          (∫ τ in (0 : ℝ)..1, f₀ x (invUDVec M ξ τ)) ≤
            ∫ τ in (0 : ℝ)..1, f₀ x' (invUDVec M ξ τ)) := by rfl

@[simp, grind =]
theorem isDetQuantileOpt_iff {αDec κ ι Γ : Type*} (M : Set Γ → ℝ) (ξ : ι → Γ → ℝ)
    (X : Set αDec) (f₀ : αDec → (ι → ℝ) → ℝ) (f : κ → αDec → (ι → ℝ) → ℝ) (γ : ℝ)
    (x : αDec) :
    IsDetQuantileOpt M ξ X f₀ f γ x ↔
      IsDetQuantileFeasible M ξ X f γ x ∧
        ∀ x', IsDetQuantileFeasible M ξ X f γ x' →
          (∫ τ in (0 : ℝ)..1, f₀ x (invUDVec M ξ τ)) ≤
            ∫ τ in (0 : ℝ)..1, f₀ x' (invUDVec M ξ τ) := by rfl

/-- Feasibility equivalence between the chance-constrained problem and its quantile-substituted
deterministic form for continuous monotone constraint functions. -/
theorem isChanceConstrainedFeasible_iff_detQuantile {αDec κ ι Γ : Type*} [Finite ι] [Nonempty ι]
    [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : ι → Γ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {X : Set αDec} {f : κ → αDec → (ι → ℝ) → ℝ}
    (hf_cont : ∀ k, ∀ x ∈ X, Continuous (f k x))
    (hf_mono : ∀ k, ∀ x ∈ X, Monotone (f k x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (x : αDec) :
    IsChanceConstrainedFeasible M ξ X f γ x ↔ IsDetQuantileFeasible M ξ X f γ x := by
  simp only [isChanceConstrainedFeasible_iff, isDetQuantileFeasible_iff]
  refine and_congr_right fun hx ↦ forall_congr' fun k ↦ ?_
  exact chanceConstrained_le_iff_invUD hξ hind hreg (hf_cont k x hx) (hf_mono k x hx) 0 hγ

/-- **Optimality equivalence (monotone continuous form)**: under continuity and monotonicity in `ξ`
together with integrability of `τ ↦ f₀ x (invUDVec M ξ τ)` on `(0, 1)`, global optima of the
chance-constrained problem coincide with global optima of the quantile-substituted deterministic
problem. -/
theorem isChanceConstrainedOpt_iff_detQuantile {αDec κ ι Γ : Type*} [Finite ι] [Nonempty ι]
    [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : ι → Γ → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {X : Set αDec} {f₀ : αDec → (ι → ℝ) → ℝ} {f : κ → αDec → (ι → ℝ) → ℝ}
    (hf₀_cont : ∀ x ∈ X, Continuous (f₀ x)) (hf₀_mono : ∀ x ∈ X, Monotone (f₀ x))
    (hf₀_int : ∀ x ∈ X, MeasureTheory.IntegrableOn (fun τ ↦ f₀ x (invUDVec M ξ τ))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hf_cont : ∀ k, ∀ x ∈ X, Continuous (f k x))
    (hf_mono : ∀ k, ∀ x ∈ X, Monotone (f k x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (x : αDec) :
    IsChanceConstrainedOpt M ξ X f₀ f γ x ↔ IsDetQuantileOpt M ξ X f₀ f γ x := by
  have hfeas : ∀ y, IsChanceConstrainedFeasible M ξ X f γ y ↔ IsDetQuantileFeasible M ξ X f γ y :=
    fun y ↦ isChanceConstrainedFeasible_iff_detQuantile hξ hind hreg hf_cont hf_mono hγ y
  simp only [isChanceConstrainedOpt_iff, isDetQuantileOpt_iff]
  refine ⟨fun ⟨hfx, hmin⟩ ↦ ⟨(hfeas x).mp hfx, fun x' hx' ↦ ?_⟩,
      fun ⟨hfx, hmin⟩ ↦ ⟨(hfeas x).mpr hfx, fun x' hx' ↦ ?_⟩⟩
  · have hfx' : IsChanceConstrainedFeasible M ξ X f γ x' := (hfeas x').mpr hx'
    have hx_ev := expectedVal_comp_eq_intervalIntegral_invUD hξ hind hreg
      (hf₀_cont x hfx.1) (hf₀_mono x hfx.1) (hf₀_int x hfx.1)
    have hx'_ev := expectedVal_comp_eq_intervalIntegral_invUD hξ hind hreg
      (hf₀_cont x' hx'.1) (hf₀_mono x' hx'.1) (hf₀_int x' hx'.1)
    rw [← hx_ev, ← hx'_ev]
    exact hmin x' hfx'
  · have hfx' : IsDetQuantileFeasible M ξ X f γ x' := (hfeas x').mp hx'
    have hx_ev := expectedVal_comp_eq_intervalIntegral_invUD hξ hind hreg
      (hf₀_cont x hfx.1) (hf₀_mono x hfx.1) (hf₀_int x hfx.1)
    have hx'_ev := expectedVal_comp_eq_intervalIntegral_invUD hξ hind hreg
      (hf₀_cont x' hx'.1) (hf₀_mono x' hx'.1) (hf₀_int x' hx'.1)
    rw [hx_ev, hx'_ev]
    exact hmin x' hfx'

/-- **Chance-constrained deterministic equivalence (strictly increasing continuous form)**: if
`f₀ x` and `f k x` are continuous and strictly increasing with respect to coordinatewise strict
inequalities `(∀ i, u i < v i) → ...` for every `x ∈ X`, and `τ ↦ f₀ x (invUDVec M ξ τ)` is
integrable on `(0, 1)`, then the chance-constrained optimization problem is equivalent to its
deterministic quantile form. -/
theorem isChanceConstrainedOpt_iff_detQuantile_of_strictMono {αDec κ ι Γ : Type*}
    [Finite ι] [Nonempty ι] [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M]
    {ξ : ι → Γ → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : IsUncertainIndependent M ξ)
    (hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)))
    {X : Set αDec} {f₀ : αDec → (ι → ℝ) → ℝ} {f : κ → αDec → (ι → ℝ) → ℝ}
    (hf₀_cont : ∀ x ∈ X, Continuous (f₀ x))
    (hf₀_strict : ∀ x ∈ X, ∀ u v : ι → ℝ, (∀ i, u i < v i) → f₀ x u < f₀ x v)
    (hf₀_int : ∀ x ∈ X, MeasureTheory.IntegrableOn (fun τ ↦ f₀ x (invUDVec M ξ τ))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hf_cont : ∀ k, ∀ x ∈ X, Continuous (f k x))
    (hf_strict : ∀ k, ∀ x ∈ X, ∀ u v : ι → ℝ, (∀ i, u i < v i) → f k x u < f k x v)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (x : αDec) :
    IsChanceConstrainedOpt M ξ X f₀ f γ x ↔ IsDetQuantileOpt M ξ X f₀ f γ x :=
  isChanceConstrainedOpt_iff_detQuantile hξ hind hreg hf₀_cont
    (fun x hx ↦ monotone_of_continuous_of_strictMono_pi (hf₀_cont x hx) (hf₀_strict x hx))
    hf₀_int hf_cont
    (fun k x hx ↦ monotone_of_continuous_of_strictMono_pi (hf_cont k x hx) (hf_strict k x hx))
    hγ x

end ChanceConstrainedOptimization

end OperationalLaw

/-! ### 2. Sharpness Counterexample Without Continuity -/

section Theorem12Counterexample

/-- Linear uncertainty distribution on `[0, 1]`, clamped to `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_def (x : ℝ) : clamp01 x = max 0 (min 1 x) := by rfl

@[simp, grind =]
theorem clamp01_apply (x : ℝ) : clamp01 x = max 0 (min 1 x) := by rfl

theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem monotone_clamp01 : Monotone clamp01 := by
  intro x y hxy; exact max_le_max_left 0 (min_le_min_left 1 hxy)

theorem clamp01_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  rw [clamp01_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- `clamp01` is a regular uncertainty distribution with `invUD clamp01 α = α` on `(0, 1)`. -/
theorem isRegularUD_clamp01 : IsRegularUD clamp01 := by
  refine ⟨continuous_const.max (continuous_const.min continuous_id), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> by_contra! h
      · have : clamp01 x = 0 := by
          rw [clamp01_apply, min_eq_right (h.le.trans zero_le_one), max_eq_left h.le]
        linarith [hx.1]
      · have : clamp01 x = 1 := by
          rw [clamp01_apply, min_eq_left h.le, max_eq_right zero_le_one]
        linarith [hx.2]
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> by_contra! h
      · have : clamp01 y = 0 := by
          rw [clamp01_apply, min_eq_right (h.le.trans zero_le_one), max_eq_left h.le]
        linarith [hy.1]
      · have : clamp01 y = 1 := by
          rw [clamp01_apply, min_eq_left h.le, max_eq_right zero_le_one]
        linarith [hy.2]
    rwa [clamp01_eq_of_mem_Icc hx_mem, clamp01_eq_of_mem_Icc hy_mem]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    rw [clamp01_apply, min_eq_right (hx.trans zero_le_one), max_eq_left hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [clamp01_apply, min_eq_left hx, max_eq_right zero_le_one]

theorem isUncertaintyDist_clamp01 : IsUncertaintyDist clamp01 :=
  isRegularUD_clamp01.isUncertaintyDist clamp01_mem_Icc

theorem invUD_clamp01_eq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : invUD clamp01 α = α :=
  (isRegularUD_clamp01.invUD_eq_iff clamp01_mem_Icc hα).mpr
    (clamp01_eq_of_mem_Icc ⟨hα.1.le, hα.2.le⟩)

/-- **Sharpness counterexample without continuity**: there exists a genuine uncertainty space
`(Γ, M)` and an independent `Fin 1`-family `ξ` with regular marginal distribution `clamp01`,
confidence level `γ = 1 / 2 ∈ (0, 1)`, continuous strictly increasing integrable objective
`f₀ x u = x + u 0`, and a strictly increasing (discontinuous) constraint `f₁` such that `x = 0` is
globally optimal for the chance-constrained problem (`IsChanceConstrainedOpt`), fails even to be
feasible for the quantile-substituted problem (`¬ IsDetQuantileFeasible`), and instead `x = 3 / 2`
is globally optimal for the quantile-substituted problem (`IsDetQuantileOpt`). -/
theorem exists_strictMono_discontinuous_counterexample_thm12 :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ) (_ : @IsUncertainMeasure Γ inst M)
      (ξ : Fin 1 → Γ → ℝ),
      (∀ i, @Measurable Γ ℝ inst _ (ξ i)) ∧
      IsUncertainIndependent M ξ ∧
      (∀ i, IsRegularUD (uncertaintyDist M (ξ i))) ∧
      let f₀ : ℝ → (Fin 1 → ℝ) → ℝ := fun x u ↦ x + u 0
      let f₁ : Unit → ℝ → (Fin 1 → ℝ) → ℝ :=
        fun _ x u ↦ (if u 0 < 1 / 2 then u 0 - 1 / 2 else u 0 + 1) - x
      let γ : ℝ := 1 / 2
      (γ ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x : ℝ, Continuous (f₀ x)) ∧
      (∀ x : ℝ, ∀ u v : Fin 1 → ℝ, (∀ i, u i < v i) → f₀ x u < f₀ x v) ∧
      (∀ (k : Unit) (x : ℝ), ∀ u v : Fin 1 → ℝ, (∀ i, u i < v i) → f₁ k x u < f₁ k x v) ∧
      (∀ x : ℝ, MeasureTheory.IntegrableOn (fun τ ↦ f₀ x (invUDVec M ξ τ))
        (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) ∧
      IsChanceConstrainedOpt M ξ Set.univ f₀ f₁ γ 0 ∧
      ¬ IsDetQuantileFeasible M ξ Set.univ f₁ γ 0 ∧
      IsDetQuantileOpt M ξ Set.univ f₀ f₁ γ (3 / 2) := by
  classical
  rcases isUncertaintyDist_iff_exists.mp isUncertaintyDist_clamp01 with
    ⟨Γ, inst, M, hM, ξ₁, hξ₁, hdist⟩
  let ξ : Fin 1 → Γ → ℝ := fun _ ↦ ξ₁
  have hξ : ∀ i, @Measurable Γ ℝ inst _ (ξ i) := fun _ ↦ hξ₁
  have hind : IsUncertainIndependent M ξ := by
    intro B hB
    have hset : (⋂ i : Fin 1, {ω | ξ i ω ∈ B i}) = {ω | ξ 0 ω ∈ B 0} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    have hinf : (⨅ i : Fin 1, M {ω | ξ i ω ∈ B i}) = M {ω | ξ 0 ω ∈ B 0} := by
      refine le_antisymm (ciInf_le ⟨0, Set.forall_mem_range.mpr fun i ↦
        @IsUncertainMeasure.nonneg Γ inst M hM _ (hξ i (hB i))⟩ 0) (le_ciInf fun i ↦ ?_)
      fin_cases i; exact le_rfl
    rw [hset, hinf]
  have hreg : ∀ i, IsRegularUD (uncertaintyDist M (ξ i)) := fun _ ↦ by
    change IsRegularUD (uncertaintyDist M ξ₁)
    rw [hdist]; exact isRegularUD_clamp01
  let f₀ : ℝ → (Fin 1 → ℝ) → ℝ := fun x u ↦ x + u 0
  let f₁ : Unit → ℝ → (Fin 1 → ℝ) → ℝ :=
    fun _ x u ↦ (if u 0 < 1 / 2 then u 0 - 1 / 2 else u 0 + 1) - x
  let γ : ℝ := 1 / 2
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf₀_cont : ∀ x : ℝ, Continuous (f₀ x) := fun _ ↦ continuous_const.add (continuous_apply 0)
  have hf₀_strict : ∀ x : ℝ, ∀ u v : Fin 1 → ℝ, (∀ i, u i < v i) → f₀ x u < f₀ x v := by
    intro x u v huv; dsimp [f₀]; linarith [huv 0]
  have hstrict :
      ∀ (k : Unit) (x : ℝ), ∀ u v : Fin 1 → ℝ, (∀ i, u i < v i) → f₁ k x u < f₁ k x v := by
    intro _ x u v huv
    have h0 : u 0 < v 0 := huv 0
    dsimp [f₁]; split_ifs <;> linarith
  have hint_ξ : MeasureTheory.IntegrableOn (invUD (uncertaintyDist M ξ₁))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    (@integrableOn_invUD_of_support_Icc Γ inst M hM ξ₁ hξ₁ (hdist.symm ▸ isRegularUD_clamp01) 0 1
      (fun x hx ↦ by
        rw [hdist, clamp01_apply, min_eq_right (hx.trans zero_le_one), max_eq_left hx])
      (fun x hx ↦ by
        rw [hdist, clamp01_apply, min_eq_left hx, max_eq_right zero_le_one])).2
  have hint : ∀ x : ℝ, MeasureTheory.IntegrableOn (fun τ ↦ f₀ x (invUDVec M ξ τ))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := fun x ↦
    (MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])).add hint_ξ
  have hint_ii : ∀ x : ℝ, IntervalIntegrable (fun τ ↦ f₀ x (invUDVec M ξ τ))
      MeasureTheory.volume 0 1 := fun x ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hint x)
  have hev_f₀ : ∀ x : ℝ, expectedVal M (fun ω ↦ f₀ x (fun i ↦ ξ i ω)) =
      ∫ τ in (0 : ℝ)..1, f₀ x (invUDVec M ξ τ) := fun x ↦
    @expectedVal_comp_eq_intervalIntegral_invUD (Fin 1) Γ _ _ inst M hM ξ hξ hind hreg (f₀ x)
      (hf₀_cont x) (fun _ _ huv ↦ add_le_add_right (huv 0) x) (hint x)
  have hinv_half : invUDVec M ξ γ 0 = 1 / 2 := by
    rw [invUDVec_apply]; change invUD (uncertaintyDist M ξ₁) (1 / 2) = 1 / 2
    rw [hdist]; exact invUD_clamp01_eq hγ
  have hmeas_lt_half : M {ω | ξ₁ ω < 1 / 2} = 1 / 2 := by
    have hc : {ω : Γ | ξ₁ ω < 1 / 2} = {ω : Γ | 1 / 2 ≤ ξ₁ ω}ᶜ := by
      ext ω; simp [not_le]
    have hcompl : M {ω : Γ | 1 / 2 ≤ ξ₁ ω}ᶜ = 1 - M {ω : Γ | 1 / 2 ≤ ξ₁ ω} :=
      @IsUncertainMeasure.compl_eq_one_sub Γ inst M hM {ω : Γ | 1 / 2 ≤ ξ₁ ω}
        (hξ₁ measurableSet_Ici)
    rw [hc, hcompl,
      @measure_ge_eq_one_sub_uncertaintyDist Γ inst M hM ξ₁ hξ₁
        (hdist.symm ▸ isRegularUD_clamp01) (1 / 2), hdist]
    norm_num [clamp01_apply]
  have hcc_zero : IsChanceConstrainedFeasible M ξ Set.univ f₁ γ 0 := by
    refine ⟨Set.mem_univ 0, fun _ ↦ ?_⟩
    have hevent : {ω : Γ | f₁ () 0 (fun i ↦ ξ i ω) ≤ 0} = {ω : Γ | ξ₁ ω < 1 / 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, f₁, ξ, sub_zero]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ by linarith⟩
      · exact ⟨fun hle ↦ by linarith [not_lt.mp h], fun hlt ↦ absurd hlt h⟩
    rw [hevent, hmeas_lt_half]
  have hcc_nonneg : ∀ x', IsChanceConstrainedFeasible M ξ Set.univ f₁ γ x' → (0 : ℝ) ≤ x' := by
    intro x' ⟨_, hx'⟩
    have hx'_half := hx' ()
    by_contra! hx'_neg
    have hevent_sub : {ω : Γ | f₁ () x' (fun i ↦ ξ i ω) ≤ 0} ⊆ {ω : Γ | ξ₁ ω ≤ x' + 1 / 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, f₁, ξ] at hω ⊢
      split_ifs at hω <;> linarith
    have hevent_meas : @MeasurableSet Γ inst {ω : Γ | f₁ () x' (fun i ↦ ξ i ω) ≤ 0} := by
      have heq : {ω : Γ | f₁ () x' (fun i ↦ ξ i ω) ≤ 0} =
          ({ω : Γ | ξ₁ ω < 1 / 2} ∩ {ω : Γ | ξ₁ ω ≤ x' + 1 / 2}) ∪
            ({ω : Γ | 1 / 2 ≤ ξ₁ ω} ∩ {ω : Γ | ξ₁ ω ≤ x' - 1}) := by
        ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, f₁, ξ]
        split_ifs with h <;> constructor <;> intro hm
        · exact Or.inl ⟨h, by linarith⟩
        · rcases hm with ⟨_, hm1⟩ | ⟨hm1, _⟩
          · linarith
          · exact absurd h (not_lt.mpr hm1)
        · exact Or.inr ⟨not_lt.mp h, by linarith⟩
        · rcases hm with ⟨hm1, _⟩ | ⟨_, hm2⟩
          · exact absurd hm1 h
          · linarith
      rw [heq]
      exact ((hξ₁ measurableSet_Iio).inter (hξ₁ measurableSet_Iic)).union
        ((hξ₁ measurableSet_Ici).inter (hξ₁ measurableSet_Iic))
    have hle_m := @IsUncertainMeasure.mono Γ inst M hM {ω : Γ | f₁ () x' (fun i ↦ ξ i ω) ≤ 0}
      {ω : Γ | ξ₁ ω ≤ x' + 1 / 2} hevent_meas (hξ₁ measurableSet_Iic) hevent_sub
    have hrhs : M {ω : Γ | ξ₁ ω ≤ x' + 1 / 2} = clamp01 (x' + 1 / 2) := by
      rw [← uncertaintyDist_apply M ξ₁ (x' + 1 / 2), hdist]
    have hcl_lt : clamp01 (x' + 1 / 2) < 1 / 2 := by
      rw [clamp01_apply]
      exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hle_c : M {ω : Γ | f₁ () x' (fun i ↦ ξ i ω) ≤ 0} < 1 / 2 :=
      hle_m.trans_lt (hrhs ▸ hcl_lt)
    have hge_c : (1 / 2 : ℝ) ≤ M {ω : Γ | f₁ () x' (fun i ↦ ξ i ω) ≤ 0} := hx'_half
    exact not_lt_of_ge hge_c hle_c
  have hcc_opt : IsChanceConstrainedOpt M ξ Set.univ f₀ f₁ γ 0 := by
    refine ⟨hcc_zero, fun x' hx' ↦ ?_⟩
    have hle := hcc_nonneg x' hx'
    change expectedVal M (fun ω ↦ f₀ 0 (fun i ↦ ξ i ω)) ≤
      expectedVal M (fun ω ↦ f₀ x' (fun i ↦ ξ i ω))
    rw [hev_f₀ 0, hev_f₀ x']
    exact intervalIntegral.integral_mono_on zero_le_one (hint_ii 0) (hint_ii x') fun τ _ ↦ by
      dsimp [f₀]; linarith
  have hnot_det0 : ¬ IsDetQuantileFeasible M ξ Set.univ f₁ γ 0 := by
    rintro ⟨_, h0⟩
    have hk := h0 ()
    simp only [f₁, hinv_half, lt_self_iff_false, ↓reduceIte, sub_zero] at hk
    linarith
  have hdet_feas_iff : ∀ x' : ℝ, IsDetQuantileFeasible M ξ Set.univ f₁ γ x' ↔ 3 / 2 ≤ x' := by
    intro x'
    simp only [isDetQuantileFeasible_iff, Set.mem_univ, true_and]
    constructor
    · intro h
      have h0 := h ()
      simp only [f₁, hinv_half, lt_self_iff_false, ↓reduceIte] at h0
      linarith
    · intro h _
      simp only [f₁, hinv_half, lt_self_iff_false, ↓reduceIte]
      linarith
  have hdet_opt : IsDetQuantileOpt M ξ Set.univ f₀ f₁ γ (3 / 2) := by
    refine ⟨(hdet_feas_iff (3 / 2)).mpr le_rfl, fun x' hx' ↦ ?_⟩
    have hle := (hdet_feas_iff x').mp hx'
    exact intervalIntegral.integral_mono_on zero_le_one (hint_ii (3 / 2)) (hint_ii x') fun τ _ ↦ by
      dsimp [f₀]; linarith
  exact ⟨Γ, inst, M, hM, ξ, hξ, hind, hreg, hγ, hf₀_cont, hf₀_strict, hstrict, hint, hcc_opt,
    hnot_det0, hdet_opt⟩

end Theorem12Counterexample

/-! ### 3. Uncertain Posynomial Geometric Programming -/

section PositiveQuantileHelpers

/-- If `Φ : ℝ → ℝ` is a `[0, 1]`-valued regular uncertainty distribution with `Φ 0 = 0`, then its
quantile inverse `invUD Φ γ` is strictly positive for every `γ ∈ (0, 1)`. -/
theorem invUD_pos_of_apply_zero {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (h0 : Φ 0 = 0) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD Φ γ := by
  by_contra! hle
  have hmono := hΦ.monotone hIcc
  have hΦ_le : Φ (invUD Φ γ) ≤ Φ 0 := hmono hle
  rw [hΦ.apply_invUD hIcc hγ, h0] at hΦ_le
  linarith [hγ.1]

/-- If `Φ : ℝ → ℝ` is a `[0, 1]`-valued regular uncertainty distribution with `Φ 0 = 0` and
`invUD Φ` is integrable on `(0, 1)`, then `0 < ∫ γ in (0 : ℝ)..1, invUD Φ γ`. -/
theorem intervalIntegral_invUD_pos_of_apply_zero {Φ : ℝ → ℝ} (hΦ : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (h0 : Φ 0 = 0)
    (hint : MeasureTheory.IntegrableOn (invUD Φ) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    0 < ∫ γ in (0 : ℝ)..1, invUD Φ γ := by
  have hint_ii : IntervalIntegrable (invUD Φ) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hint_ii
    (fun γ hγ ↦ invUD_pos_of_apply_zero hΦ hIcc h0 hγ) zero_lt_one

/-- For any measurable regular uncertain variable `ξ` whose distribution vanishes on `(-∞, a]` with
`0 ≤ a` and equals `1` on `[d, ∞)`, `uncertaintyDist M ξ 0 = 0`, `invUD (uncertaintyDist M ξ)` is
integrable on `(0, 1)`, `0 < invUD (uncertaintyDist M ξ) γ` for every `γ ∈ (0, 1)`, and
`0 < ∫ γ in (0 : ℝ)..1, invUD (uncertaintyDist M ξ) γ`. -/
theorem pos_quantiles_of_support_Icc_nonneg {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hreg : IsRegularUD (uncertaintyDist M ξ)) {a d : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x ≤ a, uncertaintyDist M ξ x = 0) (hd : ∀ x ≥ d, uncertaintyDist M ξ x = 1) :
    uncertaintyDist M ξ 0 = 0 ∧
      MeasureTheory.IntegrableOn (invUD (uncertaintyDist M ξ)) (Set.Ioo (0 : ℝ) 1)
        MeasureTheory.volume ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 < invUD (uncertaintyDist M ξ) γ) ∧
      0 < ∫ γ in (0 : ℝ)..1, invUD (uncertaintyDist M ξ) γ := by
  have h0 : uncertaintyDist M ξ 0 = 0 := ha 0 ha0
  have hint := (integrableOn_invUD_of_support_Icc hξ hreg ha hd).2
  have hIcc := uncertaintyDist_mem_Icc (M := M) hξ
  refine ⟨h0, hint, fun γ hγ ↦ invUD_pos_of_apply_zero hreg hIcc h0 hγ,
    intervalIntegral_invUD_pos_of_apply_zero hreg hIcc h0 hint⟩

end PositiveQuantileHelpers

section UncertainGP

variable {ιVar κ κObj ιIneq : Type*} {κIneq : ιIneq → Type*}

/-- Random posynomial evaluation `∑ i : κ, β i ω * ∏ j : ιVar, (x j) ^ (α i j)` for uncertain
monomial coefficients `β : κ → Γ → ℝ` and real exponent matrix `α : κ → ιVar → ℝ`. -/
noncomputable def uncertainPosynomialEval [Fintype ιVar] [Fintype κ] {Γ : Type*}
    (β : κ → Γ → ℝ) (α : κ → ιVar → ℝ) (x : ιVar → ℝ) (ω : Γ) : ℝ :=
  ∑ i : κ, β i ω * ∏ j : ιVar, (x j) ^ (α i j)

theorem uncertainPosynomialEval_def [Fintype ιVar] [Fintype κ] {Γ : Type*}
    (β : κ → Γ → ℝ) (α : κ → ιVar → ℝ) (x : ιVar → ℝ) (ω : Γ) :
    uncertainPosynomialEval β α x ω = ∑ i : κ, β i ω * ∏ j : ιVar, (x j) ^ (α i j) := by rfl

@[simp, grind =]
theorem uncertainPosynomialEval_apply [Fintype ιVar] [Fintype κ] {Γ : Type*}
    (β : κ → Γ → ℝ) (α : κ → ιVar → ℝ) (x : ιVar → ℝ) (ω : Γ) :
    uncertainPosynomialEval β α x ω = ∑ i : κ, β i ω * ∏ j : ιVar, (x j) ^ (α i j) := by rfl

/-- Joint coefficient family `κObj ⊕ Σ k, κIneq k → Γ → ℝ` bundling objective and inequality
uncertain coefficients for joint Liu independence hypotheses. -/
def jointGPCoeffs {Γ : Type*} (βObj : κObj → Γ → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) : (κObj ⊕ Σ k : ιIneq, κIneq k) → Γ → ℝ
  | Sum.inl i => βObj i
  | Sum.inr ⟨k, i⟩ => βIneq k i

@[simp, grind =]
theorem jointGPCoeffs_inl {Γ : Type*} (βObj : κObj → Γ → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (i : κObj) :
    jointGPCoeffs βObj βIneq (Sum.inl i) = βObj i := by rfl

@[simp, grind =]
theorem jointGPCoeffs_inr {Γ : Type*} (βObj : κObj → Γ → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (k : ιIneq) (i : κIneq k) :
    jointGPCoeffs βObj βIneq (Sum.inr ⟨k, i⟩) = βIneq k i := by rfl

/-- Feasibility for the single-fold chance-constrained posynomial geometric program: `x` lies in
`Optimization.positiveOrthant ιVar` and every inequality chance constraint holds at level `γ`. -/
def IsUncertainGPFeasible [Fintype ιVar] [∀ k, Fintype (κIneq k)]
    {Γ : Type*} (M : Set Γ → ℝ) (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ)
    (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ) (γ : ℝ) (x : ιVar → ℝ) : Prop :=
  x ∈ Optimization.positiveOrthant ιVar ∧
    ∀ k : ιIneq, γ ≤ M {ω | uncertainPosynomialEval (βIneq k) (αIneq k) x ω ≤ 1}

theorem isUncertainGPFeasible_def [Fintype ιVar] [∀ k, Fintype (κIneq k)]
    {Γ : Type*} (M : Set Γ → ℝ) (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ)
    (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ) (γ : ℝ) (x : ιVar → ℝ) :
    IsUncertainGPFeasible M βIneq αIneq γ x =
      (x ∈ Optimization.positiveOrthant ιVar ∧
        ∀ k : ιIneq, γ ≤ M {ω | uncertainPosynomialEval (βIneq k) (αIneq k) x ω ≤ 1}) := rfl

@[simp, grind =]
theorem isUncertainGPFeasible_iff [Fintype ιVar] [∀ k, Fintype (κIneq k)]
    {Γ : Type*} (M : Set Γ → ℝ) (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ)
    (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ) (γ : ℝ) (x : ιVar → ℝ) :
    IsUncertainGPFeasible M βIneq αIneq γ x ↔
      x ∈ Optimization.positiveOrthant ιVar ∧
        ∀ k : ιIneq, γ ≤ M {ω | uncertainPosynomialEval (βIneq k) (αIneq k) x ω ≤ 1} :=
  Iff.rfl

/-- Global optimality for the single-fold chance-constrained posynomial geometric program,
minimizing `expectedVal M (uncertainPosynomialEval βObj αObj x)` over `IsUncertainGPFeasible`. -/
noncomputable def IsUncertainGPOpt [Fintype ιVar] [Fintype κObj] [∀ k, Fintype (κIneq k)]
    {Γ : Type*} (M : Set Γ → ℝ) (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (γ : ℝ) (x : ιVar → ℝ) : Prop :=
  IsUncertainGPFeasible M βIneq αIneq γ x ∧
    ∀ x', IsUncertainGPFeasible M βIneq αIneq γ x' →
      expectedVal M (uncertainPosynomialEval βObj αObj x) ≤
        expectedVal M (uncertainPosynomialEval βObj αObj x')

theorem isUncertainGPOpt_def [Fintype ιVar] [Fintype κObj] [∀ k, Fintype (κIneq k)]
    {Γ : Type*} (M : Set Γ → ℝ) (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (γ : ℝ) (x : ιVar → ℝ) :
    IsUncertainGPOpt M βObj αObj βIneq αIneq γ x =
      (IsUncertainGPFeasible M βIneq αIneq γ x ∧
        ∀ x', IsUncertainGPFeasible M βIneq αIneq γ x' →
          expectedVal M (uncertainPosynomialEval βObj αObj x) ≤
            expectedVal M (uncertainPosynomialEval βObj αObj x')) := rfl

@[simp, grind =]
theorem isUncertainGPOpt_iff [Fintype ιVar] [Fintype κObj] [∀ k, Fintype (κIneq k)]
    {Γ : Type*} (M : Set Γ → ℝ) (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (γ : ℝ) (x : ιVar → ℝ) :
    IsUncertainGPOpt M βObj αObj βIneq αIneq γ x ↔
      IsUncertainGPFeasible M βIneq αIneq γ x ∧
        ∀ x', IsUncertainGPFeasible M βIneq αIneq γ x' →
          expectedVal M (uncertainPosynomialEval βObj αObj x) ≤
            expectedVal M (uncertainPosynomialEval βObj αObj x') :=
  Iff.rfl

/-- Deterministic equivalent posynomial geometric program associated with a reduced single-fold
chance-constrained GP: objective coefficients
`∫ τ in (0 : ℝ)..1, invUD (uncertaintyDist M (βObj i)) τ` and `k`-th inequality coefficients
`invUD (uncertaintyDist M (βIneq k i)) γ`. -/
noncomputable def detEquivalentGP {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Optimization.GeometricProgram ιVar κObj PEmpty.{1} ιIneq κIneq where
  obj :=
    ⟨fun i ↦
      { coeff := ∫ τ in (0 : ℝ)..1, invUD (uncertaintyDist M (βObj i)) τ
        coeff_pos := intervalIntegral_invUD_pos_of_apply_zero (hβObj_reg i)
          (uncertaintyDist_mem_Icc (hβObj_meas i)) (hβObj_pos i) (hβObj_int i)
        exp := αObj i }⟩
  eqCon := PEmpty.elim
  ineqCon := fun k ↦
    ⟨fun i ↦
      { coeff := invUD (uncertaintyDist M (βIneq k i)) γ
        coeff_pos := invUD_pos_of_apply_zero (hβIneq_reg k i)
          (uncertaintyDist_mem_Icc (hβIneq_meas k i)) (hβIneq_pos k i) hγ
        exp := αIneq k i }⟩

/-- Definitional unfolding of `detEquivalentGP`. -/
theorem detEquivalentGP_def {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M]
    (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ) (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ)
    (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ) (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos hγ =
    { obj := ⟨fun i ↦ { coeff := ∫ τ in (0 : ℝ)..1, invUD (uncertaintyDist M (βObj i)) τ
                        coeff_pos := intervalIntegral_invUD_pos_of_apply_zero (hβObj_reg i)
                          (uncertaintyDist_mem_Icc (hβObj_meas i)) (hβObj_pos i) (hβObj_int i)
                        exp := αObj i }⟩
      eqCon := PEmpty.elim
      ineqCon := fun k ↦ ⟨fun i ↦
        { coeff := invUD (uncertaintyDist M (βIneq k i)) γ
          coeff_pos := invUD_pos_of_apply_zero (hβIneq_reg k i)
            (uncertaintyDist_mem_Icc (hβIneq_meas k i)) (hβIneq_pos k i) hγ
          exp := αIneq k i }⟩ } := rfl

@[simp, grind =]
theorem detEquivalentGP_obj_terms {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (i : κObj) :
    (detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos hγ).obj.terms i =
    { coeff := ∫ τ in (0 : ℝ)..1, invUD (uncertaintyDist M (βObj i)) τ
      coeff_pos := intervalIntegral_invUD_pos_of_apply_zero (hβObj_reg i)
        (uncertaintyDist_mem_Icc (hβObj_meas i)) (hβObj_pos i) (hβObj_int i)
      exp := αObj i } := rfl

@[simp, grind =]
theorem detEquivalentGP_ineqCon_terms {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] (βObj : κObj → Γ → ℝ) (αObj : κObj → ιVar → ℝ)
    (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (k : ιIneq) (i : κIneq k) :
    ((detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos hγ).ineqCon k).terms i =
    { coeff := invUD (uncertaintyDist M (βIneq k i)) γ
      coeff_pos := invUD_pos_of_apply_zero (hβIneq_reg k i)
        (uncertaintyDist_mem_Icc (hβIneq_meas k i)) (hβIneq_pos k i) hγ
      exp := αIneq k i } := rfl

section UncertainGPEquivalence

private lemma prod_rpow_pos [Fintype ιVar] {x : ιVar → ℝ}
    (hx : x ∈ Optimization.positiveOrthant ιVar) (a : ιVar → ℝ) :
    0 < ∏ j : ιVar, (x j) ^ (a j) :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx j) (a j)

/-- **Expected objective identity**: for `x ∈ Optimization.positiveOrthant ιVar`, the expected
value of the random objective posynomial equals the objective of `detEquivalentGP`. -/
theorem expectedVal_uncertainPosynomialEval [Fintype ιVar] [Fintype κObj] [Finite ιIneq]
    [∀ k, Finite (κIneq k)] {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] [Nonempty (κObj ⊕ Σ k : ιIneq, κIneq k)]
    {βObj : κObj → Γ → ℝ} {αObj : κObj → ιVar → ℝ}
    {βIneq : (k : ιIneq) → κIneq k → Γ → ℝ} {αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ}
    (hind : IsUncertainIndependent M (jointGPCoeffs βObj βIneq))
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {x : ιVar → ℝ} (hx : x ∈ Optimization.positiveOrthant ιVar) :
    expectedVal M (uncertainPosynomialEval βObj αObj x) =
      (detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ).obj.eval x := by
  let ξ := jointGPCoeffs βObj βIneq
  have hξ : ∀ p, Measurable (ξ p) := fun p ↦ match p with
    | Sum.inl i => hβObj_meas i
    | Sum.inr ⟨k, i⟩ => hβIneq_meas k i
  have hreg : ∀ p, IsRegularUD (uncertaintyDist M (ξ p)) := fun p ↦ match p with
    | Sum.inl i => hβObj_reg i
    | Sum.inr ⟨k, i⟩ => hβIneq_reg k i
  let g : ((κObj ⊕ Σ k : ιIneq, κIneq k) → ℝ) → ℝ :=
    fun u ↦ ∑ i : κObj, u (Sum.inl i) * ∏ j : ιVar, (x j) ^ (αObj i j)
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply (Sum.inl i)).mul continuous_const
  have hg_mono : Monotone g := fun u v huv ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (huv (Sum.inl i)) (prod_rpow_pos hx (αObj i)).le
  have hint_term : ∀ i : κObj, MeasureTheory.IntegrableOn
      (fun τ ↦ invUDVec M ξ τ (Sum.inl i) * ∏ j : ιVar, (x j) ^ (αObj i j))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := fun i ↦ by
    change MeasureTheory.Integrable
      (fun τ ↦ invUD (uncertaintyDist M (βObj i)) τ * ∏ j : ιVar, (x j) ^ (αObj i j))
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
    exact (hβObj_int i).mul_const (∏ j : ιVar, (x j) ^ (αObj i j))
  have hint_g : MeasureTheory.IntegrableOn (fun τ ↦ g (invUDVec M ξ τ))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_term i
  have hev := expectedVal_comp_eq_intervalIntegral_invUD hξ hind hreg hg_cont hg_mono hint_g
  have heq_fn : (fun ω ↦ g (fun p ↦ ξ p ω)) = uncertainPosynomialEval βObj αObj x := by
    ext ω; rfl
  rw [heq_fn] at hev
  rw [hev]
  have hint_ii : ∀ i ∈ (Finset.univ : Finset κObj),
      IntervalIntegrable (fun τ ↦ invUDVec M ξ τ (Sum.inl i) * ∏ j : ιVar, (x j) ^ (αObj i j))
        MeasureTheory.volume 0 1 := fun i _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hint_term i)
  change (∫ τ in (0 : ℝ)..1,
      ∑ i : κObj, invUDVec M ξ τ (Sum.inl i) * ∏ j : ιVar, (x j) ^ (αObj i j)) = _
  rw [intervalIntegral.integral_finsetSum hint_ii]
  simp only [detEquivalentGP, Optimization.Posynomial.eval_def, Optimization.Monomial.eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]
  rfl

/-- **Chance-constraint posynomial equivalence**: for `x ∈ Optimization.positiveOrthant ιVar`,
the `k`-th chance constraint `γ ≤ M {ω | uncertainPosynomialEval (βIneq k) (αIneq k) x ω ≤ 1}`
holds if and only if `((detEquivalentGP ...).ineqCon k).eval x ≤ 1`. -/
theorem chanceConstrained_posynomial_iff [Fintype ιVar] [Finite κObj] [Finite ιIneq]
    [∀ k, Fintype (κIneq k)] {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] [Nonempty (κObj ⊕ Σ k : ιIneq, κIneq k)]
    {βObj : κObj → Γ → ℝ} {αObj : κObj → ιVar → ℝ}
    {βIneq : (k : ιIneq) → κIneq k → Γ → ℝ} {αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ}
    (hind : IsUncertainIndependent M (jointGPCoeffs βObj βIneq))
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {x : ιVar → ℝ} (hx : x ∈ Optimization.positiveOrthant ιVar) (k : ιIneq) :
    γ ≤ M {ω | uncertainPosynomialEval (βIneq k) (αIneq k) x ω ≤ 1} ↔
      ((detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ).ineqCon k).eval x ≤ 1 := by
  let ξ := jointGPCoeffs βObj βIneq
  have hξ : ∀ p, Measurable (ξ p) := fun p ↦ match p with
    | Sum.inl i => hβObj_meas i
    | Sum.inr ⟨k', i⟩ => hβIneq_meas k' i
  have hreg : ∀ p, IsRegularUD (uncertaintyDist M (ξ p)) := fun p ↦ match p with
    | Sum.inl i => hβObj_reg i
    | Sum.inr ⟨k', i⟩ => hβIneq_reg k' i
  let g : ((κObj ⊕ Σ k : ιIneq, κIneq k) → ℝ) → ℝ :=
    fun u ↦ ∑ i : κIneq k, u (Sum.inr ⟨k, i⟩) * ∏ j : ιVar, (x j) ^ (αIneq k i j)
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply (Sum.inr ⟨k, i⟩ : κObj ⊕ Σ k : ιIneq, κIneq k)).mul continuous_const
  have hg_mono : Monotone g := fun u v huv ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (huv (Sum.inr ⟨k, i⟩)) (prod_rpow_pos hx (αIneq k i)).le
  have heq := chanceConstrained_le_iff_invUD hξ hind hreg hg_cont hg_mono 1 hγ
  have hev_set : {ω | g (fun p ↦ ξ p ω) ≤ 1} =
      {ω | uncertainPosynomialEval (βIneq k) (αIneq k) x ω ≤ 1} := by
    ext ω; rfl
  rw [hev_set] at heq
  exact heq

/-- **Feasibility equivalence**: `x` is feasible for the chance-constrained uncertain geometric
program if and only if `x` is feasible for `detEquivalentGP`. -/
theorem isUncertainGPFeasible_iff_detEquivalentGP [Fintype ιVar] [Finite κObj] [Finite ιIneq]
    [∀ k, Fintype (κIneq k)] {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] [Nonempty (κObj ⊕ Σ k : ιIneq, κIneq k)]
    {βObj : κObj → Γ → ℝ} (αObj : κObj → ιVar → ℝ)
    {βIneq : (k : ιIneq) → κIneq k → Γ → ℝ} (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hind : IsUncertainIndependent M (jointGPCoeffs βObj βIneq))
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (x : ιVar → ℝ) :
    IsUncertainGPFeasible M βIneq αIneq γ x ↔
      (detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ).IsFeasible x := by
  rw [isUncertainGPFeasible_iff, Optimization.GeometricProgram.isFeasible_iff]
  refine and_congr_right fun hx ↦ ?_
  constructor
  · intro hineq
    refine ⟨fun i ↦ i.elim, fun k ↦ ?_⟩
    exact (chanceConstrained_posynomial_iff hind hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos hγ hx k).mp (hineq k)
  · rintro ⟨_, hineq⟩ k
    exact (chanceConstrained_posynomial_iff hind hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos hγ hx k).mpr (hineq k)

/-- **Full optimality equivalence**: `x` is globally optimal for the chance-constrained uncertain
geometric program if and only if `x` is primal optimal for the deterministic posynomial geometric
program `detEquivalentGP`. -/
theorem isUncertainGPOpt_iff_detEquivalentGP [Fintype ιVar] [Fintype κObj] [Finite ιIneq]
    [∀ k, Fintype (κIneq k)] {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] [Nonempty (κObj ⊕ Σ k : ιIneq, κIneq k)]
    {βObj : κObj → Γ → ℝ} (αObj : κObj → ιVar → ℝ)
    {βIneq : (k : ιIneq) → κIneq k → Γ → ℝ} (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hind : IsUncertainIndependent M (jointGPCoeffs βObj βIneq))
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (x : ιVar → ℝ) :
    IsUncertainGPOpt M βObj αObj βIneq αIneq γ x ↔
      (detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ).IsPrimalOpt x := by
  have hfeas : ∀ y, IsUncertainGPFeasible M βIneq αIneq γ y ↔
      (detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ).IsFeasible y :=
    fun y ↦ isUncertainGPFeasible_iff_detEquivalentGP αObj αIneq hind hβObj_meas hβObj_reg
      hβObj_int hβObj_pos hβIneq_meas hβIneq_reg hβIneq_pos hγ y
  rw [isUncertainGPOpt_iff, Optimization.GeometricProgram.isPrimalOpt_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨(hfeas x).mp hx, fun x' hx' ↦ ?_⟩,
      fun ⟨hx, hmin⟩ ↦ ⟨(hfeas x).mpr hx, fun x' hx' ↦ ?_⟩⟩
  · have hx_pos : x ∈ Optimization.positiveOrthant ιVar := hx.1
    have hx'_pos : x' ∈ Optimization.positiveOrthant ιVar := hx'.1
    rw [← expectedVal_uncertainPosynomialEval hind hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ hx_pos,
      ← expectedVal_uncertainPosynomialEval hind hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ hx'_pos]
    exact hmin x' ((hfeas x').mpr hx')
  · have hx_pos : x ∈ Optimization.positiveOrthant ιVar := hx.1
    have hx'_pos : x' ∈ Optimization.positiveOrthant ιVar := hx'.1
    rw [expectedVal_uncertainPosynomialEval hind hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ hx_pos,
      expectedVal_uncertainPosynomialEval hind hβObj_meas hβObj_reg hβObj_int hβObj_pos
        hβIneq_meas hβIneq_reg hβIneq_pos hγ hx'_pos]
    exact hmin x' ((hfeas x').mp hx')

/-- **Primal-dual optimality characterization**: under nonempty term index sets and Slater's strict
feasibility condition on `detEquivalentGP`, `x` is optimal for the chance-constrained uncertain GP
if and only if `x` is primal feasible for `detEquivalentGP` and there exist dual optimal weights
`(δ₀, δ)` for `detEquivalentGP` attaining zero duality gap together with the primal-dual log-linear
equations. -/
theorem isUncertainGPOpt_iff_exists_gpDualOpt_of_slater [Fintype ιVar] [Fintype κObj]
    [Fintype ιIneq] [∀ k, Fintype (κIneq k)] {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] [Nonempty κObj] [∀ k, Nonempty (κIneq k)]
    {βObj : κObj → Γ → ℝ} (αObj : κObj → ιVar → ℝ)
    {βIneq : (k : ιIneq) → κIneq k → Γ → ℝ} (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hind : IsUncertainIndependent M (jointGPCoeffs βObj βIneq))
    (hβObj_meas : ∀ i, Measurable (βObj i))
    (hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)))
    (hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0)
    (hβIneq_meas : ∀ k i, Measurable (βIneq k i))
    (hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)))
    (hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hslater : IsGPSlater (detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int
      hβObj_pos hβIneq_meas hβIneq_reg hβIneq_pos hγ)) (x : ιVar → ℝ) :
    IsUncertainGPOpt M βObj αObj βIneq αIneq γ x ↔
      ∃ (δ₀ : κObj → ℝ) (δ : (k : ιIneq) → κIneq k → ℝ),
        let G : Optimization.GeometricProgram ιVar κObj PEmpty.{1} ιIneq κIneq :=
          detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int hβObj_pos
            hβIneq_meas hβIneq_reg hβIneq_pos hγ
        G.IsFeasible x ∧ IsGPDualOpt G δ₀ δ ∧ gpDualObj G δ₀ δ = G.obj.eval x ∧
        ((∀ i, 0 < δ₀ i) ∧ (∀ k, 0 < gpDualConstraintSum δ k → ∀ i, 0 < δ k i)) ∧
        (∀ i : κObj, ∑ j : ιVar, (G.obj.terms i).exp j * Real.log (x j) =
          Real.log (δ₀ i * G.obj.eval x / (G.obj.terms i).coeff)) ∧
        (∀ k : ιIneq, 0 < gpDualConstraintSum δ k → ∀ i : κIneq k,
          ∑ j : ιVar, ((G.ineqCon k).terms i).exp j * Real.log (x j) =
            Real.log (δ k i / (gpDualConstraintSum δ k * ((G.ineqCon k).terms i).coeff))) := by
  let G : Optimization.GeometricProgram ιVar κObj PEmpty.{1} ιIneq κIneq :=
    detEquivalentGP βObj αObj βIneq αIneq hβObj_meas hβObj_reg hβObj_int
      hβObj_pos hβIneq_meas hβIneq_reg hβIneq_pos hγ
  have hne : Nonempty (κObj ⊕ Σ k : ιIneq, κIneq k) := ⟨Sum.inl (Classical.arbitrary κObj)⟩
  rw [isUncertainGPOpt_iff_detEquivalentGP αObj αIneq hind hβObj_meas hβObj_reg hβObj_int
    hβObj_pos hβIneq_meas hβIneq_reg hβIneq_pos hγ x]
  constructor
  · intro hx
    obtain ⟨δ₀, δ, hdual, hgap, hpos, _, hrel₀, hrel⟩ :=
      exists_gpDualOpt_and_primalDualRel_of_isPrimalOpt G hx hslater
    exact ⟨δ₀, δ, hx.1, hdual, hgap, hpos, hrel₀, hrel⟩
  · rintro ⟨δ₀, δ, hfeas, hdual, _, hpos, hrel₀, hrel⟩
    have hdual_feas : IsGPDualFeasible G δ₀ δ := ((isGPDualOpt_iff G δ₀ δ).mp hdual).1
    exact (isPrimalOpt_and_isGPDualOpt_of_primalDualRel G hfeas hdual_feas
      hpos.1 hpos.2 hrel₀ hrel).2.1

/-- **Distribution-level realization of an uncertain GP**: given any family of regular
positive-supported single-fold uncertainty distributions `ΦObj : κObj → ℝ → ℝ` and
`ΦIneq : (k : ιIneq) → κIneq k → ℝ → ℝ` (such as reduced single-fold distributions derived from
two-fold triangular or trapezoidal coefficients), there exists a concrete uncertainty space `(Γ, M)`
carrying independent measurable single-fold uncertain variables `βObj`, `βIneq` whose marginal
distributions equal `ΦObj`, `ΦIneq` and whose chance-constrained GP is equivalent to the
deterministic posynomial GP with objective coefficients `∫ τ in 0..1, invUD (ΦObj i) τ` and
constraint coefficients `invUD (ΦIneq k i) γ`. -/
theorem exists_uncertainGP_of_reducedUDs [Fintype ιVar] [Fintype κObj] [Finite ιIneq]
    [∀ k, Fintype (κIneq k)] [Nonempty (κObj ⊕ Σ k : ιIneq, κIneq k)]
    (ΦObj : κObj → ℝ → ℝ) (αObj : κObj → ιVar → ℝ)
    (ΦIneq : (k : ιIneq) → κIneq k → ℝ → ℝ) (αIneq : (k : ιIneq) → κIneq k → ιVar → ℝ)
    (hΦObj_reg : ∀ i, IsRegularUD (ΦObj i)) (hΦObj_Icc : ∀ i x, ΦObj i x ∈ Set.Icc (0 : ℝ) 1)
    (hΦObj_0 : ∀ i, ΦObj i 0 = 0)
    (hΦObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (ΦObj i)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume)
    (hΦIneq_reg : ∀ k i, IsRegularUD (ΦIneq k i))
    (hΦIneq_Icc : ∀ k i x, ΦIneq k i x ∈ Set.Icc (0 : ℝ) 1)
    (hΦIneq_0 : ∀ k i, ΦIneq k i 0 = 0) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ) (_ : @IsUncertainMeasure Γ inst M)
      (βObj : κObj → Γ → ℝ) (βIneq : (k : ιIneq) → κIneq k → Γ → ℝ),
      (∀ i, @Measurable Γ ℝ inst _ (βObj i)) ∧
      (∀ k i, @Measurable Γ ℝ inst _ (βIneq k i)) ∧
      IsUncertainIndependent M (jointGPCoeffs βObj βIneq) ∧
      (∀ i, uncertaintyDist M (βObj i) = ΦObj i) ∧
      (∀ k i, uncertaintyDist M (βIneq k i) = ΦIneq k i) ∧
      let G : Optimization.GeometricProgram ιVar κObj PEmpty.{1} ιIneq κIneq :=
        { obj := ⟨fun i ↦
            { coeff := ∫ τ in (0 : ℝ)..1, invUD (ΦObj i) τ
              coeff_pos := intervalIntegral_invUD_pos_of_apply_zero
                (hΦObj_reg i) (hΦObj_Icc i) (hΦObj_0 i) (hΦObj_int i)
              exp := αObj i }⟩
          eqCon := PEmpty.elim
          ineqCon := fun k ↦ ⟨fun i ↦
            { coeff := invUD (ΦIneq k i) γ
              coeff_pos := invUD_pos_of_apply_zero
                (hΦIneq_reg k i) (hΦIneq_Icc k i) (hΦIneq_0 k i) hγ
              exp := αIneq k i }⟩ }
      (∀ x, IsUncertainGPFeasible M βIneq αIneq γ x ↔ G.IsFeasible x) ∧
      (∀ x, IsUncertainGPOpt M βObj αObj βIneq αIneq γ x ↔ G.IsPrimalOpt x) := by
  let Φ : (κObj ⊕ Σ k : ιIneq, κIneq k) → ℝ → ℝ := fun p ↦ match p with
    | Sum.inl i => ΦObj i
    | Sum.inr ⟨k, i⟩ => ΦIneq k i
  have hΦ_ud : ∀ p, IsUncertaintyDist (Φ p) := fun p ↦ match p with
    | Sum.inl i => (hΦObj_reg i).isUncertaintyDist (hΦObj_Icc i)
    | Sum.inr ⟨k, i⟩ => (hΦIneq_reg k i).isUncertaintyDist (hΦIneq_Icc k i)
  rcases exists_independent_uncertainVars_of_isUncertaintyDist hΦ_ud with
    ⟨Γ, inst, M, hM, ξ, hξ, hind, hdist⟩
  let βObj : κObj → Γ → ℝ := fun i ↦ ξ (Sum.inl i)
  let βIneq : (k : ιIneq) → κIneq k → Γ → ℝ := fun k i ↦ ξ (Sum.inr ⟨k, i⟩)
  have hβObj_meas : ∀ i, @Measurable Γ ℝ inst _ (βObj i) := fun i ↦ hξ (Sum.inl i)
  have hβIneq_meas : ∀ k i, @Measurable Γ ℝ inst _ (βIneq k i) := fun k i ↦ hξ (Sum.inr ⟨k, i⟩)
  have hβObj_dist : ∀ i, uncertaintyDist M (βObj i) = ΦObj i := fun i ↦ hdist (Sum.inl i)
  have hβIneq_dist : ∀ k i, uncertaintyDist M (βIneq k i) = ΦIneq k i :=
    fun k i ↦ hdist (Sum.inr ⟨k, i⟩)
  have hjoint_eq : jointGPCoeffs βObj βIneq = ξ := by
    ext p ω; rcases p with i | ⟨k, i⟩ <;> rfl
  have hind' : IsUncertainIndependent M (jointGPCoeffs βObj βIneq) := hjoint_eq ▸ hind
  have hβObj_reg : ∀ i, IsRegularUD (uncertaintyDist M (βObj i)) := fun i ↦
    (hβObj_dist i).symm ▸ hΦObj_reg i
  have hβObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (uncertaintyDist M (βObj i)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := fun i ↦ (hβObj_dist i).symm ▸ hΦObj_int i
  have hβObj_pos : ∀ i, uncertaintyDist M (βObj i) 0 = 0 := fun i ↦
    (congrFun (hβObj_dist i) 0).trans (hΦObj_0 i)
  have hβIneq_reg : ∀ k i, IsRegularUD (uncertaintyDist M (βIneq k i)) := fun k i ↦
    (hβIneq_dist k i).symm ▸ hΦIneq_reg k i
  have hβIneq_pos : ∀ k i, uncertaintyDist M (βIneq k i) 0 = 0 := fun k i ↦
    (congrFun (hβIneq_dist k i) 0).trans (hΦIneq_0 k i)
  let Gdet : Optimization.GeometricProgram ιVar κObj PEmpty.{1} ιIneq κIneq :=
    @detEquivalentGP ιVar κObj ιIneq κIneq Γ inst M hM βObj αObj βIneq αIneq
      hβObj_meas hβObj_reg hβObj_int hβObj_pos hβIneq_meas hβIneq_reg hβIneq_pos γ hγ
  let G : Optimization.GeometricProgram ιVar κObj PEmpty.{1} ιIneq κIneq :=
    { obj := ⟨fun i ↦
        { coeff := ∫ τ in (0 : ℝ)..1, invUD (ΦObj i) τ
          coeff_pos := intervalIntegral_invUD_pos_of_apply_zero
            (hΦObj_reg i) (hΦObj_Icc i) (hΦObj_0 i) (hΦObj_int i)
          exp := αObj i }⟩
      eqCon := PEmpty.elim
      ineqCon := fun k ↦ ⟨fun i ↦
        { coeff := invUD (ΦIneq k i) γ
          coeff_pos := invUD_pos_of_apply_zero
            (hΦIneq_reg k i) (hΦIneq_Icc k i) (hΦIneq_0 k i) hγ
          exp := αIneq k i }⟩ }
  have hG_eq : Gdet = G := by
    have hobj : Gdet.obj = G.obj := by
      ext i
      · simp only [Gdet, detEquivalentGP, G, hβObj_dist]
      · rfl
    have hineq : Gdet.ineqCon = G.ineqCon := by
      funext k; ext i
      · simp only [Gdet, detEquivalentGP, G, hβIneq_dist]
      · rfl
    rcases Gdet with ⟨o₁, e₁, i₁⟩; rcases G with ⟨o₂, e₂, i₂⟩
    dsimp only at hobj hineq
    have heq : e₁ = e₂ := funext fun z ↦ z.elim
    subst hobj hineq heq; rfl
  refine ⟨Γ, inst, M, hM, βObj, βIneq, hβObj_meas, hβIneq_meas, hind',
    hβObj_dist, hβIneq_dist, ?_, ?_⟩
  · intro x
    change IsUncertainGPFeasible M βIneq αIneq γ x ↔ G.IsFeasible x
    rw [← hG_eq]
    exact @isUncertainGPFeasible_iff_detEquivalentGP ιVar κObj ιIneq κIneq _ _ _ _ Γ inst M hM _
      βObj αObj βIneq αIneq hind' hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos γ hγ x
  · intro x
    change IsUncertainGPOpt M βObj αObj βIneq αIneq γ x ↔ G.IsPrimalOpt x
    rw [← hG_eq]
    exact @isUncertainGPOpt_iff_detEquivalentGP ιVar κObj ιIneq κIneq _ _ _ _ Γ inst M hM _
      βObj αObj βIneq αIneq hind' hβObj_meas hβObj_reg hβObj_int hβObj_pos
      hβIneq_meas hβIneq_reg hβIneq_pos γ hγ x

end UncertainGPEquivalence

end UncertainGP

end Papers.arxiv_2302_01710
