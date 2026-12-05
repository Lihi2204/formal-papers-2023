module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.MDP
public import PaperLib.MeasureTheory.Constructions.FilippovSelection

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Telescoping ACOE Verification, Sandwich Bounds, and Randomized Policy Bounds

This module proves the general MDP ACOE verification theorems and telescoping inequalities used
throughout Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`):

1. **Lower and upper telescoping inequalities**: `finiteHorizonCost_sub_mul_ge_of_acoe_le`,
   `le_averageCost_of_acoe_le` (and lower semianalytic variants), Yüksel Theorem 7.1.3 upper
   bounds `finiteHorizonCost_le_of_acoe_ge`, `averageCost_le_of_acoe_ge` (both deterministic and
   randomized kernel `HistoryPolicy.ofKernel γ` forms), and finite-horizon sandwich bounds
   `acoe_finiteHorizon_sandwich`.
2. **Analytic-graph measurable selection and Theorem 1 (`ver_thm`)**:
   `exists_measurable_ae_mem_of_analyticSet_graph`, `optAverageCost_eq_of_acoe`,
   `averageCost_ofMarkov_eq_optAverageCost_of_acoe`, `eq_of_acoe`, and their bounded lower
   semianalytic counterparts.

## Main declarations

- `Papers.arxiv_2309_11744.finiteHorizonCost_sub_mul_ge_of_acoe_le`,
  `Papers.arxiv_2309_11744.le_averageCost_of_acoe_le`,
  `Papers.arxiv_2309_11744.finiteHorizonCost_le_of_acoe_ge`,
  `Papers.arxiv_2309_11744.averageCost_le_of_acoe_ge`,
  `Papers.arxiv_2309_11744.finiteHorizonCost_le_of_acoe_ge_ofKernel`,
  `Papers.arxiv_2309_11744.averageCost_le_of_acoe_ge_ofKernel`,
  `Papers.arxiv_2309_11744.acoe_finiteHorizon_sandwich`.
- `Papers.arxiv_2309_11744.exists_measurable_ae_mem_of_analyticSet_graph`,
  `Papers.arxiv_2309_11744.optAverageCost_eq_of_acoe`,
  `Papers.arxiv_2309_11744.averageCost_ofMarkov_eq_optAverageCost_of_acoe`,
  `Papers.arxiv_2309_11744.eq_of_acoe`,
  `Papers.arxiv_2309_11744.optAverageCost_eq_of_acoe_of_isLowerSemianalytic`,
  `Papers.arxiv_2309_11744.averageCost_ofMarkov_eq_optAverageCost_of_acoe_of_isLowerSemianalytic`,
  `Papers.arxiv_2309_11744.eq_of_acoe_of_isLowerSemianalytic`.

## Source correspondence

- Section 2.1: `optAverageCost_eq_of_acoe`,
  `averageCost_ofMarkov_eq_optAverageCost_of_acoe`, `eq_of_acoe`, and their
  `isLowerSemianalytic` variants.
- Section 4.1: `acoe_finiteHorizon_sandwich`.
- Section 4.3 (Yüksel Theorem 7.1.3 inequality): `averageCost_le_of_acoe_ge` and
  `averageCost_le_of_acoe_ge_ofKernel`.

## Formalization Notes

None for the general MDP verification framework; the Borel vs. lower semianalytic distinction
used downstream in Theorem 2 is isolated via `optAverageCost_eq_of_acoe_of_isLowerSemianalytic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

section Verification

variable {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]

private lemma sum_range_sub_mul_ge_of_stage {K H : ℕ → ℝ} {jstar Ch : ℝ} {T : ℕ}
    (h_stage : ∀ t, jstar + (H t - H (t + 1)) ≤ K t) (hH_bdd : ∀ t, |H t| ≤ Ch) :
    -(2 * Ch) ≤ (∑ t ∈ Finset.range T, K t) - (T : ℝ) * jstar := by
  have h_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ h_stage t
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' H T] at h_sum
  linarith [(abs_le.mp (hH_bdd 0)).1, (abs_le.mp (hH_bdd T)).2]

private lemma sum_range_le_of_stage {K H : ℕ → ℝ} {g Ch : ℝ} {T : ℕ}
    (h_stage : ∀ t, K t ≤ g + (H t - H (t + 1))) (hH_bdd : ∀ t, |H t| ≤ Ch) :
    ∑ t ∈ Finset.range T, K t ≤ (T : ℝ) * g + 2 * Ch := by
  have h_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ h_stage t
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' H T] at h_sum
  linarith [(abs_le.mp (hH_bdd 0)).2, (abs_le.mp (hH_bdd T)).1]

private lemma finiteHorizonCost_sub_mul_ge_core {U : Z → Set A}
    (hU_graph : MeasurableSet (SetValuedMap.graph U)) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_le : ∀ z, ∀ a ∈ U z, jstar + h z ≤ k z a + ∫ z', h z' ∂η (z, a))
    {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π) (z₀ : Z)
    (hh_int : ∀ t, Integrable (fun ω ↦ h (ω t).1) (policyTrajMeasure η π z₀))
    (h_succ : ∀ t, ∫ ω, h (ω (t + 1)).1 ∂(policyTrajMeasure η π z₀) =
      ∫ ω, ∫ z', h z' ∂η (ω t) ∂(policyTrajMeasure η π z₀))
    (h_ker_int : ∀ t, Integrable (fun ω ↦ ∫ z', h z' ∂η (ω t)) (policyTrajMeasure η π z₀))
    (T : ℕ) :
    -(2 * Ch) ≤ finiteHorizonCost η k π T z₀ - (T : ℝ) * jstar := by
  let μ := policyTrajMeasure η π z₀
  rw [finiteHorizonCost_def]
  refine sum_range_sub_mul_ge_of_stage (H := fun t ↦ ∫ ω, h (ω t).1 ∂μ) (fun t ↦ ?_) fun t ↦
    abs_integral_le_of_bound μ fun ω ↦ hh_bdd (ω t).1
  have hk_int : Integrable (fun ω ↦ k (ω t).1 (ω t).2) μ :=
    Integrable.of_bound (hk_meas.comp (measurable_pi_apply t)).aestronglyMeasurable Ck
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hk_bdd (ω t).1 (ω t).2)
  have h_ae : ∀ᵐ ω ∂μ, jstar + h (ω t).1 ≤ k (ω t).1 (ω t).2 + ∫ z', h z' ∂η (ω t) :=
    (ae_mem_graph_policyTrajMeasure hU_graph η hπ z₀ t).mono fun ω hω ↦
      hacoe_le (ω t).1 (ω t).2 hω
  have h_int_le := integral_mono_ae ((integrable_const jstar).add (hh_int t))
    (hk_int.add (h_ker_int t)) h_ae
  simp only [Pi.add_apply] at h_int_le
  rw [integral_add (integrable_const jstar) (hh_int t), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_add hk_int (h_ker_int t), ← h_succ t] at h_int_le
  linarith

private lemma le_averageCost_of_finiteHorizon_ge {η : ProbabilityTheory.Kernel (Z × A) Z}
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {π : HistoryPolicy Z A} (z₀ : Z) {jstar Ch : ℝ}
    (h_fh : ∀ T, -(2 * Ch) ≤ finiteHorizonCost η k π T z₀ - (T : ℝ) * jstar) :
    jstar ≤ averageCost η k π z₀ := by
  have h_ev : ∀ᶠ T : ℕ in Filter.atTop,
      jstar - 2 * Ch / (T : ℝ) ≤ (T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀ := by
    refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h1 := mul_le_mul_of_nonneg_left (h_fh T) (inv_nonneg.mpr hT_pos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at h1
    linarith [show (T : ℝ)⁻¹ * -(2 * Ch) = -(2 * Ch / (T : ℝ)) by ring]
  have h_tend : Tendsto (fun T : ℕ ↦ jstar - 2 * Ch / (T : ℝ)) Filter.atTop (𝓝 jstar) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [averageCost_def, ← h_tend.limsup_eq]
  exact limsup_le_limsup h_ev h_tend.isBoundedUnder_ge.isCoboundedUnder_le
    (isBoundedUnder_le_finiteHorizonCost_div η hk_bdd π z₀)

/-- Finite-horizon telescoping lower bound from an ACOE lower inequality (`Measurable h`). -/
lemma finiteHorizonCost_sub_mul_ge_of_acoe_le {U : Z → Set A}
    (hU_graph : MeasurableSet (SetValuedMap.graph U)) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_le : ∀ z, ∀ a ∈ U z, jstar + h z ≤ k z a + ∫ z', h z' ∂η (z, a))
    {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π) (T : ℕ) (z₀ : Z) :
    -(2 * Ch) ≤ finiteHorizonCost η k π T z₀ - (T : ℝ) * jstar :=
  finiteHorizonCost_sub_mul_ge_core hU_graph η hk_meas hk_bdd hh_bdd hacoe_le hπ z₀
    (fun t ↦ Integrable.of_bound
      (hh_meas.comp (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ch
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd (ω t).1))
    (fun t ↦ integral_succ_fst_policyTrajMeasure η π z₀ t hh_meas hh_bdd)
    (fun t ↦ Integrable.of_bound
      (hh_meas.stronglyMeasurable.integral_kernel.comp_measurable
        (measurable_pi_apply t)).aestronglyMeasurable Ch
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η (ω t)) hh_bdd))
    T

/-- Long-run average cost lower bound `jstar ≤ averageCost η k π z₀` from an ACOE lower
inequality (`Measurable h`). -/
lemma le_averageCost_of_acoe_le {U : Z → Set A}
    (hU_graph : MeasurableSet (SetValuedMap.graph U)) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_le : ∀ z, ∀ a ∈ U z, jstar + h z ≤ k z a + ∫ z', h z' ∂η (z, a))
    {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π) (z₀ : Z) :
    jstar ≤ averageCost η k π z₀ :=
  le_averageCost_of_finiteHorizon_ge hk_bdd z₀ fun T ↦
    finiteHorizonCost_sub_mul_ge_of_acoe_le hU_graph η hk_meas hk_bdd hh_meas hh_bdd hacoe_le
      hπ T z₀

/-- Finite-horizon telescoping lower bound from an ACOE lower inequality
(`IsLowerSemianalytic h`). -/
lemma finiteHorizonCost_sub_mul_ge_of_acoe_le_of_isLowerSemianalytic
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    {U : Z → Set A} (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck) {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ}
    (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_le : ∀ z, ∀ a ∈ U z, jstar + h z ≤ k z a + ∫ z', h z' ∂η (z, a))
    {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π) (T : ℕ) (z₀ : Z) :
    -(2 * Ch) ≤ finiteHorizonCost η k π T z₀ - (T : ℝ) * jstar := by
  let μ := policyTrajMeasure η π z₀
  refine finiteHorizonCost_sub_mul_ge_core hU_graph η hk_meas hk_bdd hh_bdd hacoe_le hπ z₀
    (fun t ↦ by
      let ft : (ℕ → Z × A) → Z := fun ω ↦ (ω t).1
      have hft : Measurable ft := measurable_fst.comp (measurable_pi_apply t)
      exact Integrable.of_bound ((hh_lsa.aestronglyMeasurable (μ.map ft)).comp_measurable hft) Ch
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd (ω t).1))
    (fun t ↦ integral_succ_fst_policyTrajMeasure_of_isLowerSemianalytic η π z₀ t hh_lsa hh_bdd)
    (fun t ↦ (integrable_kernel_map_succ η π z₀ t
      (hh_lsa.integrable_of_bdd _ hh_bdd)).comp_measurable (measurable_pi_apply t))
    T

/-- Long-run average cost lower bound `jstar ≤ averageCost η k π z₀` from an ACOE lower
inequality (`IsLowerSemianalytic h`). -/
lemma le_averageCost_of_acoe_le_of_isLowerSemianalytic
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    {U : Z → Set A} (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck) {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ}
    (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_le : ∀ z, ∀ a ∈ U z, jstar + h z ≤ k z a + ∫ z', h z' ∂η (z, a))
    {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π) (z₀ : Z) :
    jstar ≤ averageCost η k π z₀ :=
  le_averageCost_of_finiteHorizon_ge hk_bdd z₀ fun T ↦
    finiteHorizonCost_sub_mul_ge_of_acoe_le_of_isLowerSemianalytic hU_graph η hk_meas hk_bdd
      hh_lsa hh_bdd hacoe_le hπ T z₀

private lemma finiteHorizonCost_le_nonstationary_core (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {f : ℕ → Z → A} (hf : ∀ n, Measurable (f n)) {g : ℝ} {h : Z → ℝ} {Ch : ℝ}
    (hh_bdd : ∀ z, |h z| ≤ Ch) (z₀ : Z)
    (h_ae_f : ∀ t, ∀ᵐ ω ∂(policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov f hf) z₀),
      k (ω t).1 (f t (ω t).1) + ∫ z', h z' ∂η ((ω t).1, f t (ω t).1) ≤ g + h (ω t).1)
    (hh_int : ∀ t, Integrable (fun ω ↦ h (ω t).1)
      (policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov f hf) z₀))
    (h_succ : ∀ t,
      ∫ ω, h (ω (t + 1)).1 ∂(policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov f hf) z₀) =
        ∫ ω, ∫ z', h z' ∂η (ω t)
          ∂(policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov f hf) z₀))
    (h_ker_asm : ∀ t, AEStronglyMeasurable (fun p : Z × A ↦ ∫ z', h z' ∂η p)
      ((policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov f hf) z₀).map (fun ω ↦ ω t)))
    (h_ker_int : ∀ t, Integrable (fun ω ↦ ∫ z', h z' ∂η ((ω t).1, f t (ω t).1))
      (policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov f hf) z₀))
    (T : ℕ) :
    finiteHorizonCost η k (HistoryPolicy.ofNonstationaryMarkov f hf) T z₀ ≤
      (T : ℝ) * g + 2 * Ch := by
  let π := HistoryPolicy.ofNonstationaryMarkov f hf
  let μ := policyTrajMeasure η π z₀
  rw [finiteHorizonCost_def]
  refine sum_range_le_of_stage (H := fun t ↦ ∫ ω, h (ω t).1 ∂μ) (fun t ↦ ?_) fun t ↦
    abs_integral_le_of_bound μ fun ω ↦ hh_bdd (ω t).1
  have hk_eq : ∫ ω, k (ω t).1 (ω t).2 ∂μ = ∫ ω, k (ω t).1 (f t (ω t).1) ∂μ :=
    integral_eval_ofNonstationaryMarkov_of_bound η f hf z₀ t hk_meas.aestronglyMeasurable
      fun p ↦ hk_bdd p.1 p.2
  have hker_eq : ∫ ω, ∫ z', h z' ∂η (ω t) ∂μ =
      ∫ ω, ∫ z', h z' ∂η ((ω t).1, f t (ω t).1) ∂μ :=
    integral_eval_ofNonstationaryMarkov_of_bound η f hf z₀ t (h_ker_asm t) fun p ↦
      abs_integral_le_of_bound (η p) hh_bdd
  have hk_f_int : Integrable (fun ω ↦ k (ω t).1 (f t (ω t).1)) μ :=
    Integrable.of_bound
      ((hk_meas.comp (measurable_id.prodMk (hf t))).comp
        (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ck
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hk_bdd (ω t).1 (f t (ω t).1))
  have h_int_le := integral_mono_ae (hk_f_int.add (h_ker_int t))
    ((integrable_const g).add (hh_int t)) (h_ae_f t)
  simp only [Pi.add_apply] at h_int_le
  rw [integral_add hk_f_int (h_ker_int t), ← hk_eq, ← hker_eq, ← h_succ t,
    integral_add (integrable_const g) (hh_int t), integral_const, smul_eq_mul,
    probReal_univ, one_mul] at h_int_le
  linarith

private lemma averageCost_le_of_finiteHorizon_le (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {π : HistoryPolicy Z A} (z₀ : Z) {g Ch : ℝ}
    (h_fh : ∀ T, finiteHorizonCost η k π T z₀ ≤ (T : ℝ) * g + 2 * Ch) :
    averageCost η k π z₀ ≤ g := by
  have h_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀ ≤ g + 2 * Ch / (T : ℝ) := by
    refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h1 := mul_le_mul_of_nonneg_left (h_fh T) (inv_nonneg.mpr hT_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at h1
    linarith [show (T : ℝ)⁻¹ * (2 * Ch) = 2 * Ch / (T : ℝ) by ring]
  have h_tend : Tendsto (fun T : ℕ ↦ g + 2 * Ch / (T : ℝ)) Filter.atTop (𝓝 g) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [averageCost_def, ← h_tend.limsup_eq]
  exact limsup_le_limsup h_ev
    (isBoundedUnder_ge_finiteHorizonCost_div η hk_bdd π z₀).isCoboundedUnder_le
    h_tend.isBoundedUnder_le

/-- Yüksel Theorem 7.1.3 finite-horizon upper bound for a stationary Markov policy
(`Measurable h`). -/
lemma finiteHorizonCost_le_of_acoe_ge (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {f : Z → A} (hf : Measurable f) {g : ℝ} {h : Z → ℝ} {Ch : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_ge : ∀ z, k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ g + h z) (T : ℕ) (z₀ : Z) :
    finiteHorizonCost η k (HistoryPolicy.ofMarkov f hf) T z₀ ≤ (T : ℝ) * g + 2 * Ch := by
  rw [HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov f hf]
  refine finiteHorizonCost_le_nonstationary_core η hk_meas hk_bdd (fun _ ↦ hf) hh_bdd z₀
    (fun _ ↦ Eventually.of_forall fun ω ↦ hacoe_ge (ω _).1)
    (fun t ↦ Integrable.of_bound
      (hh_meas.comp (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ch
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd (ω t).1))
    (fun t ↦ integral_succ_fst_policyTrajMeasure η _ z₀ t hh_meas hh_bdd)
    (fun _ ↦ hh_meas.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    (fun t ↦ Integrable.of_bound
      ((hh_meas.stronglyMeasurable.integral_kernel.comp_measurable
        (measurable_id.prodMk hf)).comp_measurable
          (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ch
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η ((ω t).1, f (ω t).1)) hh_bdd))
    T

/-- Yüksel Theorem 7.1.3 average-cost upper bound `averageCost η k (.ofMarkov f hf) z₀ ≤ g`
(`Measurable h`). -/
lemma averageCost_le_of_acoe_ge (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {f : Z → A} (hf : Measurable f) {g : ℝ} {h : Z → ℝ} {Ch : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_ge : ∀ z, k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ g + h z) (z₀ : Z) :
    averageCost η k (HistoryPolicy.ofMarkov f hf) z₀ ≤ g :=
  averageCost_le_of_finiteHorizon_le η hk_bdd z₀ fun T ↦
    finiteHorizonCost_le_of_acoe_ge η hk_meas hk_bdd hf hh_meas hh_bdd hacoe_ge T z₀

/-- Yüksel Theorem 7.1.3 finite-horizon upper bound for a stationary randomized Markov policy
`HistoryPolicy.ofKernel γ`. -/
lemma finiteHorizonCost_le_of_acoe_ge_ofKernel (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (γ : ProbabilityTheory.Kernel Z A) [ProbabilityTheory.IsMarkovKernel γ]
    {g : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_ge : ∀ z,
      (∫ a, k z a ∂(γ z)) + ∫ a, (∫ z', h z' ∂η (z, a)) ∂(γ z) ≤ g + h z)
    (T : ℕ) (z₀ : Z) :
    finiteHorizonCost η k (HistoryPolicy.ofKernel γ) T z₀ ≤ (T : ℝ) * g + 2 * Ch := by
  let π := HistoryPolicy.ofKernel γ
  let μ := policyTrajMeasure η π z₀
  rw [finiteHorizonCost_def]
  refine sum_range_le_of_stage (H := fun t ↦ ∫ ω, h (ω t).1 ∂μ) (fun t ↦ ?_) fun t ↦
    abs_integral_le_of_bound μ fun ω ↦ hh_bdd (ω t).1
  have hk_eq : ∫ ω, k (ω t).1 (ω t).2 ∂μ =
      ∫ ω, ∫ a, k (ω t).1 a ∂(γ (ω t).1) ∂μ :=
    integral_eval_ofKernel η γ z₀ t hk_meas fun p ↦ hk_bdd p.1 p.2
  have hker_meas : Measurable (fun p : Z × A ↦ ∫ z', h z' ∂η p) :=
    hh_meas.stronglyMeasurable.integral_kernel.measurable
  have hker_bdd : ∀ p : Z × A, |∫ z', h z' ∂η p| ≤ Ch := fun p ↦
    abs_integral_le_of_bound (η p) hh_bdd
  have hker_eq : ∫ ω, ∫ z', h z' ∂η (ω t) ∂μ =
      ∫ ω, ∫ a, (∫ z', h z' ∂η ((ω t).1, a)) ∂(γ (ω t).1) ∂μ :=
    integral_eval_ofKernel η γ z₀ t hker_meas hker_bdd
  have h_succ := integral_succ_fst_policyTrajMeasure η π z₀ t hh_meas hh_bdd
  have hh_int : Integrable (fun ω ↦ h (ω t).1) μ :=
    Integrable.of_bound
      (hh_meas.comp (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ch
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd (ω t).1)
  have hk_int : Integrable (fun ω ↦ ∫ a, k (ω t).1 a ∂(γ (ω t).1)) μ :=
    Integrable.of_bound
      ((hk_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := γ)).comp_measurable
        (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ck
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using
          abs_integral_le_of_bound (γ (ω t).1) fun a ↦ hk_bdd (ω t).1 a)
  have hker_int : Integrable (fun ω ↦ ∫ a, (∫ z', h z' ∂η ((ω t).1, a)) ∂(γ (ω t).1)) μ :=
    Integrable.of_bound
      ((hker_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := γ)).comp_measurable
        (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable Ch
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using
          abs_integral_le_of_bound (γ (ω t).1) fun a ↦ hker_bdd ((ω t).1, a))
  have h_ae : ∀ᵐ ω ∂μ,
      (∫ a, k (ω t).1 a ∂(γ (ω t).1)) + ∫ a, (∫ z', h z' ∂η ((ω t).1, a)) ∂(γ (ω t).1) ≤
        g + h (ω t).1 :=
    Eventually.of_forall fun ω ↦ hacoe_ge (ω t).1
  have h_int_le := integral_mono_ae (hk_int.add hker_int)
    ((integrable_const g).add hh_int) h_ae
  simp only [Pi.add_apply] at h_int_le
  rw [integral_add hk_int hker_int, ← hk_eq, ← hker_eq, ← h_succ,
    integral_add (integrable_const g) hh_int, integral_const, smul_eq_mul,
    probReal_univ, one_mul] at h_int_le
  linarith

/-- Yüksel Theorem 7.1.3 average-cost upper bound `averageCost η k (.ofKernel γ) z₀ ≤ g` for a
stationary randomized Markov policy `HistoryPolicy.ofKernel γ`. -/
lemma averageCost_le_of_acoe_ge_ofKernel (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (γ : ProbabilityTheory.Kernel Z A) [ProbabilityTheory.IsMarkovKernel γ]
    {g : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_ge : ∀ z,
      (∫ a, k z a ∂(γ z)) + ∫ a, (∫ z', h z' ∂η (z, a)) ∂(γ z) ≤ g + h z)
    (z₀ : Z) :
    averageCost η k (HistoryPolicy.ofKernel γ) z₀ ≤ g :=
  averageCost_le_of_finiteHorizon_le η hk_bdd z₀ fun T ↦
    finiteHorizonCost_le_of_acoe_ge_ofKernel η hk_meas hk_bdd γ hh_meas hh_bdd hacoe_ge T z₀

/-- Yüksel Theorem 7.1.3 finite-horizon upper bound for a stationary Markov policy
(`IsLowerSemianalytic h`). -/
lemma finiteHorizonCost_le_of_acoe_ge_of_isLowerSemianalytic
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck) {f : Z → A} (hf : Measurable f) {g : ℝ}
    {h : Z → ℝ} {Ch : ℝ} (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_ge : ∀ z, k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ g + h z) (T : ℕ) (z₀ : Z) :
    finiteHorizonCost η k (HistoryPolicy.ofMarkov f hf) T z₀ ≤ (T : ℝ) * g + 2 * Ch := by
  rw [HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov f hf]
  let π := HistoryPolicy.ofNonstationaryMarkov (fun _ ↦ f) (fun _ ↦ hf)
  let μ := policyTrajMeasure η π z₀
  have h_ker : ∀ t, Integrable (fun p : Z × A ↦ ∫ z', h z' ∂(η p)) (μ.map (fun ω ↦ ω t)) :=
    fun t ↦ integrable_kernel_map_succ η π z₀ t (hh_lsa.integrable_of_bdd _ hh_bdd)
  have h_ker_f : ∀ t, Integrable (fun ω ↦ ∫ z', h z' ∂η ((ω t).1, f (ω t).1)) μ := fun t ↦ by
    have hk_t := h_ker t
    rw [map_eval_policyTrajMeasure_ofNonstationaryMarkov] at hk_t
    exact ((integrable_map_measure hk_t.aestronglyMeasurable
      (measurable_id.prodMk hf).aemeasurable).mp hk_t).comp_measurable
      (measurable_fst.comp (measurable_pi_apply t))
  refine finiteHorizonCost_le_nonstationary_core η hk_meas hk_bdd (fun _ ↦ hf) hh_bdd z₀
    (fun _ ↦ Eventually.of_forall fun ω ↦ hacoe_ge (ω _).1)
    (fun t ↦ by
      let ft : (ℕ → Z × A) → Z := fun ω ↦ (ω t).1
      have hft : Measurable ft := measurable_fst.comp (measurable_pi_apply t)
      exact Integrable.of_bound ((hh_lsa.aestronglyMeasurable (μ.map ft)).comp_measurable hft) Ch
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd (ω t).1))
    (fun t ↦ integral_succ_fst_policyTrajMeasure_of_isLowerSemianalytic η π z₀ t hh_lsa hh_bdd)
    (fun t ↦ (h_ker t).aestronglyMeasurable) h_ker_f T

/-- Yüksel Theorem 7.1.3 average-cost upper bound `averageCost η k (.ofMarkov f hf) z₀ ≤ g`
(`IsLowerSemianalytic h`). -/
lemma averageCost_le_of_acoe_ge_of_isLowerSemianalytic
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck) {f : Z → A} (hf : Measurable f) {g : ℝ}
    {h : Z → ℝ} {Ch : ℝ} (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe_ge : ∀ z, k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ g + h z) (z₀ : Z) :
    averageCost η k (HistoryPolicy.ofMarkov f hf) z₀ ≤ g :=
  averageCost_le_of_finiteHorizon_le η hk_bdd z₀ fun T ↦
    finiteHorizonCost_le_of_acoe_ge_of_isLowerSemianalytic η hk_meas hk_bdd hf hh_lsa hh_bdd
      hacoe_ge T z₀

private lemma bddBelow_acoe_image {U : Z → Set A} (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {h : Z → ℝ} {M : ℝ} (hh_bdd : ∀ z, |h z| ≤ M) (z : Z) :
    BddBelow ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z) := by
  refine ⟨-Ck - M, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  have h1 := (abs_le.mp (hk_bdd z a)).1
  have h2 := (abs_le.mp (abs_integral_le_of_bound (η (z, a)) hh_bdd)).1
  linarith

private lemma acoe_le_of_eq {U : Z → Set A} (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {M : ℝ} (hh_bdd : ∀ z, |h z| ≤ M)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    (z : Z) {a : A} (ha : a ∈ U z) :
    jstar + h z ≤ k z a + ∫ z', h z' ∂η (z, a) := by
  rw [hacoe z]
  exact csInf_le (bddBelow_acoe_image η hk_bdd hh_bdd z) ⟨a, ha, rfl⟩

/-- Finite-horizon sandwich bound (`-(2 * M / T) ≤ K_T^*/T - j^* ≤ K_T(f)/T - j^* ≤ 2 * M / T`)
for any ACOE solution `(jstar, h)` with `|h| ≤ M` and attaining measurable selector `f`. -/
theorem acoe_finiteHorizon_sandwich {U : Z → Set A}
    (hU_graph : MeasurableSet (SetValuedMap.graph U)) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {M : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ M)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    {f : Z → A} (hf : Measurable f) (hfU : ∀ z, f z ∈ U z)
    (hf_min : ∀ z, jstar + h z = k z (f z) + ∫ z', h z' ∂η (z, f z))
    {T : ℕ} (hT : 0 < T) (z₀ : Z) :
    -(2 * M / (T : ℝ)) ≤ optFiniteHorizonCost U η k T z₀ / (T : ℝ) - jstar ∧
      optFiniteHorizonCost U η k T z₀ / (T : ℝ) - jstar ≤
        finiteHorizonCost η k (HistoryPolicy.ofMarkov f hf) T z₀ / (T : ℝ) - jstar ∧
      finiteHorizonCost η k (HistoryPolicy.ofMarkov f hf) T z₀ / (T : ℝ) - jstar ≤
        2 * M / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hU_meas : ∀ z, MeasurableSet (U z) := fun z ↦
    (measurable_const.prodMk measurable_id) hU_graph
  have hf_adm : IsAdmissiblePolicy U (HistoryPolicy.ofMarkov f hf) :=
    isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hf hfU
  have h_le : -(2 * M / (T : ℝ)) ≤ optFiniteHorizonCost U η k T z₀ / (T : ℝ) - jstar := by
    have h_inf : (T : ℝ) * jstar - 2 * M ≤ optFiniteHorizonCost U η k T z₀ := by
      have : Nonempty {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} :=
        ⟨⟨HistoryPolicy.ofMarkov f hf, hf_adm⟩⟩
      rw [optFiniteHorizonCost_def]
      refine le_ciInf fun π ↦ ?_
      have h_ge := finiteHorizonCost_sub_mul_ge_of_acoe_le hU_graph η hk_meas hk_bdd hh_meas hh_bdd
        (fun z a ha ↦ acoe_le_of_eq η hk_bdd hh_bdd hacoe z ha) π.2 T z₀
      linarith
    have h1 := div_le_div_of_nonneg_right h_inf hT_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hT_pos.ne'] at h1
    linarith
  have h_mid : optFiniteHorizonCost U η k T z₀ / (T : ℝ) - jstar ≤
      finiteHorizonCost η k (HistoryPolicy.ofMarkov f hf) T z₀ / (T : ℝ) - jstar := by
    gcongr
    exact optFiniteHorizonCost_le_of_isAdmissiblePolicy η hk_bdd hf_adm T z₀
  have h_ge : finiteHorizonCost η k (HistoryPolicy.ofMarkov f hf) T z₀ / (T : ℝ) - jstar ≤
      2 * M / (T : ℝ) := by
    have h_ub := finiteHorizonCost_le_of_acoe_ge η hk_meas hk_bdd hf hh_meas hh_bdd
      (fun z ↦ (hf_min z).ge) T z₀
    have h1 := div_le_div_of_nonneg_right h_ub hT_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hT_pos.ne'] at h1
    linarith
  exact ⟨h_le, h_mid, h_ge⟩

/-- Almost-everywhere Borel measurable selection for a correspondence `Φ : Z → Set A` with
analytic graph into a nonempty Suslin Borel space `A`. -/
theorem exists_measurable_ae_mem_of_analyticSet_graph
    [TopologicalSpace Z] [IsSuslinSpace Z] [BorelSpace Z]
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    (μ : Measure Z) [SFinite μ] {Φ : Z → Set A}
    (hΦ_an : AnalyticSet (SetValuedMap.graph Φ)) (hΦ_ne : ∀ᵐ z ∂μ, (Φ z).Nonempty) :
    ∃ f : Z → A, Measurable f ∧ ∀ᵐ z ∂μ, f z ∈ Φ z := by
  rcases (SetValuedMap.graph Φ).eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨fun _ ↦ Classical.arbitrary A, measurable_const, ?_⟩
    filter_upwards [hΦ_ne] with z ⟨a, ha⟩
    exfalso
    have hmem : (z, a) ∈ SetValuedMap.graph Φ := ha
    rw [h_empty] at hmem
    exact hmem
  · have h_sus : IsSuslinSpace (↥(SetValuedMap.graph Φ)) := hΦ_an.isSuslinSpace
    have h_ne_sub : Nonempty (↥(SetValuedMap.graph Φ)) := h_ne.to_subtype
    obtain ⟨ψ, hψ_cont, hψ_surj⟩ :=
      @IsSuslinSpace.exists_nat_nat_continuous_surjective (↥(SetValuedMap.graph Φ))
        _ h_sus h_ne_sub
    let φ : (ℕ → ℕ) → Z × A := Subtype.val ∘ ψ
    have hφ_cont : Continuous φ := continuous_subtype_val.comp hψ_cont
    have hφ_range : Set.range φ = SetValuedMap.graph Φ := by
      rw [Set.range_comp, hψ_surj.range_eq, Set.image_univ, Subtype.range_coe]
    let Ψ : Z → Set (ℕ → ℕ) := fun z ↦ {α : ℕ → ℕ | (φ α).1 = z}
    have hΨ_graph : MeasurableSet (SetValuedMap.graph Ψ) := by
      have h_eq : SetValuedMap.graph Ψ =
          (fun p : Z × (ℕ → ℕ) ↦ ((φ p.2).1, p.1)) ⁻¹' Set.diagonal Z := by
        ext ⟨z, α⟩; simp [Ψ, SetValuedMap.mem_graph_iff]
      rw [h_eq]
      exact ((continuous_fst.comp hφ_cont).measurable.comp measurable_snd |>.prodMk
        measurable_fst) measurableSet_diagonal
    have hΨ_ne : ∀ᵐ z ∂μ, (Ψ z).Nonempty := by
      filter_upwards [hΦ_ne] with z ⟨a, ha⟩
      have hmem : (z, a) ∈ Set.range φ := by rw [hφ_range]; exact ha
      obtain ⟨α, hα⟩ := hmem
      exact ⟨α, congrArg Prod.fst hα⟩
    obtain ⟨σ, hσ_meas, hσ_mem⟩ := exists_measurable_ae_mem_of_measurableSet_graph μ hΨ_graph hΨ_ne
    refine ⟨fun z ↦ (φ (σ z)).2, (continuous_snd.comp hφ_cont).measurable.comp hσ_meas, ?_⟩
    filter_upwards [hσ_mem] with z hz
    have hmem : φ (σ z) ∈ SetValuedMap.graph Φ := by rw [← hφ_range]; exact Set.mem_range_self _
    have hmem' : (φ (σ z)).2 ∈ Φ (φ (σ z)).1 := hmem
    rw [hz] at hmem'
    exact hmem'

private lemma exists_patched_selector {U : Z → Set A} (g₀ : Z → A) (hg₀ : Measurable g₀)
    (hg₀_mem : ∀ z, g₀ z ∈ U z) (η : ProbabilityTheory.Kernel (Z × A) Z) {k : Z → A → ℝ}
    {jstar : ℝ} {h : Z → ℝ} (ν : Measure Z)
    (h_sel : ∃ f : Z → A, Measurable f ∧
      ∀ᵐ z ∂ν, f z ∈ U z ∧ k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ jstar + h z) :
    ∃ f' : Z → A, Measurable f' ∧ (∀ z, f' z ∈ U z) ∧
      ∀ᵐ z ∂ν, k z (f' z) + ∫ z', h z' ∂η (z, f' z) ≤ jstar + h z := by
  classical
  obtain ⟨f, hf_meas, hf_ae⟩ := h_sel
  let bad : Set Z := {z | ¬ (f z ∈ U z ∧ k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ jstar + h z)}
  obtain ⟨N, hbad_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hf_ae)
  have h_not_N : ∀ᵐ z ∂ν, z ∉ N := by
    rw [ae_iff]
    simpa [Set.compl_def] using hN_null
  refine ⟨fun z ↦ if z ∈ N then g₀ z else f z, Measurable.ite hN_meas hg₀ hf_meas, fun z ↦ ?_, ?_⟩
  · by_cases hz : z ∈ N
    · simp [hz, hg₀_mem z]
    · have hz_good : z ∉ bad := fun hb ↦ hz (hbad_sub hb)
      simp only [bad, Set.mem_ofPred_eq, not_not] at hz_good
      simp [hz, hz_good.1]
  · filter_upwards [h_not_N] with z hz
    have hz_good : z ∉ bad := fun hb ↦ hz (hbad_sub hb)
    simp only [bad, Set.mem_ofPred_eq, not_not] at hz_good
    simpa [hz] using hz_good.2

private lemma exists_nonstationary_eps_policy_of_step {U : Z → Set A}
    (hU_graph : MeasurableSet (SetValuedMap.graph U)) (g₀ : Z → A) (hg₀ : Measurable g₀)
    (hg₀_mem : ∀ z, g₀ z ∈ U z) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_bdd : ∀ z, |h z| ≤ Ch)
    (h_step_sel : ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
      ∃ f : Z → A, Measurable f ∧
        ∀ᵐ z ∂ν, f z ∈ U z ∧ k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ jstar + h z)
    (z₀ : Z)
    (hh_int_map : ∀ (π : HistoryPolicy Z A) t,
      Integrable h ((policyTrajMeasure η π z₀).map (fun ω ↦ (ω t).1)))
    (h_succ : ∀ (π : HistoryPolicy Z A) t,
      ∫ ω, h (ω (t + 1)).1 ∂(policyTrajMeasure η π z₀) =
        ∫ ω, ∫ z', h z' ∂η (ω t) ∂(policyTrajMeasure η π z₀)) :
    ∃ (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n)),
      IsAdmissiblePolicy U (HistoryPolicy.ofNonstationaryMarkov g hg) ∧
        averageCost η k (HistoryPolicy.ofNonstationaryMarkov g hg) z₀ ≤ jstar := by
  let S := {f : Z → A // Measurable f}
  have h_patched : ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
      ∃ f' : Z → A, Measurable f' ∧ (∀ z, f' z ∈ U z) ∧
        ∀ᵐ z ∂ν, k z (f' z) + ∫ z', h z' ∂η (z, f' z) ≤ jstar + h z :=
    fun ν _ ↦ exists_patched_selector g₀ hg₀ hg₀_mem η ν (h_step_sel ν)
  let stepRec : ℕ → Σ' (ν : Measure Z) (_ : S), IsProbabilityMeasure ν :=
    Nat.rec ⟨Measure.dirac z₀, ⟨(h_patched (Measure.dirac z₀)).choose,
        (h_patched (Measure.dirac z₀)).choose_spec.1⟩, inferInstance⟩ fun _ prev ↦
      let ν' : Measure Z := (η.comap (fun z ↦ (z, prev.2.1.1 z))
        (measurable_id.prodMk prev.2.1.2)) ∘ₘ prev.1
      have : IsProbabilityMeasure prev.1 := prev.2.2
      have : IsProbabilityMeasure ν' := inferInstance
      ⟨ν', ⟨(h_patched ν').choose, (h_patched ν').choose_spec.1⟩, inferInstance⟩
  let g : ℕ → Z → A := fun n ↦ (stepRec n).2.1.1
  let hg : ∀ n, Measurable (g n) := fun n ↦ (stepRec n).2.1.2
  let π := HistoryPolicy.ofNonstationaryMarkov g hg
  let μ := policyTrajMeasure η π z₀
  have hU_meas : ∀ z, MeasurableSet (U z) := fun z ↦
    (measurable_const.prodMk measurable_id) hU_graph
  have hgU : ∀ n z, g n z ∈ U z := fun n z ↦ by
    cases n with
    | zero => exact (h_patched (Measure.dirac z₀)).choose_spec.2.1 z
    | succ m =>
      have : IsProbabilityMeasure (stepRec m).1 := (stepRec m).2.2
      exact (h_patched _).choose_spec.2.1 z
  have hπ_adm : IsAdmissiblePolicy U π :=
    isAdmissiblePolicy_ofNonstationaryMarkov_of_measurableSet hU_meas hg hgU
  have h_law : ∀ t, μ.map (fun ω ↦ (ω t).1) = (stepRec t).1 := fun t ↦ by
    induction t with
    | zero => exact map_eval_zero_fst_policyTrajMeasure η π z₀
    | succ m ih =>
      rw [map_eval_succ_fst_policyTrajMeasure, map_eval_policyTrajMeasure_ofNonstationaryMarkov, ih]
      change η ∘ₘ (((stepRec m).1).map (fun z ↦ (z, g m z))) =
        (η.comap (fun z ↦ (z, g m z)) (measurable_id.prodMk (hg m))) ∘ₘ (stepRec m).1
      have hmap : ((stepRec m).1).map (fun z ↦ (z, g m z)) =
          (ProbabilityTheory.Kernel.deterministic (fun z ↦ (z, g m z))
            (measurable_id.prodMk (hg m))) ∘ₘ (stepRec m).1 :=
        (Measure.deterministic_comp_eq_map (f := fun z ↦ (z, g m z))
          (measurable_id.prodMk (hg m))).symm
      rw [hmap, Measure.comp_assoc, ProbabilityTheory.Kernel.comp_deterministic_eq_comap]
  refine ⟨g, hg, hπ_adm, averageCost_le_of_finiteHorizon_le η hk_bdd z₀ (Ch := Ch) fun T ↦ ?_⟩
  have h_ae_ω : ∀ t, ∀ᵐ ω ∂μ,
      k (ω t).1 (g t (ω t).1) + ∫ z', h z' ∂η ((ω t).1, g t (ω t).1) ≤ jstar + h (ω t).1 := by
    intro t
    have h_in_ae : ∀ᵐ z ∂(stepRec t).1,
        k z (g t z) + ∫ z', h z' ∂η (z, g t z) ≤ jstar + h z := by
      cases t with
      | zero => exact (h_patched (Measure.dirac z₀)).choose_spec.2.2
      | succ m =>
        have : IsProbabilityMeasure (stepRec m).1 := (stepRec m).2.2
        exact (h_patched _).choose_spec.2.2
    rw [← h_law t] at h_in_ae
    exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply t)).aemeasurable h_in_ae
  have h_ker : ∀ t, Integrable (fun p : Z × A ↦ ∫ z', h z' ∂(η p)) (μ.map (fun ω ↦ ω t)) :=
    fun t ↦ integrable_kernel_map_succ η π z₀ t (hh_int_map π (t + 1))
  have hh_path : ∀ t, Integrable (fun ω ↦ h (ω t).1) μ := fun t ↦ by
    let ft : (ℕ → Z × A) → Z := fun ω ↦ (ω t).1
    have hft : Measurable ft := measurable_fst.comp (measurable_pi_apply t)
    exact (integrable_map_measure (hh_int_map π t).aestronglyMeasurable
      hft.aemeasurable).mp (hh_int_map π t)
  have h_ker_g : ∀ t, Integrable (fun ω ↦ ∫ z', h z' ∂η ((ω t).1, g t (ω t).1)) μ := fun t ↦ by
    have hk_m := h_ker t
    rw [map_eval_policyTrajMeasure_ofNonstationaryMarkov] at hk_m
    exact ((integrable_map_measure hk_m.aestronglyMeasurable
      (measurable_id.prodMk (hg t)).aemeasurable).mp hk_m).comp_measurable
      (measurable_fst.comp (measurable_pi_apply t))
  exact finiteHorizonCost_le_nonstationary_core η hk_meas hk_bdd hg hh_bdd z₀ h_ae_ω
    hh_path (h_succ π) (fun t ↦ (h_ker t).aestronglyMeasurable) h_ker_g T

/-- Existence of a `δ`-optimal deterministic nonstationary Markov policy from a Borel ACOE
solution `(jstar, h)`. -/
theorem exists_ofNonstationaryMarkov_averageCost_le_of_acoe
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (g₀ : Z → A) (hg₀ : Measurable g₀) (hg₀_mem : ∀ z, g₀ z ∈ U z)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    {δ : ℝ} (hδ : 0 < δ) (z₀ : Z) :
    ∃ (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n)),
      IsAdmissiblePolicy U (HistoryPolicy.ofNonstationaryMarkov g hg) ∧
        averageCost η k (HistoryPolicy.ofNonstationaryMarkov g hg) z₀ ≤ jstar + δ := by
  have h_step_sel : ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
      ∃ f : Z → A, Measurable f ∧
        ∀ᵐ z ∂ν, f z ∈ U z ∧ k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ (jstar + δ) + h z := by
    intro ν _
    let Φ : Z → Set A := fun z ↦ {a ∈ U z | k z a + ∫ z', h z' ∂η (z, a) ≤ (jstar + δ) + h z}
    have hΦ_graph : MeasurableSet (SetValuedMap.graph Φ) := by
      let F : Z × A → ℝ := fun p ↦ k p.1 p.2 + (∫ z', h z' ∂η p) - h p.1
      have hF_meas : Measurable F :=
        (hk_meas.add hh_meas.stronglyMeasurable.integral_kernel.measurable).sub
          (hh_meas.comp measurable_fst)
      have h_eq : SetValuedMap.graph Φ = SetValuedMap.graph U ∩ F ⁻¹' Set.Iic (jstar + δ) := by
        ext ⟨z, a⟩
        simp only [Φ, SetValuedMap.mem_graph_iff, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Iic, Set.mem_ofPred_eq, F]
        exact ⟨fun ⟨ha, hle⟩ ↦ ⟨ha, by linarith⟩, fun ⟨ha, hle⟩ ↦ ⟨ha, by linarith⟩⟩
      rw [h_eq]
      exact hU_graph.inter (hF_meas measurableSet_Iic)
    have hΦ_ne : ∀ᵐ z ∂ν, (Φ z).Nonempty := Eventually.of_forall fun z ↦ by
      have h_lt : sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z) < (jstar + δ) + h z := by
        linarith [hacoe z]
      obtain ⟨_, ⟨a, haU, rfl⟩, ha_lt⟩ :=
        (csInf_lt_iff (bddBelow_acoe_image η hk_bdd hh_bdd z) ((hU_ne z).image _)).1 h_lt
      exact ⟨a, haU, ha_lt.le⟩
    exact exists_measurable_ae_mem_of_measurableSet_graph ν hΦ_graph hΦ_ne
  exact exists_nonstationary_eps_policy_of_step hU_graph g₀ hg₀ hg₀_mem η hk_meas hk_bdd hh_bdd
    h_step_sel z₀
    (fun _ _ ↦ Integrable.of_bound hh_meas.aestronglyMeasurable Ch
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hh_bdd z))
    (fun π t ↦ integral_succ_fst_policyTrajMeasure η π z₀ t hh_meas hh_bdd)

/-- **Theorem 1 (ACOE Verification, Borel case)**: if `(jstar, h)` solves the ACOE with bounded
measurable `h` and `U` admits a measurable selector `g₀`, then `optAverageCost U η k z₀ = jstar`
for every initial state `z₀`. -/
theorem optAverageCost_eq_of_acoe
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (g₀ : Z → A) (hg₀ : Measurable g₀) (hg₀_mem : ∀ z, g₀ z ∈ U z)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    (z₀ : Z) :
    optAverageCost U η k z₀ = jstar := by
  have hU_meas : ∀ z, MeasurableSet (U z) := fun z ↦
    (measurable_const.prodMk measurable_id) hU_graph
  have h_adm₀ : IsAdmissiblePolicy U (HistoryPolicy.ofMarkov g₀ hg₀) :=
    isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hg₀ hg₀_mem
  have : Nonempty {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} :=
    ⟨⟨HistoryPolicy.ofMarkov g₀ hg₀, h_adm₀⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨g, hg, hπ_adm, h_cost⟩ := exists_ofNonstationaryMarkov_averageCost_le_of_acoe hU_ne
      hU_graph g₀ hg₀ hg₀_mem η hk_meas hk_bdd hh_meas hh_bdd hacoe hδ z₀
    exact (optAverageCost_le_of_isAdmissiblePolicy η hk_bdd hπ_adm z₀).trans h_cost
  · rw [optAverageCost_def]
    exact le_ciInf fun π ↦ le_averageCost_of_acoe_le hU_graph η hk_meas hk_bdd hh_meas hh_bdd
      (fun z a ha ↦ acoe_le_of_eq η hk_bdd hh_bdd hacoe z ha) π.2 z₀

/-- **Theorem 1 Part (ii) (Borel case)**: any measurable selector `gstar` attaining the ACOE
infimum pointwise induces an optimal stationary deterministic Markov policy. -/
theorem averageCost_ofMarkov_eq_optAverageCost_of_acoe
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    {gstar : Z → A} (hgstar : Measurable gstar) (hgstar_mem : ∀ z, gstar z ∈ U z)
    (hgstar_min : ∀ z, jstar + h z = k z (gstar z) + ∫ z', h z' ∂η (z, gstar z))
    (z₀ : Z) :
    averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z₀ = optAverageCost U η k z₀ ∧
      averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z₀ = jstar := by
  have h_opt := optAverageCost_eq_of_acoe hU_ne hU_graph gstar hgstar hgstar_mem η hk_meas hk_bdd
    hh_meas hh_bdd hacoe z₀
  have hU_meas : ∀ z, MeasurableSet (U z) := fun z ↦
    (measurable_const.prodMk measurable_id) hU_graph
  have h_adm := isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hgstar hgstar_mem
  have h_eq : averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z₀ = jstar :=
    le_antisymm (averageCost_le_of_acoe_ge η hk_meas hk_bdd hgstar hh_meas hh_bdd
        (fun z ↦ (hgstar_min z).ge) z₀)
      (le_averageCost_of_acoe_le hU_graph η hk_meas hk_bdd hh_meas hh_bdd
        (fun z a ha ↦ acoe_le_of_eq η hk_bdd hh_bdd hacoe z ha) h_adm z₀)
  exact ⟨h_eq.trans h_opt.symm, h_eq⟩

/-- Uniqueness of the ACOE constant `jstar` for Borel ACOE solutions. -/
theorem eq_of_acoe
    [Nonempty Z]
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (g₀ : Z → A) (hg₀ : Measurable g₀) (hg₀_mem : ∀ z, g₀ z ∈ U z)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar₁ jstar₂ : ℝ} {h₁ h₂ : Z → ℝ} {Ch₁ Ch₂ : ℝ}
    (hh₁_meas : Measurable h₁) (hh₁_bdd : ∀ z, |h₁ z| ≤ Ch₁)
    (hacoe₁ : ∀ z, jstar₁ + h₁ z = sInf ((fun a ↦ k z a + ∫ z', h₁ z' ∂η (z, a)) '' U z))
    (hh₂_meas : Measurable h₂) (hh₂_bdd : ∀ z, |h₂ z| ≤ Ch₂)
    (hacoe₂ : ∀ z, jstar₂ + h₂ z = sInf ((fun a ↦ k z a + ∫ z', h₂ z' ∂η (z, a)) '' U z)) :
    jstar₁ = jstar₂ := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact (optAverageCost_eq_of_acoe hU_ne hU_graph g₀ hg₀ hg₀_mem η hk_meas hk_bdd
    hh₁_meas hh₁_bdd hacoe₁ z₀).symm.trans
    (optAverageCost_eq_of_acoe hU_ne hU_graph g₀ hg₀ hg₀_mem η hk_meas hk_bdd
      hh₂_meas hh₂_bdd hacoe₂ z₀)

/-- Existence of a `δ`-optimal deterministic nonstationary Markov policy from a lower
semianalytic ACOE solution `(jstar, h)`. -/
theorem exists_ofNonstationaryMarkov_averageCost_le_of_acoe_of_isLowerSemianalytic
    [TopologicalSpace Z] [IsSuslinSpace Z] [BorelSpace Z]
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    [BorelSpace (Z × A)]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (g₀ : Z → A) (hg₀ : Measurable g₀) (hg₀_mem : ∀ z, g₀ z ∈ U z)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    {δ : ℝ} (hδ : 0 < δ) (z₀ : Z) :
    ∃ (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n)),
      IsAdmissiblePolicy U (HistoryPolicy.ofNonstationaryMarkov g hg) ∧
        averageCost η k (HistoryPolicy.ofNonstationaryMarkov g hg) z₀ ≤ jstar + δ := by
  have h_step_sel : ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
      ∃ f : Z → A, Measurable f ∧
        ∀ᵐ z ∂ν, f z ∈ U z ∧ k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ (jstar + δ) + h z := by
    intro ν _
    have h_asm : AEStronglyMeasurable h ν := hh_lsa.aestronglyMeasurable _
    let hB : Z → ℝ := h_asm.mk h
    have hhB_meas : Measurable hB := h_asm.stronglyMeasurable_mk.measurable
    have h_ae_eq : h =ᵐ[ν] hB := h_asm.ae_eq_mk
    let Φ : Z → Set A := fun z ↦ {a ∈ U z | k z a + ∫ z', h z' ∂η (z, a) ≤ (jstar + δ) + hB z}
    have hΦ_an : AnalyticSet (SetValuedMap.graph Φ) := by
      let F : Z × A → ℝ := fun p ↦ k p.1 p.2 + (∫ z', h z' ∂η p) + (-hB p.1)
      have hF_lsa : IsLowerSemianalytic F :=
        (hk_meas.isLowerSemianalytic.add
          (isLowerSemianalytic_integral_kernel_of_bdd η hh_lsa hh_bdd)).add
          (hhB_meas.comp measurable_fst).neg.isLowerSemianalytic
      have h_eq : SetValuedMap.graph Φ = SetValuedMap.graph U ∩ {p : Z × A | F p ≤ jstar + δ} := by
        ext ⟨z, a⟩
        simp only [Φ, SetValuedMap.mem_graph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, F]
        exact ⟨fun ⟨ha, hle⟩ ↦ ⟨ha, by linarith⟩, fun ⟨ha, hle⟩ ↦ ⟨ha, by linarith⟩⟩
      rw [h_eq]
      have : IsSuslinSpace ↥(SetValuedMap.graph U) := hU_graph.isSuslinSpace
      exact (IsSuslinSpace.analyticSet (SetValuedMap.graph U)).inter
        (hF_lsa.analyticSet_setOf_le (jstar + δ))
    have hΦ_ne : ∀ᵐ z ∂ν, (Φ z).Nonempty := by
      filter_upwards [h_ae_eq] with z hz_eq
      have h_lt : sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z) < (jstar + δ) + hB z := by
        rw [← hz_eq]; linarith [hacoe z]
      obtain ⟨_, ⟨a, haU, rfl⟩, ha_lt⟩ :=
        (csInf_lt_iff (bddBelow_acoe_image η hk_bdd hh_bdd z) ((hU_ne z).image _)).1 h_lt
      exact ⟨a, haU, ha_lt.le⟩
    obtain ⟨f, hf_meas, hf_ae⟩ := exists_measurable_ae_mem_of_analyticSet_graph ν hΦ_an hΦ_ne
    refine ⟨f, hf_meas, ?_⟩
    filter_upwards [hf_ae, h_ae_eq] with z hfz hz_eq
    refine ⟨hfz.1, ?_⟩
    have hle : k z (f z) + ∫ z', h z' ∂η (z, f z) ≤ jstar + δ + hB z := hfz.2
    linarith [hz_eq]
  exact exists_nonstationary_eps_policy_of_step hU_graph g₀ hg₀ hg₀_mem η hk_meas hk_bdd hh_bdd
    h_step_sel z₀
    (fun _ _ ↦ hh_lsa.integrable_of_bdd _ hh_bdd)
    (fun π t ↦ integral_succ_fst_policyTrajMeasure_of_isLowerSemianalytic η π z₀ t hh_lsa hh_bdd)

/-- **Theorem 1 (ACOE Verification, lower semianalytic case)**: if `(jstar, h)` solves the ACOE
with bounded lower semianalytic `h` and `U` admits a measurable selector `g₀`, then
`optAverageCost U η k z₀ = jstar` for every initial state `z₀`. -/
theorem optAverageCost_eq_of_acoe_of_isLowerSemianalytic
    [TopologicalSpace Z] [IsSuslinSpace Z] [BorelSpace Z]
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    [BorelSpace (Z × A)]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (g₀ : Z → A) (hg₀ : Measurable g₀) (hg₀_mem : ∀ z, g₀ z ∈ U z)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    (z₀ : Z) :
    optAverageCost U η k z₀ = jstar := by
  have hU_meas : ∀ z, MeasurableSet (U z) := fun z ↦
    (measurable_const.prodMk measurable_id) hU_graph
  have h_adm₀ : IsAdmissiblePolicy U (HistoryPolicy.ofMarkov g₀ hg₀) :=
    isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hg₀ hg₀_mem
  have : Nonempty {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} :=
    ⟨⟨HistoryPolicy.ofMarkov g₀ hg₀, h_adm₀⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨g, hg, hπ_adm, h_cost⟩ :=
      exists_ofNonstationaryMarkov_averageCost_le_of_acoe_of_isLowerSemianalytic hU_ne hU_graph
        g₀ hg₀ hg₀_mem η hk_meas hk_bdd hh_lsa hh_bdd hacoe hδ z₀
    exact (optAverageCost_le_of_isAdmissiblePolicy η hk_bdd hπ_adm z₀).trans h_cost
  · rw [optAverageCost_def]
    exact le_ciInf fun π ↦ le_averageCost_of_acoe_le_of_isLowerSemianalytic hU_graph η hk_meas
      hk_bdd hh_lsa hh_bdd (fun z a ha ↦ acoe_le_of_eq η hk_bdd hh_bdd hacoe z ha) π.2 z₀

/-- **Theorem 1 Part (ii) (lower semianalytic case)**: any measurable selector `gstar` attaining the
ACOE infimum pointwise induces an optimal stationary deterministic Markov policy. -/
theorem averageCost_ofMarkov_eq_optAverageCost_of_acoe_of_isLowerSemianalytic
    [TopologicalSpace Z] [IsSuslinSpace Z] [BorelSpace Z]
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    [BorelSpace (Z × A)]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar : ℝ} {h : Z → ℝ} {Ch : ℝ} (hh_lsa : IsLowerSemianalytic h) (hh_bdd : ∀ z, |h z| ≤ Ch)
    (hacoe : ∀ z, jstar + h z = sInf ((fun a ↦ k z a + ∫ z', h z' ∂η (z, a)) '' U z))
    {gstar : Z → A} (hgstar : Measurable gstar) (hgstar_mem : ∀ z, gstar z ∈ U z)
    (hgstar_min : ∀ z, jstar + h z = k z (gstar z) + ∫ z', h z' ∂η (z, gstar z))
    (z₀ : Z) :
    averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z₀ = optAverageCost U η k z₀ ∧
      averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z₀ = jstar := by
  have h_opt := optAverageCost_eq_of_acoe_of_isLowerSemianalytic hU_ne hU_graph gstar hgstar
    hgstar_mem η hk_meas hk_bdd hh_lsa hh_bdd hacoe z₀
  have hU_meas : ∀ z, MeasurableSet (U z) := fun z ↦
    (measurable_const.prodMk measurable_id) hU_graph
  have h_adm := isAdmissiblePolicy_ofMarkov_of_measurableSet hU_meas hgstar hgstar_mem
  have h_eq : averageCost η k (HistoryPolicy.ofMarkov gstar hgstar) z₀ = jstar :=
    le_antisymm (averageCost_le_of_acoe_ge_of_isLowerSemianalytic η hk_meas hk_bdd hgstar hh_lsa
        hh_bdd (fun z ↦ (hgstar_min z).ge) z₀)
      (le_averageCost_of_acoe_le_of_isLowerSemianalytic hU_graph η hk_meas hk_bdd hh_lsa hh_bdd
        (fun z a ha ↦ acoe_le_of_eq η hk_bdd hh_bdd hacoe z ha) h_adm z₀)
  exact ⟨h_eq.trans h_opt.symm, h_eq⟩

/-- Uniqueness of the ACOE constant `jstar` for lower semianalytic ACOE solutions. -/
theorem eq_of_acoe_of_isLowerSemianalytic
    [TopologicalSpace Z] [IsSuslinSpace Z] [Nonempty Z] [BorelSpace Z]
    [TopologicalSpace A] [IsSuslinSpace A] [Nonempty A] [BorelSpace A]
    [BorelSpace (Z × A)]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (hU_graph : MeasurableSet (SetValuedMap.graph U))
    (g₀ : Z → A) (hg₀ : Measurable g₀) (hg₀_mem : ∀ z, g₀ z ∈ U z)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {jstar₁ jstar₂ : ℝ} {h₁ h₂ : Z → ℝ} {Ch₁ Ch₂ : ℝ}
    (hh₁_lsa : IsLowerSemianalytic h₁) (hh₁_bdd : ∀ z, |h₁ z| ≤ Ch₁)
    (hacoe₁ : ∀ z, jstar₁ + h₁ z = sInf ((fun a ↦ k z a + ∫ z', h₁ z' ∂η (z, a)) '' U z))
    (hh₂_lsa : IsLowerSemianalytic h₂) (hh₂_bdd : ∀ z, |h₂ z| ≤ Ch₂)
    (hacoe₂ : ∀ z, jstar₂ + h₂ z = sInf ((fun a ↦ k z a + ∫ z', h₂ z' ∂η (z, a)) '' U z)) :
    jstar₁ = jstar₂ := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact (optAverageCost_eq_of_acoe_of_isLowerSemianalytic hU_ne hU_graph g₀ hg₀ hg₀_mem η
    hk_meas hk_bdd hh₁_lsa hh₁_bdd hacoe₁ z₀).symm.trans
    (optAverageCost_eq_of_acoe_of_isLowerSemianalytic hU_ne hU_graph g₀ hg₀ hg₀_mem η
      hk_meas hk_bdd hh₂_lsa hh₂_bdd hacoe₂ z₀)

end Verification

end Papers.arxiv_2309_11744
