module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2311_17623.Basic
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shift-Invariant Convex M-Estimation Criteria: Existence and Uniqueness

This module formalizes Section 3 of Ferger (`arXiv:2311.17623v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Shift-invariant criterion `(30)`**: `shiftCriterion Q v t = ∫ x, (v (t - x) - v (-x)) ∂Q`
   and its one-sided derivatives `rightDeriv_shiftCriterion` and `leftDeriv_shiftCriterion`.
2. **Coercivity and compact nonempty minimizer intervals**: `tendsto_shiftCriterion_atTop`,
   `tendsto_shiftCriterion_atBot`, `isCompact_nonempty_argminSet_of_coercive`,
   `isCompact_nonempty_argminSet_shiftCriterion`, `argminSet_eq_Icc`, and
   `argminSet_shiftCriterion_eq_Icc`.
3. **Symmetry, differentiability integral equations `(32)`–`(33)`, and strict-convexity
   uniqueness**: `mem_argminSet_of_symm`, `mem_argminSet_shiftCriterion_iff_integral_deriv_eq_zero`,
   `argminSet_shiftCriterion_eq_integral_deriv_eq_zero`,
   `mem_argminSet_shiftCriterion_iff_setIntegral_deriv_eq_zero`,
   `mem_argminSet_shiftCriterion_iff_integral_eq_zero_of_continuous`,
   `argminSet_shiftCriterion_eq_oneSidedDeriv_eq_zero`,
   `argminSet_shiftCriterion_eq_setIntegral_deriv_eq_zero`, and `unique_argmin_of_strictConvex`.

## Main declarations

* `Papers.arxiv_2311_17623.shiftCriterion`: shift-invariant M-estimation criterion `(30)`.
* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion`,
  `Papers.arxiv_2311_17623.leftDeriv_shiftCriterion`: one-sided derivative formulas.
* `Papers.arxiv_2311_17623.tendsto_shiftCriterion_atTop`,
  `Papers.arxiv_2311_17623.tendsto_shiftCriterion_atBot`: coercivity of `shiftCriterion Q v`.
* `Papers.arxiv_2311_17623.isCompact_nonempty_argminSet_of_coercive`,
  `Papers.arxiv_2311_17623.isCompact_nonempty_argminSet_shiftCriterion`,
  `Papers.arxiv_2311_17623.argminSet_eq_Icc`,
  `Papers.arxiv_2311_17623.argminSet_shiftCriterion_eq_Icc`: compactness, nonemptiness, and
  closed-interval structure of minimizer sets under coercivity.
* `Papers.arxiv_2311_17623.mem_argminSet_of_symm`: symmetry criterion for minimizers.
* `Papers.arxiv_2311_17623.mem_argminSet_shiftCriterion_iff_integral_deriv_eq_zero`,
  `Papers.arxiv_2311_17623.argminSet_shiftCriterion_eq_integral_deriv_eq_zero`,
  `Papers.arxiv_2311_17623.mem_argminSet_shiftCriterion_iff_setIntegral_deriv_eq_zero`,
  `Papers.arxiv_2311_17623.mem_argminSet_shiftCriterion_iff_integral_eq_zero_of_continuous`,
  `Papers.arxiv_2311_17623.argminSet_shiftCriterion_eq_oneSidedDeriv_eq_zero`,
  `Papers.arxiv_2311_17623.argminSet_shiftCriterion_eq_setIntegral_deriv_eq_zero`:
  first-order integral equations `(32)`–`(33)`.
* `Papers.arxiv_2311_17623.unique_argmin_of_strictConvex`: uniqueness under strict convexity.

## Source correspondence

* `supremal.tex`, Section 3.

## Formalization notes

* None in Section 3.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

public section

namespace Papers.arxiv_2311_17623

section ShiftInvariantCriterion

/-- Shift-invariant convex M-estimation criterion `(30)`:
`M(t) = ∫ x, (v (t - x) - v (-x)) ∂Q`. -/
noncomputable def shiftCriterion (Q : Measure ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  criterionFun Q (fun x u ↦ v (u - x)) 0 t

/-- Definitional unfolding of `shiftCriterion`. -/
theorem shiftCriterion_def (Q : Measure ℝ) (v : ℝ → ℝ) (t : ℝ) :
    shiftCriterion Q v t = ∫ x, (v (t - x) - v (-x)) ∂Q := by
  simp [shiftCriterion, criterionFun_def]

private lemma measurable_sub_of_convexOn {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v) (s : ℝ) :
    Measurable (fun x ↦ v (s - x)) :=
  (continuousOn_univ.mp (hv.continuousOn isOpen_univ)).measurable.comp
    (measurable_const.sub measurable_id)

private lemma convexOn_sub_of_convexOn {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v) (x : ℝ) :
    ConvexOn ℝ univ (fun u ↦ v (u - x)) :=
  hv.comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x)

private lemma convexOn_shiftCriterion (Q : Measure ℝ)
    {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x))) :
    ConvexOn ℝ univ (shiftCriterion Q v) :=
  convexOn_criterionFun Q _ (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0

private lemma rightDeriv_comp_add_const {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (c t : ℝ) :
    rightDeriv (fun u ↦ f (u + c)) t = rightDeriv f (t + c) := by
  have h1 : HasDerivWithinAt (fun u ↦ f (u + c)) (rightDeriv f (t + c)) (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto]
    have ht : Tendsto (fun u ↦ u + c) (𝓝[Ioi t] t) (𝓝[Ioi (t + c)] (t + c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u ↦ u + c)
        (((continuous_id.add continuous_const).tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          change t + c < u + c; change t < u at hu; linarith)
    have hcomp := (hasDerivWithinAt_iff_tendsto.mp (hasDerivWithinAt_rightDeriv hf (t + c))).comp ht
    refine hcomp.congr fun u ↦ ?_
    dsimp only [Function.comp_def]
    ring_nf
  exact h1.derivWithin (uniqueDiffWithinAt_Ioi t)

private lemma leftDeriv_comp_add_const {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (c t : ℝ) :
    leftDeriv (fun u ↦ f (u + c)) t = leftDeriv f (t + c) := by
  have h1 : HasDerivWithinAt (fun u ↦ f (u + c)) (leftDeriv f (t + c)) (Iio t) t := by
    rw [hasDerivWithinAt_iff_tendsto]
    have ht : Tendsto (fun u ↦ u + c) (𝓝[Iio t] t) (𝓝[Iio (t + c)] (t + c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u ↦ u + c)
        (((continuous_id.add continuous_const).tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          change u + c < t + c; change u < t at hu; linarith)
    have hcomp := (hasDerivWithinAt_iff_tendsto.mp (hasDerivWithinAt_leftDeriv hf (t + c))).comp ht
    refine hcomp.congr fun u ↦ ?_
    dsimp only [Function.comp_def]
    ring_nf
  exact h1.derivWithin (uniqueDiffWithinAt_Iio t)

/-- Right derivative of `shiftCriterion Q v` at `t` (`Section 3`). -/
theorem rightDeriv_shiftCriterion {Q : Measure ℝ}
    {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x))) (t : ℝ) :
    rightDeriv (shiftCriterion Q v) t = ∫ x, rightDeriv v (t - x) ∂Q := by
  change rightDeriv (criterionFun Q (fun x u ↦ v (u - x)) 0) t = ∫ x, rightDeriv v (t - x) ∂Q
  rw [rightDeriv_criterionFun Q _
    (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 t]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfn : (fun u ↦ v (u - x)) = fun u ↦ v (u + (-x)) := by ext u; ring_nf
  rw [hfn, rightDeriv_comp_add_const hv]
  ring_nf

/-- Left derivative of `shiftCriterion Q v` at `t` (`Section 3`). -/
theorem leftDeriv_shiftCriterion {Q : Measure ℝ}
    {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x))) (t : ℝ) :
    leftDeriv (shiftCriterion Q v) t = ∫ x, leftDeriv v (t - x) ∂Q := by
  change leftDeriv (criterionFun Q (fun x u ↦ v (u - x)) 0) t = ∫ x, leftDeriv v (t - x) ∂Q
  rw [leftDeriv_criterionFun Q _
    (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 t]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfn : (fun u ↦ v (u - x)) = fun u ↦ v (u + (-x)) := by ext u; ring_nf
  rw [hfn, leftDeriv_comp_add_const hv]
  ring_nf

/-- If a convex function `f : ℝ → ℝ` tends to `+∞` at both `+∞` and `-∞`, then `argminSet f` is
compact and nonempty (`Section 3`). -/
theorem isCompact_nonempty_argminSet_of_coercive {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (htop : Tendsto f atTop atTop) (hbot : Tendsto f atBot atTop) :
    IsCompact (argminSet f) ∧ (argminSet f).Nonempty := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_atTop (f 0)))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (eventually_gt_atTop (f 0)))
  let a : ℝ := min R₂ 0
  let b : ℝ := max R₁ 0
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hR₂_ge : a ≤ R₂ := min_le_left _ _
  have hR₁_le : R₁ ≤ b := le_max_left _ _
  have hcont : ContinuousOn f (Set.Icc a b) := (hf.continuousOn isOpen_univ).mono (subset_univ _)
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hm_glob : m ∈ argminSet f := by
    rw [mem_argminSet_iff]
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · exact hm_min ht
    · rw [mem_Icc, not_and_or] at ht
      rcases ht with hlt | hgt
      · push Not at hlt
        exact (hm_min h0_mem).trans (hR₂ t (hlt.le.trans hR₂_ge)).le
      · push Not at hgt
        exact (hm_min h0_mem).trans (hR₁ t (hR₁_le.trans hgt.le)).le
  have hsub : argminSet f ⊆ Set.Icc a b := by
    intro t ht
    rw [mem_argminSet_iff] at ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      linarith [ht 0, hR₂ t (hlt.le.trans hR₂_ge)]
    · by_contra hgt
      push Not at hgt
      linarith [ht 0, hR₁ t (hR₁_le.trans hgt.le)]
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_argminSet hf) hsub, ⟨m, hm_glob⟩⟩

/-- For any convex function `f : ℝ → ℝ` whose minimizer set is nonempty and bounded,
`argminSet f` equals the compact interval `[smallestArgmin f, largestArgmin f]` (`Section 3`). -/
theorem argminSet_eq_Icc {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hne : (argminSet f).Nonempty)
    (hbdd_below : BddBelow (argminSet f)) (hbdd_above : BddAbove (argminSet f)) :
    argminSet f = Set.Icc (smallestArgmin f) (largestArgmin f) := by
  have hm₁ : smallestArgmin f ∈ argminSet f := smallestArgmin_mem hf hne hbdd_below
  have hm₂ : largestArgmin f ∈ argminSet f := largestArgmin_mem hf hne hbdd_above
  ext t
  rw [Set.mem_Icc]
  refine ⟨fun ht ↦ ⟨csInf_le hbdd_below ht, le_csSup hbdd_above ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hrd : 0 ≤ rightDeriv f t :=
    ((mem_argminSet_iff_deriv hf (smallestArgmin f)).mp hm₁).2.trans (monotone_rightDeriv hf h1)
  have hld : leftDeriv f t ≤ 0 :=
    (monotone_leftDeriv hf h2).trans ((mem_argminSet_iff_deriv hf (largestArgmin f)).mp hm₂).1
  exact (mem_argminSet_iff_deriv hf t).mpr ⟨hld, hrd⟩

/-- Coercivity at `+∞` (`Section 3`): if `v : ℝ → ℝ` is convex, has integrable one-sided
derivatives under `Q`, and `Tendsto v atTop atTop`, then
`Tendsto (shiftCriterion Q v) atTop atTop`. -/
theorem tendsto_shiftCriterion_atTop {Q : Measure ℝ} [IsProbabilityMeasure Q] {v : ℝ → ℝ}
    (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (htop : Tendsto v atTop atTop) :
    Tendsto (shiftCriterion Q v) atTop atTop := by
  have hint1 : Integrable (fun x ↦ v (1 - x) - v (-x)) Q := by
    simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _
      (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 1
  obtain ⟨u₁, hu₁_pos, hu₁_val⟩ : ∃ u₁ : ℝ, 0 < u₁ ∧ v 0 + 1 ≤ v u₁ := by
    obtain ⟨U, hU⟩ := eventually_atTop.mp (htop.eventually (eventually_ge_atTop (v 0 + 1)))
    exact ⟨max U 1, by positivity, hU _ (le_max_left _ _)⟩
  let c : ℝ := (v u₁ - v 0) / u₁
  have hc_pos : 0 < c := div_pos (by linarith) hu₁_pos
  have hv_lin : ∀ u : ℝ, u₁ ≤ u → v 0 + c * u ≤ v u := by
    intro u hu
    have hu_pos : 0 < u := hu₁_pos.trans_le hu
    have hconv := hv.2 (mem_univ (0 : ℝ)) (mem_univ u)
      (sub_nonneg.mpr (div_le_one_of_le₀ hu hu_pos.le)) (div_nonneg hu₁_pos.le hu_pos.le)
      (sub_add_cancel 1 (u₁ / u))
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    have harg : (u₁ / u) * u = u₁ := div_mul_cancel₀ u₁ hu_pos.ne'
    rw [harg] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hu_pos.le
    have h1 : (v u₁ - v 0) * u ≤ (v u - v 0) * u₁ := by
      have hstep : u * ((1 - u₁ / u) * v 0 + (u₁ / u) * v u) = (u - u₁) * v 0 + u₁ * v u := by
        field_simp [hu_pos.ne']
      linarith
    have hdiv : ((v u₁ - v 0) * u) / u₁ ≤ v u - v 0 := (div_le_iff₀ hu₁_pos).mpr h1
    have h2 : c * u = ((v u₁ - v 0) * u) / u₁ := by dsimp [c]; ring
    linarith
  have hrd_u₁ : c ≤ rightDeriv v u₁ := by
    have hsub := add_rightDeriv_mul_le hv u₁ 0
    have hmul : c * u₁ ≤ rightDeriv v u₁ * u₁ := by
      have : c * u₁ = v u₁ - v 0 := div_mul_cancel₀ _ hu₁_pos.ne'
      linarith
    exact le_of_mul_le_mul_right hmul hu₁_pos
  have h_tail_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ x in (Set.Iic (n : ℝ))ᶜ, |v (1 - x) - v (-x)| ∂Q) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂Q := by simp
    have heq_int : (fun n : ℕ ↦ ∫ x in (Set.Iic (n : ℝ))ᶜ, |v (1 - x) - v (-x)| ∂Q) =
        fun n : ℕ ↦ ∫ x, (Set.Iic (n : ℝ))ᶜ.indicator (fun y ↦ |v (1 - y) - v (-y)|) x ∂Q :=
      funext fun n ↦ (integral_indicator measurableSet_Iic.compl).symm
    rw [h0, heq_int]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |v (1 - x) - v (-x)|)
      (Eventually.of_forall fun n ↦
        (hint1.norm.aestronglyMeasurable.indicator measurableSet_Iic.compl))
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦
        (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (abs_nonneg _)))
      hint1.norm (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge x
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hx_mem : x ∈ Set.Iic (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact indicator_of_notMem (Set.notMem_compl_iff.mpr hx_mem) (fun y ↦ |v (1 - y) - v (-y)|)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop Q).eventually (eventually_gt_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (h_tail_tendsto.eventually (eventually_lt_nhds (div_pos hc_pos (by norm_num : (0 : ℝ) < 4))))
  let K : ℝ := max (max K₀ (N₁ : ℝ)) 1
  have hK_pos : 0 < K := by positivity
  have hK_prob : (3 / 4 : ℝ) ≤ Q.real (Set.Iic K) := by
    rw [← cdf_eq_real]
    exact (hK₀ K ((le_max_left _ _).trans (le_max_left _ _))).le
  have hK_tail : ∫ x in (Set.Iic K)ᶜ, |v (1 - x) - v (-x)| ∂Q ≤ c / 4 := by
    have hsub_compl : (Set.Iic K)ᶜ ⊆ (Set.Iic (N₁ : ℝ))ᶜ :=
      Set.compl_subset_compl.mpr (Set.Iic_subset_Iic.mpr
        ((le_max_right _ _).trans (le_max_left _ _)))
    exact (setIntegral_mono_set hint1.norm.integrableOn
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hsub_compl hx)).trans
      (hN₁ N₁ le_rfl).le
  let C₁ : ℝ := max c (c * K + max (v (1 - K)) (v u₁) - v 0)
  let I_in : ℝ := ∫ x in Set.Iic K, (v (1 - x) - v (-x)) ∂Q
  let I_out : ℝ := ∫ x in (Set.Iic K)ᶜ, (v (1 - x) - v (-x)) ∂Q
  rw [tendsto_atTop]
  intro B
  refine eventually_atTop.mpr ⟨max 1 (max (K + u₁)
    (max (max C₁ 0 / c) ((B + (3 / 4 : ℝ) * max C₁ 0 - I_in) / (c / 2)))), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have ht_Ku : K + u₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht_C : max C₁ 0 / c ≤ t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have ht_B : (B + (3 / 4 : ℝ) * max C₁ 0 - I_in) / (c / 2) ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have hint_t : Integrable (fun x ↦ v (t - x) - v (-x)) Q := by
    simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _
      (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 t
  have h_secant : ∀ x : ℝ, t * (v (1 - x) - v (-x)) ≤ v (t - x) - v (-x) := by
    intro x
    have h1t : 0 ≤ 1 - 1 / t := sub_nonneg.mpr (div_le_one_of_le₀ ht1 ht_pos.le)
    have hconv := hv.2 (mem_univ (-x)) (mem_univ (t - x)) h1t (one_div_nonneg.mpr ht_pos.le)
      (sub_add_cancel 1 (1 / t))
    simp only [smul_eq_mul] at hconv
    have harg : (1 - 1 / t) * (-x) + (1 / t) * (t - x) = 1 - x := by
      field_simp [ht_pos.ne']; ring
    rw [harg] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv ht_pos.le
    have hrhs : t * ((1 - 1 / t) * v (-x) + (1 / t) * v (t - x)) =
        (t - 1) * v (-x) + v (t - x) := by
      field_simp [ht_pos.ne']
    linarith
  have h_in_bound : ∀ x ∈ Set.Iic K, c * t - C₁ ≤ v (t - x) - v (1 - x) := by
    intro x hx
    have hxK : x ≤ K := hx
    by_cases hx_left : x ≤ 1 - u₁
    · have hrd_x : c ≤ rightDeriv v (1 - x) :=
        hrd_u₁.trans (monotone_rightDeriv hv (by linarith))
      have hstep := add_rightDeriv_mul_le hv (1 - x) (t - x)
      have harg : (t - x) - (1 - x) = t - 1 := by ring
      rw [harg] at hstep
      have hmul : c * (t - 1) ≤ rightDeriv v (1 - x) * (t - 1) :=
        mul_le_mul_of_nonneg_right hrd_x (sub_nonneg.mpr ht1)
      have hc_le : c ≤ C₁ := le_max_left _ _
      linarith
    · push Not at hx_left
      have hmid_lo : 1 - K ≤ 1 - x := by linarith
      have hmid_hi : 1 - x ≤ u₁ := by linarith
      have hle_u₁ : 1 - K ≤ u₁ := hmid_lo.trans hmid_hi
      have hv_mid : v (1 - x) ≤ max (v (1 - K)) (v u₁) := by
        by_cases heq : 1 - K = u₁
        · have : 1 - x = 1 - K := by linarith
          rw [this]; exact le_max_left _ _
        · have hden : 0 < u₁ - (1 - K) := sub_pos.mpr (lt_of_le_of_ne hle_u₁ heq)
          set lam : ℝ := (u₁ - (1 - x)) / (u₁ - (1 - K))
          have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hmid_hi) hden.le
          have hlam1 : 0 ≤ 1 - lam := by
            rw [sub_nonneg, div_le_one hden]; linarith
          have hconv := hv.2 (mem_univ (1 - K)) (mem_univ u₁) hlam0 hlam1 (add_sub_cancel lam 1)
          simp only [smul_eq_mul] at hconv
          have harg : lam * (1 - K) + (1 - lam) * u₁ = 1 - x := by
            dsimp [lam]; field_simp [hden.ne']; ring
          rw [harg] at hconv
          calc v (1 - x) ≤ lam * v (1 - K) + (1 - lam) * v u₁ := hconv
            _ ≤ lam * max (v (1 - K)) (v u₁) + (1 - lam) * max (v (1 - K)) (v u₁) :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam0)
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam1)
            _ = max (v (1 - K)) (v u₁) := by ring
      have hv_hi : v 0 + c * (t - K) ≤ v (t - x) :=
        (hv_lin (t - K) (by linarith)).trans (by
          have hstep := add_rightDeriv_mul_le hv (t - K) (t - x)
          have hrd_tK : 0 ≤ rightDeriv v (t - K) :=
            hc_pos.le.trans (hrd_u₁.trans (monotone_rightDeriv hv (by linarith)))
          have hmul : 0 ≤ rightDeriv v (t - K) * ((t - x) - (t - K)) :=
            mul_nonneg hrd_tK (by linarith)
          linarith)
      have hC₁_ge : c * K + max (v (1 - K)) (v u₁) - v 0 ≤ C₁ := le_max_right _ _
      linarith
  let lhsFn : ℝ → ℝ :=
    (Set.Iic K).indicator (fun x ↦ c * t - C₁ + (v (1 - x) - v (-x)))
  let rhsFn : ℝ → ℝ := fun x ↦
    (v (t - x) - v (-x)) - t * ((Set.Iic K)ᶜ.indicator (fun x ↦ v (1 - x) - v (-x)) x)
  have hint_lhs : Integrable lhsFn Q :=
    ((integrable_const _).add hint1).indicator measurableSet_Iic
  have hint_rhs : Integrable rhsFn Q :=
    hint_t.sub ((hint1.indicator measurableSet_Iic.compl).const_mul t)
  have h_mono : ∫ x, lhsFn x ∂Q ≤ ∫ x, rhsFn x ∂Q := by
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    dsimp [lhsFn, rhsFn]
    by_cases hx : x ∈ Set.Iic K
    · simp only [indicator_of_mem hx, indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
        mul_zero, sub_zero]
      linarith [h_in_bound x hx]
    · simp only [indicator_of_notMem hx, indicator_of_mem (Set.mem_compl hx)]
      linarith [h_secant x]
  have hlhs_eq : ∫ x, lhsFn x ∂Q = Q.real (Set.Iic K) * (c * t - C₁) + I_in := by
    dsimp [lhsFn, I_in]
    rw [integral_indicator measurableSet_Iic,
      integral_add ((integrable_const _).integrableOn) hint1.integrableOn,
      setIntegral_const, smul_eq_mul]
  have hrhs_eq : ∫ x, rhsFn x ∂Q = shiftCriterion Q v t - t * I_out := by
    dsimp [rhsFn, I_out]
    rw [integral_sub hint_t ((hint1.indicator measurableSet_Iic.compl).const_mul t),
      integral_const_mul, integral_indicator measurableSet_Iic.compl, shiftCriterion_def]
  have hI_out_abs : |I_out| ≤ c / 4 :=
    (abs_integral_le_integral_abs).trans hK_tail
  have hI_out_ge : -(c / 4) ≤ I_out := (neg_abs_le I_out).trans' (neg_le_neg hI_out_abs)
  have hmul_prob : (3 / 4 : ℝ) * (c * t - max C₁ 0) ≤ Q.real (Set.Iic K) * (c * t - C₁) := by
    have hmul_c : max C₁ 0 ≤ t * c := (div_le_iff₀ hc_pos).mp ht_C
    have hnonneg : 0 ≤ c * t - max C₁ 0 := by linarith
    calc (3 / 4 : ℝ) * (c * t - max C₁ 0)
        ≤ Q.real (Set.Iic K) * (c * t - max C₁ 0) :=
          mul_le_mul_of_nonneg_right hK_prob hnonneg
      _ ≤ Q.real (Set.Iic K) * (c * t - C₁) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) measureReal_nonneg
  have ht_lin : B + (3 / 4 : ℝ) * max C₁ 0 - I_in ≤ (c / 2) * t := by
    have h1 := mul_le_mul_of_nonneg_left ht_B (div_pos hc_pos (by norm_num : (0 : ℝ) < 2)).le
    rwa [mul_div_cancel₀ _ (div_pos hc_pos (by norm_num : (0 : ℝ) < 2)).ne'] at h1
  rw [hlhs_eq, hrhs_eq] at h_mono
  nlinarith

/-- Coercivity at `-∞` (`Section 3`): if `v : ℝ → ℝ` is convex, has integrable one-sided
derivatives under `Q`, and `Tendsto v atBot atTop`, then
`Tendsto (shiftCriterion Q v) atBot atTop`. -/
theorem tendsto_shiftCriterion_atBot {Q : Measure ℝ} [IsProbabilityMeasure Q] {v : ℝ → ℝ}
    (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (hbot : Tendsto v atBot atTop) :
    Tendsto (shiftCriterion Q v) atBot atTop := by
  let w : ℝ → ℝ := fun u ↦ v (-u)
  let Q' : Measure ℝ := Q.map Neg.neg
  have hw_cvx : ConvexOn ℝ univ w := hv.comp_affineMap (-AffineMap.id ℝ ℝ)
  have hw_top : Tendsto w atTop atTop := hbot.comp tendsto_neg_atTop_atBot
  have hintw : HasIntegrableOneSidedDerivs Q' (fun x u ↦ w (u - x)) := by
    have hv_cont := continuousOn_univ.mp (hv.continuousOn isOpen_univ)
    intro s
    refine ⟨?_, ?_⟩
    · have hrd_eq : (fun y ↦ rightDeriv (fun u ↦ w (u - y)) s) =
          fun y ↦ -(leftDeriv v (-s - (-y))) := by
        ext y
        have hf_cvx : ConvexOn ℝ univ (fun z ↦ v (z + y)) :=
          hv.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ y)
        have hfn : (fun u ↦ w (u - y)) = fun u ↦ (fun z ↦ v (z + y)) (-u) := by
          ext u; dsimp [w]; ring_nf
        rw [hfn, rightDeriv_neg_fun hf_cvx, leftDeriv_comp_add_const hv]
        ring_nf
      rw [hrd_eq]
      have hmeas_g : Measurable (fun y ↦ -(leftDeriv v (-s - (-y)))) := by
        have heq : (fun y ↦ -(leftDeriv v (-s - (-y)))) =
            fun y ↦ -(leftDeriv (fun z ↦ v (z + y)) (-s)) := by
          ext y; rw [leftDeriv_comp_add_const hv]; ring_nf
        rw [heq]
        exact (measurable_leftDeriv
          (fun r ↦ hv_cont.measurable.comp (measurable_const.add measurable_id))
          (fun y ↦ hv.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ y)) (-s)).neg
      refine (integrable_map_measure hmeas_g.aestronglyMeasurable
        measurable_neg.aemeasurable).mpr ?_
      refine (hint (-s)).2.neg.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_def, Pi.neg_apply]
      have hfn : (fun u ↦ v (u - x)) = fun u ↦ v (u + (-x)) := by ext u; ring_nf
      rw [hfn, leftDeriv_comp_add_const hv]
      ring_nf
    · have hld_eq : (fun y ↦ leftDeriv (fun u ↦ w (u - y)) s) =
          fun y ↦ -(rightDeriv v (-s - (-y))) := by
        ext y
        have hf_cvx : ConvexOn ℝ univ (fun z ↦ v (z + y)) :=
          hv.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ y)
        have hfn : (fun u ↦ w (u - y)) = fun u ↦ (fun z ↦ v (z + y)) (-u) := by
          ext u; dsimp [w]; ring_nf
        rw [hfn, leftDeriv_neg_fun hf_cvx, rightDeriv_comp_add_const hv]
        ring_nf
      rw [hld_eq]
      have hmeas_g : Measurable (fun y ↦ -(rightDeriv v (-s - (-y)))) := by
        have heq : (fun y ↦ -(rightDeriv v (-s - (-y)))) =
            fun y ↦ -(rightDeriv (fun z ↦ v (z + y)) (-s)) := by
          ext y; rw [rightDeriv_comp_add_const hv]; ring_nf
        rw [heq]
        exact (measurable_rightDeriv
          (fun r ↦ hv_cont.measurable.comp (measurable_const.add measurable_id))
          (fun y ↦ hv.comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ y)) (-s)).neg
      refine (integrable_map_measure hmeas_g.aestronglyMeasurable
        measurable_neg.aemeasurable).mpr ?_
      refine (hint (-s)).1.neg.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_def, Pi.neg_apply]
      have hfn : (fun u ↦ v (u - x)) = fun u ↦ v (u + (-x)) := by ext u; ring_nf
      rw [hfn, rightDeriv_comp_add_const hv]
      ring_nf
  have hshift_eq : shiftCriterion Q v = fun t ↦ shiftCriterion Q' w (-t) := by
    ext t
    rw [shiftCriterion_def, shiftCriterion_def]
    have hint_w : Integrable (fun y ↦ w (-t - y) - w (-y)) Q' := by
      refine (integrable_map_measure ?_ measurable_neg.aemeasurable).mpr ?_
      · exact ((continuousOn_univ.mp (hw_cvx.continuousOn isOpen_univ)).comp
          (continuous_const.sub continuous_id) |>.sub
          ((continuousOn_univ.mp (hw_cvx.continuousOn isOpen_univ)).comp
            continuous_neg)).aestronglyMeasurable
      · have heq_fn : (fun x ↦ w (-t - (-x)) - w (-(-x))) = fun x ↦ v (t - x) - v (-x) := by
          ext x; dsimp [w]; ring_nf
        change Integrable (fun x ↦ w (-t - (-x)) - w (-(-x))) Q
        rw [heq_fn]
        simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _
          (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 t
    rw [integral_map measurable_neg.aemeasurable hint_w.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [w]; ring_nf
  rw [hshift_eq]
  exact (tendsto_shiftCriterion_atTop hw_cvx hintw hw_top).comp tendsto_neg_atBot_atTop

/-- If `v` is convex and coercive (`Tendsto v atTop atTop` and `Tendsto v atBot atTop`), then
`shiftCriterion Q v` is also coercive and `argminSet (shiftCriterion Q v)` is nonempty and
compact (`Section 3`). -/
theorem isCompact_nonempty_argminSet_shiftCriterion {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (htop : Tendsto v atTop atTop) (hbot : Tendsto v atBot atTop) :
    IsCompact (argminSet (shiftCriterion Q v)) ∧ (argminSet (shiftCriterion Q v)).Nonempty :=
  isCompact_nonempty_argminSet_of_coercive (convexOn_shiftCriterion Q hv hint)
    (tendsto_shiftCriterion_atTop hv hint htop) (tendsto_shiftCriterion_atBot hv hint hbot)

/-- Under coercivity of `v`, `argminSet (shiftCriterion Q v)` is the nonempty compact interval
`[smallestArgmin (shiftCriterion Q v), largestArgmin (shiftCriterion Q v)]` (`Section 3`). -/
theorem argminSet_shiftCriterion_eq_Icc {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (htop : Tendsto v atTop atTop) (hbot : Tendsto v atBot atTop) :
    argminSet (shiftCriterion Q v) =
      Set.Icc (smallestArgmin (shiftCriterion Q v)) (largestArgmin (shiftCriterion Q v)) := by
  obtain ⟨hcomp, hne⟩ := isCompact_nonempty_argminSet_shiftCriterion hv hint htop hbot
  exact argminSet_eq_Icc (convexOn_shiftCriterion Q hv hint) hne hcomp.bddBelow hcomp.bddAbove

/-- **Symmetry of minimizers** (`Section 3`): if `Q` is symmetric at `m`
(`(Q.map (fun x ↦ x - m)).IsNegInvariant`) and `v` is convex and even (`∀ u, v (-u) = v u`),
then `m ∈ argminSet (shiftCriterion Q v)`. -/
theorem mem_argminSet_of_symm {Q : Measure ℝ}
    {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v) (heven : ∀ u, v (-u) = v u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    {m : ℝ} (hsymm : (Q.map (fun x ↦ x - m)).IsNegInvariant) :
    m ∈ argminSet (shiftCriterion Q v) := by
  have hM_cvx := convexOn_shiftCriterion Q hv hint
  have hsymm_eq : ∀ t : ℝ, shiftCriterion Q v (m + t) = shiftCriterion Q v (m - t) := by
    intro t
    have h1 : Integrable (fun x ↦ v (m + t - x) - v (-x)) Q := by
      simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _
        (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 (m + t)
    have h2 : Integrable (fun x ↦ v (m - t - x) - v (-x)) Q := by
      simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _
        (measurable_sub_of_convexOn hv) (convexOn_sub_of_convexOn hv) hint 0 (m - t)
    rw [shiftCriterion_def, shiftCriterion_def, ← sub_eq_zero, ← integral_sub h1 h2]
    have hsub_fun : (fun x ↦ (v (m + t - x) - v (-x)) - (v (m - t - x) - v (-x))) =
        fun x ↦ v (t - (x - m)) - v (t + (x - m)) := by
      ext x
      simp only [sub_sub_sub_cancel_right]
      have harg1 : m + t - x = t - (x - m) := by ring
      have harg2 : m - t - x = -(t + (x - m)) := by ring
      rw [harg1, harg2, heven]
    rw [hsub_fun]
    have hmeas_shift : Measurable (fun x : ℝ ↦ x - m) := measurable_id.sub measurable_const
    have hint_diff : Integrable (fun y : ℝ ↦ v (t - y) - v (t + y)) (Q.map (fun x ↦ x - m)) := by
      refine (integrable_map_measure ?_ hmeas_shift.aemeasurable).mpr ((h1.sub h2).congr ?_)
      · exact ((continuousOn_univ.mp (hv.continuousOn isOpen_univ)).comp
          (continuous_const.sub continuous_id) |>.sub
          ((continuousOn_univ.mp (hv.continuousOn isOpen_univ)).comp
            (continuous_const.add continuous_id))).aestronglyMeasurable
      · exact Eventually.of_forall fun x ↦ congrFun hsub_fun x
    rw [← integral_map hmeas_shift.aemeasurable hint_diff.aestronglyMeasurable]
    have hneg_map : (Q.map (fun x ↦ x - m)).neg = Q.map (fun x ↦ x - m) :=
      hsymm.1
    have h2_int : ∫ y, (v (t - y) - v (t + y)) ∂(Q.map (fun x ↦ x - m)) =
        ∫ y, (v (t + y) - v (t - y)) ∂(Q.map (fun x ↦ x - m)) := by
      have hneg_meas : AEStronglyMeasurable (fun y : ℝ ↦ v (t - y) - v (t + y))
          ((Q.map (fun x ↦ x - m)).map Neg.neg) := by
        change AEStronglyMeasurable (fun y : ℝ ↦ v (t - y) - v (t + y))
          (Q.map (fun x ↦ x - m)).neg
        rw [hsymm.1]
        exact hint_diff.aestronglyMeasurable
      have hneg_int := integral_map (μ := Q.map (fun x ↦ x - m))
        measurable_neg.aemeasurable hneg_meas
      change ∫ y, (v (t - y) - v (t + y)) ∂(Q.map (fun x ↦ x - m)).neg = _ at hneg_int
      rw [hneg_map] at hneg_int
      rw [hneg_int]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [sub_eq_add_neg]
    have hsum_zero : ∫ y, (v (t - y) - v (t + y)) ∂(Q.map (fun x ↦ x - m)) +
        ∫ y, (v (t + y) - v (t - y)) ∂(Q.map (fun x ↦ x - m)) = 0 := by
      rw [← integral_add hint_diff (hint_diff.neg.congr (Eventually.of_forall fun y ↦ by simp))]
      simp
    linarith
  rw [mem_argminSet_iff]
  intro t
  have hmid : m = (1 / 2 : ℝ) * (m + (t - m)) + (1 / 2 : ℝ) * (m - (t - m)) := by ring
  have hcvx_step := hM_cvx.2 (mem_univ (m + (t - m))) (mem_univ (m - (t - m)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcvx_step
  rw [← hmid] at hcvx_step
  have hmt : m - (t - m) = 2 * m - t := by ring
  have hmt2 : m + (t - m) = t := by ring
  have hsymm_t : shiftCriterion Q v (m + (t - m)) = shiftCriterion Q v (m - (t - m)) :=
    hsymm_eq (t - m)
  change criterionFun Q (fun x u ↦ v (u - x)) 0 m ≤ criterionFun Q (fun x u ↦ v (u - x)) 0 t
  simp only [shiftCriterion_def, criterionFun_def, zero_sub, hmt2, hmt] at hsymm_t hcvx_step ⊢
  linarith

/-- **Differentiability integral characterization `(33)`** (`Section 3`): when `v` is everywhere
differentiable, `m ∈ argminSet (shiftCriterion Q v) ↔ ∫ x, deriv v (m - x) ∂Q = 0`. -/
theorem mem_argminSet_shiftCriterion_iff_integral_deriv_eq_zero
    {Q : Measure ℝ} {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hdiff : Differentiable ℝ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x))) (m : ℝ) :
    m ∈ argminSet (shiftCriterion Q v) ↔ ∫ x, deriv v (m - x) ∂Q = 0 := by
  have hM_cvx := convexOn_shiftCriterion Q hv hint
  rw [mem_argminSet_iff_deriv hM_cvx m,
    rightDeriv_shiftCriterion hv hint m,
    leftDeriv_shiftCriterion hv hint m]
  have hrd : (fun x ↦ rightDeriv v (m - x)) = fun x ↦ deriv v (m - x) :=
    funext fun x ↦ rightDeriv_eq_deriv (hdiff (m - x))
  have hld : (fun x ↦ leftDeriv v (m - x)) = fun x ↦ deriv v (m - x) :=
    funext fun x ↦ leftDeriv_eq_deriv (hdiff (m - x))
  rw [hrd, hld]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- **Differentiability set characterization** (`Section 3`, line 403): when `v` is everywhere
differentiable on `ℝ`, `argminSet (shiftCriterion Q v) = {m : ℝ | ∫ x, deriv v (m - x) ∂Q = 0}`. -/
theorem argminSet_shiftCriterion_eq_integral_deriv_eq_zero
    {Q : Measure ℝ} {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hdiff : Differentiable ℝ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x))) :
    argminSet (shiftCriterion Q v) = {m : ℝ | ∫ x, deriv v (m - x) ∂Q = 0} := by
  ext m
  rw [Set.mem_ofPred_eq]
  exact mem_argminSet_shiftCriterion_iff_integral_deriv_eq_zero hv hdiff hint m

/-- **Punctured integral characterization `(32)`–`(33)`** (`Section 3`): when `v` is differentiable
on `{0}ᶜ` and `Q` has no atom at `m`, `m ∈ argminSet (shiftCriterion Q v)` iff
`∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q = 0`. -/
theorem mem_argminSet_shiftCriterion_iff_setIntegral_deriv_eq_zero
    {Q : Measure ℝ} {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hdiff : ∀ u ≠ 0, DifferentiableAt ℝ v u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    {m : ℝ} (hnoatom : Q {m} = 0) :
    m ∈ argminSet (shiftCriterion Q v) ↔ ∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q = 0 := by
  have hM_cvx := convexOn_shiftCriterion Q hv hint
  have hae_compl : ({m} : Set ℝ)ᶜ =ᵐ[Q] univ := by
    rw [ae_eq_univ, compl_compl]
    exact hnoatom
  have hrd_ae : (fun x ↦ rightDeriv v (m - x)) =ᵐ[Q] fun x ↦ deriv v (m - x) := by
    filter_upwards [compl_mem_ae_iff.mpr hnoatom] with x hx
    exact rightDeriv_eq_deriv (hdiff (m - x) (sub_ne_zero.mpr (Ne.symm hx)))
  have hld_ae : (fun x ↦ leftDeriv v (m - x)) =ᵐ[Q] fun x ↦ deriv v (m - x) := by
    filter_upwards [compl_mem_ae_iff.mpr hnoatom] with x hx
    exact leftDeriv_eq_deriv (hdiff (m - x) (sub_ne_zero.mpr (Ne.symm hx)))
  rw [mem_argminSet_iff_deriv hM_cvx m,
    rightDeriv_shiftCriterion hv hint m,
    leftDeriv_shiftCriterion hv hint m, integral_congr_ae hrd_ae, integral_congr_ae hld_ae,
    ← setIntegral_univ, ← setIntegral_congr_set hae_compl]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- **Continuous-CDF integral characterization `(32)`–`(33)`** (`Section 3`, lines 397–401):
when `v` is differentiable on `{0}ᶜ` and `F = cdf Q` is continuous at `m`,
`m ∈ argminSet (shiftCriterion Q v) ↔ ∫ x, deriv v (m - x) ∂Q = 0`. -/
theorem mem_argminSet_shiftCriterion_iff_integral_eq_zero_of_continuous
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hdiff : ∀ u ≠ 0, DifferentiableAt ℝ v u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    {m : ℝ} (hcont : ContinuousAt (cdf Q) m) :
    m ∈ argminSet (shiftCriterion Q v) ↔ ∫ x, deriv v (m - x) ∂Q = 0 := by
  have hnoatom : Q {m} = 0 := (Measure.continuousAt_cdf_iff Q m).mp hcont
  have hae_compl : ({m} : Set ℝ)ᶜ =ᵐ[Q] univ := by
    rw [ae_eq_univ, compl_compl]
    exact hnoatom
  have hint_eq : (∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q) = ∫ x, deriv v (m - x) ∂Q := by
    rw [setIntegral_congr_set hae_compl, setIntegral_univ]
  rw [mem_argminSet_shiftCriterion_iff_setIntegral_deriv_eq_zero hv hdiff hint hnoatom, hint_eq]

/-- **First-order set characterization `(32)`** (`Section 3`): when `F = cdf Q` is
continuous on `argminSet (shiftCriterion Q v)`, `argminSet M` equals
`{m | ∫ x, leftDeriv v (m - x) ∂Q = 0 ∧ ∫ x, rightDeriv v (m - x) ∂Q = 0}`. -/
theorem argminSet_shiftCriterion_eq_oneSidedDeriv_eq_zero
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hdiff : ∀ u ≠ 0, DifferentiableAt ℝ v u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (hcont : ∀ m ∈ argminSet (shiftCriterion Q v), ContinuousAt (cdf Q) m) :
    argminSet (shiftCriterion Q v) =
      {m : ℝ | (∫ x, leftDeriv v (m - x) ∂Q) = 0 ∧ (∫ x, rightDeriv v (m - x) ∂Q) = 0} := by
  have hM_cvx := convexOn_shiftCriterion Q hv hint
  refine Set.ext fun m ↦ ?_
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hm
    change m ∈ argminSet (shiftCriterion Q v) at hm
    have hnoatom : Q {m} = 0 := (Measure.continuousAt_cdf_iff Q m).mp (hcont m hm)
    have h_ae : (fun x ↦ leftDeriv v (m - x)) =ᵐ[Q] fun x ↦ rightDeriv v (m - x) := by
      filter_upwards [compl_mem_ae_iff.mpr hnoatom] with x hx
      have hd := hdiff (m - x) (sub_ne_zero.mpr (Ne.symm hx))
      rw [leftDeriv_eq_deriv hd, rightDeriv_eq_deriv hd]
    have heq : (∫ x, leftDeriv v (m - x) ∂Q) = ∫ x, rightDeriv v (m - x) ∂Q :=
      integral_congr_ae h_ae
    rw [mem_argminSet_iff_deriv hM_cvx m, rightDeriv_shiftCriterion hv hint m,
      leftDeriv_shiftCriterion hv hint m] at hm
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hld, hrd⟩
    change m ∈ argminSet (shiftCriterion Q v)
    rw [mem_argminSet_iff_deriv hM_cvx m, rightDeriv_shiftCriterion hv hint m,
      leftDeriv_shiftCriterion hv hint m]
    exact ⟨hld.le, hrd.ge⟩

/-- **Punctured set characterization `(33)`** (`Section 3`): if
`leftDeriv v 0 ≤ 0 ≤ rightDeriv v 0`, `v` is differentiable away from `0`, and `F = cdf Q` is
continuous on `argminSet (shiftCriterion Q v)`, then
`argminSet M = {m | ∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q = 0}`. -/
theorem argminSet_shiftCriterion_eq_setIntegral_deriv_eq_zero
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hv0 : leftDeriv v 0 ≤ 0 ∧ 0 ≤ rightDeriv v 0)
    (hdiff : ∀ u ≠ 0, DifferentiableAt ℝ v u)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (hcont : ∀ m ∈ argminSet (shiftCriterion Q v), ContinuousAt (cdf Q) m) :
    argminSet (shiftCriterion Q v) =
      {m : ℝ | ∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q = 0} := by
  have hM_cvx := convexOn_shiftCriterion Q hv hint
  refine Set.ext fun m ↦ ?_
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hm
    change m ∈ argminSet (shiftCriterion Q v) at hm
    have hnoatom : Q {m} = 0 := (Measure.continuousAt_cdf_iff Q m).mp (hcont m hm)
    exact (mem_argminSet_shiftCriterion_iff_setIntegral_deriv_eq_zero hv hdiff hint hnoatom).mp hm
  · intro hset
    have h_ae_compl : ∀ᵐ x ∂(Q.restrict ({m} : Set ℝ)ᶜ),
        rightDeriv v (m - x) = deriv v (m - x) ∧ leftDeriv v (m - x) = deriv v (m - x) := by
      rw [ae_restrict_iff' (measurableSet_singleton m).compl]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hd := hdiff (m - x) (sub_ne_zero.mpr (Ne.symm hx))
      exact ⟨rightDeriv_eq_deriv hd, leftDeriv_eq_deriv hd⟩
    have hrd_int : Integrable (fun x ↦ rightDeriv v (m - x)) Q := by
      have hfn : (fun x ↦ rightDeriv (fun u ↦ v (u - x)) m) = fun x ↦ rightDeriv v (m - x) :=
        funext fun x ↦ by
          have hsub : (fun u ↦ v (u - x)) = fun u ↦ v (u + (-x)) := by ext u; ring_nf
          rw [hsub, rightDeriv_comp_add_const hv]
          ring_nf
      exact hfn ▸ (hint m).1
    have hld_int : Integrable (fun x ↦ leftDeriv v (m - x)) Q := by
      have hfn : (fun x ↦ leftDeriv (fun u ↦ v (u - x)) m) = fun x ↦ leftDeriv v (m - x) :=
        funext fun x ↦ by
          have hsub : (fun u ↦ v (u - x)) = fun u ↦ v (u + (-x)) := by ext u; ring_nf
          rw [hsub, leftDeriv_comp_add_const hv]
          ring_nf
      exact hfn ▸ (hint m).2
    have hrd_compl :
        (∫ x in ({m} : Set ℝ)ᶜ, rightDeriv v (m - x) ∂Q) =
          ∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q :=
      setIntegral_congr_ae (measurableSet_singleton m).compl
        ((ae_restrict_iff' (measurableSet_singleton m).compl).mp
          (h_ae_compl.mono fun _ h ↦ h.1))
    have hld_compl :
        (∫ x in ({m} : Set ℝ)ᶜ, leftDeriv v (m - x) ∂Q) =
          ∫ x in ({m} : Set ℝ)ᶜ, deriv v (m - x) ∂Q :=
      setIntegral_congr_ae (measurableSet_singleton m).compl
        ((ae_restrict_iff' (measurableSet_singleton m).compl).mp
          (h_ae_compl.mono fun _ h ↦ h.2))
    have hrd_atom :
        (∫ x in ({m} : Set ℝ), rightDeriv v (m - x) ∂Q) = Q.real {m} * rightDeriv v 0 := by
      rw [setIntegral_congr_fun (measurableSet_singleton m) (fun x hx ↦ by
        simp only [mem_singleton_iff] at hx; rw [hx, sub_self]),
        setIntegral_const, smul_eq_mul]
    have hld_atom :
        (∫ x in ({m} : Set ℝ), leftDeriv v (m - x) ∂Q) = Q.real {m} * leftDeriv v 0 := by
      rw [setIntegral_congr_fun (measurableSet_singleton m) (fun x hx ↦ by
        simp only [mem_singleton_iff] at hx; rw [hx, sub_self]),
        setIntegral_const, smul_eq_mul]
    change m ∈ argminSet (shiftCriterion Q v)
    rw [mem_argminSet_iff_deriv hM_cvx m,
      rightDeriv_shiftCriterion hv hint m, leftDeriv_shiftCriterion hv hint m]
    have hrd_eq : (∫ x, rightDeriv v (m - x) ∂Q) = Q.real {m} * rightDeriv v 0 := by
      rw [← integral_add_compl (measurableSet_singleton m) hrd_int, hrd_compl, hset, add_zero,
        hrd_atom]
    have hld_eq : (∫ x, leftDeriv v (m - x) ∂Q) = Q.real {m} * leftDeriv v 0 := by
      rw [← integral_add_compl (measurableSet_singleton m) hld_int, hld_compl, hset, add_zero,
        hld_atom]
    rw [hrd_eq, hld_eq]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hv0.1,
      mul_nonneg measureReal_nonneg hv0.2⟩

/-- **Uniqueness under strict convexity** (`Section 3`): if `v` is strictly convex on `ℝ` and
`argminSet (shiftCriterion Q v)` is nonempty, then `shiftCriterion Q v` has a unique minimizer. -/
theorem unique_argmin_of_strictConvex {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {v : ℝ → ℝ} (hv : StrictConvexOn ℝ univ v)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ v (u - x)))
    (hne : (argminSet (shiftCriterion Q v)).Nonempty) :
    ∃! m : ℝ, m ∈ argminSet (shiftCriterion Q v) := by
  obtain ⟨m₁, hm₁⟩ := hne
  refine ⟨m₁, hm₁, fun m₂ hm₂ ↦ ?_⟩
  by_contra hne_m
  have hmeas : ∀ s, Measurable (fun x ↦ v (s - x)) := fun s ↦
    (continuousOn_univ.mp (hv.convexOn.continuousOn isOpen_univ)).measurable.comp
      (measurable_const.sub measurable_id)
  have hcvx : ∀ x, ConvexOn ℝ univ (fun u ↦ v (u - x)) := fun x ↦
    hv.convexOn.comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x)
  have hint1 : Integrable (fun x ↦ v (m₁ - x) - v (-x)) Q := by
    simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _ hmeas hcvx hint 0 m₁
  have hint2 : Integrable (fun x ↦ v (m₂ - x) - v (-x)) Q := by
    simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _ hmeas hcvx hint 0 m₂
  set mid : ℝ := (1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₂
  have hint_mid : Integrable (fun x ↦ v (mid - x) - v (-x)) Q := by
    simpa using integrable_sub_of_hasIntegrableOneSidedDerivs Q _ hmeas hcvx hint 0 mid
  have hstrict : ∀ x : ℝ, 0 <
      ((1 / 2 : ℝ) * (v (m₁ - x) - v (-x)) + (1 / 2 : ℝ) * (v (m₂ - x) - v (-x))) -
        (v (mid - x) - v (-x)) := by
    intro x
    have hne_x : m₁ - x ≠ m₂ - x := fun h ↦ hne_m (by linarith)
    have hmid_x : mid - x = (1 / 2 : ℝ) * (m₁ - x) + (1 / 2 : ℝ) * (m₂ - x) := by dsimp [mid]; ring
    have hsc := hv.2 (mem_univ (m₁ - x)) (mem_univ (m₂ - x)) hne_x
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    rw [hmid_x]
    linarith
  have hint_diff : Integrable (fun x ↦
      ((1 / 2 : ℝ) * (v (m₁ - x) - v (-x)) + (1 / 2 : ℝ) * (v (m₂ - x) - v (-x))) -
        (v (mid - x) - v (-x))) Q :=
    ((hint1.const_mul _).add (hint2.const_mul _)).sub hint_mid
  have hpos_int : 0 < ∫ x,
      (((1 / 2 : ℝ) * (v (m₁ - x) - v (-x)) + (1 / 2 : ℝ) * (v (m₂ - x) - v (-x))) -
        (v (mid - x) - v (-x))) ∂Q := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hstrict x).le) hint_diff]
    have hsupp : Function.support (fun x ↦
        ((1 / 2 : ℝ) * (v (m₁ - x) - v (-x)) + (1 / 2 : ℝ) * (v (m₂ - x) - v (-x))) -
          (v (mid - x) - v (-x))) = univ :=
      Set.eq_univ_of_forall fun x ↦ Function.mem_support.mpr (hstrict x).ne'
    rw [hsupp]
    exact (measure_univ (μ := Q)).symm ▸ zero_lt_one
  rw [integral_sub
      (f := fun x ↦ (1 / 2 : ℝ) * (v (m₁ - x) - v (-x)) + (1 / 2 : ℝ) * (v (m₂ - x) - v (-x)))
      (g := fun x ↦ v (mid - x) - v (-x))
      ((hint1.const_mul _).add (hint2.const_mul _)) hint_mid,
    integral_add (f := fun x ↦ (1 / 2 : ℝ) * (v (m₁ - x) - v (-x)))
      (g := fun x ↦ (1 / 2 : ℝ) * (v (m₂ - x) - v (-x)))
      (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul] at hpos_int
  have hle1 : shiftCriterion Q v m₁ ≤ shiftCriterion Q v mid := mem_argminSet_iff.mp hm₁ mid
  have hle2 : shiftCriterion Q v m₂ ≤ shiftCriterion Q v mid := mem_argminSet_iff.mp hm₂ mid
  rw [shiftCriterion_def, shiftCriterion_def] at hle1 hle2
  linarith

end ShiftInvariantCriterion

end Papers.arxiv_2311_17623
