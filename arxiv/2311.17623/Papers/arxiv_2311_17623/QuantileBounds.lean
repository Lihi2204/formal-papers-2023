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

public import PaperLib.Statistics.Estimation.QuantileLoss
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.ShiftCriterion
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LeftRightLim

/-!
# Quantile Estimators as Convex M-Estimators

This module formalizes Section 4 of Ferger (`arXiv:2311.17623v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Check loss (`Section 4`, line 414)**: `checkLoss α u = u * (1_{[0, ∞)}(u) - α)`, its
   equivalence to `Statistics.checkLoss (1 - α) u`, its convexity on `ℝ`, and its one-sided
   derivatives `D^+ v_α(u) = 1_{[0, ∞)}(u) - α` and `D^- v_α(u) = 1_{(0, ∞)}(u) - α`.
2. **Population and empirical quantiles (`Section 4`, lines 415–417)**: identification of
   `D^+ M(t) = F(t) - α`, `D^- M(t) = F(t-) - α`, the population `α`-quantile
   `smallestArgmin (shiftCriterion Q (checkLoss α)) = Q.quantile α`, and the empirical
   `α`-quantile `m̂_k = F_k⁻¹(α)`.
3. **Supremal quantile inequality (`Section 4`, `(34)` / `\label{q}`) and comparison with
   Serfling (`(35)`–`(37)`)**: finite-sample exponential bound for `sup_{k ≥ n} |F_k⁻¹(α) - F⁻¹(α)|`
   with constant `2`, contrasted with Serfling's union-bound constant `2 / (1 - exp(-2 d(x)²)) > 2`.

## Main declarations

* `Papers.arxiv_2311_17623.checkLoss`,
  `Papers.arxiv_2311_17623.checkLoss_eq_statistics_checkLoss`: the asymmetric absolute-deviation
  check loss `v_α` and its identification with `Statistics.checkLoss (1 - α)`.
* `Papers.arxiv_2311_17623.rightDeriv_shiftCriterion_checkLoss`,
  `Papers.arxiv_2311_17623.leftDeriv_shiftCriterion_checkLoss`: one-sided derivatives
  `F(t) - α` and `F(t-) - α`.
* `Papers.arxiv_2311_17623.smallestArgmin_shiftCriterion_checkLoss`: identification of the
  smallest minimizer with `MeasureTheory.Measure.quantile`.
* `Papers.arxiv_2311_17623.sup_abs_empiricalQuantile_sub_tail_bound`: inequality `(34)`.
* `Papers.arxiv_2311_17623.abs_empiricalQuantile_sub_tail_bound`: Serfling's pointwise bound
  `(35)`.
* `Papers.arxiv_2311_17623.sup_abs_empiricalQuantile_sub_serfling_bound`,
  `Papers.arxiv_2311_17623.ferger_prefactor_lt_serfling_prefactor`,
  `Papers.arxiv_2311_17623.ferger_bound_lt_serfling_bound`: concrete union-bound instantiation
  `(36)`–`(37)` and strict comparison with Ferger's prefactor `2`.

## Source correspondence

* `supremal.tex`, Section 4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_17623

/-! ### 1. Check loss and its one-sided derivatives -/

section CheckLoss

/-- The quantile check loss `v_α(u) = u * (1_{[0, ∞)}(u) - α)` for `α ∈ (0, 1)`
(`Section 4`). -/
@[expose] def checkLoss (α u : ℝ) : ℝ :=
  u * (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) u - α)

/-- Definitional unfolding of `checkLoss`. -/
@[simp]
theorem checkLoss_def (α u : ℝ) :
    checkLoss α u = u * (Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) u - α) :=
  rfl

/-- `checkLoss α u` equals `max ((1 - α) * u) (-α * u)`. -/
theorem checkLoss_eq_max (α u : ℝ) :
    checkLoss α u = max ((1 - α) * u) (-α * u) := by
  simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
  split_ifs with hu
  · have hle : -α * u ≤ (1 - α) * u := by nlinarith
    rw [max_eq_left hle]
    ring
  · have hle : (1 - α) * u ≤ -α * u := by nlinarith [not_le.mp hu]
    rw [max_eq_right hle]
    ring

/-- `checkLoss α u` equals canonical `PaperLib.Statistics.quantileLoss (1 - α) u` from
`PaperLib.Statistics.Estimation.QuantileLoss`. -/
theorem checkLoss_eq_statistics_checkLoss (α u : ℝ) :
    checkLoss α u = PaperLib.Statistics.quantileLoss (1 - α) u := by
  rw [checkLoss_eq_max, PaperLib.Statistics.quantileLoss_eq_max]
  have hsub : 1 - α - 1 = -α := by ring
  rw [hsub]

/-- `checkLoss α` is convex on `ℝ` for every `α : ℝ` (`Section 4`). -/
theorem convexOn_checkLoss (α : ℝ) : ConvexOn ℝ univ (checkLoss α) := by
  have heq : checkLoss α = fun u ↦ max ((1 - α) * u) (-α * u) :=
    funext (checkLoss_eq_max α)
  rw [heq]
  have hlin : ∀ c : ℝ, ConvexOn ℝ univ (fun u : ℝ ↦ c * u) := fun c ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq (by ring)⟩
  exact (hlin (1 - α)).sup (hlin (-α))

/-- Right derivative of `checkLoss α`: `D^+ v_α(u) = 1_{[0, ∞)}(u) - α` (`Section 4`). -/
theorem rightDeriv_checkLoss (α u : ℝ) :
    rightDeriv (checkLoss α) u = Set.indicator (Set.Ici 0) (fun _ ↦ (1 : ℝ)) u - α := by
  simp only [Set.indicator_apply, mem_Ici]
  split_ifs with hu
  · have hd : HasDerivWithinAt (checkLoss α) (1 - α) (Ioi u) u := by
      have hid : HasDerivWithinAt (fun x : ℝ ↦ (1 - α) * x) (1 - α) (Ioi u) u := by
        simpa only [mul_one, id_eq] using ((hasDerivWithinAt_id u (Ioi u)).const_mul (1 - α))
      refine hid.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) ?_
      · simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
        split_ifs <;> linarith [show u < y from hy]
      · simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
        split_ifs; linarith
    simpa [rightDeriv_def] using hd.derivWithin (uniqueDiffWithinAt_Ioi u)
  · have hu' : u < 0 := not_le.mp hu
    have hd : HasDerivWithinAt (checkLoss α) (-α) (Ioi u) u := by
      have hid : HasDerivWithinAt (fun x : ℝ ↦ -α * x) (-α) (Ioi u) u := by
        simpa only [mul_one, id_eq] using ((hasDerivWithinAt_id u (Ioi u)).const_mul (-α))
      have hev : ∀ᶠ y in 𝓝[>] u, checkLoss α y = -α * y := by
        filter_upwards [Ioo_mem_nhdsGT hu'] with y hy
        simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
        split_ifs <;> linarith [hy.2]
      refine hid.congr_of_eventuallyEq hev ?_
      simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
      split_ifs; linarith
    simpa [rightDeriv_def] using hd.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- Left derivative of `checkLoss α`: `D^- v_α(u) = 1_{(0, ∞)}(u) - α` (`Section 4`). -/
theorem leftDeriv_checkLoss (α u : ℝ) :
    leftDeriv (checkLoss α) u = Set.indicator (Set.Ioi 0) (fun _ ↦ (1 : ℝ)) u - α := by
  simp only [Set.indicator_apply, mem_Ioi]
  split_ifs with hu
  · have hd : HasDerivWithinAt (checkLoss α) (1 - α) (Iio u) u := by
      have hid : HasDerivWithinAt (fun x : ℝ ↦ (1 - α) * x) (1 - α) (Iio u) u := by
        simpa only [mul_one, id_eq] using ((hasDerivWithinAt_id u (Iio u)).const_mul (1 - α))
      have hev : ∀ᶠ y in 𝓝[<] u, checkLoss α y = (1 - α) * y := by
        filter_upwards [Ioo_mem_nhdsLT hu] with y hy
        simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
        split_ifs <;> linarith [hy.1]
      refine hid.congr_of_eventuallyEq hev ?_
      simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
      split_ifs <;> linarith
    simpa [leftDeriv_def] using hd.derivWithin (uniqueDiffWithinAt_Iio u)
  · have hu' : u ≤ 0 := not_lt.mp hu
    have hd : HasDerivWithinAt (checkLoss α) (-α) (Iio u) u := by
      have hid : HasDerivWithinAt (fun x : ℝ ↦ -α * x) (-α) (Iio u) u := by
        simpa only [mul_one, id_eq] using ((hasDerivWithinAt_id u (Iio u)).const_mul (-α))
      refine hid.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) ?_
      · simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
        split_ifs <;> linarith [show y < u from hy]
      · simp only [checkLoss_def, Set.indicator_apply, mem_Ici]
        split_ifs <;> linarith
    simpa [leftDeriv_def] using hd.derivWithin (uniqueDiffWithinAt_Iio u)

/-- Coercivity of `checkLoss α` at `+∞` when `α < 1`. -/
theorem tendsto_checkLoss_atTop {α : ℝ} (hα1 : α < 1) :
    Tendsto (checkLoss α) atTop atTop := by
  have hc : 0 < 1 - α := sub_pos.mpr hα1
  have hlim : Tendsto (fun u : ℝ ↦ (1 - α) * u) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  refine tendsto_atTop_mono (fun u ↦ ?_) hlim
  rw [checkLoss_eq_max]
  exact le_max_left _ _

/-- Coercivity of `checkLoss α` at `-∞` when `0 < α`. -/
theorem tendsto_checkLoss_atBot {α : ℝ} (hα0 : 0 < α) :
    Tendsto (checkLoss α) atBot atTop := by
  have hlim : Tendsto (fun u : ℝ ↦ (-α) * u) atBot atTop :=
    Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr hα0) tendsto_id
  refine tendsto_atTop_mono (fun u ↦ ?_) hlim
  rw [checkLoss_eq_max]
  exact le_max_right _ _

private lemma rightDeriv_checkLoss_sub (α s x : ℝ) :
    rightDeriv (fun u ↦ checkLoss α (u - x)) s =
      Set.indicator (Set.Iic s) (fun _ ↦ (1 : ℝ)) x - α := by
  have hfn : (fun u ↦ checkLoss α (u - x)) = fun u ↦ checkLoss α (u + (-x)) := by
    ext u; ring_nf
  have hd : HasDerivWithinAt (fun u ↦ checkLoss α (u + (-x)))
      (rightDeriv (checkLoss α) (s + (-x))) (Ioi s) s := by
    rw [hasDerivWithinAt_iff_tendsto]
    have ht : Tendsto (fun u ↦ u + (-x)) (𝓝[Ioi s] s) (𝓝[Ioi (s + (-x))] (s + (-x))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u ↦ u + (-x))
        (((continuous_id.add continuous_const).tendsto s).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          change s + (-x) < u + (-x); change s < u at hu; linarith)
    refine ((hasDerivWithinAt_iff_tendsto.mp
      (hasDerivWithinAt_rightDeriv (convexOn_checkLoss α) (s + (-x)))).comp ht).congr
        fun u ↦ ?_
    dsimp only [Function.comp_def]
    ring_nf
  rw [hfn, rightDeriv_def, hd.derivWithin (uniqueDiffWithinAt_Ioi s), rightDeriv_checkLoss]
  simp only [Set.indicator_apply, mem_Ici, mem_Iic]
  split_ifs <;> linarith

private lemma leftDeriv_checkLoss_sub (α s x : ℝ) :
    leftDeriv (fun u ↦ checkLoss α (u - x)) s =
      Set.indicator (Set.Iio s) (fun _ ↦ (1 : ℝ)) x - α := by
  have hfn : (fun u ↦ checkLoss α (u - x)) = fun u ↦ checkLoss α (u + (-x)) := by
    ext u; ring_nf
  have hd : HasDerivWithinAt (fun u ↦ checkLoss α (u + (-x)))
      (leftDeriv (checkLoss α) (s + (-x))) (Iio s) s := by
    rw [hasDerivWithinAt_iff_tendsto]
    have ht : Tendsto (fun u ↦ u + (-x)) (𝓝[Iio s] s) (𝓝[Iio (s + (-x))] (s + (-x))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun u ↦ u + (-x))
        (((continuous_id.add continuous_const).tendsto s).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          change u + (-x) < s + (-x); change u < s at hu; linarith)
    refine ((hasDerivWithinAt_iff_tendsto.mp
      (hasDerivWithinAt_leftDeriv (convexOn_checkLoss α) (s + (-x)))).comp ht).congr
        fun u ↦ ?_
    dsimp only [Function.comp_def]
    ring_nf
  rw [hfn, leftDeriv_def, hd.derivWithin (uniqueDiffWithinAt_Iio s), leftDeriv_checkLoss]
  simp only [Set.indicator_apply, mem_Ioi, mem_Iio]
  split_ifs <;> linarith

/-- `checkLoss α (u - x)` has integrable one-sided derivatives under any probability measure. -/
theorem hasIntegrableOneSidedDerivs_checkLoss (Q : Measure ℝ) [IsProbabilityMeasure Q] (α : ℝ) :
    HasIntegrableOneSidedDerivs Q (fun x u ↦ checkLoss α (u - x)) := by
  intro s
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable (fun x ↦ rightDeriv (fun u ↦ checkLoss α (u - x)) s) := by
      have heq : (fun x ↦ rightDeriv (fun u ↦ checkLoss α (u - x)) s) =
          fun x ↦ Set.indicator (Set.Iic s) (fun _ ↦ (1 : ℝ)) x - α :=
        funext (rightDeriv_checkLoss_sub α s)
      rw [heq]
      exact (measurable_const.indicator measurableSet_Iic).sub measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 + |α|)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, rightDeriv_checkLoss_sub]
    calc |Set.indicator (Set.Iic s) (fun _ ↦ (1 : ℝ)) x - α|
        ≤ |Set.indicator (Set.Iic s) (fun _ ↦ (1 : ℝ)) x| + |α| := abs_sub _ _
      _ ≤ 1 + |α| := by
        gcongr
        simp only [Set.indicator_apply]
        split_ifs <;> norm_num
  · have hmeas : Measurable (fun x ↦ leftDeriv (fun u ↦ checkLoss α (u - x)) s) := by
      have heq : (fun x ↦ leftDeriv (fun u ↦ checkLoss α (u - x)) s) =
          fun x ↦ Set.indicator (Set.Iio s) (fun _ ↦ (1 : ℝ)) x - α :=
        funext (leftDeriv_checkLoss_sub α s)
      rw [heq]
      exact (measurable_const.indicator measurableSet_Iio).sub measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 + |α|)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, leftDeriv_checkLoss_sub]
    calc |Set.indicator (Set.Iio s) (fun _ ↦ (1 : ℝ)) x - α|
        ≤ |Set.indicator (Set.Iio s) (fun _ ↦ (1 : ℝ)) x| + |α| := abs_sub _ _
      _ ≤ 1 + |α| := by
        gcongr
        simp only [Set.indicator_apply]
        split_ifs <;> norm_num

end CheckLoss

/-! ### 2. Population and empirical quantiles (`Section 4`) -/

section QuantileIdentification

/-- Right derivative of the check-loss shift criterion: `D^+ M(t) = F(t) - α` (`Section 4`). -/
theorem rightDeriv_shiftCriterion_checkLoss (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (α t : ℝ) :
    rightDeriv (shiftCriterion Q (checkLoss α)) t = cdf Q t - α := by
  rw [rightDeriv_shiftCriterion (convexOn_checkLoss α)
    (hasIntegrableOneSidedDerivs_checkLoss Q α) t]
  have heq : (fun x ↦ rightDeriv (checkLoss α) (t - x)) =
      fun x ↦ Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) x - α := by
    ext x
    rw [rightDeriv_checkLoss]
    simp only [Set.indicator_apply, mem_Ici, mem_Iic]
    split_ifs <;> linarith
  rw [heq, integral_sub
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) (integrable_const α),
    integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul, cdf_eq_real]

/-- Left derivative of the check-loss shift criterion: `D^- M(t) = F(t-) - α` (`Section 4`). -/
theorem leftDeriv_shiftCriterion_checkLoss (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (α t : ℝ) :
    leftDeriv (shiftCriterion Q (checkLoss α)) t = Function.leftLim ⇑(cdf Q) t - α := by
  rw [leftDeriv_shiftCriterion (convexOn_checkLoss α)
    (hasIntegrableOneSidedDerivs_checkLoss Q α) t]
  have heq : (fun x ↦ leftDeriv (checkLoss α) (t - x)) =
      fun x ↦ Set.indicator (Set.Iio t) (fun _ ↦ (1 : ℝ)) x - α := by
    ext x
    rw [leftDeriv_checkLoss]
    simp only [Set.indicator_apply, mem_Ioi, mem_Iio]
    split_ifs <;> linarith
  rw [heq, integral_sub
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio) (integrable_const α),
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul, MeasureTheory.Measure.leftLim_cdf Q t]

/-- `A(M)` for `checkLoss α` is the set of all `α`-quantiles `{t | F(t-) ≤ α ≤ F(t)}`
(`Section 4`). -/
theorem mem_argminSet_shiftCriterion_checkLoss_iff (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (α t : ℝ) :
    t ∈ argminSet (shiftCriterion Q (checkLoss α)) ↔
      Function.leftLim ⇑(cdf Q) t ≤ α ∧ α ≤ cdf Q t := by
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hM_cvx := convexOn_criterionFun Q (fun x u ↦ checkLoss α (u - x))
    (fun s ↦ hv_cont.measurable.comp (measurable_const.sub measurable_id))
    (fun x ↦ (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x))
    (hasIntegrableOneSidedDerivs_checkLoss Q α) 0
  have h_eq : shiftCriterion Q (checkLoss α) =
      criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0 := by
    ext s; rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  rw [h_eq, mem_argminSet_iff_deriv hM_cvx t, ← h_eq,
    leftDeriv_shiftCriterion_checkLoss, rightDeriv_shiftCriterion_checkLoss]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨sub_nonpos.mp h1, sub_nonneg.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_nonpos.mpr h1, sub_nonneg.mpr h2⟩

/-- The smallest minimizer of `shiftCriterion Q (checkLoss α)` is `Q.quantile α`
(`Section 4`). -/
theorem smallestArgmin_shiftCriterion_checkLoss (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    smallestArgmin (shiftCriterion Q (checkLoss α)) = Q.quantile α := by
  obtain ⟨hcomp, hne⟩ := isCompact_nonempty_argminSet_shiftCriterion (convexOn_checkLoss α)
    (hasIntegrableOneSidedDerivs_checkLoss Q α)
    (tendsto_checkLoss_atTop hα1) (tendsto_checkLoss_atBot hα0)
  have hbdd : BddBelow (argminSet (shiftCriterion Q (checkLoss α))) := hcomp.bddBelow
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hM_cvx := convexOn_criterionFun Q (fun x u ↦ checkLoss α (u - x))
    (fun s ↦ hv_cont.measurable.comp (measurable_const.sub measurable_id))
    (fun x ↦ (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x))
    (hasIntegrableOneSidedDerivs_checkLoss Q α) 0
  have h_eq : shiftCriterion Q (checkLoss α) =
      criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0 := by
    ext s; rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  have hiff : ∀ t : ℝ, smallestArgmin (shiftCriterion Q (checkLoss α)) ≤ t ↔ Q.quantile α ≤ t := by
    intro t
    rw [h_eq]
    have hne' : (argminSet (criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0)).Nonempty := by
      rwa [← h_eq]
    have hbdd' : BddBelow (argminSet (criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0)) := by
      rwa [← h_eq]
    rw [smallestArgmin_le_iff_rightDeriv_nonneg hM_cvx hne' hbdd' t, ← h_eq,
      rightDeriv_shiftCriterion_checkLoss, sub_nonneg,
      MeasureTheory.Measure.quantile_le_iff Q hα0 hα1]
  exact le_antisymm ((hiff (Q.quantile α)).mpr le_rfl)
    ((hiff (smallestArgmin (shiftCriterion Q (checkLoss α)))).mp le_rfl)

/-- For sample size `k ≥ 1`, the convex M-estimator for `checkLoss α` equals the empirical
`α`-quantile `((empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)).quantile α`
(`Section 4`). -/
theorem smallestConvexMEstimator_checkLoss_eq_empiricalQuantile {Ω : Type*}
    (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    smallestConvexMEstimator (fun x t ↦ checkLoss α (t - x)) 0 X k ω =
      ((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)).quantile α := by
  let Qk : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hemp_eq : empiricalCriterion (fun x t ↦ checkLoss α (t - x)) 0 X k ω =
      shiftCriterion Qk (checkLoss α) := by
    ext t
    rw [empiricalCriterion_def, shiftCriterion_def]
    simp only [zero_sub]
    have hcont : Continuous fun y : ℝ ↦ checkLoss α (t - y) - checkLoss α (-y) :=
      (hv_cont.comp (continuous_const.sub continuous_id)).sub
        (hv_cont.comp continuous_neg)
    dsimp only [Qk]
    rw [TauCeti.Probability.integral_empiricalMeasure hcont.stronglyMeasurable,
      Nat.sub_add_cancel hk, smul_eq_mul, one_div]
  rw [smallestConvexMEstimator_def, hemp_eq,
    smallestArgmin_shiftCriterion_checkLoss Qk hα0 hα1]

end QuantileIdentification

/-! ### 3. Supremal quantile inequality `(34)` and Serfling comparison `(35)`–`(37)` -/

section SupremalQuantileInequality

/-- **Supremal quantile inequality `(34)`** (Ferger `arXiv:2311.17623v1`):
for i.i.d. real random variables `X_i` with common law `Q` and unique `α`-quantile
`q_α = Q.quantile α`, for all `x > 0` and sample size `n ≥ 1`,
`ℙ(sup_{k ≥ n} |F_k⁻¹(α) - F⁻¹(α)| > x) ≤ 2 exp(-2 n d(x)²)` where
`d(x) = min {F(q_α + x) - α, α - F(q_α - x)} > 0`. -/
theorem sup_abs_empiricalQuantile_sub_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x)) ∧
      P.real {ω | ∃ k ≥ n,
        x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
          Measure ℝ)).quantile α - Q.quantile α|} ≤
        2 * Real.exp (-2 * (n : ℝ) *
          (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2) := by
  let h : ℝ → ℝ → ℝ := fun s t ↦ checkLoss α (t - s)
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hmeas : ∀ t, Measurable (fun s ↦ h s t) := fun t ↦
    hv_cont.measurable.comp (measurable_const.sub measurable_id)
  have hcvx : ∀ s, ConvexOn ℝ univ (h s) := fun s ↦
    (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ s)
  have hint : HasIntegrableOneSidedDerivs Q h := hasIntegrableOneSidedDerivs_checkLoss Q α
  have hM_eq : criterionFun Q h 0 = shiftCriterion Q (checkLoss α) := by
    ext t; rw [shiftCriterion_def, criterionFun_def]; dsimp only [h]; simp only [zero_sub]
  have hm : Q.quantile α ∈ argminSet (criterionFun Q h 0) := by
    rw [hM_eq, huniq]
    exact mem_singleton _
  have hbdd : HasBoundedRightDeriv Q h (Q.quantile α) (fun _ ↦ -α) (fun _ ↦ 1 - α) := by
    intro y _
    refine ⟨by linarith, Eventually.of_forall fun s ↦ ?_⟩
    dsimp only [h]
    rw [rightDeriv_checkLoss_sub]
    simp only [Set.indicator_apply]
    split_ifs <;> constructor <;> linarith
  have hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h 0 X k ω)) := by
    intro k hk
    refine Eventually.of_forall fun ω ↦ ?_
    let Qk : Measure ℝ :=
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) : Measure ℝ)
    have hemp_eq : empiricalCriterion h 0 X k ω = shiftCriterion Qk (checkLoss α) := by
      ext t
      rw [empiricalCriterion_def, shiftCriterion_def]
      simp only [zero_sub, h]
      have hcont : Continuous fun y : ℝ ↦ checkLoss α (t - y) - checkLoss α (-y) :=
        (hv_cont.comp (continuous_const.sub continuous_id)).sub
          (hv_cont.comp continuous_neg)
      dsimp only [Qk]
      rw [TauCeti.Probability.integral_empiricalMeasure hcont.stronglyMeasurable,
        Nat.sub_add_cancel hk, smul_eq_mul, one_div]
    rw [hemp_eq]
    obtain ⟨hcomp, hne⟩ := isCompact_nonempty_argminSet_shiftCriterion (convexOn_checkLoss α)
      (hasIntegrableOneSidedDerivs_checkLoss Qk α)
      (tendsto_checkLoss_atTop hα1) (tendsto_checkLoss_atBot hα0)
    exact ⟨hne, hcomp.bddBelow⟩
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint 0
  have huniq' : argminSet (criterionFun Q h 0) = {Q.quantile α} := by rwa [hM_eq]
  have hd_pos := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq' hx
  rw [hM_eq, rightDeriv_shiftCriterion_checkLoss, rightDeriv_shiftCriterion_checkLoss] at hd_pos
  have hd_eq : min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x)) =
      min (rightDeriv (criterionFun Q h 0) (Q.quantile α + x))
        (-rightDeriv (criterionFun Q h 0) (Q.quantile α - x)) := by
    rw [hM_eq, rightDeriv_shiftCriterion_checkLoss, rightDeriv_shiftCriterion_checkLoss]
    ring_nf
  refine ⟨by convert hd_pos using 2; ring, ?_⟩
  have hmain := sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
    hemp hbdd hn hx
  have hset_eq : {ω | ∃ k ≥ n,
      x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
        Measure ℝ)).quantile α - Q.quantile α|} =
      {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h 0 X k ω - Q.quantile α|} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, hlt⟩
      refine ⟨k, hk, ?_⟩
      rwa [smallestConvexMEstimator_checkLoss_eq_empiricalQuantile X hα0 hα1 (hn.trans hk) ω]
    · rintro ⟨k, hk, hlt⟩
      refine ⟨k, hk, ?_⟩
      rwa [smallestConvexMEstimator_checkLoss_eq_empiricalQuantile X hα0 hα1 (hn.trans hk) ω] at hlt
  rw [hset_eq]
  refine hmain.trans ?_
  have hA1 : (1 - α) - (-α) = 1 := by ring
  rw [hA1, max_self, Real.one_rpow, mul_one, ← hd_eq]

/-- **Serfling's pointwise quantile bound `(35)`** (Serfling 1980, Theorem 2.3.2; Ferger
`arXiv:2311.17623v1`): immediate specialization of `(34)` to `k = n`. -/
theorem abs_empiricalQuantile_sub_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) :
      Measure ℝ)).quantile α - Q.quantile α|} ≤
      2 * Real.exp (-2 * (n : ℝ) *
        (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2) := by
  refine (measureReal_mono ?_).trans
    (sup_abs_empiricalQuantile_sub_tail_bound hX hindep hlaw hα0 hα1 huniq hn hx).2
  exact fun ω hω ↦ ⟨n, le_rfl, hω⟩

/-- **Serfling's union-bound geometric series `(36)`–`(37)`** (`Section 4`):
summing the pointwise bounds `2 ρ^k` over `k ≥ n` yields `(2 / (1 - ρ)) ρ^n` with
`ρ = exp(-2 d²)`. -/
theorem serfling_union_bound_geometric_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Set Ω}
    {d : ℝ} (hd : 0 < d)
    (hbound : ∀ k ≥ 1, P.real (E k) ≤ 2 * (Real.exp (-2 * d ^ 2)) ^ k)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real (⋃ k ≥ n, E k) ≤
      (2 / (1 - Real.exp (-2 * d ^ 2))) * Real.exp (-2 * (n : ℝ) * d ^ 2) := by
  let ρ : ℝ := Real.exp (-2 * d ^ 2)
  have hρ_nonneg : 0 ≤ ρ := Real.exp_nonneg _
  have hρ_lt_one : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum_geom : Summable (fun k : ℕ ↦ 2 * ρ ^ (k + n)) := by
    have h1 : (fun k : ℕ ↦ 2 * ρ ^ (k + n)) = fun k : ℕ ↦ (2 * ρ ^ n) * ρ ^ k := by
      ext k; rw [pow_add]; ring
    rw [h1]
    exact (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left _
  have hunion_eq : (⋃ k ≥ n, E k) = ⋃ m : ℕ, E (m + n) := by
    ext ω
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk, hω⟩
      exact ⟨k - n, by rwa [Nat.sub_add_cancel hk]⟩
    · rintro ⟨m, hω⟩
      exact ⟨m + n, Nat.le_add_left n m, hω⟩
  rw [hunion_eq]
  have hterm : ∀ m : ℕ, P.real (E (m + n)) ≤ 2 * ρ ^ (m + n) := fun m ↦
    hbound (m + n) (hn.trans (Nat.le_add_left n m))
  have hsum_prob : Summable (fun m : ℕ ↦ P.real (E (m + n))) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm hsum_geom
  have htsum : ∑' m : ℕ, P.real (E (m + n)) ≤ ∑' m : ℕ, 2 * ρ ^ (m + n) :=
    Summable.tsum_le_tsum hterm hsum_prob hsum_geom
  have hsub : P.real (⋃ m : ℕ, E (m + n)) ≤ ∑' m : ℕ, P.real (E (m + n)) := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg) ?_
    refine (measure_iUnion_le _).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_prob]
    exact tsum_le_tsum fun m ↦ (ofReal_measureReal (μ := P) (s := E (m + n))).ge
  have hgeom_val : ∑' m : ℕ, 2 * ρ ^ (m + n) = (2 / (1 - ρ)) * Real.exp (-2 * (n : ℝ) * d ^ 2) := by
    have h1 : (fun m : ℕ ↦ 2 * ρ ^ (m + n)) = fun m : ℕ ↦ (2 * ρ ^ n) * ρ ^ m := by
      ext m; rw [pow_add]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hρ_nonneg hρ_lt_one]
    have hpow : ρ ^ n = Real.exp (-2 * (n : ℝ) * d ^ 2) := by
      dsimp [ρ]
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hpow]
    ring
  exact hsub.trans (htsum.trans hgeom_val.le)

/-- **Comparison with Serfling's constant in `(36)`** (`Section 4`): for every `d > 0`,
`2 < 2 / (1 - exp(-2 d²))`. -/
theorem serfling_factor_gt_two {d : ℝ} (hd : 0 < d) :
    2 < 2 / (1 - Real.exp (-2 * d ^ 2)) := by
  have hpos : 0 < Real.exp (-2 * d ^ 2) := Real.exp_pos _
  have hlt1 : Real.exp (-2 * d ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- As `d ↓ 0`, Serfling's prefactor `2 / (1 - exp(-2 d²))` diverges to `+∞` (`Section 4`). -/
theorem tendsto_serfling_factor_nhdsGT_zero :
    Tendsto (fun d : ℝ ↦ 2 / (1 - Real.exp (-2 * d ^ 2))) (𝓝[>] 0) atTop := by
  have hcont : Continuous fun d : ℝ ↦ 1 - Real.exp (-2 * d ^ 2) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hlim0 : Tendsto (fun d : ℝ ↦ 1 - Real.exp (-2 * d ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    have ht0 : Tendsto (fun d : ℝ ↦ 1 - Real.exp (-2 * d ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : (1 - Real.exp (-2 * (0 : ℝ) ^ 2)) = 0 := by simp
      have ht := hcont.tendsto (0 : ℝ)
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
      (eventually_nhdsWithin_of_forall fun d hd ↦ ?_)
    change 0 < 1 - Real.exp (-2 * d ^ 2)
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hlt1 : Real.exp (-2 * d ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hd_ne])
    linarith
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_inv_nhdsGT_zero.comp hlim0)

private lemma min_cdf_quantile_sub_pos {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {α : ℝ} (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {x : ℝ} (hx : 0 < x) :
    0 < min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x)) := by
  have hv_cont := continuousOn_univ.mp ((convexOn_checkLoss α).continuousOn isOpen_univ)
  have hM_eq : shiftCriterion Q (checkLoss α) =
      criterionFun Q (fun x u ↦ checkLoss α (u - x)) 0 := by
    ext t; rw [shiftCriterion_def, criterionFun_def]; simp only [zero_sub]
  have hM_cvx : ConvexOn ℝ univ (shiftCriterion Q (checkLoss α)) := by
    rw [hM_eq]
    exact convexOn_criterionFun Q (fun x u ↦ checkLoss α (u - x))
      (fun s ↦ hv_cont.measurable.comp (measurable_const.sub measurable_id))
      (fun x ↦ (convexOn_checkLoss α).comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ x))
      (hasIntegrableOneSidedDerivs_checkLoss Q α) 0
  have hd_pos := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hx
  rw [rightDeriv_shiftCriterion_checkLoss, rightDeriv_shiftCriterion_checkLoss] at hd_pos
  convert hd_pos using 2
  ring

/-- **Serfling's supremal quantile inequality `(36)` via union bound `(37)`** (Serfling 1980,
Corollary 2.3.2; Ferger `arXiv:2311.17623v1`): concrete instantiation of
countable subadditivity and geometric summation on `abs_empiricalQuantile_sub_tail_bound`
(`(35)`). -/
theorem sup_abs_empiricalQuantile_sub_serfling_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | ∃ k ≥ n,
      x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
        Measure ℝ)).quantile α - Q.quantile α|} ≤
      (2 / (1 - Real.exp (-2 *
        (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2))) *
        Real.exp (-2 * (n : ℝ) *
          (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2) := by
  let d : ℝ := min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))
  have hd : 0 < d := min_cdf_quantile_sub_pos huniq hx
  let E : ℕ → Set Ω := fun k ↦
    {ω | x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
      Measure ℝ)).quantile α - Q.quantile α|}
  have hunion : {ω | ∃ k ≥ n,
      x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
        Measure ℝ)).quantile α - Q.quantile α|} = ⋃ k ≥ n, E k := by
    ext ω
    simp only [E, mem_ofPred_eq, mem_iUnion, exists_prop]
  have hbound : ∀ k ≥ 1, P.real (E k) ≤ 2 * (Real.exp (-2 * d ^ 2)) ^ k := by
    intro k hk
    have hk_bound := abs_empiricalQuantile_sub_tail_bound hX hindep hlaw hα0 hα1 huniq hk hx
    have hexp : Real.exp (-2 * (k : ℝ) * d ^ 2) = (Real.exp (-2 * d ^ 2)) ^ k := by
      rw [← Real.exp_nat_mul]
      ring_nf
    dsimp only [E]
    rwa [← hexp]
  rw [hunion]
  exact serfling_union_bound_geometric_sum hd hbound hn

/-- **Strict prefactor comparison between Ferger's bound `(34)` and Serfling's bound `(36)`**
(`Section 4`): at `d = min {F(q_α + x) - α, α - F(q_α - x)} > 0`, Ferger's prefactor `2` is
strictly smaller than Serfling's prefactor `2 / (1 - exp(-2 d²))`. -/
theorem ferger_prefactor_lt_serfling_prefactor {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {α : ℝ} (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    {x : ℝ} (hx : 0 < x) :
    2 < 2 / (1 - Real.exp (-2 *
      (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2)) :=
  serfling_factor_gt_two (min_cdf_quantile_sub_pos huniq hx)

/-- **Strict tail-bound comparison between Ferger's bound `(34)` and Serfling's bound `(36)`**
(`Section 4`): for every `n : ℕ` and `x > 0`, Ferger's exponential upper bound in `(34)` is
strictly smaller than Serfling's union-bound upper bound in `(36)`. -/
theorem ferger_bound_lt_serfling_bound {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {α : ℝ} (huniq : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α})
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    2 * Real.exp (-2 * (n : ℝ) *
      (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2) <
      (2 / (1 - Real.exp (-2 *
        (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2))) *
        Real.exp (-2 * (n : ℝ) *
          (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2) :=
  mul_lt_mul_of_pos_right (ferger_prefactor_lt_serfling_prefactor huniq hx) (Real.exp_pos _)

end SupremalQuantileInequality

end Papers.arxiv_2311_17623
