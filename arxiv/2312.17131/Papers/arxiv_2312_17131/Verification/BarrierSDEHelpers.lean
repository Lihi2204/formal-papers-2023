module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.PoissonCompensator
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Papers.arxiv_2312_17131.Verification.PoissonMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Process.StochasticInterval

/-!
# Pathwise Poisson Regularity and L² Gronwall Estimates for the Periodic Barrier SDE

This module provides pathwise Poisson regularity lemmas and `L^2` Doob/Gronwall estimates used by
both the strong existence (`Verification/BarrierSDE.lean`) and pathwise uniqueness
(`Verification/BarrierSDEUniqueness.lean`) proofs for the periodic-classical barrier SDE of
Kelbert, Moreno-Franco, and Pogorelov (`arXiv:2312.17131v1`), under standard Lean axioms.

## Main declarations

* `brownianIntegrable_of_isStronglyPredictable_bdd`, `brownianIntegrable_of_mem_Icc`: uniform
  boundedness criteria for Brownian integrability.
* `IsGoodPoissonPath.integrableOn_Iic`, `IsGoodPoissonPath.surplusLeftLimit_eq_sub_Iio`,
  `IsGoodPoissonPath.integral_Iic_eq_sum_of_le`,
  `IsGoodPoissonPath.eventually_dividendProcess_nhdsGT`,
  `IsGoodPoissonPath.eventually_dividendProcess_nhdsLT`,
  `IsGoodPoissonPath.continuousWithinAt_Ioi_dividendProcess`,
  `IsGoodPoissonPath.tendsto_surplus_nhdsLT`,
  `IsGoodPoissonPath.continuousWithinAt_Iio_surplusLeftLimit`: pathwise regularity on good
  Poisson realizations.
* `ambientNullAugmentation_eq_self`: stability of `P`-complete filtrations.
* `barrierC`, `lintegral_sq_sSup_sde_diff_le`, `gronwall_step_le`: `L^2` stability and Gronwall
  iteration bounds for controlled jump-diffusion differences.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Subsection `\ref{S2.1}`
  (lines 298–320), supporting estimates for `\eqref{SDE3}`–`\eqref{opt1}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Every uniformly bounded strongly predictable process belongs to `BrownianIntegrable`. -/
theorem brownianIntegrable_of_isStronglyPredictable_bdd {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hH_bdd : ∀ t ω, |H t ω| ≤ K) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun T ↦ ?_⟩
  have : IsFiniteMeasure (Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (T : ℝ)))) := by
    rw [NNReal.comap_volume_restrict_Ioc T, isFiniteMeasure_restrict, ← nnvolume_def, nnvolume_Ioc]
    exact ENNReal.coe_ne_top
  exact MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hH_bdd p.1 p.2)

/-- Truncating a left-continuous path `f : ℝ≥0 → ℝ` to `{s | (s : WithTop ℝ≥0) ≤ b}` preserves
left-continuity at every `t : ℝ≥0`. -/
theorem continuousWithinAt_Iio_ite_le {f : ℝ≥0 → ℝ} {b : WithTop ℝ≥0} {t : ℝ≥0}
    (hf : ContinuousWithinAt f (Set.Iio t) t) :
    ContinuousWithinAt (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ b then f s else 0) (Set.Iio t) t := by
  by_cases hb : (t : WithTop ℝ≥0) ≤ b
  · exact hf.congr (fun _ hs ↦ ite_eq_left ((WithTop.coe_le_coe.mpr (Set.mem_Iio.mp hs).le).trans
      hb)) (ite_eq_left hb)
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le (not_le.mp hb) le_top).ne
    exact continuousWithinAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT (WithTop.coe_lt_coe.mp (not_le.mp hb))) fun s hs ↦
      ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.mpr hs.1))) (ite_eq_right hb)

/-- On any `IsGoodPoissonPath`, every function `f : ℝ≥0 → ℝ` is integrable on `Set.Iic t`
against `Nγ ω` without measurability or boundedness assumptions. -/
theorem IsGoodPoissonPath.integrableOn_Iic {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (h : IsGoodPoissonPath Nγ ω) (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn f (Set.Iic t) (Nγ ω) := by
  have hsum : Nγ ω = Measure.sum (fun k : ℕ ↦ Measure.dirac (arrivalTime Nγ (k + 1) ω)) := by
    rw [h.eq_renewalArrivalMeasure, renewalArrivalMeasure_def]; congr 1 with k
    rw [arrivalTime_succ, h.eq_renewalArrivalMeasure, occurrenceTime_renewalArrivalMeasure,
      ENNReal.toNNReal_coe]
  rw [← integrable_indicator_iff measurableSet_Iic, hsum]
  exact integrable_sum_measure (fun _ ↦ integrable_dirac (by norm_num))
    (summable_of_ne_finset_zero (s := Finset.range (⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1)) fun k hk ↦
      by rw [integral_dirac, norm_eq_zero, indicator_of_notMem (Set.notMem_Iic.mpr
        (h.lt_arrivalTime_succ t (by rwa [Finset.mem_range, not_lt] at hk)))])

/-- Pathwise decomposition `X_{t-} = X^c_t - \int_{[0, t)} \nu_s dN^\gamma_s` on any
`IsGoodPoissonPath`. -/
theorem IsGoodPoissonPath.surplusLeftLimit_eq_sub_Iio {Nγ : Ω → Measure ℝ≥0}
    {X ν : ℝ≥0 → Ω → ℝ} {Xc : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (hX : X t ω = Xc t - dividendProcess Nγ ν t ω) :
    surplusLeftLimit Nγ X ν t ω = Xc t - ∫ s in Set.Iio t, ν s ω ∂(Nγ ω) := by
  have hint := hgood.integrableOn_Iic (fun s ↦ ν s ω) t
  rw [surplusLeftLimit_def, hX, dividendProcess_def, ← Set.Iio_union_right, Measure.restrict_union
      (Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl)) (measurableSet_singleton t),
    integral_add_measure (hint.mono_set Set.Iio_subset_Iic_self)
      (hint.mono_set (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))),
    Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm]; ring

/-- Uniform-horizon finite-sum formula for `\int_{[0, t]} f(s) dN^\gamma(\omega)(s)` when
`t \le T`. -/
theorem IsGoodPoissonPath.integral_Iic_eq_sum_of_le {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (h : IsGoodPoissonPath Nγ ω) (f : ℝ≥0 → ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    (∫ s in Set.Iic t, f s ∂(Nγ ω)) =
      ∑ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 T)⌋₊ + 1),
        if arrivalTime Nγ (k + 1) ω ≤ t then f (arrivalTime Nγ (k + 1) ω) else 0 := by
  have := h.isLocallyFiniteMeasure; rw [h.integral_Iic_eq_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono
    (ENNReal.toReal_mono measure_Ioc_lt_top.ne (measure_mono (Set.Ioc_subset_Ioc_right htT))))))
    fun k _ hk ↦ ite_eq_right (not_le.mpr (h.lt_arrivalTime_succ t (by simpa using hk)))

/-- On any `IsGoodPoissonPath`, `dividendProcess Nγ ν · ω` is locally constant on a right
punctured neighborhood of every `t : ℝ≥0`. -/
theorem IsGoodPoissonPath.eventually_dividendProcess_nhdsGT {Nγ : Ω → Measure ℝ≥0}
    {ν : ℝ≥0 → Ω → ℝ} {ω : Ω} (hgood : IsGoodPoissonPath Nγ ω) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t, dividendProcess Nγ ν s ω = dividendProcess Nγ ν t ω := by
  have hfin : ∀ᶠ s in 𝓝[>] t, ∀ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 (t + 1))⌋₊ + 1),
      (arrivalTime Nγ (k + 1) ω ≤ s ↔ arrivalTime Nγ (k + 1) ω ≤ t) :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦ by
      by_cases hle : arrivalTime Nγ (k + 1) ω ≤ t
      · exact Filter.eventually_of_mem self_mem_nhdsWithin
          fun _ hs ↦ ⟨fun _ ↦ hle, fun _ ↦ hle.trans hs.le⟩
      · exact Filter.eventually_of_mem (Ioo_mem_nhdsGT (not_le.mp hle)) fun _ hs ↦
          ⟨fun hc ↦ absurd (hs.2.trans_le hc) (lt_irrefl _), fun hc ↦ absurd hc hle⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one t), hfin] with s hs hiff
  rw [dividendProcess_def, dividendProcess_def, hgood.integral_Iic_eq_sum_of_le _ hs.2.le,
    hgood.integral_Iic_eq_sum_of_le _ (le_add_of_nonneg_right zero_le_one)]
  exact Finset.sum_congr rfl fun k hk ↦ if_congr (hiff k hk) rfl rfl

/-- On any `IsGoodPoissonPath`, `dividendProcess Nγ ν · ω` is locally constant on a left
punctured neighborhood of every `t : ℝ≥0`, equal to `\int_{[0, t)} \nu_r dN^\gamma_r`. -/
theorem IsGoodPoissonPath.eventually_dividendProcess_nhdsLT {Nγ : Ω → Measure ℝ≥0}
    {ν : ℝ≥0 → Ω → ℝ} {ω : Ω} (hgood : IsGoodPoissonPath Nγ ω) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[<] t, dividendProcess Nγ ν s ω = ∫ r in Set.Iio t, ν r ω ∂(Nγ ω) := by
  have hfin : ∀ᶠ s in 𝓝[<] t, ∀ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1),
      (arrivalTime Nγ (k + 1) ω ≤ s ↔ arrivalTime Nγ (k + 1) ω < t) :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦ by
      by_cases hlt : arrivalTime Nγ (k + 1) ω < t
      · exact Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt)
          fun _ hs ↦ ⟨fun _ ↦ hlt, fun _ ↦ hs.1.le⟩
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hs : _ < t) ↦
          ⟨fun hc ↦ absurd (hc.trans_lt hs) hlt, fun hc ↦ absurd hc hlt⟩
  filter_upwards [self_mem_nhdsWithin, hfin] with s (hs : s < t) hiff
  rw [dividendProcess_def, hgood.integral_Iic_eq_sum_of_le _ hs.le, hgood.integral_Iio_eq_sum]
  exact Finset.sum_congr rfl fun k hk ↦ if_congr (hiff k hk) rfl rfl

/-- Right-continuity of `dividendProcess Nγ ν · ω` on any `IsGoodPoissonPath`. -/
theorem IsGoodPoissonPath.continuousWithinAt_Ioi_dividendProcess {Nγ : Ω → Measure ℝ≥0}
    {ν : ℝ≥0 → Ω → ℝ} {ω : Ω} (hgood : IsGoodPoissonPath Nγ ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ dividendProcess Nγ ν s ω) (Set.Ioi t) t :=
  tendsto_const_nhds.congr' ((hgood.eventually_dividendProcess_nhdsGT t).mono fun _ h ↦ h.symm)

/-- Left-limit convergence `X_s \to X_{t-}` as `s \uparrow t` (`t > 0`) on any
`IsGoodPoissonPath`. -/
theorem IsGoodPoissonPath.tendsto_surplus_nhdsLT {Nγ : Ω → Measure ℝ≥0}
    {X ν : ℝ≥0 → Ω → ℝ} {Xc : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (hXc : ContinuousWithinAt Xc (Set.Iio t) t)
    (hX : ∀ s ≤ t, X s ω = Xc s - dividendProcess Nγ ν s ω) :
    Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 (surplusLeftLimit Nγ X ν t ω)) := by
  rw [hgood.surplusLeftLimit_eq_sub_Iio (hX t le_rfl)]
  refine (hXc.tendsto.sub tendsto_const_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgood.eventually_dividendProcess_nhdsLT t]
    with s (hs : s < t) hdiv; rw [hX s hs.le, hdiv]

/-- Left-continuity of `surplusLeftLimit Nγ X ν · ω` on `[0, \infty)` on any
`IsGoodPoissonPath`. -/
theorem IsGoodPoissonPath.continuousWithinAt_Iio_surplusLeftLimit {Nγ : Ω → Measure ℝ≥0}
    {X ν : ℝ≥0 → Ω → ℝ} {Xc : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (hXc : ContinuousWithinAt Xc (Set.Iio t) t)
    (hX : ∀ s ≤ t, X s ω = Xc s - dividendProcess Nγ ν s ω) :
    ContinuousWithinAt (fun s ↦ surplusLeftLimit Nγ X ν s ω) (Set.Iio t) t := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with rfl | _
  · simp [ContinuousWithinAt]
  · rw [ContinuousWithinAt, hgood.surplusLeftLimit_eq_sub_Iio (hX t le_rfl)]
    let K : ℕ := ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1
    have hfin : ∀ᶠ s in 𝓝[<] t, ∀ k ∈ Finset.range K,
        (arrivalTime Nγ (k + 1) ω < s ↔ arrivalTime Nγ (k + 1) ω < t) :=
      (Filter.eventually_all_finset _).mpr fun k _ ↦ by
        by_cases hlt : arrivalTime Nγ (k + 1) ω < t
        · exact Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun _ hs ↦ ⟨fun _ ↦ hlt, fun _ ↦ hs.1⟩
        · exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hs : _ < t) ↦
            ⟨fun hc ↦ absurd (hc.trans hs) hlt, fun hc ↦ absurd hc hlt⟩
    refine (hXc.tendsto.sub tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hfin] with s (hs : s < t) hiff
    rw [hgood.surplusLeftLimit_eq_sub_Iio (hX s hs.le), hgood.integral_Iio_eq_sum,
      hgood.integral_Iio_eq_sum]
    have := hgood.isLocallyFiniteMeasure
    have hsub : Finset.range (⌊(Nγ ω).real (Set.Ioc 0 s)⌋₊ + 1) ⊆ Finset.range K :=
      Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (ENNReal.toReal_mono
        measure_Ioc_lt_top.ne (measure_mono (Set.Ioc_subset_Ioc_right hs.le)))))
    rw [Finset.sum_subset hsub fun k _ hk ↦ ite_eq_right (not_lt.mpr
      (hgood.lt_arrivalTime_succ s (by simpa using hk)).le)]
    exact congrArg (Xc s - ·) (Finset.sum_congr rfl fun k hk ↦ if_congr (hiff k hk).symm rfl rfl)

/-- On a `P`-complete filtration (`ℋ 0` contains all ambient `P`-null sets), ambient null
augmentation leaves the filtration unchanged. -/
theorem ambientNullAugmentation_eq_self {ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A) :
    ℋ.ambientNullAugmentation P = ℋ :=
  ℋ.ambientNullAugmentation_eq_self P fun _ A hAm hA0 ↦ ℋ.mono bot_le A (hComplete A hAm hA0)

private lemma sq_add_add_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Norm bound `|u| \le 1` for values in `[0, 1]`. -/
theorem abs_le_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : |u| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hu.1], hu.2⟩

/-- Uniform bound on the controlled drift coefficient `|\eta - (1 - u)\mu| \le |\eta| + |\mu|`
when `u \in [0, 1]`. -/
theorem abs_drift_le {η μ u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |η - (1 - u) * μ| ≤ |η| + |μ| :=
  (abs_sub _ _).trans (add_le_add le_rfl (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg μ)
      (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)))

/-- Nonexpansiveness of the barrier dividend map `x \mapsto \max(x - b_\gamma, 0)`. -/
theorem abs_max_sub_max_le (a b bγ : ℝ) : |max (a - bγ) 0 - max (b - bγ) 0| ≤ |a - b| := by
  rw [abs_le]; rcases le_total (a - bγ) 0 with ha | ha <;>
    rcases le_total (b - bγ) 0 with hb | hb <;> simp only [max_eq_right, max_eq_left, ha, hb] <;>
    constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]

/-- Every strongly predictable `[0, 1]`-valued process is Brownian integrable. -/
theorem brownianIntegrable_of_mem_Icc {ℋ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    [IsProbabilityMeasure P] {u : ℝ≥0 → Ω → ℝ} (hu_pred : IsStronglyPredictable ℋ u)
    (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1) : BrownianIntegrable ℋ P u :=
  brownianIntegrable_of_isStronglyPredictable_bdd hu_pred fun _ _ ↦
    abs_le_one_of_mem_Icc (hu_mem _ _)

/-- `L^2` Doob maximal bound for the It\^o integral in `ℝ≥0∞`. -/
theorem lintegral_sq_sSup_abs_itoIntegral_le {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℋ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℋ P H)
    (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ 2) ∂P ≤
      ENNReal.ofReal 4 * ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have htm : timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
    rw [timeMeasure_def, ← nnvolume_def]
  have : IsFiniteMeasure (timeMeasure T) := htm ▸ isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hH_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure T).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def] using
      (hH.memLp T).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal (hW.memLp_sSup_abs_itoIntegral hc hH T).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _), ← htm, ← lintegral_prod_symm _
      hH_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hH_sq (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hW.integral_sq_sSup_abs_itoIntegral_le hc hH T)

private lemma lintegral_sq_integral_Ioc_abs_le {ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℋ H) {K : ℝ} (hH_bdd : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2) ∂P ≤
      ENNReal.ofReal (T : ℝ) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume ∂P := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    rw [← lintegral_const_mul' (ENNReal.ofReal (T : ℝ)) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    let μ := nnvolume.restrict (Set.Ioc 0 T)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦ H s ω) :=
      (hH_pred.mono ℋ.predictable_le_prod).comp_measurable (measurable_id.prodMk measurable_const)
    have h1 : Integrable (fun s ↦ |H s ω|) μ := Integrable.of_bound
      (continuous_abs.comp_stronglyMeasurable hsm).aestronglyMeasurable K
      (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hH_bdd s ω)
    have h2 : Integrable (fun s ↦ (H s ω) ^ 2) μ := Integrable.of_bound
      (hsm.pow 2).aestronglyMeasurable (K ^ 2) (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd s ω) 2)
    let I₁ : ℝ := ∫ s, |H s ω| ∂μ
    have hnn : 0 ≤ ∫ s, ((I₁ ^ 2 - 2 * (T : ℝ) * I₁ * |H s ω|) + (T : ℝ) ^ 2 * (H s ω) ^ 2) ∂μ :=
      integral_nonneg fun s ↦
        (sq_nonneg (I₁ - (T : ℝ) * |H s ω|)).trans_eq (by rw [← sq_abs (H s ω)]; ring)
    rw [integral_add (f := fun s ↦ I₁ ^ 2 - 2 * (T : ℝ) * I₁ * |H s ω|)
        (g := fun s ↦ (T : ℝ) ^ 2 * (H s ω) ^ 2)
        ((integrable_const _).sub (h1.const_mul _)) (h2.const_mul _),
      integral_sub (f := fun _ ↦ I₁ ^ 2) (g := fun s ↦ 2 * (T : ℝ) * I₁ * |H s ω|)
        (integrable_const _) (h1.const_mul _),
      integral_const, smul_eq_mul,
      show μ.real Set.univ = (T : ℝ) by simp [μ, Measure.real_def, nnvolume_Ioc],
      integral_const_mul, integral_const_mul] at hnn
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul hT_pos.le]
    exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) hT_pos))

private lemma lintegral_Ioc_nnvolume_pow_div_factorial {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (t : ℝ≥0) :
    ENNReal.ofReal C * ∫⁻ r in Set.Ioc (0 : ℝ≥0) t,
        ENNReal.ofReal (((C * (r : ℝ)) ^ k) / (k.factorial : ℝ)) ∂nnvolume =
      ENNReal.ofReal (((C * (t : ℝ)) ^ (k + 1)) / ((k + 1).factorial : ℝ)) := by
  have htm : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
    rw [timeMeasure_def, ← nnvolume_def]
  have hmap : ∫⁻ r in Set.Ioc (0 : ℝ≥0) t,
      ENNReal.ofReal (((C * (r : ℝ)) ^ k) / (k.factorial : ℝ)) ∂nnvolume =
      ∫⁻ x in Set.Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (((C * x) ^ k) / (k.factorial : ℝ)) := by
    rw [← htm, ← map_coe_timeMeasure t,
      lintegral_map (by fun_prop) NNReal.continuous_coe.measurable]
  rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous _).integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ div_nonneg (pow_nonneg
        (mul_nonneg hC hx.1.le) k) (Nat.cast_nonneg _)), ← ENNReal.ofReal_mul hC]; congr 1
  rw [← intervalIntegral.integral_of_le t.coe_nonneg, show (fun x : ℝ ↦ ((C * x) ^ k) /
      (k.factorial : ℝ)) = fun x ↦ (C ^ k / (k.factorial : ℝ)) * x ^ k by ext x; rw [mul_pow]; ring,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ']
  field_simp; ring

private lemma sSup_Icc_eq_ratApprox {f : ℝ≥0 → ℝ}
    (hf_lc : ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Iio t) t) (s : ℝ≥0)
    (hbdd : BddAbove ((fun r ↦ |f r|) '' Set.Icc 0 s)) :
    ENNReal.ofReal (sSup ((fun r ↦ |f r|) '' Set.Icc 0 s)) =
      max (ENNReal.ofReal |f 0|) (⨆ q : {q : ℚ // (0 : ℝ) < (q : ℝ)},
        if (⟨(q.1 : ℝ), q.2.le⟩ : ℝ≥0) < s then ENNReal.ofReal |f ⟨(q.1 : ℝ), q.2.le⟩| else 0) := by
  let Q₀ := {q : ℚ // (0 : ℝ) < (q : ℝ)}; let toNN : Q₀ → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), q.2.le⟩
  let approx : ℝ≥0∞ := max (ENNReal.ofReal |f 0|)
    (⨆ q : Q₀, if toNN q < s then ENNReal.ofReal |f (toNN q)| else 0)
  rcases eq_or_ne s 0 with rfl | _
  · have : Nonempty Q₀ := ⟨⟨1, by simp⟩⟩
    rw [show (fun r ↦ |f r|) '' Set.Icc 0 (0 : ℝ≥0) = {|f 0|} by ext; simp, csSup_singleton]
    refine (max_eq_left (iSup_le fun q ↦ ?_)).symm; split_ifs with hlt
    exacts [absurd (show (q.1 : ℝ) < 0 from hlt) (not_lt.mpr q.2.le), zero_le]
  · have ⟨M, hM⟩ := hbdd
    have hB_eq : ENNReal.ofReal approx.toReal = approx := ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (max_le (ENNReal.ofReal_le_ofReal
        (hM ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)) (iSup_le fun q ↦ by
        split_ifs with hq
        exacts [ENNReal.ofReal_le_ofReal (hM ⟨toNN q, ⟨bot_le, hq.le⟩, rfl⟩), zero_le])))
    have hB_q (q : Q₀) (hq : toNN q < s) : |f (toNN q)| ≤ approx.toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hB_eq]
      have hsup :=
        le_iSup (fun q' : Q₀ ↦ if toNN q' < s then ENNReal.ofReal |f (toNN q')| else 0) q
      rw [ite_eq_left hq] at hsup; exact hsup.trans (le_max_right _ _)
    refine le_antisymm ?_ (max_le (ENNReal.ofReal_le_ofReal (le_csSup hbdd
        ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)) (iSup_le fun q ↦ by
      split_ifs with hq
      exacts [ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨toNN q, ⟨bot_le, hq.le⟩, rfl⟩), zero_le]))
    change ENNReal.ofReal (sSup ((fun r ↦ |f r|) '' Set.Icc 0 s)) ≤ approx
    rw [← hB_eq]; refine ENNReal.ofReal_le_ofReal (csSup_le ⟨|f 0|, 0, ⟨le_rfl, bot_le⟩, rfl⟩ ?_)
    rintro _ ⟨r, hr, rfl⟩; rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hB_eq]; exact le_max_left _ _
    · have hq_ex (k : ℕ) :
          ∃ q : Q₀, (r : ℝ) - 1 / ((k : ℝ) + 1) < (q.1 : ℝ) ∧ toNN q < r := by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (NNReal.coe_pos.mpr hr_pos)
          (sub_lt_self (r : ℝ) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
        exact ⟨⟨q, (le_max_left _ _).trans_lt hq1⟩,
          (le_max_right _ _).trans_lt hq1, NNReal.coe_lt_coe.mp hq2⟩
      choose qseq hq_lo hq_lt using hq_ex
      have htend : Tendsto (fun k : ℕ ↦ toNN (qseq k)) atTop (𝓝[<] r) :=
        tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          tendsto_const_nhds (fun k ↦ (hq_lo k).le)
          (fun k ↦ (NNReal.coe_lt_coe.mpr (hq_lt k)).le)), .of_forall hq_lt⟩
      exact le_of_tendsto ((continuous_abs.continuousAt.comp_continuousWithinAt
        (hf_lc r)).tendsto.comp htend) (.of_forall fun k ↦ hB_q (qseq k) ((hq_lt k).trans_le hr.2))

/-- Almost-everywhere measurability of the squared running supremum of a left-continuous adapted
process via countable rational approximation. -/
theorem aemeasurable_ofReal_sq_sSup_Icc {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {f : ℝ≥0 → Ω → ℝ} (hf_ad : Adapted ℱ f)
    (hf_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ f s ω) (Set.Iio t) t)
    (T : ℝ≥0) (hf_bdd : ∀ᵐ ω ∂P, BddAbove ((fun t ↦ |f t ω|) '' Set.Icc 0 T)) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal ((sSup ((fun t ↦ |f t ω|) '' Set.Icc 0 T)) ^ 2)) P := by
  have hm : Measurable (fun ω ↦ max (ENNReal.ofReal |f 0 ω|) (⨆ q : {q : ℚ // (0 : ℝ) < (q : ℝ)},
      if (⟨(q.1 : ℝ), q.2.le⟩ : ℝ≥0) < T then ENNReal.ofReal |f ⟨(q.1 : ℝ), q.2.le⟩ ω| else 0)) :=
    (((hf_ad 0).mono (ℱ.le 0) le_rfl).norm.ennreal_ofReal).max (Measurable.iSup fun _ ↦ by
      split_ifs; exacts [((hf_ad _).mono (ℱ.le _) le_rfl).norm.ennreal_ofReal, measurable_const])
  refine (hm.pow_const 2).aemeasurable.congr ?_; filter_upwards [hf_lc, hf_bdd] with ω hlc hbdd
  have hnn : 0 ≤ sSup ((fun t ↦ |f t ω|) '' Set.Icc 0 T) :=
    Real.sSup_nonneg (Set.forall_mem_image.mpr fun _ _ ↦ abs_nonneg _)
  rw [← sSup_Icc_eq_ratApprox hlc T hbdd, sq, ← ENNReal.ofReal_mul hnn, ← sq]

/-- Pathwise boundedness on `[0, T]` of `t \mapsto X^c_t - \int_{[0, t)} \nu_s dN^\gamma_s` on
any good Poisson path when `X^c` is continuous. -/
theorem bddAbove_abs_of_continuous_sub_Iio {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) {Xc : ℝ≥0 → ℝ} (hXc : Continuous Xc)
    (ν : ℝ≥0 → ℝ) (T : ℝ≥0) :
    BddAbove ((fun t ↦ |Xc t - ∫ r in Set.Iio t, ν r ∂(Nγ ω)|) '' Set.Icc 0 T) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image hXc.abs).bddAbove
  refine ⟨max M₀ 0 + ∑ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 T)⌋₊ + 1),
    |ν (arrivalTime Nγ (k + 1) ω)|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; have := hgood.isLocallyFiniteMeasure
  refine (abs_sub _ _).trans (add_le_add ((hM₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)) ?_)
  rw [hgood.integral_Iio_eq_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (ENNReal.toReal_mono measure_Ioc_lt_top.ne
      (measure_mono (Set.Ioc_subset_Ioc_right ht.2)))))) fun _ _ _ ↦ abs_nonneg _).trans
    (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp))

/-- Boundedness of `|f - g|` on `[0, T]` from individual bounds on `|f|` and `|g|`. -/
theorem bddAbove_abs_sub {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BddAbove ((fun t ↦ |f t|) '' Set.Icc 0 T))
    (hg : BddAbove ((fun t ↦ |g t|) '' Set.Icc 0 T)) :
    BddAbove ((fun t ↦ |f t - g t|) '' Set.Icc 0 T) :=
  let ⟨M1, hM1⟩ := hf; let ⟨M2, hM2⟩ := hg
  ⟨M1 + M2, fun _ ⟨r, hr, h⟩ ↦ h ▸ (abs_sub _ _).trans (add_le_add (hM1 ⟨r, hr, rfl⟩)
    (hM2 ⟨r, hr, rfl⟩))⟩

/-- Three-term `L^2` supremum inequality from `|Z_r| \le D + B + J`. -/
theorem lintegral_sq_sSup_three_le {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {D B J : Ω → ℝ}
    {t : ℝ≥0} (hD_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (D ω ^ 2)) P)
    (hB_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (B ω ^ 2)) P)
    (hZ_bdd : ∀ᵐ ω ∂P, BddAbove ((fun r ↦ |Z r ω|) '' Set.Icc 0 t))
    (hle : ∀ᵐ ω ∂P, ∀ r ∈ Set.Icc 0 t, |Z r ω| ≤ D ω + B ω + J ω) {a b c : ℝ≥0∞}
    (hD : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂P ≤ a) (hB : ∫⁻ ω, ENNReal.ofReal (B ω ^ 2) ∂P ≤ b)
    (hJ : ∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ∂P ≤ c) :
    ∫⁻ ω, ENNReal.ofReal ((sSup ((fun r ↦ |Z r ω|) '' Set.Icc 0 t)) ^ 2) ∂P ≤
      ENNReal.ofReal 3 * (a + b + c) := by
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((sSup ((fun r ↦ |Z r ω|) '' Set.Icc 0 t)) ^ 2) ≤
      ENNReal.ofReal 3 * (ENNReal.ofReal (D ω ^ 2) + ENNReal.ofReal (B ω ^ 2) +
        ENNReal.ofReal (J ω ^ 2)) := by
    filter_upwards [hle, hZ_bdd] with ω hω hbdd
    have hsup := pow_le_pow_left₀ (le_csSup_of_le hbdd ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩ (abs_nonneg _))
      (csSup_le ⟨|Z 0 ω|, 0, ⟨le_rfl, bot_le⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hω r hr)) 2
    refine (ENNReal.ofReal_le_ofReal (hsup.trans (sq_add_add_le (D ω) (B ω) (J ω)))).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)) zero_le
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (D ω ^ 2) + ENNReal.ofReal (B ω ^ 2))
      (hD_aem.add hB_aem),
    lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (D ω ^ 2)) hD_aem]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hD hB) hJ) zero_le

/-- Gronwall `L^2` contraction constant `C_T` on `[0, T]` for the periodic barrier SDE. -/
def barrierC (γ : ℝ≥0) (μ σ : ℝ) (Ku T : ℝ≥0) : ℝ :=
  3 * (μ ^ 2 * (T : ℝ) * (Ku : ℝ) ^ 2 + 4 * σ ^ 2 * (Ku : ℝ) ^ 2 +
    2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)))

/-- Definitional unfolding lemma for `barrierC`. -/
theorem barrierC_def (γ : ℝ≥0) (μ σ : ℝ) (Ku T : ℝ≥0) :
    barrierC γ μ σ Ku T = 3 * (μ ^ 2 * (T : ℝ) * (Ku : ℝ) ^ 2 + 4 * σ ^ 2 * (Ku : ℝ) ^ 2 +
      2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ))) := by rfl

/-- Nonnegativity of `barrierC`. -/
theorem barrierC_nonneg (γ : ℝ≥0) (μ σ : ℝ) (Ku T : ℝ≥0) : 0 ≤ barrierC γ μ σ Ku T := by
  rw [barrierC_def]; positivity

/-- `L^2` running-supremum estimate for jump-diffusion SDE differences controlled by `|E_s|`. -/
theorem lintegral_sq_sSup_sde_diff_le {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω} (hγ : 0 < γ)
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {μ σ : ℝ} {Ku T : ℝ≥0}
    {Δu Δν Z E : ℝ≥0 → Ω → ℝ} (hΔu_pred : IsStronglyPredictable ℋ Δu)
    (hΔu_bdd : ∀ t ω, |Δu t ω| ≤ 2) (hΔν_ad : Adapted (ℋ.ambientNullAugmentation P) Δν)
    (hΔν_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ Δν s ω) (Set.Iio t) t)
    (hZ_le : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, |Z t ω| ≤
      |μ| * (∫ s in Set.Ioc 0 t, |Δu s ω| ∂nnvolume) +
      |σ| * |hSetup.isFilteredBrownian.itoIntegral Δu t ω| + ∫ s in Set.Iic t, |Δν s ω| ∂(Nγ ω))
    (hΔu_lip : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |Δu s ω| ≤ (Ku : ℝ) * |E s ω|)
    (hΔν_lip : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |Δν s ω| ≤ |E s ω|)
    (hZ_bdd : ∀ᵐ ω ∂P, BddAbove ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) {t : ℝ≥0} (htT : t ≤ T) :
    ∫⁻ ω, ENNReal.ofReal ((sSup ((fun r ↦ |Z r ω|) '' Set.Icc 0 t)) ^ 2) ∂P ≤
      ENNReal.ofReal (barrierC γ μ σ Ku T) *
        ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((E s ω) ^ 2) ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let hW := hSetup.isFilteredBrownian
  have hΔu_bi := brownianIntegrable_of_isStronglyPredictable_bdd (P := P) hΔu_pred hΔu_bdd
  let D : Ω → ℝ := fun ω ↦ |μ| * ∫ s in Set.Ioc 0 t, |Δu s ω| ∂nnvolume
  let B : Ω → ℝ := fun ω ↦ |σ| * sSup ((fun r ↦ |hW.itoIntegral Δu r ω|) '' Set.Icc 0 t)
  let J : Ω → ℝ := fun ω ↦ ∫ s in Set.Iic t, |Δν s ω| ∂(Nγ ω)
  let IE := ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((E s ω) ^ 2) ∂nnvolume) ∂P
  have hΔu_abs : IsStronglyPredictable ℋ (fun s ω ↦ |Δu s ω|) :=
    continuous_abs.comp_stronglyMeasurable hΔu_pred
  have hD_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (D ω ^ 2)) P :=
    ((((isStronglyPredictable_integral_Ioc hΔu_abs).isStronglyProgressive.stronglyAdapted.adapted
      t).mono (ℋ.le t) le_rfl).const_mul |μ| |>.pow_const 2).ennreal_ofReal.aemeasurable
  have hB_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (B ω ^ 2)) P :=
    ((((hW.memLp_sSup_abs_itoIntegral hSetup.ae_continuous_W hΔu_bi t).const_mul
      |σ|).aestronglyMeasurable.pow 2).aemeasurable).ennreal_ofReal
  have hle : ∀ᵐ ω ∂P, ∀ r ∈ Set.Icc 0 t, |Z r ω| ≤ D ω + B ω + J ω := by
    filter_upwards [hZ_le, hW.ae_continuous_itoIntegral hSetup.ae_continuous_W hΔu_bi,
      hSetup.ae_isGoodPoissonPath hγ] with ω hle_ω hc_ito hgood r hr
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hΔu_int : IntegrableOn (fun s ↦ |Δu s ω|) (Set.Ioc 0 t) nnvolume := Integrable.of_bound
      ((hΔu_abs.mono ℋ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 2
      (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hΔu_bdd s ω)
    exact (hle_ω r ⟨hr.1, hr.2.trans htT⟩).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hΔu_int (.of_forall fun _ ↦ abs_nonneg _) (ae_of_all _ fun s hs ↦
        ⟨hs.1, hs.2.trans hr.2⟩)) (abs_nonneg μ)) (mul_le_mul_of_nonneg_left
      (le_csSup (isCompact_Icc.image hc_ito.abs).bddAbove ⟨r, hr, rfl⟩) (abs_nonneg σ)))
      (setIntegral_mono_set (hgood.integrableOn_Iic (fun s ↦ |Δν s ω|) t)
        (.of_forall fun _ ↦ abs_nonneg _) (ae_of_all _ fun _ (hs : _ ≤ r) ↦ hs.trans hr.2)))
  have hE_int (H : ℝ≥0 → Ω → ℝ) (C : ℝ) (hlip : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |H s ω| ≤ C * |E s ω|) :
      ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume) ∂P ≤
        ENNReal.ofReal (C ^ 2) * IE := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (C ^ 2)) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hlip.mono fun ω hω ↦ ?_)
    rw [← lintegral_const_mul' (ENNReal.ofReal (C ^ 2)) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦ ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg C), ← sq_abs (H s ω), ← sq_abs (E s ω), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hω s ⟨hs.1, hs.2.trans htT⟩) 2)
  have hmul_sq (c : ℝ) (f : Ω → ℝ) : ∫⁻ ω, ENNReal.ofReal ((|c| * f ω) ^ 2) ∂P =
      ENNReal.ofReal (c ^ 2) * ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P := by
    simp_rw [mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg c)]
    exact lintegral_const_mul' (ENNReal.ofReal (c ^ 2)) _ ENNReal.ofReal_ne_top
  have h1 : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂P ≤ ENNReal.ofReal (μ ^ 2 * (T : ℝ) * (Ku : ℝ) ^ 2) *
      IE := (hmul_sq μ _).trans_le <| (mul_le_mul_of_nonneg_left ((lintegral_sq_integral_Ioc_abs_le
      hΔu_pred hΔu_bdd t).trans (mul_le_mul_of_nonneg_left (hE_int Δu Ku hΔu_lip) zero_le))
      zero_le).trans <| by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg μ), ← ENNReal.ofReal_mul
      (mul_nonneg (sq_nonneg μ) t.coe_nonneg)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by
      nlinarith [NNReal.coe_le_coe.mpr htT, mul_nonneg (sq_nonneg μ) (sq_nonneg (Ku : ℝ))])) zero_le
  have h2 : ∫⁻ ω, ENNReal.ofReal (B ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * σ ^ 2 * (Ku : ℝ) ^ 2) * IE :=
    (hmul_sq σ _).trans_le <| (mul_le_mul_of_nonneg_left ((lintegral_sq_sSup_abs_itoIntegral_le hW
      hSetup.ae_continuous_W hΔu_bi t).trans (mul_le_mul_of_nonneg_left (hE_int Δu Ku hΔu_lip)
      zero_le)) zero_le).trans_eq <| by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg σ),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg σ) (by norm_num))]; congr 2; ring
  have h3 : ∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ∂P ≤
      ENNReal.ofReal (2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ))) * IE :=
    (lintegral_sq_poisson_Iic_abs_le hγ hSetup hΔν_ad hΔν_lc t).trans ((mul_le_mul_of_nonneg_left
      (hE_int Δν 1 (hΔν_lip.mono fun ω h s hs ↦ by simpa using h s hs)) zero_le).trans <| by
      rw [one_pow, ENNReal.ofReal_one, one_mul]; exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by nlinarith [NNReal.coe_le_coe.mpr htT, sq_nonneg (γ : ℝ)]))
        zero_le)
  refine (lintegral_sq_sSup_three_le hD_aem hB_aem (hZ_bdd.mono fun _ h ↦
    h.mono (Set.image_mono (Set.Icc_subset_Icc_right htT))) hle h1 h2 h3).trans_eq ?_
  rw [barrierC_def, ← add_mul, ← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]

/-- Inductive `L^2` Gronwall step over `[0, T]`. -/
theorem gronwall_step_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℝ≥0 → Ω → ℝ} (hE_pred : IsStronglyPredictable ℱ E) {T : ℝ≥0}
    (hE_bdd : ∀ᵐ ω ∂P, BddAbove ((fun r ↦ |E r ω|) '' Set.Icc 0 T))
    {A_T C_T : ℝ} (hA : 0 ≤ A_T) (hC : 0 ≤ C_T) (n : ℕ)
    (ih : ∀ {t : ℝ≥0}, t ≤ T → ∫⁻ ω, ENNReal.ofReal ((sSup ((fun r ↦ |E r ω|) '' Set.Icc 0 t)) ^ 2)
      ∂P ≤ ENNReal.ofReal (A_T * (C_T * (t : ℝ)) ^ n / (n.factorial : ℝ)))
    {t : ℝ≥0} (htT : t ≤ T) :
    ENNReal.ofReal C_T * ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((E s ω) ^ 2) ∂nnvolume) ∂P ≤
      ENNReal.ofReal (A_T * (C_T * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  rw [lintegral_lintegral_swap (((((hE_pred.mono ℱ.predictable_le_prod).comp_measurable
    measurable_swap).measurable.pow_const 2).ennreal_ofReal).aemeasurable)]
  have hinner : ∫⁻ s in Set.Ioc 0 t, (∫⁻ ω, ENNReal.ofReal ((E s ω) ^ 2) ∂P) ∂nnvolume ≤
      ENNReal.ofReal A_T *
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((C_T * (s : ℝ)) ^ n / (n.factorial : ℝ))
          ∂nnvolume := by
    rw [← lintegral_const_mul' (ENNReal.ofReal A_T) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs ↦ ?_)
    exact (lintegral_mono_ae (hE_bdd.mono fun ω hbdd ↦ ENNReal.ofReal_le_ofReal <| by
      rw [← sq_abs (E s ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_csSup (hbdd.mono (Set.image_mono
        (Set.Icc_subset_Icc_right (hs.2.trans htT)))) ⟨s, ⟨bot_le, le_rfl⟩, rfl⟩) 2)).trans
      ((ih (hs.2.trans htT)).trans_eq (by rw [mul_div_assoc, ENNReal.ofReal_mul hA]))
  refine (mul_le_mul_of_nonneg_left hinner zero_le).trans_eq ?_
  rw [mul_left_comm, lintegral_Ioc_nnvolume_pow_div_factorial hC n t, ← ENNReal.ofReal_mul hA,
    mul_div_assoc']

/-- Left-limit sequence `t (1 - 1 / (k + 2)) \to t` from strictly below for `t > 0`. -/
theorem tendsto_mul_one_sub_nhdsLT (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ t * (1 - 1 / ((k : ℝ≥0) + 2))) atTop (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ mul_lt_of_lt_one_right ht
    (tsub_lt_self zero_lt_one (by positivity : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 2)))⟩
  rw [← NNReal.tendsto_coe]
  have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr
      fun k ↦ by push_cast; ring
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)).congr fun k ↦ by
      rw [NNReal.coe_mul, NNReal.coe_sub (div_le_one_of_le₀
        (le_add_of_nonneg_of_le zero_le (by norm_num)) (by positivity))]; push_cast; ring

/-- Pathwise Lebesgue integrability of the controlled drift on `(0, T]` for `[0, 1]`-valued
strongly predictable retention controls. -/
theorem integrableOn_drift {ℋ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (η μ : ℝ) (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ η - (1 - u s ω) * μ) (Set.Ioc 0 T) nnvolume := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact Integrable.of_bound (stronglyMeasurable_const.sub ((stronglyMeasurable_const.sub
    ((hu_pred.mono ℋ.predictable_le_prod).comp_measurable (measurable_id.prodMk
      measurable_const))).mul_const μ)).aestronglyMeasurable (|η| + |μ|)
    (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact abs_drift_le (hu_mem s ω))

/-- Pathwise triangle-inequality estimate for differences of controlled jump-diffusion surpluses
on any good Poisson path. -/
theorem abs_sde_diff_le {Nγ : Ω → Measure ℝ≥0} {ω : Ω} (hgood : IsGoodPoissonPath Nγ ω)
    {x η μ σ : ℝ} {u₁ u₂ ν₁ ν₂ : ℝ≥0 → ℝ} {I₁ I₂ I_Δ : ℝ} (hI : I_Δ = I₁ - I₂)
    {r : ℝ≥0} (hint1 : IntegrableOn (fun s ↦ η - (1 - u₁ s) * μ) (Set.Ioc 0 r) nnvolume)
    (hint2 : IntegrableOn (fun s ↦ η - (1 - u₂ s) * μ) (Set.Ioc 0 r) nnvolume) :
    |(x + (∫ s in Set.Ioc 0 r, (η - (1 - u₁ s) * μ) ∂nnvolume) + σ * I₁ -
        ∫ s in Set.Iio r, ν₁ s ∂(Nγ ω)) -
      (x + (∫ s in Set.Ioc 0 r, (η - (1 - u₂ s) * μ) ∂nnvolume) + σ * I₂ -
        ∫ s in Set.Iio r, ν₂ s ∂(Nγ ω))| ≤
      |μ| * (∫ s in Set.Ioc 0 r, |u₁ s - u₂ s| ∂nnvolume) + |σ| * |I_Δ| +
        ∫ s in Set.Iic r, |ν₁ s - ν₂ s| ∂(Nγ ω) := by
  let D₁ := ∫ s in Set.Ioc 0 r, (η - (1 - u₁ s) * μ) ∂nnvolume
  let D₂ := ∫ s in Set.Ioc 0 r, (η - (1 - u₂ s) * μ) ∂nnvolume
  let J₁ := ∫ s in Set.Iio r, ν₁ s ∂(Nγ ω); let J₂ := ∫ s in Set.Iio r, ν₂ s ∂(Nγ ω)
  have hdrift : |D₁ - D₂| ≤ |μ| * ∫ s in Set.Ioc 0 r, |u₁ s - u₂ s| ∂nnvolume := by
    rw [show D₁ - D₂ = μ * ∫ s in Set.Ioc 0 r, (u₁ s - u₂ s) ∂nnvolume by
      rw [← integral_sub hint1 hint2, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring, abs_mul]
    have hnorm : |∫ s in Set.Ioc 0 r, (u₁ s - u₂ s) ∂nnvolume| ≤
        ∫ s in Set.Ioc 0 r, |u₁ s - u₂ s| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ u₁ s - u₂ s)
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg μ)
  have hJ : |J₁ - J₂| ≤ ∫ s in Set.Iic r, |ν₁ s - ν₂ s| ∂(Nγ ω) := by
    have hJ1 := hgood.integrableOn_Iic ν₁ r; have hJ2 := hgood.integrableOn_Iic ν₂ r
    rw [show J₁ - J₂ = ∫ s in Set.Iio r, (ν₁ s - ν₂ s) ∂(Nγ ω) from (integral_sub
      (hJ1.mono_set Set.Iio_subset_Iic_self) (hJ2.mono_set Set.Iio_subset_Iic_self)).symm]
    have hnorm : |∫ s in Set.Iio r, (ν₁ s - ν₂ s) ∂(Nγ ω)| ≤
        ∫ s in Set.Iio r, |ν₁ s - ν₂ s| ∂(Nγ ω) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ ν₁ s - ν₂ s)
    exact hnorm.trans (setIntegral_mono_set (hJ1.sub hJ2).norm (.of_forall fun _ ↦ abs_nonneg _)
      Set.Iio_subset_Iic_self.eventuallySubset)
  change |(x + D₁ + σ * I₁ - J₁) - (x + D₂ + σ * I₂ - J₂)| ≤ _
  rw [show (x + D₁ + σ * I₁ - J₁) - (x + D₂ + σ * I₂ - J₂) = ((D₁ - D₂) + σ * I_Δ) - (J₁ - J₂) by
      rw [hI]; ring, ← abs_mul σ I_Δ]
  linarith [abs_sub (D₁ - D₂ + σ * I_Δ) (J₁ - J₂), abs_add_le (D₁ - D₂) (σ * I_Δ)]

/-- Pathwise continuity of the continuous drift-plus-Brownian part of the surplus. -/
theorem continuous_Xc {ℋ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (x η μ σ : ℝ) {I : ℝ≥0 → ℝ} (hI : Continuous I) (ω : Ω) :
    Continuous fun s ↦ x + (∫ r in Set.Ioc 0 s, (η - (1 - u r ω) * μ) ∂nnvolume) + σ * I s :=
  (continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun S ↦
    integrableOn_drift hu_pred hu_mem η μ ω S)).add (continuous_const.mul hI)

/-- Adaptedness of the continuous drift-plus-Brownian part of the surplus under filtration
enlargement `ℋ ≤ ℋ'`. -/
theorem adapted_Xc {ℋ ℋ' : Filtration ℝ≥0 mΩ} (hle : ℋ ≤ ℋ') {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℋ u) (x η μ σ : ℝ) {I : ℝ≥0 → Ω → ℝ} (hI : Adapted ℋ I) :
    Adapted ℋ' fun t ω ↦
      x + (∫ s in Set.Ioc 0 t, (η - (1 - u s ω) * μ) ∂nnvolume) + σ * I t ω := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℋ.predictable
  have hsp : IsStronglyPredictable ℋ fun s ω ↦ η - (1 - u s ω) * μ :=
    stronglyMeasurable_const.sub ((stronglyMeasurable_const.sub hu).mul_const μ)
  exact fun t ↦ ((measurable_const.add ((isStronglyPredictable_integral_Ioc
    hsp).isStronglyProgressive.stronglyAdapted.adapted t)).add
    (measurable_const.mul (hI t))).mono (hle t) le_rfl

end Helpers

end Papers.arxiv_2312_17131

end
