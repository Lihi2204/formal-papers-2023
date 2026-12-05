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
public import Papers.arxiv_2312_17131.Verification.FeedbackLipschitz

import Papers.arxiv_2312_17131.Verification.BarrierSDEHelpers
import Papers.arxiv_2312_17131.Verification.BrownianPoissonModel
import Papers.arxiv_2312_17131.Verification.PoissonCompensator
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticProcess.AccessibleStopping
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Pathwise Uniqueness for the Periodic Barrier SDE

This module proves pathwise uniqueness for the periodic-classical barrier SDE
`\eqref{SDE3}`–`\eqref{opt1}` of Kelbert, Moreno-Franco, and Pogorelov (`arXiv:2312.17131v1`) by
localizing with Brownian-drift and Poisson exit times and applying the `L^2` Gronwall stability
estimates from `Verification/BarrierSDEHelpers.lean`, under standard Lean axioms.

## Main declarations

* `isPeriodicBarrierStrategy_uniqueness_of_extended`: global `P`-indistinguishability of any two
  extended feedback solutions driven by `extendedOptimalRetention`.
* `isPeriodicBarrierStrategy_uniqueness_before_nonpos`: `P`-indistinguishability of any two
  periodic-classical barrier strategies up to any stopping time prior to nonpositivity of `X_{t-}`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Subsection `\ref{S2.1}`
  (lines 298–320), pathwise uniqueness for `\eqref{SDE3}`–`\eqref{opt1}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

section PicardUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma adapted_measure_singleton_toReal {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) :
    Adapted (ℋ.ambientNullAugmentation P) (fun t ω ↦ ((Nγ ω) {t}).toReal) := by
  let g (t : ℝ≥0) (ω : Ω) : ℝ := if t = 0 then 0 else liminf (fun k : ℕ ↦ (Nγ ω).real
    (Ioc 0 t) - (Nγ ω).real (Ioc 0 (t * (1 - 1 / ((k : ℝ≥0) + 2))))) atTop
  have hg_ad : Adapted ℋ g := fun t ↦ by
    by_cases ht : t = 0
    · simp [g, ht]
    · simp only [g, ite_eq_right ht]
      exact Measurable.liminf fun k ↦ (hSetup.adapted_N t).sub ((hSetup.adapted_N _).mono
        (ℋ.mono (mul_le_of_le_one_right t.coe_nonneg tsub_le_self)) le_rfl)
  refine hg_ad.ambientNullAugmentation_of_ae_eq (X := g) (fun t ↦
    (Measure.measurable_coe (measurableSet_singleton t)).ennreal_toReal.comp
      hSetup.isPoisson.measurable) fun t ↦ ?_
  filter_upwards [hSetup.ae_isGoodPoissonPath hγ] with ω hgood
  rcases eq_or_ne t 0 with rfl | ht
  · simp [g, hgood.singleton_zero]
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht; dsimp only [g]; rw [ite_eq_right ht]
    let s : ℕ → ℝ≥0 := fun k ↦ t * (1 - 1 / ((k : ℝ≥0) + 2))
    have hs_lt (k : ℕ) : s k < t := mul_lt_of_lt_one_right ht_pos
      (tsub_lt_self zero_lt_one (by positivity : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 2)))
    have hs_mono : Monotone s := fun i j hij ↦ mul_le_mul_of_nonneg_left
      (tsub_le_tsub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1) bot_le
    have hinter : (⋂ k, Ioc (s k) t) = {t} := Set.ext fun r ↦ by
      simp only [mem_iInter, mem_Ioc, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (h 0).2 (le_of_tendsto (tendsto_nhdsWithin_iff.mp
        (tendsto_mul_one_sub_nhdsLT t ht_pos)).1 (.of_forall fun k ↦ (h k).1.le)),
        fun h k ↦ by subst h; exact ⟨hs_lt k, le_rfl⟩⟩
    have hfin (u) : (Nγ ω) (Ioc u t) ≠ ∞ :=
      ((measure_mono Ioc_subset_Iic_self).trans_lt (hgood.isLocallyFinite t)).ne
    refine ((ENNReal.tendsto_toReal ((measure_mono (singleton_subset_iff.mpr le_rfl)).trans_lt
      (hgood.isLocallyFinite t)).ne).comp (hinter ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
      (fun _ _ h ↦ Ioc_subset_Ioc_left (hs_mono h)) ⟨0, hfin _⟩) |>.congr fun k ↦ ?_).liminf_eq
    have hunion : (Nγ ω) (Ioc 0 t) = (Nγ ω) (Ioc 0 (s k)) + (Nγ ω) (Ioc (s k) t) := by
      rw [← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ s k) (hs_lt k).le]
    have h1 : (Nγ ω) (Ioc 0 (s k)) ≠ ∞ := ((measure_mono (Ioc_subset_Iic_self.trans
      (Iic_subset_Iic.mpr (hs_lt k).le))).trans_lt (hgood.isLocallyFinite t)).ne
    simp only [measureReal_def, hunion, ENNReal.toReal_add h1 (hfin (s k)), s,
      Function.comp_apply]; ring

private noncomputable def poissonExitTime (Nγ : Ω → Measure ℝ≥0) (R : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if (Nγ ω).occurrenceTime R = ⊤ then ⊤ else (((Nγ ω).occurrenceTime R).toNNReal : WithTop ℝ≥0)

private lemma poissonExitTime_le_iff {Nγ : Ω → Measure ℝ≥0} {R : ℕ} {ω : Ω} {t : ℝ≥0} :
    poissonExitTime Nγ R ω ≤ (t : WithTop ℝ≥0) ↔ (Nγ ω).occurrenceTime R ≤ (t : ℝ≥0∞) := by
  dsimp only [poissonExitTime]; split_ifs with h
  · simpa [h] using (WithTop.coe_lt_top t).not_ge
  · rw [WithTop.coe_le_coe, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h]

private lemma isStoppingTime_poissonExitTime {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (R : ℕ) :
    IsStoppingTime (ℋ.ambientNullAugmentation P) (poissonExitTime Nγ R) := fun t ↦ by
  have hmeas : MeasurableSet {ω | poissonExitTime Nγ R ω ≤ (t : WithTop ℝ≥0)} := by
    simp_rw [poissonExitTime_le_iff]
    exact measurableSet_le ((Measure.measurable_occurrenceTime R).comp
      hSetup.isPoisson.measurable) measurable_const
  have hmeas' : MeasurableSet[ℋ t] {ω | ((R + 1 : ℕ) : ℝ) ≤ (Nγ ω).real (Ioc 0 t)} :=
    measurableSet_le measurable_const (hSetup.adapted_N t)
  refine ℋ.measurableSet_ambientNullAugmentation_congr P t hmeas
    (ℋ.le_ambientNullAugmentation P t _ hmeas') ?_
  filter_upwards [hSetup.ae_isGoodPoissonPath hγ] with ω hgood
  have := hgood.isLocallyFiniteMeasure
  have hIic : (Nγ ω) (Iic t) = (Nγ ω) (Ioc 0 t) := by
    rw [show Iic t = {0} ∪ Ioc 0 t from Set.ext fun s ↦ ⟨fun h ↦
        (eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s)).imp (fun h0 ↦ h0.symm) fun hs ↦ ⟨hs, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.symm ▸ (zero_le : (0 : ℝ≥0) ≤ t)) fun h1 ↦ h1.2⟩,
      measure_union (disjoint_singleton_left.mpr fun h ↦ lt_irrefl 0 (mem_Ioc.mp h).1)
        measurableSet_Ioc, hgood.singleton_zero, zero_add]
  rw [poissonExitTime_le_iff, Measure.occurrenceTime_le_iff, hIic,
    show ((R : ℝ≥0∞) + 1) = ((R + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl, measureReal_def,
    ← ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) measure_Ioc_lt_top.ne,
    ENNReal.toReal_natCast]

private lemma IsGoodPoissonPath.poissonExitTime_eq {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (R : ℕ) :
    poissonExitTime Nγ R ω = (arrivalTime Nγ (R + 1) ω : WithTop ℝ≥0) := by
  rw [poissonExitTime, ite_eq_right (hgood.occurrenceTime_pos_lt_top R).2.ne, arrivalTime_succ]

private lemma hittingAfter_Ioo_abs_le {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (fun t ↦ X t ω))
    {R : ℝ} (h0 : |X 0 ω| ≤ R) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ hittingAfter X (Ioo (-R) R)ᶜ 0 ω) : |X t ω| ≤ R := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · have hmem := notMem_of_lt_hittingAfter hlt bot_le
    rw [notMem_compl_iff, mem_Ioo] at hmem; exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩
  · rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with rfl | ht_pos
    · exact h0
    · refine le_of_tendsto ((continuous_abs.continuousAt.comp hc.continuousAt).tendsto.comp
        (tendsto_nhdsWithin_iff.mp (tendsto_mul_one_sub_nhdsLT t ht_pos)).1) (.of_forall fun k ↦ ?_)
      have hmem := notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (mul_lt_of_lt_one_right ht_pos
        (tsub_lt_self zero_lt_one (by positivity : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 2))))).trans_eq
        heq) bot_le
      rw [notMem_compl_iff, mem_Ioo] at hmem; exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩

private lemma sum_three_pow_add_one_le (m : ℕ) :
    (1 : ℝ) + ∑ j ∈ Finset.range m, ((3 : ℝ) ^ j + 1) ≤ (3 : ℝ) ^ m := by
  induction m with | zero => norm_num | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [show (1 : ℝ) ≤ (3 : ℝ) ^ m from one_le_pow₀ (by norm_num)]

private lemma uniform_bound_of_le_arrivalTime {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) {Xc S : ℝ≥0 → ℝ} {bγ : ℝ} {R : ℕ} {T₀ : ℝ≥0}
    (hXc : ∀ r ≤ T₀, |Xc r| ≤ (R : ℝ))
    (hS : ∀ r ≤ T₀, S r = Xc r - ∫ s in Iio r, max (S s - bγ) 0 ∂(Nγ ω)) :
    ∀ k ≤ R, ∀ r ≤ T₀, r ≤ arrivalTime Nγ (k + 1) ω → |S r| ≤ (3 : ℝ) ^ k * ((R : ℝ) + |bγ|) := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro hkR r hr_T hr_arr; rw [hS r hr_T, hgood.integral_Iio_eq_sum]
    let K := ⌊(Nγ ω).real (Ioc 0 r)⌋₊ + 1
    have hsum_le : |∑ j ∈ Finset.range K, if arrivalTime Nγ (j + 1) ω < r
        then max (S (arrivalTime Nγ (j + 1) ω) - bγ) 0 else 0| ≤
        ∑ j ∈ Finset.range k, ((3 : ℝ) ^ j + 1) * ((R : ℝ) + |bγ|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_subset (Finset.range_mono (min_le_left K k)) fun j hjK hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        have hle_j : k ≤ j := (min_le_iff.mp hj).resolve_left (Finset.mem_range.mp hjK).not_ge
        rw [ite_eq_right (not_lt.mpr (hr_arr.trans (hgood.strictMono_arrival.monotone
          (Nat.succ_le_succ hle_j)))), abs_zero]]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_right K k)) fun _ _ _ ↦ by positivity)
      have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right K k)
      split_ifs with hlt
      · have hS_j := ih j hjk (hjk.le.trans hkR) _ (hlt.le.trans hr_T) le_rfl
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (S (arrivalTime Nγ (j + 1) ω)), neg_le_abs bγ])
          (by positivity)
      · rw [abs_zero]; positivity
    have h1 := (abs_sub _ _).trans (add_le_add (hXc r hr_T) hsum_le)
    rw [← Finset.sum_mul] at h1
    nlinarith [sum_three_pow_add_one_le k, show (0 : ℝ) ≤ (R : ℝ) + |bγ| by positivity,
      show (R : ℝ) ≤ 1 * ((R : ℝ) + |bγ|) by linarith [abs_nonneg bγ]]

private lemma ae_zero_of_sSup_gronwall {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ Z s ω) (Iio t) t)
    {M_R C_M : ℝ} (hCM : 0 ≤ C_M) (hZ_bdd : ∀ t ω, |Z t ω| ≤ M_R) (M : ℕ)
    (hstep : ∀ {t : ℝ≥0}, t ≤ (M : ℝ≥0) →
      ∫⁻ ω, ENNReal.ofReal ((sSup ((fun r ↦ |Z r ω|) '' Icc 0 t)) ^ 2) ∂P ≤ ENNReal.ofReal C_M *
        ∫⁻ ω, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((Z s ω) ^ 2) ∂nnvolume) ∂P) :
    ∀ᵐ ω ∂P, ∀ t ≤ (M : ℝ≥0), Z t ω = 0 := by
  have hbdd : ∀ᵐ ω ∂P, BddAbove ((fun r ↦ |Z r ω|) '' Icc 0 (M : ℝ≥0)) :=
    .of_forall fun ω ↦ ⟨M_R, fun _ ⟨r, _, hr⟩ ↦ hr ▸ hZ_bdd r ω⟩
  have hZ_ind (n : ℕ) : ∀ {t : ℝ≥0}, t ≤ (M : ℝ≥0) →
      ∫⁻ ω, ENNReal.ofReal ((sSup ((fun r ↦ |Z r ω|) '' Icc 0 t)) ^ 2) ∂P ≤
        ENNReal.ofReal (M_R ^ 2 * (C_M * (t : ℝ)) ^ n / (n.factorial : ℝ)) := by
    induction n with
    | zero =>
      intro t _
      have h0 (ω) : 0 ≤ sSup ((fun r ↦ |Z r ω|) '' Icc 0 t) :=
        Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ abs_nonneg _)
      have hbd (ω) : sSup ((fun r ↦ |Z r ω|) '' Icc 0 t) ≤ M_R :=
        csSup_le ⟨|Z 0 ω|, 0, ⟨le_rfl, bot_le⟩, rfl⟩ (forall_mem_image.mpr fun r _ ↦ hZ_bdd r ω)
      exact (lintegral_mono fun ω ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 ω) (hbd ω) 2)).trans_eq (by simp)
    | succ n ih =>
      intro t htM
      exact (hstep htM).trans (gronwall_step_le hZ_pred hbdd (sq_nonneg M_R) hCM n ih htM)
  have htend : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (M_R ^ 2 * (C_M * (M : ℝ)) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using ENNReal.tendsto_ofReal
      ((Real.summable_pow_div_factorial (C_M * (M : ℝ))).mul_left (M_R ^ 2)).tendsto_atTop_zero
  refine ((lintegral_eq_zero_iff' (aemeasurable_ofReal_sq_sSup_Icc
    (fun s ↦ hZ_pred.isStronglyProgressive.stronglyAdapted.adapted s) hZ_lc M hbdd)).mp
    (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (.of_forall fun n ↦ hZ_ind n le_rfl)) bot_le)).mono fun ω hω t htM ↦ ?_
  have hsq0 : sSup ((fun r ↦ |Z r ω|) '' Icc 0 (M : ℝ≥0)) ^ 2 = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (sq_nonneg _)
  have hZ_le0 : |Z t ω| ≤ sSup ((fun r ↦ |Z r ω|) '' Icc 0 (M : ℝ≥0)) :=
    le_csSup ⟨M_R, fun _ ⟨r, _, hr⟩ ↦ hr ▸ hZ_bdd r ω⟩ ⟨t, ⟨bot_le, htM⟩, rfl⟩
  exact abs_nonpos_iff.mp (hZ_le0.trans_eq (sq_eq_zero_iff.mp hsq0))

private lemma uniqueness_stopped_of_local_lipschitz {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x bγ : ℝ) {U : ℝ → ℝ} {Ku : ℝ≥0}
    (hU_lip : LipschitzWith Ku U) {u₁ ν₁ X₁ u₂ ν₂ X₂ : ℝ≥0 → Ω → ℝ}
    (hCS₁ : IsControlledSurplus ℋ W Nγ P σ μ η x u₁ ν₁ X₁)
    (hCS₂ : IsControlledSurplus ℋ W Nγ P σ μ η x u₂ ν₂ X₂)
    (hu₁_pred : IsStronglyPredictable ℋ u₁) (hu₁_mem : ∀ t ω, u₁ t ω ∈ Icc (0 : ℝ) 1)
    (hν₁_ad : Adapted ℋ ν₁) (hν₁_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν₁ s ω) (Iio t) t)
    (hu₂_pred : IsStronglyPredictable ℋ u₂) (hu₂_mem : ∀ t ω, u₂ t ω ∈ Icc (0 : ℝ) 1)
    (hν₂_ad : Adapted ℋ ν₂) (hν₂_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν₂ s ω) (Iio t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℋ τ)
    (hae_u₁ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      u₁ t ω = U (surplusLeftLimit Nγ X₁ ν₁ t ω))
    (hae_u₂ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      u₂ t ω = U (surplusLeftLimit Nγ X₂ ν₂ t ω))
    (hae_ν₁ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      ν₁ t ω = max (surplusLeftLimit Nγ X₁ ν₁ t ω - bγ) 0)
    (hae_ν₂ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      ν₂ t ω = max (surplusLeftLimit Nγ X₂ ν₂ t ω - bγ) 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X₁ t ω = X₂ t ω ∧
      surplusLeftLimit Nγ X₁ ν₁ t ω = surplusLeftLimit Nγ X₂ ν₂ t ω ∧ ν₁ t ω = ν₂ t ω := by
  classical
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ℋ' := ℋ.ambientNullAugmentation P; let hSetup' := hSetup.ambientNullAugmentation
  let hW := hSetup.isFilteredBrownian; let hW' := hSetup'.isFilteredBrownian
  have hle := ℋ.le_ambientNullAugmentation P
  have hu₁_loc := locallyBrownianIntegrable_of_isStronglyPredictable_mem_Icc ℋ P hu₁_pred hu₁_mem
  have hu₂_loc := locallyBrownianIntegrable_of_isStronglyPredictable_mem_Icc ℋ P hu₂_pred hu₂_mem
  have hae_cs (u ν X : ℝ≥0 → Ω → ℝ) (hCS : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X)
      (hul : LocallyBrownianIntegrable ℋ P u)
      (huτ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → u t ω = U (surplusLeftLimit Nγ X ν t ω))
      (hντ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        ν t ω = max (surplusLeftLimit Nγ X ν t ω - bγ) 0) :=
    hCS.ae_eq.and ((hW.ae_continuous_localItoIntegral hSetup.ae_continuous_W hul).and
      ((hW.localItoIntegral_zero_time_ae_eq hSetup.ae_continuous_W hul).and
        ((localItoIntegral_mono_filtration_indist hle hW hW' hSetup.ae_continuous_W hul).and
          (huτ.and hντ))))
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp
    ((hSetup.ae_isGoodPoissonPath hγ).and ((hae_cs u₁ ν₁ X₁ hCS₁ hu₁_loc hae_u₁ hae_ν₁).and
      (hae_cs u₂ ν₂ X₂ hCS₂ hu₂_loc hae_u₂ hae_ν₂))))
  have hN₀_filt (t) : MeasurableSet[ℋ' t] N₀ :=
    ℋ.measurableSet_ambientNullAugmentation_of_null P t hN₀_meas hN₀_null
  have hω_out {ω : Ω} (hω : ω ∉ N₀) := not_not.mp fun hc ↦ hω (hN₀_sub hc)
  let mkXc (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := if ω ∈ N₀ then x else
    x + (∫ s in Ioc 0 t, (η - (1 - u s ω) * μ) ∂nnvolume) + σ * hW.localItoIntegral u t ω
  let mkS (X ν : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ N₀ then x else surplusLeftLimit Nγ X ν t ω
  let Xc₁ := mkXc u₁; let Xc₂ := mkXc u₂; let S₁c := mkS X₁ ν₁; let S₂c := mkS X₂ ν₂
  have hS_ad {u X ν : ℝ≥0 → Ω → ℝ} (hCS : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X)
      (hν : Adapted ℋ ν) : Adapted ℋ' (mkS X ν) := fun t ↦ Measurable.ite (hN₀_filt t)
    measurable_const (((hCS.adapted t).mono (hle t) le_rfl).add
      (((hν t).mono (hle t) le_rfl).mul (adapted_measure_singleton_toReal hγ hSetup t)))
  have hXc_cont {u} (hup : IsStronglyPredictable ℋ u) (hum : ∀ t ω, u t ω ∈ Icc 0 1)
      (hc : ∀ {ω}, ω ∉ N₀ → Continuous fun t ↦ hW.localItoIntegral u t ω) (ω) :
      Continuous fun t ↦ mkXc u t ω := by
    by_cases hω : ω ∈ N₀
    · exact (continuous_const : Continuous fun _ : ℝ≥0 ↦ x).congr fun _ ↦ (ite_eq_left hω).symm
    · exact (continuous_Xc hup hum x η μ σ (hc hω) ω).congr fun _ ↦ (ite_eq_right hω).symm
  have hXc₁_cont := hXc_cont hu₁_pred hu₁_mem fun hω ↦ (hω_out hω).2.1.2.1
  have hXc₂_cont := hXc_cont hu₂_pred hu₂_mem fun hω ↦ (hω_out hω).2.2.2.1
  have hS_lc (X ν Xc : ℝ≥0 → Ω → ℝ) (hXc_c : ∀ ω, Continuous fun t ↦ Xc t ω)
      (hX_eq : ∀ {ω}, ω ∉ N₀ → ∀ t, X t ω = Xc t ω - dividendProcess Nγ ν t ω) (ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s ↦ mkS X ν s ω) (Iio t) t := by
    by_cases hω : ω ∈ N₀
    · exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 ↦ x) _ _).congr
        (fun _ _ ↦ ite_eq_left hω) (ite_eq_left hω)
    · exact ((hω_out hω).1.continuousWithinAt_Iio_surplusLeftLimit (Xc := fun s ↦ Xc s ω)
        (hXc_c ω).continuousWithinAt fun s _ ↦ hX_eq hω s).congr
        (fun _ _ ↦ ite_eq_right hω) (ite_eq_right hω)
  have hS₁c_lc := hS_lc X₁ ν₁ Xc₁ hXc₁_cont fun hω t ↦ by
    simpa [Xc₁, mkXc, hω] using (hω_out hω).2.1.1 t
  have hS₂c_lc := hS_lc X₂ ν₂ Xc₂ hXc₂_cont fun hω t ↦ by
    simpa [Xc₂, mkXc, hω] using (hω_out hω).2.2.1 t
  let τR (R : ℕ) (ω : Ω) := min (τ ω) (min (hittingAfter Xc₁ (Ioo (-(R : ℝ)) R)ᶜ 0 ω)
    (min (hittingAfter Xc₂ (Ioo (-(R : ℝ)) R)ᶜ 0 ω) (poissonExitTime Nγ R ω)))
  let Z (R : ℕ) (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) ≤ τR R ω then S₁c t ω - S₂c t ω else 0
  have hZ_zero (R M : ℕ) (hR_ge : |x| ≤ (R : ℝ)) : ∀ᵐ ω ∂P, ∀ t ≤ (M : ℝ≥0), Z R t ω = 0 := by
    have hXc_ad {u} (hu : IsStronglyPredictable ℋ u) : Adapted ℋ' (mkXc u) := fun t ↦
      Measurable.ite (hN₀_filt t) measurable_const (adapted_Xc hle hu x η μ σ (fun s ↦
        (hW.isStronglyPredictable_localItoIntegral u).isStronglyProgressive.stronglyAdapted.adapted
          s) t)
    have hτR : IsStoppingTime ℋ' (τR R) :=
      (show IsStoppingTime ℋ' τ from fun t ↦ hle t _ (hτ t)).min
      (((hXc_ad hu₁_pred).isStoppingTime_hittingAfter_compl_of_isOpen hXc₁_cont isOpen_Ioo 0).min
      (((hXc_ad hu₂_pred).isStoppingTime_hittingAfter_compl_of_isOpen hXc₂_cont isOpen_Ioo 0).min
      (isStoppingTime_poissonExitTime hγ hSetup R)))
    let ΔuR (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) ≤ τR R ω then u₁ t ω - u₂ t ω else 0
    let ΔνR (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) ≤ τR R ω then ν₁ t ω - ν₂ t ω else 0
    let u₁τ (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) ≤ τR R ω then u₁ t ω else 0
    let u₂τ (t : ℝ≥0) (ω : Ω) := if (t : WithTop ℝ≥0) ≤ τR R ω then u₂ t ω else 0
    have hu₁' : IsStronglyPredictable ℋ' u₁ := hu₁_pred.mono (Filtration.predictable_mono hle)
    have hu₂' : IsStronglyPredictable ℋ' u₂ := hu₂_pred.mono (Filtration.predictable_mono hle)
    have hΔuR_pred : IsStronglyPredictable ℋ' ΔuR := IsStronglyPredictable.ite_le
      (by let : MeasurableSpace (ℝ≥0 × Ω) := ℋ'.predictable; exact hu₁'.sub hu₂') hτR
    have hΔuR_bdd (t ω) : |ΔuR t ω| ≤ 2 := by
      dsimp only [ΔuR]; split_ifs
      · exact (abs_sub _ _).trans (by
          linarith [abs_le_one_of_mem_Icc (hu₁_mem t ω), abs_le_one_of_mem_Icc (hu₂_mem t ω)])
      · norm_num
    have hΔνR_pred : IsStronglyPredictable ℋ' ΔνR :=
      (StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun t ↦ (((hν₁_ad t).sub (hν₂_ad t)).mono (hle t) le_rfl).stronglyMeasurable)
      fun ω t ↦ (hν₁_lc ω t).sub (hν₂_lc ω t)).ite_le hτR
    have hZR_pred : IsStronglyPredictable ℋ' (Z R) :=
      (StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun t ↦ ((hS_ad hCS₁ hν₁_ad t).sub (hS_ad hCS₂ hν₂_ad t)).stronglyMeasurable)
      fun ω t ↦ (hS₁c_lc ω t).sub (hS₂c_lc ω t)).ite_le hτR
    have hbi {u} (hp : IsStronglyPredictable ℋ' u) (hm : ∀ t ω, u t ω ∈ Icc 0 1) :
        BrownianIntegrable ℋ' P fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τR R ω then u t ω else 0 :=
      brownianIntegrable_of_isStronglyPredictable_bdd (hp.ite_le hτR) fun t ω ↦ by
        split_ifs; exacts [abs_le_one_of_mem_Icc (hm t ω), by norm_num]
    have hu₁τ_bi := hbi hu₁' hu₁_mem; have hu₂τ_bi := hbi hu₂' hu₂_mem
    let M_R : ℝ := 2 * (3 : ℝ) ^ R * ((R : ℝ) + |bγ|)
    have hS_bd {X ν Xc : ℝ≥0 → Ω → ℝ} (hXc_c : ∀ ω, Continuous fun t ↦ Xc t ω)
        (hXc0 : ∀ ω, Xc 0 ω = x)
        (hX_eq : ∀ {ω}, ω ∉ N₀ → ∀ t, X t ω = Xc t ω - dividendProcess Nγ ν t ω)
        (hν_τ : ∀ {ω}, ω ∉ N₀ → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
          ν t ω = max (surplusLeftLimit Nγ X ν t ω - bγ) 0)
        {t : ℝ≥0} {ω : Ω} (hω : ω ∉ N₀) (ht_τ : (t : WithTop ℝ≥0) ≤ τ ω)
        (ht_h : (t : WithTop ℝ≥0) ≤ hittingAfter Xc (Ioo (-(R : ℝ)) R)ᶜ 0 ω)
        (ht_arr : t ≤ arrivalTime Nγ (R + 1) ω) : |mkS X ν t ω| ≤ (3 : ℝ) ^ R * ((R : ℝ) + |bγ|) :=
      uniform_bound_of_le_arrivalTime (hω_out hω).1 (Xc := fun r ↦ Xc r ω)
        (S := fun r ↦ mkS X ν r ω) (fun r hr ↦ hittingAfter_Ioo_abs_le (hXc_c ω)
          (by rw [hXc0]; exact hR_ge) ((WithTop.coe_le_coe.mpr hr).trans ht_h))
        (fun r hr ↦ by
          rw [show mkS X ν r ω = surplusLeftLimit Nγ X ν r ω by simp [mkS, hω],
            (hω_out hω).1.surplusLeftLimit_eq_sub_Iio (X := X) (ν := ν) (Xc := fun s ↦ Xc s ω)
              (hX_eq hω r)]
          congr 1; exact setIntegral_congr_fun measurableSet_Iio fun s (hs : s < r) ↦ by
            rw [hν_τ hω s ((WithTop.coe_le_coe.mpr (hs.le.trans hr)).trans ht_τ)]; simp [mkS, hω])
        R le_rfl t le_rfl ht_arr
    have hZR_bdd (t ω) : |Z R t ω| ≤ M_R := by
      dsimp only [Z]; split_ifs with ht
      · by_cases hω : ω ∈ N₀
        · simp only [S₁c, S₂c, mkS, ite_eq_left hω, sub_self, abs_zero]; positivity
        · have ht_arr : t ≤ arrivalTime Nγ (R + 1) ω := WithTop.coe_le_coe.mp ((ht.trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
            ((hω_out hω).1.poissonExitTime_eq R))
          have hXc0 {u} (h0 : ∀ {ω}, ω ∉ N₀ → hW.localItoIntegral u 0 ω = 0) (ω) :
              mkXc u 0 ω = x := by
            by_cases hω' : ω ∈ N₀ <;> [simp [mkXc, hω']; simp [mkXc, hω', h0 hω']]
          have hS1 := hS_bd hXc₁_cont (hXc0 fun hω' ↦ (hω_out hω').2.1.2.2.1)
            (fun hω' r ↦ by simpa [Xc₁, mkXc, hω'] using (hω_out hω').2.1.1 r)
            (fun hω' ↦ (hω_out hω').2.1.2.2.2.2.2) hω (ht.trans (min_le_left _ _))
            (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) ht_arr
          have hS2 := hS_bd hXc₂_cont (hXc0 fun hω' ↦ (hω_out hω').2.2.2.2.1)
            (fun hω' r ↦ by simpa [Xc₂, mkXc, hω'] using (hω_out hω').2.2.1 r)
            (fun hω' ↦ (hω_out hω').2.2.2.2.2.2.2) hω (ht.trans (min_le_left _ _))
            (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            ht_arr
          exact (abs_sub _ _).trans (by linarith)
      · rw [abs_zero]; positivity
    have hZ_le : ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 (M : ℝ≥0), |Z R r ω| ≤
        |μ| * (∫ s in Ioc 0 r, |ΔuR s ω| ∂nnvolume) +
        |σ| * |hW'.itoIntegral ΔuR r ω| + ∫ s in Iic r, |ΔνR s ω| ∂(Nγ ω) := by
      have hu₁' := locallyBrownianIntegrable_mono_filtration hle hu₁_loc
      have hu₂' := locallyBrownianIntegrable_mono_filtration hle hu₂_loc
      filter_upwards [compl_mem_ae_iff.mpr hN₀_null,
        hW'.localItoIntegral_ite_le_indist hSetup.ae_continuous_W hu₁' hτR,
        hW'.localItoIntegral_ite_le_indist hSetup.ae_continuous_W hu₂' hτR,
        hW'.localItoIntegral_eq_itoIntegral_indist hSetup.ae_continuous_W hu₁τ_bi,
        hW'.localItoIntegral_eq_itoIntegral_indist hSetup.ae_continuous_W hu₂τ_bi,
        hW'.itoIntegral_sub_indist hSetup.ae_continuous_W hu₁τ_bi hu₂τ_bi] with
        ω (hω' : ω ∉ N₀) hite1 hite2 heq1 heq2 hsub r _
      by_cases hr : (r : WithTop ℝ≥0) ≤ τR R ω
      · rcases hω_out hω' with ⟨hgood, ⟨hX1, _, _, hm1, _, _⟩, ⟨hX2, _, _, hm2, _, _⟩⟩
        have hI_eq : hW'.itoIntegral ΔuR r ω =
            hW.localItoIntegral u₁ r ω - hW.localItoIntegral u₂ r ω := by
          have hΔeq : u₁τ - u₂τ = ΔuR := by
            ext s ω'; simp only [Pi.sub_apply, u₁τ, u₂τ, ΔuR]; split_ifs <;> ring
          have hsub_r := hsub r; rw [hΔeq] at hsub_r; dsimp only [Pi.sub_apply] at hsub_r
          linarith [hm1 r, hm2 r, heq1 r, heq2 r, hite1 r, hite2 r,
            stoppedProcess_eq_of_le (u := hW'.localItoIntegral u₁) hr,
            stoppedProcess_eq_of_le (u := hW'.localItoIntegral u₂) hr]
        have hS1 := hgood.surplusLeftLimit_eq_sub_Iio (X := X₁) (ν := ν₁) (Xc := fun s ↦ Xc₁ s ω)
          (by simpa only [Xc₁, mkXc, ite_eq_right hω'] using hX1 r)
        have hS2 := hgood.surplusLeftLimit_eq_sub_Iio (X := X₂) (ν := ν₂) (Xc := fun s ↦ Xc₂ s ω)
          (by simpa only [Xc₂, mkXc, ite_eq_right hω'] using hX2 r)
        have hu_c : (∫ s in Ioc 0 r, |u₁ s ω - u₂ s ω| ∂nnvolume) =
            ∫ s in Ioc 0 r, |ΔuR s ω| ∂nnvolume := setIntegral_congr_fun measurableSet_Ioc
          fun s hs ↦ by simp only [ΔuR, ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hr)]
        have hν_c : (∫ s in Iic r, |ν₁ s ω - ν₂ s ω| ∂(Nγ ω)) =
            ∫ s in Iic r, |ΔνR s ω| ∂(Nγ ω) := setIntegral_congr_fun measurableSet_Iic
          fun s hs ↦ by
            simp only [ΔνR, ite_eq_left ((WithTop.coe_le_coe.mpr (mem_Iic.mp hs)).trans hr)]
        simpa only [Z, ite_eq_left hr, S₁c, S₂c, mkS, ite_eq_right hω', hS1, hS2, Xc₁, Xc₂, mkXc,
          hu_c, hν_c] using abs_sde_diff_le (x := x) (σ := σ) (ν₁ := fun s ↦ ν₁ s ω)
          (ν₂ := fun s ↦ ν₂ s ω) hgood hI_eq (integrableOn_drift hu₁_pred hu₁_mem η μ ω r)
          (integrableOn_drift hu₂_pred hu₂_mem η μ ω r)
      · simp only [Z, ite_eq_right hr, abs_zero]; positivity
    refine ae_zero_of_sSup_gronwall hZR_pred (.of_forall fun ω s ↦
      continuousWithinAt_Iio_ite_le ((hS₁c_lc ω s).sub (hS₂c_lc ω s))) (C_M := barrierC γ μ σ Ku M)
      (barrierC_nonneg γ μ σ Ku M) hZR_bdd M fun {t} htM ↦ lintegral_sq_sSup_sde_diff_le hγ
      hSetup' hΔuR_pred hΔuR_bdd (fun s ↦ (hΔνR_pred.isStronglyProgressive.stronglyAdapted.adapted
        s).mono (ℋ'.le_ambientNullAugmentation P s) le_rfl)
      (.of_forall fun ω s ↦ continuousWithinAt_Iio_ite_le ((hν₁_lc ω s).sub (hν₂_lc ω s))) hZ_le
      ?_ ?_ (.of_forall fun ω ↦ ⟨M_R, fun _ ⟨r, _, hr⟩ ↦ hr ▸ hZR_bdd r ω⟩) htM
    · filter_upwards [compl_mem_ae_iff.mpr hN₀_null] with ω (hω' : ω ∉ N₀) s _
      by_cases hs : (s : WithTop ℝ≥0) ≤ τR R ω
      · rcases hω_out hω' with ⟨_, ⟨_, _, _, _, hu1, _⟩, ⟨_, _, _, _, hu2, _⟩⟩
        simpa only [ΔuR, Z, ite_eq_left hs, S₁c, S₂c, mkS, ite_eq_right hω',
          hu1 s (hs.trans (min_le_left _ _)), hu2 s (hs.trans (min_le_left _ _)), Real.dist_eq]
          using hU_lip.dist_le_mul (surplusLeftLimit Nγ X₁ ν₁ s ω) (surplusLeftLimit Nγ X₂ ν₂ s ω)
      · simp only [ΔuR, Z, ite_eq_right hs, abs_zero, mul_zero, le_rfl]
    · filter_upwards [compl_mem_ae_iff.mpr hN₀_null] with ω (hω' : ω ∉ N₀) s _
      by_cases hs : (s : WithTop ℝ≥0) ≤ τR R ω
      · rcases hω_out hω' with ⟨_, ⟨_, _, _, _, _, hν1⟩, ⟨_, _, _, _, _, hν2⟩⟩
        simpa only [ΔνR, Z, ite_eq_left hs, S₁c, S₂c, mkS, ite_eq_right hω',
          hν1 s (hs.trans (min_le_left _ _)), hν2 s (hs.trans (min_le_left _ _))] using
          abs_max_sub_max_le (surplusLeftLimit Nγ X₁ ν₁ s ω) (surplusLeftLimit Nγ X₂ ν₂ s ω) bγ
      · simp only [ΔνR, Z, ite_eq_right hs, abs_zero, le_rfl]
  have hae_SNu : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      surplusLeftLimit Nγ X₁ ν₁ t ω = surplusLeftLimit Nγ X₂ ν₂ t ω ∧
      ν₁ t ω = ν₂ t ω ∧ u₁ t ω = u₂ t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hN₀_null, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun M ↦
      hZ_zero (⌈|x|⌉₊ + k + 1) M ((Nat.le_ceil |x|).trans (by push_cast; linarith))] with
      ω (hω' : ω ∉ N₀) hZ0 t ht_τ
    rcases hω_out hω' with ⟨hgood, ⟨_, _, _, _, hu1_τ, hν1_τ⟩, ⟨_, _, _, _, hu2_τ, hν2_τ⟩⟩
    let U_k (k : ℕ) := Ioo (-((⌈|x|⌉₊ + k + 1 : ℕ) : ℝ)) ((⌈|x|⌉₊ + k + 1 : ℕ) : ℝ)
    have hU_mono : Monotone U_k := fun _ _ _ ↦ Ioo_subset_Ioo
      (neg_le_neg (Nat.cast_le.mpr (by omega))) (Nat.cast_le.mpr (by omega))
    have hU_cov (y : ℝ) : ∃ k, y ∈ U_k k := let ⟨n, hn⟩ := exists_nat_gt |y|
      ⟨n, mem_Ioo.mpr (abs_lt.mp (hn.trans_le (Nat.cast_le.mpr (by omega))))⟩
    obtain ⟨k, hk1, hk2, hk3⟩ := (((hXc₁_cont ω).eventually_lt_hittingAfter_compl
        (fun _ ↦ isOpen_Ioo) hU_mono (fun s ↦ hU_cov (Xc₁ s ω)) t).and
      (((hXc₂_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ isOpen_Ioo) hU_mono
        (fun s ↦ hU_cov (Xc₂ s ω)) t).and ((hgood.tendsto_arrival.comp
        (tendsto_add_atTop_nat (⌈|x|⌉₊ + 2))).eventually (eventually_ge_atTop t)))).exists
    obtain ⟨M, hMt⟩ := exists_nat_ge t
    have hk_p : (t : WithTop ℝ≥0) ≤ poissonExitTime Nγ (⌈|x|⌉₊ + k + 1) ω := by
      rw [hgood.poissonExitTime_eq, WithTop.coe_le_coe]
      simpa only [Function.comp_apply,
        show ⌈|x|⌉₊ + k + 1 + 1 = k + (⌈|x|⌉₊ + 2) by omega] using hk3
    have hS_eq : surplusLeftLimit Nγ X₁ ν₁ t ω = surplusLeftLimit Nγ X₂ ν₂ t ω := by
      have hZ_t := hZ0 k M t hMt
      rw [show Z (⌈|x|⌉₊ + k + 1) t ω = S₁c t ω - S₂c t ω from
        ite_eq_left (le_min ht_τ (le_min hk1.le (le_min hk2.le hk_p)))] at hZ_t
      simpa [S₁c, S₂c, mkS, hω'] using sub_eq_zero.mp hZ_t
    exact ⟨hS_eq, by rw [hν1_τ t ht_τ, hν2_τ t ht_τ, hS_eq],
      by rw [hu1_τ t ht_τ, hu2_τ t ht_τ, hS_eq]⟩
  have hstop_ito : stoppedProcess (hW.localItoIntegral u₁) τ ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral u₂) τ :=
    (hW.localItoIntegral_ite_le_indist hSetup.ae_continuous_W hu₁_loc hτ).symm.trans
      ((hW.localItoIntegral_congr_indist hSetup.ae_continuous_W (hu₁_loc.ite_le hτ)
        (hu₂_pred.ite_le hτ) fun _ ↦ hae_SNu.mono fun _ hω ↦ .of_forall fun s ↦ by
        split_ifs with hs; exacts [(hω s hs).2.2, rfl]).trans
        (hW.localItoIntegral_ite_le_indist hSetup.ae_continuous_W hu₂_loc hτ))
  filter_upwards [compl_mem_ae_iff.mpr hN₀_null, hae_SNu, hstop_ito] with ω hω hSNu hIto t ht_τ
  rcases hω_out (hω : ω ∉ N₀) with ⟨_, ⟨hX1, _⟩, ⟨hX2, _⟩⟩
  refine ⟨?_, (hSNu t ht_τ).1, (hSNu t ht_τ).2.1⟩
  have hito_t := hIto t; rw [stoppedProcess_eq_of_le ht_τ, stoppedProcess_eq_of_le ht_τ] at hito_t
  rw [hX1 t, hX2 t, setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by
      rw [(hSNu s ((WithTop.coe_le_coe.mpr (mem_Ioc.mp hs).2).trans ht_τ)).2.2]),
    show dividendProcess Nγ ν₁ t ω = dividendProcess Nγ ν₂ t ω from setIntegral_congr_fun
      measurableSet_Iic fun s hs ↦ by
        rw [(hSNu s ((WithTop.coe_le_coe.mpr (mem_Iic.mp hs)).trans ht_τ)).2.1],
    hito_t]

/-- **Pathwise uniqueness for the extended periodic barrier feedback SDE**: any two admissible-type
solutions driven by `extendedOptimalRetention` and the periodic dividend barrier `b_\gamma` are
`P`-indistinguishable in surplus `X`, dividend rate `\nu`, and pre-dividend surplus `X_{t-}`. -/
theorem isPeriodicBarrierStrategy_uniqueness_of_extended
    {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ)
    {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {x : ℝ} {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty) {bγ : ℝ}
    {u₁ ν₁ X₁ u₂ ν₂ X₂ : ℝ≥0 → Ω → ℝ}
    (hCS₁ : IsControlledSurplus ℋ W Nγ P σ μ η x u₁ ν₁ X₁)
    (hCS₂ : IsControlledSurplus ℋ W Nγ P σ μ η x u₂ ν₂ X₂)
    (hu₁_pred : IsStronglyPredictable ℋ u₁) (hu₁_mem : ∀ t ω, u₁ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν₁_ad : Adapted ℋ ν₁) (hν₁_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν₁ s ω) (Set.Iio t) t)
    (hu₂_pred : IsStronglyPredictable ℋ u₂) (hu₂_mem : ∀ t ω, u₂ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν₂_ad : Adapted ℋ ν₂) (hν₂_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν₂ s ω) (Set.Iio t) t)
    (hae_u₁ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      u₁ t ω = extendedOptimalRetention σ μ v (surplusLeftLimit Nγ X₁ ν₁ t ω))
    (hae_u₂ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      u₂ t ω = extendedOptimalRetention σ μ v (surplusLeftLimit Nγ X₂ ν₂ t ω))
    (hae_ν₁ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν₁ t ω = max (surplusLeftLimit Nγ X₁ ν₁ t ω - bγ) 0)
    (hae_ν₂ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν₂ t ω = max (surplusLeftLimit Nγ X₂ ν₂ t ω - bγ) 0) :
    X₁ ≡ᵐ[P] X₂ ∧ ν₁ ≡ᵐ[P] ν₂ ∧ surplusLeftLimit Nγ X₁ ν₁ ≡ᵐ[P] surplusLeftLimit Nγ X₂ ν₂ := by
  obtain ⟨_, hU_lip⟩ := lipschitzWith_extendedOptimalRetention hδ hσ hη hημ
    (NNReal.coe_pos.mpr hγ) hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne
  have h := uniqueness_stopped_of_local_lipschitz hγ hSetup σ μ η x bγ hU_lip hCS₁ hCS₂ hu₁_pred
    hu₁_mem hν₁_ad hν₁_lc hu₂_pred hu₂_mem hν₂_ad hν₂_lc (fun _ ↦ by simp : IsStoppingTime ℋ
    fun _ ↦ (⊤ : WithTop ℝ≥0)) (hae_u₁.mono fun _ h t _ ↦ h t) (hae_u₂.mono fun _ h t _ ↦ h t)
    (hae_ν₁.mono fun _ h t _ ↦ h t) (hae_ν₂.mono fun _ h t _ ↦ h t)
  exact ⟨h.mono fun _ h t ↦ (h t le_top).1, h.mono fun _ h t ↦ (h t le_top).2.2,
    h.mono fun _ h t ↦ (h t le_top).2.1⟩

/-- **Pathwise uniqueness of periodic-classical barrier strategies prior to nonpositivity**:
any two periodic-classical barrier strategies agree up to any `ℋ`-stopping time `\tau` before which
both pre-dividend surpluses `X_{t-}` remain strictly positive, `P`-almost surely. -/
theorem isPeriodicBarrierStrategy_uniqueness_before_nonpos
    {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ)
    {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {x : ℝ} {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    {xγ bγ : ℝ} (hxγ_eq : xγ = maxRetentionThreshold σ μ v)
    {u₁ ν₁ X₁ u₂ ν₂ X₂ : ℝ≥0 → Ω → ℝ}
    (hStrat₁ : IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u₁ ν₁ X₁)
    (hStrat₂ : IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u₂ ν₂ X₂)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℋ τ)
    (hτ_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      0 < surplusLeftLimit Nγ X₁ ν₁ t ω ∧ 0 < surplusLeftLimit Nγ X₂ ν₂ t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      X₁ t ω = X₂ t ω ∧ surplusLeftLimit Nγ X₁ ν₁ t ω = surplusLeftLimit Nγ X₂ ν₂ t ω ∧
        ν₁ t ω = ν₂ t ω := by
  obtain ⟨_, hU_lip⟩ := lipschitzWith_extendedOptimalRetention hδ hσ hη hημ
    (NNReal.coe_pos.mpr hγ) hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne
  refine uniqueness_stopped_of_local_lipschitz hγ hSetup σ μ η x bγ hU_lip
    hStrat₁.isAdmissible.controlledSurplus hStrat₂.isAdmissible.controlledSurplus
    hStrat₁.isAdmissible.stronglyPredictable_u hStrat₁.isAdmissible.u_mem_Icc
    hStrat₁.isAdmissible.adapted_ν hStrat₁.isAdmissible.leftContinuous_ν
    hStrat₂.isAdmissible.stronglyPredictable_u hStrat₂.isAdmissible.u_mem_Icc
    hStrat₂.isAdmissible.adapted_ν hStrat₂.isAdmissible.leftContinuous_ν hτ ?_ ?_
    (hStrat₁.ae_ν_eq.mono fun _ h t _ ↦ h t) (hStrat₂.ae_ν_eq.mono fun _ h t _ ↦ h t)
  · filter_upwards [hStrat₁.ae_u_eq, hτ_pos] with ω hu hpos t ht
    rw [hu t (hpos t ht).1, hxγ_eq, extendedOptimalRetention_eq_of_pos σ μ v (hpos t ht).1]
  · filter_upwards [hStrat₂.ae_u_eq, hτ_pos] with ω hu hpos t ht
    rw [hu t (hpos t ht).2, hxγ_eq, extendedOptimalRetention_eq_of_pos σ μ v (hpos t ht).2]

end PicardUniqueness

end Papers.arxiv_2312_17131

end
