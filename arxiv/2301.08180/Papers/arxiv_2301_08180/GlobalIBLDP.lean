module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import PaperLib.Probability.LargeDeviations.Basic
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import Papers.arxiv_2301_08180.ExcessAndRemark
import Papers.arxiv_2301_08180.GlobalLDP
import Papers.arxiv_2301_08180.GlobalRNEngine
import Papers.arxiv_2301_08180.LocalLDP
import Papers.arxiv_2301_08180.StirlingRates
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Global-Rule `(G, IB)` Large Deviation Principle, Contractions, and Pointwise Remark

Proof of exponential tightness (`isExponentiallyTight_alohaGlobalIBLaw`), `Theorem 1.1` for
`(G, IB)` for all `0 < p ≤ 1` (`hasLDP_alohaGlobalIB`), contraction-principle corollaries for
`A_N / N` (`\eqref{619}`, `J_G`) and `S_N / N`, `R_N / N`, `(A_N, S_N) / N` (`Remark 1.2 (G)`), and
formal counterexamples refuting the literal pointwise claim `\eqref{LDPlimit}` of `Remark 1.3`,
Wolfgang König and Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large
deviations and analysis of bad events* (`arXiv:2301.08180v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- **Exponential tightness & `(G, IB)` LDP (`Theorem 1.1 (G)`, `§2.2`)**:
  `isExponentiallyTight_alohaGlobalIBLaw`, `hasLDP_alohaGlobalIB`.
- **Contraction corollaries (`\eqref{619}` `J_G` & `Remark 1.2 (G)`)**:
  `contractedRate_alohaRateGIB_attempts`, `contractedRate_alohaRateGIB_attempts_of_mem`,
  `hasLDP_alohaGlobalIB_attempts`, `contractedRate_alohaRateGIB_delivered`,
  `hasLDP_alohaGlobalIB_delivered`, `contractedRate_alohaRateGIB_successSlots`,
  `hasLDP_alohaGlobalIB_successSlots`, `contractedRate_alohaRateGIB_attempts_delivered`,
  `hasLDP_alohaGlobalIB_attempts_delivered`.
- **Pointwise `Remark 1.3` counterexamples (`\eqref{LDPlimit}`)**:
  `not_ldpLimit_alohaLocalIB`, `not_ldpLimit_alohaGlobalIB_lt_one`,
  `not_ldpLimit_alohaGlobalIB_one`.

## Source correspondence

- `main.tex`, `§1.4.1` (`Theorem 1.1`,
  `\eqref{Idef}`, lines 326–335), `Remark 1.2` (`\label{rem-LDPSN}`, lines 351–359),
  `Remark 1.3` (`\label{rem-highprec}`, `\eqref{LDPlimit}`, lines 364–371), and `§2.2`
  (`lines 598–631`, `\eqref{619}`).

## Formalization Notes

- At `main.tex:364–371` (`Remark 1.3`, `\eqref{LDPlimit}`), the source claims that for arbitrary
  sequences `a_N, s_N, r_N ∈ (1/N) ℕ₀` converging to `(a, s, r)` with `0 ≤ s ≤ a ≤ b` and
  `0 ≤ r ≤ 1`, `-N⁻¹ log ℙ^{(N)}_{D,IB}(A_N = N a_N, S_N = N s_N, R_N = N r_N) → I_{D,IB}(a,s,r)`.
  Even when `0 < I_{D,IB}(a, s, r) < ∞`, finite-`N` parity/support obstructions (for `0 < p < 1`)
  and the deterministic constraint `A_N = ⌊b N⌋₊` (for `p = 1`) yield zero-probability sequences
  (`not_ldpLimit_alohaLocalIB`, `not_ldpLimit_alohaGlobalIB_lt_one`,
  `not_ldpLimit_alohaGlobalIB_one`). -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Exponential Tightness and `Theorem 1.1` for Rule `(G)` in Scenario `(IB)` -/

section GlobalIBLDP

private lemma alohaGlobalIBScaled_mem_Icc {b : ℝ} (hb : 0 ≤ b) (κ N : ℕ)
    (ω : AlohaGlobalIBConfig b N) :
    alohaGlobalIBScaled κ ω ∈ Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (b, b, 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [alohaGlobalIBScaled_def, Prod.le_def, hb]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hatt_le_m : alohaGlobalIBAttempts ω ≤ alohaParticipants b N := by
      rw [alohaGlobalIBAttempts_eq_card_true hN ω]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
    have hatt_le : (alohaGlobalIBAttempts ω : ℝ) / (N : ℝ) ≤ b :=
      (div_le_iff₀ hNpos).mpr
        ((Nat.cast_le.mpr hatt_le_m).trans (alohaParticipants_le_mul hb N))
    have hdel_le_att : alohaGlobalIBDelivered κ ω ≤ alohaGlobalIBAttempts ω := by
      rw [alohaGlobalIBDelivered_def, alohaGlobalIBAttempts_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [alohaGlobalIBSlotDelivered_def]; split_ifs <;> omega
    have hdel_le : (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ) ≤ b :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdel_le_att) hNpos.le).trans hatt_le
    have hsuc_le_N : alohaGlobalIBSuccessSlots κ ω ≤ N := by
      rw [alohaGlobalIBSuccessSlots_def]
      refine (Finset.sum_le_sum fun j _ ↦ show alohaGlobalIBSlotSuccess κ ω j ≤ 1 from by
        rw [alohaGlobalIBSlotSuccess_def]; split_ifs <;> omega).trans (by simp)
    have hsuc_le : (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).mpr (Nat.cast_le.mpr hsuc_le_N)
    simp only [alohaGlobalIBScaled_def, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by positivity, by positivity, by positivity⟩, hatt_le, hdel_le, hsuc_le⟩

/-- Exponential tightness of `(A_N, S_N, R_N) / N` under `(G, IB)`: for `0 ≤ b` and `0 ≤ p ≤ 1`,
every `alohaGlobalIBLaw b p κ N` is supported on the fixed compact box `[0, b] × [0, b] × [0,
  1]`. -/
theorem isExponentiallyTight_alohaGlobalIBLaw {b p : ℝ} (hb : 0 ≤ b) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1)
    (κ : ℕ) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaGlobalIBLaw b p κ) := by
  rw [isExponentiallyTight_def]
  intro M
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (b, b, 1)
  refine ⟨K, isCompact_Icc, ?_⟩
  have hzero : ∀ᶠ N : ℕ in atTop,
      ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (alohaGlobalIBLaw b p κ N Kᶜ) = ⊥ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hemp : (alohaGlobalIBScaled (b := b) (N := N) κ) ⁻¹' Kᶜ = ∅ := by
      ext ω; simp [K, alohaGlobalIBScaled_mem_Icc hb κ N ω]
    rw [alohaGlobalIBLaw_def,
      Measure.map_apply (measurable_of_finite _) isCompact_Icc.isClosed.measurableSet.compl,
      hemp, measure_empty, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by
        rw [NNReal.coe_inv, NNReal.coe_natCast]
        exact inv_pos.mpr (Nat.cast_pos.mpr hN)))]
  rw [limsup_congr hzero, limsup_const_bot]
  exact EReal.bot_lt_coe _

private lemma alohaRateLIB_eq_one_mul_iInf (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ × ℝ) :
    alohaRateLIB b p κ x = ((1 : ℕ) : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / ((1 : ℕ) : ℝ) ∧
          ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
            ∂(μ : Measure ℕ) = (((1 : ℕ) : ℝ))⁻¹ • x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))) := by
  rw [alohaRateLIB_def]
  simp only [Nat.cast_one, one_mul, div_one, inv_one, one_smul]
  congr 1; funext μ
  refine iInf_congr_Prop ?_ fun _ ↦ rfl
  rw [hasAlohaIBMoments_iff_integral]
  have hi₁ : Integrable (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0) (μ : Measure ℕ) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (κ : ℝ)
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs]; split_ifs with h
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h
        · simp)
  have hi₂ : Integrable (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) (μ : Measure ℕ) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun k ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hprod : ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
      ∂(μ : Measure ℕ) =
      (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂(μ : Measure ℕ),
       (μ : Measure ℕ).real (Set.Iic κ)) := by
    refine Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm ?_
    have h2 : (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
        ∂(μ : Measure ℕ)).2 = ∫ k : ℕ, (if k ≤ κ then (1 : ℝ) else 0) ∂(μ : Measure ℕ) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm
    rw [h2, show (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) =
      (Set.Iic κ).indicator (1 : ℕ → ℝ) from by ext k; simp [Set.indicator_apply],
      integral_indicator_one measurableSet_Iic]
  rw [hprod, Prod.ext_iff]

private lemma measureReal_countable_eq_tsum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Set α) :
    μ.real S = ∑' x : α, S.indicator (fun y ↦ μ.real {y}) x := by
  classical
  have hS : μ S = ∑' x : α, S.indicator (fun y ↦ μ {y}) x := by
    have h1 := congrArg (fun ν : Measure α ↦ ν S) (Measure.sum_smul_dirac μ)
    rw [← h1, Measure.sum_apply _ MeasurableSet.of_discrete]
    exact tsum_congr fun x ↦ by
      by_cases hx : x ∈ S <;>
        simp [smul_apply, Measure.dirac_apply', MeasurableSet.of_discrete, hx]
  rw [Measure.real_def, hS,
    ENNReal.tsum_toReal_eq fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, measure_ne_top]]
  exact tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, Measure.real_def]

private lemma alohaGlobalIBLaw_real_rn {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (κ : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (E : Set (ℝ × ℝ × ℝ)) (hE : MeasurableSet E) :
    (alohaGlobalIBLaw b p κ N).real E =
      ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          ((Measure.pi fun _ : Fin (1 * N) ↦
            poissonMeasure (Real.toNNReal (b * p / (1 : ℝ)))).map
            (fun z : Fin (1 * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ),
               ((N : ℝ))⁻¹ • ∑ j, (if z j ≤ κ then (z j : ℝ) else 0,
                 if z j ≤ κ then (1 : ℝ) else 0)))).real
            ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let φ : ℕ × ℕ × ℕ → ℝ × ℝ × ℝ := fun t ↦
    ((t.1 : ℝ) / (N : ℝ), (t.2.1 : ℝ) / (N : ℝ), (t.2.2 : ℝ) / (N : ℝ))
  let μ_G : Measure (ℕ × ℕ × ℕ) := (alohaGlobalIBMeasure b p N).map fun ω ↦
    (alohaGlobalIBAttempts ω, alohaGlobalIBDelivered κ ω, alohaGlobalIBSuccessSlots κ ω)
  let μ_P : Measure (ℕ × ℕ × ℕ) :=
    (Measure.pi fun _ : Fin N ↦ poissonMeasure (Real.toNNReal (b * p))).map fun z ↦
      (∑ j, z j, ∑ j, if z j ≤ κ then z j else 0, ∑ j, if z j ≤ κ then 1 else 0)
  let Q₁ : Measure (ℝ × ℝ × ℝ) :=
    (Measure.pi fun _ : Fin (1 * N) ↦ poissonMeasure (Real.toNNReal (b * p / (1 : ℝ)))).map
      (fun z : Fin (1 * N) → ℕ ↦
        ((∑ j, (z j : ℝ)) / (N : ℝ),
         ((N : ℝ))⁻¹ • ∑ j, (if z j ≤ κ then (z j : ℝ) else 0,
           if z j ≤ κ then (1 : ℝ) else 0)))
  have hP_eq : alohaGlobalIBLaw b p κ N = μ_G.map φ := by
    rw [alohaGlobalIBLaw_def, Measure.map_map (measurable_of_countable φ) (measurable_of_finite _)]
    congr 1; funext ω; simp [φ, alohaGlobalIBScaled_def]
  have hQ_eq : Q₁ = μ_P.map φ := by
    let e : Fin N ≃ Fin (1 * N) := (Fin.castOrderIso (one_mul N)).symm.toEquiv
    have hpi : (Measure.pi fun _ : Fin (1 * N) ↦
        poissonMeasure (Real.toNNReal (b * p / (1 : ℝ)))).map (fun z j ↦ z (e j)) =
        Measure.pi fun _ : Fin N ↦ poissonMeasure (Real.toNNReal (b * p)) := by
      simpa [div_one] using
        ((iIndepFun_pi fun _ ↦ aemeasurable_id).precomp e.injective).hasLaw_pi (fun j ↦
          (measurePreserving_eval (fun _ : Fin (1 * N) ↦
            poissonMeasure (Real.toNNReal (b * p / (1 : ℝ)))) (e j)).hasLaw) |>.map_eq
    rw [Measure.map_map (measurable_of_countable φ) (measurable_of_countable _), ← hpi,
      Measure.map_map ((measurable_of_countable φ).comp (measurable_of_countable _))
        (measurable_of_countable _)]
    dsimp only [Q₁]
    congr 1; funext z
    ext
    · simp only [Function.comp_def, φ, div_eq_inv_mul]
      rw [← Nat.cast_sum, Equiv.sum_comp e z]
    · simp only [Function.comp_def, φ, Prod.smul_fst, smul_eq_mul, Prod.fst_sum, div_eq_inv_mul]
      congr 1; rw [Nat.cast_sum]
      refine (Equiv.sum_comp e (fun i ↦ if z i ≤ κ then (z i : ℝ) else 0)).symm.trans ?_
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    · simp only [Function.comp_def, φ, Prod.smul_snd, smul_eq_mul, Prod.snd_sum, div_eq_inv_mul]
      congr 1; rw [Nat.cast_sum]
      refine (Equiv.sum_comp e (fun i ↦ if z i ≤ κ then (1 : ℝ) else 0)).symm.trans ?_
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  let wt : ℕ → ℝ := fun a ↦
    (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
      (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}
  have hsingle : ∀ t : ℕ × ℕ × ℕ, μ_G.real {t} = wt t.1 * μ_P.real {t} := by
    intro ⟨a, s, r⟩
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      ← Measure.real_def, ← Measure.real_def]
    have hG_pre : (fun ω : AlohaGlobalIBConfig b N ↦
        (alohaGlobalIBAttempts ω, alohaGlobalIBDelivered κ ω, alohaGlobalIBSuccessSlots κ ω)) ⁻¹'
        {(a, s, r)} = {ω | alohaGlobalIBAttempts ω = a ∧ alohaGlobalIBDelivered κ ω = s ∧
          alohaGlobalIBSuccessSlots κ ω = r} := by
      ext ω; simp [Prod.ext_iff]
    have hP_pre : (fun z : Fin N → ℕ ↦
        (∑ j, z j, ∑ j, if z j ≤ κ then z j else 0, ∑ j, if z j ≤ κ then 1 else 0)) ⁻¹'
        {(a, s, r)} = {z : Fin N → ℕ | ∑ j, z j = a ∧
          (∑ j, if z j ≤ κ then z j else 0) = s ∧ (∑ j, if z j ≤ κ then 1 else 0) = r} := by
      ext z; simp [Prod.ext_iff]
    rw [hG_pre, hP_pre]
    exact alohaGlobalIBMeasure_count_eq_bin_div_poisson_mul_pi_poisson hb hp₀ (κ := κ) hN a s r
  have hwt_sum : ∀ a' : ℕ, wt a' = ∑ a ∈ Finset.Iic (alohaParticipants b N),
      if a' = a then wt a else 0 := by
    intro a'
    by_cases ha' : a' ≤ alohaParticipants b N
    · rw [Finset.sum_eq_single a' (fun a _ hne ↦ by simp [Ne.symm hne])
        (fun hm ↦ absurd (Finset.mem_Iic.mpr ha') hm), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun a ha ↦ by
        have : a' ≠ a := fun h ↦ ha' (h ▸ Finset.mem_Iic.mp ha)
        simp [this]]
      simp [wt, binomial_real_singleton, Nat.choose_eq_zero_of_lt (not_le.mp ha')]
  have hsumm_P : Summable fun t : ℕ × ℕ × ℕ ↦ μ_P.real {t} := by
    have hsum_single : (∑' t : ℕ × ℕ × ℕ, μ_P {t}) = μ_P Set.univ := by
      simpa [smul_apply] using
        (Measure.sum_apply (fun t : ℕ × ℕ × ℕ ↦ μ_P {t} • Measure.dirac t)
          MeasurableSet.univ).symm.trans
          (congrArg (fun ν : Measure (ℕ × ℕ × ℕ) ↦ ν Set.univ) (Measure.sum_smul_dirac μ_P))
    exact ENNReal.summable_toReal (hsum_single ▸ measure_ne_top μ_P Set.univ)
  have hiff : ∀ (a : ℕ) (t : ℕ × ℕ × ℕ),
      t ∈ φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) ↔
        t.1 = a ∧ t ∈ φ ⁻¹' E := by
    intro a t
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, φ]
    rw [div_left_inj₀ hNpos.ne', Nat.cast_inj]
  classical
  rw [hP_eq, Measure.real_def, Measure.map_apply (measurable_of_countable φ) hE,
    ← Measure.real_def, measureReal_countable_eq_tsum μ_G (φ ⁻¹' E)]
  have hterm_eq : ∀ t : ℕ × ℕ × ℕ,
      (φ ⁻¹' E).indicator (fun y ↦ μ_G.real {y}) t =
        ∑ a ∈ Finset.Iic (alohaParticipants b N),
          wt a * (φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E)).indicator
            (fun y ↦ μ_P.real {y}) t := by
    intro t
    by_cases htE : t ∈ φ ⁻¹' E
    · rw [Set.indicator_of_mem htE, hsingle t, hwt_sum t.1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hta : t.1 = a
      · have hmem : t ∈ φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) :=
          (hiff a t).mpr ⟨hta, htE⟩
        rw [ite_eq_left hta, Set.indicator_of_mem hmem]
      · have hnmem : t ∉ φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) :=
          fun h ↦ hta ((hiff a t).mp h).1
        rw [ite_eq_right hta, Set.indicator_of_notMem hnmem, zero_mul, mul_zero]
    · rw [Set.indicator_of_notMem htE]
      symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnmem : t ∉ φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) :=
        fun h ↦ htE ((hiff a t).mp h).2
      rw [Set.indicator_of_notMem hnmem, mul_zero]
  simp_rw [hterm_eq]
  rw [Summable.tsum_finsetSum fun a _ ↦ (hsumm_P.mul_left (wt a + 1)).of_nonneg_of_le
    (fun t ↦ by
      have hwt_nn : 0 ≤ wt a := div_nonneg measureReal_nonneg measureReal_nonneg
      by_cases ht : t ∈ φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E)
      · rw [Set.indicator_of_mem ht]; exact mul_nonneg hwt_nn measureReal_nonneg
      · rw [Set.indicator_of_notMem ht, mul_zero])
    (fun t ↦ by
      have hwt_nn : 0 ≤ wt a := div_nonneg measureReal_nonneg measureReal_nonneg
      by_cases ht : t ∈ φ ⁻¹' ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E)
      · rw [Set.indicator_of_mem ht]
        exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      · rw [Set.indicator_of_notMem ht, mul_zero]
        exact mul_nonneg (by linarith) measureReal_nonneg)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tsum_mul_left]
  congr 1
  have hmeas_int : MeasurableSet ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) :=
    (isClosed_eq continuous_fst continuous_const).measurableSet.inter hE
  change _ = Q₁.real ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E)
  rw [hQ_eq, Measure.real_def, Measure.map_apply (measurable_of_countable φ) hmeas_int,
    ← Measure.real_def, measureReal_countable_eq_tsum μ_P _]

/-- Large deviation principle (`Theorem 1.1` for rule `(G)`): `(A_N, S_N, R_N) / N` satisfies
`HasLDP` along `atTop` at speed `N⁻¹` with good rate function `alohaRateGIB b p κ` for all
`0 < b` and `0 < p ≤ 1`. -/
theorem hasLDP_alohaGlobalIB {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaGlobalIBLaw b p κ) (alohaRateGIB b p κ) := by
  let w : ℕ → ℝ × ℝ := fun k ↦ (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
  have hwB : ∀ k, ‖w k‖ ≤ (κ : ℝ) + 1 := fun k ↦ by
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · dsimp [w]; split_ifs with h
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        linarith [show (k : ℝ) ≤ (κ : ℝ) by exact_mod_cast h]
      · rw [abs_zero]; positivity
    · dsimp [w]; split_ifs
      · rw [abs_one]; linarith [show (0 : ℝ) ≤ (κ : ℝ) by positivity]
      · rw [abs_zero]; positivity
  have hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ)) :=
    continuous_integral_discrete_bounded_prod _ _ (B := (κ : ℝ) + 1) (by positivity)
      (fun k ↦ by simpa [w, Real.norm_eq_abs] using (le_max_left _ _).trans (hwB k))
      (fun k ↦ by simpa [w, Real.norm_eq_abs] using (le_max_right _ _).trans (hwB k))
  have hQ_add1 :=
    (hasLDP_pi_poisson_feature (le_rfl : 1 ≤ 1) (b * p) w (measurable_of_countable w) hw_cont).1
  let Q : ℕ → Measure (ℝ × ℝ × ℝ) := fun N ↦
    (Measure.pi fun _ : Fin (1 * N) ↦
      poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
      (fun z : Fin (1 * N) → ℕ ↦
        ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))
  have hQ_add1' : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ Q (n + 1)) (alohaRateLIB b p κ) := by
    have hQ_law : (fun n : ℕ ↦ Q (n + 1)) = fun n ↦
        (Measure.pi fun _ : Fin (1 * (n + 1)) ↦ poissonMeasure (Real.toNNReal (b * p))).map
          (fun z : Fin (1 * (n + 1)) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (n + 1 : ℝ), ((n + 1 : ℝ))⁻¹ • ∑ j, w (z j))) := by
      funext n; dsimp only [Q]; simp only [Nat.cast_one, div_one, Nat.cast_add]
    have hQ_rate : alohaRateLIB b p κ = fun x : ℝ × ℝ × ℝ ↦ ((1 : ℕ) : ℝ≥0∞) *
        ⨅ (μ : ProbabilityMeasure ℕ)
          (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
            ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / ((1 : ℕ) : ℝ) ∧
            ∫ k, w k ∂(μ : Measure ℕ) = (((1 : ℕ) : ℝ))⁻¹ • x.2),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := by
      funext x; simpa [w] using alohaRateLIB_eq_one_mul_iInf b p κ x
    rw [hQ_law, hQ_rate]
    exact hQ_add1
  have hQ_N : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) Q (alohaRateLIB b p κ) :=
    hasLDP_nat_of_add_one hQ_add1'
  have hres := hasLDP_globalAloha_of_rn hb hp₀ hp₁ (le_rfl : 1 ≤ 1) w (by positivity) hwB
    (alohaGlobalIBLaw b p κ) (alohaRateLIB b p κ)
    (fun x ↦ by simpa [w] using alohaRateLIB_eq_one_mul_iInf b p κ x)
    hQ_N (fun N hN E hE ↦ by simpa [w] using alohaGlobalIBLaw_real_rn hb hp₀ κ hN E hE)
    (isExponentiallyTight_alohaGlobalIBLaw hb.le hp₀.le hp₁ κ)
  rw [show alohaRateGIB b p κ = fun x ↦ alohaRateLIB b p κ x + alohaGlobalExcess b p x.1 from
    funext fun _ ↦ alohaRateGIB_def]
  exact hres

end GlobalIBLDP

/-! ### 2. Contraction Corollaries (`\eqref{619}` `J_G` and `Remark 1.2 (G)`) -/

section GlobalIBContractions

private lemma iInf₂_add_const {α : Type*} (P : α → Prop) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    (⨅ x, ⨅ (_ : P x), (f x + c)) = (⨅ x, ⨅ (_ : P x), f x) + c := by
  rcases eq_top_or_lt_top c with rfl | hc
  · simp only [add_top]
    exact le_antisymm le_top (le_iInf fun _ ↦ le_iInf fun _ ↦ le_top)
  · by_cases hP : ∃ x, P x
    · lift c to ℝ≥0 using hc.ne
      refine le_antisymm ?_ ?_
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
        have hlt : (⨅ x, ⨅ (_ : P x), f x) < (⨅ x, ⨅ (_ : P x), f x) + (ε : ℝ≥0∞) :=
          ENNReal.lt_add_right
            (fun h ↦ by simp [h] at htop) (ENNReal.coe_pos.mpr hε).ne'
        obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hxP, hx⟩ := iInf_lt_iff.mp hx
        refine le_trans (iInf₂_le x hxP) ?_
        calc f x + (c : ℝ≥0∞) ≤ ((⨅ y, ⨅ (_ : P y), f y) + (ε : ℝ≥0∞)) + (c : ℝ≥0∞) :=
              add_le_add hx.le le_rfl
          _ = ((⨅ y, ⨅ (_ : P y), f y) + (c : ℝ≥0∞)) + (ε : ℝ≥0∞) := by ac_rfl
      · refine le_iInf₂ fun x hxP ↦ add_le_add (iInf₂_le x hxP) le_rfl
    · push Not at hP
      simp [hP]

private lemma alohaAttemptRateLocal_nonneg {b p a : ℝ} (hb : 0 < b) (hp : 0 < p) (ha₀ : 0 ≤ a) :
    0 ≤ alohaAttemptRateLocal b p a := by
  rcases ha₀.eq_or_lt with rfl | ha
  · rw [alohaAttemptRateLocal_def]
    simp only [sub_zero, zero_div, Real.log_zero, mul_zero, add_zero]
    exact mul_nonneg hp.le hb.le
  · rw [alohaAttemptRateLocal_def]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp hb) ha)
    rw [Real.log_div (mul_pos hp hb).ne' ha.ne'] at hlog
    rw [Real.log_div ha.ne' (mul_pos hp hb).ne']
    have hmul := mul_le_mul_of_nonneg_left hlog ha.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at hmul
    linarith

private lemma alohaAttemptRateLocal_add_excessReal_eq_global {b p a : ℝ} (hb : 0 < b)
    (hp₀ : 0 < p) (hp₁ : p < 1) (ha₀ : 0 ≤ a) (hab : a ≤ b) :
    alohaAttemptRateLocal b p a + alohaGlobalExcessReal b p a = alohaAttemptRateGlobal b p a := by
  rcases ha₀.eq_or_lt with rfl | ha_pos
  · rw [alohaAttemptRateLocal_def, alohaGlobalExcessReal_def, alohaAttemptRateGlobal_def]
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, zero_add, one_div]
    rw [Real.log_inv, Real.log_div hb.ne' (sub_pos.mpr hp₁).ne']
    ring
  · rcases hab.eq_or_lt with rfl | ha_lt
    · rw [alohaAttemptRateLocal_def, alohaGlobalExcessReal_def, alohaAttemptRateGlobal_def]
      simp only [div_self hb.ne', sub_self, zero_div, Real.log_zero, mul_zero, zero_add]
      rw [Real.log_div hb.ne' (mul_pos hp₀ hb).ne', Real.log_mul hp₀.ne' hb.ne',
        Real.log_div hb.ne' hp₀.ne']
      ring
    · linarith [alohaAttemptRateGlobal_sub_alohaAttemptRateLocal hb hp₀ hp₁ ha_pos ha_lt]

/-- Contraction identity (`\eqref{619}`) for `A_N / N` under rule `(G)`. -/
theorem contractedRate_alohaRateGIB_attempts {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) (a : ℝ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.1) (alohaRateGIB b p κ) a =
      if a < 0 then ∞ else
        ENNReal.ofReal (alohaAttemptRateLocal b p a) + alohaGlobalExcess b p a := by
  rw [contractedRate_apply]
  have hcongr : (⨅ x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.1) ⁻¹' {a}, alohaRateGIB b p κ x) =
      ⨅ x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.1) ⁻¹' {a},
        (alohaRateLIB b p κ x + alohaGlobalExcess b p a) := by
    refine iInf_congr fun x ↦ iInf_congr fun hx ↦ ?_
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateGIB_def, hx]
  rw [hcongr, iInf₂_add_const, ← contractedRate_apply,
    contractedRate_alohaRateLIB_attempts hb hp κ a]
  split_ifs <;> simp

/-- Explicit formula `\eqref{619}` for the contracted attempt-count rate `J_G(a)` on `[0, b]`
when `0 < p < 1`. -/
theorem contractedRate_alohaRateGIB_attempts_of_mem {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (ha₀ : 0 ≤ a) (hab : a ≤ b) (κ : ℕ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.1) (alohaRateGIB b p κ) a =
      ENNReal.ofReal (alohaAttemptRateGlobal b p a) := by
  rw [contractedRate_alohaRateGIB_attempts hb hp₀ κ a, ite_eq_right (not_lt.mpr ha₀),
    alohaGlobalExcess_of_mem ha₀ hab hp₁.ne, ← alohaGlobalExcessReal_def,
    ← ENNReal.ofReal_add (alohaAttemptRateLocal_nonneg hb hp₀ ha₀)
      (by
        by_cases hne : a = b * p
        · subst hne; rw [alohaGlobalExcessReal_def, mul_div_cancel_left₀ _ hb.ne',
            div_self (sub_pos.mpr hp₁).ne', Real.log_one, mul_zero, zero_add, sub_self]
        · exact (alohaGlobalExcessReal_pos hb hp₀ hp₁ ha₀ hab hne).le),
    alohaAttemptRateLocal_add_excessReal_eq_global hb hp₀ hp₁ ha₀ hab]

/-- Contraction-principle LDP (`\eqref{619}`) for `A_N / N` under `alohaGlobalIBMeasure b p N`. -/
theorem hasLDP_alohaGlobalIB_attempts {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦ (alohaGlobalIBAttempts ω : ℝ) / (N : ℝ))
      (fun a ↦ if a < 0 then ∞ else
        ENNReal.ofReal (alohaAttemptRateLocal b p a) + alohaGlobalExcess b p a) := by
  have hmap : (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
      (alohaGlobalIBAttempts ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaGlobalIBLaw b p κ N).map (fun x : ℝ × ℝ × ℝ ↦ x.1) := by
    funext N; rw [alohaGlobalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ ↦ x.1) (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaGlobalIBScaled_fst]
  rw [hmap, ← funext (contractedRate_alohaRateGIB_attempts hb hp₀ κ)]
  exact (hasLDP_alohaGlobalIB hb hp₀ hp₁ κ).map
    (isGoodRateFunction_alohaRateGIB hb.le p κ) continuous_fst

private lemma integrable_natCast_of_klDiv_poisson_ne_top (μ : ProbabilityMeasure ℕ) (r : ℝ≥0)
    (hkl : klDiv (μ : Measure ℕ) (poissonMeasure r) ≠ ∞) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) := by
  lift klDiv (μ : Measure ℕ) (poissonMeasure r) to ℝ≥0 using hkl with A hA
  have hexp1 : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp 1)).summable.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) 1]
  let Z : ℝ := ∫ k : ℕ, Real.exp (1 * (k : ℝ)) ∂(poissonMeasure r)
  have hlint : ∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂(μ : Measure ℕ) ≤
      ENNReal.ofReal ((A : ℝ) + Real.log Z) := by
    have hsup : (fun k : ℕ ↦ ENNReal.ofReal (k : ℝ)) =
        fun k : ℕ ↦ ⨆ m : ℕ, ENNReal.ofReal (min (k : ℝ) (m : ℝ)) := by
      ext k; exact le_antisymm (le_iSup_of_le k (by simp))
        (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    rw [hsup, lintegral_iSup (f := fun (m k : ℕ) ↦ ENNReal.ofReal (min (k : ℝ) (m : ℝ)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_of_countable _))
      (fun _ _ hmn _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
    refine iSup_le fun m ↦ ?_
    have hf : Integrable (fun k : ℕ ↦ min (k : ℝ) (m : ℝ)) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (Nat.cast_nonneg m))]
          exact min_le_right _ _)
    have hef : Integrable (fun k : ℕ ↦ Real.exp (min (k : ℝ) (m : ℝ))) (poissonMeasure r) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp (m : ℝ))
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (min_le_right _ _))
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef
    rw [← hA, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff A.coe_nonneg] at hdv
    have hZ_dom := integral_mono hef hexp1 fun k ↦ Real.exp_le_exp.mpr (by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Eventually.of_forall fun k ↦ le_min (Nat.cast_nonneg k) (Nat.cast_nonneg m))]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_log (integral_exp_pos hef) hZ_dom])
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun k : ℕ ↦ (‖(k : ℝ)‖ₑ : ℝ≥0∞)) =
    fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from funext fun k ↦ Real.eNorm_eq_ofReal (Nat.cast_nonneg k)]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

/-- Contraction identity (`Remark 1.2 (G)`) for `S_N / N` under rule `(G)`. -/
theorem contractedRate_alohaRateGIB_delivered (b p : ℝ) (κ : ℕ) (s : ℝ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (alohaRateGIB b p κ) s =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
          alohaGlobalExcess b p (∫ k, (k : ℝ) ∂(μ : Measure ℕ)) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμs ↦ ?_
    rcases eq_top_or_lt_top
        (klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) with htop | hfin
    · simp [htop]
    have hu_int := integrable_natCast_of_klDiv_poisson_ne_top μ _ hfin.ne
    let x : ℝ × ℝ × ℝ := (∫ k, (k : ℝ) ∂(μ : Measure ℕ), s,
      ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k})
    have hx_mom : HasAlohaIBMoments κ μ x := hasAlohaIBMoments_iff.mpr ⟨hu_int, rfl, hμs, rfl⟩
    refine (biInf_le (alohaRateGIB b p κ)
      (show x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.2.1) ⁻¹' {s} from rfl)).trans ?_
    rw [alohaRateGIB_def, alohaRateLIB_def]
    exact add_le_add (iInf₂_le μ hx_mom) le_rfl
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateGIB_def, alohaRateLIB_def]
    conv_rhs => rw [← iInf₂_add_const (α := ProbabilityMeasure ℕ)]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    rw [← hμ.2.1]
    exact iInf₂_le μ (hμ.2.2.1.trans hx)

/-- Contraction-principle LDP (`Remark 1.2 (G)`) for `S_N / N` under rule `(G)`. -/
theorem hasLDP_alohaGlobalIB_delivered {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
        (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ))
      (fun s ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = s),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
          alohaGlobalExcess b p (∫ k, (k : ℝ) ∂(μ : Measure ℕ))) := by
  have hmap : (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
      (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaGlobalIBLaw b p κ N).map (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := by
    funext N; rw [alohaGlobalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.1) (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaGlobalIBScaled_snd_fst]
  rw [hmap, ← funext (contractedRate_alohaRateGIB_delivered b p κ)]
  exact (hasLDP_alohaGlobalIB hb hp₀ hp₁ κ).map (isGoodRateFunction_alohaRateGIB hb.le p κ)
    (continuous_fst.comp continuous_snd)

/-- Contraction identity (`Remark 1.2 (G)`) for `R_N / N` under rule `(G)`. -/
theorem contractedRate_alohaRateGIB_successSlots (b p : ℝ) (κ : ℕ) (r : ℝ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (alohaRateGIB b p κ) r =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
          alohaGlobalExcess b p (∫ k, (k : ℝ) ∂(μ : Measure ℕ)) := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμr ↦ ?_
    rcases eq_top_or_lt_top
        (klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))) with htop | hfin
    · simp [htop]
    have hu_int := integrable_natCast_of_klDiv_poisson_ne_top μ _ hfin.ne
    let x : ℝ × ℝ × ℝ := (∫ k, (k : ℝ) ∂(μ : Measure ℕ),
      ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}, r)
    have hx_mom : HasAlohaIBMoments κ μ x := hasAlohaIBMoments_iff.mpr ⟨hu_int, rfl, rfl, hμr⟩
    refine (biInf_le (alohaRateGIB b p κ)
      (show x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.2.2) ⁻¹' {r} from rfl)).trans ?_
    rw [alohaRateGIB_def, alohaRateLIB_def]
    exact add_le_add (iInf₂_le μ hx_mom) le_rfl
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateGIB_def, alohaRateLIB_def]
    conv_rhs => rw [← iInf₂_add_const (α := ProbabilityMeasure ℕ)]
    refine le_iInf₂ fun μ hμ ↦ ?_
    rw [hasAlohaIBMoments_iff] at hμ
    rw [← hμ.2.1]
    exact iInf₂_le μ (hμ.2.2.2.trans hx)

/-- Contraction-principle LDP (`Remark 1.2 (G)`) for `R_N / N` under rule `(G)`. -/
theorem hasLDP_alohaGlobalIB_successSlots {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
        (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ))
      (fun r ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = r),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
          alohaGlobalExcess b p (∫ k, (k : ℝ) ∂(μ : Measure ℕ))) := by
  have hmap : (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
      (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaGlobalIBLaw b p κ N).map (fun x : ℝ × ℝ × ℝ ↦ x.2.2) := by
    funext N; rw [alohaGlobalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ ↦ x.2.2) (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaGlobalIBScaled_snd_snd]
  rw [hmap, ← funext (contractedRate_alohaRateGIB_successSlots b p κ)]
  exact (hasLDP_alohaGlobalIB hb hp₀ hp₁ κ).map (isGoodRateFunction_alohaRateGIB hb.le p κ)
    (continuous_snd.comp continuous_snd)

/-- Contraction identity (`Remark 1.2 (G)`) for `(A_N, S_N) / N` under rule `(G)`. -/
theorem contractedRate_alohaRateGIB_attempts_delivered (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ) :
    contractedRate (fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1)) (alohaRateGIB b p κ) x =
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
          alohaGlobalExcess b p x.1 := by
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ ⟨hu_int, hμ1, hμ2⟩ ↦ ?_
    let y : ℝ × ℝ × ℝ := (x.1, x.2, ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k})
    have hy_mom : HasAlohaIBMoments κ μ y := hasAlohaIBMoments_iff.mpr ⟨hu_int, hμ1, hμ2, rfl⟩
    refine (biInf_le (alohaRateGIB b p κ)
      (show y ∈ (fun z : ℝ × ℝ × ℝ ↦ (z.1, z.2.1)) ⁻¹' {x} from Prod.ext rfl rfl)).trans ?_
    rw [alohaRateGIB_def, alohaRateLIB_def]
    exact add_le_add (iInf₂_le μ hy_mom) le_rfl
  · refine le_iInf₂ fun y hy ↦ ?_
    simp only [mem_preimage, mem_singleton_iff, Prod.ext_iff] at hy
    rw [alohaRateGIB_def, alohaRateLIB_def, hy.1, iInf₂_add_const (α := ProbabilityMeasure ℕ)]
    refine add_le_add (le_iInf₂ fun μ hμ ↦ ?_) le_rfl
    rw [hasAlohaIBMoments_iff] at hμ
    exact iInf₂_le μ ⟨hμ.1, hμ.2.1.trans hy.1, hμ.2.2.1.trans hy.2⟩

/-- Contraction-principle LDP (`Remark 1.2 (G)`) for `(A_N, S_N) / N` under rule `(G)`. -/
theorem hasLDP_alohaGlobalIB_attempts_delivered {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
        ((alohaGlobalIBAttempts ω : ℝ) / (N : ℝ), (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ)))
      (fun x ↦ ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
          (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) +
          alohaGlobalExcess b p x.1) := by
  have hmap : (fun N ↦ (alohaGlobalIBMeasure b p N).map fun ω ↦
      ((alohaGlobalIBAttempts ω : ℝ) / (N : ℝ), (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ))) =
      fun N ↦ (alohaGlobalIBLaw b p κ N).map (fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1)) := by
    funext N; rw [alohaGlobalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun y : ℝ × ℝ × ℝ ↦ (y.1, y.2.1))
        (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaGlobalIBScaled_fst, alohaGlobalIBScaled_snd_fst]
  rw [hmap, ← funext (contractedRate_alohaRateGIB_attempts_delivered b p κ)]
  exact (hasLDP_alohaGlobalIB hb hp₀ hp₁ κ).map (isGoodRateFunction_alohaRateGIB hb.le p κ)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

end GlobalIBContractions

/-! ### 3. Pointwise `Remark 1.3` (`\eqref{LDPlimit}`) Counterexamples -/

section Remark13Counterexamples

private lemma klDiv_dirac_poisson {r : ℝ≥0} (hr : 0 < r) (m : ℕ) :
    klDiv (Measure.dirac m) (poissonMeasure r) =
      ENNReal.ofReal (-Real.log ((poissonMeasure r).real {m})) := by
  have hpoi : poissonMeasure r {m} ≠ 0 := fun h0 ↦
    (poissonMeasure_real_singleton_pos m hr).ne' (by simp [Measure.real, h0])
  have hac : Measure.dirac m ≪ poissonMeasure r := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    by_cases hm : m ∈ s
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hm) hs) hpoi
    · simp [hm]
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac, probReal_univ,
    probReal_univ, add_sub_cancel_right,
    Measure.llr_eq_log_real_div_real_singleton _ _ m hpoi (measure_ne_top _ _)]
  simp [Measure.real, Real.log_inv]

private lemma alohaRateLIB_eval_one_one_one :
    alohaRateLIB 2 (1 / 2) 1 (1, 1, 1) = ENNReal.ofReal 1 := by
  have hr : Real.toNNReal (2 * (1 / 2 : ℝ)) = 1 := by ext; norm_num
  rw [alohaRateLIB_def, hr]
  refine le_antisymm ?_ ?_
  · let μ₁ : ProbabilityMeasure ℕ := (Measure.dirac 1).toProbabilityMeasure
    have hmom : HasAlohaIBMoments 1 μ₁ (1, 1, 1) := by
      rw [hasAlohaIBMoments_iff, Measure.coe_toProbabilityMeasure]
      refine ⟨integrable_dirac (by simp), by simp, ?_, ?_⟩ <;>
        simp [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Measure.real]
    refine (iInf₂_le μ₁ hmom).trans ?_
    rw [Measure.coe_toProbabilityMeasure, klDiv_dirac_poisson zero_lt_one 1,
      poissonMeasure_real_singleton]
    simp [Real.log_exp]
  · refine le_iInf₂ fun μ hmom ↦ ?_
    rw [hasAlohaIBMoments_iff] at hmom
    have h1 : (μ : Measure ℕ).real {1} = 1 := by
      have hs := hmom.2.2.1
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_one] at hs
      simpa using hs
    have hdirac : (μ : Measure ℕ) = Measure.dirac 1 := by
      have hm1 : (μ : Measure ℕ) {1} = 1 := by
        rw [Measure.real_def] at h1
        exact (ENNReal.toReal_eq_one_iff _).mp h1
      have hcompl : (μ : Measure ℕ) {1}ᶜ = 0 := by
        have htot := measure_add_measure_compl (μ := (μ : Measure ℕ)) (measurableSet_singleton 1)
        rw [hm1, measure_univ] at htot
        exact nonpos_iff_eq_zero.mp
          ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (htot.le.trans_eq (add_zero 1).symm))
      refine Measure.ext_of_singleton fun k ↦ ?_
      by_cases hk : k = 1
      · subst hk; simp [hm1]
      · simp [hk,
          measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_compl hk)) hcompl]
    rw [hdirac, klDiv_dirac_poisson zero_lt_one 1, poissonMeasure_real_singleton]
    simp [Real.log_exp]

private lemma alohaRateLIB_eval_two_zero_zero :
    alohaRateLIB 2 1 1 (2, 0, 0) =
      ENNReal.ofReal (-Real.log ((poissonMeasure 2).real {2})) := by
  have hr : Real.toNNReal (2 * (1 : ℝ)) = 2 := by ext; norm_num
  rw [alohaRateLIB_def, hr]
  refine le_antisymm ?_ ?_
  · let μ₂ : ProbabilityMeasure ℕ := (Measure.dirac 2).toProbabilityMeasure
    have hmom : HasAlohaIBMoments 1 μ₂ (2, 0, 0) := by
      rw [hasAlohaIBMoments_iff, Measure.coe_toProbabilityMeasure]
      refine ⟨integrable_dirac (by simp), by simp, ?_, ?_⟩ <;>
        simp [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Measure.real]
    exact (iInf₂_le μ₂ hmom).trans
      (by rw [Measure.coe_toProbabilityMeasure, klDiv_dirac_poisson (by positivity) 2])
  · refine le_iInf₂ fun μ hmom ↦ ?_
    rw [hasAlohaIBMoments_iff] at hmom
    have h01 : (μ : Measure ℕ) {0} = 0 ∧ (μ : Measure ℕ) {1} = 0 := by
      have hr_sum := hmom.2.2.2
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_one] at hr_sum
      dsimp only at hr_sum
      have h0 : (μ : Measure ℕ).real {0} = 0 := by
        linarith [measureReal_nonneg (μ := (μ : Measure ℕ)) (s := {0}),
          measureReal_nonneg (μ := (μ : Measure ℕ)) (s := {1})]
      have h1 : (μ : Measure ℕ).real {1} = 0 := by linarith
      exact ⟨((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _),
        ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right (measure_ne_top _ _)⟩
    have hae : 0 ≤ᵐ[(μ : Measure ℕ)] fun k : ℕ ↦ (k : ℝ) - 2 := by
      rw [Filter.EventuallyLE, ae_iff]
      have hsub : {k : ℕ | ¬ (0 ≤ (k : ℝ) - 2)} ⊆ ({0} : Set ℕ) ∪ {1} := by
        intro k hk; simp only [Set.mem_ofPred_eq, not_le, Set.mem_union,
          Set.mem_singleton_iff] at hk ⊢
        have : k < 2 := by exact_mod_cast (sub_lt_zero.mp hk)
        omega
      exact measure_mono_null hsub (measure_union_null h01.1 h01.2)
    have hint0 : ∫ k : ℕ, ((k : ℝ) - 2) ∂(μ : Measure ℕ) = 0 := by
      rw [integral_sub hmom.1 (integrable_const (2 : ℝ)), hmom.2.1, integral_const, probReal_univ]
      norm_num
    have hae_eq :=
      (integral_eq_zero_iff_of_nonneg_ae hae (hmom.1.sub (integrable_const _))).mp hint0
    have hdirac : (μ : Measure ℕ) = Measure.dirac 2 := by
      have hsing : ∀ k : ℕ, k ≠ 2 → (μ : Measure ℕ) {k} = 0 := fun k hk ↦ by
        by_contra hne
        have hmem : k ∈ {x : ℕ | (x : ℝ) - 2 ≠ 0} := by
          simp only [Set.mem_ofPred_eq, sub_ne_zero]; exact_mod_cast hk
        exact hne (measure_mono_null (Set.singleton_subset_iff.mpr hmem) hae_eq)
      have hcompl : (μ : Measure ℕ) {2}ᶜ = 0 := by
        rw [← Measure.sum_smul_dirac (μ : Measure ℕ),
          Measure.sum_apply _ (measurableSet_singleton 2).compl, tsum_eq_zero_iff]
        intro k; by_cases hk : k = 2 <;> simp [hk, hsing k]
      have hm2 : (μ : Measure ℕ) {2} = 1 := by
        have htot := measure_add_measure_compl (μ := (μ : Measure ℕ)) (measurableSet_singleton 2)
        rw [hcompl, add_zero, measure_univ] at htot; exact htot
      refine Measure.ext_of_singleton fun k ↦ ?_
      by_cases hk : k = 2
      · subst hk; simp [hm2]
      · simp [hk, hsing k hk]
    rw [hdirac, klDiv_dirac_poisson (by positivity) 2]

private lemma sum_eq_card_imp_sum_le_card {ι : Type*} [Fintype ι] (c : ι → ℕ)
    (hR : (∑ j : ι, if c j ≤ 1 then (1 : ℕ) else 0) = Fintype.card ι) :
    (∑ j : ι, c j) ≤ Fintype.card ι := by
  have hle : ∀ j : ι, c j ≤ 1 := by
    intro j; by_contra hgt
    have hlt : (∑ i : ι, if c i ≤ 1 then (1 : ℕ) else 0) < ∑ _ : ι, (1 : ℕ) :=
      Finset.sum_lt_sum (fun i _ ↦ by split_ifs <;> omega)
        ⟨j, Finset.mem_univ j, by simp [hgt]⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
    omega
  exact (Finset.sum_le_sum fun j _ ↦ hle j).trans (by simp)

private lemma tendsto_nat_add_const_div_nat (c : ℕ) :
    Tendsto (fun N : ℕ ↦ ((c * N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (c : ℝ)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (c : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (c : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  push_cast; field_simp

private lemma tendsto_nat_div_nat_one :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / (N : ℝ)) atTop (𝓝 (1 : ℝ)) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hN ↦
    div_self (Nat.cast_pos.mpr hN).ne'

/-- Explicit counterexample refuting the literal pointwise limit `\eqref{LDPlimit}` of
`Remark 1.3` (`main.tex:364–371`) under `(L, IB)`: at `b = 2`, `p = 1 / 2`, `κ = 1`,
`(a, s, r) = (1, 1, 1)` (where `0 < I_{L,IB}(1, 1, 1) = 1 < ∞`), taking `a_N = (N + 1) / N`,
`s_N = 1`, `r_N = 1` gives `ℙ^{(N)}_{L,IB}(A_N = N + 1, S_N = N, R_N = N) = 0` for all `N ≥ 1`,
so `-N⁻¹ log ℙ^{(N)}_{L,IB}(...) = 0 ↛ 1`. -/
theorem not_ldpLimit_alohaLocalIB :
    ∃ (b p : ℝ) (κ : ℕ) (a s r : ℝ) (a_N s_N r_N : ℕ → ℝ),
      0 < b ∧ 0 < p ∧ p < 1 ∧ 1 ≤ κ ∧
      0 ≤ s ∧ s ≤ a ∧ a ≤ b ∧ 0 ≤ r ∧ r ≤ 1 ∧
      0 < alohaRateLIB b p κ (a, s, r) ∧ alohaRateLIB b p κ (a, s, r) < ∞ ∧
      (∀ N : ℕ, 1 ≤ N →
        (∃ k : ℕ, a_N N = (k : ℝ) / (N : ℝ)) ∧
        (∃ k : ℕ, s_N N = (k : ℝ) / (N : ℝ)) ∧
        (∃ k : ℕ, r_N N = (k : ℝ) / (N : ℝ))) ∧
      Tendsto a_N atTop (𝓝 a) ∧ Tendsto s_N atTop (𝓝 s) ∧ Tendsto r_N atTop (𝓝 r) ∧
      ¬ Tendsto (fun N : ℕ ↦ -((N : ℝ)⁻¹) * Real.log ((alohaLocalIBMeasure b p N).real
          {ω | (alohaLocalIBAttempts ω : ℝ) = (N : ℝ) * a_N N ∧
            (alohaLocalIBDelivered κ ω : ℝ) = (N : ℝ) * s_N N ∧
            (alohaLocalIBSuccessSlots κ ω : ℝ) = (N : ℝ) * r_N N}))
        atTop (𝓝 (alohaRateLIB b p κ (a, s, r)).toReal) := by
  refine ⟨2, 1 / 2, 1, 1, 1, 1,
    fun N ↦ ((1 * N + 1 : ℕ) : ℝ) / (N : ℝ),
    fun N ↦ (N : ℝ) / (N : ℝ),
    fun N ↦ (N : ℝ) / (N : ℝ),
    by norm_num, by norm_num, by norm_num, le_rfl,
    zero_le_one, le_rfl, by norm_num, zero_le_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alohaRateLIB_eval_one_one_one]; simp
  · rw [alohaRateLIB_eval_one_one_one]; exact ENNReal.ofReal_lt_top
  · intro N _; exact ⟨⟨1 * N + 1, rfl⟩, ⟨N, rfl⟩, ⟨N, rfl⟩⟩
  · simpa using tendsto_nat_add_const_div_nat 1
  · exact tendsto_nat_div_nat_one
  · exact tendsto_nat_div_nat_one
  · rw [alohaRateLIB_eval_one_one_one, ENNReal.toReal_ofReal zero_le_one]
    have hzero : ∀ᶠ N : ℕ in atTop,
        -((N : ℝ)⁻¹) * Real.log ((alohaLocalIBMeasure 2 (1 / 2) N).real
          {ω | (alohaLocalIBAttempts ω : ℝ) = (N : ℝ) * (((1 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
            (alohaLocalIBDelivered 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ)) ∧
            (alohaLocalIBSuccessSlots 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))}) = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hemp : {ω : AlohaLocalIBConfig 2 N |
          (alohaLocalIBAttempts ω : ℝ) = (N : ℝ) * (((1 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
          (alohaLocalIBDelivered 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ)) ∧
          (alohaLocalIBSuccessSlots 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hA, _, hR⟩
        rw [mul_div_cancel₀ _ hN0, Nat.cast_inj] at hA hR
        have hR' : (∑ j : Fin N, if alohaLocalIBSlotAttempts ω j ≤ 1 then (1 : ℕ) else 0) =
            Fintype.card (Fin N) := by
          simpa [alohaLocalIBSuccessSlots_def, alohaLocalIBSlotSuccess_def] using hR
        have hle := sum_eq_card_imp_sum_le_card (alohaLocalIBSlotAttempts ω) hR'
        simp only [Fintype.card_fin] at hle
        rw [← alohaLocalIBAttempts_def] at hle; omega
      rw [hemp]; simp
    intro hlim
    have h0 := tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
    norm_num at h0

/-- Explicit counterexample refuting the literal pointwise limit `\eqref{LDPlimit}` of
`Remark 1.3` (`main.tex:364–371`) under `(G, IB)` for `0 < p < 1`: at `b = 2`, `p = 1 / 2`,
`κ = 1`, `(a, s, r) = (1, 1, 1)` (where `0 < I_{G,IB}(1, 1, 1) = 1 < ∞`), taking
`a_N = (N + 1) / N`, `s_N = 1`, `r_N = 1` gives zero probability for all `N ≥ 1`. -/
theorem not_ldpLimit_alohaGlobalIB_lt_one :
    ∃ (b p : ℝ) (κ : ℕ) (a s r : ℝ) (a_N s_N r_N : ℕ → ℝ),
      0 < b ∧ 0 < p ∧ p < 1 ∧ 1 ≤ κ ∧
      0 ≤ s ∧ s ≤ a ∧ a ≤ b ∧ 0 ≤ r ∧ r ≤ 1 ∧
      0 < alohaRateGIB b p κ (a, s, r) ∧ alohaRateGIB b p κ (a, s, r) < ∞ ∧
      (∀ N : ℕ, 1 ≤ N →
        (∃ k : ℕ, a_N N = (k : ℝ) / (N : ℝ)) ∧
        (∃ k : ℕ, s_N N = (k : ℝ) / (N : ℝ)) ∧
        (∃ k : ℕ, r_N N = (k : ℝ) / (N : ℝ))) ∧
      Tendsto a_N atTop (𝓝 a) ∧ Tendsto s_N atTop (𝓝 s) ∧ Tendsto r_N atTop (𝓝 r) ∧
      ¬ Tendsto (fun N : ℕ ↦ -((N : ℝ)⁻¹) * Real.log ((alohaGlobalIBMeasure b p N).real
          {ω | (alohaGlobalIBAttempts ω : ℝ) = (N : ℝ) * a_N N ∧
            (alohaGlobalIBDelivered κ ω : ℝ) = (N : ℝ) * s_N N ∧
            (alohaGlobalIBSuccessSlots κ ω : ℝ) = (N : ℝ) * r_N N}))
        atTop (𝓝 (alohaRateGIB b p κ (a, s, r)).toReal) := by
  have hrate : alohaRateGIB 2 (1 / 2) 1 (1, 1, 1) = ENNReal.ofReal 1 := by
    rw [alohaRateGIB_def, alohaRateLIB_eval_one_one_one,
      alohaGlobalExcess_of_mem zero_le_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨2, 1 / 2, 1, 1, 1, 1,
    fun N ↦ ((1 * N + 1 : ℕ) : ℝ) / (N : ℝ),
    fun N ↦ (N : ℝ) / (N : ℝ),
    fun N ↦ (N : ℝ) / (N : ℝ),
    by norm_num, by norm_num, by norm_num, le_rfl,
    zero_le_one, le_rfl, by norm_num, zero_le_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrate]; simp
  · rw [hrate]; exact ENNReal.ofReal_lt_top
  · intro N _; exact ⟨⟨1 * N + 1, rfl⟩, ⟨N, rfl⟩, ⟨N, rfl⟩⟩
  · simpa using tendsto_nat_add_const_div_nat 1
  · exact tendsto_nat_div_nat_one
  · exact tendsto_nat_div_nat_one
  · rw [hrate, ENNReal.toReal_ofReal zero_le_one]
    have hzero : ∀ᶠ N : ℕ in atTop,
        -((N : ℝ)⁻¹) * Real.log ((alohaGlobalIBMeasure 2 (1 / 2) N).real
          {ω | (alohaGlobalIBAttempts ω : ℝ) = (N : ℝ) * (((1 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
            (alohaGlobalIBDelivered 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ)) ∧
            (alohaGlobalIBSuccessSlots 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))}) = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hemp : {ω : AlohaGlobalIBConfig 2 N |
          (alohaGlobalIBAttempts ω : ℝ) = (N : ℝ) * (((1 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
          (alohaGlobalIBDelivered 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ)) ∧
          (alohaGlobalIBSuccessSlots 1 ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hA, _, hR⟩
        rw [mul_div_cancel₀ _ hN0, Nat.cast_inj] at hA hR
        have hR' : (∑ j : Fin N, if alohaGlobalIBSlotAttempts ω j ≤ 1 then (1 : ℕ) else 0) =
            Fintype.card (Fin N) := by
          simpa [alohaGlobalIBSuccessSlots_def, alohaGlobalIBSlotSuccess_def] using hR
        have hle := sum_eq_card_imp_sum_le_card (alohaGlobalIBSlotAttempts ω) hR'
        simp only [Fintype.card_fin] at hle
        rw [← alohaGlobalIBAttempts_def] at hle; omega
      rw [hemp]; simp
    intro hlim
    have h0 := tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
    norm_num at h0

/-- Explicit counterexample refuting the literal pointwise limit `\eqref{LDPlimit}` of
`Remark 1.3` (`main.tex:364–371`) under `(G, IB)` at `p = 1`: at `b = 2`, `p = 1`, `κ = 1`,
`(a, s, r) = (2, 0, 0)` (where `0 < I_{G,IB}(2, 0, 0) < ∞`), taking `a_N = (2 N + 1) / N`,
`s_N = 0`, `r_N = 0` exceeds the deterministic participant cap `⌊2 N⌋₊ = 2 N`, giving zero
probability for all `N ≥ 1`. -/
theorem not_ldpLimit_alohaGlobalIB_one :
    ∃ (b : ℝ) (κ : ℕ) (a s r : ℝ) (a_N s_N r_N : ℕ → ℝ),
      0 < b ∧ 1 ≤ κ ∧
      0 ≤ s ∧ s ≤ a ∧ a ≤ b ∧ 0 ≤ r ∧ r ≤ 1 ∧
      0 < alohaRateGIB b 1 κ (a, s, r) ∧ alohaRateGIB b 1 κ (a, s, r) < ∞ ∧
      (∀ N : ℕ, 1 ≤ N →
        (∃ k : ℕ, a_N N = (k : ℝ) / (N : ℝ)) ∧
        (∃ k : ℕ, s_N N = (k : ℝ) / (N : ℝ)) ∧
        (∃ k : ℕ, r_N N = (k : ℝ) / (N : ℝ))) ∧
      Tendsto a_N atTop (𝓝 a) ∧ Tendsto s_N atTop (𝓝 s) ∧ Tendsto r_N atTop (𝓝 r) ∧
      ¬ Tendsto (fun N : ℕ ↦ -((N : ℝ)⁻¹) * Real.log ((alohaGlobalIBMeasure b 1 N).real
          {ω | (alohaGlobalIBAttempts ω : ℝ) = (N : ℝ) * a_N N ∧
            (alohaGlobalIBDelivered κ ω : ℝ) = (N : ℝ) * s_N N ∧
            (alohaGlobalIBSuccessSlots κ ω : ℝ) = (N : ℝ) * r_N N}))
        atTop (𝓝 (alohaRateGIB b 1 κ (a, s, r)).toReal) := by
  have hlog_pos : 0 < -Real.log ((poissonMeasure 2).real {2}) := by
    rw [poissonMeasure_real_singleton]
    have hlt1 : Real.exp (-(2 : ℝ)) * (2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) < 1 := by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg]
      norm_num [Nat.factorial]
      rw [div_lt_one (by positivity), inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    exact neg_pos.mpr (Real.log_neg (by positivity) hlt1)
  have hrate : alohaRateGIB 2 1 1 (2, 0, 0) =
      ENNReal.ofReal (-Real.log ((poissonMeasure 2).real {2})) := by
    rw [alohaRateGIB_def, alohaRateLIB_eval_two_zero_zero,
      alohaGlobalExcess_one_self (by norm_num), add_zero]
  refine ⟨2, 1, 2, 0, 0,
    fun N ↦ ((2 * N + 1 : ℕ) : ℝ) / (N : ℝ),
    fun _ ↦ (0 : ℝ),
    fun _ ↦ (0 : ℝ),
    by norm_num, le_rfl,
    le_rfl, by norm_num, le_rfl, le_rfl, zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrate]; exact ENNReal.ofReal_pos.mpr hlog_pos
  · rw [hrate]; exact ENNReal.ofReal_lt_top
  · intro N _; exact ⟨⟨2 * N + 1, rfl⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · simpa using tendsto_nat_add_const_div_nat 2
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · rw [hrate, ENNReal.toReal_ofReal hlog_pos.le]
    have hzero : ∀ᶠ N : ℕ in atTop,
        -((N : ℝ)⁻¹) * Real.log ((alohaGlobalIBMeasure 2 1 N).real
          {ω | (alohaGlobalIBAttempts ω : ℝ) = (N : ℝ) * (((2 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
            (alohaGlobalIBDelivered 1 ω : ℝ) = (N : ℝ) * (0 : ℝ) ∧
            (alohaGlobalIBSuccessSlots 1 ω : ℝ) = (N : ℝ) * (0 : ℝ)}) = 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hemp : {ω : AlohaGlobalIBConfig 2 N |
          (alohaGlobalIBAttempts ω : ℝ) = (N : ℝ) * (((2 * N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
          (alohaGlobalIBDelivered 1 ω : ℝ) = (N : ℝ) * (0 : ℝ) ∧
          (alohaGlobalIBSuccessSlots 1 ω : ℝ) = (N : ℝ) * (0 : ℝ)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hA, _, _⟩
        rw [mul_div_cancel₀ _ hN0, Nat.cast_inj] at hA
        have hatt_le : alohaGlobalIBAttempts ω ≤ 2 * N := by
          rw [alohaGlobalIBAttempts_eq_card_true hN ω]
          have hm : alohaParticipants 2 N = 2 * N := by simpa using alohaParticipants_natCast 2 N
          exact (Finset.card_filter_le _ _).trans_eq ((Finset.card_fin _).trans hm)
        omega
      rw [hemp]; simp
    intro hlim
    have h0 := tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
    linarith

end Remark13Counterexamples

end Papers.arxiv_2301_08180
