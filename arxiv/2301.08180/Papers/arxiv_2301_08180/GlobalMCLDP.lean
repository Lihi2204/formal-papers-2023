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
import Papers.arxiv_2301_08180.LawOfLargeNumbers
import Papers.arxiv_2301_08180.LocalLDP
import Papers.arxiv_2301_08180.LocalMCLDP
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Global-Rule `(G, MC)` Large Deviation Principle, Contractions, Pointwise Remark, and Global LLNs

Multi-channel large deviation principle under the global transmission rule `(G)` (`Theorem 1.7`
for `D = G`, `\eqref{IGMC}`), contraction-principle corollaries
for `S_N / N` and `A_N / N` (`Remark 1.9 (G)`), counterexamples to
the literal pointwise limit claim `\eqref{LDPlimit-Multichannel-G}` (`Remark 1.11`), and global
exponential concentration and weak laws of large numbers (`Corollaries 1.12 (G) & 1.13 (G)`),
from Wolfgang König and Charles Kwofie,
*The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events*
(`arXiv:2301.08180v1`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- **Exponential tightness & `(G, MC)` LDP (`Theorem 1.7 (G)`, `§2.5`)**:
  `isExponentiallyTight_alohaGlobalMCLaw`, `hasLDP_alohaGlobalMC`.
- **Contraction corollaries (`Remark 1.9 (G)`)**:
  `contractedRate_alohaRateGMC_attempts`, `hasLDP_alohaGlobalMC_attempts`,
  `contractedRate_alohaRateGMC_delivered`, `hasLDP_alohaGlobalMC_delivered`.
- **Pointwise `Remark 1.11` counterexamples (`\eqref{LDPlimit-Multichannel-G}`)**:
  `not_ldpLimit_alohaLocalMC`, `not_ldpLimit_alohaGlobalMC_lt_one`,
  `not_ldpLimit_alohaGlobalMC_one`.
- **Global Laws of Large Numbers (`Corollaries 1.12 (G) & 1.13 (G)`)**:
  `limsup_log_alohaGlobalIB_compl_ball_lt_zero`, `eventually_alohaGlobalIB_compl_ball_le_exp`,
  `tendsto_alohaGlobalIB_in_prob`, `tendsto_alohaGlobalIB_attempts_in_prob`,
  `tendsto_alohaGlobalIB_delivered_in_prob`, `tendsto_alohaGlobalIB_successSlots_in_prob`,
  `limsup_log_alohaGlobalMC_compl_ball_lt_zero`, `eventually_alohaGlobalMC_compl_ball_le_exp`,
  `tendsto_alohaGlobalMC_in_prob`, `tendsto_alohaGlobalMC_attempts_in_prob`,
  `tendsto_alohaGlobalMC_delivered_in_prob`.

## Source correspondence

- `main.tex`, `§1.4.1` (`Theorem 1.7`, `\eqref{IGMC}`, lines 403–419), `Remark 1.9`
  (`\label{rem-ContrPrinc}`, lines 432–435), `Remark 1.11` (`\eqref{LDPlimit-Multichannel-G}`,
  lines 444–448), and `§2.5` (`lines 702–716`).
- `main.tex`, `§1.4.2` (`Corollaries 1.12 & 1.13`, lines 455–476) for Rule `(G)`.

## Formalization Notes

- At `main.tex:444–448` (`Remark 1.11`, `\eqref{LDPlimit-Multichannel-G}`), the source states that
  for arbitrary sequences `a_N, s_N ∈ (1/N) ℕ₀` converging to `(a, s)` with `0 ≤ s ≤ a ≤ b`,
  `-N⁻¹ log ℙ^{(N)}_{D,MC}(A_N = N a_N, S_N = N s_N) → I_{D,MC}(a, s)`. Even when
  `0 < I_{D,MC}(a, s) < ∞`, finite-`N` capacity/support constraints (`S_N ≤ A_N`, `S_N ≤ κ N`, and
  `A_N = ⌊b N⌋₊` at `p = 1`) yield zero-probability sequences (`not_ldpLimit_alohaLocalMC`,
  `not_ldpLimit_alohaGlobalMC_lt_one`, `not_ldpLimit_alohaGlobalMC_one`). -/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2301_08180

/-! ### 1. Exponential tightness and `Theorem 1.7 (G)` for `(G, MC)` (`0 < p ≤ 1`, `1 ≤ κ`) -/

section GlobalMCLDP

private lemma alohaGlobalMCDelivered_le_attempts {b : ℝ} {κ N : ℕ}
    (ω : AlohaGlobalMCConfig b κ N) :
    alohaGlobalMCDelivered ω ≤ alohaGlobalMCAttempts ω := by
  rw [alohaGlobalMCDelivered_def, alohaGlobalMCAttempts_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [alohaGlobalMCSlotDelivered_def, alohaGlobalMCSlotAttempts_def]
  exact Finset.card_le_card fun i hi ↦ by
    obtain ⟨h1, h2, _⟩ := alohaGlobalMCParticipantSuccess_iff.mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩

private lemma alohaGlobalMCScaled_mem_box {b : ℝ} (hb : 0 ≤ b) {κ N : ℕ} (hN : 1 ≤ N)
    (ω : AlohaGlobalMCConfig b κ N) :
    alohaGlobalMCScaled ω ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (b, b) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdel_le : alohaGlobalMCDelivered ω ≤ alohaGlobalMCAttempts ω :=
    alohaGlobalMCDelivered_le_attempts ω
  have hatt_le : alohaGlobalMCAttempts ω ≤ alohaParticipants b N := by
    rw [alohaGlobalMCAttempts_eq_card_true hN ω]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  have hatt_b : (alohaGlobalMCAttempts ω : ℝ) / (N : ℝ) ≤ b :=
    (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hatt_le).trans (alohaParticipants_le_mul hb N))
  have hdel_b : (alohaGlobalMCDelivered ω : ℝ) / (N : ℝ) ≤ b :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdel_le) hNpos.le).trans hatt_b
  simp only [Set.mem_Icc, Prod.le_def, alohaGlobalMCScaled_fst, alohaGlobalMCScaled_snd]
  exact ⟨⟨by positivity, by positivity⟩, ⟨hatt_b, hdel_b⟩⟩

private lemma isExponentiallyTight_of_eventually_measure_compl_eq_zero {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] (μ : ℕ → Measure X) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ᶠ N : ℕ in atTop, μ N Kᶜ = 0) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ := by
  rw [isExponentiallyTight_def]
  intro M
  refine ⟨K, hK, ?_⟩
  have hbot : ∀ᶠ N : ℕ in atTop,
      (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ N Kᶜ) = ⊥ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hsupp] with N hN h0
    have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos)]
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  rw [limsup_congr hbot, limsup_const_bot, ← EReal.coe_neg]
  exact EReal.bot_lt_coe _

/-- Exponential tightness of `(A_N, S_N) / N` under `ℙ^{(N)}_{G,MC}` (`0 ≤ b`). -/
theorem isExponentiallyTight_alohaGlobalMCLaw {b p : ℝ} (hb : 0 ≤ b) (_hp₀ : 0 ≤ p)
    (_hp₁ : p ≤ 1) (κ : ℕ) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaGlobalMCLaw b p κ) := by
  let K : Set (ℝ × ℝ) := Set.Icc ((0 : ℝ), (0 : ℝ)) (b, b)
  refine isExponentiallyTight_of_eventually_measure_compl_eq_zero (alohaGlobalMCLaw b p κ)
    (K := K) isCompact_Icc ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [alohaGlobalMCLaw_def,
    Measure.map_apply (measurable_of_finite _) isCompact_Icc.isClosed.measurableSet.compl]
  have hemp : alohaGlobalMCScaled ⁻¹' Kᶜ = (∅ : Set (AlohaGlobalMCConfig b κ N)) := by
    ext ω; simp [K, alohaGlobalMCScaled_mem_box hb hN ω]
  rw [hemp, measure_empty]

private lemma integrable_exp_mul_poissonMeasure_mc (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp t)).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

private lemma integrable_of_klDiv_poisson_le {r : ℝ≥0} (μ : ProbabilityMeasure ℕ) {A : ℝ}
    (hA0 : 0 ≤ A) (hkl : klDiv (μ : Measure ℕ) (poissonMeasure r) ≤ ENNReal.ofReal A) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) := by
  let π := poissonMeasure r
  let Z : ℝ := ∫ k : ℕ, Real.exp (1 * (k : ℝ)) ∂π
  have hsup : ∀ k : ℕ, ENNReal.ofReal (k : ℝ) =
      ⨆ m : ℕ, ENNReal.ofReal (min (k : ℝ) (m : ℝ)) := fun k ↦
    le_antisymm (le_iSup_of_le k (by simp))
      (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hmono : Monotone fun (m k : ℕ) ↦ ENNReal.ofReal (min (k : ℝ) (m : ℝ)) :=
    fun _ _ hmn _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hlint : ∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂(μ : Measure ℕ) ≤
      ENNReal.ofReal (A + Real.log Z) := by
    simp_rw [hsup]
    rw [lintegral_iSup (f := fun (m k : ℕ) ↦ ENNReal.ofReal (min (k : ℝ) (m : ℝ)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_of_countable _)) hmono]
    refine iSup_le fun m ↦ ?_
    have hf : Integrable (fun k : ℕ ↦ min (k : ℝ) (m : ℝ)) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (Nat.cast_nonneg m))]
          exact min_le_right _ _)
    have hef : Integrable (fun k : ℕ ↦ Real.exp (min (k : ℝ) (m : ℝ))) π :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp (m : ℝ))
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (min_le_right _ _))
    have hdv := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef).trans hkl
    have hreal : ∫ k : ℕ, min (k : ℝ) (m : ℝ) ∂(μ : Measure ℕ) -
        Real.log (∫ k : ℕ, Real.exp (min (k : ℝ) (m : ℝ)) ∂π) ≤ A :=
      (ENNReal.ofReal_le_ofReal_iff hA0).mp hdv
    have hZ_dom := integral_mono hef (integrable_exp_mul_poissonMeasure_mc r 1) fun k ↦
      Real.exp_le_exp.mpr (by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Eventually.of_forall fun k ↦ le_min (Nat.cast_nonneg k) (Nat.cast_nonneg m))]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_log (integral_exp_pos hef) hZ_dom])
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun k : ℕ ↦ (‖(k : ℝ)‖ₑ : ℝ≥0∞)) =
    fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from funext fun k ↦ Real.eNorm_eq_ofReal (Nat.cast_nonneg k)]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

/-- Large deviation principle (`Theorem 1.7` for rule `(G)`, `\eqref{IGMC}`): `(A_N, S_N) / N`
satisfies `HasLDP` along `atTop` at speed `N⁻¹` with good rate function `alohaRateGMC b p κ`
for all `0 < b`, `0 < p ≤ 1`, and `1 ≤ κ`. -/
theorem hasLDP_alohaGlobalMC {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaGlobalMCLaw b p κ) (alohaRateGMC b p κ) := by
  let w : ℕ → ℝ := fun k ↦ if k = 1 then (1 : ℝ) else 0
  have hwB : ∀ k : ℕ, ‖w k‖ ≤ 1 := fun k ↦ by
    by_cases hk : k = 1 <;> simp [w, hk]
  have hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ)) :=
    continuous_integral_discrete_bounded w zero_le_one
      (fun k ↦ by by_cases hk : k = 1 <;> simp [w, hk])
  have hw_int : ∀ μ : ProbabilityMeasure ℕ, ∫ k, w k ∂(μ : Measure ℕ) = (μ : Measure ℕ).real {1} :=
    fun μ ↦ by
      have hfn : w = ({1} : Set ℕ).indicator (1 : ℕ → ℝ) := by
        ext k; by_cases hk : k = 1 <;> simp [w, hk]
      rw [hfn, integral_indicator_one (measurableSet_singleton 1)]
  let I_ref : ℝ × ℝ → ℝ≥0∞ := fun x ↦ (κ : ℝ≥0∞) *
    ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))
  have hmom_iff : ∀ (μ : ProbabilityMeasure ℕ) (x : ℝ × ℝ),
      HasAlohaSingleChannelMoments κ μ x ↔
        Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((κ : ℝ))⁻¹ • x.2 := fun μ x ↦ by
    rw [hasAlohaSingleChannelMoments_iff, hw_int, smul_eq_mul, inv_mul_eq_div]
  have hI_def : ∀ x : ℝ × ℝ, I_ref x = (κ : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((κ : ℝ))⁻¹ • x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) := fun x ↦ by
    dsimp only [I_ref]; congr 2; funext μ; exact iInf_congr_Prop (hmom_iff μ x) fun _ ↦ rfl
  have hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (Measure.pi fun _ : Fin (κ * N) ↦
        poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
          (fun z : Fin (κ * N) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) I_ref := by
    have h0 := (hasLDP_pi_poisson_feature hκ (b * p / (κ : ℝ)) w
      (measurable_of_countable w) hw_cont).1
    have hμ_eq : (fun n : ℕ ↦ (Measure.pi fun _ : Fin (κ * (n + 1)) ↦
        poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
          (fun z : Fin (κ * (n + 1)) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (n + 1 : ℝ), ((n + 1 : ℝ))⁻¹ • ∑ j, w (z j)))) =
        (fun n : ℕ ↦ (Measure.pi fun _ : Fin (κ * (n + 1)) ↦
          poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
            (fun z : Fin (κ * (n + 1)) → ℕ ↦
              ((∑ j, (z j : ℝ)) / ((n + 1 : ℕ) : ℝ),
                (((n + 1 : ℕ) : ℝ))⁻¹ • ∑ j, w (z j)))) := by
      funext n; simp [Nat.cast_add, Nat.cast_one]
    have hrate_eq : (fun x : ℝ × ℝ ↦ (κ : ℝ≥0∞) *
        ⨅ (μ : ProbabilityMeasure ℕ)
          (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
            ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧
            ∫ k, w k ∂(μ : Measure ℕ) = (κ : ℝ)⁻¹ • x.2),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) =
        I_ref :=
      funext fun x ↦ (hI_def x).symm
    have h1 : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (κ * (n + 1)) ↦
          poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
            (fun z : Fin (κ * (n + 1)) → ℕ ↦
              ((∑ j, (z j : ℝ)) / ((n + 1 : ℕ) : ℝ),
                (((n + 1 : ℕ) : ℝ))⁻¹ • ∑ j, w (z j)))) I_ref := by
      rw [← hμ_eq, ← hrate_eq]
      exact h0
    exact hasLDP_nat_of_add_one (μ := fun N : ℕ ↦ (Measure.pi fun _ : Fin (κ * N) ↦
      poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
        (fun z : Fin (κ * N) → ℕ ↦
          ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) h1
  have hP_RN : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × ℝ), MeasurableSet E →
      (alohaGlobalMCLaw b p κ N).real E = ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          ((Measure.pi fun _ : Fin (κ * N) ↦
            poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
            (fun z : Fin (κ * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
            ({y : ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) := by
    intro N hN E hE
    let e : Fin (max N 1) × Fin (max κ 1) ≃ Fin (κ * N) :=
      (Equiv.prodCongr (Fin.castOrderIso (Nat.max_eq_left hN)).toEquiv
        (Fin.castOrderIso (Nat.max_eq_left hκ)).toEquiv).trans
        (finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm N κ)).toEquiv)
    rw [alohaGlobalMCLaw_def]
    refine hasRN_of_hasLaw_bind_multinomial (measurable_of_countable _)
      (hasLaw_alohaGlobalMCChannelLoad b p κ N)
      (fun ω ↦ by
        rw [← alohaGlobalMCAttempts_eq_sum_channelLoad hN ω,
          alohaGlobalMCAttempts_eq_card_true hN ω]
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))
      (Real.toNNReal_pos.mpr (by positivity)) (Real.toNNReal (b * p / (κ : ℝ)))
      (alohaUniformProdSimplex_scale_eq hb hp₀ hκ hN) hN e w alohaGlobalMCScaled (fun ω ↦ ?_) hE
    rw [alohaGlobalMCScaled_def, alohaGlobalMCAttempts_eq_sum_channelLoad hN ω,
      alohaGlobalMCDelivered_eq_card_unique_channel hN ω]
    simp only [Nat.cast_sum, smul_eq_mul, inv_mul_eq_div, Prod.mk.injEq, true_and]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun jc _ ↦ ?_
    by_cases h1 : alohaGlobalMCChannelLoad ω jc.1 jc.2 = 1 <;> simp [w, h1]
  have hres := hasLDP_globalAloha_of_rn hb hp₀ hp₁ hκ w zero_le_one hwB (alohaGlobalMCLaw b p κ)
    I_ref hI_def hLDP_Q hP_RN (isExponentiallyTight_alohaGlobalMCLaw hb.le hp₀.le hp₁ κ)
  rwa [show (fun x ↦ I_ref x + alohaGlobalExcess b p x.1) = alohaRateGMC b p κ from
    funext fun _ ↦ alohaRateGMC_def.symm] at hres

end GlobalMCLDP

/-! ### 2. Contraction-principle corollaries (`Remark 1.9 (G)`) -/

section GlobalMCContraction

private lemma alohaGlobalExcessReal_nonneg_of_mem {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (ha₀ : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ alohaGlobalExcessReal b p a := by
  by_cases hne : a = b * p
  · subst hne
    rw [alohaGlobalExcessReal_def, mul_div_cancel_left₀ _ hb.ne',
      div_self (sub_pos.mpr hp₁).ne', Real.log_one, mul_zero, zero_add, sub_self]
  · exact (alohaGlobalExcessReal_pos hb hp₀ hp₁ ha₀ hab hne).le

private lemma alohaAttemptRateLocal_add_excessReal_eq {b p a : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (ha₀ : 0 ≤ a) (hab : a ≤ b) :
    alohaAttemptRateLocal b p a + alohaGlobalExcessReal b p a = alohaAttemptRateGlobal b p a := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  rcases ha₀.eq_or_lt with rfl | ha_pos
  · rw [alohaAttemptRateLocal_def, alohaGlobalExcessReal_def, alohaAttemptRateGlobal_def]
    simp only [zero_div, Real.log_zero, mul_zero, add_zero, sub_zero]
    rw [Real.log_div hb.ne' hp1_pos.ne', Real.log_div one_ne_zero hp1_pos.ne', Real.log_one]
    ring
  · rcases hab.eq_or_lt with rfl | ha_lt
    · rw [alohaAttemptRateLocal_def, alohaGlobalExcessReal_def, alohaAttemptRateGlobal_def]
      simp only [div_self hb.ne', sub_self, zero_div, Real.log_zero, mul_zero, zero_add]
      rw [Real.log_div hb.ne' (mul_pos hp₀ hb).ne', Real.log_mul hp₀.ne' hb.ne',
        Real.log_div hb.ne' hp₀.ne']
      ring
    · linarith [alohaAttemptRateGlobal_sub_alohaAttemptRateLocal hb hp₀ hp₁ ha_pos ha_lt]

/-- Contraction identity (`Remark 1.9` for rule `(G)`) for the attempt-count rate `J_G`
(`\eqref{619}`) under `(G, MC)`. -/
theorem contractedRate_alohaRateGMC_attempts {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {κ : ℕ} (hκ : 1 ≤ κ) (a : ℝ) :
    contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateGMC b p κ) a =
      if a < 0 ∨ b < a then ∞
      else if p = 1 then (if a = b then 0 else ∞)
      else ENNReal.ofReal (alohaAttemptRateGlobal b p a) := by
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hκ_ne_zero : (κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ_ne_top : (κ : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top κ
  have hL_con : contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateLMC b p κ) a =
      if a < 0 then ∞ else ENNReal.ofReal (alohaAttemptRateLocal b p a) := by
    have hsc : ∀ s : ℝ, alohaRateLMC b p κ (a, s) =
        (κ : ℝ≥0∞) * ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ (a, s)),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) :=
      fun s ↦ alohaRateLMC_eq_mul_singleChannel b p hκ (a, s)
    have hstep : contractedRate (fun y : ℝ × ℝ ↦ y.1) (alohaRateLMC b p κ) a =
        (κ : ℝ≥0∞) * ⨅ (μ : ProbabilityMeasure ℕ)
          (_ : Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) ∧
            ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ) = a / (κ : ℝ)),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) := by
      rw [contractedRate_apply]
      refine le_antisymm ?_ ?_
      · rw [← ENNReal.inv_mul_le_iff hκ_ne_zero hκ_ne_top]
        refine le_iInf₂ fun μ ⟨hint, hmean⟩ ↦ ?_
        rw [ENNReal.inv_mul_le_iff hκ_ne_zero hκ_ne_top]
        let x : ℝ × ℝ := (a, (κ : ℝ) * (μ : Measure ℕ).real {1})
        have hmom : HasAlohaSingleChannelMoments κ μ x := by
          rw [hasAlohaSingleChannelMoments_iff]
          exact ⟨hint, hmean, (mul_div_cancel_left₀ _ hκ_pos.ne').symm⟩
        exact (biInf_le (alohaRateLMC b p κ)
          (show x ∈ (fun y : ℝ × ℝ ↦ y.1) ⁻¹' {a} from rfl)).trans
          ((hsc x.2).trans_le (mul_le_mul_of_nonneg_left (iInf₂_le μ hmom) bot_le))
      · refine le_iInf₂ fun x hx ↦ ?_
        rw [mem_preimage, mem_singleton_iff] at hx
        have hax : alohaRateLMC b p κ x =
            (κ : ℝ≥0∞) * ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
              klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) :=
          alohaRateLMC_eq_mul_singleChannel b p hκ x
        rw [hax]
        refine mul_le_mul_of_nonneg_left (le_iInf₂ fun μ hμ ↦ ?_) bot_le
        rw [hasAlohaSingleChannelMoments_iff] at hμ
        exact iInf₂_le μ ⟨hμ.1, hμ.2.1.trans (by rw [hx])⟩
    rw [hstep]
    let r_single : ℝ := b * p / (κ : ℝ)
    have hr : 0 < r_single := div_pos (mul_pos hb hp₀) hκ_pos
    have hpoi : (⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) ∧
          ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ) = a / (κ : ℝ)),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal r_single))) =
        if a / (κ : ℝ) < 0 then ∞
        else ENNReal.ofReal (r_single - a / (κ : ℝ) +
          (a / (κ : ℝ)) * Real.log ((a / (κ : ℝ)) / r_single)) := by
      by_cases ha0 : a < 0
      · have haκ : a / (κ : ℝ) < 0 := div_neg_of_neg_of_pos ha0 hκ_pos
        rw [ite_eq_left haκ]
        exact iInf_eq_top.mpr fun μ ↦ iInf_eq_top.mpr fun ⟨_, hm⟩ ↦ by
          linarith [integral_nonneg (μ :=
            (μ : Measure ℕ)) fun g ↦ (Nat.cast_nonneg g : 0 ≤ (g : ℝ))]
      · push Not at ha0
        have haκ : ¬(a / (κ : ℝ) < 0) := not_lt.mpr (div_nonneg ha0 hκ_pos.le)
        rw [ite_eq_right haκ]
        rcases ha0.eq_or_lt with rfl | ha_pos
        · simp only [zero_div, sub_zero, Real.log_zero, mul_zero, add_zero]
          have hpoi0 : poissonMeasure (Real.toNNReal r_single) {0} ≠ 0 := fun h0 ↦
            (poissonMeasure_real_singleton_pos 0 (Real.toNNReal_pos.mpr hr)).ne'
              (by simp [Measure.real, h0])
          have hac : Measure.dirac 0 ≪ poissonMeasure (Real.toNNReal r_single) :=
            Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
              by_cases h0 : (0 : ℕ) ∈ s
              · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr h0) hs) hpoi0
              · simp [h0]
          have hkl0 : klDiv (Measure.dirac 0) (poissonMeasure (Real.toNNReal r_single)) =
              ENNReal.ofReal r_single := by
            rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac,
              probReal_univ, probReal_univ, add_sub_cancel_right,
              Measure.llr_eq_log_real_div_real_singleton _ _ 0 hpoi0 (measure_ne_top _ _),
              poissonMeasure_real_singleton, Real.coe_toNNReal _ hr.le]
            simp [Real.log_exp]
          refine le_antisymm ?_ (le_iInf₂ fun μ ⟨hint, hmean⟩ ↦ ?_)
          · refine (iInf₂_le (Measure.dirac 0).toProbabilityMeasure
              ⟨integrable_dirac (by simp), by simp⟩).trans ?_
            rw [Measure.coe_toProbabilityMeasure, hkl0]
          · have h0le : (0 : ℕ → ℝ) ≤ᵐ[(μ : Measure ℕ)] fun g : ℕ ↦ (g : ℝ) :=
              Eventually.of_forall fun g ↦ Nat.cast_nonneg g
            have hae : (fun g : ℕ ↦ (g : ℝ)) =ᵐ[(μ : Measure ℕ)] 0 :=
              (integral_eq_zero_iff_of_nonneg_ae h0le hint).mp hmean
            have hsing0 : ∀ k : ℕ, k ≠ 0 → (μ : Measure ℕ) {k} = 0 := fun k hk ↦
              measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hk))
                (ae_iff.mp hae)
            have hcompl : (μ : Measure ℕ) {0}ᶜ = 0 := by
              rw [← Measure.sum_smul_dirac (μ : Measure ℕ),
                Measure.sum_apply _ (measurableSet_singleton 0).compl, tsum_eq_zero_iff]
              intro j; by_cases hj : j = 0 <;> simp [hj, hsing0 j]
            have hm0 : (μ : Measure ℕ) {0} = 1 := by
              have hu := measure_add_measure_compl
                (μ := (μ : Measure ℕ)) (measurableSet_singleton 0)
              rwa [hcompl, add_zero, measure_univ] at hu
            have hdirac : (μ : Measure ℕ) = Measure.dirac 0 := Measure.ext_of_singleton fun k ↦ by
              by_cases hk : k = 0
              · subst hk; simp [hm0]
              · simp [hsing0 k hk, hk]
            rw [hdirac, hkl0]
        · refine le_antisymm ?_ (le_iInf₂ fun μ ⟨hint, hmean⟩ ↦ ?_)
          · let aNN := Real.toNNReal (a / (κ : ℝ))
            have haNN : 0 < aNN := Real.toNNReal_pos.mpr (div_pos ha_pos hκ_pos)
            refine (iInf₂_le (poissonMeasure aNN).toProbabilityMeasure
              ⟨by simpa using integrable_natCast_rpow_poissonMeasure aNN zero_le_one,
                by simp [aNN, Real.coe_toNNReal _ (div_nonneg ha_pos.le hκ_pos.le)]⟩).trans ?_
            rw [Measure.coe_toProbabilityMeasure]
            have hpoi_r : ∀ k : ℕ, poissonMeasure (Real.toNNReal r_single) {k} ≠ 0 := fun k h0 ↦
              (poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.mpr hr)).ne'
                (by simp [Measure.real, h0])
            have hac : poissonMeasure aNN ≪ poissonMeasure (Real.toNNReal r_single) :=
              Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ by
                rw [← Measure.sum_smul_dirac (poissonMeasure aNN), Measure.sum_apply _ hs_meas,
                  tsum_eq_zero_iff]
                intro k; by_cases hk : k ∈ s
                · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hk) hs) (hpoi_r k)
                · simp [hk]
            have hllr : ∀ k : ℕ,
                llr (poissonMeasure aNN) (poissonMeasure (Real.toNNReal r_single)) k =
                  (r_single - a / (κ : ℝ)) +
                    Real.log ((a / (κ : ℝ)) / r_single) * (k : ℝ) := fun k ↦ by
              rw [Measure.llr_eq_log_real_div_real_singleton _ _ k (hpoi_r k) (measure_ne_top _ _),
                poissonMeasure_real_singleton, poissonMeasure_real_singleton,
                Real.coe_toNNReal _ (div_nonneg ha_pos.le hκ_pos.le), Real.coe_toNNReal _ hr.le]
              have hfac : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hq : (Real.exp (-(a / (κ : ℝ))) * (a / (κ : ℝ)) ^ k / (k.factorial : ℝ)) /
                  (Real.exp (-r_single) * r_single ^ k / (k.factorial : ℝ)) =
                  Real.exp (r_single - a / (κ : ℝ)) * ((a / (κ : ℝ)) / r_single) ^ k := by
                have hdivk : ((a / (κ : ℝ)) / r_single) ^ k = (a / (κ : ℝ)) ^ k / r_single ^ k :=
                  div_pow _ _ k
                rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, hdivk]; field_simp
              rw [hq, Real.log_mul (Real.exp_pos _).ne'
                  (pow_pos (div_pos (div_pos ha_pos hκ_pos) hr) k).ne',
                Real.log_exp, Real.log_pow, mul_comm (k : ℝ)]
            have hint_nat : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure aNN) := by
              simpa using integrable_natCast_rpow_poissonMeasure aNN zero_le_one
            have hint_llr : Integrable
                (llr (poissonMeasure aNN) (poissonMeasure (Real.toNNReal r_single)))
                (poissonMeasure aNN) :=
              ((integrable_const (r_single - a / (κ : ℝ))).add
                (hint_nat.const_mul (Real.log ((a / (κ : ℝ)) / r_single)))).congr
                (Eventually.of_forall fun k ↦ (hllr k).symm)
            rw [klDiv_of_ac_of_integrable hac hint_llr, probReal_univ, probReal_univ,
              add_sub_cancel_right, integral_congr_ae (Eventually.of_forall hllr),
              integral_add (integrable_const _) (hint_nat.const_mul _),
              integral_const, integral_const_mul, integral_natCast_poissonMeasure, probReal_univ]
            simp [aNN, Real.coe_toNNReal _ (div_nonneg ha_pos.le hκ_pos.le), mul_comm (a / (κ : ℝ))]
          · let t : ℝ := Real.log ((a / (κ : ℝ)) / r_single)
            have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
              (μ := (μ : Measure ℕ)) (ν := poissonMeasure (Real.toNNReal r_single))
              (hint.const_mul t) (integrable_exp_mul_poissonMeasure_mc (Real.toNNReal r_single) t)
            have hf_eq : ∫ k : ℕ, t * (k : ℝ) ∂(μ : Measure ℕ) =
                (a / (κ : ℝ)) * Real.log ((a / (κ : ℝ)) / r_single) := by
              rw [integral_const_mul, hmean, mul_comm]
            have hef_eq : ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂poissonMeasure (Real.toNNReal r_single) =
                Real.exp (a / (κ : ℝ) - r_single) := by
              rw [show (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) = fun k : ℕ ↦ (Real.exp t) ^ k from
                funext fun k ↦ by simp [← Real.exp_nat_mul, mul_comm]]
              have hpgf := pgf_poissonMeasure (Real.toNNReal r_single) (Real.exp t)
              simp only [pgf_def, id_eq, Real.coe_toNNReal _ hr.le] at hpgf
              rw [hpgf, Real.exp_log (div_pos (div_pos ha_pos hκ_pos) hr)]; congr 1; field_simp
            rw [hf_eq, hef_eq, Real.log_exp] at hdv
            convert hdv using 2; ring
    rw [hpoi]
    by_cases ha0 : a < 0
    · have haκ : a / (κ : ℝ) < 0 := div_neg_of_neg_of_pos ha0 hκ_pos
      rw [ite_eq_left ha0, ite_eq_left haκ, ENNReal.mul_top hκ_ne_zero]
    · push Not at ha0
      have haκ : ¬(a / (κ : ℝ) < 0) := not_lt.mpr (div_nonneg ha0 hκ_pos.le)
      rw [ite_eq_right (not_lt.mpr ha0), ite_eq_right haκ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hκ_pos.le]
      congr 1
      rw [alohaAttemptRateLocal_def]
      dsimp only [r_single]
      have hdiv : (a / (κ : ℝ)) / (b * p / (κ : ℝ)) = a / (p * b) := by
        field_simp [hκ_pos.ne', hb.ne', hp₀.ne']
      rw [hdiv]; field_simp [hκ_pos.ne']
  have hG_con : contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateGMC b p κ) a =
      contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateLMC b p κ) a + alohaGlobalExcess b p a := by
    rw [contractedRate_apply, contractedRate_apply]
    symm
    rw [ENNReal.iInf_add]
    refine iInf_congr fun x ↦ ?_
    rw [ENNReal.iInf_add]
    refine iInf_congr fun hx ↦ ?_
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateGMC_eq_alohaRateLMC_add_excess b p hκ x, hx]
  rw [hG_con, hL_con]
  by_cases ha0 : a < 0
  · simp [ha0]
  push Not at ha0
  by_cases hab : b < a
  · simp [not_lt.mpr ha0, hab]
  push Not at hab
  rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr ha0, not_lt.mpr hab⟩), ite_eq_right (not_lt.mpr ha0)]
  rcases hp₁.eq_or_lt with rfl | hp_lt
  · by_cases heq : a = b
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left rfl, alohaGlobalExcess_one_self hb.le, add_zero,
        alohaAttemptRateLocal_def, one_mul, div_self hb.ne', Real.log_one, mul_zero, sub_self,
        add_zero, ENNReal.ofReal_zero]
    · rw [ite_eq_left rfl, ite_eq_right heq, alohaGlobalExcess_one_of_ne heq, add_top]
  · rw [ite_eq_right hp_lt.ne, alohaGlobalExcess_of_mem ha0 hab hp_lt.ne,
      ← alohaGlobalExcessReal_def,
      ← ENNReal.ofReal_add _ (alohaGlobalExcessReal_nonneg_of_mem hb hp₀ hp_lt ha0 hab),
      alohaAttemptRateLocal_add_excessReal_eq hb hp₀ hp_lt ha0 hab]
    rw [alohaAttemptRateLocal_def]
    rcases ha0.eq_or_lt with rfl | ha_pos
    · simp [mul_nonneg hp₀.le hb.le]
    · have hlog : 1 - (p * b) / a ≤ Real.log (a / (p * b)) := by
        have h1 := Real.add_one_le_exp (-Real.log (a / (p * b)))
        rw [Real.exp_neg, Real.exp_log (div_pos ha_pos (mul_pos hp₀ hb)), inv_div] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at hmul
      linarith

/-- Contraction-principle LDP (`Remark 1.9` for rule `(G)`, `\eqref{619}`) for `A_N / N`
under `(G, MC)`. -/
theorem hasLDP_alohaGlobalMC_attempts {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaGlobalMCMeasure b p κ N).map fun ω ↦
        (alohaGlobalMCAttempts ω : ℝ) / (N : ℝ))
      (fun a ↦ if a < 0 ∨ b < a then ∞
        else if p = 1 then (if a = b then 0 else ∞)
        else ENNReal.ofReal (alohaAttemptRateGlobal b p a)) := by
  have hmap : (fun N ↦ (alohaGlobalMCMeasure b p κ N).map fun ω ↦
      (alohaGlobalMCAttempts ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaGlobalMCLaw b p κ N).map (fun x : ℝ × ℝ ↦ x.1) := by
    funext N
    rw [alohaGlobalMCLaw_def, Measure.map_map measurable_fst (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaGlobalMCScaled_fst]
  have hrate : contractedRate (fun x : ℝ × ℝ ↦ x.1) (alohaRateGMC b p κ) =
      fun a ↦ if a < 0 ∨ b < a then ∞
        else if p = 1 then (if a = b then 0 else ∞)
        else ENNReal.ofReal (alohaAttemptRateGlobal b p a) :=
    funext (contractedRate_alohaRateGMC_attempts hb hp₀ hp₁ hκ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaGlobalMC hb hp₀ hp₁ hκ).map
    (isGoodRateFunction_alohaRateGMC hb.le p hκ) continuous_fst

/-- Contraction identity (`Remark 1.9` for rule `(G)`) for `S_N / N` under `(G, MC)`. -/
theorem contractedRate_alohaRateGMC_delivered (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) (s : ℝ) :
    contractedRate (fun x : ℝ × ℝ ↦ x.2) (alohaRateGMC b p κ) s =
      ⨅ (μ : ProbabilityMeasure ℕ) (_ : (μ : Measure ℕ).real {1} = s / (κ : ℝ)),
        (κ : ℝ≥0∞) *
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) +
          alohaGlobalExcess b p ((κ : ℝ) * ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ)) := by
  have hκ0 : (κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'
  have hκ_ne_zero : (κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ_ne_top : (κ : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top κ
  rw [contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμs ↦ ?_
    rcases eq_top_or_lt_top
        (klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) with
      htop | hfin
    · simp [htop, ENNReal.mul_top hκ_ne_zero]
    · lift klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) to ℝ≥0
        using hfin.ne with A hA
      have hkl : klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) ≤
          ENNReal.ofReal (A : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ← hA]
      have hu_int : Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) :=
        integrable_of_klDiv_poisson_le μ A.coe_nonneg hkl
      let x : ℝ × ℝ := ((κ : ℝ) * ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ), s)
      have hx_mom : HasAlohaSingleChannelMoments κ μ x := by
        rw [hasAlohaSingleChannelMoments_iff]
        exact ⟨hu_int, (mul_div_cancel_left₀ _ hκ0).symm, hμs⟩
      refine (biInf_le (alohaRateGMC b p κ)
        (show x ∈ (fun y : ℝ × ℝ ↦ y.2) ⁻¹' {s} from rfl)).trans ?_
      rw [alohaRateGMC_def]
      have hle : (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) ≤
          (A : ℝ≥0∞) :=
        (iInf₂_le μ hx_mom).trans hA.symm.le
      exact add_le_add (mul_le_mul_of_nonneg_left hle (zero_le (a := (κ : ℝ≥0∞)))) le_rfl
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [alohaRateGMC_def]
    have hmul : (κ : ℝ≥0∞) *
        (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) =
        ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
          (κ : ℝ≥0∞) *
            klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) := by
      rw [ENNReal.mul_iInf_of_ne hκ_ne_zero hκ_ne_top]
      exact iInf_congr fun _ ↦ ENNReal.mul_iInf_of_ne hκ_ne_zero hκ_ne_top
    rw [hmul, ENNReal.iInf_add]
    refine le_iInf fun μ ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hμ ↦ ?_
    have hμ' := hμ
    rw [hasAlohaSingleChannelMoments_iff] at hμ'
    have hx1 : x.1 = (κ : ℝ) * ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ) := by
      rw [hμ'.2.1, mul_div_cancel₀ _ hκ0]
    have hμ1 : (μ : Measure ℕ).real {1} = s / (κ : ℝ) := hμ'.2.2.trans (by rw [hx])
    rw [hx1]
    exact iInf₂_le μ hμ1

/-- Contraction-principle LDP (`Remark 1.9` for rule `(G)`) for `S_N / N` under `(G, MC)`. -/
theorem hasLDP_alohaGlobalMC_delivered {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaGlobalMCMeasure b p κ N).map fun ω ↦
        (alohaGlobalMCDelivered ω : ℝ) / (N : ℝ))
      (fun s ↦ ⨅ (μ : ProbabilityMeasure ℕ) (_ : (μ : Measure ℕ).real {1} = s / (κ : ℝ)),
        (κ : ℝ≥0∞) *
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) +
          alohaGlobalExcess b p ((κ : ℝ) * ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ))) := by
  have hmap : (fun N ↦ (alohaGlobalMCMeasure b p κ N).map fun ω ↦
      (alohaGlobalMCDelivered ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaGlobalMCLaw b p κ N).map (fun x : ℝ × ℝ ↦ x.2) := by
    funext N
    rw [alohaGlobalMCLaw_def, Measure.map_map measurable_snd (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaGlobalMCScaled_snd]
  have hrate : contractedRate (fun x : ℝ × ℝ ↦ x.2) (alohaRateGMC b p κ) =
      fun s ↦ ⨅ (μ : ProbabilityMeasure ℕ) (_ : (μ : Measure ℕ).real {1} = s / (κ : ℝ)),
        (κ : ℝ≥0∞) *
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) +
          alohaGlobalExcess b p ((κ : ℝ) * ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ)) :=
    funext (contractedRate_alohaRateGMC_delivered b p hκ)
  rw [hmap, ← hrate]
  exact (hasLDP_alohaGlobalMC hb hp₀ hp₁ hκ).map
    (isGoodRateFunction_alohaRateGMC hb.le p hκ) continuous_snd

end GlobalMCContraction

/-! ### 3. Pointwise `Remark 1.11` counterexamples (`\eqref{LDPlimit-Multichannel-G}`) -/

section PointwiseRemarkMC

private lemma klDiv_dirac_one_poisson_one_ne_top :
    klDiv (Measure.dirac (1 : ℕ)) (poissonMeasure (1 : ℝ≥0)) ≠ ∞ := by
  have hpoi : poissonMeasure (1 : ℝ≥0) {1} ≠ 0 := fun h0 ↦
    (poissonMeasure_real_singleton_pos 1 zero_lt_one).ne' (by simp [Measure.real, h0])
  refine klDiv_ne_top_iff.mpr ⟨Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_,
    integrable_dirac (by simp)⟩
  by_cases h1 : (1 : ℕ) ∈ s
  · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr h1) hs) hpoi
  · simp [h1]

private lemma singleChannel_inf_one_one_lt_top :
    (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments 1 μ (1, 1)),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (1 / (1 : ℝ))))) < ∞ := by
  have hmom : HasAlohaSingleChannelMoments 1 (Measure.dirac (1 : ℕ)).toProbabilityMeasure (1,
    1) := by
    rw [hasAlohaSingleChannelMoments_iff, Measure.coe_toProbabilityMeasure]
    exact ⟨integrable_dirac (by simp), by simp, by
      rw [Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton 1)]; simp⟩
  refine lt_of_le_of_lt (iInf₂_le (Measure.dirac (1 : ℕ)).toProbabilityMeasure hmom) ?_
  rw [Measure.coe_toProbabilityMeasure, div_one, Real.toNNReal_one]
  exact lt_top_iff_ne_top.mpr klDiv_dirac_one_poisson_one_ne_top

private lemma tendsto_nat_add_one_div_nat :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  push_cast; field_simp

private lemma tendsto_nat_div_nat :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (div_self (Nat.cast_pos.mpr hN).ne').symm

private lemma not_tendsto_neg_inv_log_eventually_zero {f : ℕ → ℝ≥0∞}
    (h0 : ∀ᶠ N : ℕ in atTop, f N = 0) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ¬ Tendsto (fun N : ℕ ↦ -(((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (f N))
        atTop (𝓝 (r : EReal)) := by
  intro hlim
  have htop : ∀ᶠ N : ℕ in atTop,
      -(((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (f N) = ⊤ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), h0] with N hN hPN
    have hpos : (0 : EReal) < (((N : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hN))
    rw [hPN, ENNReal.log_zero, EReal.neg_mul, EReal.mul_bot_of_pos hpos, EReal.neg_bot]
  have hconst : Tendsto (fun N : ℕ ↦ -(((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (f N))
      atTop (𝓝 (⊤ : EReal)) :=
    tendsto_const_nhds.congr' (htop.mono fun _ h ↦ h.symm)
  exact hr (EReal.coe_ennreal_eq_top_iff.mp (tendsto_nhds_unique hlim hconst))

private lemma alohaLocalMC_attempts_eq_of_delivered_eq {b : ℝ} {N : ℕ}
    (ω : AlohaLocalMCConfig b 1 N) (hdel : alohaLocalMCDelivered ω = N) :
    alohaLocalMCAttempts ω = N := by
  have hslot_le : ∀ j : Fin N, alohaLocalMCSlotDelivered ω j ≤ 1 := fun j ↦ by
    rw [alohaLocalMCSlotDelivered_eq_card_unique_channel]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hslot_eq : ∀ j : Fin N, alohaLocalMCSlotDelivered ω j = 1 := fun j ↦ by
    by_contra hne
    have hlt : alohaLocalMCSlotDelivered ω j < 1 := lt_of_le_of_ne (hslot_le j) hne
    have hsum_lt : ∑ i : Fin N, alohaLocalMCSlotDelivered ω i < ∑ _ : Fin N, (1 : ℕ) :=
      Finset.sum_lt_sum (fun i _ ↦ hslot_le i) ⟨j, Finset.mem_univ j, hlt⟩
    rw [← alohaLocalMCDelivered_def, hdel, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one] at hsum_lt
    exact lt_irrefl N hsum_lt
  rw [alohaLocalMCAttempts_def]
  have hatt_slot : ∀ j : Fin N, alohaLocalMCSlotAttempts ω j = 1 := fun j ↦ by
    have hj := hslot_eq j
    rw [alohaLocalMCSlotDelivered_eq_card_unique_channel, Finset.card_eq_one] at hj
    obtain ⟨c, hc⟩ := hj
    have hc_mem : c ∈ Finset.univ.filter fun c' : Fin (max 1 1) ↦
        alohaLocalMCChannelLoad ω j c' = 1 := by
      rw [hc]; exact Finset.mem_singleton_self c
    have hc1 : alohaLocalMCChannelLoad ω j c = 1 := (Finset.mem_filter.mp hc_mem).2
    rw [alohaLocalMCSlotAttempts_eq_sum_channelLoad,
      Finset.sum_eq_single c
        (fun c' _ hc' ↦ absurd (Fin.ext (by have := c'.isLt; have := c.isLt; omega)) hc')
        (fun hmem ↦ absurd (Finset.mem_univ c) hmem), hc1]
  simp_rw [hatt_slot, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

private lemma alohaGlobalMC_attempts_eq_of_delivered_eq {b : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (ω : AlohaGlobalMCConfig b 1 N) (hdel : alohaGlobalMCDelivered ω = N) :
    alohaGlobalMCAttempts ω = N := by
  have hslot_le : ∀ j : Fin N, alohaGlobalMCSlotDelivered ω j ≤ 1 := fun j ↦ by
    rw [alohaGlobalMCSlotDelivered_eq_card_unique_channel]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hslot_eq : ∀ j : Fin N, alohaGlobalMCSlotDelivered ω j = 1 := fun j ↦ by
    by_contra hne
    have hlt : alohaGlobalMCSlotDelivered ω j < 1 := lt_of_le_of_ne (hslot_le j) hne
    have hsum_lt : ∑ i : Fin N, alohaGlobalMCSlotDelivered ω i < ∑ _ : Fin N, (1 : ℕ) :=
      Finset.sum_lt_sum (fun i _ ↦ hslot_le i) ⟨j, Finset.mem_univ j, hlt⟩
    rw [← alohaGlobalMCDelivered_def, hdel, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one] at hsum_lt
    exact lt_irrefl N hsum_lt
  rw [alohaGlobalMCAttempts_def]
  have hatt_slot : ∀ j : Fin N, alohaGlobalMCSlotAttempts ω j = 1 := fun j ↦ by
    have hj := hslot_eq j
    rw [alohaGlobalMCSlotDelivered_eq_card_unique_channel, Finset.card_eq_one] at hj
    obtain ⟨c, hc⟩ := hj
    have hc_mem : c ∈ Finset.univ.filter fun c' : Fin (max 1 1) ↦
        alohaGlobalMCChannelLoad ω (Fin.castLE (Nat.le_max_left N 1) j) c' = 1 := by
      rw [hc]; exact Finset.mem_singleton_self c
    have hc1 : alohaGlobalMCChannelLoad ω (Fin.castLE (Nat.le_max_left N 1) j) c = 1 :=
      (Finset.mem_filter.mp hc_mem).2
    have hsum_ch : alohaGlobalMCSlotAttempts ω j =
        ∑ c' : Fin (max 1 1),
          alohaGlobalMCChannelLoad ω (Fin.castLE (Nat.le_max_left N 1) j) c' := by
      rw [alohaGlobalMCSlotAttempts_def]; simp_rw [alohaGlobalMCChannelLoad_def]
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.2.2.symm.trans (Finset.mem_filter.mp h₂).2.2.2)
    rw [hsum_ch, Finset.sum_eq_single c
        (fun c' _ hc' ↦ absurd (Fin.ext (by have := c'.isLt; have := c.isLt; omega)) hc')
        (fun hmem ↦ absurd (Finset.mem_univ c) hmem), hc1]
  have _ := hN
  simp_rw [hatt_slot, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

/-- Counterexample to the literal pointwise limit `\eqref{LDPlimit-Multichannel-G}` (`Remark 1.11`,
`main.tex:444–448`) for rule `(L)`: at `b = 2, p = 1 / 2, κ = 1` and `(a, s) = (1, 1)` (where
`0 < I_{L,MC}(1, 1) < ∞`), taking `a_N = (N + 1) / N` and `s_N = 1` gives probability `0` for all
`N ≥ 1`. -/
theorem not_ldpLimit_alohaLocalMC :
    ∃ (b p : ℝ) (κ : ℕ) (a s : ℝ) (aSeq sSeq : ℕ → ℝ),
      0 < b ∧ 0 < p ∧ p < 1 ∧ 1 ≤ κ ∧
      0 ≤ a ∧ a ≤ b ∧ 0 ≤ s ∧ s ≤ a ∧
      0 < alohaRateLMC b p κ (a, s) ∧ alohaRateLMC b p κ (a, s) < ∞ ∧
      (∀ N : ℕ, ∃ k : ℕ, aSeq N = (k : ℝ) / (N : ℝ)) ∧
      (∀ N : ℕ, ∃ m : ℕ, sSeq N = (m : ℝ) / (N : ℝ)) ∧
      Tendsto aSeq atTop (𝓝 a) ∧ Tendsto sSeq atTop (𝓝 s) ∧
      ¬ Tendsto (fun N : ℕ ↦
          -(((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (alohaLocalMCMeasure b p κ N
            {ω | (alohaLocalMCAttempts ω : ℝ) = (N : ℝ) * aSeq N ∧
              (alohaLocalMCDelivered ω : ℝ) = (N : ℝ) * sSeq N}))
        atTop (𝓝 (alohaRateLMC b p κ (a, s) : EReal)) := by
  have hpos : 0 < alohaRateLMC 2 (1 / 2) 1 (1, 1) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have heq := (alohaRateLMC_eq_zero_iff (by norm_num) (by norm_num) le_rfl (1, 1)).mp h0
    have h2 := congrArg Prod.snd heq
    rw [alohaThroughputMC_def] at h2; norm_num at h2
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hfin : alohaRateLMC 2 (1 / 2) 1 (1, 1) < ∞ := by
    rw [alohaRateLMC_eq_mul_singleChannel 2 (1 / 2) le_rfl (1, 1), Nat.cast_one, one_mul]
    simpa [mul_one_div] using singleChannel_inf_one_one_lt_top
  have hzero : ∀ᶠ N : ℕ in atTop, alohaLocalMCMeasure 2 (1 / 2) 1 N
      {ω | (alohaLocalMCAttempts ω : ℝ) = (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
        (alohaLocalMCDelivered ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hemp : {ω : AlohaLocalMCConfig 2 1 N |
        (alohaLocalMCAttempts ω : ℝ) = (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
        (alohaLocalMCDelivered ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hatt hdel
      rw [mul_div_cancel₀ _ hN0] at hatt hdel
      have hattN : alohaLocalMCAttempts ω = N + 1 := Nat.cast_injective (by simpa using hatt)
      have hdelN : alohaLocalMCDelivered ω = N := Nat.cast_injective hdel
      have := alohaLocalMC_attempts_eq_of_delivered_eq ω hdelN
      omega
    rw [hemp, measure_empty]
  exact ⟨2, 1 / 2, 1, 1, 1, _, _, by norm_num, by norm_num, by norm_num, le_rfl,
    zero_le_one, by norm_num, zero_le_one, le_rfl, hpos, hfin,
    fun N ↦ ⟨N + 1, rfl⟩, fun N ↦ ⟨N, rfl⟩,
    tendsto_nat_add_one_div_nat, tendsto_nat_div_nat,
    not_tendsto_neg_inv_log_eventually_zero hzero hfin.ne⟩

/-- Counterexample to the literal pointwise limit `\eqref{LDPlimit-Multichannel-G}` (`Remark 1.11`,
`main.tex:444–448`) for rule `(G)` with `0 < p < 1`: at `b = 2, p = 1 / 2, κ = 1` and
`(a, s) = (1, 1)` (where `0 < I_{G,MC}(1, 1) < ∞`), taking `a_N = (N + 1) / N` and `s_N = 1` gives
probability `0` for all `N ≥ 1`. -/
theorem not_ldpLimit_alohaGlobalMC_lt_one :
    ∃ (b p : ℝ) (κ : ℕ) (a s : ℝ) (aSeq sSeq : ℕ → ℝ),
      0 < b ∧ 0 < p ∧ p < 1 ∧ 1 ≤ κ ∧
      0 ≤ a ∧ a ≤ b ∧ 0 ≤ s ∧ s ≤ a ∧
      0 < alohaRateGMC b p κ (a, s) ∧ alohaRateGMC b p κ (a, s) < ∞ ∧
      (∀ N : ℕ, ∃ k : ℕ, aSeq N = (k : ℝ) / (N : ℝ)) ∧
      (∀ N : ℕ, ∃ m : ℕ, sSeq N = (m : ℝ) / (N : ℝ)) ∧
      Tendsto aSeq atTop (𝓝 a) ∧ Tendsto sSeq atTop (𝓝 s) ∧
      ¬ Tendsto (fun N : ℕ ↦
          -(((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (alohaGlobalMCMeasure b p κ N
            {ω | (alohaGlobalMCAttempts ω : ℝ) = (N : ℝ) * aSeq N ∧
              (alohaGlobalMCDelivered ω : ℝ) = (N : ℝ) * sSeq N}))
        atTop (𝓝 (alohaRateGMC b p κ (a, s) : EReal)) := by
  have hpos : 0 < alohaRateGMC 2 (1 / 2) 1 (1, 1) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have heq := (alohaRateGMC_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) le_rfl (1,
      1)).mp h0
    have h2 := congrArg Prod.snd heq
    rw [alohaThroughputMC_def] at h2; norm_num at h2
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hex : alohaGlobalExcess 2 (1 / 2) 1 = 0 := by
    rw [alohaGlobalExcess_of_mem zero_le_one (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_zero]
  have hfin : alohaRateGMC 2 (1 / 2) 1 (1, 1) < ∞ := by
    rw [alohaRateGMC_def, Nat.cast_one, one_mul, hex, add_zero]
    simpa [mul_one_div] using singleChannel_inf_one_one_lt_top
  have hzero : ∀ᶠ N : ℕ in atTop, alohaGlobalMCMeasure 2 (1 / 2) 1 N
      {ω | (alohaGlobalMCAttempts ω : ℝ) = (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
        (alohaGlobalMCDelivered ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hemp : {ω : AlohaGlobalMCConfig 2 1 N |
        (alohaGlobalMCAttempts ω : ℝ) = (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
        (alohaGlobalMCDelivered ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hatt hdel
      rw [mul_div_cancel₀ _ hN0] at hatt hdel
      have hattN : alohaGlobalMCAttempts ω = N + 1 := Nat.cast_injective (by simpa using hatt)
      have hdelN : alohaGlobalMCDelivered ω = N := Nat.cast_injective hdel
      have := alohaGlobalMC_attempts_eq_of_delivered_eq hN ω hdelN
      omega
    rw [hemp, measure_empty]
  exact ⟨2, 1 / 2, 1, 1, 1, _, _, by norm_num, by norm_num, by norm_num, le_rfl,
    zero_le_one, by norm_num, zero_le_one, le_rfl, hpos, hfin,
    fun N ↦ ⟨N + 1, rfl⟩, fun N ↦ ⟨N, rfl⟩,
    tendsto_nat_add_one_div_nat, tendsto_nat_div_nat,
    not_tendsto_neg_inv_log_eventually_zero hzero hfin.ne⟩

/-- Counterexample to the literal pointwise limit `\eqref{LDPlimit-Multichannel-G}` (`Remark 1.11`,
`main.tex:444–448`) for rule `(G)` at `p = 1`: at `b = 1, p = 1, κ = 1` and `(a, s) = (1, 1)` (where
`0 < I_{G,MC}(1, 1) < ∞`), taking `a_N = (N + 1) / N` and `s_N = 1` gives probability `0` for all
`N ≥ 1` because `A_N ≤ ⌊1 · N⌋₊ = N`. -/
theorem not_ldpLimit_alohaGlobalMC_one :
    ∃ (b : ℝ) (κ : ℕ) (a s : ℝ) (aSeq sSeq : ℕ → ℝ),
      0 < b ∧ 1 ≤ κ ∧
      0 ≤ a ∧ a ≤ b ∧ 0 ≤ s ∧ s ≤ a ∧
      0 < alohaRateGMC b 1 κ (a, s) ∧ alohaRateGMC b 1 κ (a, s) < ∞ ∧
      (∀ N : ℕ, ∃ k : ℕ, aSeq N = (k : ℝ) / (N : ℝ)) ∧
      (∀ N : ℕ, ∃ m : ℕ, sSeq N = (m : ℝ) / (N : ℝ)) ∧
      Tendsto aSeq atTop (𝓝 a) ∧ Tendsto sSeq atTop (𝓝 s) ∧
      ¬ Tendsto (fun N : ℕ ↦
          -(((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (alohaGlobalMCMeasure b 1 κ N
            {ω | (alohaGlobalMCAttempts ω : ℝ) = (N : ℝ) * aSeq N ∧
              (alohaGlobalMCDelivered ω : ℝ) = (N : ℝ) * sSeq N}))
        atTop (𝓝 (alohaRateGMC b 1 κ (a, s) : EReal)) := by
  have hpos : 0 < alohaRateGMC 1 1 1 (1, 1) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have heq := (alohaRateGMC_eq_zero_iff zero_le_one zero_le_one le_rfl le_rfl (1, 1)).mp h0
    have h2 := congrArg Prod.snd heq
    rw [alohaThroughputMC_def] at h2; norm_num at h2
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hfin : alohaRateGMC 1 1 1 (1, 1) < ∞ := by
    rw [alohaRateGMC_def, Nat.cast_one, one_mul, alohaGlobalExcess_one_self zero_le_one, add_zero]
    simpa [mul_one, div_one] using singleChannel_inf_one_one_lt_top
  have hzero : ∀ᶠ N : ℕ in atTop, alohaGlobalMCMeasure 1 1 1 N
      {ω | (alohaGlobalMCAttempts ω : ℝ) = (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
        (alohaGlobalMCDelivered ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hemp : {ω : AlohaGlobalMCConfig 1 1 N |
        (alohaGlobalMCAttempts ω : ℝ) = (N : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
        (alohaGlobalMCDelivered ω : ℝ) = (N : ℝ) * ((N : ℝ) / (N : ℝ))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hatt _
      rw [mul_div_cancel₀ _ hN0] at hatt
      have hattN : alohaGlobalMCAttempts ω = N + 1 := Nat.cast_injective (by simpa using hatt)
      have hle : alohaGlobalMCAttempts ω ≤ N := by
        rw [alohaGlobalMCAttempts_eq_card_true hN ω]
        have hm : alohaParticipants 1 N = N := by simpa using alohaParticipants_natCast 1 N
        exact (Finset.card_filter_le _ _).trans_eq ((Finset.card_fin _).trans hm)
      omega
    rw [hemp, measure_empty]
  exact ⟨1, 1, 1, 1, _, _, zero_lt_one, le_rfl,
    zero_le_one, le_rfl, zero_le_one, le_rfl, hpos, hfin,
    fun N ↦ ⟨N + 1, rfl⟩, fun N ↦ ⟨N, rfl⟩,
    tendsto_nat_add_one_div_nat, tendsto_nat_div_nat,
    not_tendsto_neg_inv_log_eventually_zero hzero hfin.ne⟩

end PointwiseRemarkMC

/-! ### 4. Global-rule Laws of Large Numbers (`Corollaries 1.12 (G) & 1.13 (G)`) -/

section GlobalLLNs

private lemma isExponentiallyTight_alohaGlobalIBLaw_aux {b p : ℝ} (hb : 0 ≤ b) (κ : ℕ) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaGlobalIBLaw b p κ) := by
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (b, b, 1)
  refine isExponentiallyTight_of_eventually_measure_compl_eq_zero (alohaGlobalIBLaw b p κ)
    (K := K) isCompact_Icc ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [alohaGlobalIBLaw_def,
    Measure.map_apply (measurable_of_finite _) isCompact_Icc.isClosed.measurableSet.compl]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hemp : alohaGlobalIBScaled κ ⁻¹' Kᶜ = (∅ : Set (AlohaGlobalIBConfig b N)) := by
    ext ω
    have hdel_le : alohaGlobalIBDelivered κ ω ≤ alohaGlobalIBAttempts ω := by
      rw [alohaGlobalIBDelivered_def, alohaGlobalIBAttempts_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [alohaGlobalIBSlotDelivered_def]
      split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hatt_le : alohaGlobalIBAttempts ω ≤ alohaParticipants b N := by
      rw [alohaGlobalIBAttempts_eq_card_true hN ω]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
    have hatt_b : (alohaGlobalIBAttempts ω : ℝ) / (N : ℝ) ≤ b :=
      (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hatt_le).trans (alohaParticipants_le_mul hb N))
    have hdel_b : (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ) ≤ b :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdel_le) hNpos.le).trans hatt_b
    have hsuc_le : alohaGlobalIBSuccessSlots κ ω ≤ N := by
      rw [alohaGlobalIBSuccessSlots_def]
      calc ∑ j : Fin N, alohaGlobalIBSlotSuccess κ ω j ≤ ∑ _ : Fin N, (1 : ℕ) :=
            Finset.sum_le_sum fun j _ ↦ by rw [alohaGlobalIBSlotSuccess_def]; split_ifs <;> omega
        _ = N := by simp
    have hsuc_1 : (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).mpr (Nat.cast_le.mpr hsuc_le)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Prod.le_def,
      alohaGlobalIBScaled_fst, alohaGlobalIBScaled_snd_fst, alohaGlobalIBScaled_snd_snd,
      K, Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨⟨by positivity, by positivity, by positivity⟩, ⟨hatt_b, hdel_b, hsuc_1⟩⟩
  rw [hemp, measure_empty]

private lemma hasLDP_alohaGlobalIB_aux {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (κ : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) (alohaGlobalIBLaw b p κ) (alohaRateGIB b p κ) := by
  let w : ℕ → ℝ × ℝ := fun k ↦ (if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then (1 : ℝ) else 0)
  have hwB : ∀ k : ℕ, ‖w k‖ ≤ (κ : ℝ) + 1 := fun k ↦ by
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · by_cases hk : k ≤ κ
      · simp only [w, hk, ↓reduceIte, Real.norm_of_nonneg (Nat.cast_nonneg k)]
        linarith [show (k : ℝ) ≤ (κ : ℝ) from Nat.cast_le.mpr hk]
      · simp only [w, hk, ↓reduceIte, norm_zero]; positivity
    · by_cases hk : k ≤ κ
      · simp only [w, hk, ↓reduceIte, norm_one]
        linarith [show (0 : ℝ) ≤ (κ : ℝ) by positivity]
      · simp only [w, hk, ↓reduceIte, norm_zero]; positivity
  have hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ)) :=
    continuous_integral_discrete_bounded_prod
      (fun k ↦ if k ≤ κ then (k : ℝ) else 0) (fun k ↦ if k ≤ κ then (1 : ℝ) else 0)
      (B := (κ : ℝ) + 1) (by positivity)
      (fun k ↦ by
        by_cases hk : k ≤ κ
        · simp only [hk, ↓reduceIte]
          rw [abs_of_nonneg (Nat.cast_nonneg k)]
          linarith [show (k : ℝ) ≤ (κ : ℝ) from Nat.cast_le.mpr hk]
        · simp only [hk, ↓reduceIte, abs_zero]; positivity)
      (fun k ↦ by
        by_cases hk : k ≤ κ
        · simp only [hk, ↓reduceIte, abs_one]; linarith [show (0 : ℝ) ≤ (κ : ℝ) by positivity]
        · simp only [hk, ↓reduceIte, abs_zero]; positivity)
  have hmom_iff : ∀ (μ : ProbabilityMeasure ℕ) (x : ℝ × ℝ × ℝ),
      HasAlohaIBMoments κ μ x ↔
        Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / ((1 : ℕ) : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((1 : ℕ) : ℝ)⁻¹ • x.2 := fun μ x ↦ by
    rw [hasAlohaIBMoments_iff_integral]
    have hi₁ : Integrable (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (κ : ℝ)
        (Eventually.of_forall fun k ↦ by
          by_cases hk : k ≤ κ
          · simp only [hk, ↓reduceIte, Real.norm_of_nonneg (Nat.cast_nonneg k)]
            exact Nat.cast_le.mpr hk
          · simp only [hk, ↓reduceIte, norm_zero]; positivity)
    have hi₂ : Integrable (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Eventually.of_forall fun k ↦ by by_cases hk : k ≤ κ <;> simp [hk])
    have hw_eq : ∫ k, w k ∂(μ : Measure ℕ) =
        (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂(μ : Measure ℕ),
         (μ : Measure ℕ).real (Set.Iic κ)) := by
      have hfn : (fun k : ℕ ↦ if k ≤ κ then (1 : ℝ) else 0) = (Set.Iic κ).indicator 1 := by
        ext k; simp [Set.indicator_apply]
      refine Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm ?_
      have h2 : (∫ k, w k ∂(μ : Measure ℕ)).2 =
          ∫ k : ℕ, (if k ≤ κ then (1 : ℝ) else 0) ∂(μ : Measure ℕ) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm
      rw [h2, hfn, integral_indicator_one measurableSet_Iic]
    rw [hw_eq, Nat.cast_one, div_one, inv_one, one_smul, Prod.ext_iff]
  have hI_def : ∀ x : ℝ × ℝ × ℝ, alohaRateLIB b p κ x = ((1 : ℕ) : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / ((1 : ℕ) : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = ((1 : ℕ) : ℝ)⁻¹ • x.2),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))) :=
    fun x ↦ by
      rw [alohaRateLIB_def, show ((1 : ℕ) : ℝ≥0∞) = 1 from Nat.cast_one, one_mul,
        show b * p / ((1 : ℕ) : ℝ) = b * p by norm_num]
      congr 1; funext μ; exact iInf_congr_Prop (hmom_iff μ x) fun _ ↦ rfl
  have hLDP_Q : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (Measure.pi fun _ : Fin (1 * N) ↦
        poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
          (fun z : Fin (1 * N) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) (alohaRateLIB b p κ) := by
    have h0 := (hasLDP_pi_poisson_feature le_rfl (b * p / ((1 : ℕ) : ℝ)) w
      (measurable_of_countable w) hw_cont).1
    have hμ_eq : (fun n : ℕ ↦ (Measure.pi fun _ : Fin (1 * (n + 1)) ↦
        poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
          (fun z : Fin (1 * (n + 1)) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (n + 1 : ℝ), ((n + 1 : ℝ))⁻¹ • ∑ j, w (z j)))) =
        (fun n : ℕ ↦ (Measure.pi fun _ : Fin (1 * (n + 1)) ↦
          poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
            (fun z : Fin (1 * (n + 1)) → ℕ ↦
              ((∑ j, (z j : ℝ)) / ((n + 1 : ℕ) : ℝ),
                (((n + 1 : ℕ) : ℝ))⁻¹ • ∑ j, w (z j)))) := by
      funext n; simp [Nat.cast_add, Nat.cast_one]
    have hrate_eq : (fun x : ℝ × ℝ × ℝ ↦ ((1 : ℕ) : ℝ≥0∞) *
        ⨅ (μ : ProbabilityMeasure ℕ)
          (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
            ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / ((1 : ℕ) : ℝ) ∧
            ∫ k, w k ∂(μ : Measure ℕ) = ((1 : ℕ) : ℝ)⁻¹ • x.2),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ))))) =
        alohaRateLIB b p κ :=
      funext fun x ↦ (hI_def x).symm
    have h1 : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (1 * (n + 1)) ↦
          poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
            (fun z : Fin (1 * (n + 1)) → ℕ ↦
              ((∑ j, (z j : ℝ)) / ((n + 1 : ℕ) : ℝ),
                (((n + 1 : ℕ) : ℝ))⁻¹ • ∑ j, w (z j)))) (alohaRateLIB b p κ) := by
      rw [← hμ_eq, ← hrate_eq]
      exact h0
    exact hasLDP_nat_of_add_one (μ := fun N : ℕ ↦ (Measure.pi fun _ : Fin (1 * N) ↦
      poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
        (fun z : Fin (1 * N) → ℕ ↦
          ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))) h1
  have hP_RN : ∀ N, 1 ≤ N → ∀ E : Set (ℝ × ℝ × ℝ), MeasurableSet E →
      (alohaGlobalIBLaw b p κ N).real E = ∑ a ∈ Finset.Iic (alohaParticipants b N),
        ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
          ((Measure.pi fun _ : Fin (1 * N) ↦
            poissonMeasure (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))).map
            (fun z : Fin (1 * N) → ℕ ↦
              ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
            ({y : ℝ × ℝ × ℝ | y.1 = (a : ℝ) / (N : ℝ)} ∩ E) := by
    intro N hN E hE
    let e : Fin (max N 1) ≃ Fin (1 * N) :=
      (Fin.castOrderIso (Nat.max_eq_left hN)).toEquiv.trans
        (Fin.castOrderIso (Nat.one_mul N).symm).toEquiv
    let eN : Fin N ≃ Fin (max N 1) := (Fin.castOrderIso (Nat.max_eq_left hN)).symm.toEquiv
    rw [alohaGlobalIBLaw_def]
    refine hasRN_of_hasLaw_bind_multinomial (measurable_of_countable _)
      (hasLaw_alohaGlobalIBSlotCounts b p N)
      (fun ω ↦ by
        have hslot : ∀ j : Fin N, alohaGlobalIBSlotAttempts ω j =
            (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = eN j).card := fun j ↦ by
          simp [alohaGlobalIBSlotAttempts_def,
            show Fin.castLE (Nat.le_max_left N 1) j = eN j from rfl]
        rw [← Equiv.sum_comp eN fun j' ↦
          (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card]
        simp_rw [← hslot, ← alohaGlobalIBAttempts_def]
        rw [alohaGlobalIBAttempts_eq_card_true hN ω]
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))
      (Real.toNNReal_pos.mpr (by positivity)) (Real.toNNReal (b * p / ((1 : ℕ) : ℝ)))
      (fun j' ↦ by simpa [div_one] using alohaUniformSimplex_scale_eq hb hp₀ hN j')
      hN e w (alohaGlobalIBScaled κ) (fun ω ↦ ?_) hE
    let c : Fin (max N 1) → ℕ := fun j' ↦
      (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
    have hslot : ∀ j : Fin N, alohaGlobalIBSlotAttempts ω j = c (eN j) := fun j ↦ by
      simp [alohaGlobalIBSlotAttempts_def, c,
        show Fin.castLE (Nat.le_max_left N 1) j = eN j from rfl]
    rw [alohaGlobalIBScaled_def]
    ext
    · rw [alohaGlobalIBAttempts_def]; simp_rw [hslot]
      rw [Equiv.sum_comp eN c, Nat.cast_sum]
    · rw [alohaGlobalIBDelivered_def]; simp_rw [alohaGlobalIBSlotDelivered_def, hslot]
      rw [Equiv.sum_comp eN fun j' ↦ if c j' ≤ κ then c j' else 0, Nat.cast_sum,
        Prod.smul_fst, smul_eq_mul, Prod.fst_sum, div_eq_inv_mul]
      congr 1; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      dsimp only [w, c]; split_ifs <;> simp
    · rw [alohaGlobalIBSuccessSlots_def]; simp_rw [alohaGlobalIBSlotSuccess_def, hslot]
      rw [Equiv.sum_comp eN fun j' ↦ if c j' ≤ κ then 1 else 0, Nat.cast_sum,
        Prod.smul_snd, smul_eq_mul, Prod.snd_sum, div_eq_inv_mul]
      congr 1; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      dsimp only [w, c]; split_ifs <;> simp
  have hres := hasLDP_globalAloha_of_rn hb hp₀ hp₁ le_rfl w (by positivity) hwB
    (alohaGlobalIBLaw b p κ) (alohaRateLIB b p κ) hI_def hLDP_Q hP_RN
    (isExponentiallyTight_alohaGlobalIBLaw_aux hb.le κ)
  rwa [show (fun x ↦ alohaRateLIB b p κ x + alohaGlobalExcess b p x.1) = alohaRateGIB b p κ from
    funext fun _ ↦ alohaRateGIB_def.symm] at hres

private lemma limsup_log_closed_lt_zero_of_hasLDP_mc {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I)
    {F : Set X} (hF : IsClosed F) (hc : 0 < sInf (I '' F)) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (μ N F)) atTop < 0 := by
  have hup := hLDP.upper_bound F hF
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at hup
  refine hup.trans_lt ?_
  rw [← sInf_image, EReal.neg_lt_zero]; exact EReal.coe_ennreal_pos.mpr hc

private lemma eventually_compl_ball_le_exp_of_map_mc {Ω : ℕ → Type*} {X : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {f : ∀ N, Ω N → X} (hf : ∀ N, Measurable (f N)) {μ : ℕ → Measure X}
    (hμ : ∀ N, μ N = (P N).map (f N)) {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      P N {ω | δ ≤ dist (f N ω) x₀} ≤ ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) := by
  have _ : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ ⟨by
    rw [hμ N, Measure.map_apply (hf N) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have heq : ∀ N, P N {ω | δ ≤ dist (f N ω) x₀} = μ N (Metric.ball x₀ δ)ᶜ := fun N ↦ by
    rw [hμ N, Measure.map_apply (hf N) Metric.isOpen_ball.isClosed_compl.measurableSet]
    congr 1; ext ω; simp [not_lt]
  have hup := limsup_log_closed_lt_zero_of_hasLDP_mc hLDP Metric.isOpen_ball.isClosed_compl
    (sInf_compl_ball_pos_of_unique_zero hI hzero hδ)
  obtain ⟨r, hr_lt0, hr_up⟩ := EReal.exists_between_coe_real hup
  let γ : ℝ := -r; have hγ : 0 < γ := neg_pos.mpr (EReal.coe_lt_coe_iff.mp hr_up)
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hr_lt0, eventually_ge_atTop 1] with N hN hN1
  rw [heq N]
  rcases eq_or_ne (μ N (Metric.ball x₀ δ)ᶜ) 0 with h0 | hne0
  · simp [h0]
  · have htop : μ N (Metric.ball x₀ δ)ᶜ ≠ ∞ := measure_ne_top _ _
    have hreal_pos : 0 < (μ N).real (Metric.ball x₀ δ)ᶜ := ENNReal.toReal_pos hne0 htop
    rw [ENNReal.log_pos_real hne0 htop, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hN
    have hlog : Real.log ((μ N).real (Metric.ball x₀ δ)ᶜ) ≤ -γ * (N : ℝ) := by
      have hmul := (inv_mul_lt_iff₀ (by exact_mod_cast hN1 : (0 : ℝ) < (N : ℝ))).mp hN
      rw [Measure.real_def]; dsimp [γ]; linarith [mul_comm (N : ℝ) r]
    calc μ N (Metric.ball x₀ δ)ᶜ = ENNReal.ofReal ((μ N).real (Metric.ball x₀ δ)ᶜ) :=
          (ofReal_measureReal htop).symm
      _ ≤ ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
          ENNReal.ofReal_le_ofReal
            ((Real.exp_log hreal_pos).symm.trans_le (Real.exp_le_exp.mpr hlog))

private lemma tendsto_compl_ball_of_map_mc {Ω : ℕ → Type*} {X : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {f : ∀ N, Ω N → X} (hf : ∀ N, Measurable (f N)) {μ : ℕ → Measure X}
    (hμ : ∀ N, μ N = (P N).map (f N)) {I : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹) μ I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | δ ≤ dist (f N ω) x₀}) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hev⟩ := eventually_compl_ball_le_exp_of_map_mc hf hμ hLDP hI hzero hδ
  have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (-γ * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hγ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev] with N hN; rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hN

private lemma tendsto_margin_of_dist_mc {Ω : ℕ → Type*} {X : Type*}
    [∀ N, MeasurableSpace (Ω N)] [PseudoMetricSpace X]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {f : ∀ N, Ω N → X} {x₀ : X} {δ : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ (P N).real {ω | δ ≤ dist (f N ω) x₀}) atTop (𝓝 0))
    {g : ∀ N, Ω N → ℝ} {y₀ : ℝ} (hle : ∀ N ω, |g N ω - y₀| ≤ dist (f N ω) x₀) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | δ ≤ |g N ω - y₀|}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ measureReal_nonneg)
    fun N ↦ measureReal_mono fun ω hω ↦ hω.trans (hle N ω)

/-- Exponential decay rate (`Corollary 1.12 (G)`) outside any `δ`-ball around
`(a_p, s_{IB}(p, κ), r_{IB}(p, κ))` under `ℙ^{(N)}_{G,IB}` (`0 < b`, `0 < p ≤ 1`). -/
theorem limsup_log_alohaGlobalIB_compl_ball_lt_zero {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (κ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (alohaGlobalIBLaw b p κ N
      (Metric.ball (alohaAttemptRate b p, alohaThroughputIB b p κ,
        alohaSlotSuccessRateIB b p κ) δ)ᶜ)) atTop < 0 :=
  limsup_log_closed_lt_zero_of_hasLDP_mc (hasLDP_alohaGlobalIB_aux hb hp₀ hp₁ κ)
    Metric.isOpen_ball.isClosed_compl
    (sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_alohaRateGIB hb.le p κ)
      (alohaRateGIB_eq_zero_iff hb.le hp₀.le hp₁ κ) hδ)

/-- Explicit exponential concentration (`Corollary 1.12 (G)`) for `(A_N, S_N, R_N) / N` under
`ℙ^{(N)}_{G,IB}` (`0 < b`, `0 < p ≤ 1`). -/
theorem eventually_alohaGlobalIB_compl_ball_le_exp {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (κ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      alohaGlobalIBMeasure b p N {ω | δ ≤ dist (alohaGlobalIBScaled κ ω)
        (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ)} ≤
        ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
  eventually_compl_ball_le_exp_of_map_mc (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ alohaGlobalIBLaw_def) (hasLDP_alohaGlobalIB_aux hb hp₀ hp₁ κ)
    (isGoodRateFunction_alohaRateGIB hb.le p κ)
    (alohaRateGIB_eq_zero_iff hb.le hp₀.le hp₁ κ) hδ

/-- Weak Law of Large Numbers (`Corollary 1.12 (G)`): convergence in probability of
`(A_N, S_N, R_N) / N` to `(a_p, s_{IB}(p, κ), r_{IB}(p, κ))` under `ℙ^{(N)}_{G,IB}`
(`0 < b`, `0 < p ≤ 1`). -/
theorem tendsto_alohaGlobalIB_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (κ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalIBMeasure b p N).real {ω | δ ≤ dist (alohaGlobalIBScaled κ ω)
      (alohaAttemptRate b p, alohaThroughputIB b p κ, alohaSlotSuccessRateIB b p κ)})
      atTop (𝓝 0) :=
  tendsto_compl_ball_of_map_mc (fun _ ↦ measurable_of_finite _) (fun _ ↦ alohaGlobalIBLaw_def)
    (hasLDP_alohaGlobalIB_aux hb hp₀ hp₁ κ) (isGoodRateFunction_alohaRateGIB hb.le p κ)
    (alohaRateGIB_eq_zero_iff hb.le hp₀.le hp₁ κ) hδ

/-- Marginal Weak Law of Large Numbers for `A_N / N` under `ℙ^{(N)}_{G,IB}`
(`0 < b`, `0 < p ≤ 1`). -/
theorem tendsto_alohaGlobalIB_attempts_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (κ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalIBMeasure b p N).real
      {ω | δ ≤ |(alohaGlobalIBAttempts ω : ℝ) / (N : ℝ) - alohaAttemptRate b p|}) atTop (𝓝 0) :=
  tendsto_margin_of_dist_mc (tendsto_alohaGlobalIB_in_prob hb hp₀ hp₁ κ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, ← alohaGlobalIBScaled_fst, Real.dist_eq]; exact le_max_left _ _

/-- Marginal Weak Law of Large Numbers for `S_N / N` under `ℙ^{(N)}_{G,IB}`
(`0 < b`, `0 < p ≤ 1`). -/
theorem tendsto_alohaGlobalIB_delivered_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (κ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalIBMeasure b p N).real
      {ω | δ ≤ |(alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ) - alohaThroughputIB b p κ|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist_mc (tendsto_alohaGlobalIB_in_prob hb hp₀ hp₁ κ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, Prod.dist_eq, ← alohaGlobalIBScaled_snd_fst, Real.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- Marginal Weak Law of Large Numbers for `R_N / N` under `ℙ^{(N)}_{G,IB}`
(`0 < b`, `0 < p ≤ 1`). -/
theorem tendsto_alohaGlobalIB_successSlots_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (κ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalIBMeasure b p N).real
      {ω | δ ≤ |(alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ) - alohaSlotSuccessRateIB b p κ|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist_mc (tendsto_alohaGlobalIB_in_prob hb hp₀ hp₁ κ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, Prod.dist_eq, ← alohaGlobalIBScaled_snd_snd, Real.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- Exponential decay rate (`Corollary 1.13 (G)`) outside any `δ`-ball around
`(a_p, s_{MC}(p, κ))` under `ℙ^{(N)}_{G,MC}` (`0 < b`, `0 < p ≤ 1`, `1 ≤ κ`). -/
theorem limsup_log_alohaGlobalMC_compl_ball_lt_zero {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) * ENNReal.log (alohaGlobalMCLaw b p κ N
      (Metric.ball (alohaAttemptRate b p, alohaThroughputMC b p κ) δ)ᶜ)) atTop < 0 :=
  limsup_log_closed_lt_zero_of_hasLDP_mc (hasLDP_alohaGlobalMC hb hp₀ hp₁ hκ)
    Metric.isOpen_ball.isClosed_compl
    (sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_alohaRateGMC hb.le p hκ)
      (alohaRateGMC_eq_zero_iff hb.le hp₀.le hp₁ hκ) hδ)

/-- Explicit exponential concentration (`Corollary 1.13 (G)`) for `(A_N, S_N) / N` under
`ℙ^{(N)}_{G,MC}` (`0 < b`, `0 < p ≤ 1`, `1 ≤ κ`). -/
theorem eventually_alohaGlobalMC_compl_ball_le_exp {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      alohaGlobalMCMeasure b p κ N
        {ω | δ ≤ dist (alohaGlobalMCScaled ω) (alohaAttemptRate b p, alohaThroughputMC b p κ)} ≤
        ENNReal.ofReal (Real.exp (-γ * (N : ℝ))) :=
  eventually_compl_ball_le_exp_of_map_mc (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ alohaGlobalMCLaw_def) (hasLDP_alohaGlobalMC hb hp₀ hp₁ hκ)
    (isGoodRateFunction_alohaRateGMC hb.le p hκ)
    (alohaRateGMC_eq_zero_iff hb.le hp₀.le hp₁ hκ) hδ

/-- Weak Law of Large Numbers (`Corollary 1.13 (G)`): convergence in probability of
`(A_N, S_N) / N` to `(a_p, s_{MC}(p, κ))` under `ℙ^{(N)}_{G,MC}`
(`0 < b`, `0 < p ≤ 1`, `1 ≤ κ`). -/
theorem tendsto_alohaGlobalMC_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalMCMeasure b p κ N).real
      {ω | δ ≤ dist (alohaGlobalMCScaled ω) (alohaAttemptRate b p, alohaThroughputMC b p κ)})
      atTop (𝓝 0) :=
  tendsto_compl_ball_of_map_mc (fun _ ↦ measurable_of_finite _) (fun _ ↦ alohaGlobalMCLaw_def)
    (hasLDP_alohaGlobalMC hb hp₀ hp₁ hκ) (isGoodRateFunction_alohaRateGMC hb.le p hκ)
    (alohaRateGMC_eq_zero_iff hb.le hp₀.le hp₁ hκ) hδ

/-- Marginal Weak Law of Large Numbers for `A_N / N` under `ℙ^{(N)}_{G,MC}`
(`0 < b`, `0 < p ≤ 1`, `1 ≤ κ`). -/
theorem tendsto_alohaGlobalMC_attempts_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalMCMeasure b p κ N).real
      {ω | δ ≤ |(alohaGlobalMCAttempts ω : ℝ) / (N : ℝ) - alohaAttemptRate b p|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist_mc (tendsto_alohaGlobalMC_in_prob hb hp₀ hp₁ hκ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, ← alohaGlobalMCScaled_fst, Real.dist_eq]; exact le_max_left _ _

/-- Marginal Weak Law of Large Numbers for `S_N / N` under `ℙ^{(N)}_{G,MC}`
(`0 < b`, `0 < p ≤ 1`, `1 ≤ κ`). -/
theorem tendsto_alohaGlobalMC_delivered_in_prob {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (alohaGlobalMCMeasure b p κ N).real
      {ω | δ ≤ |(alohaGlobalMCDelivered ω : ℝ) / (N : ℝ) - alohaThroughputMC b p κ|})
      atTop (𝓝 0) :=
  tendsto_margin_of_dist_mc (tendsto_alohaGlobalMC_in_prob hb hp₀ hp₁ hκ hδ) fun _ ω ↦ by
    rw [Prod.dist_eq, ← alohaGlobalMCScaled_snd, Real.dist_eq]; exact le_max_right _ _

end GlobalLLNs

end Papers.arxiv_2301_08180
