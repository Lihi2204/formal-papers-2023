module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2302_12489.ThresholdOptimization

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Random Censoring Model and CSI-Censoring Throughput Gain

Formalization in Lean under standard Lean axioms of the independent Bernoulli random-censoring model
(Section IV & Section IV-A of `arXiv:2302.12489v1`), its equivalence to uncensored (`\nu = 0`)
IRSA at active load `L p_a`, first-order stochastic dominance of active-user channels under CSI
censoring versus random censoring, optimal random-censoring participation
`p_a = \min(1, L_{a,\mathrm{opt}} / L)`, and the strict `> 4x` peak throughput advantage of
CSI-based censoring over random censoring on the truncated Soliton benchmark at
`\rho_0 = 10, \gamma_{\mathrm{th}} = 10`.

## Main declarations

* `Papers.«arxiv-2302.12489».randomCensoringUserLaw`,
  `Papers.«arxiv-2302.12489».randomCensoring_expected_activeLoad`,
  `Papers.«arxiv-2302.12489».randomCensoring_cond_channel_law`,
  `Papers.«arxiv-2302.12489».randomCensoring_intraSlotDecodingProb_eq`: independent
  `(\mathrm{Exp}(1), \mathrm{Bernoulli}(p))` random-censoring model and invariance of the active
  channel law and intra-slot decoding probability.
* `Papers.«arxiv-2302.12489».randomCensoringThroughput`,
  `Papers.«arxiv-2302.12489».randomCensoringThroughput_eq_uncensored`,
  `Papers.«arxiv-2302.12489».csiCensoring_channel_stochDom_randomCensoring`,
  `Papers.«arxiv-2302.12489».optimalRandomParticipation`,
  `Papers.«arxiv-2302.12489».randomCensoringThroughput_optimalRandomParticipation_ge`:
  equivalence of random censoring to uncensored IRSA at active load `L p_a`, strict stochastic
  dominance of CSI-censored channel power, and constant-throughput regulation under optimal random
  censoring.
* `Papers.«arxiv-2302.12489».truncatedSolitonDist_zeroActivePLR_above_threshold`,
  `Papers.«arxiv-2302.12489».truncatedSolitonDist_global_zeroActivePLR_optimalThreshold`,
  `Papers.«arxiv-2302.12489».randomCensoringThroughput_truncatedSoliton_lt`,
  `Papers.«arxiv-2302.12489».csiCensoring_four_times_gain_over_randomCensoring`,
  `Papers.«arxiv-2302.12489».csiCensoring_four_times_gain_over_optimalRandomCensoring`: global
  `3 / 4 = 0.75` throughput with zero active PLR for CSI censoring versus strict `< 3 / 16`
  throughput upper bound for random censoring, establishing a strict `> 4x` peak throughput gain.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`):

* Section IV & Section IV-A ("Impact of random censoring", lines 354--465):
  `randomCensoringUserLaw`, `randomCensoring_expected_activeLoad`,
  `randomCensoring_cond_channel_law`, `randomCensoring_intraSlotDecodingProb_eq`,
  `randomCensoringThroughput`, `randomCensoringThroughput_eq_uncensored`,
  `csiCensoring_channel_stochDom_randomCensoring`, `optimalRandomParticipation`,
  `randomCensoringThroughput_optimalRandomParticipation_ge`,
  `truncatedSolitonDist_zeroActivePLR_above_threshold`,
  `truncatedSolitonDist_global_zeroActivePLR_optimalThreshold`,
  `randomCensoringThroughput_truncatedSoliton_lt`,
  `csiCensoring_four_times_gain_over_randomCensoring`,
  `csiCensoring_four_times_gain_over_optimalRandomCensoring`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators Topology unitInterval

namespace Papers.arxiv_2302_12489

/-! ### Independent Bernoulli random censoring model (Section IV-A) -/

/-- Joint probability law `(h^2, B)` of a single user under independent random censoring with
participation probability `p \in [0, 1]`: `h^2 \sim \mathrm{Exp}(1)` independent of
`B \sim \mathrm{Bernoulli}(p)`. -/
noncomputable def randomCensoringUserLaw (p : I) : Measure (ℝ × Bool) :=
  (ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.bernoulliMeasure true false p)

/-- Definitional unfolding of `randomCensoringUserLaw`. -/
theorem randomCensoringUserLaw_def (p : I) :
    randomCensoringUserLaw p =
      (ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.bernoulliMeasure true false p) := rfl

instance instIsProbabilityMeasureRandomCensoringUserLaw (p : I) :
    IsProbabilityMeasure (randomCensoringUserLaw p) := by
  have hprob0 : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [randomCensoringUserLaw_def]
  infer_instance

/-- Under independent random censoring with participation probability `p \in [0, 1]`, the
expected active load across `M` users and `T` slots equals `L \cdot p = (M / T) \cdot p`. -/
theorem randomCensoring_expected_activeLoad (M T : ℕ) (p : I) :
    ∫ ω : Fin M → ℝ × Bool,
      (∑ m : Fin M, if (ω m).2 then (1 : ℝ) else 0) / (T : ℝ)
      ∂(Measure.pi fun _ : Fin M ↦ randomCensoringUserLaw p) =
      ((M : ℝ) / (T : ℝ)) * (p : ℝ) := by
  let μ := randomCensoringUserLaw p
  have hpi : IsProbabilityMeasure (Measure.pi fun _ : Fin M ↦ μ) := inferInstance
  have hint_m : ∀ m : Fin M,
      ∫ ω : Fin M → ℝ × Bool, (if (ω m).2 then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin M ↦ μ) = (p : ℝ) := by
    intro m
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ μ) m
    let g : ℝ × Bool → ℝ := fun x ↦ if x.2 then (1 : ℝ) else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_eq.preimage measurable_snd) measurable_const measurable_const
    have hind : g = ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp [g, Set.indicator_apply]
    have hset_meas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) :=
      MeasurableSet.univ.prod (measurableSet_singleton true)
    change (∫ ω : Fin M → ℝ × Bool, g (Function.eval m ω)
      ∂(Measure.pi fun _ : Fin M ↦ μ)) = (p : ℝ)
    rw [← integral_map hmp.aemeasurable hg_meas.aestronglyMeasurable, hmp.map_eq,
      hind, integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
    dsimp only [μ]
    rw [randomCensoringUserLaw_def, Measure.prod_prod]
    have hprob0 : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
    rw [measure_univ, one_mul, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton true) rfl Bool.false_ne_true]
    simp
  have hsum : ∀ s : Finset (Fin M),
      ∫ ω : Fin M → ℝ × Bool, (∑ m ∈ s, if (ω m).2 then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin M ↦ μ) = ∑ m ∈ s, (p : ℝ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hint_a : Integrable (fun ω : Fin M → ℝ × Bool ↦ if (ω a).2 then (1 : ℝ) else 0)
          (Measure.pi fun _ : Fin M ↦ μ) :=
        Integrable.of_bound (Measurable.aestronglyMeasurable
          (Measurable.ite (measurableSet_eq.preimage (measurable_snd.comp (measurable_pi_apply a)))
            measurable_const measurable_const)) 1 (ae_of_all _ fun ω ↦ by
          split_ifs <;> norm_num)
      have hint_s : Integrable
          (fun ω : Fin M → ℝ × Bool ↦ ∑ m ∈ s, if (ω m).2 then (1 : ℝ) else 0)
          (Measure.pi fun _ : Fin M ↦ μ) :=
        Integrable.of_bound (Measurable.aestronglyMeasurable
          (Finset.measurable_sum s fun m _ ↦
            Measurable.ite (measurableSet_eq.preimage
              (measurable_snd.comp (measurable_pi_apply m)))
              measurable_const measurable_const)) (M : ℝ) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦ by split_ifs <;> norm_num)]
          calc
            (∑ m ∈ s, if (ω m).2 then (1 : ℝ) else 0)
              ≤ ∑ _m ∈ s, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by split_ifs <;> norm_num
            _ = (s.card : ℝ) := by simp
            _ ≤ (M : ℝ) := by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin M)))
      rw [integral_add hint_a hint_s, hint_m a, ih]
  rw [integral_div, hsum Finset.univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Conditioned on participation (`\omega.2 = \mathrm{true}` with `0 < p`), the channel power law
of an active user under random censoring is `truncExpMeasure 0` (`\mathrm{Exp}(1)`), identical to
uncensored IRSA. -/
theorem randomCensoring_cond_channel_law (p : I) (hp : 0 < (p : ℝ)) :
    ((randomCensoringUserLaw p)[|Set.univ ×ˢ ({true} : Set Bool)]).map Prod.fst =
      truncExpMeasure 0 := by
  have hprob0 : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h0_eq : truncExpMeasure 0 = ProbabilityTheory.expMeasure 1 := by
    simpa using truncExpMeasure_eq_map_add le_rfl
  rw [h0_eq, randomCensoringUserLaw_def]
  let μ₀ := ProbabilityTheory.expMeasure (1 : ℝ)
  let β := ProbabilityTheory.bernoulliMeasure true false p
  let S : Set (ℝ × Bool) := Set.univ ×ˢ ({true} : Set Bool)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton true)
  have hS_eq : (μ₀.prod β) S = β {true} := by
    dsimp only [S]
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hbeta_ne0 : β {true} ≠ 0 := by
    intro h0
    have hr : (β {true}).toReal = 0 := by rw [h0, ENNReal.toReal_zero]
    have hrp : (β {true}).toReal = (p : ℝ) := by
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
        (measurableSet_singleton true) rfl Bool.false_ne_true]
      simp
    linarith
  have hbeta_netop : β {true} ≠ ⊤ := measure_ne_top β {true}
  ext A hA
  rw [Measure.map_apply measurable_fst hA, cond_apply hS_meas]
  have hinter : S ∩ Prod.fst ⁻¹' A = A ×ˢ ({true} : Set Bool) := by
    ext ⟨x, b⟩
    simp [S, and_comm]
  rw [hinter, hS_eq, Measure.prod_prod, mul_comm (μ₀ A), ← mul_assoc,
    ENNReal.inv_mul_cancel hbeta_ne0 hbeta_netop, one_mul]

/-- Under independent random censoring with `0 < p`, the intra-slot SIC decoding probability of an
active user in a degree-`r` slot equals `intraSlotDecodingProb r \rho_0 \gamma_{\mathrm{th}} 0`
for every `p \in (0, 1]`. -/
theorem randomCensoring_intraSlotDecodingProb_eq (r : ℕ) (ρ₀ γ_th : ℝ) (p : I)
    (hp : 0 < (p : ℝ)) :
    (Measure.pi fun _ : Fin r ↦
        ((randomCensoringUserLaw p)[|Set.univ ×ˢ ({true} : Set Bool)]).map Prod.fst).real
      {h | ∃ hr : 0 < r, ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} =
      intraSlotDecodingProb r ρ₀ γ_th 0 := by
  simp_rw [randomCensoring_cond_channel_law p hp, intraSlotDecodingProb_def]

/-- Asymptotic throughput of random censoring with participation probability `p_a`:
`\mathcal{T}_{\mathrm{rand}} = (L p_a)(1 - \mathsf{PLR}_a(0, L p_a))`. -/
noncomputable def randomCensoringThroughput (D : DegreeDistribution)
    (ρ₀ γ_th L p_a : ℝ) : ℝ :=
  (L * p_a) * (1 - asymptoticActivePLR D ρ₀ γ_th 0 (L * p_a))

/-- Definitional unfolding of `randomCensoringThroughput`. -/
theorem randomCensoringThroughput_def (D : DegreeDistribution) (ρ₀ γ_th L p_a : ℝ) :
    randomCensoringThroughput D ρ₀ γ_th L p_a =
      (L * p_a) * (1 - asymptoticActivePLR D ρ₀ γ_th 0 (L * p_a)) := rfl

/-- Random censoring achieves the exact same throughput as conventional uncensored (`\nu = 0`) IRSA
operated at active load `L_a = L p_a`. -/
theorem randomCensoringThroughput_eq_uncensored (D : DegreeDistribution) (ρ₀ γ_th L p_a : ℝ) :
    randomCensoringThroughput D ρ₀ γ_th L p_a =
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th 0 (L * p_a) := rfl

/-- First-order stochastic dominance of active user channels under CSI censoring versus random
censoring at the same active load `0 < L_a < L`: with `\nu = \log(L / L_a) > 0`,
`truncExpMeasure \nu` strictly dominates `truncExpMeasure 0`. -/
theorem csiCensoring_channel_stochDom_randomCensoring {L_a L x : ℝ}
    (hLa : 0 < L_a) (hL : L_a < L) (hx : 0 < x) :
    let ν := Real.log (L / L_a)
    L * Real.exp (-ν) = L_a ∧
      (truncExpMeasure 0).real (Set.Ici x) < (truncExpMeasure ν).real (Set.Ici x) := by
  dsimp only
  have hdiv : 1 < L / L_a := (one_lt_div hLa).mpr hL
  have hν_pos : 0 < Real.log (L / L_a) := Real.log_pos hdiv
  have hload : L * Real.exp (-Real.log (L / L_a)) = L_a := by
    rw [Real.exp_neg, Real.exp_log (div_pos (hLa.trans hL) hLa)]
    field_simp [hLa.ne', (hLa.trans hL).ne']
  have h0_eq : truncExpMeasure 0 = ProbabilityTheory.expMeasure 1 := by
    simpa using truncExpMeasure_eq_map_add le_rfl
  rw [h0_eq]
  exact ⟨hload, truncExpMeasure_strict_stochDom_expMeasure hν_pos hx⟩

/-- Optimal random censoring participation probability `p_a = \min(1, L_{a,\mathrm{opt}} / L)`. -/
noncomputable def optimalRandomParticipation (L_a_opt L : ℝ) : ℝ :=
  min 1 (L_a_opt / L)

/-- Definitional unfolding of `optimalRandomParticipation`. -/
theorem optimalRandomParticipation_def (L_a_opt L : ℝ) :
    optimalRandomParticipation L_a_opt L = min 1 (L_a_opt / L) := rfl

/-- For `0 < L_{a,\mathrm{opt}}` and `0 < L`,
`optimalRandomParticipation L_{a,\mathrm{opt}} L \in (0, 1]`. -/
theorem optimalRandomParticipation_mem_Ioc {L_a_opt L : ℝ} (hopt : 0 < L_a_opt) (hL : 0 < L) :
    optimalRandomParticipation L_a_opt L ∈ Set.Ioc 0 1 :=
  ⟨lt_min zero_lt_one (div_pos hopt hL), min_le_left 1 (L_a_opt / L)⟩

/-- Active load under optimal random censoring equals `\min(L, L_{a,\mathrm{opt}})`. -/
theorem activeLoad_optimalRandomParticipation {L_a_opt L : ℝ} (hL : 0 < L) :
    L * optimalRandomParticipation L_a_opt L = min L L_a_opt := by
  rw [optimalRandomParticipation_def]
  by_cases h : 1 ≤ L_a_opt / L
  · rw [min_eq_left h, mul_one, min_eq_left ((one_le_div hL).mp h)]
  · have hlt : L_a_opt / L < 1 := not_le.mp h
    rw [min_eq_right hlt.le, min_eq_right ((div_lt_one hL).mp hlt).le]
    field_simp [hL.ne']

/-- For `0 < L_{a,\mathrm{opt}} \le L`, optimal random censoring maintains constant throughput
`L_{a,\mathrm{opt}} (1 - \mathsf{PLR}_a(0, L_{a,\mathrm{opt}}))`. -/
theorem randomCensoringThroughput_optimalRandomParticipation_ge (D : DegreeDistribution)
    (ρ₀ γ_th : ℝ) {L_a_opt L : ℝ} (hopt : 0 < L_a_opt) (hL : L_a_opt ≤ L) :
    randomCensoringThroughput D ρ₀ γ_th L (optimalRandomParticipation L_a_opt L) =
      L_a_opt * (1 - asymptoticActivePLR D ρ₀ γ_th 0 L_a_opt) := by
  rw [randomCensoringThroughput_def, activeLoad_optimalRandomParticipation (hopt.trans_le hL),
    min_eq_right hL]

/-! ### Truncated Soliton benchmark and `> 4x` peak throughput gain (Section IV-A) -/

private lemma one_add_cube_exp_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 := by
  have hb := Real.exp_bound' hy0 hy1 (by decide : 0 < 3)
  have hsum : (∑ m ∈ Finset.range 3, y ^ m / (Nat.factorial m : ℝ)) = 1 + y + y ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum] at hb
  have hcube : y ^ 3 * ((3 : ℝ) + 1) / ((Nat.factorial 3 : ℝ) * 3) ≤ y ^ 3 / 3 := by
    have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    norm_num at *
    linarith
  linarith

private lemma truncatedSoliton_collision_head_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 / 40 ≤ 1 / 16 - (33 / 512) * p - (2361 / 32768) * p ^ 2 +
      (884967 / 4194304) * p ^ 3 + (4930083 / 33554432) * p ^ 4 := by
  by_cases hp14 : p ≤ 1 / 4
  · have hp2 : p ^ 2 ≤ (1 / 4) * p := by nlinarith
    have htail : 0 ≤ (884967 / 4194304 : ℝ) * p ^ 3 +
        (4930083 / 33554432 : ℝ) * p ^ 4 := by positivity
    linarith
  · have hp14' : 1 / 4 ≤ p := (not_le.mp hp14).le
    by_cases hp25 : p ≤ 2 / 5
    · have hp2_ub : p ^ 2 ≤ (4 : ℝ) / 25 := by nlinarith
      have hp3_lb : (1 : ℝ) / 64 ≤ p ^ 3 := by nlinarith
      have hp4_nn : 0 ≤ (4930083 / 33554432 : ℝ) * p ^ 4 := by positivity
      linarith
    · have hp25' : 2 / 5 ≤ p := (not_le.mp hp25).le
      by_cases hp12 : p ≤ 1 / 2
      · have hp2_ub : p ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith
        have hp3_lb : (8 : ℝ) / 125 ≤ p ^ 3 := by nlinarith
        have hp4_lb : (16 : ℝ) / 625 ≤ p ^ 4 := by nlinarith
        linarith
      · have hp12' : 1 / 2 ≤ p := (not_le.mp hp12).le
        by_cases hp35 : p ≤ 3 / 5
        · have hp2_ub : p ^ 2 ≤ (9 : ℝ) / 25 := by nlinarith
          have hp3_lb : (1 : ℝ) / 8 ≤ p ^ 3 := by nlinarith
          have hp4_lb : (1 : ℝ) / 16 ≤ p ^ 4 := by nlinarith
          linarith
        · have hp35' : 3 / 5 ≤ p := (not_le.mp hp35).le
          by_cases hp710 : p ≤ 7 / 10
          · have hp2_ub : p ^ 2 ≤ (49 : ℝ) / 100 := by nlinarith
            have hp3_lb : (27 : ℝ) / 125 ≤ p ^ 3 := by nlinarith
            have hp4_lb : (81 : ℝ) / 625 ≤ p ^ 4 := by nlinarith
            linarith
          · have hp710' : 7 / 10 ≤ p := (not_le.mp hp710).le
            have hp2_ub : p ^ 2 ≤ 1 := by nlinarith
            have hp3_lb : (343 : ℝ) / 1000 ≤ p ^ 3 := by nlinarith
            have hp4_lb : (2401 : ℝ) / 10000 ≤ p ^ 4 := by nlinarith
            linarith

private lemma truncatedSoliton_collision_s0_sq (p : ℝ) :
    ((3 / 4 : ℝ) * (5 / 4) * ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3)) ^ 2 =
      (225 / 1024) * p ^ 2 + (135 / 512) * p ^ 3 + (261 / 1024) * p ^ 4 +
        (27 / 256) * p ^ 5 + (9 / 256) * p ^ 6 := by
  ring

private lemma truncatedSoliton_collision_s0_mul_sq (p : ℝ) :
    ((3 / 4 : ℝ) * (5 / 4) * ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3)) *
        ((225 / 1024) * p ^ 2 + (135 / 512) * p ^ 3 + (261 / 1024) * p ^ 4 +
          (27 / 256) * p ^ 5 + (9 / 256) * p ^ 6) =
      (3375 / 32768) * p ^ 3 + (6075 / 32768) * p ^ 4 + (7695 / 32768) * p ^ 5 +
        (5589 / 32768) * p ^ 6 + (1539 / 16384) * p ^ 7 + (243 / 8192) * p ^ 8 +
        (27 / 4096) * p ^ 9 := by
  ring

private lemma truncatedSoliton_collision_z0_sq (p : ℝ) :
    (1 + (15 / 32 : ℝ) * p + (801 / 2048) * p ^ 2 + (11589 / 32768) * p ^ 3 +
        (6201 / 32768) * p ^ 4 + (4293 / 32768) * p ^ 5 + (2439 / 32768) * p ^ 6 +
        (513 / 16384) * p ^ 7 + (81 / 8192) * p ^ 8 + (9 / 4096) * p ^ 9) ^ 2 =
      1 + (15 / 16) * p + (513 / 512) * p ^ 2 + (35193 / 32768) * p ^ 3 +
        (3619737 / 4194304) * p ^ 4 + (24027813 / 33554432) * p ^ 5 +
        (584972217 / 1073741824) * p ^ 6 + (197965485 / 536870912) * p ^ 7 +
        (253224387 / 1073741824) * p ^ 8 + (2355363 / 16777216) * p ^ 9 +
        (82975563 / 1073741824) * p ^ 10 + (21510441 / 536870912) * p ^ 11 +
        (20445021 / 1073741824) * p ^ 12 + (2169909 / 268435456) * p ^ 13 +
        (812835 / 268435456) * p ^ 14 + (3969 / 4194304) * p ^ 15 +
        (15795 / 67108864) * p ^ 16 + (729 / 16777216) * p ^ 17 +
        (81 / 16777216) * p ^ 18 := by
  ring

private noncomputable def truncatedSolitonCollisionTail (p : ℝ) : ℝ :=
  (183917799 / 1073741824) * p ^ 5 + (189041247 / 1073741824) * p ^ 6 +
  (142706583 / 1073741824) * p ^ 7 + (102481155 / 1073741824) * p ^ 8 +
  (67767669 / 1073741824) * p ^ 9 + (39954681 / 1073741824) * p ^ 10 +
  (22575861 / 1073741824) * p ^ 11 + (11765385 / 1073741824) * p ^ 12 +
  (678537 / 134217728) * p ^ 13 + (558819 / 268435456) * p ^ 14 +
  (47709 / 67108864) * p ^ 15 + (12879 / 67108864) * p ^ 16 +
  (81 / 2097152) * p ^ 17 + (81 / 16777216) * p ^ 18

private lemma truncatedSoliton_collision_diff (p : ℝ) :
    1 - (1 - p) * (1 + (15 / 16 : ℝ) * p + (513 / 512) * p ^ 2 + (35193 / 32768) * p ^ 3 +
        (3619737 / 4194304) * p ^ 4 + (24027813 / 33554432) * p ^ 5 +
        (584972217 / 1073741824) * p ^ 6 + (197965485 / 536870912) * p ^ 7 +
        (253224387 / 1073741824) * p ^ 8 + (2355363 / 16777216) * p ^ 9 +
        (82975563 / 1073741824) * p ^ 10 + (21510441 / 536870912) * p ^ 11 +
        (20445021 / 1073741824) * p ^ 12 + (2169909 / 268435456) * p ^ 13 +
        (812835 / 268435456) * p ^ 14 + (3969 / 4194304) * p ^ 15 +
        (15795 / 67108864) * p ^ 16 + (729 / 16777216) * p ^ 17 +
        (81 / 16777216) * p ^ 18) =
      p * ((1 / 16 - (33 / 512) * p - (2361 / 32768) * p ^ 2 +
        (884967 / 4194304) * p ^ 3 + (4930083 / 33554432) * p ^ 4) +
        truncatedSolitonCollisionTail p) := by
  rw [truncatedSolitonCollisionTail]
  ring

private lemma truncatedSoliton_collision_z0 (p : ℝ) :
    let q : ℝ := (1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3
    let s0 : ℝ := (3 / 4 : ℝ) * (5 / 4) * q
    1 + s0 + s0 ^ 2 / 2 + s0 ^ 3 / 3 =
      1 + (15 / 32) * p + (801 / 2048) * p ^ 2 + (11589 / 32768) * p ^ 3 +
        (6201 / 32768) * p ^ 4 + (4293 / 32768) * p ^ 5 + (2439 / 32768) * p ^ 6 +
        (513 / 16384) * p ^ 7 + (81 / 8192) * p ^ 8 + (9 / 4096) * p ^ 9 := by
  intro q s0
  have hs0_2 : s0 ^ 2 =
      (225 / 1024) * p ^ 2 + (135 / 512) * p ^ 3 + (261 / 1024) * p ^ 4 +
        (27 / 256) * p ^ 5 + (9 / 256) * p ^ 6 :=
    truncatedSoliton_collision_s0_sq p
  have hs0_3 : s0 ^ 3 =
      (3375 / 32768) * p ^ 3 + (6075 / 32768) * p ^ 4 + (7695 / 32768) * p ^ 5 +
        (5589 / 32768) * p ^ 6 + (1539 / 16384) * p ^ 7 + (243 / 8192) * p ^ 8 +
        (27 / 4096) * p ^ 9 := by
    rw [pow_succ', hs0_2, truncatedSoliton_collision_s0_mul_sq p]
  rw [hs0_2, hs0_3]
  dsimp only [s0, q]
  ring

private lemma truncatedSoliton_collision_poly_step {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqp : q ≤ p)
    (hbase : p * (1 / 40 : ℝ) ≤
      1 - (1 - p) * (1 + ((15 : ℝ) / 16 * q) + ((15 : ℝ) / 16 * q) ^ 2 / 2 +
        ((15 : ℝ) / 16 * q) ^ 3 / 3) ^ 2) :
    (1 - p) * (1 + ((751 : ℝ) / 800 * q) + ((751 : ℝ) / 800 * q) ^ 2 / 2 +
      ((751 : ℝ) / 800 * q) ^ 3 / 3) ^ 2 < 1 := by
  set s0 : ℝ := (15 : ℝ) / 16 * q
  set s : ℝ := (751 : ℝ) / 800 * q
  have hs0_nn : 0 ≤ s0 := by positivity
  have hs_nn : 0 ≤ s := by positivity
  have hs0_le1 : s0 ≤ 15 / 16 := by dsimp only [s0]; linarith
  have hs_le1 : s ≤ 751 / 800 := by dsimp only [s]; linarith
  have hs_diff : s - s0 = (1 / 800 : ℝ) * q := by dsimp only [s, s0]; ring
  have h1 : s ^ 2 / 2 - s0 ^ 2 / 2 ≤ (1 / 800 : ℝ) * q := by
    have heq : s ^ 2 / 2 - s0 ^ 2 / 2 = (s - s0) * ((s + s0) / 2) := by ring
    rw [heq, hs_diff]
    have havg : (s + s0) / 2 ≤ 1 := by linarith
    nlinarith
  have h2 : s ^ 3 / 3 - s0 ^ 3 / 3 ≤ (1 / 800 : ℝ) * q := by
    have heq : s ^ 3 / 3 - s0 ^ 3 / 3 = (s - s0) * ((s ^ 2 + s * s0 + s0 ^ 2) / 3) := by ring
    rw [heq, hs_diff]
    have hsq1 : s ^ 2 ≤ 1 := by nlinarith
    have hmul1 : s * s0 ≤ 1 := by nlinarith
    have hsq2 : s0 ^ 2 ≤ 1 := by nlinarith
    have havg : (s ^ 2 + s * s0 + s0 ^ 2) / 3 ≤ 1 := by linarith
    nlinarith
  set A : ℝ := 1 + s0 + s0 ^ 2 / 2 + s0 ^ 3 / 3
  set B : ℝ := 1 + s + s ^ 2 / 2 + s ^ 3 / 3
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hBA_nn : 0 ≤ B - A := by dsimp only [B, A, s, s0]; nlinarith
  have hBA_le : B - A ≤ (3 / 800 : ℝ) * p := by
    have hBA_q : B - A ≤ (3 / 800 : ℝ) * q := by dsimp only [B, A]; linarith
    linarith
  have hA_ub : A ≤ 11 / 4 := by
    dsimp only [A]
    have hs0_2 : s0 ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by nlinarith
    have hs0_3 : s0 ^ 3 ≤ (15 / 16 : ℝ) ^ 3 := by nlinarith
    linarith
  have hB_ub : B ≤ 11 / 4 := by
    dsimp only [B]
    have hs_2 : s ^ 2 ≤ (751 / 800 : ℝ) ^ 2 := by nlinarith
    have hs_3 : s ^ 3 ≤ (751 / 800 : ℝ) ^ 3 := by nlinarith
    linarith
  have hsq_diff : B ^ 2 - A ^ 2 ≤ (33 / 1600 : ℝ) * p := by
    have heq : B ^ 2 - A ^ 2 = (B - A) * (B + A) := by ring
    rw [heq]
    have hsum_le : B + A ≤ 11 / 2 := by linarith
    nlinarith
  have h1mp_le1 : 1 - p ≤ 1 := by linarith
  have hsq_nn : 0 ≤ B ^ 2 - A ^ 2 := by
    rw [show B ^ 2 - A ^ 2 = (B - A) * (B + A) by ring]
    positivity
  have hprod_diff : (1 - p) * B ^ 2 - (1 - p) * A ^ 2 ≤ (33 / 1600 : ℝ) * p := by
    calc
      (1 - p) * B ^ 2 - (1 - p) * A ^ 2 = (1 - p) * (B ^ 2 - A ^ 2) := by ring
      _ ≤ 1 * ((33 / 1600 : ℝ) * p) := mul_le_mul h1mp_le1 hsq_diff hsq_nn zero_le_one
      _ = (33 / 1600 : ℝ) * p := one_mul _
  have hbase' : p * (1 / 40 : ℝ) ≤ 1 - (1 - p) * A ^ 2 := hbase
  have hp_pos : (0 : ℝ) < p := hp0
  have hval : 0 < 1 - (1 - p) * B ^ 2 := by
    linarith [mul_pos hp_pos (by norm_num : (0 : ℝ) < 7 / 1600)]
  exact sub_pos.mp hval

private lemma truncatedSoliton_collision_contraction {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(751 / 1000 : ℝ) * (5 / 2) *
      ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3)) < p := by
  set y : ℝ := (751 / 1000 : ℝ) * (5 / 4) *
    ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3)
  set x : ℝ := 2 * y
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_le1 : y ≤ 1 := by
    dsimp only [y]
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    linarith
  have hexpy := one_add_cube_exp_bound hy_pos.le hy_le1
  have hexpx : Real.exp x ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 := by
    have h2 : Real.exp x = (Real.exp y) ^ 2 := by
      dsimp only [x]
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos y).le hexpy 2
  have hpoly : (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 < 1 := by
    set q : ℝ := (1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3
    have hq0 : 0 ≤ q := by dsimp only [q]; positivity
    have hq1 : q ≤ 1 := by
      dsimp only [q]
      have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp1.le
      linarith
    have hqp : q ≤ p := by
      dsimp only [q]
      have hp2 : p ^ 2 ≤ p := by nlinarith
      have hp3 : p ^ 3 ≤ p := by nlinarith
      linarith
    have hr_nn : 0 ≤ truncatedSolitonCollisionTail p := by
      rw [truncatedSolitonCollisionTail]
      positivity
    have hid0 :
        1 - (1 - p) * (1 + ((15 : ℝ) / 16 * q) + ((15 : ℝ) / 16 * q) ^ 2 / 2 +
          ((15 : ℝ) / 16 * q) ^ 3 / 3) ^ 2 =
          p * ((1 / 16 - (33 / 512) * p - (2361 / 32768) * p ^ 2 +
            (884967 / 4194304) * p ^ 3 + (4930083 / 33554432) * p ^ 4) +
            truncatedSolitonCollisionTail p) := by
      have hs0_eq : (15 : ℝ) / 16 * q = (3 / 4 : ℝ) * (5 / 4) * q := by ring
      rw [hs0_eq]
      exact (truncatedSoliton_collision_z0 p ▸ truncatedSoliton_collision_z0_sq p ▸
        truncatedSoliton_collision_diff p)
    have hhead0 := truncatedSoliton_collision_head_pos hp0 hp1
    have hbase_ge : p * (1 / 40 : ℝ) ≤
        1 - (1 - p) * (1 + ((15 : ℝ) / 16 * q) + ((15 : ℝ) / 16 * q) ^ 2 / 2 +
          ((15 : ℝ) / 16 * q) ^ 3 / 3) ^ 2 := by
      rw [hid0]
      exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hhead0 hr_nn) hp0.le
    have hy_eq : y = (751 : ℝ) / 800 * q := by dsimp only [y, q]; ring
    rw [hy_eq]
    exact truncatedSoliton_collision_poly_step hp0 hp1 hq0 hq1 hqp hbase_ge
  have hmain : (1 - p) * Real.exp x < 1 := by
    have h1 : (1 - p) * Real.exp x ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hexpx (sub_nonneg.mpr hp1.le)
    exact h1.trans_lt hpoly
  have hneg_eq : -(751 / 1000 : ℝ) * (5 / 2) *
      ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3) = -x := by
    dsimp only [x, y]
    ring
  rw [hneg_eq]
  have hmul := mul_lt_mul_of_pos_left hmain (Real.exp_pos (-x))
  have hcancel : Real.exp (-x) * ((1 - p) * Real.exp x) = 1 - p := by
    calc
      Real.exp (-x) * ((1 - p) * Real.exp x)
        = (1 - p) * (Real.exp (-x) * Real.exp x) := by ring
      _ = (1 - p) * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 - p := mul_one _
  rw [hcancel, mul_one] at hmul
  exact sub_lt_comm.mp hmul

/-- For the truncated Soliton distribution, any threshold `\nu \ge \rho_0^{-1}\gamma_{\mathrm{th}}`
has active inflection load `L_a^*(\nu) \ge 751 / 1000` (so `3 / 4 < L_a^*(\nu)`). -/
theorem truncatedSolitonDist_zeroActivePLR_above_threshold {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν) :
    (751 : ℝ) / 1000 ≤ activeInflectionLoad truncatedSolitonDist ρ₀ γ_th ν := by
  have hν0 : 0 ≤ ν := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν1
  have hde0 : deLimit truncatedSolitonDist ρ₀ γ_th ν (751 / 1000) = 0 := by
    refine deLimit_eq_zero_of_contraction truncatedSolitonDist hρ hγ hν0 (by norm_num) fun p hp ↦ ?_
    have hup := slotFailureMap_le_one_sub_exp truncatedSolitonDist hρ hν0 hν1
      (L_a := 751 / 1000) (by norm_num) (truncatedSolitonDist.edgeDegreePoly_nonneg hp.1.le)
    calc
      slotFailureMap truncatedSolitonDist ρ₀ γ_th ν (751 / 1000)
          (truncatedSolitonDist.edgeDegreePoly p)
        ≤ 1 - Real.exp (-(751 / 1000 : ℝ) * truncatedSolitonDist.avgRepetitionFactor *
            truncatedSolitonDist.edgeDegreePoly p) := hup
      _ = 1 - Real.exp (-(751 / 1000 : ℝ) * (5 / 2) *
            ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3)) := by
          rw [avgRepetitionFactor_truncatedSolitonDist, edgeDegreePoly_truncatedSolitonDist]
      _ < p := truncatedSoliton_collision_contraction hp.1 hp.2
  have hmem : (751 : ℝ) / 1000 ∈ zeroActivePLRSet truncatedSolitonDist ρ₀ γ_th ν := by
    refine ⟨by norm_num, ?_⟩
    rw [asymptoticActivePLR_def, hde0, truncatedSolitonDist.nodeDegreePoly_zero]
  rw [activeInflectionLoad_def]
  exact le_csSup (bddAbove_zeroActivePLRSet truncatedSolitonDist hρ hγ hν0) hmem

/-- Global zero active PLR and constant throughput `3 / 4` for `truncatedSolitonDist` under
`g(L, L_{\mathrm{tgt}})` with
`L_{\mathrm{tgt}} = (3 / 4) \exp(\rho_0^{-1}\gamma_{\mathrm{th}}) < L^*`. -/
theorem truncatedSolitonDist_global_zeroActivePLR_optimalThreshold {ρ₀ γ_th : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) :
    let L_tgt : ℝ := (3 / 4 : ℝ) * Real.exp (ρ₀⁻¹ * γ_th)
    L_tgt < systemInflectionLoad truncatedSolitonDist ρ₀ γ_th (ρ₀⁻¹ * γ_th) ∧
      (∀ L : ℝ, 0 ≤ L →
        asymptoticActivePLR truncatedSolitonDist ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L)
          (asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L) = 0 ∧
        asymptoticThroughput truncatedSolitonDist ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L)
          L = min L L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th))) := by
  dsimp only
  set L_tgt : ℝ := (3 / 4 : ℝ) * Real.exp (ρ₀⁻¹ * γ_th)
  have hinf_ge :=
    truncatedSolitonDist_zeroActivePLR_above_threshold hρ hγ (le_rfl (a := ρ₀⁻¹ * γ_th))
  have hLtgt_lt : L_tgt < systemInflectionLoad truncatedSolitonDist ρ₀ γ_th (ρ₀⁻¹ * γ_th) := by
    rw [systemInflectionLoad_def, lt_div_iff₀ (Real.exp_pos (-(ρ₀⁻¹ * γ_th)))]
    have hcancel : L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th)) = 3 / 4 := by
      dsimp only [L_tgt]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  refine ⟨hLtgt_lt, fun L hL ↦ ?_⟩
  have hLtgt_pos : 0 < L_tgt := by dsimp only [L_tgt]; positivity
  set ν := optimalCensorThreshold ρ₀ γ_th L_tgt L
  have hν1 : ρ₀⁻¹ * γ_th ≤ ν := rho_inv_mul_le_optimalCensorThreshold ρ₀ γ_th hLtgt_pos L
  have hinf_ν := truncatedSolitonDist_zeroActivePLR_above_threshold hρ hγ hν1
  have hLa_le : asymptoticActiveLoad ν L ≤ 3 / 4 := by
    calc
      asymptoticActiveLoad ν L ≤ targetActiveLoad ρ₀ γ_th L_tgt :=
        asymptoticActiveLoad_optimalCensorThreshold_le ρ₀ γ_th hLtgt_pos L
      _ = 3 / 4 := by
        rw [targetActiveLoad_def]
        dsimp only [L_tgt]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact asymptoticThroughput_optimalCensorThreshold_eq_of_lt_inflection truncatedSolitonDist
    hρ hγ hLtgt_pos hL (by linarith)

private abbrev QPair := ℤ × ℤ

private noncomputable def qToReal (q : QPair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

private def qLe (x y : QPair) : Bool := decide (x.1 * y.2 ≤ y.1 * x.2)

private def qLt (x y : QPair) : Bool := decide (x.1 * y.2 < y.1 * x.2)

private def qMax (x y : QPair) : QPair := if qLe x y then y else x

private lemma qToReal_le {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) (h : qLe x y = true) :
    qToReal x ≤ qToReal y := by
  simp only [qLe, decide_eq_true_eq] at h
  have hx' : (0 : ℝ) < (x.2 : ℝ) := Int.cast_pos.mpr hx
  have hy' : (0 : ℝ) < (y.2 : ℝ) := Int.cast_pos.mpr hy
  rw [qToReal, qToReal, div_le_div_iff₀ hx' hy']
  exact_mod_cast h

private lemma qToReal_lt {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) (h : qLt x y = true) :
    qToReal x < qToReal y := by
  simp only [qLt, decide_eq_true_eq] at h
  have hx' : (0 : ℝ) < (x.2 : ℝ) := Int.cast_pos.mpr hx
  have hy' : (0 : ℝ) < (y.2 : ℝ) := Int.cast_pos.mpr hy
  rw [qToReal, qToReal, div_lt_div_iff₀ hx' hy']
  exact_mod_cast h

private lemma qMax_pos {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qMax x y).2 := by
  dsimp only [qMax]
  split_ifs <;> assumption

private lemma qToReal_qMax {x y : QPair} (hx : 0 < x.2) (hy : 0 < y.2) :
    qToReal (qMax x y) = max (qToReal x) (qToReal y) := by
  dsimp only [qMax]
  split_ifs with h
  · exact (max_eq_right (qToReal_le hx hy h)).symm
  · have hlt : qLt y x = true := by
      simp only [qLe, qLt, decide_eq_true_eq] at h ⊢
      omega
    exact (max_eq_left (qToReal_lt hy hx hlt).le).symm

private def validSolitonInterval (t : QPair × QPair × QPair) : Bool :=
  let aN := t.1.1
  let aD := t.1.2
  let bN := t.2.1.1
  let bD := t.2.1.2
  let pN := t.2.2.1
  let pD := t.2.2.2
  let xN : ℤ := aN * (5 * pN * pD ^ 2 + 3 * pN ^ 2 * pD + 2 * pN ^ 3)
  let xD : ℤ := 4 * aD * pD ^ 3
  let subN : ℤ :=
    42688800 * xD ^ 3 + 4061365 * xN * xD ^ 2 + 1438500 * xN ^ 2 * xD + 66308 * xN ^ 3
  let subD : ℤ := 116039000 * xD ^ 3
  let expN : ℤ :=
    362880 * xD ^ 9 + 362880 * xN * xD ^ 8 + 181440 * xN ^ 2 * xD ^ 7 +
    60480 * xN ^ 3 * xD ^ 6 + 15120 * xN ^ 4 * xD ^ 5 + 3024 * xN ^ 5 * xD ^ 4 +
    504 * xN ^ 6 * xD ^ 3 + 72 * xN ^ 7 * xD ^ 2 + 9 * xN ^ 8 * xD + xN ^ 9
  let expD : ℤ := 362880 * xD ^ 9
  let phiComplN : ℤ := 8 * pD ^ 4 - 5 * pN ^ 2 * pD ^ 2 - 2 * pN ^ 3 * pD - pN ^ 4
  decide (0 < aD ∧ 0 < bD ∧ 0 < pD ∧
    0 ≤ aN ∧ 2 * aN ≤ 3 * aD ∧ aN * bD ≤ bN * aD ∧ 0 ≤ pN ∧ pN ≤ pD ∧
    subN * (pD * expD) ≤ (pD - pN) * expN * subD ∧
    16 * (bN * phiComplN) < 3 * (8 * bD * pD ^ 4))

private def solitonRandomIntervals : List (QPair × QPair × QPair) :=
  [ ((19, 80), (7, 20), (293, 400)),
    ((7, 20), (41, 100), (39, 50)),
    ((41, 100), (9, 20), (161, 200)),
    ((9, 20), (12, 25), (41, 50)),
    ((12, 25), (101, 200), (83, 100)),
    ((101, 200), (21, 40), (67, 80)),
    ((21, 40), (109, 200), (169, 200)),
    ((109, 200), (57, 100), (341, 400)),
    ((57, 100), (3, 5), (43, 50)),
    ((3, 5), (63, 100), (347, 400)),
    ((63, 100), (27, 40), (351, 400)),
    ((27, 40), (73, 100), (71, 80)),
    ((73, 100), (83, 100), (361, 400)),
    ((83, 100), (199, 200), (23, 25)),
    ((199, 200), (71, 50), (189, 200)),
    ((71, 50), (27, 8), (391, 400)) ]

private lemma solitonRandomIntervals_valid :
    solitonRandomIntervals.all validSolitonInterval = true := by
  decide

private lemma solitonRandomIntervals_pos :
    ∀ t ∈ solitonRandomIntervals, 0 < t.1.2 ∧ 0 < t.2.1.2 ∧ 0 < t.2.2.2 := by
  intro t ht
  have hval := List.all_eq_true.mp solitonRandomIntervals_valid t ht
  simp only [validSolitonInterval, decide_eq_true_eq] at hval
  exact ⟨hval.1, hval.2.1, hval.2.2.1⟩

private def coversInterval (lo hi : QPair) : List (QPair × QPair × QPair) → Bool
  | [] => qLt hi lo
  | (a, b, _) :: rest =>
      qLe a lo && (qLe hi b || coversInterval (qMax lo b) hi rest)

private lemma mem_of_coversInterval :
    ∀ (xs : List (QPair × QPair × QPair)),
      (∀ t ∈ xs, 0 < t.1.2 ∧ 0 < t.2.1.2 ∧ 0 < t.2.2.2) →
      ∀ (lo hi : QPair), 0 < lo.2 → 0 < hi.2 →
      coversInterval lo hi xs = true →
      ∀ {x : ℝ}, qToReal lo ≤ x → x ≤ qToReal hi →
        ∃ t ∈ xs, qToReal t.1 ≤ x ∧ x ≤ qToReal t.2.1
  | [], _, lo, hi, hlo, hhi, hcov, x, hx_lo, hx_hi => by
    simp only [coversInterval] at hcov
    have hlt := qToReal_lt hhi hlo hcov
    exact False.elim (by linarith)
  | (a, b, p) :: rest, hpos, lo, hi, hlo, hhi, hcov, x, hx_lo, hx_hi => by
    simp only [coversInterval, Bool.and_eq_true, Bool.or_eq_true] at hcov
    rcases hcov with ⟨ha, hb_or⟩
    have hab_pos := hpos (a, b, p) List.mem_cons_self
    have hrest_pos : ∀ t ∈ rest, 0 < t.1.2 ∧ 0 < t.2.1.2 ∧ 0 < t.2.2.2 :=
      fun t ht ↦ hpos t (List.mem_cons_of_mem _ ht)
    have ha_r := qToReal_le hab_pos.1 hlo ha
    by_cases hxb : x ≤ qToReal b
    · exact ⟨(a, b, p), List.mem_cons_self, ha_r.trans hx_lo, hxb⟩
    · have hbx : qToReal b < x := not_le.mp hxb
      rcases hb_or with hhib | hrest
      · have hhib_r := qToReal_le hhi hab_pos.2.1 hhib
        exact False.elim (by linarith)
      · have hmax_r : qToReal (qMax lo b) ≤ x := by
          rw [qToReal_qMax hlo hab_pos.2.1]
          exact max_le hx_lo hbx.le
        obtain ⟨t, ht_rest, ht1, ht2⟩ :=
          mem_of_coversInterval rest hrest_pos (qMax lo b) hi (qMax_pos hlo hab_pos.2.1) hhi
            hrest hmax_r hx_hi
        exact ⟨t, List.mem_cons_of_mem _ ht_rest, ht1, ht2⟩

private lemma solitonRandomIntervals_covers :
    coversInterval (19, 80) (27, 8) solitonRandomIntervals = true := by
  decide

private lemma exp_neg_one_le : Real.exp (-1) ≤ 252 / 685 := by
  have hsum := Real.sum_le_exp_of_nonneg zero_le_one 8
  have h8 : (∑ i ∈ Finset.range 8, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 685 / 252 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 685 / 252) (by linarith)).trans (by norm_num)

private lemma soliton_fac_bound (m : ℕ) :
    ((m + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (m + 2) /
        ((11 : ℝ) ^ (m + 5) * (Nat.factorial (m + 5) : ℝ)) ≤
      (4 / 805255 : ℝ) * (1 / 14 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : ((m + 1 + 6 : ℕ) : ℝ) / ((m + 6 : ℕ) : ℝ) ≤ 7 / 6 := by
      push_cast
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 6)]
      linarith
    have h2 : (4 : ℝ) / ((11 : ℝ) * ((m + 6 : ℕ) : ℝ)) ≤ 2 / 33 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 11 * ((m : ℝ) + 6)) (by norm_num)]
      linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 5) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm6 : ((m + 6 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit :
        ((m + 1 + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (m + 1 + 2) /
            ((11 : ℝ) ^ (m + 1 + 5) * (Nat.factorial (m + 1 + 5) : ℝ)) =
          (((m + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (m + 2) /
              ((11 : ℝ) ^ (m + 5) * (Nat.factorial (m + 5) : ℝ))) *
            (((m + 1 + 6 : ℕ) : ℝ) / ((m + 6 : ℕ) : ℝ)) *
            ((4 : ℝ) / (11 * ((m + 6 : ℕ) : ℝ))) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 5 = (m + 5) + 1 by omega,
        pow_succ (4 : ℝ), pow_succ (11 : ℝ), Nat.factorial_succ,
        show m + 5 + 1 = m + 6 by omega]
      push_cast
      field_simp [hm6, hfac_pos.ne']
    have hih_nn : 0 ≤ ((m + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (m + 2) /
        ((11 : ℝ) ^ (m + 5) * (Nat.factorial (m + 5) : ℝ)) := by positivity
    have hpow_nn : 0 ≤ (1 / 14 : ℝ) ^ m := by positivity
    calc
      ((m + 1 + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (m + 1 + 2) /
          ((11 : ℝ) ^ (m + 1 + 5) * (Nat.factorial (m + 1 + 5) : ℝ))
        = (((m + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (m + 2) /
              ((11 : ℝ) ^ (m + 5) * (Nat.factorial (m + 5) : ℝ))) *
            (((m + 1 + 6 : ℕ) : ℝ) / ((m + 6 : ℕ) : ℝ)) *
            ((4 : ℝ) / (11 * ((m + 6 : ℕ) : ℝ))) := hsplit
      _ ≤ ((4 / 805255 : ℝ) * (1 / 14 : ℝ) ^ m) * (7 / 6) * (2 / 33) := by gcongr
      _ = ((4 / 805255 : ℝ) * (1 / 14 : ℝ) ^ m) * ((7 / 6 : ℝ) * (2 / 33)) := by ring
      _ ≤ ((4 / 805255 : ℝ) * (1 / 14 : ℝ) ^ m) * (1 / 14 : ℝ) :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (4 / 805255 : ℝ) * (1 / 14 : ℝ) ^ (m + 1) := by
          rw [pow_succ]
          ring

private noncomputable def solitonSeriesMajorant (x : ℝ) : ℕ → ℝ
  | 0 => 252 / 685
  | 1 => (7 / 200) * x
  | 2 => (3 / 242) * x ^ 2
  | 3 => (2 / 3993) * x ^ 3
  | 4 => (5 / 87846) * x ^ 3
  | k + 5 => (4 / 805255) * (1 / 14) ^ k * x ^ 3

private lemma soliton_uncensored_series_tail_bound {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    (∑' n : ℕ, intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ)) ≤
      252 / 685 + (7 / 200) * x + (3 / 242) * x ^ 2 + (1 / 1750) * x ^ 3 := by
  have htheta1 : intraSlotDecodingProb 1 10 10 0 ≤ 252 / 685 := by
    rw [intraSlotDecodingProb_one (by norm_num) 10 le_rfl, ite_eq_left (by norm_num)]
    have heq : (0 : ℝ) - (10 : ℝ)⁻¹ * 10 = -1 := by norm_num
    rw [heq]
    exact exp_neg_one_le
  have htheta2 : intraSlotDecodingProb 2 10 10 0 ≤ 7 / 200 := by
    rw [intraSlotDecodingProb_eq_repairedThetaFormula one_le_two (by norm_num) (by norm_num)
      le_rfl (by norm_num), repairedThetaFormula_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have he12 : Real.exp (-12) ≤ 1 / 4096 := by
      have hexp12 : (4096 : ℝ) ≤ Real.exp 12 := by
        have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h1 12
        norm_num at hp
        linarith
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4096) hexp12).trans (by norm_num)
    have hterm1 :
        ((Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (2 - 1) : ℝ)) *
            Real.exp (((2 : ℕ) : ℝ) * 0 - ((2 - 1 : ℕ) : ℝ) * 0 * thetaBar 10 1 -
              (10 : ℝ)⁻¹ * (thetaBar 10 1 - 1)) /
            (thetaBar 10 1) ^ (((2 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) + 1) / 2) ≤ (252 / 685) / 11 := by
      rw [thetaBar_def]
      have hnum : Real.exp (((2 : ℕ) : ℝ) * 0 - ((2 - 1 : ℕ) : ℝ) * 0 * ((1 : ℝ) + 10) ^ 1 -
          (10 : ℝ)⁻¹ * (((1 : ℝ) + 10) ^ 1 - 1)) = Real.exp (-1) := by
        congr 1
        norm_num
      have hden : (((1 : ℝ) + 10) ^ 1) ^ (((2 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) + 1) / 2) = 11 := by
        norm_num
      have hfac : ((Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (2 - 1) : ℝ)) = 1 := by
        norm_num
      rw [hfac, one_mul, hnum, hden]
      exact div_le_div_of_nonneg_right exp_neg_one_le (by norm_num)
    have hterm2 :
        ((Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (2 - 2) : ℝ)) *
            Real.exp (((2 : ℕ) : ℝ) * 0 - ((2 - 2 : ℕ) : ℝ) * 0 * thetaBar 10 2 -
              (10 : ℝ)⁻¹ * (thetaBar 10 2 - 1)) /
            (thetaBar 10 2) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) + 1) / 2) ≤
          (1 / 4096) / 11 := by
      rw [thetaBar_def]
      have hnum : Real.exp (((2 : ℕ) : ℝ) * 0 - ((2 - 2 : ℕ) : ℝ) * 0 * ((1 : ℝ) + 10) ^ 2 -
          (10 : ℝ)⁻¹ * (((1 : ℝ) + 10) ^ 2 - 1)) = Real.exp (-12) := by
        congr 1
        norm_num
      have hpow_exp : (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) + 1) / 2) = (1 / 2 : ℝ) := by norm_num
      have hden : (((1 : ℝ) + 10) ^ 2) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) + 1) / 2) = 11 := by
        rw [hpow_exp, show ((1 : ℝ) + 10) ^ 2 = (11 : ℝ) ^ 2 by norm_num,
          ← Real.rpow_natCast (11 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hfac : ((Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (2 - 2) : ℝ)) = 1 := by
        norm_num
      rw [hfac, one_mul, hnum, hden]
      exact div_le_div_of_nonneg_right he12 (by norm_num)
    linarith
  have htheta3 : intraSlotDecodingProb 3 10 10 0 ≤ 3 / 121 := by
    have h1 := intraSlotDecodingProb_le_geom (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (1 : ℝ) ≤ 10) le_rfl
    norm_num at h1
    exact h1
  have hg_tail :
      Summable fun k : ℕ ↦ solitonSeriesMajorant x (k + 5) := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 14 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hgeom.mul_left ((4 / 805255 : ℝ) * x ^ 3)).congr fun k ↦ by
      simp [solitonSeriesMajorant]
      ring
  have hg_summ : Summable (solitonSeriesMajorant x) :=
    (summable_nat_add_iff 5).mp hg_tail
  have hf_summ : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    have hnn := intraSlotDecodingProb_nonneg (n + 1) 10 10 0
    have hle1 := intraSlotDecodingProb_le_one (n + 1) 10 10 0
    rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_pow]
    calc
      intraSlotDecodingProb (n + 1) 10 10 0 * ‖x‖ ^ n / (Nat.factorial n : ℝ)
        ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hterm : ∀ n : ℕ,
      intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ) ≤
        solitonSeriesMajorant x n := by
    intro n
    rcases n with _ | _ | _ | _ | _ | k
    · simpa [solitonSeriesMajorant] using htheta1
    · have heq : intraSlotDecodingProb (0 + 1 + 1) 10 10 0 * x ^ (0 + 1) /
          (Nat.factorial (0 + 1) : ℝ) = intraSlotDecodingProb 2 10 10 0 * x := by
        simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right htheta2 hx0
    · have hmul := mul_le_mul_of_nonneg_right htheta3 (pow_nonneg hx0 2)
      dsimp only [solitonSeriesMajorant]
      norm_num at hmul ⊢
      linarith
    · have hgeom := intraSlotDecodingProb_le_geom (by decide : 1 ≤ 4)
        (by norm_num : (0 : ℝ) < 10) (by norm_num : (1 : ℝ) ≤ 10) le_rfl
      have hmul := mul_le_mul_of_nonneg_right hgeom (pow_nonneg hx0 3)
      dsimp only [solitonSeriesMajorant]
      norm_num at hmul ⊢
      linarith
    · have hgeom := intraSlotDecodingProb_le_geom (by decide : 1 ≤ 5)
        (by norm_num : (0 : ℝ) < 10) (by norm_num : (1 : ℝ) ≤ 10) le_rfl
      have hmul := mul_le_mul_of_nonneg_right hgeom (pow_nonneg hx0 4)
      have hx4_pow : x ^ 4 ≤ 4 * x ^ 3 := by
        calc
          x ^ 4 = x ^ 3 * x := by ring
          _ ≤ x ^ 3 * 4 := mul_le_mul_of_nonneg_left hx4 (pow_nonneg hx0 3)
          _ = 4 * x ^ 3 := by ring
      dsimp only [solitonSeriesMajorant]
      norm_num at hmul ⊢
      linarith
    · have hgeom := intraSlotDecodingProb_le_geom (by omega : 1 ≤ k + 6)
        (by norm_num : (0 : ℝ) < 10) (by norm_num : (1 : ℝ) ≤ 10) le_rfl
      have hpow_split : x ^ (k + 5) = x ^ 3 * x ^ (k + 2) := by ring
      have hxk : x ^ (k + 2) ≤ 4 ^ (k + 2) := pow_le_pow_left₀ hx0 hx4 (k + 2)
      have hcoeff_eq :
          ((k + 6 : ℕ) : ℝ) * (1 + (10 : ℝ))⁻¹ ^ (k + 5) / (Nat.factorial (k + 5) : ℝ) =
            ((k + 6 : ℕ) : ℝ) / ((11 : ℝ) ^ (k + 5) * (Nat.factorial (k + 5) : ℝ)) := by
        rw [inv_pow]
        norm_num
        ring
      have hpow_fac_nn : 0 ≤ x ^ (k + 5) / (Nat.factorial (k + 5) : ℝ) :=
        div_nonneg (pow_nonneg hx0 _) (Nat.cast_nonneg _)
      calc
        intraSlotDecodingProb (k + 5 + 1) 10 10 0 * x ^ (k + 5) /
            (Nat.factorial (k + 5) : ℝ)
          = intraSlotDecodingProb (k + 6) 10 10 0 *
              (x ^ (k + 5) / (Nat.factorial (k + 5) : ℝ)) := by ring
        _ ≤ (((k + 6 : ℕ) : ℝ) * (1 + (10 : ℝ))⁻¹ ^ (k + 5)) *
              (x ^ (k + 5) / (Nat.factorial (k + 5) : ℝ)) :=
            mul_le_mul_of_nonneg_right hgeom hpow_fac_nn
        _ = (((k + 6 : ℕ) : ℝ) * (1 + (10 : ℝ))⁻¹ ^ (k + 5) /
              (Nat.factorial (k + 5) : ℝ)) * (x ^ 3 * x ^ (k + 2)) := by
            rw [hpow_split]
            ring
        _ = (((k + 6 : ℕ) : ℝ) / ((11 : ℝ) ^ (k + 5) * (Nat.factorial (k + 5) : ℝ))) *
              (x ^ 3 * x ^ (k + 2)) := by rw [hcoeff_eq]
        _ ≤ (((k + 6 : ℕ) : ℝ) / ((11 : ℝ) ^ (k + 5) * (Nat.factorial (k + 5) : ℝ))) *
              (x ^ 3 * 4 ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxk (pow_nonneg hx0 3))
              (by positivity)
        _ = (((k + 6 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 2) /
              ((11 : ℝ) ^ (k + 5) * (Nat.factorial (k + 5) : ℝ))) * x ^ 3 := by ring
        _ ≤ ((4 / 805255 : ℝ) * (1 / 14 : ℝ) ^ k) * x ^ 3 :=
            mul_le_mul_of_nonneg_right (soliton_fac_bound k) (pow_nonneg hx0 3)
        _ = solitonSeriesMajorant x (k + 5) := rfl
  have htail_sum :
      (∑' k : ℕ, solitonSeriesMajorant x (k + 5)) = (56 / 10468315 : ℝ) * x ^ 3 := by
    have heq : (fun k : ℕ ↦ solitonSeriesMajorant x (k + 5)) =
        fun k : ℕ ↦ ((4 / 805255 : ℝ) * x ^ 3) * (1 / 14 : ℝ) ^ k := by
      funext k
      dsimp only [solitonSeriesMajorant]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hsum_le := Summable.tsum_le_tsum hterm hf_summ hg_summ
  rw [← hg_summ.sum_add_tsum_nat_add 5, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, htail_sum] at hsum_le
  dsimp only [solitonSeriesMajorant] at hsum_le
  have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hcoeff_le : (2 / 3993 + 5 / 87846 + 56 / 10468315 : ℝ) ≤ 1 / 1750 := by norm_num
  nlinarith

private lemma sum_range_ten_div (xN xD : ℝ) (hxD : xD ≠ 0) :
    (∑ i ∈ Finset.range 10, (xN / xD) ^ i / (Nat.factorial i : ℝ)) =
      (362880 * xD ^ 9 + 362880 * xN * xD ^ 8 + 181440 * xN ^ 2 * xD ^ 7 +
        60480 * xN ^ 3 * xD ^ 6 + 15120 * xN ^ 4 * xD ^ 5 + 3024 * xN ^ 5 * xD ^ 4 +
        504 * xN ^ 6 * xD ^ 3 + 72 * xN ^ 7 * xD ^ 2 + 9 * xN ^ 8 * xD + xN ^ 9) /
      (362880 * xD ^ 9) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial]
  field_simp
  ring

private lemma deLimit_ge_of_validSolitonInterval {t : QPair × QPair × QPair}
    (hval : validSolitonInterval t = true) :
    qToReal t.2.2 ≤ deLimit truncatedSolitonDist 10 10 0 (qToReal t.1) := by
  rcases t with ⟨⟨aN, aD⟩, ⟨bN, bD⟩, ⟨pN, pD⟩⟩
  simp only [validSolitonInterval, decide_eq_true_eq] at hval
  rcases hval with ⟨haD, _, hpD, haN, ha32, _, hpN, hpND, hcheck, _⟩
  have ha_nn : 0 ≤ qToReal (aN, aD) :=
    div_nonneg (by exact_mod_cast haN) (Int.cast_pos.mpr haD).le
  have hp_nn : 0 ≤ qToReal (pN, pD) :=
    div_nonneg (by exact_mod_cast hpN) (Int.cast_pos.mpr hpD).le
  have hp_le1 : qToReal (pN, pD) ≤ 1 :=
    (div_le_one (Int.cast_pos.mpr hpD)).mpr (by exact_mod_cast hpND)
  refine le_deLimit_of_le_slotFailureMap truncatedSolitonDist (by norm_num) (by norm_num) le_rfl
    ha_nn hp_nn hp_le1 ?_
  rw [slotFailureMap_def, avgRepetitionFactor_truncatedSolitonDist,
    edgeDegreePoly_truncatedSolitonDist]
  set xN : ℤ := aN * (5 * pN * pD ^ 2 + 3 * pN ^ 2 * pD + 2 * pN ^ 3)
  set xD : ℤ := 4 * aD * pD ^ 3
  have hxD_pos : 0 < xD := by dsimp only [xD]; positivity
  have hxD_ne : (xD : ℝ) ≠ 0 := (Int.cast_pos.mpr hxD_pos).ne'
  set x : ℝ := (xN : ℝ) / (xD : ℝ)
  have hx_eq : qToReal (aN, aD) * (5 / 2) *
      ((1 / 2) * qToReal (pN, pD) + (3 / 10) * qToReal (pN, pD) ^ 2 +
        (1 / 5) * qToReal (pN, pD) ^ 3) = x := by
    dsimp only [x, xN, xD, qToReal]
    push_cast
    field_simp
    ring
  have hx0 : 0 ≤ x := by rw [← hx_eq]; positivity
  have hx4 : x ≤ 4 := by
    have ha_le : qToReal (aN, aD) ≤ 3 / 2 := by
      rw [qToReal, div_le_div_iff₀ (Int.cast_pos.mpr haD) (by norm_num)]
      exact_mod_cast (by omega : aN * 2 ≤ 3 * aD)
    have hlam1 : (1 / 2 : ℝ) * qToReal (pN, pD) + (3 / 10) * qToReal (pN, pD) ^ 2 +
        (1 / 5) * qToReal (pN, pD) ^ 3 ≤ 1 := by
      have hp2 : qToReal (pN, pD) ^ 2 ≤ 1 := pow_le_one₀ hp_nn hp_le1
      have hp3 : qToReal (pN, pD) ^ 3 ≤ 1 := pow_le_one₀ hp_nn hp_le1
      linarith
    rw [← hx_eq]
    calc
      qToReal (aN, aD) * (5 / 2) * ((1 / 2) * qToReal (pN, pD) +
          (3 / 10) * qToReal (pN, pD) ^ 2 + (1 / 5) * qToReal (pN, pD) ^ 3)
        ≤ (3 / 2 : ℝ) * (5 / 2) * 1 := by gcongr
      _ ≤ 4 := by norm_num
  have hser := soliton_uncensored_series_tail_bound hx0 hx4
  set expN : ℤ :=
    362880 * xD ^ 9 + 362880 * xN * xD ^ 8 + 181440 * xN ^ 2 * xD ^ 7 +
    60480 * xN ^ 3 * xD ^ 6 + 15120 * xN ^ 4 * xD ^ 5 + 3024 * xN ^ 5 * xD ^ 4 +
    504 * xN ^ 6 * xD ^ 3 + 72 * xN ^ 7 * xD ^ 2 + 9 * xN ^ 8 * xD + xN ^ 9
  set expD : ℤ := 362880 * xD ^ 9
  have hexp_ge : (expN : ℝ) / (expD : ℝ) ≤ Real.exp x := by
    have hsum_eq : (∑ i ∈ Finset.range 10, x ^ i / (Nat.factorial i : ℝ)) =
        (expN : ℝ) / (expD : ℝ) := by
      dsimp only [x, expN, expD]
      push_cast
      exact sum_range_ten_div (xN : ℝ) (xD : ℝ) hxD_ne
    rw [← hsum_eq]
    exact Real.sum_le_exp_of_nonneg hx0 10
  set subN : ℤ :=
    42688800 * xD ^ 3 + 4061365 * xN * xD ^ 2 + 1438500 * xN ^ 2 * xD + 66308 * xN ^ 3
  set subD : ℤ := 116039000 * xD ^ 3
  have hsub_eq : (252 : ℝ) / 685 + (7 / 200) * x + (3 / 242) * x ^ 2 + (1 / 1750) * x ^ 3 =
      (subN : ℝ) / (subD : ℝ) := by
    dsimp only [x, subN, subD]
    push_cast
    field_simp
    ring
  have hcheck_r : (subN : ℝ) / (subD : ℝ) ≤ (1 - qToReal (pN, pD)) * ((expN : ℝ) / (expD : ℝ)) := by
    have hpD_pos : (0 : ℝ) < (pD : ℝ) := Int.cast_pos.mpr hpD
    have h1mp_eq : 1 - qToReal (pN, pD) = ((pD - pN : ℤ) : ℝ) / (pD : ℝ) := by
      rw [qToReal]
      push_cast
      field_simp
    have hsubD_pos : (0 : ℝ) < (subD : ℝ) := by dsimp only [subD]; positivity
    have hexpD_pos : (0 : ℝ) < (expD : ℝ) := by dsimp only [expD]; positivity
    rw [h1mp_eq, div_mul_div_comm, div_le_div_iff₀ hsubD_pos (mul_pos hpD_pos hexpD_pos)]
    exact_mod_cast hcheck
  have h1mp_nn : 0 ≤ 1 - qToReal (pN, pD) := sub_nonneg.mpr hp_le1
  have hsub_le : (252 : ℝ) / 685 + (7 / 200) * x + (3 / 242) * x ^ 2 + (1 / 1750) * x ^ 3 ≤
      (1 - qToReal (pN, pD)) * Real.exp x := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge h1mp_nn
    linarith
  have hneg_eq : -qToReal (aN, aD) * (5 / 2) *
      ((1 / 2) * qToReal (pN, pD) + (3 / 10) * qToReal (pN, pD) ^ 2 +
        (1 / 5) * qToReal (pN, pD) ^ 3) = -x := by
    rw [← hx_eq]
    ring
  rw [hneg_eq, hx_eq]
  have hmul_exp := mul_le_mul_of_nonneg_left (hser.trans hsub_le) (Real.exp_pos (-x)).le
  have hcancel : Real.exp (-x) * ((1 - qToReal (pN, pD)) * Real.exp x) =
      1 - qToReal (pN, pD) := by
    calc
      Real.exp (-x) * ((1 - qToReal (pN, pD)) * Real.exp x)
        = (1 - qToReal (pN, pD)) * (Real.exp (-x) * Real.exp x) := by ring
      _ = (1 - qToReal (pN, pD)) * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 - qToReal (pN, pD) := mul_one _
  linarith

private lemma throughput_lt_of_validSolitonIntervals :
    ∀ (xs : List (QPair × QPair × QPair)),
      xs.all validSolitonInterval = true →
      ∀ {L_a : ℝ}, (∃ t ∈ xs, qToReal t.1 ≤ L_a ∧ L_a ≤ qToReal t.2.1) →
        asymptoticThroughputOfActiveLoad truncatedSolitonDist 10 10 0 L_a < 3 / 16
  | [], _, _, ⟨_, ht, _⟩ => False.elim (List.not_mem_nil ht)
  | (a, b, p) :: rest, hvalid, L_a, hmem => by
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    rcases hmem with ⟨t, ht, hta, htb⟩
    rcases List.mem_cons.mp ht with rfl | ht_rest
    · have hval := hvalid.1
      have hval' := hval
      rcases a with ⟨aN, aD⟩
      rcases b with ⟨bN, bD⟩
      rcases p with ⟨pN, pD⟩
      simp only [validSolitonInterval, decide_eq_true_eq] at hval'
      rcases hval' with ⟨haD, hbD, hpD, haN, _, _, hpN, _, _, hthpt⟩
      have ha_nn : 0 ≤ qToReal (aN, aD) :=
        div_nonneg (by exact_mod_cast haN) (Int.cast_pos.mpr haD).le
      have hp_nn : 0 ≤ qToReal (pN, pD) :=
        div_nonneg (by exact_mod_cast hpN) (Int.cast_pos.mpr hpD).le
      have hp_de : qToReal (pN, pD) ≤ deLimit truncatedSolitonDist 10 10 0 (qToReal (aN, aD)) :=
        deLimit_ge_of_validSolitonInterval hval
      have hde_mono : deLimit truncatedSolitonDist 10 10 0 (qToReal (aN, aD)) ≤
          deLimit truncatedSolitonDist 10 10 0 L_a :=
        deLimit_mono_activeLoad truncatedSolitonDist (by norm_num) (by norm_num) le_rfl ha_nn hta
      have hphi_le : truncatedSolitonDist.nodeDegreePoly (qToReal (pN, pD)) ≤
          asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a := by
        rw [asymptoticActivePLR_def]
        exact truncatedSolitonDist.nodeDegreePoly_mono hp_nn (hp_de.trans hde_mono)
      set phiComplN : ℤ := 8 * pD ^ 4 - 5 * pN ^ 2 * pD ^ 2 - 2 * pN ^ 3 * pD - pN ^ 4
      have h1m_phi : 1 - truncatedSolitonDist.nodeDegreePoly (qToReal (pN, pD)) =
          (phiComplN : ℝ) / ((8 * pD ^ 4 : ℤ) : ℝ) := by
        rw [nodeDegreePoly_truncatedSolitonDist]
        dsimp only [phiComplN, qToReal]
        push_cast
        field_simp
        ring
      have hLa_nn : 0 ≤ L_a := ha_nn.trans hta
      have h1m_nn : 0 ≤ 1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a :=
        sub_nonneg.mpr (asymptoticActivePLR_le_one truncatedSolitonDist 10 10 0 hLa_nn)
      have h1m_le : 1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a ≤
          (phiComplN : ℝ) / ((8 * pD ^ 4 : ℤ) : ℝ) := by
        linarith
      have hthpt_r : qToReal (bN, bD) * ((phiComplN : ℝ) / ((8 * pD ^ 4 : ℤ) : ℝ)) < 3 / 16 := by
        have hbD_pos : (0 : ℝ) < (bD : ℝ) := Int.cast_pos.mpr hbD
        have hpD4_pos : (0 : ℝ) < ((8 * pD ^ 4 : ℤ) : ℝ) := by positivity
        rw [qToReal, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hbD_pos hpD4_pos) (by norm_num)]
        exact_mod_cast (by linarith : bN * phiComplN * 16 < 3 * (bD * (8 * pD ^ 4)))
      rw [asymptoticThroughputOfActiveLoad_def]
      calc
        L_a * (1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a)
          ≤ qToReal (bN, bD) * ((phiComplN : ℝ) / ((8 * pD ^ 4 : ℤ) : ℝ)) :=
              mul_le_mul htb h1m_le h1m_nn (ha_nn.trans (hta.trans htb))
        _ < 3 / 16 := hthpt_r
    · exact throughput_lt_of_validSolitonIntervals rest hvalid.2 ⟨t, ht_rest, hta, htb⟩

private lemma truncatedSoliton_uncensored_low_lt {L_a : ℝ} (h0 : 0 ≤ L_a) (hhi : L_a ≤ 19 / 80) :
    asymptoticThroughputOfActiveLoad truncatedSolitonDist 10 10 0 L_a < 3 / 16 := by
  have hp_lb : 1 - Real.exp (-1) ≤ deLimit truncatedSolitonDist 10 10 0 L_a := by
    have h := (deLimit_pos_of_nu_lt truncatedSolitonDist (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (1 : ℝ) ≤ 10) le_rfl (by norm_num : (0 : ℝ) < (10 : ℝ)⁻¹ * 10) h0).1
    have hexp_eq : (0 : ℝ) - (10 : ℝ)⁻¹ * 10 = -1 := by norm_num
    rwa [hexp_eq] at h
  have hp_433 : (433 : ℝ) / 685 ≤ deLimit truncatedSolitonDist 10 10 0 L_a := by
    linarith [exp_neg_one_le]
  have hplr_ge : (33 : ℝ) / 100 ≤ asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a := by
    rw [asymptoticActivePLR_def]
    have hmono :=
      truncatedSolitonDist.nodeDegreePoly_mono (by norm_num : (0 : ℝ) ≤ 433 / 685) hp_433
    rw [nodeDegreePoly_truncatedSolitonDist] at hmono
    norm_num at hmono
    linarith
  rw [asymptoticThroughputOfActiveLoad_def]
  have h1m : 1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a ≤ 67 / 100 := by linarith
  have h1m_nn : 0 ≤ 1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a :=
    sub_nonneg.mpr (asymptoticActivePLR_le_one truncatedSolitonDist 10 10 0 h0)
  calc
    L_a * (1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a)
      ≤ (19 / 80 : ℝ) * (67 / 100) := mul_le_mul hhi h1m h1m_nn (by norm_num)
    _ < 3 / 16 := by norm_num

private lemma tsum_succ_mul_pow_div_factorial (y : ℝ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * y ^ n / (Nat.factorial n : ℝ)) = (1 + y) * Real.exp y := by
  have hs0 : Summable fun n : ℕ ↦ y ^ n / (Nat.factorial n : ℝ) :=
    Real.summable_pow_div_factorial y
  have hs_mul : Summable fun n : ℕ ↦ y * (y ^ n / (Nat.factorial n : ℝ)) :=
    hs0.mul_left y
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * y ^ n / (Nat.factorial n : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine hs_mul.congr fun m ↦ ?_
    rw [Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hm1]
  have hsum1 : (∑' n : ℕ, (n : ℝ) * y ^ n / (Nat.factorial n : ℝ)) = y * Real.exp y := by
    have hs1_shift : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * y ^ (m + 1) /
        (Nat.factorial (m + 1) : ℝ) :=
      (summable_nat_add_iff 1).mpr hs1
    rw [tsum_eq_zero_add' hs1_shift]
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_add]
    have heq : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * y ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) =
        fun m : ℕ ↦ y * (y ^ m / (Nat.factorial m : ℝ)) := by
      funext m
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ']
      field_simp [hm1]
    rw [heq, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * y ^ n / (Nat.factorial n : ℝ)) =
      fun n : ℕ ↦ (n : ℝ) * y ^ n / (Nat.factorial n : ℝ) + y ^ n / (Nat.factorial n : ℝ) := by
    funext n
    push_cast
    ring
  rw [hsplit, Summable.tsum_add hs1 hs0, hsum1, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  ring

private lemma truncatedSoliton_uncensored_tail_lt {L_a : ℝ} (hlo : 27 / 8 ≤ L_a) :
    asymptoticThroughputOfActiveLoad truncatedSolitonDist 10 10 0 L_a < 3 / 16 := by
  have hLa0 : 0 ≤ L_a := by linarith
  have hlast_mem : ((71, 50), (27, 8), (391, 400)) ∈ solitonRandomIntervals := by
    decide
  have hlast_val :
      validSolitonInterval ((71, 50), (27, 8), (391, 400)) = true :=
    List.all_eq_true.mp solitonRandomIntervals_valid _ hlast_mem
  have hp_391 : (391 : ℝ) / 400 ≤ deLimit truncatedSolitonDist 10 10 0 L_a := by
    have h1 : (391 : ℝ) / 400 ≤ deLimit truncatedSolitonDist 10 10 0 (71 / 50) := by
      simpa [qToReal] using deLimit_ge_of_validSolitonInterval hlast_val
    have h2 : deLimit truncatedSolitonDist 10 10 0 (71 / 50) ≤
        deLimit truncatedSolitonDist 10 10 0 L_a :=
      deLimit_mono_activeLoad truncatedSolitonDist (by norm_num) (by norm_num) le_rfl
        (by norm_num) (by linarith)
    exact h1.trans h2
  set p : ℝ := deLimit truncatedSolitonDist 10 10 0 L_a
  have hp_mem := deLimit_mem_Icc truncatedSolitonDist 10 10 0 hLa0
  have hp_nn : 0 ≤ p := hp_mem.1
  have hp_le1 : p ≤ 1 := hp_mem.2
  set q : ℝ := truncatedSolitonDist.edgeDegreePoly p
  have hq_1920 : (19 : ℝ) / 20 ≤ q := by
    have hmono :=
      truncatedSolitonDist.edgeDegreePoly_mono (by norm_num : (0 : ℝ) ≤ 391 / 400) hp_391
    rw [edgeDegreePoly_truncatedSolitonDist] at hmono
    dsimp only [q]
    norm_num at hmono
    linarith
  set x : ℝ := L_a * (5 / 2) * q
  have hx_ge_La : (19 : ℝ) / 8 * L_a ≤ x := by
    dsimp only [x]
    nlinarith
  have hx_ge8 : (8 : ℝ) ≤ x := by linarith
  have hLa_le_x : L_a ≤ (8 / 19 : ℝ) * x := by linarith
  have hfix : p = slotFailureMap truncatedSolitonDist 10 10 0 L_a q :=
    (deLimit_fixedPoint truncatedSolitonDist (by norm_num) (by norm_num) le_rfl hLa0).symm
  have h1mp_eq : 1 - p = Real.exp (-x) *
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ) := by
    rw [hfix, slotFailureMap_def, avgRepetitionFactor_truncatedSolitonDist]
    have hexp : Real.exp (-L_a * (5 / 2) * q) = Real.exp (-x) := by
      congr 1
      dsimp only [x]
      ring
    rw [hexp]
    dsimp only [x]
    ring
  have hf_summ : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    have hnn := intraSlotDecodingProb_nonneg (n + 1) 10 10 0
    have hle1 := intraSlotDecodingProb_le_one (n + 1) 10 10 0
    rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_pow]
    calc
      intraSlotDecodingProb (n + 1) 10 10 0 * ‖x‖ ^ n / (Nat.factorial n : ℝ)
        ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hg_summ : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (x / 11) ^ n / (Nat.factorial n : ℝ) := by
    have hs0 := Real.summable_pow_div_factorial (x / 11)
    have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * (x / 11) ^ n / (Nat.factorial n : ℝ) := by
      rw [← summable_nat_add_iff 1]
      refine (hs0.mul_left (x / 11)).congr fun m ↦ ?_
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ']
      field_simp [hm1]
    refine (hs1.add hs0).congr fun n ↦ ?_
    push_cast
    ring
  have hterm : ∀ n : ℕ,
      intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * (x / 11) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    have hgeom := intraSlotDecodingProb_le_geom (Nat.succ_pos n) (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (1 : ℝ) ≤ 10) le_rfl
    have hpow_fac : 0 ≤ x ^ n / (Nat.factorial n : ℝ) :=
      div_nonneg (pow_nonneg (by positivity) n) (Nat.cast_nonneg _)
    have hcalc : ((n + 1 : ℕ) : ℝ) * (1 + (10 : ℝ))⁻¹ ^ (n + 1 - 1) *
        (x ^ n / (Nat.factorial n : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * (x / 11) ^ n / (Nat.factorial n : ℝ) := by
      simp only [Nat.add_sub_cancel]
      have hpow_eq : (1 + (10 : ℝ))⁻¹ ^ n * x ^ n = (x / 11) ^ n := by
        rw [← mul_pow, show (1 + (10 : ℝ))⁻¹ * x = x / 11 by ring]
      calc
        ((n + 1 : ℕ) : ℝ) * (1 + (10 : ℝ))⁻¹ ^ n * (x ^ n / (Nat.factorial n : ℝ))
          = ((n + 1 : ℕ) : ℝ) * ((1 + (10 : ℝ))⁻¹ ^ n * x ^ n) /
              (Nat.factorial n : ℝ) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (x / 11) ^ n / (Nat.factorial n : ℝ) := by rw [hpow_eq]
    calc
      intraSlotDecodingProb (n + 1) 10 10 0 * x ^ n / (Nat.factorial n : ℝ)
        = intraSlotDecodingProb (n + 1) 10 10 0 * (x ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * (1 + (10 : ℝ))⁻¹ ^ (n + 1 - 1)) *
            (x ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_right hgeom hpow_fac
      _ = ((n + 1 : ℕ) : ℝ) * (x / 11) ^ n / (Nat.factorial n : ℝ) := hcalc
  have h1mp_ub : 1 - p ≤ (1 + x / 11) * Real.exp (-(10 / 11) * x) := by
    have htsum := (Summable.tsum_le_tsum hterm hf_summ hg_summ).trans_eq
      (tsum_succ_mul_pow_div_factorial (x / 11))
    rw [h1mp_eq]
    have hmul := mul_le_mul_of_nonneg_left htsum (Real.exp_pos (-x)).le
    have hexp_eq : Real.exp (-x) * ((1 + x / 11) * Real.exp (x / 11)) =
        (1 + x / 11) * Real.exp (-(10 / 11) * x) := by
      rw [mul_comm (Real.exp (-x)), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    exact hmul.trans_eq hexp_eq
  have hphi_ub : 1 - truncatedSolitonDist.nodeDegreePoly p ≤ (5 / 2) * (1 - p) := by
    rw [nodeDegreePoly_truncatedSolitonDist]
    have hid : 1 - ((5 / 8 : ℝ) * p ^ 2 + (1 / 4) * p ^ 3 + (1 / 8) * p ^ 4) =
        ((5 / 8 : ℝ) * (1 + p) + (1 / 4) * (1 + p + p ^ 2) +
          (1 / 8) * (1 + p + p ^ 2 + p ^ 3)) * (1 - p) := by
      ring
    rw [hid]
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp_nn hp_le1
    have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp_nn hp_le1
    have hfactor : (5 / 8 : ℝ) * (1 + p) + (1 / 4) * (1 + p + p ^ 2) +
        (1 / 8) * (1 + p + p ^ 2 + p ^ 3) ≤ 5 / 2 := by
      linarith
    exact mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr hp_le1)
  have hexp_tail : (2500 / 483153 : ℝ) * x ^ 5 ≤ Real.exp ((10 / 11) * x) := by
    have hu0 : 0 ≤ (10 / 11 : ℝ) * x := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu0 6
    have hsingle : ((10 / 11 : ℝ) * x) ^ 5 / (Nat.factorial 5 : ℝ) ≤
        ∑ i ∈ Finset.range 6, ((10 / 11 : ℝ) * x) ^ i / (Nat.factorial i : ℝ) := by
      refine Finset.single_le_sum
        (f := fun i : ℕ ↦ ((10 / 11 : ℝ) * x) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg hu0 i) (Nat.cast_nonneg _))
        (by decide : 5 ∈ Finset.range 6)
    have hterm5 :
        ((10 / 11 : ℝ) * x) ^ 5 / (Nat.factorial 5 : ℝ) = (2500 / 483153 : ℝ) * x ^ 5 := by
      norm_num
      ring
    exact (hterm5.symm.trans_le hsingle).trans hsum
  have hx_pow1 : x ≤ x ^ 5 / 4096 := by
    have hx8 : 1 ≤ x / 8 := by linarith
    have hpow := one_le_pow₀ hx8 (n := 4)
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ x)
    have hpow_eq : x * (x / 8) ^ 4 = x ^ 5 / 4096 := by ring
    exact (hmul.trans_eq hpow_eq).trans_eq' (mul_one x)
  have hx_pow2 : x ^ 2 ≤ x ^ 5 / 512 := by
    have hx8 : 1 ≤ x / 8 := by linarith
    have hpow := one_le_pow₀ hx8 (n := 3)
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ x ^ 2)
    have hpow_eq : x ^ 2 * (x / 8) ^ 3 = x ^ 5 / 512 := by ring
    exact (hmul.trans_eq hpow_eq).trans_eq' (mul_one (x ^ 2))
  have hpoly_ub : ((20 : ℝ) / 19 * x + (20 : ℝ) / 209 * x ^ 2) ≤
      (1 / 10 : ℝ) * Real.exp ((10 / 11) * x) := by
    have h1 : (20 : ℝ) / 19 * x + (20 : ℝ) / 209 * x ^ 2 ≤
        (1 / 10 : ℝ) * ((2500 / 483153 : ℝ) * x ^ 5) := by
      calc
        (20 : ℝ) / 19 * x + (20 : ℝ) / 209 * x ^ 2
          ≤ (20 : ℝ) / 19 * (x ^ 5 / 4096) + (20 : ℝ) / 209 * (x ^ 5 / 512) := by gcongr
        _ = ((20 : ℝ) / 19 / 4096 + (20 : ℝ) / 209 / 512) * x ^ 5 := by ring
        _ ≤ ((1 / 10 : ℝ) * (2500 / 483153 : ℝ)) * x ^ 5 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by positivity) 5)
        _ = (1 / 10 : ℝ) * ((2500 / 483153 : ℝ) * x ^ 5) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_tail (by norm_num))
  have h1m_plr_nn : 0 ≤ 1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a :=
    sub_nonneg.mpr (asymptoticActivePLR_le_one truncatedSolitonDist 10 10 0 hLa0)
  have h1m_plr_ub : 1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a ≤
      (5 / 2) * ((1 + x / 11) * Real.exp (-(10 / 11) * x)) := by
    rw [asymptoticActivePLR_def]
    exact hphi_ub.trans (mul_le_mul_of_nonneg_left h1mp_ub (by norm_num))
  rw [asymptoticThroughputOfActiveLoad_def]
  calc
    L_a * (1 - asymptoticActivePLR truncatedSolitonDist 10 10 0 L_a)
      ≤ ((8 / 19 : ℝ) * x) * ((5 / 2) * ((1 + x / 11) * Real.exp (-(10 / 11) * x))) :=
          mul_le_mul hLa_le_x h1m_plr_ub h1m_plr_nn (by positivity)
    _ = ((20 : ℝ) / 19 * x + (20 : ℝ) / 209 * x ^ 2) * Real.exp (-(10 / 11) * x) := by
          ring
    _ ≤ ((1 / 10 : ℝ) * Real.exp ((10 / 11) * x)) * Real.exp (-(10 / 11) * x) :=
          mul_le_mul_of_nonneg_right hpoly_ub (Real.exp_pos _).le
    _ = 1 / 10 := by
          rw [mul_assoc, ← Real.exp_add,
            show (10 / 11 : ℝ) * x + -(10 / 11) * x = 0 by ring, Real.exp_zero, mul_one]
    _ < 3 / 16 := by norm_num

/-- Strict global throughput upper bound `< 3 / 16` for random censoring (equivalently uncensored
`\nu = 0` IRSA) on the truncated Soliton distribution at `(\rho_0, \gamma_{\mathrm{th}}) = (10, 10)`
for every active load `0 \le L_a`. -/
theorem randomCensoringThroughput_truncatedSoliton_lt {L_a : ℝ} (hLa : 0 ≤ L_a) :
    asymptoticThroughputOfActiveLoad truncatedSolitonDist 10 10 0 L_a < 3 / 16 := by
  by_cases hlow : L_a ≤ 19 / 80
  · exact truncatedSoliton_uncensored_low_lt hLa hlow
  · have hge_low : qToReal (19, 80) ≤ L_a := by
      change (19 : ℝ) / 80 ≤ L_a
      exact (not_le.mp hlow).le
    by_cases hmid : L_a ≤ 27 / 8
    · have hle_hi : L_a ≤ qToReal (27, 8) := hmid
      exact throughput_lt_of_validSolitonIntervals solitonRandomIntervals
        solitonRandomIntervals_valid
        (mem_of_coversInterval solitonRandomIntervals solitonRandomIntervals_pos
          (19, 80) (27, 8) (by norm_num) (by norm_num)
          solitonRandomIntervals_covers hge_low hle_hi)
    · exact truncatedSoliton_uncensored_tail_lt (not_le.mp hmid).le

/-- Strict `> 4x` peak throughput gain of CSI censoring over random censoring on the truncated
Soliton benchmark at `(\rho_0, \gamma_{\mathrm{th}}) = (10, 10)`: CSI censoring with
`L_{\mathrm{tgt}} = (3 / 4) \exp(1) < L^*(1)` achieves zero active PLR and exact throughput `3 / 4`
at every load `L \ge L_{\mathrm{tgt}}`, whereas random censoring achieves strictly less than
`3 / 16` at every load `L_1 \ge 0` and every participation probability `p_a \ge 0`. -/
theorem csiCensoring_four_times_gain_over_randomCensoring {L₁ p_a L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hpa : 0 ≤ p_a) (hL₂ : (3 / 4 : ℝ) * Real.exp 1 ≤ L₂) :
    let L_tgt : ℝ := (3 / 4 : ℝ) * Real.exp 1
    L_tgt < systemInflectionLoad truncatedSolitonDist 10 10 1 ∧
      asymptoticActivePLR truncatedSolitonDist 10 10 (optimalCensorThreshold 10 10 L_tgt L₂)
        (asymptoticActiveLoad (optimalCensorThreshold 10 10 L_tgt L₂) L₂) = 0 ∧
      asymptoticThroughput truncatedSolitonDist 10 10 (optimalCensorThreshold 10 10 L_tgt L₂) L₂ =
        3 / 4 ∧
      4 * randomCensoringThroughput truncatedSolitonDist 10 10 L₁ p_a <
        asymptoticThroughput truncatedSolitonDist 10 10 (optimalCensorThreshold 10 10 L_tgt L₂)
          L₂ := by
  dsimp only
  have hglobal := truncatedSolitonDist_global_zeroActivePLR_optimalThreshold
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (1 : ℝ) ≤ 10)
  have hinv_eq : (10 : ℝ)⁻¹ * 10 = 1 := by norm_num
  rw [hinv_eq] at hglobal
  rcases hglobal with ⟨hinf_lt, hspec⟩
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by positivity) hL₂
  rcases hspec L₂ hL₂_pos.le with ⟨hplr0, hthpt⟩
  have hmin_eq : min L₂ ((3 / 4 : ℝ) * Real.exp 1) * Real.exp (-1) = 3 / 4 := by
    rw [min_eq_right hL₂, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hmin_eq] at hthpt
  have hrand_lt : randomCensoringThroughput truncatedSolitonDist 10 10 L₁ p_a < 3 / 16 := by
    rw [randomCensoringThroughput_eq_uncensored]
    exact randomCensoringThroughput_truncatedSoliton_lt (mul_nonneg hL₁ hpa)
  refine ⟨hinf_lt, hplr0, hthpt, ?_⟩
  linarith

/-- Corollary for optimal random censoring `p_a = \min(1, L_{a,\mathrm{opt}} / L)`: for every
target active load `0 < L_{a,\mathrm{opt}}` and every `L_1 > 0`, optimal random censoring has
throughput strictly below `3 / 16`, so CSI censoring at `L_2 \ge (3 / 4) \exp(1)` achieves strictly
more than `4x` its throughput. -/
theorem csiCensoring_four_times_gain_over_optimalRandomCensoring {L_a_opt L₁ L₂ : ℝ}
    (hopt : 0 < L_a_opt) (hL₁ : 0 < L₁) (hL₂ : (3 / 4 : ℝ) * Real.exp 1 ≤ L₂) :
    4 * randomCensoringThroughput truncatedSolitonDist 10 10 L₁
        (optimalRandomParticipation L_a_opt L₁) <
      asymptoticThroughput truncatedSolitonDist 10 10
        (optimalCensorThreshold 10 10 ((3 / 4 : ℝ) * Real.exp 1) L₂) L₂ :=
  (csiCensoring_four_times_gain_over_randomCensoring hL₁.le
    (optimalRandomParticipation_mem_Ioc hopt hL₁).1.le hL₂).2.2.2

end Papers.arxiv_2302_12489
