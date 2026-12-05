module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Nikolaos Pappas, Tony Q. S.
   Quek, Martin Haenggi, "Analysis of the Age of Information in Age-Threshold Slotted ALOHA",
   arXiv:2306.09787 (v1), https://arxiv.org/abs/2306.09787. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Renewal.StrongLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Age Evolution, Renewal-Reward Cycle Analysis, and Conditional AoI in Age-Threshold Slotted ALOHA

Formalizes Section II (System Model), Section III-A (Conditional Average AoI), Section III-B
(Conditional Active Probability, Lemma 3), Appendix A (Proof of Lemma 1), and Appendix B (Proof of
Lemma 3) of Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi, *Analysis of the
Age of Information in Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`.

## Main declarations

- `ageEvolution`, `finiteHorizonAverageAoI`, `timeAverageAoI`, `diskSpatialAverageAoI`,
  `networkSpatialAverageAoI`, `networkAverageAoI`: age evolution `\Delta_0(t) = t - G_0(t)` (Eq. 1),
  time-average AoI `\bar{\Delta}_j` (Eq. 2), spatial disk average and stationary expectation
  `\bar{\Delta} = \mathbb{E}[\bar{\Delta}_0]` (Eqs. 3–4).
- `integral_attemptInterval_geometricMeasure`, `integral_sq_attemptInterval_geometricMeasure`:
  first and second moments `\mathbb{E}[I_n] = 1/\eta` and `\mathbb{E}[I_n^2] = (2 - \eta)/\eta^2`
  under `ProbabilityTheory.geometricMeasure` (Appendix A, Eqs. 39–40).
- `sum_range_add_one_eq_cycleAoIArea`, `card_activeSlots_range_eq_sub`,
  `activeSlots_fraction_eq_probAoIExceedsThreshold`: discrete-time single-cycle AoI trace
  identities (Section II-C/D & Fig. 1).
- `cycleDuration`, `cycleAoIArea`, `sum_Icc_eq_cycleAoIArea`, `renewalRewardRatio_cycleAoIArea`,
  `completedRenewalReward`, `inclusiveRenewalReward`, `ae_tendsto_completedRenewalReward_div`,
  `ae_tendsto_sandwiched_renewalReward_div`, `ae_tendsto_completedRenewalReward_cycleAoIArea`,
  `tsaCycleAge`, `sum_Icc_tsaCycleAge_eq_sum_cycleAoIArea`,
  `completedRenewalReward_le_sum_Icc_tsaCycleAge_le_inclusiveRenewalReward`: renewal cycle duration
  `J_k` (Eq. 34), triangular AoI area `L_k = J_k (J_k + 1) / 2` (Eq. 35), renewal-reward ratio
  (Eq. 36), almost-sure renewal-reward strong laws via
  `TauCeti.Probability.ae_tendsto_renewalCountNat_div`, and discrete-time slot age sandwiching.
- `conditionalCycleMean`, `conditionalCycleSecondMoment`, `integral_cycleDuration_geometricMeasure`,
  `integral_sq_cycleDuration_geometricMeasure`, `integrable_cycleDuration_of_indep`,
  `integral_cycleDuration_of_indep`, `integrable_sq_cycleDuration_of_indep`,
  `integral_sq_cycleDuration_of_indep`: conditional cycle moments `\mathbb{E}[J_k \mid \Phi]` and
  `\mathbb{E}[J_k^2 \mid \Phi]` (Appendix A, Eqs. 37–38).
- `conditionalAverageAoI`, `lemma1_conditionalAverageAoI`,
  `lemma1_conditionalAverageAoI_geometricMeasure`, `lemma1_conditionalAverageAoI_of_renewal`,
  `lemma1_timeAverageAoI_eq_conditionalAverageAoI`, `conditionalAverageAoI_eq_partial_fraction`,
  `fundamental_lower_bound_conditionalAverageAoI`, `fundamental_lower_bound_networkAverageAoI`:
  Lemma 1 conditional average AoI (Eq. 8), direct discrete-time `timeAverageAoI` equality (Eq. 2),
  partial-fraction expansion (Eq. 21), and fundamental lower bound `(A + 1) / 2` (Eq. 5).
- `probAoIExceedsThreshold`, `conditionalActiveProb`, `lemma3_conditionalActiveProb`,
  `ae_tendsto_active_fraction_eq_probAoIExceedsThreshold`,
  `ae_tendsto_active_attempts_eq_conditionalActiveProb`, `unconditionedActiveProb`,
  `exists_lemma1_renewal_witness`: Lemma 3 conditional active probability (Eq. 10, Appendix B
  Eqs. 41–42), unconditioned active probability (Eqs. 11, 16), and joint non-vacuity witness.

## Source correspondence

- `WiOpt.2023-v1.tex` (`arXiv:2306.09787v1`):
  - Section II-C/D, Eq. (1) & Fig. 1: `ageEvolution`,
    `ageEvolution_add_of_const`, `sum_range_add_one_eq_cycleAoIArea`,
    `card_activeSlots_range_eq_sub`, `activeSlots_fraction_eq_probAoIExceedsThreshold`,
    `tsaCycleAge`, `sum_Icc_tsaCycleAge_eq_sum_cycleAoIArea`.
  - Section II-E, Eqs. (2)–(5): `finiteHorizonAverageAoI`,
    `timeAverageAoI`, `diskSpatialAverageAoI`, `networkSpatialAverageAoI`, `networkAverageAoI`,
    `idealCycleAverage_Icc`, `fundamental_lower_bound_conditionalAverageAoI`,
    `fundamental_lower_bound_networkAverageAoI`.
  - Section III-A, Lemma 1 (`\label{lma:CndAveAoI}`, Eq. (8) `\label{equ:Cnd_Ave_AoI}`),
    Section III-C Eq. (21), & Appendix A (`\label{apx:CndAveAoI}`, Eqs. (34)–(40)
    `\label{equ:Intmd_CndAveAoI}`): `cycleDuration`, `cycleAoIArea`, `sum_Icc_eq_cycleAoIArea`,
    `renewalRewardRatio_cycleAoIArea`, `ae_tendsto_completedRenewalReward_cycleAoIArea`,
    `completedRenewalReward_le_sum_Icc_tsaCycleAge_le_inclusiveRenewalReward`,
    `integral_attemptInterval_geometricMeasure`, `integral_sq_attemptInterval_geometricMeasure`,
    `conditionalCycleMean`, `conditionalCycleSecondMoment`,
    `integral_cycleDuration_geometricMeasure`, `integral_sq_cycleDuration_geometricMeasure`,
    `integrable_cycleDuration_of_indep`, `integral_cycleDuration_of_indep`,
    `integrable_sq_cycleDuration_of_indep`, `integral_sq_cycleDuration_of_indep`,
    `conditionalAverageAoI`, `lemma1_conditionalAverageAoI`,
    `lemma1_conditionalAverageAoI_geometricMeasure`, `lemma1_conditionalAverageAoI_of_renewal`,
    `lemma1_timeAverageAoI_eq_conditionalAverageAoI`, `conditionalAverageAoI_eq_partial_fraction`.
  - Section III-B, Lemma 3 (`\label{lma:CndActProb}`, Eq. (10), Eq. (11)
    `\label{equ:AveActProb_Def}`, Eq. (16) `\label{equ:AveActProb}`) & Appendix B
    (`\label{apx:CndActProb}`, Eqs. (41)–(42)): `probAoIExceedsThreshold`, `conditionalActiveProb`,
    `lemma3_conditionalActiveProb`, `ae_tendsto_active_fraction_eq_probAoIExceedsThreshold`,
    `ae_tendsto_active_attempts_eq_conditionalActiveProb`, `unconditionedActiveProb`,
    `exists_lemma1_renewal_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Section II: Age Evolution Process and Network Performance Metrics (Eqs. 1–5) -/

/-- The age evolution process `\Delta_0(t) = t - G_0(t)` over the typical link, where `G_0(t)` is
the generation time of the latest packet delivered by time `t` (Eq. 1). -/
def ageEvolution (G₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t - G₀ t

theorem ageEvolution_def (G₀ : ℝ → ℝ) (t : ℝ) :
    ageEvolution G₀ t = t - G₀ t := by rfl

/-- In the absence of new packet deliveries (`G_0(t + s) = G_0(t)`), the Age of Information grows
linearly with elapsed time `s`. -/
theorem ageEvolution_add_of_const (G₀ : ℝ → ℝ) (t s : ℝ) (h : G₀ (t + s) = G₀ t) :
    ageEvolution G₀ (t + s) = ageEvolution G₀ t + s := by
  simp only [ageEvolution, h]
  ring

/-- When a packet generated at the beginning of slot `t - 1` is decoded at the end of the slot
(incurring a delay of one time slot), the age is reset to `1`. -/
@[simp]
theorem ageEvolution_reset_one (G₀ : ℝ → ℝ) (t : ℝ) (h : G₀ t = t - 1) :
    ageEvolution G₀ t = 1 := by
  simp only [ageEvolution, h]
  ring

/-- Finite-horizon time average `\frac{1}{T} \sum_{t=1}^T \Delta_j(t)` of a discrete-time age
process `\Delta_j : \mathbb{N} \to \mathbb{R}` over `T` time slots (Eq. 2). -/
def finiteHorizonAverageAoI (Δ : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, Δ t) / (T : ℝ)

theorem finiteHorizonAverageAoI_def (Δ : ℕ → ℝ) (T : ℕ) :
    finiteHorizonAverageAoI Δ T = (∑ t ∈ Finset.Icc 1 T, Δ t) / (T : ℝ) := by rfl

@[simp]
theorem finiteHorizonAverageAoI_zero (Δ : ℕ → ℝ) :
    finiteHorizonAverageAoI Δ 0 = 0 := by
  simp [finiteHorizonAverageAoI]

/-- The asymptotic time-average AoI `\bar{\Delta}_j = \limsup_{T \to \infty} \frac{1}{T}
\sum_{t=1}^T \Delta_j(t)` over link `j` (Eq. 2). -/
def timeAverageAoI (Δ : ℕ → ℝ) : ℝ :=
  Filter.limsup (finiteHorizonAverageAoI Δ) Filter.atTop

theorem timeAverageAoI_def (Δ : ℕ → ℝ) :
    timeAverageAoI Δ = Filter.limsup (finiteHorizonAverageAoI Δ) Filter.atTop := by rfl

/-- When the finite-horizon Cesàro averages converge to `L`, the `limsup` time-average AoI
equals `L`. -/
theorem timeAverageAoI_eq_of_tendsto {Δ : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (finiteHorizonAverageAoI Δ) atTop (𝓝 L)) :
    timeAverageAoI Δ = L :=
  h.limsup_eq

/-- Spatial average of link time-average AoIs `\bar{\Delta}_j` over transmitter locations
`X_j \in B(o, R)` normalized by the expected dipole count `\lambda \pi R^2` in the disk of radius
`R` in `\mathbb{R}^2` (Eq. 3). -/
def diskSpatialAverageAoI {ι : Type*} (J : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (Δbar : ι → ℝ) (lam R : ℝ) : ℝ :=
  (∑ j ∈ J, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
    (fun _ ↦ Δbar j) (X j)) / (lam * Real.pi * R ^ 2)

theorem diskSpatialAverageAoI_def {ι : Type*} (J : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (Δbar : ι → ℝ) (lam R : ℝ) :
    diskSpatialAverageAoI J X Δbar lam R =
      (∑ j ∈ J, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun _ ↦ Δbar j) (X j)) / (lam * Real.pi * R ^ 2) := by rfl

/-- Asymptotic spatial network average AoI as the observation disk radius `R \to \infty` (Eq. 3). -/
def networkSpatialAverageAoI {ι : Type*} (J : ℝ → Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (Δbar : ι → ℝ) (lam : ℝ) : ℝ :=
  Filter.limsup (fun R : ℝ ↦ diskSpatialAverageAoI (J R) X Δbar lam R) Filter.atTop

theorem networkSpatialAverageAoI_def {ι : Type*} (J : ℝ → Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) (Δbar : ι → ℝ) (lam : ℝ) :
    networkSpatialAverageAoI J X Δbar lam =
      Filter.limsup (fun R : ℝ ↦ diskSpatialAverageAoI (J R) X Δbar lam R) Filter.atTop := by rfl

/-- Expected time-average AoI `\bar{\Delta} = \mathbb{E}[\bar{\Delta}_0]` at the typical link
under the spatial law `P` (Eq. 4). -/
def networkAverageAoI {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Δbar₀ : Ω → ℝ) : ℝ :=
  ∫ ω, Δbar₀ ω ∂P

theorem networkAverageAoI_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Δbar₀ : Ω → ℝ) :
    networkAverageAoI P Δbar₀ = ∫ ω, Δbar₀ ω ∂P := by rfl

/-! ### 2. Appendix A: Inter-Attempt Geometric Moments and Renewal-Reward Cycle Analysis -/

/-- The waiting time `J_k = A + \sum_{n=1}^N I_n` at the destination between two consecutive
successful packet receptions, where `A` is the age threshold, `N` is the number of transmission
attempts, and `I_n` are the inter-attempt intervals (Appendix A, Eq. 34). -/
def cycleDuration (A : ℝ) (N : ℕ) (I : ℕ → ℝ) : ℝ :=
  A + ∑ n ∈ Finset.range N, I n

theorem cycleDuration_def (A : ℝ) (N : ℕ) (I : ℕ → ℝ) :
    cycleDuration A N I = A + ∑ n ∈ Finset.range N, I n := by rfl

@[simp]
theorem cycleDuration_zero (A : ℝ) (I : ℕ → ℝ) :
    cycleDuration A 0 I = A := by
  simp [cycleDuration]

/-- The area `L_k = \frac{1}{2} J_k (J_k + 1)` under the AoI evolution curve across a renewal
cycle of duration `J_k` (Appendix A, Eq. 35). -/
def cycleAoIArea (J : ℝ) : ℝ :=
  J * (J + 1) / 2

theorem cycleAoIArea_def (J : ℝ) :
    cycleAoIArea J = J * (J + 1) / 2 := by rfl

/-- Discrete triangular sum representation `L_k = \sum_{j=1}^{J_k} j = \frac{1}{2} J_k (J_k + 1)`
of the cycle AoI area (Appendix A, Eq. 35). -/
theorem sum_Icc_eq_cycleAoIArea (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, (j : ℝ)) = cycleAoIArea (J : ℝ) := by
  induction J with
  | zero => simp [cycleAoIArea]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]; simp only [cycleAoIArea]; push_cast
    ring

/-- Single-cycle discrete-time AoI trace area (Section II-C/D & Fig. 1): starting from reset age
`1` at slot `0` and incrementing `t ↦ t + 1` over slots `t ∈ Finset.range J` until resetting at
slot `J`, the sum of slot ages equals `cycleAoIArea J`. -/
theorem sum_range_add_one_eq_cycleAoIArea (J : ℕ) :
    (∑ t ∈ Finset.range J, ((t : ℝ) + 1)) = cycleAoIArea (J : ℝ) := by
  induction J with
  | zero => simp [cycleAoIArea]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; simp only [cycleAoIArea_def]; push_cast; ring

/-- Single-cycle active-stage slot count (Section II-C/D & Fig. 1): during a cycle of `J` slots
with age `t + 1` at slot `t ∈ Finset.range J`, whenever `A ≤ J` the number of active-stage slots
exceeding threshold `A` (`A < t + 1`) is `J - A`. -/
theorem card_activeSlots_range_eq_sub {A J : ℕ} (hA : A ≤ J) :
    ({t ∈ Finset.range J | A < t + 1}).card = J - A := by
  induction J with
  | zero => simp_all
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih (by omega)]; omega
    · have hA_eq : A = n + 1 := by omega
      subst hA_eq; rw [Nat.sub_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht; rw [Finset.mem_range] at ht; omega

/-- Ideal deterministic cycle average AoI: in the idle scenario where every packet is delivered
upon reaching age threshold `A`, a cycle through ages `1, \dots, A` has time-average AoI
`(A + 1) / 2` (Section II-E, Eq. 5). -/
theorem idealCycleAverage_Icc (A : ℕ) (hA : 0 < A) :
    (∑ j ∈ Finset.Icc 1 A, (j : ℝ)) / (A : ℝ) = ((A : ℝ) + 1) / 2 := by
  rw [sum_Icc_eq_cycleAoIArea, cycleAoIArea]; field_simp [Nat.cast_ne_zero.mpr hA.ne']

/-- Under the age-threshold slotted ALOHA (TSA) protocol, once the age exceeds threshold `A`,
the source generates an update in each time slot independently with probability `\eta`. Thus the
inter-attempt waiting time `I_n = K_n + 1` (where `K_n \sim \mathrm{geometricMeasure}(\eta)` counts
silent slots before an attempt) has mean `\mathbb{E}[I_n] = 1 / \eta` (Appendix A, Eq. 39). -/
theorem integral_attemptInterval_geometricMeasure {η : unitInterval} (hη : η ≠ 0) :
    (∫ k : ℕ, ((k : ℝ) + 1) ∂(geometricMeasure η)) = 1 / (η : ℝ) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hη)
  have hmeas : AEMeasurable (Nat.cast : ℕ → ℝ) (geometricMeasure η) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  have hmean : (∫ k : ℕ, (k : ℝ) ∂(geometricMeasure η)) = (1 - (η : ℝ)) / (η : ℝ) :=
    (integral_map hmeas aestronglyMeasurable_id).symm.trans (integral_id_map_cast_geometricMeasure)
  rw [integral_add integrable_cast_geometricMeasure (integrable_const 1), hmean, integral_const,
    probReal_univ, smul_eq_mul, mul_one]
  field_simp [hη_pos.ne']; ring

/-- The second moment of the inter-attempt waiting time `I_n = K_n + 1` under
`ProbabilityTheory.geometricMeasure η` is `\mathbb{E}[I_n^2] = (2 - \eta) / \eta^2`
(Appendix A, Eq. 40). -/
theorem integral_sq_attemptInterval_geometricMeasure {η : unitInterval} (hη : η ≠ 0) :
    (∫ k : ℕ, ((k : ℝ) + 1) ^ 2 ∂(geometricMeasure η)) = (2 - (η : ℝ)) / (η : ℝ) ^ 2 := by
  have hη_pos : (0 : ℝ) < (η : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hη)
  have hmeas : AEMeasurable (Nat.cast : ℕ → ℝ) (geometricMeasure η) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  have hmem : MemLp id 2 ((geometricMeasure η).map (Nat.cast : ℕ → ℝ)) := by
    refine memLp_of_mem_interior_integrableExpSet ?_ 2
    rw [integrableExpSet_id_map_cast_geometricMeasure hη,
      interior_eq_iff_isOpen.mpr (isOpen_lt (by fun_prop) continuous_const)]
    simpa using sub_lt_self 1 hη_pos
  have hint_sq : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (geometricMeasure η) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hmeas).mp hmem).integrable_sq
  have hint_cast : Integrable (Nat.cast : ℕ → ℝ) (geometricMeasure η) :=
    integrable_cast_geometricMeasure
  have hmean : (∫ k : ℕ, (k : ℝ) ∂(geometricMeasure η)) = (1 - (η : ℝ)) / (η : ℝ) :=
    (integral_map hmeas aestronglyMeasurable_id).symm.trans (integral_id_map_cast_geometricMeasure)
  have hsq : (∫ k : ℕ, (k : ℝ) ^ 2 ∂(geometricMeasure η)) =
      (1 - (η : ℝ)) / (η : ℝ) ^ 2 + ((1 - (η : ℝ)) / (η : ℝ)) ^ 2 := by
    have hv := variance_id_map_cast_geometricMeasure (p := η)
    rw [variance_eq_sub hmem, integral_map hmeas aestronglyMeasurable_id,
      integral_map hmeas (aestronglyMeasurable_id.pow 2)] at hv
    dsimp only [Pi.pow_apply, id] at hv; rw [hmean] at hv; linarith
  have hexpand : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) =
      fun k : ℕ ↦ ((k : ℝ) ^ 2 + 2 * (k : ℝ)) + 1 := by ext k; ring
  rw [hexpand,
    integral_add (f := fun k : ℕ ↦ (k : ℝ) ^ 2 + 2 * (k : ℝ)) (g := fun _ ↦ (1 : ℝ))
      (hint_sq.add (hint_cast.const_mul 2)) (integrable_const 1),
    integral_add (f := fun k : ℕ ↦ (k : ℝ) ^ 2) (g := fun k : ℕ ↦ 2 * (k : ℝ))
      hint_sq (hint_cast.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, hsq, hmean]
  field_simp [hη_pos.ne']; ring

private lemma integrable_sq_attemptInterval_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) (geometricMeasure p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have h1 := integral_sq_attemptInterval_geometricMeasure hp
  by_contra hnot; rw [integral_undef hnot] at h1
  have h2 : (0 : ℝ) < (2 - (p : ℝ)) / (p : ℝ) ^ 2 :=
    div_pos (by linarith [p.2.2]) (sq_pos_of_pos hp_pos)
  linarith

/-- The renewal-reward ratio identity `\frac{\mathbb{E}[L_k \mid \Phi]}{\mathbb{E}[J_k \mid \Phi]}
= \frac{1}{2} + \frac{\mathbb{E}[J_k^2 \mid \Phi]}{2 \mathbb{E}[J_k \mid \Phi]}` connecting the
expected cycle AoI area to the first two moments of the cycle length `J_k`
(Appendix A, Eq. 36). -/
theorem renewalRewardRatio_cycleAoIArea {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Ω → ℝ} (hJ : Integrable J P) (hJ2 : Integrable (fun ω ↦ J ω ^ 2) P)
    (hJ_ne : (∫ ω, J ω ∂P) ≠ 0) :
    (∫ ω, cycleAoIArea (J ω) ∂P) / (∫ ω, J ω ∂P) =
      1 / 2 + (∫ ω, J ω ^ 2 ∂P) / (2 * ∫ ω, J ω ∂P) := by
  have hL : (fun ω ↦ cycleAoIArea (J ω)) = fun ω ↦ (1 / 2 : ℝ) * (J ω ^ 2 + J ω) := by
    ext ω; simp only [cycleAoIArea]; ring
  rw [hL, integral_const_mul, integral_add hJ2 hJ]; field_simp [hJ_ne]; ring

/-- Cumulative renewal reward `\sum_{k=0}^{N(t)-1} R_k` accrued over all completed renewal cycles
up to time `t`, where `N(t) = TauCeti.Probability.renewalCountNat T t`. -/
def completedRenewalReward {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω

theorem completedRenewalReward_def {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    completedRenewalReward T R t ω = ∑ k ∈ Finset.range (renewalCountNat T t ω), R k ω := by rfl

/-- Cumulative renewal reward `\sum_{k=0}^{N(t)} R_k` including the ongoing renewal cycle at time
`t`, where `N(t) = TauCeti.Probability.renewalCountNat T t`. -/
def inclusiveRenewalReward {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω

theorem inclusiveRenewalReward_def {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    inclusiveRenewalReward T R t ω = ∑ k ∈ Finset.range (renewalCountNat T t ω + 1), R k ω := by
  rfl

private lemma ae_tendsto_renewalCountNat_div_and_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat T t ω : ℝ) / (t : ℝ)) atTop
        (𝓝 (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹) ∧
      Tendsto (fun t : ℝ≥0 ↦ renewalCountNat T t ω) atTop atTop := by
  have hT_nn : 0 ≤ᵐ[P] fun ω ↦ (T 0 ω : ℝ) := Eventually.of_forall fun ω ↦ (T 0 ω).coe_nonneg
  have hT_lint_ne_top : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P ≠ ⊤ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      ((hasFiniteIntegral_iff_ofReal hT_nn).mp hT_int.2).ne
  have hT_lint_ne_zero : ∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P ≠ 0 := by
    intro h0
    have hae : ∀ᵐ ω ∂P, T 0 ω = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' (hT_id 0).aemeasurable_fst.coe_nnreal_ennreal).mp h0]
        with ω hω using by simpa using hω
    have hnull : NullMeasurableSet {ω | T 0 ω = 0} P :=
      (hT_id 0).aemeasurable_fst.nullMeasurableSet_preimage (measurableSet_singleton 0)
    have hcompl : P {ω | T 0 ω = 0}ᶜ = 0 := ae_iff.mp hae
    have hadd := measure_add_measure_compl₀ hnull
    rw [hcompl, add_zero, measure_univ] at hadd
    exact absurd hadd hzero.ne
  have hT_mean : ∫ ω, (T 0 ω : ℝ) ∂P = (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P).toReal := by
    simpa only [ENNReal.ofReal_coe_nnreal] using integral_eq_lintegral_of_nonneg_ae hT_nn hT_int.1
  have hinv : (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹.toReal = (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ := by
    rw [ENNReal.toReal_inv, hT_mean]
  have hinv_pos : 0 < (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ :=
    inv_pos.mpr (hT_mean ▸ ENNReal.toReal_pos hT_lint_ne_zero hT_lint_ne_top)
  have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Real.toNNReal b, fun t ht ↦
      (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
  filter_upwards [ae_tendsto_renewalCountNat_div hT_indep hT_id] with ω hNω
  rw [hinv] at hNω
  refine ⟨hNω, tendsto_natCast_atTop_iff.mp ((hNω.pos_mul_atTop hinv_pos hcoe_atTop).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  exact div_mul_cancel₀ _ (by linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht])

/-- Almost-sure renewal-reward strong law derived from
`TauCeti.Probability.ae_tendsto_renewalCountNat_div` and `ProbabilityTheory.strong_law_ae_real`:
for pairwise independent, identically distributed cycle durations `T` with finite positive mean
and pairwise independent, identically distributed integrable cycle rewards `R`, the long-run
time-average `completedRenewalReward T R t ω / t` converges almost surely to
`\mathbb{E}[R_0] / \mathbb{E}[T_0]`. -/
theorem ae_tendsto_completedRenewalReward_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hR_indep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hR_id : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hR_int : Integrable (R 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  filter_upwards [ae_tendsto_renewalCountNat_div_and_atTop hT_indep hT_id hzero hT_int,
    strong_law_ae_real R hR_int hR_indep hR_id] with ω ⟨hNω, hN_atTop⟩ hRω
  have hprod : Tendsto (fun t : ℝ≥0 ↦
      (completedRenewalReward T R t ω / (renewalCountNat T t ω : ℝ)) *
        ((renewalCountNat T t ω : ℝ) / (t : ℝ)))
      atTop (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
    rw [div_eq_mul_inv]; exact (hRω.comp hN_atTop).mul hNω
  refine hprod.congr' ?_
  filter_upwards [hN_atTop.eventually (eventually_ge_atTop 1)] with t ht
  exact div_mul_div_cancel₀ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')

/-- Almost-sure renewal-reward strong law for sandwiched cumulative processes: if `W t ω` lies
between `completedRenewalReward T R t ω` and `inclusiveRenewalReward T R t ω` for all `t : ℝ≥0`
almost surely, then `W t ω / t` converges almost surely to `\mathbb{E}[R_0] / \mathbb{E}[T_0]`. -/
theorem ae_tendsto_sandwiched_renewalReward_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hR_indep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hR_id : ∀ n, IdentDistrib (R n) (R 0) P P)
    (hR_int : Integrable (R 0) P)
    {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward T R t ω ≤ W t ω ∧ W t ω ≤ inclusiveRenewalReward T R t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Real.toNNReal b, fun t ht ↦
      (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
  filter_upwards [ae_tendsto_completedRenewalReward_div hT_indep hT_id hzero hT_int hR_indep hR_id
      hR_int, ae_tendsto_renewalCountNat_div_and_atTop hT_indep hT_id hzero hT_int,
    strong_law_ae_real R hR_int hR_indep hR_id, hW] with ω hlow ⟨hNω, hN_atTop⟩ hRω hsand
  have hN1_atTop : Tendsto (fun t : ℝ≥0 ↦ renewalCountNat T t ω + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN_atTop
  have hrate1 : Tendsto (fun t : ℝ≥0 ↦ ((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)) atTop
      (𝓝 (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹) := by
    have hinv0 : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcoe_atTop
    simpa only [add_zero, Nat.cast_add, Nat.cast_one, add_div] using hNω.add hinv0
  have hhigh : Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
    have hprod : Tendsto (fun t : ℝ≥0 ↦
        (inclusiveRenewalReward T R t ω / ((renewalCountNat T t ω + 1 : ℕ) : ℝ)) *
          (((renewalCountNat T t ω + 1 : ℕ) : ℝ) / (t : ℝ)))
        atTop (𝓝 ((∫ ω, R 0 ω ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
      rw [div_eq_mul_inv]; exact (hRω.comp hN1_atTop).mul hrate1
    refine hprod.congr fun t ↦ div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun t ↦ div_le_div_of_nonneg_right (hsand t).1 t.coe_nonneg)
    (fun t ↦ div_le_div_of_nonneg_right (hsand t).2 t.coe_nonneg)

private lemma cycleAoIArea_reward_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hT2_int : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ 2) P) :
    (Pairwise fun i j ↦
      IndepFun (fun ω ↦ cycleAoIArea (T i ω : ℝ)) (fun ω ↦ cycleAoIArea (T j ω : ℝ)) P) ∧
    (∀ n, IdentDistrib (fun ω ↦ cycleAoIArea (T n ω : ℝ))
      (fun ω ↦ cycleAoIArea (T 0 ω : ℝ)) P P) ∧
    Integrable (fun ω ↦ cycleAoIArea (T 0 ω : ℝ)) P := by
  have hmeas : Measurable (fun x : ℝ≥0 ↦ cycleAoIArea (x : ℝ)) := by
    simp_rw [cycleAoIArea_def]; fun_prop
  refine ⟨fun _ _ hne ↦ (hT_indep hne).comp hmeas hmeas, fun n ↦ (hT_id n).comp hmeas, ?_⟩
  have hL : (fun ω ↦ cycleAoIArea (T 0 ω : ℝ)) =
      fun ω ↦ (1 / 2 : ℝ) * ((T 0 ω : ℝ) ^ 2 + (T 0 ω : ℝ)) := by
    ext ω; simp only [cycleAoIArea]; ring
  rw [hL]; exact (hT2_int.add hT_int).const_mul (1 / 2)

/-- Almost-sure renewal-reward convergence for the cumulative AoI area process via
`ae_tendsto_completedRenewalReward_div`: for pairwise independent, identically distributed cycle
durations `T : \mathbb{N} \to \Omega \to \mathbb{R}_{\ge 0}` with cycle rewards
`R_k(\omega) = \mathrm{cycleAoIArea}(T_k(\omega))`, the long-run time-average
`completedRenewalReward` converges almost surely to
`\frac{1}{2} + \frac{\mathbb{E}[T_0^2]}{2 \mathbb{E}[T_0]}` (Appendix A, Eq. 36). -/
theorem ae_tendsto_completedRenewalReward_cycleAoIArea {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hT2_int : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ 2) P)
    (hT_pos : (∫ ω, (T 0 ω : ℝ) ∂P) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ completedRenewalReward T (fun k ω ↦ cycleAoIArea (T k ω : ℝ)) t ω / (t : ℝ))
      atTop (𝓝 (1 / 2 + (∫ ω, (T 0 ω : ℝ) ^ 2 ∂P) / (2 * ∫ ω, (T 0 ω : ℝ) ∂P))) := by
  obtain ⟨hR_indep, hR_id, hR_int⟩ := cycleAoIArea_reward_props hT_indep hT_id hT_int hT2_int
  rw [← renewalRewardRatio_cycleAoIArea hT_int hT2_int hT_pos]
  exact ae_tendsto_completedRenewalReward_div hT_indep hT_id hzero hT_int hR_indep hR_id hR_int

/-- Discrete-time slot age `\Delta_0(t)` induced by positive integer renewal cycle durations
`J : \mathbb{N} \to \mathbb{N}`: during the `k`-th cycle (slots `S_k + 1, \dots, S_k + J_k` with
`S_k = \sum_{j < k} J_j`), the age increments linearly as `t - S_k \in \{1, \dots, J_k\}`
(Section II-C/D, Eq. 1 & Fig. 1). -/
def tsaCycleAge (J : ℕ → ℕ) (t : ℕ) : ℝ :=
  let k := ({i ∈ Finset.range t | ∑ j ∈ Finset.range (i + 1), J j < t}).card
  (t : ℝ) - ((∑ j ∈ Finset.range k, J j : ℕ) : ℝ)

theorem tsaCycleAge_def (J : ℕ → ℕ) (t : ℕ) :
    tsaCycleAge J t =
      (t : ℝ) - ((∑ j ∈ Finset.range
        ({i ∈ Finset.range t | ∑ j ∈ Finset.range (i + 1), J j < t}).card, J j : ℕ) : ℝ) := by
  rfl

private lemma le_sum_range_of_one_le {J : ℕ → ℕ} (hJ : ∀ i, 1 ≤ J i) (n : ℕ) :
    n ≤ ∑ j ∈ Finset.range n, J j :=
  (by simp : n = ∑ _j ∈ Finset.range n, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hJ i)

private lemma tsaCycleAge_cycle_slot {J : ℕ → ℕ} (hJ : ∀ i, 1 ≤ J i) (k r : ℕ) (hr : r < J k) :
    tsaCycleAge J ((∑ j ∈ Finset.range k, J j) + r + 1) = (r : ℝ) + 1 := by
  set S : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.range m, J j
  set t : ℕ := S k + r + 1
  have hS_mono : Monotone S := fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hfilt : {i ∈ Finset.range t | S (i + 1) < t} = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hi⟩; by_contra hki
      have h1 : S (k + 1) ≤ S (i + 1) := hS_mono (by omega)
      have h2 : S (k + 1) = S k + J k := Finset.sum_range_succ J k
      omega
    · intro hik
      have hk_le : k ≤ S k := le_sum_range_of_one_le hJ k
      have hSi : S (i + 1) ≤ S k := hS_mono (by omega)
      exact ⟨by omega, by omega⟩
  rw [tsaCycleAge_def, hfilt, Finset.card_range]
  change ((S k + r + 1 : ℕ) : ℝ) - ((S k : ℕ) : ℝ) = (r : ℝ) + 1
  push_cast; ring

private lemma tsaCycleAge_nonneg {J : ℕ → ℕ} (hJ : ∀ i, 1 ≤ J i) (t : ℕ) :
    0 ≤ tsaCycleAge J t := by
  by_cases ht : t = 0
  · subst ht; simp [tsaCycleAge_def]
  · set S : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.range m, J j
    have hex : ∃ m : ℕ, t ≤ S (m + 1) :=
      ⟨t, (le_sum_range_of_one_le hJ (t + 1)).trans' (by omega)⟩
    classical
    have hk_le : t ≤ S (Nat.find hex + 1) := Nat.find_spec hex
    have hk_lt : S (Nat.find hex) < t := by
      cases hk : Nat.find hex with
      | zero => simp [S]; omega
      | succ m => exact Nat.lt_of_not_ge (Nat.find_min hex (by omega))
    have hsucc : S (Nat.find hex + 1) = S (Nat.find hex) + J (Nat.find hex) :=
      Finset.sum_range_succ J (Nat.find hex)
    have hteq : S (Nat.find hex) + (t - S (Nat.find hex) - 1) + 1 = t := by omega
    rw [← hteq, tsaCycleAge_cycle_slot hJ (Nat.find hex) (t - S (Nat.find hex) - 1) (by omega)]
    positivity

/-- Cumulative discrete-time slot age over `n` complete cycles of integer durations `J` equals
the sum of the triangular cycle AoI areas `cycleAoIArea (J k)` (Eq. 2 & Appendix A, Eq. 35). -/
theorem sum_Icc_tsaCycleAge_eq_sum_cycleAoIArea {J : ℕ → ℕ} (hJ : ∀ i, 1 ≤ J i) (n : ℕ) :
    (∑ t ∈ Finset.Icc 1 (∑ j ∈ Finset.range n, J j), tsaCycleAge J t) =
      ∑ k ∈ Finset.range n, cycleAoIArea (J k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set S : ℕ := ∑ j ∈ Finset.range n, J j
    have hsplit : Finset.Icc 1 (S + J n) = Finset.Icc 1 S ∪ Finset.Icc (S + 1) (S + J n) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 S) (Finset.Icc (S + 1) (S + J n)) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [Finset.sum_range_succ J n, Finset.sum_range_succ, hsplit, Finset.sum_union hdisj, ih]
    congr 1; rw [← sum_range_add_one_eq_cycleAoIArea (J n)]; symm
    refine Finset.sum_nbij (fun r ↦ S + r + 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
    · intro r₁ _ r₂ _ h; dsimp only at h; omega
    · intro t ht; simp only [Finset.mem_coe, Finset.mem_Icc] at ht
      exact ⟨t - S - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    · intro r hr; simp only [Finset.mem_range] at hr
      exact (tsaCycleAge_cycle_slot hJ n r hr).symm

/-- For positive integer cycle durations `(T k ω : ℝ) = (J k : ℝ)` (`1 ≤ J k`), the cumulative
discrete-time AoI up to slot `⌊t⌋₊` is sandwiched between `completedRenewalReward` and
`inclusiveRenewalReward` of `cycleAoIArea`. -/
theorem completedRenewalReward_le_sum_Icc_tsaCycleAge_le_inclusiveRenewalReward
    {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω} {J : ℕ → ℕ}
    (hJ : ∀ k, 1 ≤ J k) (hT : ∀ k, (T k ω : ℝ) = (J k : ℝ)) (t : ℝ≥0) :
    completedRenewalReward T (fun k ω' ↦ cycleAoIArea (T k ω' : ℝ)) t ω ≤
        (∑ s ∈ Finset.Icc 1 ⌊(t : ℝ)⌋₊, tsaCycleAge J s) ∧
      (∑ s ∈ Finset.Icc 1 ⌊(t : ℝ)⌋₊, tsaCycleAge J s) ≤
        inclusiveRenewalReward T (fun k ω' ↦ cycleAoIArea (T k ω' : ℝ)) t ω := by
  have hT_nn : ∀ k, T k ω = (J k : ℝ≥0) := fun k ↦ NNReal.coe_injective (by simpa using hT k)
  have harr : ∀ n, arrival T n ω = ((∑ j ∈ Finset.range n, J j : ℕ) : ℝ≥0) := fun n ↦ by
    rw [arrival_def]; simp [hT_nn]
  have htend : Tendsto (fun n ↦ arrival T n ω) atTop atTop :=
    tendsto_arrival_atTop_of_frequently_le zero_lt_one
      (Frequently.of_forall fun k ↦ by rw [hT_nn k]; exact_mod_cast hJ k)
  set N : ℕ := renewalCountNat T t ω
  have hlow_nat : ∑ j ∈ Finset.range N, J j ≤ ⌊(t : ℝ)⌋₊ := by
    have hle : ((∑ j ∈ Finset.range N, J j : ℕ) : ℝ≥0) ≤ t := by
      rw [← harr N]; exact arrival_renewalCountNat_le htend t
    exact Nat.le_floor (by exact_mod_cast hle)
  have hhigh_nat : ⌊(t : ℝ)⌋₊ ≤ ∑ j ∈ Finset.range (N + 1), J j := by
    have hlt : t < ((∑ j ∈ Finset.range (N + 1), J j : ℕ) : ℝ≥0) := by
      rw [← harr (N + 1)]; exact lt_arrival_renewalCountNat_succ htend t
    exact ((Nat.floor_lt t.coe_nonneg).mpr (by exact_mod_cast hlt)).le
  rw [completedRenewalReward_def, inclusiveRenewalReward_def]
  have hrew : ∀ m, (∑ k ∈ Finset.range m, cycleAoIArea (T k ω : ℝ)) =
      ∑ s ∈ Finset.Icc 1 (∑ j ∈ Finset.range m, J j), tsaCycleAge J s := fun m ↦ by
    rw [sum_Icc_tsaCycleAge_eq_sum_cycleAoIArea hJ m]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hT k]
  rw [hrew N, hrew (N + 1)]
  exact ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hlow_nat)
      (fun s _ _ ↦ tsaCycleAge_nonneg hJ s),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hhigh_nat)
      (fun s _ _ ↦ tsaCycleAge_nonneg hJ s)⟩

/-- Conditional expected cycle duration `\mathbb{E}[J_k \mid \Phi] = A + \mathbb{E}[I_n] /
\mu_0^\Phi` as a function of threshold `A`, mean inter-attempt time `m_1 = \mathbb{E}[I_n]`, and
service rate `\mu = \mu_0^\Phi` (Appendix A, Eq. 37). -/
def conditionalCycleMean (A m₁ μ : ℝ) : ℝ :=
  A + m₁ / μ

theorem conditionalCycleMean_def (A m₁ μ : ℝ) :
    conditionalCycleMean A m₁ μ = A + m₁ / μ := by rfl

/-- Conditional second moment `\mathbb{E}[J_k^2 \mid \Phi] = A^2 + \frac{2 A \mathbb{E}[I_n] +
\mathbb{E}[I_n^2]}{\mu_0^\Phi} + \frac{2(1 - \mu_0^\Phi)(\mathbb{E}[I_n])^2}{(\mu_0^\Phi)^2}`
of the cycle duration (Appendix A, Eq. 38). -/
def conditionalCycleSecondMoment (A m₁ m₂ μ : ℝ) : ℝ :=
  A ^ 2 + (2 * A * m₁ + m₂) / μ + 2 * (1 - μ) * m₁ ^ 2 / μ ^ 2

theorem conditionalCycleSecondMoment_def (A m₁ m₂ μ : ℝ) :
    conditionalCycleSecondMoment A m₁ m₂ μ =
      A ^ 2 + (2 * A * m₁ + m₂) / μ + 2 * (1 - μ) * m₁ ^ 2 / μ ^ 2 := by rfl

/-- Evaluation of the geometric series in Eq. (37) over
`ProbabilityTheory.geometricMeasure μ`: averaging `A + (n + 1) \mathbb{E}[I_n]` against the
geometric attempt-count distribution `N = n + 1` (`n \sim \mathrm{geometricMeasure}(\mu_0^\Phi)`)
yields `A + \mathbb{E}[I_n] / \mu_0^\Phi`. -/
theorem integral_cycleDuration_geometricMeasure (A m₁ : ℝ) {μ : unitInterval} (hμ : μ ≠ 0) :
    (∫ n : ℕ, (A + ((n : ℝ) + 1) * m₁) ∂(geometricMeasure μ)) =
      conditionalCycleMean A m₁ (μ : ℝ) := by
  have hint1 : Integrable (fun n : ℕ ↦ (n : ℝ) + 1) (geometricMeasure μ) :=
    integrable_cast_geometricMeasure.add (integrable_const 1)
  rw [integral_add (integrable_const A) (hint1.mul_const m₁), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_mul_const, integral_attemptInterval_geometricMeasure hμ,
    conditionalCycleMean]
  ring

/-- Infinite-series form of Eq. (37):
`A + \sum_{n=0}^\infty \mathbb{E}[I_n] (n + 1) \mu (1 - \mu)^n = A + \mathbb{E}[I_n] / \mu`. -/
theorem tsum_cycleDuration_geometricSeries (A m₁ : ℝ) {μ : unitInterval} (hμ : μ ≠ 0) :
    A + (∑' n : ℕ, m₁ * ((n : ℝ) + 1) * (μ : ℝ) * (1 - (μ : ℝ)) ^ n) =
      conditionalCycleMean A m₁ (μ : ℝ) := by
  have hsum := integral_geometricMeasure hμ (fun n : ℕ ↦ ((n : ℝ) + 1) * m₁)
  simp only [smul_eq_mul] at hsum
  have hcongr : (fun n : ℕ ↦ m₁ * ((n : ℝ) + 1) * (μ : ℝ) * (1 - (μ : ℝ)) ^ n) =
      fun n : ℕ ↦ (1 - (μ : ℝ)) ^ n * (μ : ℝ) * (((n : ℝ) + 1) * m₁) := by
    ext n; ring
  rw [hcongr, ← hsum, integral_mul_const, integral_attemptInterval_geometricMeasure hμ,
    conditionalCycleMean]
  ring

/-- Evaluation of `\mathbb{E}[J_k^2 \mid \Phi]` (Appendix A, Eq. 38) over
`ProbabilityTheory.geometricMeasure μ`: conditional on `N = n + 1` attempts, i.i.d. inter-attempt
intervals with first moment `m_1 = \mathbb{E}[I_n]` and second moment `m_2 = \mathbb{E}[I_n^2]`
have `\mathbb{E}[(\sum_{i=1}^{n+1} I_i)^2] = (n + 1) m_2 + (n + 1) n m_1^2`, and integrating
against `geometricMeasure μ` yields `conditionalCycleSecondMoment A m₁ m₂ μ`. -/
theorem integral_sq_cycleDuration_geometricMeasure (A m₁ m₂ : ℝ) {μ : unitInterval}
    (hμ : μ ≠ 0) :
    (∫ n : ℕ, (A ^ 2 + 2 * A * (((n : ℝ) + 1) * m₁) +
      (((n : ℝ) + 1) * m₂ + ((n : ℝ) + 1) * (n : ℝ) * m₁ ^ 2)) ∂(geometricMeasure μ)) =
      conditionalCycleSecondMoment A m₁ m₂ (μ : ℝ) := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hμ)
  have hint_n1 : Integrable (fun n : ℕ ↦ (n : ℝ) + 1) (geometricMeasure μ) :=
    integrable_cast_geometricMeasure.add (integrable_const 1)
  have hint_sq : Integrable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) (geometricMeasure μ) :=
    integrable_sq_attemptInterval_geometricMeasure hμ
  have h_nn1_eq : (fun n : ℕ ↦ ((n : ℝ) + 1) * (n : ℝ)) =
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) := by ext n; ring
  have hint_nn1 : Integrable (fun n : ℕ ↦ ((n : ℝ) + 1) * (n : ℝ)) (geometricMeasure μ) :=
    h_nn1_eq ▸ hint_sq.sub hint_n1
  have hint_left : Integrable
      (fun n : ℕ ↦ A ^ 2 + 2 * A * (((n : ℝ) + 1) * m₁)) (geometricMeasure μ) :=
    (integrable_const (A ^ 2)).add ((hint_n1.mul_const m₁).const_mul (2 * A))
  have hint_right : Integrable
      (fun n : ℕ ↦ ((n : ℝ) + 1) * m₂ + ((n : ℝ) + 1) * (n : ℝ) * m₁ ^ 2) (geometricMeasure μ) :=
    (hint_n1.mul_const m₂).add (hint_nn1.mul_const (m₁ ^ 2))
  rw [integral_add hint_left hint_right,
    integral_add (integrable_const (A ^ 2)) ((hint_n1.mul_const m₁).const_mul (2 * A)),
    integral_add (hint_n1.mul_const m₂) (hint_nn1.mul_const (m₁ ^ 2)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_mul_const, integral_mul_const, integral_mul_const,
    h_nn1_eq, integral_sub hint_sq hint_n1, integral_attemptInterval_geometricMeasure hμ,
    integral_sq_attemptInterval_geometricMeasure hμ, conditionalCycleSecondMoment]
  field_simp [hμ_pos.ne']; ring

private lemma setIntegral_preimage_singleton_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : unitInterval} (hμ : μ ≠ 0)
    {N' : Ω → ℕ} (hN'_law : HasLaw N' (geometricMeasure μ) P)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g P) (hind : IndepFun N' g P) (n : ℕ) :
    ∫ ω in N' ⁻¹' {n}, g ω ∂P = ((1 - (μ : ℝ)) ^ n * (μ : ℝ)) * ∫ ω, g ω ∂P := by
  have hEn : NullMeasurableSet (N' ⁻¹' {n}) P :=
    hN'_law.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton n)
  let φ : ℕ → ℝ := ({n} : Set ℕ).indicator (1 : ℕ → ℝ)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have h_eq : (N' ⁻¹' {n}).indicator g = fun ω ↦ (φ ∘ N') ω * g ω := by
    ext ω; by_cases h : N' ω = n <;> simp [φ, h]
  have hind' : IndepFun (φ ∘ N') g P := hind.comp hφ_meas measurable_id
  rw [← integral_indicator₀ hEn, h_eq,
    hind'.integral_fun_mul_eq_mul_integral
      (hφ_meas.comp_aemeasurable hN'_law.aemeasurable).aestronglyMeasurable hg_meas,
    hN'_law.integral_comp hφ_meas.aestronglyMeasurable]
  dsimp only [φ]
  rw [integral_indicator_one (measurableSet_singleton n), geometricMeasure_real_singleton hμ n]

private lemma integral_sq_sum_range_of_pairwise_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : ℕ → Ω → ℝ} (hI_meas : ∀ k, Measurable (I k))
    (hI_indep : Pairwise fun i j ↦ IndepFun (I i) (I j) P)
    (hI_id : ∀ k, IdentDistrib (I k) (I 0) P P)
    (hI_memLp : MemLp (I 0) 2 P) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range (n + 1), I k ω) ^ 2 ∂P =
      ((n : ℝ) + 1) * (∫ ω, I 0 ω ^ 2 ∂P) +
        ((n : ℝ) + 1) * (n : ℝ) * (∫ ω, I 0 ω ∂P) ^ 2 := by
  have hmul_int : ∀ i j, Integrable (fun ω ↦ I i ω * I j ω) P := fun i j ↦
    ((hI_id i).memLp_iff.mpr hI_memLp).integrable_mul ((hI_id j).memLp_iff.mpr hI_memLp)
  have hexpand : (fun ω ↦ (∑ k ∈ Finset.range (n + 1), I k ω) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), I i ω * I j ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmul_int i j]
  have hinner : ∀ i ∈ Finset.range (n + 1),
      ∫ ω, ∑ j ∈ Finset.range (n + 1), I i ω * I j ω ∂P =
        (∫ ω, I 0 ω ^ 2 ∂P) + (n : ℝ) * (∫ ω, I 0 ω ∂P) ^ 2 := fun i hi ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hmul_int i j, ← Finset.add_sum_erase _ _ hi]
    have hdiag : ∫ ω, I i ω * I i ω ∂P = ∫ ω, I 0 ω ^ 2 ∂P := by
      rw [show (fun ω ↦ I i ω * I i ω) = fun ω ↦ I i ω ^ 2 by ext ω; rw [sq]]
      exact ((hI_id i).comp (measurable_id.pow_const 2)).integral_eq
    have hterm : ∀ j ∈ (Finset.range (n + 1)).erase i,
        ∫ ω, I i ω * I j ω ∂P = (∫ ω, I 0 ω ∂P) ^ 2 := fun j hj ↦ by
      rw [(hI_indep (Finset.ne_of_mem_erase hj).symm).integral_fun_mul_eq_mul_integral
          (hI_meas i).aestronglyMeasurable (hI_meas j).aestronglyMeasurable,
        (hI_id i).integral_eq, (hI_id j).integral_eq, sq]
    rw [hdiag, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hi,
      Finset.card_range, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- Integrability of the random renewal cycle duration `J = A + \sum_{k=0}^{N'} I_k` when `N'` has
geometric law `geometricMeasure μ` (`μ ≠ 0`) and is independent of identically distributed
integrable inter-attempt intervals `I` (Appendix A, Eq. 37). -/
theorem integrable_cycleDuration_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ℝ) {μ : unitInterval} (hμ : μ ≠ 0)
    {N' : Ω → ℕ} (hN'_law : HasLaw N' (geometricMeasure μ) P)
    {I : ℕ → Ω → ℝ} (hI_meas : ∀ k, Measurable (I k))
    (hI_id : ∀ k, IdentDistrib (I k) (I 0) P P)
    (hI_int : Integrable (I 0) P)
    (hN'_indep : IndepFun N' (fun ω k ↦ I k ω) P) :
    Integrable (fun ω ↦ cycleDuration A (N' ω + 1) (fun k ↦ I k ω)) P := by
  let J : Ω → ℝ := fun ω ↦ cycleDuration A (N' ω + 1) (fun k ↦ I k ω)
  let Jn : ℕ → Ω → ℝ := fun n ω ↦ cycleDuration A (n + 1) (fun k ↦ I k ω)
  have hI_int_all : ∀ k, Integrable (I k) P := fun k ↦ (hI_id k).integrable_iff.mpr hI_int
  have hJn_int : ∀ n, Integrable (Jn n) P := fun n ↦
    (integrable_const A).add (integrable_finsetSum _ fun k _ ↦ hI_int_all k)
  have hJn_meas : ∀ n, Measurable (Jn n) := fun n ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ hI_meas k)
  have hEn : ∀ n, NullMeasurableSet (N' ⁻¹' {n}) P := fun n ↦
    hN'_law.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton n)
  have hEq : ∀ n, J =ᵐ[P.restrict (N' ⁻¹' {n})] Jn n := fun n ↦ by
    filter_upwards [ae_restrict_mem₀ (hEn n)] with ω hω
    simp only [J, Jn, mem_preimage, mem_singleton_iff] at hω ⊢; rw [hω]
  have hψ : ∀ n, Measurable (fun f : ℕ → ℝ ↦ cycleDuration A (n + 1) f) := fun n ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
  have hBound : Summable (fun n : ℕ ↦
      ((1 - (μ : ℝ)) ^ n * (μ : ℝ)) * (|A| + ((n : ℝ) + 1) * ∫ ω, ‖I 0 ω‖ ∂P)) := by
    have hdom : Integrable (fun n : ℕ ↦ |A| + ((n : ℝ) + 1) * ∫ ω, ‖I 0 ω‖ ∂P)
        (geometricMeasure μ) :=
      (integrable_const |A|).add
        ((integrable_cast_geometricMeasure.add (integrable_const 1)).mul_const _)
    refine ((integrable_geometricMeasure_iff hμ).mp hdom).congr fun n ↦ ?_
    have h1 : 0 ≤ ∫ ω, ‖I 0 ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg (by positivity)]
  have hSummable : Summable (fun n : ℕ ↦ ∫ ω in N' ⁻¹' {n}, ‖J ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hBound
    have hnorm_eq : ∫ ω in N' ⁻¹' {n}, ‖J ω‖ ∂P = ∫ ω in N' ⁻¹' {n}, ‖Jn n ω‖ ∂P :=
      integral_congr_ae (by filter_upwards [hEq n] with ω hω using by rw [hω])
    rw [hnorm_eq, setIntegral_preimage_singleton_of_indepFun hμ hN'_law
      (hJn_meas n).norm.aestronglyMeasurable (hN'_indep.comp measurable_id (hψ n).norm) n]
    refine mul_le_mul_of_nonneg_left ?_ (geometricMeasure_nonneg μ n)
    have hdom_int : Integrable (fun ω ↦ |A| + ∑ k ∈ Finset.range (n + 1), ‖I k ω‖) P :=
      (integrable_const |A|).add (integrable_finsetSum _ fun k _ ↦ (hI_int_all k).norm)
    calc ∫ ω, ‖Jn n ω‖ ∂P
        ≤ ∫ ω, (|A| + ∑ k ∈ Finset.range (n + 1), ‖I k ω‖) ∂P :=
          integral_mono (hJn_int n).norm hdom_int fun ω ↦ (norm_add_le _ _).trans
            (by rw [Real.norm_eq_abs]; gcongr; exact norm_sum_le _ _)
      _ = |A| + ∑ k ∈ Finset.range (n + 1), ∫ ω, ‖I k ω‖ ∂P := by
          rw [integral_add (integrable_const _)
            (integrable_finsetSum _ fun k _ ↦ (hI_int_all k).norm),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_finsetSum _ fun k _ ↦ (hI_int_all k).norm]
      _ = |A| + ((n : ℝ) + 1) * ∫ ω, ‖I 0 ω‖ ∂P := by
          have hcongr : ∀ k ∈ Finset.range (n + 1), ∫ ω, ‖I k ω‖ ∂P = ∫ ω, ‖I 0 ω‖ ∂P :=
            fun k _ ↦ ((hI_id k).comp measurable_norm).integral_eq
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
  have huniv : (⋃ n : ℕ, N' ⁻¹' {n}) = Set.univ := by ext ω; simp
  exact integrableOn_univ.mp (huniv ▸ integrableOn_iUnion_of_summable_integral_norm
    (fun n ↦ (integrableOn_congr_fun_ae (hEq n)).mpr (hJn_int n).integrableOn) hSummable)

/-- Probabilistic Wald first-moment identity for the conditional cycle duration `J_k = A +
\sum_{n=1}^N I_n`: when `N = N' + 1` with `N' \sim \mathrm{geometricMeasure}(\mu)` (`μ ≠ 0`) is
independent of identically distributed integrable inter-attempt times `I`, we have
`\mathbb{E}[J_k \mid \Phi] = A + \mathbb{E}[I_0] / \mu` (Appendix A, Eq. 37). -/
theorem integral_cycleDuration_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ℝ) {μ : unitInterval} (hμ : μ ≠ 0)
    {N' : Ω → ℕ} (hN'_law : HasLaw N' (geometricMeasure μ) P)
    {I : ℕ → Ω → ℝ} (hI_meas : ∀ k, Measurable (I k))
    (hI_id : ∀ k, IdentDistrib (I k) (I 0) P P)
    (hI_int : Integrable (I 0) P)
    (hN'_indep : IndepFun N' (fun ω k ↦ I k ω) P) :
    ∫ ω, cycleDuration A (N' ω + 1) (fun k ↦ I k ω) ∂P =
      conditionalCycleMean A (∫ ω, I 0 ω ∂P) (μ : ℝ) := by
  let J : Ω → ℝ := fun ω ↦ cycleDuration A (N' ω + 1) (fun k ↦ I k ω)
  let Jn : ℕ → Ω → ℝ := fun n ω ↦ cycleDuration A (n + 1) (fun k ↦ I k ω)
  have hI_int_all : ∀ k, Integrable (I k) P := fun k ↦ (hI_id k).integrable_iff.mpr hI_int
  have hEn : ∀ n, NullMeasurableSet (N' ⁻¹' {n}) P := fun n ↦
    hN'_law.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton n)
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) fun n : ℕ ↦ N' ⁻¹' {n}) :=
    fun _ _ hij ↦ (Disjoint.preimage N' (Set.disjoint_singleton.mpr hij)).aedisjoint
  have huniv : (⋃ n : ℕ, N' ⁻¹' {n}) = Set.univ := by ext ω; simp
  have hJ_int : Integrable J P :=
    integrable_cycleDuration_of_indep A hμ hN'_law hI_meas hI_id hI_int hN'_indep
  have hJn_meas : ∀ n, Measurable (Jn n) := fun n ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ hI_meas k)
  have hψ : ∀ n, Measurable (fun f : ℕ → ℝ ↦ cycleDuration A (n + 1) f) := fun n ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
  change ∫ ω, J ω ∂P = _
  rw [← setIntegral_univ, ← huniv,
    integral_iUnion_ae hEn hdisj (by rw [huniv]; exact hJ_int.integrableOn)]
  have hterm : ∀ n : ℕ, ∫ ω in N' ⁻¹' {n}, J ω ∂P =
      ((1 - (μ : ℝ)) ^ n * (μ : ℝ)) * (A + ((n : ℝ) + 1) * ∫ ω, I 0 ω ∂P) := fun n ↦ by
    have hcongr : ∫ ω in N' ⁻¹' {n}, J ω ∂P = ∫ ω in N' ⁻¹' {n}, Jn n ω ∂P :=
      setIntegral_congr_ae₀ (hEn n) (Eventually.of_forall fun ω hω ↦ by
        simp only [J, Jn, mem_preimage, mem_singleton_iff] at hω ⊢; rw [hω])
    rw [hcongr, setIntegral_preimage_singleton_of_indepFun hμ hN'_law
      (hJn_meas n).aestronglyMeasurable (hN'_indep.comp measurable_id (hψ n)) n]
    congr 1
    simp only [Jn, cycleDuration]
    rw [integral_add (integrable_const A) (integrable_finsetSum _ fun k _ ↦ hI_int_all k),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ fun k _ ↦ hI_int_all k,
      Finset.sum_congr rfl fun k _ ↦ (hI_id k).integral_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  simp_rw [hterm]
  rw [← integral_cycleDuration_geometricMeasure A (∫ ω, I 0 ω ∂P) hμ, integral_geometricMeasure hμ]
  simp only [smul_eq_mul]

private lemma integral_sq_cycleDuration_fixed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (A : ℝ)
    {I : ℕ → Ω → ℝ} (hI_meas : ∀ k, Measurable (I k))
    (hI_indep : Pairwise fun i j ↦ IndepFun (I i) (I j) P)
    (hI_id : ∀ k, IdentDistrib (I k) (I 0) P P) (hI_memLp : MemLp (I 0) 2 P) (n : ℕ) :
    ∫ ω, (cycleDuration A (n + 1) (fun k ↦ I k ω)) ^ 2 ∂P =
      A ^ 2 + 2 * A * (((n : ℝ) + 1) * ∫ ω, I 0 ω ∂P) +
        (((n : ℝ) + 1) * (∫ ω, I 0 ω ^ 2 ∂P) + ((n : ℝ) + 1) * (n : ℝ) * (∫ ω, I 0 ω ∂P) ^ 2) := by
  have hMem : ∀ k, MemLp (I k) 2 P := fun k ↦ (hI_id k).memLp_iff.mpr hI_memLp
  have hI_int_all : ∀ k, Integrable (I k) P := fun k ↦ (hMem k).integrable one_le_two
  have hS_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (n + 1), I k ω) P :=
    integrable_finsetSum _ fun k _ ↦ hI_int_all k
  have hS2_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range (n + 1), I k ω) ^ 2) P :=
    (memLp_finsetSum _ fun k _ ↦ hMem k).integrable_sq
  have hlin_int : Integrable (fun ω ↦ A ^ 2 + 2 * A * ∑ k ∈ Finset.range (n + 1), I k ω) P :=
    (integrable_const _).add (hS_int.const_mul _)
  have hexp : (fun ω ↦ (cycleDuration A (n + 1) (fun k ↦ I k ω)) ^ 2) = fun ω ↦
      (A ^ 2 + 2 * A * ∑ k ∈ Finset.range (n + 1), I k ω) +
        (∑ k ∈ Finset.range (n + 1), I k ω) ^ 2 := by
    ext ω; simp only [cycleDuration]; ring
  rw [hexp, integral_add hlin_int hS2_int,
    integral_add (integrable_const _) (hS_int.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_finsetSum _ fun k _ ↦ hI_int_all k,
    Finset.sum_congr rfl fun k _ ↦ (hI_id k).integral_eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    integral_sq_sum_range_of_pairwise_indep hI_meas hI_indep hI_id hI_memLp n]
  push_cast; ring

/-- Square-integrability of the random renewal cycle duration `J = A + \sum_{k=0}^{N'} I_k` when
`N' \sim \mathrm{geometricMeasure}(\mu)` (`μ ≠ 0`) is independent of pairwise independent,
identically distributed `L^2` inter-attempt intervals `I` (Appendix A, Eq. 38). -/
theorem integrable_sq_cycleDuration_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ℝ) {μ : unitInterval} (hμ : μ ≠ 0)
    {N' : Ω → ℕ} (hN'_law : HasLaw N' (geometricMeasure μ) P)
    {I : ℕ → Ω → ℝ} (hI_meas : ∀ k, Measurable (I k))
    (hI_indep : Pairwise fun i j ↦ IndepFun (I i) (I j) P)
    (hI_id : ∀ k, IdentDistrib (I k) (I 0) P P)
    (hI_memLp : MemLp (I 0) 2 P)
    (hN'_indep : IndepFun N' (fun ω k ↦ I k ω) P) :
    Integrable (fun ω ↦ (cycleDuration A (N' ω + 1) (fun k ↦ I k ω)) ^ 2) P := by
  let J2 : Ω → ℝ := fun ω ↦ (cycleDuration A (N' ω + 1) (fun k ↦ I k ω)) ^ 2
  let Jn : ℕ → Ω → ℝ := fun n ω ↦ cycleDuration A (n + 1) (fun k ↦ I k ω)
  have hMem : ∀ k, MemLp (I k) 2 P := fun k ↦ (hI_id k).memLp_iff.mpr hI_memLp
  have hJn2_int : ∀ n, Integrable (fun ω ↦ Jn n ω ^ 2) P := fun n ↦
    ((memLp_const A).add (memLp_finsetSum _ fun k _ ↦ hMem k)).integrable_sq
  have hJn_meas : ∀ n, Measurable (Jn n) := fun n ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ hI_meas k)
  have hψ : ∀ n, Measurable (fun f : ℕ → ℝ ↦ (cycleDuration A (n + 1) f) ^ 2) := fun n ↦
    (measurable_const.add (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)).pow_const 2
  have hEn : ∀ n, NullMeasurableSet (N' ⁻¹' {n}) P := fun n ↦
    hN'_law.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton n)
  have hEq : ∀ n, J2 =ᵐ[P.restrict (N' ⁻¹' {n})] (fun ω ↦ Jn n ω ^ 2) := fun n ↦ by
    filter_upwards [ae_restrict_mem₀ (hEn n)] with ω hω
    simp only [J2, Jn, mem_preimage, mem_singleton_iff] at hω ⊢; rw [hω]
  let m₁ := ∫ ω, I 0 ω ∂P
  let m₂ := ∫ ω, I 0 ω ^ 2 ∂P
  let g : ℕ → ℝ := fun n ↦ A ^ 2 + 2 * A * (((n : ℝ) + 1) * m₁) +
    (((n : ℝ) + 1) * m₂ + ((n : ℝ) + 1) * (n : ℝ) * m₁ ^ 2)
  have hJn2_val : ∀ n, ∫ ω, Jn n ω ^ 2 ∂P = g n :=
    integral_sq_cycleDuration_fixed A hI_meas hI_indep hI_id hI_memLp
  have hg_int : Integrable g (geometricMeasure μ) := by
    have hint_n1 : Integrable (fun n : ℕ ↦ (n : ℝ) + 1) (geometricMeasure μ) :=
      integrable_cast_geometricMeasure.add (integrable_const 1)
    have h_nn1 : Integrable (fun n : ℕ ↦ ((n : ℝ) + 1) * (n : ℝ)) (geometricMeasure μ) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) * (n : ℝ)) =
          fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) := by ext n; ring
      rw [heq]; exact (integrable_sq_attemptInterval_geometricMeasure hμ).sub hint_n1
    exact ((integrable_const (A ^ 2)).add ((hint_n1.mul_const m₁).const_mul (2 * A))).add
      ((hint_n1.mul_const m₂).add (h_nn1.mul_const (m₁ ^ 2)))
  have hSummable : Summable (fun n : ℕ ↦ ∫ ω in N' ⁻¹' {n}, ‖J2 ω‖ ∂P) := by
    refine ((integrable_geometricMeasure_iff hμ).mp hg_int).congr fun n ↦ ?_
    have hgnn : 0 ≤ g n := hJn2_val n ▸ integral_nonneg fun _ ↦ sq_nonneg _
    have hnorm_eq : ∫ ω in N' ⁻¹' {n}, ‖J2 ω‖ ∂P = ∫ ω in N' ⁻¹' {n}, Jn n ω ^ 2 ∂P :=
      integral_congr_ae ((hEq n).mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [hω, Real.norm_of_nonneg (sq_nonneg _)])
    rw [hnorm_eq, setIntegral_preimage_singleton_of_indepFun hμ hN'_law
      ((hJn_meas n).pow_const 2).aestronglyMeasurable (hN'_indep.comp measurable_id (hψ n)) n,
      hJn2_val n, Real.norm_of_nonneg hgnn]
  have huniv : (⋃ n : ℕ, N' ⁻¹' {n}) = Set.univ := by ext ω; simp
  exact integrableOn_univ.mp (huniv ▸ integrableOn_iUnion_of_summable_integral_norm
    (fun n ↦ (integrableOn_congr_fun_ae (hEq n)).mpr (hJn2_int n).integrableOn) hSummable)

/-- Probabilistic Wald second-moment identity for the conditional cycle duration `J_k = A +
\sum_{n=1}^N I_n`: when `N = N' + 1` with `N' \sim \mathrm{geometricMeasure}(\mu)` (`μ ≠ 0`) is
independent of pairwise independent, identically distributed `L^2` inter-attempt times `I`, we have
`\mathbb{E}[J_k^2 \mid \Phi] = A^2 + \frac{2 A \mathbb{E}[I_0] + \mathbb{E}[I_0^2]}{\mu} +
\frac{2 (1 - \mu) (\mathbb{E}[I_0])^2}{\mu^2}` (Appendix A, Eq. 38). -/
theorem integral_sq_cycleDuration_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ℝ) {μ : unitInterval} (hμ : μ ≠ 0)
    {N' : Ω → ℕ} (hN'_law : HasLaw N' (geometricMeasure μ) P)
    {I : ℕ → Ω → ℝ} (hI_meas : ∀ k, Measurable (I k))
    (hI_indep : Pairwise fun i j ↦ IndepFun (I i) (I j) P)
    (hI_id : ∀ k, IdentDistrib (I k) (I 0) P P)
    (hI_memLp : MemLp (I 0) 2 P)
    (hN'_indep : IndepFun N' (fun ω k ↦ I k ω) P) :
    ∫ ω, (cycleDuration A (N' ω + 1) (fun k ↦ I k ω)) ^ 2 ∂P =
      conditionalCycleSecondMoment A (∫ ω, I 0 ω ∂P) (∫ ω, I 0 ω ^ 2 ∂P) (μ : ℝ) := by
  let J2 : Ω → ℝ := fun ω ↦ (cycleDuration A (N' ω + 1) (fun k ↦ I k ω)) ^ 2
  let Jn : ℕ → Ω → ℝ := fun n ω ↦ cycleDuration A (n + 1) (fun k ↦ I k ω)
  have hEn : ∀ n, NullMeasurableSet (N' ⁻¹' {n}) P := fun n ↦
    hN'_law.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton n)
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) fun n : ℕ ↦ N' ⁻¹' {n}) :=
    fun _ _ hij ↦ (Disjoint.preimage N' (Set.disjoint_singleton.mpr hij)).aedisjoint
  have huniv : (⋃ n : ℕ, N' ⁻¹' {n}) = Set.univ := by ext ω; simp
  have hJ2_int : Integrable J2 P :=
    integrable_sq_cycleDuration_of_indep A hμ hN'_law hI_meas hI_indep hI_id hI_memLp hN'_indep
  have hJn_meas : ∀ n, Measurable (Jn n) := fun n ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ hI_meas k)
  have hψ : ∀ n, Measurable (fun f : ℕ → ℝ ↦ (cycleDuration A (n + 1) f) ^ 2) := fun n ↦
    (measurable_const.add (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)).pow_const 2
  change ∫ ω, J2 ω ∂P = _
  rw [← setIntegral_univ, ← huniv,
    integral_iUnion_ae hEn hdisj (by rw [huniv]; exact hJ2_int.integrableOn)]
  have hterm : ∀ n : ℕ, ∫ ω in N' ⁻¹' {n}, J2 ω ∂P =
      ((1 - (μ : ℝ)) ^ n * (μ : ℝ)) *
        (A ^ 2 + 2 * A * (((n : ℝ) + 1) * ∫ ω, I 0 ω ∂P) +
          (((n : ℝ) + 1) * (∫ ω, I 0 ω ^ 2 ∂P) +
            ((n : ℝ) + 1) * (n : ℝ) * (∫ ω, I 0 ω ∂P) ^ 2)) := fun n ↦ by
    have hcongr : ∫ ω in N' ⁻¹' {n}, J2 ω ∂P = ∫ ω in N' ⁻¹' {n}, Jn n ω ^ 2 ∂P :=
      setIntegral_congr_ae₀ (hEn n) (Eventually.of_forall fun ω hω ↦ by
        simp only [J2, Jn, mem_preimage, mem_singleton_iff] at hω ⊢; rw [hω])
    rw [hcongr, setIntegral_preimage_singleton_of_indepFun hμ hN'_law
      ((hJn_meas n).pow_const 2).aestronglyMeasurable (hN'_indep.comp measurable_id (hψ n)) n,
      integral_sq_cycleDuration_fixed A hI_meas hI_indep hI_id hI_memLp n]
  simp_rw [hterm]
  rw [← integral_sq_cycleDuration_geometricMeasure A (∫ ω, I 0 ω ∂P) (∫ ω, I 0 ω ^ 2 ∂P) hμ,
    integral_geometricMeasure hμ]
  simp only [smul_eq_mul]

/-! ### 3. Section III-A & Appendix A: Lemma 1 (Conditional Average AoI, Eq. 8) -/

/-- The conditional time-average AoI over the typical link given the point process `\Phi`:
`\bar{\Delta}_0 = \frac{A + 1}{2} + \frac{\frac{A - 1}{2} + \frac{1}{\eta \mu_0^\Phi}}{1 + A \eta
\mu_0^\Phi}` (Lemma 1, Eq. 8 `\label{equ:Cnd_Ave_AoI}`). -/
def conditionalAverageAoI (A η μ : ℝ) : ℝ :=
  (A + 1) / 2 + ((A - 1) / 2 + 1 / (η * μ)) / (1 + A * η * μ)

theorem conditionalAverageAoI_def (A η μ : ℝ) :
    conditionalAverageAoI A η μ =
      (A + 1) / 2 + ((A - 1) / 2 + 1 / (η * μ)) / (1 + A * η * μ) := by rfl

/-- **Lemma 1** (`\label{lma:CndAveAoI}`, Eq. 8 `\label{equ:Cnd_Ave_AoI}`, proved via Appendix A
Eqs. 36–40): substituting `\mathbb{E}[J_k \mid \Phi]` (Eq. 36), `\mathbb{E}[J_k^2 \mid \Phi]`
(Eq. 37), `\mathbb{E}[I_n] = 1/\eta` (Eq. 39), and `\mathbb{E}[I_n^2] = (2 - \eta)/\eta^2`
(Eq. 40) into `\bar{\Delta}_0 = \frac{1}{2} + \frac{\mathbb{E}[J_k^2 \mid \Phi]}{2 \mathbb{E}[J_k
\mid \Phi]}` (Eq. 36) yields Eq. (8). -/
theorem lemma1_conditionalAverageAoI {A η μ : ℝ} (hη : η ≠ 0) (hμ : μ ≠ 0)
    (hden : 1 + A * η * μ ≠ 0) :
    1 / 2 + conditionalCycleSecondMoment A (1 / η) ((2 - η) / η ^ 2) μ /
        (2 * conditionalCycleMean A (1 / η) μ) =
      conditionalAverageAoI A η μ := by
  simp only [conditionalCycleSecondMoment, conditionalCycleMean, conditionalAverageAoI]
  have hden' : A * η * μ + 1 ≠ 0 := by rwa [add_comm] at hden
  have hmean : 2 * (A + 1 / η / μ) = 2 * (A * η * μ + 1) / (η * μ) := by
    field_simp [hη, hμ]
  have hsec : A ^ 2 + (2 * A * (1 / η) + (2 - η) / η ^ 2) / μ +
      2 * (1 - μ) * (1 / η) ^ 2 / μ ^ 2 =
      ((A * η * μ + 1) ^ 2 + (1 - η * μ)) / (η ^ 2 * μ ^ 2) := by
    field_simp [hη, hμ]
    ring
  rw [hmean, hsec]
  field_simp [hη, hμ, hden, hden']
  ring

/-- Measure-theoretic version of **Lemma 1**: evaluating the first and
second moments of `I_n` under `ProbabilityTheory.geometricMeasure η` and the first and second
moments of `J_k` under `ProbabilityTheory.geometricMeasure μ` in the renewal-reward ratio produces
`conditionalAverageAoI A η μ`. -/
theorem lemma1_conditionalAverageAoI_geometricMeasure (A : ℝ) {η μ : unitInterval}
    (hη : η ≠ 0) (hμ : μ ≠ 0) (hden : 1 + A * (η : ℝ) * (μ : ℝ) ≠ 0) :
    let m₁ := ∫ k : ℕ, ((k : ℝ) + 1) ∂(geometricMeasure η)
    let m₂ := ∫ k : ℕ, ((k : ℝ) + 1) ^ 2 ∂(geometricMeasure η)
    1 / 2 + (∫ n : ℕ, (A ^ 2 + 2 * A * (((n : ℝ) + 1) * m₁) +
        (((n : ℝ) + 1) * m₂ + ((n : ℝ) + 1) * (n : ℝ) * m₁ ^ 2)) ∂(geometricMeasure μ)) /
      (2 * ∫ n : ℕ, (A + ((n : ℝ) + 1) * m₁) ∂(geometricMeasure μ)) =
      conditionalAverageAoI A (η : ℝ) (μ : ℝ) := by
  dsimp only
  rw [integral_sq_cycleDuration_geometricMeasure A _ _ hμ,
    integral_cycleDuration_geometricMeasure A _ hμ,
    integral_attemptInterval_geometricMeasure hη,
    integral_sq_attemptInterval_geometricMeasure hη]
  exact lemma1_conditionalAverageAoI
    (unitInterval.coe_ne_zero.mpr hη) (unitInterval.coe_ne_zero.mpr hμ) hden

private lemma lemma1_renewal_moments_and_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ} (hA : 0 ≤ A) {η μ : unitInterval} (hη : η ≠ 0) (hμ : μ ≠ 0)
    {T : ℕ → Ω → ℝ≥0} {N' : Ω → ℕ} {K : ℕ → Ω → ℕ}
    (hN'_law : HasLaw N' (geometricMeasure μ) P)
    (hK_meas : ∀ k, Measurable (K k))
    (hK_law : ∀ k, HasLaw (K k) (geometricMeasure η) P)
    (hK_indep : Pairwise fun i j ↦ IndepFun (K i) (K j) P)
    (hN'_indep : IndepFun N' (fun ω k ↦ K k ω) P)
    (hT0 : ∀ ω, (T 0 ω : ℝ) = cycleDuration A (N' ω + 1) (fun k ↦ (K k ω : ℝ) + 1)) :
    P {ω | T 0 ω = 0} < 1 ∧
    Integrable (fun ω ↦ (T 0 ω : ℝ)) P ∧
    Integrable (fun ω ↦ (T 0 ω : ℝ) ^ 2) P ∧
    ∫ ω, (T 0 ω : ℝ) ∂P = conditionalCycleMean A (1 / (η : ℝ)) (μ : ℝ) ∧
    (∫ ω, (T 0 ω : ℝ) ∂P) ≠ 0 ∧
    1 / 2 + (∫ ω, (T 0 ω : ℝ) ^ 2 ∂P) / (2 * ∫ ω, (T 0 ω : ℝ) ∂P) =
      conditionalAverageAoI A (η : ℝ) (μ : ℝ) := by
  let I : ℕ → Ω → ℝ := fun k ω ↦ (K k ω : ℝ) + 1
  have hη_pos : (0 : ℝ) < (η : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hη)
  have hμ_pos : (0 : ℝ) < (μ : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hμ)
  have hstep_meas : Measurable (fun k : ℕ ↦ (k : ℝ) + 1) := Measurable.of_discrete
  have hI_meas : ∀ k, Measurable (I k) := fun k ↦ hstep_meas.comp (hK_meas k)
  have hI_indep : Pairwise fun i j ↦ IndepFun (I i) (I j) P :=
    fun _ _ hne ↦ (hK_indep hne).comp hstep_meas hstep_meas
  have hI_id : ∀ k, IdentDistrib (I k) (I 0) P P := fun k ↦
    ((hK_law k).identDistrib (hK_law 0)).comp hstep_meas
  have hI_int : Integrable (I 0) P :=
    (hK_law 0).integrable_comp (integrable_cast_geometricMeasure.add (integrable_const 1))
  have hI_memLp : MemLp (I 0) 2 P :=
    (memLp_two_iff_integrable_sq (hI_meas 0).aestronglyMeasurable).mpr
      ((hK_law 0).integrable_comp (integrable_sq_attemptInterval_geometricMeasure hη))
  have hN'_I_indep : IndepFun N' (fun ω k ↦ I k ω) P :=
    hN'_indep.comp measurable_id
      (measurable_pi_iff.mpr fun k ↦ hstep_meas.comp (measurable_pi_apply k))
  have hT0_eq : (fun ω ↦ (T 0 ω : ℝ)) = fun ω ↦ cycleDuration A (N' ω + 1) (fun k ↦ I k ω) :=
    funext hT0
  have hT0_sq_eq : (fun ω ↦ (T 0 ω : ℝ) ^ 2) =
      fun ω ↦ (cycleDuration A (N' ω + 1) (fun k ↦ I k ω)) ^ 2 := by
    ext ω; rw [hT0 ω]
  have hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P :=
    hT0_eq ▸ integrable_cycleDuration_of_indep A hμ hN'_law hI_meas hI_id hI_int hN'_I_indep
  have hT2_int : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ 2) P :=
    hT0_sq_eq ▸ integrable_sq_cycleDuration_of_indep A hμ hN'_law hI_meas hI_indep hI_id hI_memLp
      hN'_I_indep
  have hI_m1 : ∫ ω, I 0 ω ∂P = 1 / (η : ℝ) := by
    change ∫ ω, ((fun k : ℕ ↦ (k : ℝ) + 1) ∘ K 0) ω ∂P = _
    rw [(hK_law 0).integral_comp hstep_meas.aestronglyMeasurable]
    exact integral_attemptInterval_geometricMeasure hη
  have hI_m2 : ∫ ω, I 0 ω ^ 2 ∂P = (2 - (η : ℝ)) / (η : ℝ) ^ 2 := by
    change ∫ ω, ((fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) ∘ K 0) ω ∂P = _
    rw [(hK_law 0).integral_comp Measurable.of_discrete.aestronglyMeasurable]
    exact integral_sq_attemptInterval_geometricMeasure hη
  have hT_mean : ∫ ω, (T 0 ω : ℝ) ∂P = conditionalCycleMean A (1 / (η : ℝ)) (μ : ℝ) := by
    rw [hT0_eq, integral_cycleDuration_of_indep A hμ hN'_law hI_meas hI_id hI_int hN'_I_indep,
      hI_m1]
  have hT_m2 : ∫ ω, (T 0 ω : ℝ) ^ 2 ∂P =
      conditionalCycleSecondMoment A (1 / (η : ℝ)) ((2 - (η : ℝ)) / (η : ℝ) ^ 2) (μ : ℝ) := by
    rw [hT0_sq_eq,
      integral_sq_cycleDuration_of_indep A hμ hN'_law hI_meas hI_indep hI_id hI_memLp hN'_I_indep,
      hI_m1, hI_m2]
  have hzero : P {ω | T 0 ω = 0} < 1 := by
    have hempty : {ω | T 0 ω = 0} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro h0
      have hpos : (0 : ℝ) < (T 0 ω : ℝ) := by
        rw [hT0 ω, cycleDuration]
        have hsum_pos : (0 : ℝ) < ∑ k ∈ Finset.range (N' ω + 1), ((K k ω : ℝ) + 1) :=
          Finset.sum_pos (fun _ _ ↦ by positivity)
            (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        linarith
      rw [h0, NNReal.coe_zero] at hpos; exact lt_irrefl 0 hpos
    rw [hempty, measure_empty]; exact zero_lt_one
  have hT_ne : (∫ ω, (T 0 ω : ℝ) ∂P) ≠ 0 := by
    rw [hT_mean, conditionalCycleMean]
    exact (by positivity : (0 : ℝ) < A + 1 / (η : ℝ) / (μ : ℝ)).ne'
  have hden : 1 + A * (η : ℝ) * (μ : ℝ) ≠ 0 :=
    (by positivity : (0 : ℝ) < 1 + A * (η : ℝ) * (μ : ℝ)).ne'
  refine ⟨hzero, hT_int, hT2_int, hT_mean, hT_ne, ?_⟩
  rw [hT_m2, hT_mean]
  exact lemma1_conditionalAverageAoI hη_pos.ne' hμ_pos.ne' hden

/-- End-to-end probabilistic **Lemma 1** (`\label{lma:CndAveAoI}`, Eq. 8, Appendix A Eqs. 34–40):
for pairwise independent, identically distributed renewal cycles `T : \mathbb{N} \to \Omega \to
\mathbb{R}_{\ge 0}` whose typical duration satisfies `T_0(\omega) = A + \sum_{k=0}^{N'(\omega)}
(K_k(\omega) + 1)` with `N' \sim \mathrm{geometricMeasure}(\mu)` independent of pairwise
independent `K_k \sim \mathrm{geometricMeasure}(\eta)`, the long-run `completedRenewalReward` AoI
converges almost surely to `conditionalAverageAoI A η μ`. -/
theorem lemma1_conditionalAverageAoI_of_renewal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ} (hA : 0 ≤ A) {η μ : unitInterval} (hη : η ≠ 0) (hμ : μ ≠ 0)
    {T : ℕ → Ω → ℝ≥0}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    {N' : Ω → ℕ} {K : ℕ → Ω → ℕ}
    (hN'_law : HasLaw N' (geometricMeasure μ) P)
    (hK_meas : ∀ k, Measurable (K k))
    (hK_law : ∀ k, HasLaw (K k) (geometricMeasure η) P)
    (hK_indep : Pairwise fun i j ↦ IndepFun (K i) (K j) P)
    (hN'_indep : IndepFun N' (fun ω k ↦ K k ω) P)
    (hT0 : ∀ ω, (T 0 ω : ℝ) = cycleDuration A (N' ω + 1) (fun k ↦ (K k ω : ℝ) + 1)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ completedRenewalReward T (fun k ω ↦ cycleAoIArea (T k ω : ℝ)) t ω / (t : ℝ))
      atTop (𝓝 (conditionalAverageAoI A (η : ℝ) (μ : ℝ))) := by
  obtain ⟨hzero, hT_int, hT2_int, _, hT_ne, hratio⟩ :=
    lemma1_renewal_moments_and_ratio hA hη hμ hN'_law hK_meas hK_law hK_indep hN'_indep hT0
  rw [← hratio]
  exact ae_tendsto_completedRenewalReward_cycleAoIArea hT_indep hT_id hzero hT_int hT2_int hT_ne

/-- Discrete-time renewal-reward **Lemma 1** connecting Eq. (2) (`timeAverageAoI`) directly to
Eq. (8) (`conditionalAverageAoI`, Appendix A Eqs. 34–40): for pairwise
independent, identically distributed positive integer cycle durations `T_k(\omega) = J_k(\omega)
\ge 1` whose typical duration is `A + \sum_{k=0}^{N'(\omega)} (K_k(\omega) + 1)` with
`N' \sim \mathrm{geometricMeasure}(\mu)` independent of pairwise independent
`K_k \sim \mathrm{geometricMeasure}(\eta)`, the discrete-time `timeAverageAoI` of the slot age
process `tsaCycleAge (fun k ↦ J k ω)` equals `conditionalAverageAoI A η μ` almost surely via
`ae_tendsto_sandwiched_renewalReward_div`. -/
theorem lemma1_timeAverageAoI_eq_conditionalAverageAoI
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ} {η μ : unitInterval} (hη : η ≠ 0) (hμ : μ ≠ 0)
    {J : ℕ → Ω → ℕ} (hJ_pos : ∀ k ω, 1 ≤ J k ω)
    {T : ℕ → Ω → ℝ≥0} (hT_eq : ∀ k ω, (T k ω : ℝ) = (J k ω : ℝ))
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    {N' : Ω → ℕ} {K : ℕ → Ω → ℕ}
    (hN'_law : HasLaw N' (geometricMeasure μ) P)
    (hK_meas : ∀ k, Measurable (K k))
    (hK_law : ∀ k, HasLaw (K k) (geometricMeasure η) P)
    (hK_indep : Pairwise fun i j ↦ IndepFun (K i) (K j) P)
    (hN'_indep : IndepFun N' (fun ω k ↦ K k ω) P)
    (hT0 : ∀ ω, (T 0 ω : ℝ) = cycleDuration (A : ℝ) (N' ω + 1) (fun k ↦ (K k ω : ℝ) + 1)) :
    ∀ᵐ ω ∂P, timeAverageAoI (fun t ↦ tsaCycleAge (fun k ↦ J k ω) t) =
      conditionalAverageAoI (A : ℝ) (η : ℝ) (μ : ℝ) := by
  obtain ⟨hzero, hT_int, hT2_int, _, hT_ne, hratio⟩ :=
    lemma1_renewal_moments_and_ratio (Nat.cast_nonneg A) hη hμ hN'_law hK_meas hK_law hK_indep
      hN'_indep hT0
  obtain ⟨hR_indep, hR_id, hR_int⟩ := cycleAoIArea_reward_props hT_indep hT_id hT_int hT2_int
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.Icc 1 ⌊(t : ℝ)⌋₊, tsaCycleAge (fun k ↦ J k ω) s
  have hW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward T (fun k ω' ↦ cycleAoIArea (T k ω' : ℝ)) t ω ≤ W t ω ∧
        W t ω ≤ inclusiveRenewalReward T (fun k ω' ↦ cycleAoIArea (T k ω' : ℝ)) t ω :=
    Filter.Eventually.of_forall fun ω t ↦
      completedRenewalReward_le_sum_Icc_tsaCycleAge_le_inclusiveRenewalReward
        (fun k ↦ hJ_pos k ω) (fun k ↦ hT_eq k ω) t
  have hsand := ae_tendsto_sandwiched_renewalReward_div hT_indep hT_id hzero hT_int hR_indep hR_id
    hR_int hW
  rw [renewalRewardRatio_cycleAoIArea hT_int hT2_int hT_ne, hratio] at hsand
  have hnat : Tendsto (Nat.cast : ℕ → ℝ≥0) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈(b : ℝ)⌉₊, fun n hn ↦ by
      exact_mod_cast (Nat.le_ceil (b : ℝ)).trans (Nat.cast_le.mpr hn)⟩
  filter_upwards [hsand] with ω hω
  exact timeAverageAoI_eq_of_tendsto ((hω.comp hnat).congr fun M ↦ by
    simp only [Function.comp_apply, W, NNReal.coe_natCast, Nat.floor_natCast,
      finiteHorizonAverageAoI_def])

/-- Partial-fraction expansion of the conditional average AoI used in the proof of Theorem 2
(Section III-C, Eq. 21):
`\bar{\Delta}_0 = \frac{A + 1}{2}\left(1 - \frac{1}{1 + A \eta \mu_0^\Phi}\right) + \frac{1}{\eta
\mu_0^\Phi}`. -/
theorem conditionalAverageAoI_eq_partial_fraction {A η μ : ℝ} (hη : η ≠ 0) (hμ : μ ≠ 0)
    (hden : 1 + A * η * μ ≠ 0) :
    conditionalAverageAoI A η μ =
      (A + 1) / 2 * (1 - 1 / (1 + A * η * μ)) + 1 / (η * μ) := by
  simp only [conditionalAverageAoI]; field_simp [hη, hμ, hden]; ring

/-- For every nonnegative age threshold `A \ge 0`, update probability `\eta \in (0, 1]`, and
conditional transmission success probability `\mu_0^\Phi \in (0, 1]`, the conditional average AoI
satisfies the fundamental lower bound `\bar{\Delta}_0 \ge \frac{A + 1}{2}` (Section II-E, Eq. 5). -/
theorem fundamental_lower_bound_conditionalAverageAoI {A η μ : ℝ} (hA : 0 ≤ A)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (A + 1) / 2 ≤ conditionalAverageAoI A η μ := by
  rw [conditionalAverageAoI, le_add_iff_nonneg_right]
  have hinv : 1 ≤ 1 / (η * μ) := (one_le_div (mul_pos hη0 hμ0)).mpr (by nlinarith)
  exact div_nonneg (by linarith) (by positivity)

/-- Averaging the link lower bound over the spatial point-process distribution `P` yields the
fundamental lower bound `\bar{\Delta} = \mathbb{E}[\bar{\Delta}_0] \ge \frac{A + 1}{2}` on the
network average AoI (Section II-E, Eq. 5). -/
theorem fundamental_lower_bound_networkAverageAoI {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A η : ℝ} {μ : Ω → ℝ}
    (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hμ_bounds : ∀ᵐ ω ∂P, 0 < μ ω ∧ μ ω ≤ 1)
    (hint : Integrable (fun ω ↦ conditionalAverageAoI A η (μ ω)) P) :
    (A + 1) / 2 ≤ networkAverageAoI P (fun ω ↦ conditionalAverageAoI A η (μ ω)) := by
  rw [networkAverageAoI]
  have hconst : (A + 1) / 2 = ∫ _ : Ω, (A + 1) / 2 ∂P := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hconst]
  refine integral_mono_ae (integrable_const _) hint ?_
  filter_upwards [hμ_bounds] with ω hω
  exact fundamental_lower_bound_conditionalAverageAoI hA hη0 hη1 hω.1 hω.2

/-! ### 4. Section III-B & Appendix B: Lemma 3 (Conditional Active Probability) -/

/-- The conditional probability `\mathbb{P}(\Delta_i(t) > A) = \frac{1 / (\eta \mu_i^\Phi)}{A +
1 / (\eta \mu_i^\Phi)}` that the AoI of link `i` exceeds threshold `A` at a uniformly chosen slot
in a renewal cycle (Appendix B, Eq. 41). -/
def probAoIExceedsThreshold (A η μ : ℝ) : ℝ :=
  (1 / (η * μ)) / (A + 1 / (η * μ))

theorem probAoIExceedsThreshold_def (A η μ : ℝ) :
    probAoIExceedsThreshold A η μ = (1 / (η * μ)) / (A + 1 / (η * μ)) := by rfl

/-- Single-cycle active-stage fraction identity (Section II-D & Appendix B): for a deterministic
cycle of duration `J ≥ A` with active-stage length `J - A = 1 / (η μ)`, the fraction of
active-stage slots `{t ∈ Finset.range J | A < t + 1}.card / J` equals
`probAoIExceedsThreshold A η μ`. -/
theorem activeSlots_fraction_eq_probAoIExceedsThreshold {A J : ℕ} (hA : A ≤ J)
    {η μ : ℝ} (hJ : (J - A : ℝ) = 1 / (η * μ)) :
    (({t ∈ Finset.range J | A < t + 1}).card : ℝ) / (J : ℝ) =
      probAoIExceedsThreshold (A : ℝ) η μ := by
  rw [card_activeSlots_range_eq_sub hA, Nat.cast_sub hA, hJ, probAoIExceedsThreshold_def]
  have hsum : (A : ℝ) + 1 / (η * μ) = (J : ℝ) := by linarith
  rw [hsum]

/-- The threshold-exceedance probability in Eq. (41) equals the ratio of the expected active-mode
waiting time `\mathbb{E}[J_k - A \mid \Phi] = 1 / (\eta \mu_i^\Phi)` to the total expected cycle
duration `\mathbb{E}[J_k \mid \Phi] = A + 1 / (\eta \mu_i^\Phi)` (Appendix B, Eq. 41). -/
theorem probAoIExceedsThreshold_eq_cycle_ratio (A η μ : ℝ) :
    probAoIExceedsThreshold A η μ =
      (conditionalCycleMean A (1 / η) μ - A) / conditionalCycleMean A (1 / η) μ := by
  simp only [probAoIExceedsThreshold, conditionalCycleMean, add_sub_cancel_left, div_div]

/-- The conditional active probability `a_i^\Phi = \frac{\eta}{1 + A \eta \mu_i^\Phi}` that source
node `i` is activated and accesses the radio channel at a given time slot (Lemma 3, Eq. 10). -/
def conditionalActiveProb (A η μ : ℝ) : ℝ :=
  η / (1 + A * η * μ)

theorem conditionalActiveProb_def (A η μ : ℝ) :
    conditionalActiveProb A η μ = η / (1 + A * η * μ) := by rfl

@[simp]
theorem conditionalActiveProb_zero_threshold (η μ : ℝ) :
    conditionalActiveProb 0 η μ = η := by
  simp [conditionalActiveProb]

/-- **Lemma 3** (`\label{lma:CndActProb}`, Eq. 10, proved via Appendix B Eqs. 41–42): since a
source node transmits in slot `t` iff (`a`) `\Delta_i(t) > A` and (`b`) it generates a fresh update
with probability `\eta`, its conditional active probability is
`a_i^\Phi = \eta \, \mathbb{P}(\Delta_i(t) > A) = \frac{\eta}{1 + A \eta \mu_i^\Phi}`. -/
theorem lemma3_conditionalActiveProb (A : ℝ) {η μ : ℝ} (hη : η ≠ 0) (hμ : μ ≠ 0) :
    η * probAoIExceedsThreshold A η μ = conditionalActiveProb A η μ := by
  simp only [probAoIExceedsThreshold, conditionalActiveProb]
  have hημ : η * μ ≠ 0 := mul_ne_zero hη hμ
  have hden : A + 1 / (η * μ) = (1 + A * η * μ) / (η * μ) := by field_simp [hημ]; ring
  rw [hden, div_div_div_cancel_right₀ hημ, mul_one_div]

/-- Renewal-reward convergence for the active-stage fraction via
`ae_tendsto_completedRenewalReward_div` (Appendix B, Eq. 41): for pairwise independent, identically
distributed renewal cycle durations `T : \mathbb{N} \to \Omega \to \mathbb{R}_{\ge 0}` with mean
`A + 1 / (\eta \mu)` (`A \ge 0`, `\eta, \mu > 0`), the long-run fraction of time spent in the active
stage `D_k = T_k - A` (via `completedRenewalReward`) converges almost surely to
`probAoIExceedsThreshold A η μ`. -/
theorem ae_tendsto_active_fraction_eq_probAoIExceedsThreshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A η μ : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hμ : 0 < μ)
    {T : ℕ → Ω → ℝ≥0}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hT_mean : ∫ ω, (T 0 ω : ℝ) ∂P = A + 1 / (η * μ)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ completedRenewalReward T (fun k ω ↦ (T k ω : ℝ) - A) t ω / (t : ℝ))
      atTop (𝓝 (probAoIExceedsThreshold A η μ)) := by
  have hmean_pos : 0 < ∫ ω, (T 0 ω : ℝ) ∂P := by rw [hT_mean]; positivity
  have hzero : P {ω | T 0 ω = 0} < 1 := by
    by_contra hnot
    have heq1 : P {ω | T 0 ω = 0} = 1 := le_antisymm prob_le_one (not_lt.mp hnot)
    have hnull : NullMeasurableSet {ω | T 0 ω = 0} P :=
      (hT_id 0).aemeasurable_fst.nullMeasurableSet_preimage (measurableSet_singleton 0)
    have h0 : ∀ᵐ ω ∂P, T 0 ω = 0 := by
      rw [ae_iff]; have h := measure_compl₀ hnull (measure_ne_top P _)
      rw [measure_univ, heq1, tsub_self] at h; exact h
    have hae : ∀ᵐ ω ∂P, (T 0 ω : ℝ) = 0 := h0.mono fun ω hω ↦ by simp [hω]
    have hint0 : ∫ ω, (T 0 ω : ℝ) ∂P = 0 := by rw [integral_congr_ae hae, integral_zero]
    linarith
  have hmeas_D : Measurable (fun x : ℝ≥0 ↦ (x : ℝ) - A) := by fun_prop
  have hD_mean : ∫ ω, ((T 0 ω : ℝ) - A) ∂P = 1 / (η * μ) := by
    rw [integral_sub hT_int (integrable_const A), hT_mean, integral_const, probReal_univ,
      smul_eq_mul, one_mul]; ring
  have hlim := ae_tendsto_completedRenewalReward_div (R := fun k ω ↦ (T k ω : ℝ) - A) hT_indep hT_id
    hzero hT_int (fun _ _ hne ↦ (hT_indep hne).comp hmeas_D hmeas_D)
    (fun n ↦ (hT_id n).comp hmeas_D) (hT_int.sub (integrable_const A))
  rw [hD_mean, hT_mean] at hlim
  exact hlim

/-- Renewal-reward **Lemma 3** (`\label{lma:CndActProb}`, Eq. 10, Appendix B Eqs. 41–42):
multiplying the almost-sure active-stage fraction limit (via `completedRenewalReward`) by the update
probability `\eta` yields almost-sure convergence to `conditionalActiveProb A η μ`. -/
theorem ae_tendsto_active_attempts_eq_conditionalActiveProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A η μ : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hμ : 0 < μ)
    {T : ℕ → Ω → ℝ≥0}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_id : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hT_mean : ∫ ω, (T 0 ω : ℝ) ∂P = A + 1 / (η * μ)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦ η * (completedRenewalReward T (fun k ω ↦ (T k ω : ℝ) - A) t ω / (t : ℝ)))
      atTop (𝓝 (conditionalActiveProb A η μ)) := by
  filter_upwards [ae_tendsto_active_fraction_eq_probAoIExceedsThreshold hA hη hμ hT_indep hT_id
    hT_int hT_mean] with ω hω
  rw [← lemma3_conditionalActiveProb A hη.ne' hμ.ne']
  exact hω.const_mul η

/-- Bounds on the conditional active probability: for `A \ge 0`, `\eta \in [0, 1]`, and
`\mu \ge 0`, `0 \le a_i^\Phi \le \eta \le 1`. -/
theorem conditionalActiveProb_nonneg {A η μ : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    0 ≤ conditionalActiveProb A η μ := by
  rw [conditionalActiveProb]; exact div_nonneg hη (by positivity)

theorem conditionalActiveProb_le_eta {A η μ : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    conditionalActiveProb A η μ ≤ η := by
  rw [conditionalActiveProb]; exact div_le_self hη (by linarith [show 0 ≤ A * η * μ by positivity])

/-- The unconditioned active probability `\varphi = \mathbb{E}[a_0^\Phi] = \int_0^1 \frac{\eta}{1 +
A \eta u} \, dF(u)` of the typical source node under a service-rate distribution `F`
(Section III-B, Eq. 11 `\label{equ:AveActProb_Def}` and Eq. 16 `\label{equ:AveActProb}`). -/
def unconditionedActiveProb (A η : ℝ) (F : Measure ℝ) : ℝ :=
  ∫ u, conditionalActiveProb A η u ∂F

theorem unconditionedActiveProb_def (A η : ℝ) (F : Measure ℝ) :
    unconditionedActiveProb A η F = ∫ u, conditionalActiveProb A η u ∂F := by rfl

/-- When `A = 0` (conventional slotted ALOHA without an age threshold), the unconditioned active
probability under any probability measure `F` reduces to `\varphi(\eta, 0) = \eta`
(Section III-C.4, line 488). -/
@[simp]
theorem unconditionedActiveProb_zero_threshold (η : ℝ) (F : Measure ℝ)
    [IsProbabilityMeasure F] :
    unconditionedActiveProb 0 η F = η := by
  simp [unconditionedActiveProb, probReal_univ]

/-- Concrete joint non-vacuity witness for `lemma1_conditionalAverageAoI_of_renewal` and
`ae_tendsto_active_attempts_eq_conditionalActiveProb`: for every threshold `A ≥ 0` and nonzero
update/service probabilities `η, μ ∈ (0, 1]`, there exists a probability space `(Ω, P)` with
i.i.d. renewal cycle durations `T`, geometric attempt count `N'`, and geometric inter-attempt gaps
`K` simultaneously satisfying every hypothesis of both theorems. -/
theorem exists_lemma1_renewal_witness {A : ℝ} (hA : 0 ≤ A) {η μ : unitInterval}
    (hη : η ≠ 0) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : ℕ → Ω → ℝ≥0) (N' : Ω → ℕ) (K : ℕ → Ω → ℕ),
      (Pairwise fun i j ↦ IndepFun (T i) (T j) P) ∧
      (∀ n, IdentDistrib (T n) (T 0) P P) ∧
      HasLaw N' (geometricMeasure μ) P ∧
      (∀ k, Measurable (K k)) ∧
      (∀ k, HasLaw (K k) (geometricMeasure η) P) ∧
      (Pairwise fun i j ↦ IndepFun (K i) (K j) P) ∧
      IndepFun N' (fun ω k ↦ K k ω) P ∧
      (∀ ω, (T 0 ω : ℝ) = cycleDuration A (N' ω + 1) (fun k ↦ (K k ω : ℝ) + 1)) ∧
      Integrable (fun ω ↦ (T 0 ω : ℝ)) P ∧
      ∫ ω, (T 0 ω : ℝ) ∂P = A + 1 / ((η : ℝ) * (μ : ℝ)) := by
  let Ω₀ : Type := ℕ × (ℕ → ℕ)
  let ν : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ geometricMeasure η
  let P₀ : Measure Ω₀ := (geometricMeasure μ).prod ν
  let Ω : Type := ℕ → Ω₀
  let P : Measure Ω := Measure.infinitePi fun _ ↦ P₀
  let N' : Ω → ℕ := fun ω ↦ (ω 0).1
  let K : ℕ → Ω → ℕ := fun k ω ↦ (ω 0).2 k
  let step : Ω₀ → ℝ≥0 := fun p ↦
    ⟨A + ∑ k ∈ Finset.range (p.1 + 1), ((p.2 k : ℝ) + 1),
      by linarith [Finset.sum_nonneg (s := Finset.range (p.1 + 1)) fun k _ ↦
        (by positivity : (0 : ℝ) ≤ (p.2 k : ℝ) + 1)]⟩
  let T : ℕ → Ω → ℝ≥0 := fun n ω ↦ step (ω n)
  have hstep : Measurable step := by
    refine Measurable.subtype_mk (measurable_from_prod_countable_right fun n ↦ ?_)
    exact measurable_const.add (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
      ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_pi_apply k)).add measurable_const)
  have hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P :=
    fun _ _ hij ↦ (iIndepFun_infinitePi fun _ ↦ hstep).indepFun hij
  have hlaw_eval : ∀ n : ℕ, HasLaw (fun ω : Ω ↦ ω n) P₀ P := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hT_id : ∀ n : ℕ, IdentDistrib (T n) (T 0) P P := fun n ↦
    ((hasLaw_map hstep.aemeasurable).comp (hlaw_eval n)).identDistrib
      ((hasLaw_map hstep.aemeasurable).comp (hlaw_eval 0))
  have hN'_law : HasLaw N' (geometricMeasure μ) P :=
    (⟨measurable_fst.aemeasurable, by simp [P₀, Measure.map_fst_prod]⟩ :
      HasLaw (Prod.fst : Ω₀ → ℕ) _ P₀).comp (hlaw_eval 0)
  have hK_meas : ∀ k, Measurable (K k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply 0))
  have hsnd : HasLaw (Prod.snd : Ω₀ → ℕ → ℕ) ν P₀ :=
    ⟨measurable_snd.aemeasurable, by simp [P₀, Measure.map_snd_prod]⟩
  have hKpi_meas : Measurable (fun ω : Ω ↦ (ω 0).2) := measurable_snd.comp (measurable_pi_apply 0)
  have hKpi_law : HasLaw (fun ω : Ω ↦ (ω 0).2) ν P := hsnd.comp (hlaw_eval 0)
  have hK_law : ∀ k, HasLaw (K k) (geometricMeasure η) P := fun k ↦
    (⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩ :
      HasLaw (fun f : ℕ → ℕ ↦ f k) _ ν).comp hKpi_law
  have hK_indep : Pairwise fun i j ↦ IndepFun (K i) (K j) P := fun i j hij ↦ by
    have hind_ν : IndepFun (fun f : ℕ → ℕ ↦ f i) (fun f ↦ f j) ν :=
      (iIndepFun_infinitePi fun (_ : ℕ) ↦ measurable_id).indepFun hij
    dsimp only; rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hs' : MeasurableSet ((fun f : ℕ → ℕ ↦ f i) ⁻¹' s) := measurable_pi_apply i hs
    have ht' : MeasurableSet ((fun f : ℕ → ℕ ↦ f j) ⁻¹' t) := measurable_pi_apply j ht
    have hpre_i : K i ⁻¹' s = (fun ω : Ω ↦ (ω 0).2) ⁻¹' ((fun f : ℕ → ℕ ↦ f i) ⁻¹' s) := rfl
    have hpre_j : K j ⁻¹' t = (fun ω : Ω ↦ (ω 0).2) ⁻¹' ((fun f : ℕ → ℕ ↦ f j) ⁻¹' t) := rfl
    rw [hpre_i, hpre_j, ← Set.preimage_inter, ← Measure.map_apply hKpi_meas (hs'.inter ht'),
      ← Measure.map_apply hKpi_meas hs', ← Measure.map_apply hKpi_meas ht', hKpi_law.map_eq]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ν) s t hs ht
  have hN'_indep : IndepFun N' (fun ω k ↦ K k ω) P :=
    (indepFun_iff_hasLaw_prodMk_prod hN'_law hKpi_law).mpr (by
      simpa only [show (fun ω : Ω ↦ (N' ω, fun k ↦ K k ω)) = fun ω ↦ ω 0 by ext ω <;> rfl] using
        hlaw_eval 0)
  have hT0 : ∀ ω, (T 0 ω : ℝ) = cycleDuration A (N' ω + 1) (fun k ↦ (K k ω : ℝ) + 1) := fun _ ↦
    (cycleDuration_def _ _ _).symm
  obtain ⟨_, hT_int, _, hT_mean, _, _⟩ :=
    lemma1_renewal_moments_and_ratio hA hη hμ hN'_law hK_meas hK_law hK_indep hN'_indep hT0
  rw [conditionalCycleMean_def, div_div] at hT_mean
  exact ⟨Ω, inferInstance, P, inferInstance, T, N', K, hT_indep, hT_id, hN'_law, hK_meas,
    hK_law, hK_indep, hN'_indep, hT0, hT_int, hT_mean⟩

end Papers.arxiv_2306_09787
