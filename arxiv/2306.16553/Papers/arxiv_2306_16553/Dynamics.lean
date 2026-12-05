module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2306_16553.Features

/-!
# Synchronous, Asynchronous, and General Approximate Opinion Dynamics

This module formalizes the complete-information synchronous opinion dynamics, asynchronous
Bernoulli influence clocks and geometric first-arrival law, asynchronous complete-information
dynamics, and general incomplete-information opinion dynamics for `arXiv:2306.16553v1`.

## Main declarations

* `Papers.«arxiv-2306.16553».syncFullOpinion`: synchronous complete-information opinion dynamics
  `\eqref{eq-simple-dyn}`.
* `Papers.«arxiv-2306.16553».IsAsyncBernoulliClocks`,
  `Papers.«arxiv-2306.16553».firstInfluenceTime`,
  `Papers.«arxiv-2306.16553».hasLaw_firstInfluenceTime`: asynchronous `Bernoulli(h)` clocks and
  the shifted geometric distribution of the first positive influence time.
* `Papers.«arxiv-2306.16553».fullOpinion`, `Papers.«arxiv-2306.16553».approxOpinion`:
  asynchronous complete-information dynamics `\eqref{eq-general-dyn}` (recovering
  `syncFullOpinion` when $h = 1$) and general approximate dynamics `\eqref{dynXtildep}`.

## Source correspondence

* Subsections 2.1--2.3 (lines 549--639): `\eqref{eq-simple-dyn}`, asynchronous clocks and
  geometric inter-arrival times, `\eqref{eq-general-dyn}`, and `\eqref{dynXtildep}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Complete-information, asynchronous, and approximate opinion dynamics -/

section OpinionDynamics

/-- Synchronous complete-information opinion dynamics $X^N_n(t)$ updating simultaneously at each
step `t` according to $X^N_n(0) = \xi_n$ and $X^N_n(t + 1) = \mathbf{1}_{S^N_n(t) > s_n}$. -/
def syncFullOpinion {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) : ℕ → Fin N → Ω → Fin 2
  | 0, n, ω => (χ n ω).initOpinion
  | t + 1, n, ω =>
      let p := empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (syncFullOpinion c χ X0 t) ω
      if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0

@[simp, grind =] lemma syncFullOpinion_zero {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (n : Fin N) (ω : Ω) :
    syncFullOpinion c χ X0 0 n ω = (χ n ω).initOpinion := rfl

@[simp, grind =] lemma syncFullOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (t : ℕ) (n : Fin N) (ω : Ω) :
    syncFullOpinion c χ X0 (t + 1) n ω =
      if opinionScore c (χ n ω)
          (empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (syncFullOpinion c χ X0 t) ω)
          (X0 t ω) > (χ n ω).threshold
      then 1 else 0 := rfl

@[fun_prop] theorem measurable_syncFullOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (t : ℕ) (n : Fin N) : Measurable (syncFullOpinion c χ X0 t n) := by
  induction t generalizing n with
  | zero => exact AgentFeatures.measurable_initOpinion.comp (hχ n)
  | succ t ih =>
      have hp := measurable_empiricalCommunityOpinion
        (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) ih
      exact measurable_const.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
        (measurable_opinionScore c (hχ n) hp (hX0 t))) measurable_const

/-- Asynchronous Bernoulli influence clocks `{B_n(t) : t ∈ ℕ, n ∈ Fin N}` with parameter
`h ∈ (0, 1]`, independent across `(t, n)` and independent of `(χ, X0)`. -/
def IsAsyncBernoulliClocks {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (h : ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) : Prop :=
  h ∈ Set.Ioc 0 1 ∧ (∀ t n, Measurable (B t n)) ∧
  iIndepFun (fun p : ℕ × Fin N ↦ B p.1 p.2) P ∧
  (∀ t n, P.real {ω | B t n ω = 1} = h) ∧
  IndepFun (fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω)
    (fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω)) P

lemma isAsyncBernoulliClocks_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (h : ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    IsAsyncBernoulliClocks P h χ X0 B ↔
      h ∈ Set.Ioc 0 1 ∧ (∀ t n, Measurable (B t n)) ∧
      iIndepFun (fun p : ℕ × Fin N ↦ B p.1 p.2) P ∧
      (∀ t n, P.real {ω | B t n ω = 1} = h) ∧
      IndepFun (fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω)
        (fun ω ↦ (fun i ↦ χ i ω, fun t ↦ X0 t ω)) P := Iff.rfl

/-- First positive influence time $\tau_1 = \inf \{t \ge 1 \mid b(t - 1) = 1\}$ (with `0` when
no influence ever arrives) for an individual clock sequence `b : ℕ → Ω → Fin 2`. -/
def firstInfluenceTime {Ω : Type*} (b : ℕ → Ω → Fin 2) (ω : Ω) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ b (t - 1) ω = 1}

lemma firstInfluenceTime_def {Ω : Type*} (b : ℕ → Ω → Fin 2) (ω : Ω) :
    firstInfluenceTime b ω = sInf {t : ℕ | 1 ≤ t ∧ b (t - 1) ω = 1} := rfl

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 :=
  (fin2_cases x).resolve_left hx

private lemma firstInfluenceTime_eq_zero_iff {Ω : Type*} (b : ℕ → Ω → Fin 2) (ω : Ω) :
    firstInfluenceTime b ω = 0 ↔ ∀ k : ℕ, b k ω = 0 := by
  rw [firstInfluenceTime_def, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty)
    · exact False.elim (by simp at h0)
    · intro k; by_contra hne
      have hk1 : b k ω = 1 := fin2_eq_one_of_ne_zero hne
      have hmem : k + 1 ∈ {t : ℕ | 1 ≤ t ∧ b (t - 1) ω = 1} := ⟨by omega, by simpa using hk1⟩
      rw [hempty] at hmem
      exact hmem
  · intro hall; right; ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _; simp [hall (t - 1)]

private lemma firstInfluenceTime_eq_succ_iff {Ω : Type*} (b : ℕ → Ω → Fin 2) (ω : Ω) (n : ℕ) :
    firstInfluenceTime b ω = n + 1 ↔ (∀ k < n, b k ω = 0) ∧ b n ω = 1 := by
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ b (t - 1) ω = 1}
  constructor
  · intro hs
    have hmem : n + 1 ∈ S := hs ▸ Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ hs)
    refine ⟨fun k hk ↦ ?_, by simpa using hmem.2⟩
    by_contra hne
    have hk1 : b k ω = 1 := fin2_eq_one_of_ne_zero hne
    have hlt_sInf : k + 1 < sInf S := by
      have hs' : sInf S = n + 1 := hs
      omega
    exact Nat.notMem_of_lt_sInf hlt_sInf ⟨by omega, by simpa using hk1⟩
  · rintro ⟨hlt, hn⟩
    have hmem : n + 1 ∈ S := ⟨by omega, by simpa using hn⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n + 1, hmem⟩ fun t ht ↦ ?_)
    have ht1 : 1 ≤ t := ht.1
    by_contra hlt_t
    have h1 := hlt (t - 1) (by omega)
    rw [ht.2] at h1
    exact Fin.zero_ne_one h1.symm

@[fun_prop] lemma measurable_firstInfluenceTime {Ω : Type*} [MeasurableSpace Ω]
    {b : ℕ → Ω → Fin 2} (hb : ∀ t, Measurable (b t)) : Measurable (firstInfluenceTime b) := by
  refine measurable_to_nat fun ω ↦ ?_
  rcases h : firstInfluenceTime b ω with _ | n
  · rw [show firstInfluenceTime b ⁻¹' {0} = ⋂ k : ℕ, {ω' | b k ω' = 0} by
      ext ω'; simp [firstInfluenceTime_eq_zero_iff]]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun (hb k) measurable_const
  · rw [show firstInfluenceTime b ⁻¹' {n + 1} =
        (⋂ k ∈ Finset.range n, {ω' | b k ω' = 0}) ∩ {ω' | b n ω' = 1} by
      ext ω'; simp only [Set.mem_preimage, Set.mem_singleton_iff, firstInfluenceTime_eq_succ_iff,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]]
    exact (Finset.measurableSet_biInter _ fun k _ ↦
      measurableSet_eq_fun (hb k) measurable_const).inter
      (measurableSet_eq_fun (hb n) measurable_const)

/-- For an i.i.d. `Bernoulli(h)` (`h ∈ (0, 1]`) clock sequence `b : ℕ → Ω → Fin 2`, the first
positive influence arrival time `firstInfluenceTime b` follows the shifted geometric law
`(geometricMeasure ⟨h, ...⟩).map (· + 1)`. -/
theorem hasLaw_firstInfluenceTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : ℝ} (hh : h ∈ Set.Ioc 0 1) {b : ℕ → Ω → Fin 2}
    (hb_meas : ∀ t, Measurable (b t)) (hb_indep : iIndepFun b P)
    (hb_prob : ∀ t, P.real {ω | b t ω = 1} = h) :
    HasLaw (firstInfluenceTime b)
      ((geometricMeasure ⟨h, hh.1.le, hh.2⟩).map (· + 1)) P := by
  have _ : IsProbabilityMeasure P := hb_indep.isProbabilityMeasure
  let p : unitInterval := ⟨h, hh.1.le, hh.2⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hh.1.ne' (congrArg Subtype.val h0)
  have hp_one (k : ℕ) : P {ω | b k ω = 1} = ENNReal.ofReal h := by
    rw [← hb_prob k, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hp_zero (k : ℕ) : P {ω | b k ω = 0} = ENNReal.ofReal (1 - h) := by
    have hm1 : MeasurableSet {ω | b k ω = 1} := measurableSet_eq_fun (hb_meas k) measurable_const
    have hcompl : {ω | b k ω = 0} = {ω | b k ω = 1}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases fin2_cases (b k ω) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcompl, prob_compl_eq_one_sub hm1, hp_one k, ENNReal.ofReal_sub _ hh.1.le,
      ENNReal.ofReal_one]
  refine ⟨(measurable_firstInfluenceTime hb_meas).aemeasurable, Measure.ext_of_singleton fun m ↦ ?_⟩
  rw [Measure.map_apply (measurable_firstInfluenceTime hb_meas) (measurableSet_singleton m),
    Measure.map_apply (measurable_add_const 1) (measurableSet_singleton m)]
  rcases m with _ | n
  · rw [show ((· + 1 : ℕ → ℕ) ⁻¹' {0}) = ∅ by ext; simp, measure_empty,
      show firstInfluenceTime b ⁻¹' {0} = ⋂ k : ℕ, {ω | b k ω = 0} by
        ext ω; simp [firstInfluenceTime_eq_zero_iff]]
    refine le_antisymm ?_ (by positivity)
    have hle (n : ℕ) : P (⋂ k : ℕ, {ω | b k ω = 0}) ≤ ENNReal.ofReal ((1 - h) ^ n) := by
      calc
        P (⋂ k : ℕ, {ω | b k ω = 0}) ≤ P (⋂ k ∈ Finset.range n, b k ⁻¹' {0}) :=
          measure_mono fun ω hω ↦ by
            simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
              Set.mem_singleton_iff] at hω ⊢
            exact fun k _ ↦ hω k
        _ = ∏ k ∈ Finset.range n, P (b k ⁻¹' {0}) :=
          hb_indep.measure_inter_preimage_eq_mul _ fun k _ ↦ measurableSet_singleton 0
        _ = ENNReal.ofReal ((1 - h) ^ n) := by
          have hfac (k : ℕ) : P (b k ⁻¹' {0}) = ENNReal.ofReal (1 - h) := hp_zero k
          simp_rw [hfac, Finset.prod_const, Finset.card_range,
            ← ENNReal.ofReal_pow (sub_nonneg.mpr hh.2)]
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hh.2) (by linarith [hh.1])) |>.trans
        (by simp)) hle
  · rw [show ((· + 1 : ℕ → ℕ) ⁻¹' {n + 1}) = {n} by ext; simp, geometricMeasure_singleton hp0]
    have hset : firstInfluenceTime b ⁻¹' {n + 1} =
        ⋂ k ∈ Finset.range (n + 1), b k ⁻¹' (if k = n then {1} else {0}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, firstInfluenceTime_eq_succ_iff,
        Set.mem_iInter, Finset.mem_range]
      refine ⟨fun ⟨hlt, hn⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
      · split_ifs with hkn
        · subst hkn; exact hn
        · exact hlt k (by omega)
      · have hk1 := h k (by omega); rwa [ite_eq_right (by omega)] at hk1
      · simpa using h n (by omega)
    rw [hset, hb_indep.measure_inter_preimage_eq_mul _ fun k _ ↦ by
      split_ifs <;> exact measurableSet_singleton _]
    rw [Finset.prod_range_succ, ite_eq_left rfl]
    have hprod :
        (∏ k ∈ Finset.range n, P (b k ⁻¹' if k = n then {1} else {0})) =
          ENNReal.ofReal ((1 - h) ^ n) := by
      have hcongr :
          (∏ k ∈ Finset.range n, P (b k ⁻¹' if k = n then {1} else {0})) =
            ∏ _k ∈ Finset.range n, ENNReal.ofReal (1 - h) :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [ite_eq_right (by rw [Finset.mem_range] at hk; omega)]; exact hp_zero k
      rw [hcongr, Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (sub_nonneg.mpr hh.2)]
    rw [hprod, show b n ⁻¹' {1} = {ω | b n ω = 1} from rfl, hp_one n,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hh.2) n)]

/-- Asynchronous complete-information opinion dynamics $X^N_n(t)$ with Bernoulli clocks `B`. -/
def fullOpinion {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    ℕ → Fin N → Ω → Fin 2
  | 0, n, ω => (χ n ω).initOpinion
  | t + 1, n, ω =>
      if B t n ω = 1 then
        let p := empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else
        fullOpinion c χ X0 B t n ω

@[simp, grind =] lemma fullOpinion_zero {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (n : Fin N) (ω : Ω) : fullOpinion c χ X0 B 0 n ω = (χ n ω).initOpinion := rfl

@[simp, grind =] lemma fullOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (t : ℕ) (n : Fin N) (ω : Ω) :
    fullOpinion c χ X0 B (t + 1) n ω =
      if B t n ω = 1 then
        let p := empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω
        if opinionScore c (χ n ω) p (X0 t ω) > (χ n ω).threshold then 1 else 0
      else fullOpinion c χ X0 B t n ω := rfl

/-- Real-valued recurrence `X^N_n(t + 1) = (1 - B_n(t)) X^N_n(t) + B_n(t) 1_{S^N_n(t) > s_n}` for
`fullOpinion`. -/
theorem opinionVal_fullOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (t : ℕ) (n : Fin N) (ω : Ω) :
    opinionVal (fullOpinion c χ X0 B (t + 1) n ω) =
      (1 - opinionVal (B t n ω)) * opinionVal (fullOpinion c χ X0 B t n ω) +
        opinionVal (B t n ω) *
          (if opinionScore c (χ n ω)
              (empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω)
              (X0 t ω) > (χ n ω).threshold
          then 1 else 0) := by
  rw [fullOpinion_succ]
  rcases fin2_cases (B t n ω) with h0 | h1
  · simp [h0]
  · simp only [h1, ite_true, opinionVal_one, sub_self, zero_mul, zero_add, one_mul]
    split_ifs <;> simp

@[fun_prop] theorem measurable_fullOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (t : ℕ) (n : Fin N) :
    Measurable (fullOpinion c χ X0 B t n) := by
  induction t generalizing n with
  | zero => exact AgentFeatures.measurable_initOpinion.comp (hχ n)
  | succ t ih =>
      have hp := measurable_empiricalCommunityOpinion
        (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) ih
      exact (measurable_const.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
        (measurable_opinionScore c (hχ n) hp (hX0 t))) measurable_const).ite
        (measurableSet_eq_fun (hB t n) measurable_const) (ih n)

/-- Setting all Bernoulli clocks identically equal to `1` recovers `syncFullOpinion`. -/
theorem fullOpinion_const_one {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) :
    fullOpinion c χ X0 (fun _ _ _ ↦ 1) = syncFullOpinion c χ X0 := by
  funext t n ω; induction t generalizing n ω with
  | zero => rfl
  | succ t ih =>
      have heq : fullOpinion c χ X0 (fun _ _ _ ↦ 1) t = syncFullOpinion c χ X0 t := by
        funext i ω'; exact ih i ω'
      simp [fullOpinion_succ, syncFullOpinion_succ, heq]

/-- When the asynchronous clock rate is `h = 1`, `fullOpinion` agrees almost surely at all times
and for all agents with `syncFullOpinion`. -/
theorem ae_fullOpinion_eq_syncFullOpinion_of_h_one {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) (X0 : ℕ → Ω → Fin M₀ → Fin 2)
    (B : ℕ → Fin N → Ω → Fin 2) (hB_meas : ∀ t n, Measurable (B t n))
    (hB_one : ∀ t n, P.real {ω | B t n ω = 1} = 1) :
    ∀ᵐ ω ∂P, ∀ t n, fullOpinion c χ X0 B t n ω = syncFullOpinion c χ X0 t n ω := by
  have hae (p : ℕ × Fin N) : ∀ᵐ ω ∂P, B p.1 p.2 ω = 1 := by
    rw [ae_iff, show {ω | ¬B p.1 p.2 ω = 1} = {ω | B p.1 p.2 ω = 1}ᶜ from rfl,
      prob_compl_eq_one_sub (measurableSet_eq_fun (hB_meas p.1 p.2) measurable_const)]
    have hreal := hB_one p.1 p.2
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
    simp [hreal]
  filter_upwards [ae_all_iff.mpr hae] with ω hω t n
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
      have hemp : empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω =
          empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (syncFullOpinion c χ X0 t) ω := by
        ext k; simp only [empiricalCommunityOpinion_def]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [ih i]
      simp [fullOpinion_succ, syncFullOpinion_succ, hω (t, n), hemp]

/-- General incomplete-information opinion dynamics $\tilde{X}_n(t)$ driven by an arbitrary
approximate community opinion process `Ptilde : ℕ → Fin N → Ω → Fin K → ℝ`. -/
def approxOpinion {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) : ℕ → Fin N → Ω → Fin 2
  | 0, n, ω => (χ n ω).initOpinion
  | t + 1, n, ω =>
      if B t n ω = 1 then
        if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold then 1 else 0
      else approxOpinion c χ X0 B Ptilde t n ω

@[simp, grind =] lemma approxOpinion_zero {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (n : Fin N) (ω : Ω) :
    approxOpinion c χ X0 B Ptilde 0 n ω = (χ n ω).initOpinion := rfl

@[simp, grind =] lemma approxOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    approxOpinion c χ X0 B Ptilde (t + 1) n ω =
      if B t n ω = 1 then
        if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold then 1 else 0
      else approxOpinion c χ X0 B Ptilde t n ω := rfl

/-- Real-valued recurrence for `approxOpinion`. -/
theorem opinionVal_approxOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    opinionVal (approxOpinion c χ X0 B Ptilde (t + 1) n ω) =
      (1 - opinionVal (B t n ω)) * opinionVal (approxOpinion c χ X0 B Ptilde t n ω) +
        opinionVal (B t n ω) *
          (if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold
          then 1 else 0) := by
  rw [approxOpinion_succ]
  rcases fin2_cases (B t n ω) with h0 | h1
  · simp [h0]
  · simp only [h1, ite_true, opinionVal_one, sub_self, zero_mul, zero_add, one_mul]
    split_ifs <;> simp

@[fun_prop] theorem measurable_approxOpinion {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {Ptilde : ℕ → Fin N → Ω → Fin K → ℝ}
    (hχ : ∀ n, Measurable (χ n)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t n, Measurable (B t n)) (hPtilde : ∀ t n, Measurable (Ptilde t n))
    (t : ℕ) (n : Fin N) : Measurable (approxOpinion c χ X0 B Ptilde t n) := by
  induction t generalizing n with
  | zero => exact AgentFeatures.measurable_initOpinion.comp (hχ n)
  | succ t ih =>
      exact (measurable_const.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
        (measurable_opinionScore c (hχ n) (hPtilde t n) (hX0 t))) measurable_const).ite
        (measurableSet_eq_fun (hB t n) measurable_const) (ih n)

/-- Plugging the exact empirical community opinion back into `approxOpinion` recovers
`fullOpinion`. -/
theorem approxOpinion_empiricalCommunityOpinion {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) :
    approxOpinion c χ X0 B
        (fun t _ ω ↦ empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω) =
      fullOpinion c χ X0 B := by
  funext t n ω; induction t generalizing n ω with
  | zero => rfl
  | succ t ih =>
      simp only [approxOpinion_succ, fullOpinion_succ]
      have hsub : approxOpinion c χ X0 B (fun s _ ω' ↦ empiricalCommunityOpinion
          (fun i ω'' ↦ (χ i ω'').community) (fullOpinion c χ X0 B s) ω') t =
          fullOpinion c χ X0 B t := by
        funext i ω'; exact ih i ω'
      rw [hsub]


end OpinionDynamics

end Papers.arxiv_2306_16553
