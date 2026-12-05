module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck, "Improved Approximate Distance
   Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs", arXiv:2307.11677,
   https://arxiv.org/abs/2307.11677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_11677.Defs

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Pivot Sampling and High-Probability Hitting Bounds

This module formalizes the randomized pivot-sampling analysis used in Sections 4 and 5 of
Bilò, Chechik, Choudhary, Cohen, Friedrich, and Schirneck,
*"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs"*
(`arXiv:2307.11677`, `main.tex:487-491, 623-629`).

Each vertex is sampled independently into the pivot set `B` with probability `p = C (log n) / K`
using `Cslib.Probability.PMF.pi` over Bernoulli(`p`) trials (`coinPMF`). Combining:

1. Exact Bernoulli miss probability `(1 - p) ^ |S| ≤ exp (-p |S|)` on each `K`-vicinity `K[v]`,
2. Union bound over all vertices with `|C(v)| > K`, and
3. The multiplicative Chernoff upper tail `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`,

we prove that with high probability (`≥ 1 - n ^ (-c)` for any prescribed `c > 0`), the sampled
pivot set `B` simultaneously has size `O((n / K) log n)` and hits every `K`-closest vicinity
`K[v]` with `|C(v)| > K` — hence hits every ball `B_r(v)` whenever `v ∉ V_r`. As an immediate
probabilistic-method corollary, such a pivot set `B` always exists deterministically.

## Main definitions

* `coinPMF`: Bernoulli(`p`) probability mass function on `Bool`.
* `pivotSamplePMF`: product Bernoulli distribution sampling each vertex independently with
  probability `p`.
* `sampleFinset`: subset of vertices selected by an outcome `ω : V → Bool`.
* `IsGoodPivotSet`: predicate combining the size bound on `B` and the hitting property on all
  large-component `K`-vicinities.

## Main results

* `prob_miss_finset_eq`, `prob_miss_finset_le`: exact and exponential miss probability on `S`.
* `prob_card_sampleFinset_ge_two_mul_le`: Chernoff upper-tail bound on `|B|`.
* `pivotSampling_whp`: for any `c > 0` and `C = 3 (c + 2)`, if `p = C (log n) / K ≤ 1` and
  `1 ≤ K ≤ n` (`n ≥ 2`), the sampled set `B` is good with probability at least `1 - n ^ (-c)`.
* `exists_good_pivot_set`: unconditional deterministic existence of a good pivot set `B` of size
  at most `18 (n / K) log n` for every `n ≥ 2` and `1 ≤ K ≤ n`.
* `exists_pivot_in_metricBall_of_not_small`: any good pivot set gives a pivot `p ∈ B` at
  distance `≤ r` from every `v ∉ V_r`.
-/

public section

namespace Papers.arxiv_2307_11677

open SimpleGraph
open scoped NNReal ENNReal

section BernoulliSampling

/-- Bernoulli(`p`) probability mass function on `Bool`, giving `true` probability `p` and `false`
probability `1 - p`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞), by
    have hsum : (∑ b : Bool, if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

lemma coinPMF_true (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp true = (p : ℝ≥0∞) := by
  rfl

lemma coinPMF_false (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  rfl

lemma coinPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) : (coinPMF p hp true).toReal = (p : ℝ) := by
  rw [coinPMF_true, ENNReal.coe_toReal]

lemma coinPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (coinPMF p hp false).toReal = 1 - (p : ℝ) := by
  rw [coinPMF_false, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

variable {V : Type*} [Fintype V]

/-- Independent Bernoulli(`p`) sampling of vertices into the pivot set. -/
noncomputable def pivotSamplePMF (p : ℝ≥0) (hp : p ≤ 1) : PMF (V → Bool) :=
  Cslib.Probability.PMF.pi fun _ : V => coinPMF p hp

/-- The finset of vertices selected as pivots by a sample `ω : V → Bool`. -/
def sampleFinset (ω : V → Bool) : Finset V :=
  Finset.univ.filter fun v => ω v = true

lemma mem_sampleFinset_iff {ω : V → Bool} {v : V} :
    v ∈ sampleFinset ω ↔ ω v = true := by
  simp [sampleFinset]

/-- Real mass of an outcome under `pivotSamplePMF` factors as the product of coin probabilities. -/
lemma pivotSamplePMF_apply_toReal (p : ℝ≥0) (hp : p ≤ 1) (ω : V → Bool) :
    (pivotSamplePMF p hp ω).toReal = ∏ v : V, (coinPMF p hp (ω v)).toReal := by
  rw [pivotSamplePMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- Exact probability that a fixed finset `S` misses the sampled pivot set equals `(1 - p) ^ |S|`.
-/
theorem prob_miss_finset_eq (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) :
    ((pivotSamplePMF p hp).toOuterMeasure {ω : V → Bool | ∀ v ∈ S, ω v = false}).toReal =
      (1 - (p : ℝ)) ^ S.card := by
  classical
  let f : V → Bool → ℝ := fun v b =>
    if v ∈ S then (if b = false then (coinPMF p hp b).toReal else 0)
    else (coinPMF p hp b).toReal
  have hstep1 :
      ((pivotSamplePMF p hp).toOuterMeasure {ω : V → Bool | ∀ v ∈ S, ω v = false}).toReal =
      ∑ ω : V → Bool, ∏ v : V, f v (ω v) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with hω
    · rw [pivotSamplePMF_apply_toReal]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S
      · simp [f, hv, hω v hv]
      · simp [f, hv]
    · simp only [Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨v₀, hv₀S, hv₀_ne⟩ := hω
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp [f, hv₀S, hv₀_ne]
  calc _ = ∑ ω : V → Bool, ∏ v : V, f v (ω v) := hstep1
    _ = ∏ v : V, ∑ b : Bool, f v b := (Fintype.prod_sum f).symm
    _ = ∏ v : V, if v ∈ S then (1 - (p : ℝ)) else 1 := by
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases hv : v ∈ S
        · simp [f, hv, coinPMF_false_toReal]
        · simp [f, hv, coinPMF_true_toReal, coinPMF_false_toReal]
    _ = (1 - (p : ℝ)) ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        simp

/-- Probability that a fixed finset `S` misses the sampled pivot set is at most `exp (-p * |S|)`.
-/
theorem prob_miss_finset_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) :
    ((pivotSamplePMF p hp).toOuterMeasure {ω : V → Bool | ∀ v ∈ S, ω v = false}).toReal ≤
      Real.exp (-(p : ℝ) * S.card) := by
  rw [prob_miss_finset_eq]
  have h0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp)
  have h1 : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    have := Real.add_one_le_exp (-(p : ℝ))
    linarith
  calc (1 - (p : ℝ)) ^ S.card
      ≤ (Real.exp (-(p : ℝ))) ^ S.card := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-(p : ℝ) * S.card) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- Multiplicative Chernoff upper-tail bound on the size of the sampled pivot set `B`:
`Pr[|B| ≥ 2 n p] ≤ exp (-n p / 3)` (via `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`).
-/
theorem prob_card_sampleFinset_ge_two_mul_le (p : ℝ≥0) (hp : p ≤ 1) :
    ((pivotSamplePMF p hp).toOuterMeasure
      {ω : V → Bool | 2 * ((Fintype.card V : ℝ) * p) ≤ ((sampleFinset ω).card : ℝ)}).toReal ≤
      Real.exp (-((Fintype.card V : ℝ) * p) / 3) := by
  let score : V → Bool → ℝ := fun _ b => if b = true then 1 else 0
  have hscore : ∀ (v : V) (b : Bool),
      b ∈ (coinPMF p hp).support → score v b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : ∑ _v : V, ∑ b : Bool, (coinPMF p hp b).toReal * score _v b ≤
      (Fintype.card V : ℝ) * p := by
    have hinner : ∀ v : V,
        ∑ b : Bool, (coinPMF p hp b).toReal * score v b = (p : ℝ) := fun _ => by
      simp [score, coinPMF_true_toReal]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_rfl]
  have hsum_eq : ∀ ω : V → Bool,
      ((sampleFinset ω).card : ℝ) = ∑ v : V, score v (ω v) := fun ω => by
    simp [sampleFinset, score, Finset.sum_boole]
  have hevent : {ω : V → Bool | 2 * ((Fintype.card V : ℝ) * p) ≤ ((sampleFinset ω).card : ℝ)} =
      {ω : V → Bool | (1 + (1 : ℝ)) * ((Fintype.card V : ℝ) * p) ≤ ∑ v : V, score v (ω v)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum_eq ω]
    norm_num
  rw [hevent, pivotSamplePMF]
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (fun _ : V => coinPMF p hp) score hscore hmean (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  convert hch using 2
  ring

private lemma toOuterMeasure_toReal_union_le {α : Type*} (μ : PMF α) (A B : Set α) :
    (μ.toOuterMeasure (A ∪ B)).toReal ≤
      (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
  have hsub := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) A B
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ A,
     Cslib.Probability.PMF.toOuterMeasure_ne_top μ B⟩) hsub
  rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ A)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top μ B)] at hle

private lemma toOuterMeasure_toReal_biUnion_finset_le {α β : Type*} (μ : PMF α)
    (I : Finset β) (E : β → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ I, E i)).toReal ≤ ∑ i ∈ I, (μ.toOuterMeasure (E i)).toReal := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := toOuterMeasure_toReal_union_le μ (E a) (⋃ i ∈ s, E i)
    linarith

/-- A pivot set `B` is good for parameter `K`, vicinity map `K_map`, and constant `M` if
`|B| ≤ M * (n / K) * log n` and `B` hits every `K_map v` whose connected component has more than
`K` vertices. -/
def IsGoodPivotSet (G : SimpleGraph V) (K : ℕ) (K_map : V → Finset V) (M : ℝ)
    (B : Finset V) : Prop :=
  (B.card : ℝ) ≤ M * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K ∧
  ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ K_map v, u ∈ B

lemma IsGoodPivotSet.intro {G : SimpleGraph V} {K : ℕ} {K_map : V → Finset V} {M : ℝ}
    {B : Finset V}
    (hcard : (B.card : ℝ) ≤ M * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K)
    (hhits : ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ K_map v, u ∈ B) :
    IsGoodPivotSet G K K_map M B :=
  ⟨hcard, hhits⟩

lemma IsGoodPivotSet.card_le {G : SimpleGraph V} {K : ℕ} {K_map : V → Finset V} {M : ℝ}
    {B : Finset V} (h : IsGoodPivotSet G K K_map M B) :
    (B.card : ℝ) ≤ M * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K :=
  h.1

lemma IsGoodPivotSet.hits_large {G : SimpleGraph V} {K : ℕ} {K_map : V → Finset V} {M : ℝ}
    {B : Finset V} (h : IsGoodPivotSet G K K_map M B) {v : V}
    (hv : K < (reachableFinset G v).card) : ∃ u ∈ K_map v, u ∈ B :=
  h.2 v hv

/-- **High-probability pivot sampling (`main.tex:487-491, 623-629`)**:
When `n = |V| ≥ 2`, `1 ≤ K ≤ n`, `c > 0`, `C = 3 * (c + 2)`, and `p = C (log n) / K ≤ 1`,
independent Bernoulli(`p`) sampling produces a good pivot set (of size `≤ 2 C (n / K) log n`
hitting all large-component `K`-vicinities) with probability at least `1 - n ^ (-c)`. -/
theorem pivotSampling_whp {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    {K_map : V → Finset V} (hK_closest : ∀ v, IsKClosest G w K v (K_map v))
    (hn : 2 ≤ Fintype.card V) (hK_pos : 1 ≤ K) (hK_le : K ≤ Fintype.card V)
    {c : ℝ} (hc : 0 < c)
    (hp_le : 3 * (c + 2) * Real.log (Fintype.card V) / K ≤ 1) :
    let C : ℝ := 3 * (c + 2)
    let p_real : ℝ := C * Real.log (Fintype.card V) / K
    have hp_nn : 0 ≤ p_real := by
      have : 0 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn)
      positivity
    let p : ℝ≥0 := ⟨p_real, hp_nn⟩
    have hp1 : p ≤ 1 := by exact_mod_cast hp_le
    1 - (Fintype.card V : ℝ) ^ (-c) ≤
      ((pivotSamplePMF p hp1).toOuterMeasure
        {ω : V → Bool | IsGoodPivotSet G K K_map (2 * C) (sampleFinset ω)}).toReal := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_leR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hK_le
  set C : ℝ := 3 * (c + 2)
  set p_real : ℝ := C * Real.log (n : ℝ) / K
  have hp_nn : 0 ≤ p_real := by positivity
  set p : ℝ≥0 := ⟨p_real, hp_nn⟩
  have hp1 : p ≤ 1 := by exact_mod_cast hp_le
  let Good : Set (V → Bool) := {ω | IsGoodPivotSet G K K_map (2 * C) (sampleFinset ω)}
  let BadSize : Set (V → Bool) := {ω | 2 * ((n : ℝ) * (p : ℝ)) ≤ ((sampleFinset ω).card : ℝ)}
  let Large : Finset V := Finset.univ.filter fun v => K < (reachableFinset G v).card
  let BadHit : V → Set (V → Bool) := fun v => {ω | ∀ u ∈ K_map v, ω u = false}
  have hcompl_sub : Goodᶜ ⊆ BadSize ∪ ⋃ v ∈ Large, BadHit v := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    apply hω
    refine ⟨?_, ?_⟩
    · have hlt : ((sampleFinset ω).card : ℝ) < 2 * ((n : ℝ) * (p : ℝ)) :=
        lt_of_not_ge hnot.1
      have hmul_eq : 2 * ((n : ℝ) * (p : ℝ)) = 2 * C * (n : ℝ) * Real.log (n : ℝ) / K := by
        change 2 * ((n : ℝ) * (C * Real.log (n : ℝ) / K)) = _
        ring
      linarith
    · intro v hv_large
      have hv_mem : v ∈ Large := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_large⟩
      have hnot_hit : ¬(∀ u ∈ K_map v, ω u = false) := hnot.2 v hv_mem
      push Not at hnot_hit
      obtain ⟨u, huK, hu_ne⟩ := hnot_hit
      have hu_true : ω u = true := by cases h : ω u <;> simp_all
      exact ⟨u, huK, mem_sampleFinset_iff.mpr hu_true⟩
  have hBadSize : ((pivotSamplePMF p hp1).toOuterMeasure BadSize).toReal ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
    have hch := prob_card_sampleFinset_ge_two_mul_le (V := V) p hp1
    have hnp_ge : C * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
      change C * Real.log (n : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ) / K)
      rw [mul_div_assoc', le_div_iff₀ hK_posR]
      have hC_pos : 0 ≤ C * Real.log (n : ℝ) := by positivity
      nlinarith
    have hexp1 : Real.exp (-((n : ℝ) * (p : ℝ)) / 3) ≤ Real.exp (-(c + 2) * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [C] at hnp_ge
      linarith
    have hrpow : Real.exp (-(c + 2) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(c + 2)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have hhalf : (n : ℝ) ^ (-(c + 2)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
      have hsplit : (n : ℝ) ^ (-(c + 2)) = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      rw [hsplit]
      have hpow2 : (n : ℝ) ^ (-2 : ℝ) ≤ (1 / 2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          Real.rpow_natCast]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn2
      exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hn_pos.le _)
    exact (hch.trans hexp1).trans (hrpow.le.trans hhalf)
  have hBadHit : ((pivotSamplePMF p hp1).toOuterMeasure (⋃ v ∈ Large, BadHit v)).toReal ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
    have hunion := toOuterMeasure_toReal_biUnion_finset_le (pivotSamplePMF p hp1) Large BadHit
    have hterm : ∀ v ∈ Large,
        ((pivotSamplePMF p hp1).toOuterMeasure (BadHit v)).toReal ≤ (n : ℝ) ^ (-C) := by
      intro v hv
      have hv_large : K < (reachableFinset G v).card := (Finset.mem_filter.mp hv).2
      have hKv_card : (K_map v).card = K := by
        rw [(hK_closest v).card_eq, min_eq_left hv_large.le]
      have hle := prob_miss_finset_le p hp1 (K_map v)
      rw [hKv_card] at hle
      have hprod : -((p : ℝ)) * (K : ℝ) = -C * Real.log (n : ℝ) := by
        change -(C * Real.log (n : ℝ) / K) * K = -C * Real.log (n : ℝ)
        field_simp [hK_posR.ne']
      rw [hprod, show -C * Real.log (n : ℝ) = Real.log (n : ℝ) * (-C) by ring,
        ← Real.rpow_def_of_pos hn_pos] at hle
      exact hle
    have hsum_le : ∑ v ∈ Large, ((pivotSamplePMF p hp1).toOuterMeasure (BadHit v)).toReal ≤
        (n : ℝ) * (n : ℝ) ^ (-C) := by
      calc ∑ v ∈ Large, ((pivotSamplePMF p hp1).toOuterMeasure (BadHit v)).toReal
          ≤ ∑ _v ∈ Large, (n : ℝ) ^ (-C) := Finset.sum_le_sum hterm
        _ = (Large.card : ℝ) * (n : ℝ) ^ (-C) := by simp
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-C) := by
            gcongr
            exact_mod_cast Large.card_le_univ
    have hcombine : (n : ℝ) * (n : ℝ) ^ (-C) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by
      have h1 : (n : ℝ) * (n : ℝ) ^ (-C) = (n : ℝ) ^ (1 - C) := by
        calc (n : ℝ) * (n : ℝ) ^ (-C)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-C) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-C)) := (Real.rpow_add hn_pos 1 (-C)).symm
          _ = (n : ℝ) ^ (1 - C) := by ring_nf
      rw [h1]
      have h2 : (n : ℝ) ^ (1 - C) ≤ (n : ℝ) ^ (-(c + 1)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        dsimp only [C]
        linarith
      have h3 : (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      have h4 : (n : ℝ) ^ (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn_ge2
      calc (n : ℝ) ^ (1 - C)
          ≤ (n : ℝ) ^ (-(c + 1)) := h2
        _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-c) := h3
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hn_pos.le _)
    exact (hunion.trans hsum_le).trans hcombine
  have hcompl_le : ((pivotSamplePMF p hp1).toOuterMeasure Goodᶜ).toReal ≤ (n : ℝ) ^ (-c) := by
    have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (pivotSamplePMF p hp1) hcompl_sub
    have h2 := toOuterMeasure_toReal_union_le (pivotSamplePMF p hp1) BadSize
      (⋃ v ∈ Large, BadHit v)
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (pivotSamplePMF p hp1) Good
  linarith

/-- **Deterministic existence of a good pivot set** (probabilistic-method corollary of
`pivotSampling_whp`): for every finite graph on `n ≥ 2` vertices and every `1 ≤ K ≤ n`, there
exists a pivot set `B : Finset V` of size `≤ 18 (n / K) log n` that hits every `K`-closest
vicinity `K[v]` with `|C(v)| > K`. -/
theorem exists_good_pivot_set {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    {K_map : V → Finset V} (hK_closest : ∀ v, IsKClosest G w K v (K_map v))
    (hn : 2 ≤ Fintype.card V) (hK_pos : 1 ≤ K) (hK_le : K ≤ Fintype.card V) :
    ∃ B : Finset V, IsGoodPivotSet G K K_map 18 B := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hp : 9 * Real.log (n : ℝ) / K ≤ 1
  · have hp' : 3 * ((1 : ℝ) + 2) * Real.log (n : ℝ) / K ≤ 1 := by linarith
    have hwhp := pivotSampling_whp hK_closest hn hK_pos hK_le (c := 1) zero_lt_one hp'
    set p_real : ℝ := 3 * ((1 : ℝ) + 2) * Real.log (n : ℝ) / K
    have hp_nn : 0 ≤ p_real := by
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      positivity
    set p : ℝ≥0 := ⟨p_real, hp_nn⟩
    have hp1 : p ≤ 1 := by exact_mod_cast hp'
    have hpos_rhs : (0 : ℝ) < 1 - (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, inv_eq_one_div]
      have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn_ge2
      linarith
    have hpos : 0 < ((pivotSamplePMF p hp1).toOuterMeasure
        {ω : V → Bool | IsGoodPivotSet G K K_map (2 * (3 * (1 + 2))) (sampleFinset ω)}).toReal :=
      lt_of_lt_of_le hpos_rhs hwhp
    obtain ⟨ω, hω_good, -⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
    refine ⟨sampleFinset ω, ?_⟩
    simpa [show (2 : ℝ) * (3 * (1 + 2)) = 18 by norm_num] using hω_good
  · push Not at hp
    refine ⟨Finset.univ, ?_, ?_⟩
    · simp only [Finset.card_univ]
      have h18 : (1 : ℝ) ≤ 18 * Real.log (n : ℝ) / K := by
        have h2 : 18 * Real.log (n : ℝ) / K = 2 * (9 * Real.log (n : ℝ) / K) := by ring
        linarith
      have h2 : (n : ℝ) * 1 ≤ (n : ℝ) * (18 * Real.log (n : ℝ) / K) :=
        mul_le_mul_of_nonneg_left h18 hn_pos.le
      have h3 : (n : ℝ) * (18 * Real.log (n : ℝ) / K) =
          18 * (n : ℝ) * Real.log (n : ℝ) / K := by ring
      linarith
    · intro v hv_large
      have hcard_pos : 0 < (K_map v).card := by
        rw [(hK_closest v).card_eq, min_eq_left hv_large.le]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨u, hu, Finset.mem_univ u⟩

/-- Key consequence of `IsGoodPivotSet`: for every vertex `v ∉ V_r`, there is a pivot `p ∈ B`
within distance `r` of `v` (so `d(v, p(v)) ≤ r`). -/
theorem exists_pivot_in_metricBall_of_not_small {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {K : ℕ} {K_map : V → Finset V} {M : ℝ} {B : Finset V}
    (hK_closest : ∀ v, IsKClosest G w K v (K_map v))
    (hB : IsGoodPivotSet G K K_map M B)
    {v : V} {r : ℝ} (hnot : ¬IsSmallBallVertex G w K_map r v) :
    ∃ p ∈ B, G.Reachable v p ∧ SimpleGraph.vertexDist G w v p ≤ r := by
  obtain ⟨hsub, hlarge, _⟩ := isKClosest_subset_metricBall_of_not_small (hK_closest v) hnot
  obtain ⟨p, hpK, hpB⟩ := hB.hits_large hlarge
  have hp_ball := mem_metricBall_iff.mp (hsub hpK)
  exact ⟨p, hpB, hp_ball.1, hp_ball.2⟩

end BernoulliSampling

end Papers.arxiv_2307_11677
