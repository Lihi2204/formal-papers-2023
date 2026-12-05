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

public import Papers.arxiv_2306_16553.EmpiricalConcentration

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Macro-Scale Global Approximation Error Bounds and Contracting Corollaries

This module proves the macro-scale global error estimates of Theorem 3.2 (`\label{theo-glob}`,
`\label{theo-disc}`), the Appendix A.2 recurrence and fresh-sample law-invariance proof
(`\label{proof:theo-glob}`), and the uniform-in-time contracting corollaries of Remark 3.1
($K_\phi < 1$) for `arXiv:2306.16553v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».geomGrowthFactor`, `Papers.«arxiv-2306.16553».geomGrowthFactor_one`,
  `Papers.«arxiv-2306.16553».geomGrowthFactor_of_ne_one`,
  `Papers.«arxiv-2306.16553».mul_geomGrowthFactor_async_le`,
  `Papers.«arxiv-2306.16553».le_geomGrowthFactor_mul_of_rec`: geometric growth factor and
  asynchronous-to-synchronous comparison.
* `Papers.«arxiv-2306.16553».abs_opinionVal_approxOpinion_sub_fullOpinion_succ`,
  `Papers.«arxiv-2306.16553».globalError_approxOpinion_succ_eq`,
  `Papers.«arxiv-2306.16553».scoreDiff_sum_eq_l1_empiricalInfluence`: Appendix A.2 clock step,
  expectation recurrence, and monotonicity identity.
* `Papers.«arxiv-2306.16553».globalError_commonSampleApprox_succ_le`,
  `Papers.«arxiv-2306.16553».globalError_indepSampleApprox_succ_le`,
  `Papers.«arxiv-2306.16553».globalError_mkvApprox_succ_le`: one-step recurrences.
* `Papers.«arxiv-2306.16553».globalError_le_geomGrowthFactor_mul`,
  `Papers.«arxiv-2306.16553».globalError_commonSampleApprox_le` (`_le_of_two_le`, `_one_le`),
  `Papers.«arxiv-2306.16553».globalError_indepSampleApprox_le` (`_le_of_two_le`, `_one_le`),
  `Papers.«arxiv-2306.16553».globalError_mkvApprox_le` (`_le_of_two_le`, `_one_le`): Theorem 3.2
  macro-scale global error bounds.
* `Papers.«arxiv-2306.16553».integral_l1Dist_empirical_mkvPublicOpinion_le_of_lt_one`,
  `Papers.«arxiv-2306.16553».integral_l1Dist_commonSampleApprox_mkvPublicOpinion_le_of_lt_one`,
  `Papers.«arxiv-2306.16553».integral_l1Dist_indepSampleApprox_mkvPublicOpinion_le_of_lt_one`:
  Remark 3.1 uniform-in-$T$ $\ell_1$ bounds when $K_\phi < 1$.

## Source correspondence

* Section 3, Theorem 3.2 (`\label{theo-glob}`, `\label{theo-disc}`, lines 784--807) and
  Remark 3.1 (lines 822--852).
* Appendix A.2 (`\label{proof:theo-glob}`, lines 1939--2052): one-step global error recurrence
  and fresh-survey law invariance.

## Formalization notes

* In Appendix A.2 (lines 1999, 2003--2007, 2045, 2049) of `arXiv:2306.16553v1`, substituting
  the unadjusted $1 / 2$ local error constant from Theorem 3.1 yields $K_\phi \sqrt{K} /
  (2 \sqrt{N})$ and $K_\phi \sqrt{K} / (2 \sqrt{M})$ in the intermediate display bounds
  (leaving the $O(\cdot)$ statement of Theorem 3.2 unaffected), and line 2049 writes $t + 1$ on
  the left-hand side with exponent $t$ on the right-hand side. Both the exact $K = 1$ constant
  with $1 / 2$ and the sharp repaired $K \ge 2$ and general-$K$ bounds at horizon $T$ are
  proved below.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Geometric growth factor and discrete Gronwall comparison -/

section GeomGrowthFactor

/-- Geometric growth factor $\sum_{s=0}^{T-1} K_\phi^s$, equal to $(K_\phi^T - 1) / (K_\phi - 1)$
when $K_\phi \ne 1$ and to $T$ when $K_\phi = 1$ (Theorem 3.2, line 804). -/
def geomGrowthFactor (K_φ : ℝ) (T : ℕ) : ℝ := ∑ s ∈ Finset.range T, K_φ ^ s

lemma geomGrowthFactor_def (K_φ : ℝ) (T : ℕ) :
    geomGrowthFactor K_φ T = ∑ s ∈ Finset.range T, K_φ ^ s := by rfl

@[simp, grind =] lemma geomGrowthFactor_zero (K_φ : ℝ) :
    geomGrowthFactor K_φ 0 = 0 := by simp [geomGrowthFactor_def]

lemma geomGrowthFactor_succ (K_φ : ℝ) (T : ℕ) :
    geomGrowthFactor K_φ (T + 1) = K_φ * geomGrowthFactor K_φ T + 1 := by
  rw [geomGrowthFactor_def, Finset.sum_range_succ', geomGrowthFactor_def, Finset.mul_sum]
  simp [pow_succ']

@[simp, grind =] theorem geomGrowthFactor_one (T : ℕ) :
    geomGrowthFactor 1 T = T := by simp [geomGrowthFactor_def]

/-- Closed-form ratio $(K_\phi^T - 1) / (K_\phi - 1)$ for `geomGrowthFactor` when `K_φ ≠ 1`. -/
theorem geomGrowthFactor_of_ne_one {K_φ : ℝ} (hK : K_φ ≠ 1) (T : ℕ) :
    geomGrowthFactor K_φ T = (K_φ ^ T - 1) / (K_φ - 1) := by
  rw [geomGrowthFactor_def, geom_sum_eq hK T]

theorem geomGrowthFactor_nonneg {K_φ : ℝ} (hK : 0 ≤ K_φ) (T : ℕ) :
    0 ≤ geomGrowthFactor K_φ T := by
  rw [geomGrowthFactor_def]; exact Finset.sum_nonneg fun s _ ↦ pow_nonneg hK s

/-- Uniform-in-$T$ upper bound $(1 - K_\phi)^{-1}$ on `geomGrowthFactor K_φ T` when
$0 \le K_\phi < 1$. -/
theorem geomGrowthFactor_le_inv_one_sub {K_φ : ℝ} (hK0 : 0 ≤ K_φ) (hK1 : K_φ < 1) (T : ℕ) :
    geomGrowthFactor K_φ T ≤ (1 - K_φ)⁻¹ := by
  rw [geomGrowthFactor_of_ne_one hK1.ne]
  have hpos : 0 < 1 - K_φ := sub_pos.mpr hK1
  have hrew : (K_φ ^ T - 1) / (K_φ - 1) = (1 - K_φ ^ T) / (1 - K_φ) := by
    field_simp [hpos.ne', sub_ne_zero.mpr hK1.ne]; ring
  rw [hrew, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hK0 T]) hpos.le

/-- Asynchronous-to-synchronous geometric growth comparison (Appendix A.2, lines 2003--2007):
for $h \in (0, 1]$ and $K_\phi \ge 0$,
$h \sum_{s=0}^{T-1} (1 - h + h K_\phi)^s \le \sum_{s=0}^{T-1} K_\phi^s$. -/
theorem mul_geomGrowthFactor_async_le {h K_φ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hK : 0 ≤ K_φ) (T : ℕ) :
    h * geomGrowthFactor (1 - h + h * K_φ) T ≤ geomGrowthFactor K_φ T := by
  let q : ℝ := 1 - h + h * K_φ
  rcases lt_trichotomy K_φ 1 with hlt | rfl | hgt
  · have h1K : 0 < 1 - K_φ := sub_pos.mpr hlt
    have hKq : K_φ ≤ q := by have : q - K_φ = (1 - h) * (1 - K_φ) := by dsimp [q]; ring
                             nlinarith
    have hq1 : q < 1 := by have : 1 - q = h * (1 - K_φ) := by dsimp [q]; ring
                           linarith [mul_pos hh0 h1K]
    have hpow : K_φ ^ T ≤ q ^ T := pow_le_pow_left₀ hK hKq T
    rw [geomGrowthFactor_of_ne_one hq1.ne, geomGrowthFactor_of_ne_one hlt.ne]
    have hlhs : h * ((q ^ T - 1) / (q - 1)) = (1 - q ^ T) / (1 - K_φ) := by
      have hq_sub : q - 1 = -h * (1 - K_φ) := by dsimp [q]; ring
      rw [hq_sub]; field_simp [hh0.ne', h1K.ne']; ring
    have hrhs : (K_φ ^ T - 1) / (K_φ - 1) = (1 - K_φ ^ T) / (1 - K_φ) := by
      field_simp [h1K.ne', sub_ne_zero.mpr hlt.ne]; ring
    rw [hlhs, hrhs]; exact div_le_div_of_nonneg_right (by linarith) h1K.le
  · rw [show 1 - h + h * 1 = (1 : ℝ) by ring, geomGrowthFactor_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  · have hK1 : 0 < K_φ - 1 := sub_pos.mpr hgt
    have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
    have hqK : q ≤ K_φ := by have : K_φ - q = (1 - h) * (K_φ - 1) := by dsimp [q]; ring
                             nlinarith
    have h1q : 1 < q := by have : q - 1 = h * (K_φ - 1) := by dsimp [q]; ring
                           linarith [mul_pos hh0 hK1]
    have hpow : q ^ T ≤ K_φ ^ T := pow_le_pow_left₀ hq0 hqK T
    rw [geomGrowthFactor_of_ne_one h1q.ne', geomGrowthFactor_of_ne_one hgt.ne']
    have hlhs : h * ((q ^ T - 1) / (q - 1)) = (q ^ T - 1) / (K_φ - 1) := by
      have hq_sub : q - 1 = h * (K_φ - 1) := by dsimp [q]; ring
      rw [hq_sub]; field_simp [hh0.ne', hK1.ne']
    rw [hlhs]; exact div_le_div_of_nonneg_right (by linarith) hK1.le

/-- Discrete affine recurrence bound: if $e_0 \le 0$ and $e_{t+1} \le \alpha e_t + \beta$ with
$\alpha \ge 0$, then $e_T \le (\sum_{s=0}^{T-1} \alpha^s) \beta$. -/
theorem le_geomGrowthFactor_mul_of_rec {e : ℕ → ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (he0 : e 0 ≤ 0) (hrec : ∀ t, e (t + 1) ≤ α * e t + β) (T : ℕ) :
    e T ≤ geomGrowthFactor α T * β := by
  induction T with
  | zero => simpa using he0
  | succ t ih =>
      calc e (t + 1) ≤ α * e t + β := hrec t
        _ ≤ α * (geomGrowthFactor α t * β) + β :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih hα) β
        _ = geomGrowthFactor α (t + 1) * β := by rw [geomGrowthFactor_succ]; ring

end GeomGrowthFactor

/-! ### Appendix A.2 one-step recurrence and fresh-sample law invariance -/

section OneStepRecurrence

private lemma fin2_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma measurable_scoreDiff {α : Type*} [MeasurableSpace α] {K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {f : α → AgentFeatures K M₀} (hf : Measurable f)
    {p q : α → Fin K → ℝ} (hp : Measurable p) (hq : Measurable q)
    {x0 : α → Fin M₀ → Fin 2} (hx0 : Measurable x0) :
    Measurable fun a ↦
      |(if opinionScore c (f a) (p a) (x0 a) > (f a).threshold then (1 : ℝ) else 0) -
        (if opinionScore c (f a) (q a) (x0 a) > (f a).threshold then 1 else 0)| :=
  continuous_abs.measurable.comp
    ((Measurable.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp hf)
        (measurable_opinionScore c hf hp hx0)) measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp hf)
        (measurable_opinionScore c hf hq hx0)) measurable_const measurable_const))

private lemma integrable_scoreDiff {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    {f : Ω → AgentFeatures K M₀} (hf : Measurable f) {p q : Ω → Fin K → ℝ} (hp : Measurable p)
    (hq : Measurable q) {x0 : Ω → Fin M₀ → Fin 2} (hx0 : Measurable x0) :
    Integrable (fun ω ↦
      |(if opinionScore c (f ω) (p ω) (x0 ω) > (f ω).threshold then (1 : ℝ) else 0) -
        (if opinionScore c (f ω) (q ω) (x0 ω) > (f ω).threshold then 1 else 0)|) P :=
  Integrable.of_bound (measurable_scoreDiff c hf hp hq hx0).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; split_ifs <;> norm_num)

private lemma measurable_sampleOpin_on {α : Type*} [MeasurableSpace α] {N K M₀ : ℕ}
    (M' : ℕ) {S : α → Finset (Fin N)} (hS : Measurable S)
    {χ_q : α → Fin N → AgentFeatures K M₀} (hχ : Measurable χ_q)
    {X_q : α → Fin N → Fin 2} (hX : Measurable X_q) :
    Measurable fun a (k : Fin K) ↦ (M' : ℝ)⁻¹ * ∑ i : Fin N, if i ∈ S a then
      (if (χ_q a i).community = k then opinionVal (X_q a i) else 0) else 0 :=
  measurable_pi_iff.mpr fun k ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite ((measurableSet_mem_finset i).preimage hS)
      (Measurable.ite (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
          ((measurable_pi_apply i).comp hχ)) (measurable_const (a := k)))
        (measurable_opinionVal.comp ((measurable_pi_apply i).comp hX)) measurable_const)
      measurable_const)

private lemma measurable_empOpin_on {α : Type*} [MeasurableSpace α] {N K M₀ : ℕ}
    {χ_q : α → Fin N → AgentFeatures K M₀} (hχ : Measurable χ_q)
    {X_q : α → Fin N → Fin 2} (hX : Measurable X_q) :
    Measurable fun a (k : Fin K) ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      if (χ_q a i).community = k then opinionVal (X_q a i) else 0 :=
  measurable_pi_iff.mpr fun k ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_eq_fun (AgentFeatures.measurable_community.comp
        ((measurable_pi_apply i).comp hχ)) (measurable_const (a := k)))
      (measurable_opinionVal.comp ((measurable_pi_apply i).comp hX)) measurable_const)

/-- When `Xtilde` shares the initial opinions of `fullOpinion`, the global error at $T = 0$
vanishes. -/
theorem globalError_zero_of_init_eq {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Xtilde : ℕ → Fin N → Ω → Fin 2) (hinit : ∀ n ω, Xtilde 0 n ω = (χ n ω).initOpinion) :
    globalError P (fullOpinion c χ X0 B) Xtilde 0 = 0 := by simp [globalError_def, hinit]

/-- Pointwise clock decomposition of individual opinion discrepancies (Appendix A.2, line 1961):
$|\tilde{X}_n(t+1) - X^N_n(t+1)| = (1 - B_n(t)) |\tilde{X}_n(t) - X^N_n(t)| +
B_n(t) |\mathbf{1}_{\tilde{S}_n(t) > s_n} - \mathbf{1}_{S^N_n(t) > s_n}|$. -/
theorem abs_opinionVal_approxOpinion_sub_fullOpinion_succ {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    |opinionVal (approxOpinion c χ X0 B Ptilde (t + 1) n ω) -
        opinionVal (fullOpinion c χ X0 B (t + 1) n ω)| =
      (1 - opinionVal (B t n ω)) *
          |opinionVal (approxOpinion c χ X0 B Ptilde t n ω) -
            opinionVal (fullOpinion c χ X0 B t n ω)| +
        opinionVal (B t n ω) *
          |(if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold
              then (1 : ℝ) else 0) -
            (if opinionScore c (χ n ω)
                (empiricalCommunityOpinion
                  (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω)
                (X0 t ω) > (χ n ω).threshold then 1 else 0)| := by
  rw [approxOpinion_succ, fullOpinion_succ]
  rcases fin2_zero_or_one (B t n ω) with h0 | h1
  · simp [h0]
  · simp only [h1, ite_true, opinionVal_one, sub_self, zero_mul, zero_add, one_mul]
    congr 1; split_ifs <;> simp

private lemma integral_opinionVal_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → Fin 2} (hb : Measurable b)
    {h : ℝ} (hprob : P.real {ω | b ω = 1} = h) :
    (∫ ω, opinionVal (b ω) ∂P = h) ∧ (∫ ω, (1 - opinionVal (b ω)) ∂P = 1 - h) := by
  have hm1 : MeasurableSet {ω | b ω = 1} := measurableSet_eq_fun hb measurable_const
  have hind : (fun ω ↦ opinionVal (b ω)) = {ω | b ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases fin2_zero_or_one (b ω) with h0 | h1 <;>
      [simp [Set.indicator, h0]; simp [Set.indicator, h1]]
  have hint_b : Integrable (fun ω ↦ opinionVal (b ω)) P := by
    rw [hind]; exact (integrable_const (1 : ℝ)).indicator hm1
  have h1 : ∫ ω, opinionVal (b ω) ∂P = h := by
    rw [hind, integral_indicator_const _ hm1, smul_eq_mul, mul_one, hprob]
  refine ⟨h1, ?_⟩
  rw [integral_sub (integrable_const 1) hint_b, integral_const, probReal_univ, smul_eq_mul,
    one_mul, h1]

/-- Expectation step for `globalError` at time `t + 1` when each agent's Bernoulli clock `B t n`
is independent of the current state and threshold-exceedance pair (Appendix A.2, lines 1967,
2031--2034). -/
theorem globalError_approxOpinion_succ_eq {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {Ptilde : ℕ → Fin N → Ω → Fin K → ℝ} {t : ℕ}
    (hχ : ∀ i, Measurable (χ i)) (hX0 : ∀ s, Measurable (X0 s))
    (hB : ∀ s i, Measurable (B s i)) (hPtilde : ∀ s i, Measurable (Ptilde s i))
    (hB_prob : ∀ n, P.real {ω | B t n ω = 1} = h)
    (hind : ∀ n : Fin N, IndepFun (B t n)
      (fun ω ↦ (|opinionVal (approxOpinion c χ X0 B Ptilde t n ω) -
          opinionVal (fullOpinion c χ X0 B t n ω)|,
        |(if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold
            then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω)
              (empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω)
              (X0 t ω) > (χ n ω).threshold then 1 else 0)|)) P) :
    globalError P (fullOpinion c χ X0 B) (approxOpinion c χ X0 B Ptilde) (t + 1) =
      (1 - h) * globalError P (fullOpinion c χ X0 B) (approxOpinion c χ X0 B Ptilde) t +
        h * ((N : ℝ)⁻¹ * ∑ n : Fin N, ∫ ω,
          |(if opinionScore c (χ n ω)
                (empiricalCommunityOpinion
                  (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω)
                (X0 t ω) > (χ n ω).threshold then (1 : ℝ) else 0) -
            (if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold
              then 1 else 0)| ∂P) := by
  let pFull : Ω → Fin K → ℝ :=
    empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t)
  let D (n : Fin N) (ω : Ω) : ℝ :=
    |opinionVal (approxOpinion c χ X0 B Ptilde t n ω) - opinionVal (fullOpinion c χ X0 B t n ω)|
  let Sdiff (n : Fin N) (ω : Ω) : ℝ :=
    |(if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold then (1 : ℝ) else 0) -
      (if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold then 1 else 0)|
  have hfull_m (i : Fin N) := measurable_fullOpinion c hχ hX0 hB t i
  have happ_m (i : Fin N) := measurable_approxOpinion c hχ hX0 hB hPtilde t i
  have hemp_m : Measurable pFull := measurable_empiricalCommunityOpinion
    (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hfull_m
  have hDm (n : Fin N) : Measurable (D n) := continuous_abs.measurable.comp
    ((measurable_opinionVal.comp (happ_m n)).sub (measurable_opinionVal.comp (hfull_m n)))
  have hSm (n : Fin N) : Measurable (Sdiff n) :=
    measurable_scoreDiff c (hχ n) (hPtilde t n) hemp_m (hX0 t)
  have hD_bd (n : Fin N) (ω : Ω) : ‖D n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact abs_opinionVal_sub_le_one _ _
  have hS_bd (n : Fin N) (ω : Ω) : ‖Sdiff n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; split_ifs <;> norm_num
  have hi1 (n : Fin N) : Integrable (fun ω ↦ (1 - opinionVal (B t n ω)) * D n ω) P :=
    Integrable.of_bound ((measurable_const.sub (measurable_opinionVal.comp (hB t n))).mul
      (hDm n)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (opinionVal_le_one _))]
        nlinarith [opinionVal_nonneg (B t n ω), norm_nonneg (D n ω), hD_bd n ω])
  have hi2 (n : Fin N) : Integrable (fun ω ↦ opinionVal (B t n ω) * Sdiff n ω) P :=
    Integrable.of_bound ((measurable_opinionVal.comp (hB t n)).mul (hSm n)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (opinionVal_nonneg _)]
        nlinarith [opinionVal_le_one (B t n ω), norm_nonneg (Sdiff n ω), hS_bd n ω])
  have hD_int (n : Fin N) : Integrable (D n) P :=
    Integrable.of_bound (hDm n).aestronglyMeasurable 1 (Eventually.of_forall (hD_bd n))
  rw [globalError_def, globalError_def]
  simp_rw [abs_opinionVal_approxOpinion_sub_fullOpinion_succ, integral_const_mul]
  rw [integral_finsetSum Finset.univ
      (f := fun n ω ↦ (1 - opinionVal (B t n ω)) * D n ω + opinionVal (B t n ω) * Sdiff n ω)
      fun n _ ↦ (hi1 n).add (hi2 n),
    integral_finsetSum Finset.univ (f := D) fun n _ ↦ hD_int n]
  have hterm (n : Fin N) :
      ∫ ω, ((1 - opinionVal (B t n ω)) * D n ω + opinionVal (B t n ω) * Sdiff n ω) ∂P =
        (1 - h) * (∫ ω, D n ω ∂P) + h * ∫ ω, Sdiff n ω ∂P := by
    obtain ⟨hEb, hE1b⟩ := integral_opinionVal_bernoulli (hB t n) (hB_prob n)
    have hsub_m : Measurable fun b : Fin 2 ↦ (1 : ℝ) - opinionVal b :=
      measurable_const.sub measurable_opinionVal
    have h1m := ((hind n).comp hsub_m measurable_fst).integral_fun_mul_eq_mul_integral
      (measurable_const.sub (measurable_opinionVal.comp (hB t n))).aestronglyMeasurable
      (hDm n).aestronglyMeasurable
    have h2m :=
      ((hind n).comp measurable_opinionVal measurable_snd).integral_fun_mul_eq_mul_integral
        (measurable_opinionVal.comp (hB t n)).aestronglyMeasurable (hSm n).aestronglyMeasurable
    dsimp only [Function.comp_apply] at h1m h2m
    rw [integral_add (hi1 n) (hi2 n), h1m, h2m, hE1b, hEb]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [D, Sdiff, pFull]
  simp_rw [abs_sub_comm (if opinionScore c
    (χ _ _) (Ptilde t _ _) (X0 t _) > _ then (1 : ℝ) else 0)]
  ring

private lemma community_scoreDiff_eq_abs_empiricalInfluence_of_dot_le {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀) {p q : Fin K → ℝ}
    {k : Fin K} (hdot : ∑ l : Fin K, c k l * p l ≤ ∑ l : Fin K, c k l * q l)
    (x0 : Fin M₀ → Fin 2) (ω : Ω) :
    (N : ℝ)⁻¹ * (∑ n : Fin N, if (χ n ω).community = k then
        |(if opinionScore c (χ n ω) p x0 > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) q x0 > (χ n ω).threshold then 1 else 0)| else 0) =
      |empiricalInfluence c χ p x0 ω k - empiricalInfluence c χ q x0 ω k| := by
  have hmono := empiricalInfluence_mono_of_dot_le c χ hdot x0 ω
  rw [abs_sub_comm (empiricalInfluence c χ p x0 ω k), abs_of_nonneg (sub_nonneg.mpr hmono),
    empiricalInfluence_def, empiricalInfluence_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hk : (χ n ω).community = k
  · have hsc : opinionScore c (χ n ω) p x0 ≤ opinionScore c (χ n ω) q x0 := by
      simp only [opinionScore_def, hk]; linarith
    simp only [hk, ite_true, and_true]
    split_ifs with hp hq hq
    · simp
    · exact absurd (lt_of_lt_of_le hp hsc) hq
    · norm_num
    · simp
  · simp [hk]

/-- Pointwise monotonicity identity (Appendix A.2, lines 1974--1985): for any two public-opinion
vectors `p, q : Fin K → ℝ`, averaging individual threshold-indicator differences across the
population yields $\|\boldsymbol{\Phi}^N(p, x^0) - \boldsymbol{\Phi}^N(q, x^0)\|_1$. -/
theorem scoreDiff_sum_eq_l1_empiricalInfluence {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (p q : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (ω : Ω) :
    (N : ℝ)⁻¹ * (∑ n : Fin N,
        |(if opinionScore c (χ n ω) p x0 > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) q x0 > (χ n ω).threshold then 1 else 0)|) =
      ∑ k : Fin K, |empiricalInfluence c χ p x0 ω k - empiricalInfluence c χ q x0 ω k| := by
  have hpart : (N : ℝ)⁻¹ * (∑ n : Fin N,
        |(if opinionScore c (χ n ω) p x0 > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) q x0 > (χ n ω).threshold then 1 else 0)|) =
      ∑ k : Fin K, (N : ℝ)⁻¹ * ∑ n : Fin N, if (χ n ω).community = k then
        |(if opinionScore c (χ n ω) p x0 > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) q x0 > (χ n ω).threshold then 1 else 0)| else 0 := by
    simp only [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; simp
  rw [hpart]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases le_total (∑ l : Fin K, c k l * p l) (∑ l : Fin K, c k l * q l) with hpq | hqp
  · exact community_scoreDiff_eq_abs_empiricalInfluence_of_dot_le c χ hpq x0 ω
  · simpa only [abs_sub_comm] using
      community_scoreDiff_eq_abs_empiricalInfluence_of_dot_le c χ hqp x0 ω

private lemma indepFun_of_ae_eq_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y Y' : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hY' : Measurable Y') (hind : IndepFun X Y' P) (hae : Y =ᵐ[P] Y') :
    IndepFun X Y P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.map_congr (hae.mono fun ω (h : Y ω = Y' ω) ↦ by rw [h]), Measure.map_congr hae]
  exact hind.map_prod_eq_prod_map_map hX.aemeasurable hY'.aemeasurable

private lemma indepFun_step_prefix_bg {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ × Fin N → Ω → α} (hYm : ∀ p, Measurable (Y p)) (hYi : iIndepFun Y P)
    {Z : Ω → β} (hZm : Measurable Z) (hYZ : IndepFun (fun ω p ↦ Y p ω) Z P)
    (t : ℕ) (n : Fin N) :
    IndepFun (Y (t, n)) (fun ω ↦ (fun p : Fin t × Fin N ↦ Y (p.1.1, p.2) ω, Z ω)) P := by
  let s : Finset (ℕ × Fin N) := (Finset.range t) ×ˢ (Finset.univ : Finset (Fin N))
  have hind := indepFun_single_prefix_bg hYm hYi hZm hYZ s (i := (t, n)) (by simp [s])
  let proj : (s → α) → (Fin t × Fin N → α) := fun f p ↦
    f ⟨(p.1.1, p.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.isLt, Finset.mem_univ _⟩⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact hind.comp measurable_id (hproj.prodMap measurable_id)

private lemma indepFun_clocks_features_samples {Ω α β₁ β₂ γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {B_all : Ω → γ} (hBm : Measurable B_all)
    {X_chi : Ω → β₁} (hχm : Measurable X_chi) {X_0 : Ω → β₂} (hX0m : Measurable X_0)
    {I_all : Ω → α} (hIm : Measurable I_all)
    (hBC : IndepFun B_all (fun ω ↦ (X_chi ω, X_0 ω)) P)
    (hI_all : IndepFun I_all (fun ω ↦ (X_chi ω, X_0 ω, B_all ω)) P) :
    IndepFun B_all (fun ω ↦ ((X_chi ω, X_0 ω), I_all ω)) P := by
  let C : Ω → β₁ × β₂ := fun ω ↦ (X_chi ω, X_0 ω)
  have hCm : Measurable C := hχm.prodMk hX0m
  have hICB : IndepFun I_all (fun ω ↦ (C ω, B_all ω)) P :=
    hI_all.comp measurable_id MeasurableEquiv.prodAssoc.symm.measurable
  have hCI : IndepFun C I_all P := (hICB.comp measurable_id measurable_fst).symm
  let μI := P.map I_all; let μC := P.map C; let μB := P.map B_all
  have _ : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μC :=
    (Measure.isProbabilityMeasure_map_iff hCm.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μB :=
    (Measure.isProbabilityMeasure_map_iff hBm.aemeasurable).mpr inferInstance
  let Φ : α × ((β₁ × β₂) × γ) → γ × ((β₁ × β₂) × α) :=
    (Prod.map id Prod.swap) ∘ Prod.swap ∘ MeasurableEquiv.prodAssoc.symm
  have hΦm : Measurable Φ := (measurable_id.prodMap measurable_swap).comp
    (measurable_swap.comp MeasurableEquiv.prodAssoc.symm.measurable)
  have hmap_assoc : (μI.prod (μC.prod μB)).map MeasurableEquiv.prodAssoc.symm =
      (μI.prod μC).prod μB := by
    rw [← (measurePreserving_prodAssoc μI μC μB).map_eq,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]; simp
  have hmap_Φ : (μI.prod (μC.prod μB)).map Φ = μB.prod (μC.prod μI) := by
    dsimp only [Φ]
    rw [← Measure.map_map (measurable_id.prodMap measurable_swap)
        (measurable_swap.comp MeasurableEquiv.prodAssoc.symm.measurable),
      ← Measure.map_map measurable_swap MeasurableEquiv.prodAssoc.symm.measurable,
      hmap_assoc, Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  refine (indepFun_iff_map_prod_eq_prod_map_map
    hBm.aemeasurable (hCm.prodMk hIm).aemeasurable).mpr ?_
  rw [show (fun ω ↦ (B_all ω, (C ω, I_all ω))) = Φ ∘ (fun ω ↦ (I_all ω, (C ω, B_all ω)))
      from rfl,
    ← Measure.map_map hΦm (hIm.prodMk (hCm.prodMk hBm)),
    hICB.map_prod_eq_prod_map_map hIm.aemeasurable (hCm.prodMk hBm).aemeasurable,
    hBC.symm.map_prod_eq_prod_map_map hCm.aemeasurable hBm.aemeasurable,
    hmap_Φ, hCI.map_prod_eq_prod_map_map hCm.aemeasurable hIm.aemeasurable]

private abbrev SampleBg (N K M₀ : ℕ) : Type :=
  ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2)) × (ℕ × Fin N → Finset (Fin N))

private lemma exists_sampleRec_clock_factor {Ω : Type*} {N K M₀ : ℕ}
    (M' : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (S : ℕ → Fin N → Ω → Finset (Fin N)) (X : ℕ → Fin N → Ω → Fin 2)
    (h0 : ∀ n ω, X 0 n ω = (χ n ω).initOpinion)
    (hsucc : ∀ r n ω, X (r + 1) n ω = if B r n ω = 1 then
        let p := sampleCommunityOpinion M' (fun i ω' ↦ (χ i ω').community) (X r) (S r n ω) ω
        if opinionScore c (χ n ω) p (X0 r ω) > (χ n ω).threshold then 1 else 0
      else X r n ω) (t : ℕ) :
    ∃ F : (Fin t × Fin N → Fin 2) × SampleBg N K M₀ → Fin N → Fin 2,
      Measurable F ∧ ∀ ω n, X t n ω =
        F (fun p ↦ B p.1.1 p.2 ω,
          ((fun i ↦ χ i ω, fun r ↦ X0 r ω), fun p ↦ S p.1 p.2 ω)) n := by
  induction t with
  | zero =>
      exact ⟨fun q n ↦ (q.2.1.1 n).initOpinion, measurable_pi_iff.mpr fun n ↦
        AgentFeatures.measurable_initOpinion.comp ((measurable_pi_apply n).comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd))), fun ω n ↦ h0 n ω⟩
  | succ r ih =>
      obtain ⟨F, hFm, hFeq⟩ := ih
      let Q := (Fin (r + 1) × Fin N → Fin 2) × SampleBg N K M₀
      let res : Q → (Fin r × Fin N → Fin 2) × SampleBg N K M₀ :=
        fun q ↦ (fun p ↦ q.1 (p.1.castSucc, p.2), q.2)
      have hχQ : Measurable fun q : Q ↦ q.2.1.1 :=
        measurable_fst.comp (measurable_fst.comp measurable_snd)
      have hXp_m : Measurable (F ∘ res) := hFm.comp
        ((measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply (p.1.castSucc, p.2)).comp measurable_fst).prodMk measurable_snd)
      let psamp (n : Fin N) : Q → Fin K → ℝ := fun q k ↦ (M' : ℝ)⁻¹ * ∑ i : Fin N,
        if i ∈ q.2.2 (r, n) then
          (if (q.2.1.1 i).community = k then opinionVal ((F ∘ res) q i) else 0) else 0
      have hps_m (n : Fin N) : Measurable (psamp n) := measurable_sampleOpin_on M'
        ((measurable_pi_apply (r, n)).comp (measurable_snd.comp measurable_snd)) hχQ hXp_m
      refine ⟨fun q n ↦ if q.1 (Fin.last r, n) = 1 then
          if opinionScore c (q.2.1.1 n) (psamp n q) (q.2.1.2 r) > (q.2.1.1 n).threshold
          then 1 else 0
        else (F ∘ res) q n, measurable_pi_iff.mpr fun n ↦ by
          have hfn : Measurable fun q : Q ↦ q.2.1.1 n := (measurable_pi_apply n).comp hχQ
          exact Measurable.ite (measurableSet_eq_fun
              ((measurable_pi_apply (Fin.last r, n)).comp measurable_fst) measurable_const)
            (Measurable.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp hfn)
              (measurable_opinionScore c hfn (hps_m n) ((measurable_pi_apply r).comp
                (measurable_snd.comp (measurable_fst.comp measurable_snd)))))
              measurable_const measurable_const)
            ((measurable_pi_apply n).comp hXp_m), fun ω n ↦ ?_⟩
      rw [hsucc r n ω]; simp only [Function.comp_apply, res, Fin.val_last, Fin.val_castSucc]
      rw [← hFeq ω n]; congr 1
      rw [show sampleCommunityOpinion M' (fun i ω' ↦ (χ i ω').community) (X r) (S r n ω) ω =
          psamp n (fun p : Fin (r + 1) × Fin N ↦ B p.1.1 p.2 ω,
            ((fun i ↦ χ i ω, fun u ↦ X0 u ω), fun p ↦ S p.1 p.2 ω)) by
        ext k; simp only [sampleCommunityOpinion_def, psamp, Function.comp_apply, res,
          Fin.val_castSucc]
        congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hFeq ω i]]

private lemma exists_fullOpinion_clock_factor {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) (t : ℕ) :
    ∃ F : (Fin t × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2)) →
        Fin N → Fin 2,
      Measurable F ∧ ∀ ω n, fullOpinion c χ X0 B t n ω =
        F (fun p ↦ B p.1.1 p.2 ω, (fun i ↦ χ i ω, fun r ↦ X0 r ω)) n := by
  obtain ⟨F₀, hF₀m, hF₀eq⟩ := exists_sampleRec_clock_factor N c χ X0 B
    (fun _ _ _ ↦ Finset.univ) (fullOpinion c χ X0 B) (fun _ _ ↦ rfl)
    (fun r n ω ↦ by simp [fullOpinion_succ, sampleCommunityOpinion_univ]) t
  exact ⟨fun q ↦ F₀ (q.1, (q.2, fun _ ↦ Finset.univ)),
    hF₀m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)),
    fun ω n ↦ hF₀eq ω n⟩

private abbrev IndepSampleBg (N K M₀ : ℕ) : Type :=
  (Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2) × (ℕ × Fin N → Fin 2)

private lemma exists_indepSampleOpinion_sample_factor {Ω : Type*} {N K M₀ : ℕ}
    (M : ℕ) (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (I : ℕ → Fin N → Ω → Finset (Fin N)) (t : ℕ) :
    ∃ F : (Fin t × Fin N → Finset (Fin N)) × IndepSampleBg N K M₀ → Fin N → Fin 2,
      Measurable F ∧ ∀ ω n, indepSampleOpinion M c χ X0 B I t n ω =
        F (fun p ↦ I p.1.1 p.2 ω,
          (fun i ↦ χ i ω, fun r ↦ X0 r ω, fun p ↦ B p.1 p.2 ω)) n := by
  induction t with
  | zero =>
      exact ⟨fun q n ↦ (q.2.1 n).initOpinion, measurable_pi_iff.mpr fun n ↦
        AgentFeatures.measurable_initOpinion.comp
          ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)), fun _ _ ↦ rfl⟩
  | succ r ih =>
      obtain ⟨F, hFm, hFeq⟩ := ih
      let Q := (Fin (r + 1) × Fin N → Finset (Fin N)) × IndepSampleBg N K M₀
      let res : Q → (Fin r × Fin N → Finset (Fin N)) × IndepSampleBg N K M₀ :=
        fun q ↦ (fun p ↦ q.1 (p.1.castSucc, p.2), q.2)
      have hXp_m : Measurable (F ∘ res) := hFm.comp
        ((measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply (p.1.castSucc, p.2)).comp measurable_fst).prodMk measurable_snd)
      let psamp (n : Fin N) : Q → Fin K → ℝ := fun q k ↦ (M : ℝ)⁻¹ * ∑ i : Fin N,
        if i ∈ q.1 (Fin.last r, n) then
          (if (q.2.1 i).community = k then opinionVal ((F ∘ res) q i) else 0) else 0
      have hps_m (n : Fin N) : Measurable (psamp n) := measurable_sampleOpin_on M
        ((measurable_pi_apply (Fin.last r, n)).comp measurable_fst)
        (measurable_fst.comp measurable_snd) hXp_m
      refine ⟨fun q n ↦ if q.2.2.2 (r, n) = 1 then
          if opinionScore c (q.2.1 n) (psamp n q) (q.2.2.1 r) > (q.2.1 n).threshold
          then 1 else 0
        else (F ∘ res) q n, measurable_pi_iff.mpr fun n ↦ by
          have hfn : Measurable fun q : Q ↦ q.2.1 n :=
            (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
          exact Measurable.ite (measurableSet_eq_fun
              ((measurable_pi_apply (r, n)).comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const)
            (Measurable.ite (measurableSet_lt (AgentFeatures.measurable_threshold.comp hfn)
              (measurable_opinionScore c hfn (hps_m n) ((measurable_pi_apply r).comp
                (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
              measurable_const measurable_const)
            ((measurable_pi_apply n).comp hXp_m), fun ω n ↦ ?_⟩
      rw [indepSampleOpinion_succ]; simp only [Function.comp_apply, res, Fin.val_castSucc]
      rw [← hFeq ω n]; congr 1
      rw [show sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community)
            (indepSampleOpinion M c χ X0 B I r) (I r n ω) ω =
          psamp n (fun p : Fin (r + 1) × Fin N ↦ I p.1.1 p.2 ω,
            (fun i ↦ χ i ω, fun u ↦ X0 u ω, fun p ↦ B p.1 p.2 ω)) by
        ext k; simp only [sampleCommunityOpinion_def, psamp, Function.comp_apply, res,
          Fin.val_last, Fin.val_castSucc]
        congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hFeq ω i]]

private lemma ae_mem_communitySimplex_of_hasLaw_powersetCard {Ω : Type*} [MeasurableSpace Ω]
    {N K M : ℕ} {P : Measure Ω} {κ : Fin N → Ω → Fin K} {X : Fin N → Ω → Fin 2}
    {S : Ω → Finset (Fin N)} (hSm : Measurable S)
    (hlaw : HasLaw S
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) P) :
    ∀ᵐ ω ∂P, sampleCommunityOpinion M κ X (S ω) ω ∈ communitySimplex K := by
  have hcard : ∀ᵐ ω ∂P, (S ω).card ≤ M := by
    let Bad : Set (Finset (Fin N)) := {A | ¬ A.card ≤ M}
    rw [ae_iff]; change P (S ⁻¹' Bad) = 0
    rw [← Measure.map_apply hSm .of_discrete, hlaw.map_eq,
      show ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N))) =
        ↑((Finset.univ : Finset (Fin N)).powersetCard M) from rfl,
      show Bad = ↑(Finset.univ.filter fun A : Finset (Fin N) ↦ ¬ A.card ≤ M) by ext A; simp [Bad],
      uniformOn_apply_finset,
      show ((Finset.univ : Finset (Fin N)).powersetCard M) ∩
          (Finset.univ.filter fun A : Finset (Fin N) ↦ ¬ A.card ≤ M) = ∅ by
        ext A; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
        exact fun hA ↦ hA.2.le]
    simp
  exact hcard.mono fun ω hω ↦ sampleCommunityOpinion_mem_communitySimplex κ X hω ω

private lemma integrable_opinionDiff_loc {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X₁ X₂ : Fin N → Ω → Fin 2}
    (h₁ : ∀ i, Measurable (X₁ i)) (h₂ : ∀ i, Measurable (X₂ i)) :
    Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (X₁ i ω) - opinionVal (X₂ i ω)|)
      P := by
  refine Integrable.of_bound
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
      ((measurable_opinionVal.comp (h₁ i)).sub
        (measurable_opinionVal.comp (h₂ i))))).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (X₁ i ω) - opinionVal (X₂ i ω)| :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hN : N = 0
  · subst hN; simp
  · calc (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (X₁ i ω) - opinionVal (X₂ i ω)|
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) := by
          gcongr with i; exact abs_opinionVal_sub_le_one _ _
      _ = 1 := by simp [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN)]

private lemma empiricalCommunityOpinion_l1_le {Ω : Type*} {N K M₀ : ℕ}
    (χ : Fin N → Ω → AgentFeatures K M₀) (X₁ X₂ : Fin N → Ω → Fin 2) (ω : Ω) :
    ∑ k : Fin K, |empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X₁ ω k -
        empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X₂ ω k| ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (X₂ i ω) - opinionVal (X₁ i ω)| := by
  have hterm (k : Fin K) :
      |empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X₁ ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) X₂ ω k| ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          if (χ i ω).community = k then |opinionVal (X₂ i ω) - opinionVal (X₁ i ω)| else 0 := by
    simp only [empiricalCommunityOpinion_def, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;> [rw [abs_sub_comm]; simp])
  calc ∑ k : Fin K, _ ≤ ∑ k : Fin K, (N : ℝ)⁻¹ * ∑ i : Fin N,
        if (χ i ω).community = k then |opinionVal (X₂ i ω) - opinionVal (X₁ i ω)| else 0 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = _ := by simp only [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; simp

private lemma integral_l1_empiricalInfluence_le_of_ae_mem {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {Xtilde : ℕ → Fin N → Ω → Fin 2}
    {Ptilde : ℕ → Fin N → Ω → Fin K → ℝ} {t : ℕ}
    (hχ : ∀ i, Measurable (χ i)) (hX0 : ∀ s, Measurable (X0 s)) (hB : ∀ s i, Measurable (B s i))
    (hXtilde : ∀ i, Measurable (Xtilde t i)) (hP0 : Measurable (Ptilde t 0))
    (hP0_ae : ∀ᵐ ω ∂P, Ptilde t 0 ω ∈ communitySimplex K)
    (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ) :
    ∫ ω, (∑ k : Fin K, |empiricalInfluence c χ
          (empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω)
          (X0 t ω) ω k - empiricalInfluence c χ (Ptilde t 0 ω) (X0 t ω) ω k|) ∂P ≤
      K_φ * globalError P (fullOpinion c χ X0 B) Xtilde t +
        K_φ * localError P χ Xtilde Ptilde t +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P := by
  obtain ⟨hK_pos, hlip_fn⟩ := (isLipschitzMeanInfluence_def P c (χ 0) K_φ).mp hlip
  let pFull := empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t)
  let pTilde := empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xtilde t)
  have hfull_m (i : Fin N) := measurable_fullOpinion c hχ hX0 hB t i
  have hpFull_m : Measurable pFull := measurable_empiricalCommunityOpinion
    (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hfull_m
  have hpTilde_m : Measurable pTilde := measurable_empiricalCommunityOpinion
    (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hXtilde
  have hl1_int {f g : Ω → Fin K → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hf_ae : ∀ᵐ ω ∂P, f ω ∈ communitySimplex K)
      (hg_ae : ∀ᵐ ω ∂P, g ω ∈ communitySimplex K) :
      Integrable (fun ω ↦ ∑ k : Fin K, |f ω k - g ω k|) P :=
    Integrable.of_bound (Finset.measurable_sum _ fun k _ ↦ continuous_abs.measurable.comp
      (((measurable_pi_apply k).comp hf).sub
        ((measurable_pi_apply k).comp hg))).aestronglyMeasurable 2
      ((hf_ae.and hg_ae).mono fun ω ⟨h1, h2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        exact l1Dist_le_two_of_mem_communitySimplex h1 h2)
  have hemp_meas {q : Ω → Fin K → ℝ} (hq : Measurable q) :
      Measurable fun ω k ↦ empiricalInfluence c χ (q ω) (X0 t ω) ω k :=
    measurable_pi_iff.mpr fun k ↦ by
      simp only [empiricalInfluence_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ Measurable.ite
        ((measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
          (measurable_opinionScore c (hχ n) hq (hX0 t))).inter
          (measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hχ n)) measurable_const))
        measurable_const measurable_const)
  have hlhs_int := hl1_int (hemp_meas hpFull_m) (hemp_meas hP0)
    (Eventually.of_forall fun ω ↦ empiricalInfluence_mem_communitySimplex _ _ _ _ ω)
    (Eventually.of_forall fun ω ↦ empiricalInfluence_mem_communitySimplex _ _ _ _ ω)
  have hpF_ae : ∀ᵐ ω ∂P, pFull ω ∈ communitySimplex K :=
    Eventually.of_forall fun ω ↦ empiricalCommunityOpinion_mem_communitySimplex _ _ ω
  have hl1_pq_int := hl1_int hpFull_m hP0 hpF_ae hP0_ae
  have hl1_loc_int := hl1_int hP0 hpTilde_m hP0_ae
    (Eventually.of_forall fun ω ↦ empiricalCommunityOpinion_mem_communitySimplex _ _ ω)
  have hsup_int := integrable_empiricalInfluenceSupNorm P c hχ
  have hglob_int := integrable_opinionDiff_loc (P := P) hXtilde hfull_m
  have hae_tri : ∀ᵐ ω ∂P,
      ∑ k : Fin K, |empiricalInfluence c χ (pFull ω) (X0 t ω) ω k -
          empiricalInfluence c χ (Ptilde t 0 ω) (X0 t ω) ω k| ≤
        K_φ * (∑ k : Fin K, |pFull ω k - Ptilde t 0 ω k|) +
          2 * empiricalInfluenceSupNorm P c χ ω := by
    filter_upwards [hP0_ae] with ω hq
    have hp : pFull ω ∈ communitySimplex K := empiricalCommunityOpinion_mem_communitySimplex _ _ ω
    let mF := meanInfluence P c (χ 0) (pFull ω) (X0 t ω)
    let mT := meanInfluence P c (χ 0) (Ptilde t 0 ω) (X0 t ω)
    have htri : ∑ k : Fin K, |empiricalInfluence c χ (pFull ω) (X0 t ω) ω k -
          empiricalInfluence c χ (Ptilde t 0 ω) (X0 t ω) ω k| ≤
        (∑ k : Fin K, |empiricalInfluence c χ (pFull ω) (X0 t ω) ω k - mF k|) +
          (∑ k : Fin K, |empiricalInfluence c χ (Ptilde t 0 ω) (X0 t ω) ω k - mT k|) +
          ∑ k : Fin K, |mF k - mT k| := by
      simp only [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := abs_sub_le (empiricalInfluence c χ (pFull ω) (X0 t ω) ω k) (mF k)
        (empiricalInfluence c χ (Ptilde t 0 ω) (X0 t ω) ω k)
      have h2 := abs_sub_le (mF k) (mT k) (empiricalInfluence c χ (Ptilde t 0 ω) (X0 t ω) ω k)
      rw [abs_sub_comm (mT k)] at h2; linarith
    linarith [le_empiricalInfluenceSupNorm P c χ (hχ 0) hp (X0 t ω) ω,
      le_empiricalInfluenceSupNorm P c χ (hχ 0) hq (X0 t ω) ω,
      hlip_fn (pFull ω) hp (Ptilde t 0 ω) hq (X0 t ω)]
  have hpq_bound : ∫ ω, (∑ k : Fin K, |pFull ω k - Ptilde t 0 ω k|) ∂P ≤
      globalError P (fullOpinion c χ X0 B) Xtilde t + localError P χ Xtilde Ptilde t := by
    have hpt (ω : Ω) : (∑ k : Fin K, |pFull ω k - Ptilde t 0 ω k|) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          |opinionVal (Xtilde t i ω) - opinionVal (fullOpinion c χ X0 B t i ω)|) +
          ∑ k : Fin K, |Ptilde t 0 ω k - pTilde ω k| := by
      refine (show (∑ k, _) ≤ (∑ k, |pFull ω k - pTilde ω k|) +
          ∑ k, |Ptilde t 0 ω k - pTilde ω k| by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_sub_comm (Ptilde t 0 ω k)]; exact abs_sub_le _ _ _).trans
        (add_le_add_left
          (empiricalCommunityOpinion_l1_le χ (fullOpinion c χ X0 B t) (Xtilde t) ω) _)
    exact (integral_mono hl1_pq_int (hglob_int.add hl1_loc_int) hpt).trans
      ((integral_add hglob_int hl1_loc_int).le.trans
        (add_le_add le_rfl (le_localError P χ Xtilde Ptilde t 0)))
  have hmono := (integral_mono_ae hlhs_int
    ((hl1_pq_int.const_mul K_φ).add (hsup_int.const_mul 2)) hae_tri).trans_eq (by
    simpa [Pi.add_apply, integral_const_mul] using
      integral_add (hl1_pq_int.const_mul K_φ) (hsup_int.const_mul 2))
  nlinarith [mul_le_mul_of_nonneg_left hpq_bound hK_pos.le]

private lemma sample_clock_indep_step {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {S : ℕ → Fin N → Ω → Finset (Fin N)}
    {Xtilde : ℕ → Fin N → Ω → Fin 2} {Ptilde : ℕ → Fin N → Ω → Fin K → ℝ} {t : ℕ}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hSm : ∀ r i, Measurable (S r i))
    (hS_ind : IndepFun (fun ω (p : ℕ × Fin N) ↦ S p.1 p.2 ω)
      (fun ω ↦ (fun i ↦ χ i ω, fun r ↦ X0 r ω, fun p : ℕ × Fin N ↦ B p.1 p.2 ω)) P)
    (h0 : ∀ n ω, Xtilde 0 n ω = (χ n ω).initOpinion)
    (hsucc : ∀ r n ω, Xtilde (r + 1) n ω = if B r n ω = 1 then
        let p := sampleCommunityOpinion M (fun i ω' ↦ (χ i ω').community) (Xtilde r) (S r n ω) ω
        if opinionScore c (χ n ω) p (X0 r ω) > (χ n ω).threshold then 1 else 0
      else Xtilde r n ω)
    (hPeq : ∀ n ω, Ptilde t n ω = sampleCommunityOpinion M
      (fun i ω' ↦ (χ i ω').community) (Xtilde t) (S t n ω) ω)
    (hXeq : approxOpinion c χ X0 B Ptilde = Xtilde) (n : Fin N) :
    IndepFun (B t n) (fun ω ↦
      (|opinionVal (approxOpinion c χ X0 B Ptilde t n ω) - opinionVal (fullOpinion c χ X0 B t n ω)|,
        |(if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold
            then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (empiricalCommunityOpinion
              (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω) (X0 t ω) >
              (χ n ω).threshold then 1 else 0)|)) P := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hB_S := indepFun_clocks_features_samples
    (measurable_pi_iff.mpr fun p : ℕ × Fin N ↦ hclocks'.2.1 p.1 p.2)
    (measurable_pi_iff.mpr hiid'.1) (measurable_pi_iff.mpr hiid'.2.1)
    (measurable_pi_iff.mpr fun p : ℕ × Fin N ↦ hSm p.1 p.2) hclocks'.2.2.2.2 hS_ind
  have hstep := indepFun_step_prefix_bg (fun p : ℕ × Fin N ↦ hclocks'.2.1 p.1 p.2) hclocks'.2.2.1
    (((measurable_pi_iff.mpr hiid'.1).prodMk (measurable_pi_iff.mpr hiid'.2.1)).prodMk
      (measurable_pi_iff.mpr fun p : ℕ × Fin N ↦ hSm p.1 p.2)) hB_S t n
  obtain ⟨Ff, hFfm, hFfeq⟩ := exists_fullOpinion_clock_factor c χ X0 B t
  obtain ⟨Fs, hFsm, hFseq⟩ := exists_sampleRec_clock_factor M c χ X0 B S Xtilde h0 hsucc t
  let Q := (Fin t × Fin N → Fin 2) × SampleBg N K M₀
  let pFullQ : Q → Fin K → ℝ := fun q k ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
    if (q.2.1.1 i).community = k then opinionVal (Ff (q.1, q.2.1) i) else 0
  let pSampQ : Q → Fin K → ℝ := fun q k ↦ (M : ℝ)⁻¹ * ∑ i : Fin N, if i ∈ q.2.2 (t, n) then
    (if (q.2.1.1 i).community = k then opinionVal (Fs q i) else 0) else 0
  have hχQ : Measurable fun q : Q ↦ q.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hFfm' : Measurable fun q : Q ↦ Ff (q.1, q.2.1) :=
    hFfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hpFull_m : Measurable pFullQ := measurable_empOpin_on hχQ hFfm'
  have hpSamp_m : Measurable pSampQ := measurable_sampleOpin_on M
    ((measurable_pi_apply (t, n)).comp (measurable_snd.comp measurable_snd)) hχQ hFsm
  have hx0 : Measurable fun q : Q ↦ q.2.1.2 t :=
    (measurable_pi_apply t).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  let ψ : Q → ℝ × ℝ := fun q ↦ (|opinionVal (Fs q n) - opinionVal (Ff (q.1, q.2.1) n)|,
    |(if opinionScore c (q.2.1.1 n) (pSampQ q) (q.2.1.2 t) > (q.2.1.1 n).threshold
        then (1 : ℝ) else 0) -
      (if opinionScore c (q.2.1.1 n) (pFullQ q) (q.2.1.2 t) > (q.2.1.1 n).threshold
        then 1 else 0)|)
  have hψm : Measurable ψ := (continuous_abs.measurable.comp
      ((measurable_opinionVal.comp ((measurable_pi_apply n).comp hFsm)).sub
        (measurable_opinionVal.comp ((measurable_pi_apply n).comp hFfm')))).prodMk
    (measurable_scoreDiff c ((measurable_pi_apply n).comp hχQ) hpSamp_m hpFull_m hx0)
  let tup : Ω → Q := fun ω ↦ (fun p : Fin t × Fin N ↦ B p.1.1 p.2 ω,
    ((fun i ↦ χ i ω, fun r ↦ X0 r ω), fun p ↦ S p.1 p.2 ω))
  have hcomp : (fun ω ↦
      (|opinionVal (approxOpinion c χ X0 B Ptilde t n ω) - opinionVal (fullOpinion c χ X0 B t n ω)|,
        |(if opinionScore c (χ n ω) (Ptilde t n ω) (X0 t ω) > (χ n ω).threshold
            then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (empiricalCommunityOpinion
              (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t) ω) (X0 t ω) >
              (χ n ω).threshold then 1 else 0)|)) = ψ ∘ tup := by
    ext ω <;> dsimp only [Function.comp_apply, ψ, tup]
    · rw [hXeq, hFseq ω n, hFfeq ω n]
    · have hsamp_eq : Ptilde t n ω = pSampQ (tup ω) := by
        rw [hPeq n ω]; ext k; simp only [sampleCommunityOpinion_def, pSampQ, tup]
        congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hFseq ω i]
      have hfull_eq : empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
          (fullOpinion c χ X0 B t) ω = pFullQ (tup ω) := by
        ext k; simp only [empiricalCommunityOpinion_def, pFullQ, tup]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hFfeq ω i]
      rw [hsamp_eq, hfull_eq]
  rw [hcomp]; exact hstep.comp measurable_id hψm

/-- One-step macro-scale global error recurrence for the common $M$-sample group approximation
(Appendix A.2, lines 2044--2045). -/
theorem globalError_commonSampleApprox_succ_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (t : ℕ) :
    globalError P (fullOpinion c χ X0 B) (commonSampleOpinion M c χ X0 B I) (t + 1) ≤
      (1 - h + h * K_φ) *
          globalError P (fullOpinion c χ X0 B) (commonSampleOpinion M c χ X0 B I) t +
        h * (K_φ * localError P χ (commonSampleOpinion M c χ X0 B I)
              (commonSampleApprox M c χ X0 B I) t +
            2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hsamp' := (isCommonUniformSample_def P M χ X0 B I).mp hsamp
  have hS_ind := hsamp'.2.2.2.2.2.comp
    (measurable_pi_iff.mpr fun (p : ℕ × Fin N) ↦ measurable_pi_apply p.1) measurable_id
  have hstep_eq := globalError_approxOpinion_succ_eq P c hiid'.1 hiid'.2.1 hclocks'.2.1
    (measurable_commonSampleApprox M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1)
    (hclocks'.2.2.2.1 t) fun n ↦ sample_clock_indep_step c hiid hclocks
      (fun r _ ↦ hsamp'.2.2.1 r) hS_ind (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (approxOpinion_commonSampleApprox M c χ X0 B I) n
  rw [approxOpinion_commonSampleApprox] at hstep_eq; rw [hstep_eq]
  have hemp_m : Measurable (empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
      (fullOpinion c χ X0 B t)) := measurable_empiricalCommunityOpinion
    (fun i ↦ AgentFeatures.measurable_community.comp (hiid'.1 i))
    (measurable_fullOpinion c hiid'.1 hiid'.2.1 hclocks'.2.1 t)
  have hp0_m := measurable_commonSampleApprox M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1 t 0
  have hconst (n : Fin N) (ω : Ω) :
      commonSampleApprox M c χ X0 B I t n ω = commonSampleApprox M c χ X0 B I t 0 ω := rfl
  simp_rw [hconst]
  rw [← integral_finsetSum _ fun n _ ↦
      integrable_scoreDiff c (hiid'.1 n) hemp_m hp0_m (hiid'.2.1 t), ← integral_const_mul]
  simp_rw [scoreDiff_sum_eq_l1_empiricalInfluence]
  have hrec := integral_l1_empiricalInfluence_le_of_ae_mem c hiid'.1 hiid'.2.1 hclocks'.2.1
    (measurable_commonSampleOpinion M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1 t) hp0_m
    (ae_mem_communitySimplex_of_hasLaw_powersetCard (hsamp'.2.2.1 t) (hsamp'.2.2.2.2.1 t)) hlip
  linarith [mul_le_mul_of_nonneg_left hrec hclocks'.1.1.le]

/-- One-step macro-scale global error recurrence for the independent $M$-sample group
approximation via fresh-survey law invariance (Appendix A.2, lines 2020--2045). -/
theorem globalError_indepSampleApprox_succ_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (t : ℕ) :
    globalError P (fullOpinion c χ X0 B) (indepSampleOpinion M c χ X0 B I) (t + 1) ≤
      (1 - h + h * K_φ) *
          globalError P (fullOpinion c χ X0 B) (indepSampleOpinion M c χ X0 B I) t +
        h * (K_φ * localError P χ (indepSampleOpinion M c χ X0 B I)
              (indepSampleApprox M c χ X0 B I) t +
            2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hsamp' := (isIndepUniformSample_def P M χ X0 B I).mp hsamp
  have hstep_eq := globalError_approxOpinion_succ_eq P c hiid'.1 hiid'.2.1 hclocks'.2.1
    (measurable_indepSampleApprox M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1)
    (hclocks'.2.2.2.1 t) fun n ↦ sample_clock_indep_step c hiid hclocks hsamp'.2.2.1
      hsamp'.2.2.2.2.2 (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (approxOpinion_indepSampleApprox M c χ X0 B I) n
  rw [approxOpinion_indepSampleApprox] at hstep_eq; rw [hstep_eq]
  let WSpace := (Fin N → AgentFeatures K M₀) × (Fin M₀ → Fin 2) ×
    (Fin N → Fin 2) × (Fin N → Fin 2)
  let W : Ω → WSpace := fun ω ↦ (fun i ↦ χ i ω, X0 t ω,
    fun i ↦ fullOpinion c χ X0 B t i ω, fun i ↦ indepSampleOpinion M c χ X0 B I t i ω)
  have hfull_m := measurable_fullOpinion c hiid'.1 hiid'.2.1 hclocks'.2.1 t
  have hind_m := measurable_indepSampleOpinion M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1 t
  have hWm : Measurable W := (measurable_pi_iff.mpr hiid'.1).prodMk
    ((hiid'.2.1 t).prodMk ((measurable_pi_iff.mpr hfull_m).prodMk (measurable_pi_iff.mpr hind_m)))
  have hind_I_W (m : Fin N) : IndepFun (I t m) W P := by
    let Z : Ω → IndepSampleBg N K M₀ :=
      fun ω ↦ (fun i ↦ χ i ω, fun r ↦ X0 r ω, fun p ↦ B p.1 p.2 ω)
    have hZm : Measurable Z := (measurable_pi_iff.mpr hiid'.1).prodMk
      ((measurable_pi_iff.mpr hiid'.2.1).prodMk
        (measurable_pi_iff.mpr fun p ↦ hclocks'.2.1 p.1 p.2))
    have hstepI := indepFun_step_prefix_bg (fun p : ℕ × Fin N ↦ hsamp'.2.2.1 p.1 p.2)
      hsamp'.2.2.2.1 hZm hsamp'.2.2.2.2.2 t m
    obtain ⟨Ff, hFfm, hFfeq⟩ := exists_fullOpinion_clock_factor c χ X0 B t
    obtain ⟨Fi, hFim, hFieq⟩ := exists_indepSampleOpinion_sample_factor M c χ X0 B I t
    let QI := (Fin t × Fin N → Finset (Fin N)) × IndepSampleBg N K M₀
    let fFullQ : QI → Fin N → Fin 2 := fun q ↦
      Ff (fun p ↦ q.2.2.2 (p.1.1, p.2), (q.2.1, q.2.2.1))
    have hfFull_m : Measurable fFullQ := hFfm.comp
      ((measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply (p.1.1, p.2)).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    let ψW : QI → WSpace := fun q ↦ (q.2.1, q.2.2.1 t, fFullQ q, Fi q)
    have hψWm : Measurable ψW := (measurable_fst.comp measurable_snd).prodMk
      (((measurable_pi_apply t).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (hfFull_m.prodMk hFim))
    have hWeq : W = ψW ∘ (fun ω ↦ (fun p : Fin t × Fin N ↦ I p.1.1 p.2 ω, Z ω)) := by
      ext ω : 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · funext i; exact hFfeq ω i
      · funext i; exact hFieq ω i
    rw [hWeq]; exact hstepI.comp measurable_id hψWm
  have hid_n0 (n : Fin N) :
      IdentDistrib (fun ω ↦ (I t n ω, W ω)) (fun ω ↦ (I t 0 ω, W ω)) P P :=
    { aemeasurable_fst := ((hsamp'.2.2.1 t n).prodMk hWm).aemeasurable
      aemeasurable_snd := ((hsamp'.2.2.1 t 0).prodMk hWm).aemeasurable
      map_eq := by
        rw [(hind_I_W n).map_prod_eq_prod_map_map
            (hsamp'.2.2.1 t n).aemeasurable hWm.aemeasurable,
          (hind_I_W 0).map_prod_eq_prod_map_map
            (hsamp'.2.2.1 t 0).aemeasurable hWm.aemeasurable,
          (hsamp'.2.2.2.2.1 t n).map_eq, (hsamp'.2.2.2.2.1 t 0).map_eq] }
  let pFull := empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t)
  have hswap_n (n : Fin N) :
      ∫ ω, |(if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold
            then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (indepSampleApprox M c χ X0 B I t n ω) (X0 t ω) >
              (χ n ω).threshold then 1 else 0)| ∂P =
      ∫ ω, |(if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold
            then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (indepSampleApprox M c χ X0 B I t 0 ω) (X0 t ω) >
              (χ n ω).threshold then 1 else 0)| ∂P := by
    let pF_w : Finset (Fin N) × WSpace → Fin K → ℝ := fun sw k ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, if (sw.2.1 i).community = k then opinionVal (sw.2.2.2.1 i) else 0
    let pS_w : Finset (Fin N) × WSpace → Fin K → ℝ := fun sw k ↦
      (M : ℝ)⁻¹ * ∑ i : Fin N, if i ∈ sw.1 then
        (if (sw.2.1 i).community = k then opinionVal (sw.2.2.2.2 i) else 0) else 0
    have hpF_m : Measurable pF_w := measurable_empOpin_on (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hpS_m : Measurable pS_w := measurable_sampleOpin_on M measurable_fst
      (measurable_fst.comp measurable_snd)
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    let G : Finset (Fin N) × WSpace → ℝ := fun sw ↦
      |(if opinionScore c (sw.2.1 n) (pF_w sw) sw.2.2.1 > (sw.2.1 n).threshold
          then (1 : ℝ) else 0) -
        (if opinionScore c (sw.2.1 n) (pS_w sw) sw.2.2.1 > (sw.2.1 n).threshold then 1 else 0)|
    have hGm : Measurable G := measurable_scoreDiff c
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
      hpF_m hpS_m (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have heval (m : Fin N) (ω : Ω) : G (I t m ω, W ω) =
        |(if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (indepSampleApprox M c χ X0 B I t m ω) (X0 t ω) >
              (χ n ω).threshold then 1 else 0)| := by
      dsimp only [G]
      have h1 : pF_w (I t m ω, W ω) = pFull ω := rfl
      have h2 : pS_w (I t m ω, W ω) = indepSampleApprox M c χ X0 B I t m ω := by
        ext k; simp only [pS_w, indepSampleApprox_def, sampleCommunityOpinion_def, W]
        congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, h2]
    simp_rw [← heval n, ← heval 0]; exact ((hid_n0 n).comp hGm).integral_eq
  have hemp_m : Measurable pFull := measurable_empiricalCommunityOpinion
    (fun i ↦ AgentFeatures.measurable_community.comp (hiid'.1 i)) hfull_m
  have hp0_m := measurable_indepSampleApprox M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1 t 0
  dsimp only [pFull] at hswap_n; simp_rw [hswap_n]
  rw [← integral_finsetSum _ fun n _ ↦
      integrable_scoreDiff c (hiid'.1 n) hemp_m hp0_m (hiid'.2.1 t), ← integral_const_mul]
  simp_rw [scoreDiff_sum_eq_l1_empiricalInfluence]
  have hrec := integral_l1_empiricalInfluence_le_of_ae_mem c hiid'.1 hiid'.2.1 hclocks'.2.1
    hind_m hp0_m (ae_mem_communitySimplex_of_hasLaw_powersetCard
      (hsamp'.2.2.1 t 0) (hsamp'.2.2.2.2.1 t 0)) hlip
  linarith [mul_le_mul_of_nonneg_left hrec hclocks'.1.1.le]

/-- One-step macro-scale global error recurrence for the McKean--Vlasov approximation
(Appendix A.2, lines 1996--1998). -/
theorem globalError_mkvApprox_succ_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (t : ℕ) :
    globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) (t + 1) ≤
      (1 - h + h * K_φ) * globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) t +
        h * (K_φ * localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) t +
            2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hfull_m := measurable_fullOpinion c hiid'.1 hiid'.2.1 hclocks'.2.1 t
  have hmkv_m := measurable_mkvOpinion P c hiid'.1 hiid'.2.1 hclocks'.2.1 t
  have hmkvP_m := measurable_mkvPublicOpinion P c χ hiid'.2.1 B t
  let pFull := empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B t)
  have hemp_m : Measurable pFull := measurable_empiricalCommunityOpinion
    (fun i ↦ AgentFeatures.measurable_community.comp (hiid'.1 i)) hfull_m
  have hind_mkv (n : Fin N) : IndepFun (B t n)
      (fun ω ↦ (|opinionVal (approxOpinion c χ X0 B (mkvApprox P c χ X0 B) t n ω) -
          opinionVal (fullOpinion c χ X0 B t n ω)|,
        |(if opinionScore c (χ n ω) (mkvApprox P c χ X0 B t n ω) (X0 t ω) > (χ n ω).threshold
            then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold
            then 1 else 0)|)) P := by
    let Z := fun ω ↦ (fun i ↦ χ i ω, fun r ↦ X0 r ω)
    have hZm : Measurable Z :=
      (measurable_pi_iff.mpr hiid'.1).prodMk (measurable_pi_iff.mpr hiid'.2.1)
    have hstep := indepFun_step_prefix_bg (fun p : ℕ × Fin N ↦ hclocks'.2.1 p.1 p.2)
      hclocks'.2.2.1 hZm hclocks'.2.2.2.2 t n
    obtain ⟨Ff, hFfm, hFfeq⟩ := exists_fullOpinion_clock_factor c χ X0 B t
    let h_ui := hclocks.rateUnitInterval; let μ₀ := P.map (χ 0)
    let QM := (Fin t × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2))
    let fMkvQ : QM → Fin 2 := fun q ↦
      mkvDetOpinion c μ₀ h_ui t (q.2.1 n, fun s : Fin t ↦ (q.1 (s, n), q.2.2 s.1))
    let pMkvQ : QM → Fin K → ℝ := fun q ↦
      mkvDetPublicOpinion c μ₀ h_ui t (fun s : Fin t ↦ q.2.2 s.1)
    let pFullQ : QM → Fin K → ℝ := fun q k ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, if (q.2.1 i).community = k then opinionVal (Ff q i) else 0
    have hfn : Measurable fun q : QM ↦ q.2.1 n :=
      (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    have hx0 : Measurable fun q : QM ↦ q.2.2 t :=
      (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
    have hfMkv_m : Measurable fMkvQ := (measurable_mkvDetOpinion c μ₀ h_ui t).comp
      (hfn.prodMk (measurable_pi_iff.mpr fun s ↦
        ((measurable_pi_apply (s, n)).comp measurable_fst).prodMk
          ((measurable_pi_apply s.1).comp (measurable_snd.comp measurable_snd))))
    have hpMkv_m : Measurable pMkvQ :=
      (Measurable.of_discrete (f := mkvDetPublicOpinion c μ₀ h_ui t)).comp
        (measurable_pi_iff.mpr fun s ↦
          (measurable_pi_apply s.1).comp (measurable_snd.comp measurable_snd))
    have hpFull_m : Measurable pFullQ :=
      measurable_empOpin_on (measurable_fst.comp measurable_snd) hFfm
    let ψ : QM → ℝ × ℝ := fun q ↦ (|opinionVal (fMkvQ q) - opinionVal (Ff q n)|,
      |(if opinionScore c (q.2.1 n) (pMkvQ q) (q.2.2 t) > (q.2.1 n).threshold
          then (1 : ℝ) else 0) -
        (if opinionScore c (q.2.1 n) (pFullQ q) (q.2.2 t) > (q.2.1 n).threshold then 1 else 0)|)
    have hψm : Measurable ψ := (continuous_abs.measurable.comp
        ((measurable_opinionVal.comp hfMkv_m).sub
          (measurable_opinionVal.comp ((measurable_pi_apply n).comp hFfm)))).prodMk
      (measurable_scoreDiff c hfn hpMkv_m hpFull_m hx0)
    let Y' : Ω → ℝ × ℝ := ψ ∘ (fun ω ↦ (fun p : Fin t × Fin N ↦ B p.1.1 p.2 ω, Z ω))
    have hY'm : Measurable Y' := hψm.comp
      ((measurable_pi_iff.mpr fun (p : Fin t × Fin N) ↦ hclocks'.2.1 p.1.1 p.2).prodMk hZm)
    have hYm : Measurable fun ω ↦
        (|opinionVal (approxOpinion c χ X0 B (mkvApprox P c χ X0 B) t n ω) -
            opinionVal (fullOpinion c χ X0 B t n ω)|,
          |(if opinionScore c (χ n ω) (mkvApprox P c χ X0 B t n ω) (X0 t ω) >
                (χ n ω).threshold then (1 : ℝ) else 0) -
            (if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold
                then 1 else 0)|) := by
      rw [approxOpinion_mkvApprox]
      exact (continuous_abs.measurable.comp ((measurable_opinionVal.comp (hmkv_m n)).sub
          (measurable_opinionVal.comp (hfull_m n)))).prodMk
        (measurable_scoreDiff c (hiid'.1 n) hmkvP_m hemp_m (hiid'.2.1 t))
    refine indepFun_of_ae_eq_right (hclocks'.2.1 t n) hYm hY'm (hstep.comp measurable_id hψm) ?_
    filter_upwards [mkvOpinion_ae_eq_mkvDetOpinion c hiid hclocks t n,
      mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks t] with ω hXn hP
    refine Prod.ext ?_ ?_
    · dsimp only [Y', Function.comp_apply, ψ, fMkvQ, Z]
      rw [approxOpinion_mkvApprox, hXn, hFfeq ω n]
    · dsimp only [Y', Function.comp_apply, ψ, pMkvQ, Z]
      rw [mkvApprox_apply, hP]
      have hemp_eq : pFull ω = pFullQ (fun p : Fin t × Fin N ↦ B p.1.1 p.2 ω, Z ω) := by
        ext k; simp only [pFull, empiricalCommunityOpinion_def, pFullQ, Z]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hFfeq ω i]
      rw [hemp_eq]
  have hstep_eq := globalError_approxOpinion_succ_eq (Ptilde := mkvApprox P c χ X0 B)
    P c hiid'.1 hiid'.2.1 hclocks'.2.1
    (fun s _ ↦ measurable_mkvPublicOpinion P c χ hiid'.2.1 B s) (hclocks'.2.2.2.1 t) hind_mkv
  rw [approxOpinion_mkvApprox] at hstep_eq; rw [hstep_eq]
  have hconst (n : Fin N) (ω : Ω) :
      |(if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (mkvApprox P c χ X0 B t n ω) (X0 t ω) > (χ n ω).threshold
            then 1 else 0)| =
        |(if opinionScore c (χ n ω) (pFull ω) (X0 t ω) > (χ n ω).threshold then (1 : ℝ) else 0) -
          (if opinionScore c (χ n ω) (mkvPublicOpinion P c χ X0 B t ω) (X0 t ω) >
              (χ n ω).threshold then 1 else 0)| := by simp [mkvApprox_apply]
  dsimp only [pFull] at hconst; simp_rw [hconst]
  rw [← integral_finsetSum _ fun n _ ↦
      integrable_scoreDiff c (hiid'.1 n) hemp_m hmkvP_m (hiid'.2.1 t), ← integral_const_mul]
  simp_rw [scoreDiff_sum_eq_l1_empiricalInfluence]
  have hrec := integral_l1_empiricalInfluence_le_of_ae_mem (Ptilde := mkvApprox P c χ X0 B)
    c hiid'.1 hiid'.2.1 hclocks'.2.1 hmkv_m hmkvP_m
    (mkvPublicOpinion_ae_mem_communitySimplex c hiid hclocks t) hlip
  simp only [mkvApprox_apply] at hrec
  linarith [mul_le_mul_of_nonneg_left hrec hclocks'.1.1.le]

end OneStepRecurrence

/-! ### Theorem 3.2 macro-scale global error bounds -/

section Theorem32Bounds

/-- Abstract asynchronous and synchronous discrete Gronwall bounds for `globalError` from a
one-step recurrence and uniform local error bound `L` (Theorem 3.2 and Appendix A.2,
lines 1999--2007). -/
theorem globalError_le_geomGrowthFactor_mul {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {h K_φ L : ℝ}
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {Xtilde : ℕ → Fin N → Ω → Fin 2} {Ptilde : ℕ → Fin N → Ω → Fin K → ℝ}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (hinit : ∀ n ω, Xtilde 0 n ω = (χ n ω).initOpinion)
    (hstep : ∀ t, globalError P (fullOpinion c χ X0 B) Xtilde (t + 1) ≤
      (1 - h + h * K_φ) * globalError P (fullOpinion c χ X0 B) Xtilde t +
        h * (K_φ * localError P χ Xtilde Ptilde t +
          2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P))
    (hloc : ∀ t, localError P χ Xtilde Ptilde t ≤ L) (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) Xtilde T ≤
        h * geomGrowthFactor (1 - h + h * K_φ) T *
          (K_φ * L + 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) ∧
      globalError P (fullOpinion c χ X0 B) Xtilde T ≤
        geomGrowthFactor K_φ T *
          (K_φ * L + 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hχ0 := ((isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid).1 0
  have hh := ((isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks).1
  have hK_pos := ((isLipschitzMeanInfluence_def P c (χ 0) K_φ).mp hlip).1
  have h0 := (globalError_zero_of_init_eq P c χ X0 B Xtilde hinit).le
  have hrec (t : ℕ) : globalError P (fullOpinion c χ X0 B) Xtilde (t + 1) ≤
      (1 - h + h * K_φ) * globalError P (fullOpinion c χ X0 B) Xtilde t +
        h * (K_φ * L + 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
    (hstep t).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (hloc t) hK_pos.le) _) hh.1.le) _)
  have hasync : globalError P (fullOpinion c χ X0 B) Xtilde T ≤
      h * geomGrowthFactor (1 - h + h * K_φ) T *
        (K_φ * L + 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
    calc globalError P (fullOpinion c χ X0 B) Xtilde T
        ≤ geomGrowthFactor (1 - h + h * K_φ) T *
            (h * (K_φ * L + 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P)) :=
          le_geomGrowthFactor_mul_of_rec (by nlinarith [hh.1, hh.2]) h0 hrec T
      _ = _ := by ring
  have hL_nn : 0 ≤ L := (localError_nonneg P χ Xtilde Ptilde 0).trans (hloc 0)
  have hE_nn : 0 ≤ ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P :=
    integral_nonneg fun ω ↦ empiricalInfluenceSupNorm_nonneg P c χ hχ0 ω
  exact ⟨hasync, hasync.trans (mul_le_mul_of_nonneg_right
    (mul_geomGrowthFactor_async_le hh.1 hh.2 hK_pos.le T) (by positivity))⟩

/-- Theorem 3.2(i) general-$K$ global error bound for the common $M$-sample approximation. -/
theorem globalError_commonSampleApprox_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (commonSampleOpinion M c χ X0 B I) T ≤
      geomGrowthFactor K_φ T * (K_φ * (Real.sqrt K / Real.sqrt M) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_commonSampleApprox_succ_le c hiid hclocks hsamp hlip)
    (localError_commonSampleApprox_le c hiid hclocks hsamp) T).2

/-- Theorem 3.2(i) sharp $K \ge 2$ global error bound for the common $M$-sample approximation. -/
theorem globalError_commonSampleApprox_le_of_two_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (hK : 2 ≤ K) {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (commonSampleOpinion M c χ X0 B I) T ≤
      geomGrowthFactor K_φ T * (K_φ * (Real.sqrt ((K : ℝ) - 1) / Real.sqrt M) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_commonSampleApprox_succ_le c hiid hclocks hsamp hlip)
    (localError_commonSampleApprox_le_of_two_le hK c hiid hclocks hsamp) T).2

/-- Theorem 3.2(i) exact $K = 1$ global error bound for the common $M$-sample approximation. -/
theorem globalError_commonSampleApprox_one_le {Ω : Type*} [MeasurableSpace Ω] {N M₀ : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin 1) (Fin 1) ℝ)
    {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures 1 M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (commonSampleOpinion M c χ X0 B I) T ≤
      geomGrowthFactor K_φ T * (K_φ * (1 / (2 * Real.sqrt M)) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_commonSampleApprox_succ_le c hiid hclocks hsamp hlip)
    (localError_commonSampleApprox_one_le c hiid hclocks hsamp) T).2

/-- Theorem 3.2(i) general-$K$ global error bound for the independent $M$-sample approximation. -/
theorem globalError_indepSampleApprox_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (indepSampleOpinion M c χ X0 B I) T ≤
      geomGrowthFactor K_φ T * (K_φ * (Real.sqrt K / Real.sqrt M) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_indepSampleApprox_succ_le c hiid hclocks hsamp hlip)
    (localError_indepSampleApprox_le c hiid hclocks hsamp) T).2

/-- Theorem 3.2(i) sharp $K \ge 2$ global error bound for the independent $M$-sample
approximation. -/
theorem globalError_indepSampleApprox_le_of_two_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (hK : 2 ≤ K) {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (indepSampleOpinion M c χ X0 B I) T ≤
      geomGrowthFactor K_φ T * (K_φ * (Real.sqrt ((K : ℝ) - 1) / Real.sqrt M) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_indepSampleApprox_succ_le c hiid hclocks hsamp hlip)
    (localError_indepSampleApprox_le_of_two_le hK c hiid hclocks hsamp) T).2

/-- Theorem 3.2(i) exact $K = 1$ global error bound for the independent $M$-sample
approximation. -/
theorem globalError_indepSampleApprox_one_le {Ω : Type*} [MeasurableSpace Ω] {N M₀ : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (c : Matrix (Fin 1) (Fin 1) ℝ)
    {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures 1 M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (indepSampleOpinion M c χ X0 B I) T ≤
      geomGrowthFactor K_φ T * (K_φ * (1 / (2 * Real.sqrt M)) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_indepSampleApprox_succ_le c hiid hclocks hsamp hlip)
    (localError_indepSampleApprox_one_le c hiid hclocks hsamp) T).2

/-- Theorem 3.2(ii) general-$K$ global error bound for the McKean--Vlasov approximation. -/
theorem globalError_mkvApprox_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T ≤
      geomGrowthFactor K_φ T * (K_φ * (Real.sqrt K / Real.sqrt N) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_mkvApprox_succ_le c hiid hclocks hlip)
    (localError_mkvApprox_le c hiid hclocks) T).2

/-- Theorem 3.2(ii) sharp $K \ge 2$ global error bound for the McKean--Vlasov approximation. -/
theorem globalError_mkvApprox_le_of_two_le {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (hK : 2 ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ) (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T ≤
      geomGrowthFactor K_φ T * (K_φ * (Real.sqrt ((K : ℝ) - 1) / Real.sqrt N) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_mkvApprox_succ_le c hiid hclocks hlip)
    (localError_mkvApprox_le_of_two_le hK c hiid hclocks) T).2

/-- Theorem 3.2(ii) exact $K = 1$ global error bound for the McKean--Vlasov approximation. -/
theorem globalError_mkvApprox_one_le {Ω : Type*} [MeasurableSpace Ω] {N M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Matrix (Fin 1) (Fin 1) ℝ) {h K_φ : ℝ}
    {χ : Fin N → Ω → AgentFeatures 1 M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (T : ℕ) :
    globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T ≤
      geomGrowthFactor K_φ T * (K_φ * (1 / (2 * Real.sqrt N)) +
        2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) :=
  (globalError_le_geomGrowthFactor_mul c hiid hclocks hlip (fun _ _ ↦ rfl)
    (globalError_mkvApprox_succ_le c hiid hclocks hlip)
    (localError_mkvApprox_one_le c hiid hclocks) T).2

end Theorem32Bounds

/-! ### Remark 3.1 uniform-in-time bounds in the strictly contracting regime ($K_\phi < 1$) -/

section ContractingRemark31

/-- Four-term Remark 3.1(2) $\ell_1$ comparison bound when `Ptilde T n` lies in
`communitySimplex K` almost surely (lines 839--846). -/
theorem integral_l1Dist_approx_mkvPublicOpinion_le_of_ae_mem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hX0 : ∀ t, Measurable (X0 t)) (hB : ∀ t i, Measurable (B t i))
    (hPtilde : ∀ t i, Measurable (Ptilde t i)) {T : ℕ} {n : Fin N}
    (hPtilde_ae : ∀ᵐ ω ∂P, Ptilde T n ω ∈ communitySimplex K) :
    ∫ ω, (∑ k : Fin K, |Ptilde T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) ∂P ≤
      localError P χ (approxOpinion c χ X0 B Ptilde) Ptilde T +
        globalError P (fullOpinion c χ X0 B) (approxOpinion c χ X0 B Ptilde) T +
        globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T +
        localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T := by
  let κ : Fin N → Ω → Fin K := fun i ω' ↦ (χ i ω').community
  let pApp := empiricalCommunityOpinion κ (approxOpinion c χ X0 B Ptilde T)
  let pFull := empiricalCommunityOpinion κ (fullOpinion c χ X0 B T)
  let pMkvE := empiricalCommunityOpinion κ (mkvOpinion P c χ X0 B T)
  let pMkv := mkvPublicOpinion P c χ X0 B T
  have happ_m := measurable_approxOpinion c hχ hX0 hB hPtilde T
  have hfull_m := measurable_fullOpinion c hχ hX0 hB T
  have hmkv_m := measurable_mkvOpinion P c hχ hX0 hB T
  have hemp_int {X : Fin N → Ω → Fin 2} (hX : ∀ i, Measurable (X i)) (k : Fin K) :
      Integrable (fun ω ↦ empiricalCommunityOpinion κ X ω k) P :=
    Integrable.of_bound (measurable_empiricalCommunityOpinion_apply
      (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hX k).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        have hm := empiricalCommunityOpinion_mem_communitySimplex κ X ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hm.1 k)]
        exact coord_le_one_of_mem_communitySimplex hm k)
  have hP_int (k : Fin K) : Integrable (fun ω ↦ Ptilde T n ω k) P :=
    Integrable.of_bound ((measurable_pi_apply k).comp (hPtilde T n)).aestronglyMeasurable 1
      (hPtilde_ae.mono fun ω hm ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hm.1 k)]
        exact coord_le_one_of_mem_communitySimplex hm k)
  have hmkv_int (k : Fin K) : Integrable (fun ω ↦ pMkv ω k) P :=
    integrable_condExp (m := influencerFiltration X0 T) (m₀ := mΩ) (μ := P)
      (f := fun ω' ↦ if (χ 0 ω').community = k
        then opinionVal (mkvOpinion P c χ X0 B T 0 ω') else 0)
  let f1 (ω : Ω) := ∑ k : Fin K, |Ptilde T n ω k - pApp ω k|
  let f2 (ω : Ω) := (N : ℝ)⁻¹ * ∑ i : Fin N,
    |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) - opinionVal (fullOpinion c χ X0 B T i ω)|
  let f3 (ω : Ω) := (N : ℝ)⁻¹ * ∑ i : Fin N,
    |opinionVal (mkvOpinion P c χ X0 B T i ω) - opinionVal (fullOpinion c χ X0 B T i ω)|
  let f4 (ω : Ω) := ∑ k : Fin K, |pMkv ω k - pMkvE ω k|
  have hlhs := integrable_finsetSum Finset.univ (f := fun k ω ↦ |Ptilde T n ω k - pMkv ω k|)
    fun k _ ↦ ((hP_int k).sub (hmkv_int k)).abs
  have h1 := integrable_finsetSum Finset.univ (f := fun k ω ↦ |Ptilde T n ω k - pApp ω k|)
    fun k _ ↦ ((hP_int k).sub (hemp_int happ_m k)).abs
  have h2 := integrable_opinionDiff_loc (P := P) happ_m hfull_m
  have h3 := integrable_opinionDiff_loc (P := P) hmkv_m hfull_m
  have h4 := integrable_finsetSum Finset.univ (f := fun k ω ↦ |pMkv ω k - pMkvE ω k|)
    fun k _ ↦ ((hmkv_int k).sub (hemp_int hmkv_m k)).abs
  have hpt (ω : Ω) : (∑ k : Fin K, |Ptilde T n ω k - pMkv ω k|) ≤
      f1 ω + f2 ω + f3 ω + f4 ω := by
    have htri : (∑ k : Fin K, |Ptilde T n ω k - pMkv ω k|) ≤
        f1 ω + (∑ k : Fin K, |pApp ω k - pFull ω k|) +
          (∑ k : Fin K, |pFull ω k - pMkvE ω k|) + f4 ω := by
      simp only [f1, f4, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have ha := abs_sub_le (Ptilde T n ω k) (pApp ω k) (pMkv ω k)
      have hb := abs_sub_le (pApp ω k) (pFull ω k) (pMkv ω k)
      have hc := abs_sub_le (pFull ω k) (pMkvE ω k) (pMkv ω k)
      rw [abs_sub_comm (pMkvE ω k)] at hc; linarith
    have hb1 := empiricalCommunityOpinion_l1_le χ (approxOpinion c χ X0 B Ptilde T)
      (fullOpinion c χ X0 B T) ω
    simp_rw [abs_sub_comm (opinionVal (fullOpinion c χ X0 B T _ ω))] at hb1
    have hb2 := empiricalCommunityOpinion_l1_le χ (fullOpinion c χ X0 B T)
      (mkvOpinion P c χ X0 B T) ω
    dsimp only [pApp, pFull, pMkvE, f2, f3] at htri ⊢; linarith
  have ha := integral_add ((h1.add h2).add h3) h4
  have hb := integral_add (h1.add h2) h3
  have hc := integral_add h1 h2
  dsimp only [Pi.add_apply] at ha hb hc
  calc ∫ ω, (∑ k : Fin K, |Ptilde T n ω k - pMkv ω k|) ∂P
      ≤ ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂P :=
        integral_mono hlhs (((h1.add h2).add h3).add h4) hpt
    _ = (∫ ω, f1 ω ∂P) + (∫ ω, f2 ω ∂P) + (∫ ω, f3 ω ∂P) + ∫ ω, f4 ω ∂P := by rw [ha, hb, hc]
    _ ≤ _ := by
        dsimp only [f1, f2, f3, f4, pApp, pMkv, pMkvE, κ, globalError_def]
        gcongr
        · exact le_localError P χ (approxOpinion c χ X0 B Ptilde) Ptilde T n
        · simpa [mkvApprox_apply] using
            le_localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T 0

private lemma contracting_sum_le {K_φ A E g l : ℝ} {T : ℕ}
    (hK0 : 0 ≤ K_φ) (hK1 : K_φ < 1) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hg : g ≤ geomGrowthFactor K_φ T * (K_φ * A + E)) (hl : l ≤ A) :
    g + l ≤ (1 - K_φ)⁻¹ * (A + E) := by
  have hpos : 0 < 1 - K_φ := sub_pos.mpr hK1
  have hg' := hg.trans (mul_le_mul_of_nonneg_right
    (geomGrowthFactor_le_inv_one_sub hK0 hK1 T) (by positivity))
  have hid : (1 - K_φ)⁻¹ * (K_φ * A + E) + A = (1 - K_φ)⁻¹ * (A + E) := by
    field_simp [hpos.ne']; ring
  linarith

private lemma two_mul_integral_supNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    {χ : Fin N → Ω → AgentFeatures K M₀} (hχ0 : Measurable (χ 0)) :
    0 ≤ 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P :=
  mul_nonneg zero_le_two (integral_nonneg fun ω ↦ empiricalInfluenceSupNorm_nonneg P c χ hχ0 ω)

/-- Remark 3.1(1) uniform-in-time $\ell_1$ bound between $\mathbf{P}^N(T)$ and
$\mathbf{P}^{\mathrm{MKV}}(T)$ when $K_\phi < 1$ (lines 825--834). -/
theorem integral_l1Dist_empirical_mkvPublicOpinion_le_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ) (hK_lt : K_φ < 1) (T : ℕ) :
    ∫ ω, (∑ k : Fin K, |empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
        mkvPublicOpinion P c χ X0 B T ω k|) ∂P ≤
      (1 - K_φ)⁻¹ *
        (Real.sqrt K / Real.sqrt N + 2 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hK_pos := ((isLipschitzMeanInfluence_def P c (χ 0) K_φ).mp hlip).1
  exact (integral_l1Dist_empirical_mkvPublicOpinion_le P c χ X0 B hiid'.1 hiid'.2.1 hclocks'.2.1
      T).trans (contracting_sum_le hK_pos.le hK_lt (by positivity)
      (two_mul_integral_supNorm_nonneg P c (hiid'.1 0))
      (globalError_mkvApprox_le c hiid hclocks hlip T) (localError_mkvApprox_le c hiid hclocks T))

/-- Remark 3.1(2) uniform-in-time $\ell_1$ bound between the common $M$-sample survey
approximation $\tilde{\mathbf{P}}_n(T)$ and $\mathbf{P}^{\mathrm{MKV}}(T)$ when $K_\phi < 1$
(lines 835--850). -/
theorem integral_l1Dist_commonSampleApprox_mkvPublicOpinion_le_of_lt_one {Ω : Type*}
    [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsCommonUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (hK_lt : K_φ < 1) (T : ℕ) (n : Fin N) :
    ∫ ω, (∑ k : Fin K,
        |commonSampleApprox M c χ X0 B I T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) ∂P ≤
      (1 - K_φ)⁻¹ * (Real.sqrt K / Real.sqrt M + Real.sqrt K / Real.sqrt N +
        4 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hsamp' := (isCommonUniformSample_def P M χ X0 B I).mp hsamp
  have hK_pos := ((isLipschitzMeanInfluence_def P c (χ 0) K_φ).mp hlip).1
  have hE_nn := two_mul_integral_supNorm_nonneg P c (hiid'.1 0)
  have h4 := integral_l1Dist_approx_mkvPublicOpinion_le_of_ae_mem P c χ X0 B
    (commonSampleApprox M c χ X0 B I) hiid'.1 hiid'.2.1 hclocks'.2.1
    (measurable_commonSampleApprox M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1) (n := n)
    (ae_mem_communitySimplex_of_hasLaw_powersetCard (hsamp'.2.2.1 T) (hsamp'.2.2.2.2.1 T))
  rw [approxOpinion_commonSampleApprox] at h4
  have hbM := contracting_sum_le hK_pos.le hK_lt (by positivity) hE_nn
    (globalError_commonSampleApprox_le c hiid hclocks hsamp hlip T)
    (localError_commonSampleApprox_le c hiid hclocks hsamp T)
  have hbN := contracting_sum_le hK_pos.le hK_lt (by positivity) hE_nn
    (globalError_mkvApprox_le c hiid hclocks hlip T) (localError_mkvApprox_le c hiid hclocks T)
  linarith

/-- Remark 3.1(2) uniform-in-time $\ell_1$ bound between the independent $M$-sample survey
approximation $\tilde{\mathbf{P}}_n(T)$ and $\mathbf{P}^{\mathrm{MKV}}(T)$ when $K_\phi < 1$
(lines 835--850). -/
theorem integral_l1Dist_indepSampleApprox_mkvPublicOpinion_le_of_lt_one {Ω : Type*}
    [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {h K_φ : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2} {I : ℕ → Fin N → Ω → Finset (Fin N)}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0) (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (hsamp : IsIndepUniformSample P M χ X0 B I) (hlip : IsLipschitzMeanInfluence P c (χ 0) K_φ)
    (hK_lt : K_φ < 1) (T : ℕ) (n : Fin N) :
    ∫ ω, (∑ k : Fin K,
        |indepSampleApprox M c χ X0 B I T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) ∂P ≤
      (1 - K_φ)⁻¹ * (Real.sqrt K / Real.sqrt M + Real.sqrt K / Real.sqrt N +
        4 * ∫ ω, empiricalInfluenceSupNorm P c χ ω ∂P) := by
  have hiid' := (isIIDFeaturesIndepInfluencers_def P χ X0).mp hiid
  have hclocks' := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  have hsamp' := (isIndepUniformSample_def P M χ X0 B I).mp hsamp
  have hK_pos := ((isLipschitzMeanInfluence_def P c (χ 0) K_φ).mp hlip).1
  have hE_nn := two_mul_integral_supNorm_nonneg P c (hiid'.1 0)
  have h4 := integral_l1Dist_approx_mkvPublicOpinion_le_of_ae_mem P c χ X0 B
    (indepSampleApprox M c χ X0 B I) hiid'.1 hiid'.2.1 hclocks'.2.1
    (measurable_indepSampleApprox M c hiid'.1 hiid'.2.1 hclocks'.2.1 hsamp'.2.2.1) (n := n)
    (ae_mem_communitySimplex_of_hasLaw_powersetCard (hsamp'.2.2.1 T n) (hsamp'.2.2.2.2.1 T n))
  rw [approxOpinion_indepSampleApprox] at h4
  have hbM := contracting_sum_le hK_pos.le hK_lt (by positivity) hE_nn
    (globalError_indepSampleApprox_le c hiid hclocks hsamp hlip T)
    (localError_indepSampleApprox_le c hiid hclocks hsamp T)
  have hbN := contracting_sum_le hK_pos.le hK_lt (by positivity) hE_nn
    (globalError_mkvApprox_le c hiid hclocks hlip T) (localError_mkvApprox_le c hiid hclocks T)
  linarith

end ContractingRemark31

end Papers.arxiv_2306_16553
