module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v2), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Appendix A Tools for Balanced Allocations in Batches

This module formalizes Appendix A.1 ("Auxiliary Probabilistic Claims") and Lemma A.4 of
Appendix A.2 ("Concentration Inequalities", lines 1348–1466) of Dimitrios Los and Thomas
Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices* (`arXiv:2302.04399`).
Definition A.5 and Theorem A.6 (`kutin_3_3`) live in
`Papers.«arxiv-2302.04399».KutinBoundedDifferences`.

## Main declarations

- **Lemma A.1 (`\label{lem:geometric_arithmetic}`)**:
  `Papers.«arxiv-2302.04399».geometric_arithmetic_fin`,
  `Papers.«arxiv-2302.04399».geometric_arithmetic`,
  `Papers.«arxiv-2302.04399».geometric_arithmetic_integral`,
  `Papers.«arxiv-2302.04399».geometric_arithmetic_condExp_fin`,
  `Papers.«arxiv-2302.04399».geometric_arithmetic_condExp`,
  `Papers.«arxiv-2302.04399».lem_geometric_arithmetic_fin`,
  `Papers.«arxiv-2302.04399».lem_geometric_arithmetic`,
  `Papers.«arxiv-2302.04399».lem_geometric_arithmetic_of_comap_le`,
  `Papers.«arxiv-2302.04399».lem_geometric_arithmetic_nonMarkov_counterexample`.
- **Lemma A.2 (`\label{lem:quasilem2}`)**:
  `Papers.«arxiv-2302.04399».vecInner`, `Papers.«arxiv-2302.04399».Majorizes`,
  `Papers.«arxiv-2302.04399».vecInner_le_of_majorizes`,
  `Papers.«arxiv-2302.04399».quasilem2`,
  `Papers.«arxiv-2302.04399».vecInner_le_of_suffix_majorizes_of_monotone`.
- **Lemma A.3 (`\label{lem:binomial}`)**:
  `Papers.«arxiv-2302.04399».binomial_anti_concentration_explicit`,
  `Papers.«arxiv-2302.04399».binomial_anti_concentration_pos`,
  `Papers.«arxiv-2302.04399».lem_binomial`,
  `Papers.«arxiv-2302.04399».measureReal_ge_add_sqrt_mul_log_of_hasLaw_binomial`.
- **Lemma A.4 (`\label{lem:chernoff}`)**:
  `Papers.«arxiv-2302.04399».chernoff_upper_mean_bennettRate`,
  `Papers.«arxiv-2302.04399».chernoff_upper_mean_rational`,
  `Papers.«arxiv-2302.04399».chernoff_upper_mean_div_three`,
  `Papers.«arxiv-2302.04399».binomial_chernoff_upper_mean_div_three`,
  `Papers.«arxiv-2302.04399».chernoff_div_three_counterexample_of_one_lt_delta`.

## Source correspondence

- Lemma A.1 (`\label{lem:geometric_arithmetic}`, lines 1356–1379):
  `geometric_arithmetic_fin`, `geometric_arithmetic`, `geometric_arithmetic_integral`,
  `geometric_arithmetic_condExp_fin`, `geometric_arithmetic_condExp`,
  `lem_geometric_arithmetic_fin`, `lem_geometric_arithmetic`,
  `lem_geometric_arithmetic_of_comap_le`, `lem_geometric_arithmetic_nonMarkov_counterexample`.
- Lemma A.2 (`\label{lem:quasilem2}`, lines 1381–1387):
  `vecInner`, `Majorizes`, `vecInner_le_of_majorizes`, `quasilem2`,
  `vecInner_le_of_suffix_majorizes_of_monotone`.
- Lemma A.3 (`\label{lem:binomial}`, lines 1392–1450):
  `binomial_anti_concentration_explicit`, `binomial_anti_concentration_pos`, `lem_binomial`,
  `measureReal_ge_add_sqrt_mul_log_of_hasLaw_binomial`.
- Lemma A.4 (`\label{lem:chernoff}`, lines 1458–1463):
  `chernoff_upper_mean_bennettRate`, `chernoff_upper_mean_rational`,
  `chernoff_upper_mean_div_three`, `binomial_chernoff_upper_mean_div_three`.

## Formalization notes

- In Lemma A.1 (`\label{lem:geometric_arithmetic}`, lines 1356–1379), lines 1356–1366 omit a
  filtration or Markov-nesting assumption (`σ(X 0) ≤ ℱ i` or `σ(X 0) ≤ σ(X i)`), which is
  implicitly invoked via the tower property at line 1374 and in the filtered application at line
  1116. Without it, `lem_geometric_arithmetic_nonMarkov_counterexample` gives a counterexample on
  `Ber(1 / 10)`. We prove the repaired filtered conditional-expectation bounds
  `lem_geometric_arithmetic` (`Filtration ℕ mΩ`), `geometric_arithmetic_condExp`, and
  `lem_geometric_arithmetic_of_comap_le`.
- In Lemma A.3 (`\label{lem:binomial}`, lines 1392–1448), line 1393 states `∃ κ ≥ 0` for all
  `m, n` with `m ≥ n * log n`, whereas the proof (lines 1443–1448) sets `κ = ξ / 100 > 0` and uses
  an asymptotic comparison holding for sufficiently large `n`: at `n = 2, m = 2, p = 1 / 2`,
  `Bin(2, 1 / 2).real {k | 1 + κ * √(log 2) ≤ k} ≤ 3 / 4 < 2 ^ (-ξ / 2)` for all `κ ≥ 0` and
  `ξ ∈ (0, 4 / 5]` (formalized in `lem_binomial_counterexample_n_eq_two` in `LowerBounds.lean`).
  We prove the explicit-threshold bound `binomial_anti_concentration_explicit` (`κ = ξ / 100`)
  and the asymptotic positive-`κ` statement `binomial_anti_concentration_pos` / `lem_binomial`.
- In Lemma A.4 (`\label{lem:chernoff}`, lines 1458–1463), the quadratic rate
  `exp (-δ ^ 2 * μ_H / 3)` is stated for arbitrary `δ ≥ 0` without the standard hypothesis `δ ≤ 1`
  (in Theorem 5.2, line 1189, it is only applied to `δ = C * √((n / b) * log n) ≤ 1`). For
  `δ > 1`, the `/ 3` exponent fails because `bennettRate δ = (1 + δ) * log (1 + δ) - δ` grows as
  `(1 + δ) * log (1 + δ)` rather than `δ ^ 2 / 3`: we prove `chernoff_upper_mean_div_three` for
  `δ ∈ [0, 1]`, the rational rate `chernoff_upper_mean_rational` for all `δ ≥ 0`, and the
  counterexample `chernoff_div_three_counterexample_of_one_lt_delta` at
  `n = 1, p = 1 / 12, μ_H = μ, δ = 11`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology unitInterval

namespace Papers.arxiv_2302_04399

/-! ### 1. Lemma A.1: Geometric-Arithmetic Recurrence Inequality -/

section GeometricArithmetic

/-- **Lemma A.1, finite-sum form (`\label{lem:geometric_arithmetic}`, lines 1368–1377)**:
if a real sequence `X : ℕ → ℝ` satisfies `X (i + 1) ≤ X i * a + b` for all `i : ℕ` with `0 ≤ a`,
then `X i ≤ X 0 * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j` for every `i : ℕ`. -/
theorem geometric_arithmetic_fin {X : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ i : ℕ, X (i + 1) ≤ X i * a + b) (i : ℕ) :
    X i ≤ X 0 * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ', pow_succ]
    calc
      X (i + 1) ≤ X i * a + b := hstep i
      _ ≤ (X 0 * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j) * a + b := by gcongr
      _ = X 0 * (a ^ i * a) + b * ((∑ j ∈ Finset.range i, a ^ j) * a + 1) := by ring
      _ = X 0 * (a ^ i * a) + b * ((∑ j ∈ Finset.range i, a ^ (j + 1)) + a ^ 0) := by
        rw [Finset.sum_mul, pow_zero]
        simp_rw [pow_succ]

/-- **Lemma A.1 (`\label{lem:geometric_arithmetic}`, lines 1356–1379)**:
if `X : ℕ → ℝ` satisfies `X (i + 1) ≤ X i * a + b` for all `i : ℕ` with `0 ≤ a`, `a < 1`, and
`0 ≤ b`, then `X i ≤ X 0 * a ^ i + b / (1 - a)` for all `i : ℕ`. -/
theorem geometric_arithmetic {X : ℕ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hstep : ∀ i : ℕ, X (i + 1) ≤ X i * a + b) (i : ℕ) :
    X i ≤ X 0 * a ^ i + b / (1 - a) := by
  refine (geometric_arithmetic_fin ha0 hstep i).trans ?_
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hsum : ∑ j ∈ Finset.range i, a ^ j ≤ 1 / (1 - a) := by
    rw [le_div_iff₀ h1a, geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg ha0 i)
  calc
    X 0 * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j
      ≤ X 0 * a ^ i + b * (1 / (1 - a)) := by gcongr
    _ = X 0 * a ^ i + b / (1 - a) := by ring

/-- **Lemma A.1, unconditional expectation form (`\label{lem:geometric_arithmetic}`, lines
1356–1366)**:
for a sequence of random variables `X : ℕ → Ω → ℝ` on `(Ω, P)` whose expectations satisfy
`∫ ω, X (i + 1) ω ∂P ≤ (∫ ω, X i ω ∂P) * a + b` with `0 ≤ a < 1` and `0 ≤ b`, we have
`∫ ω, X i ω ∂P ≤ (∫ ω, X 0 ω ∂P) * a ^ i + b / (1 - a)` for all `i : ℕ`. -/
theorem geometric_arithmetic_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℕ → Ω → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hstep : ∀ i : ℕ, (∫ ω, X (i + 1) ω ∂P) ≤ (∫ ω, X i ω ∂P) * a + b) (i : ℕ) :
    (∫ ω, X i ω ∂P) ≤ (∫ ω, X 0 ω ∂P) * a ^ i + b / (1 - a) :=
  geometric_arithmetic (X := fun j ↦ ∫ ω, X j ω ∂P) ha0 ha1 hb hstep i

/-- **Lemma A.1, general filtered conditional-expectation finite-sum form
(`\label{lem:geometric_arithmetic}`, lines 1368–1377)**:
for any family of sub-σ-algebras `ℱ : ℕ → MeasurableSpace Ω` with `ℱ 0 ≤ ℱ i ≤ mΩ`, if `X 0` is
`ℱ 0`-measurable, each `X i` is `P`-integrable, `0 ≤ a`, and
`P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b` for all `i : ℕ`, then
`P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j` for all `i : ℕ`. -/
theorem geometric_arithmetic_condExp_fin {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ_le : ∀ i : ℕ, ℱ i ≤ mΩ) (hℱ_sub : ∀ i : ℕ, ℱ 0 ≤ ℱ i)
    {X : ℕ → Ω → ℝ} (hX0 : Measurable[ℱ 0] (X 0))
    (hX_int : ∀ i : ℕ, Integrable (X i) P) {a b : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ i : ℕ, P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b) (i : ℕ) :
    P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j := by
  induction i with
  | zero =>
    have h0 : P[X 0 | ℱ 0] = X 0 :=
      condExp_of_stronglyMeasurable (hℱ_le 0) hX0.stronglyMeasurable (hX_int 0)
    rw [h0]
    exact Filter.Eventually.of_forall fun ω ↦ by simp
  | succ i ih =>
    have htower : P[P[X (i + 1) | ℱ i] | ℱ 0] =ᵐ[P] P[X (i + 1) | ℱ 0] :=
      condExp_condExp_of_le (hℱ_sub i) (hℱ_le i)
    have hmono : P[P[X (i + 1) | ℱ i] | ℱ 0] ≤ᵐ[P] P[fun ω ↦ X i ω * a + b | ℱ 0] :=
      condExp_mono integrable_condExp (((hX_int i).mul_const a).add (integrable_const b))
        (hstep i)
    have hrhs_eq : (fun ω ↦ X i ω * a + b) = a • X i + fun _ ↦ b := by
      ext ω; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hadd : P[a • X i + fun _ ↦ b | ℱ 0] =ᵐ[P]
        P[a • X i | ℱ 0] + P[fun _ ↦ b | ℱ 0] :=
      condExp_add ((hX_int i).smul a) (integrable_const b) (ℱ 0)
    have hsmul : P[a • X i | ℱ 0] =ᵐ[P] a • P[X i | ℱ 0] :=
      condExp_smul a (X i) (ℱ 0)
    have hconst : P[fun _ : Ω ↦ b | ℱ 0] = fun _ ↦ b :=
      condExp_const (hℱ_le 0) b
    filter_upwards [htower, hmono, hrhs_eq ▸ hadd, hsmul, ih] with ω h1 h2 h3 h4 hih
    have hstep_ω : P[X (i + 1) | ℱ 0] ω ≤ P[X i | ℱ 0] ω * a + b := by
      have h3' : P[fun ω' ↦ X i ω' * a + b | ℱ 0] ω =
          P[a • X i | ℱ 0] ω + P[fun _ ↦ b | ℱ 0] ω := h3
      rw [hconst] at h3'
      have h4' : P[a • X i | ℱ 0] ω = a * P[X i | ℱ 0] ω := h4
      linarith [h1, h2, h3', h4']
    rw [Finset.sum_range_succ', pow_succ]
    calc
      P[X (i + 1) | ℱ 0] ω ≤ P[X i | ℱ 0] ω * a + b := hstep_ω
      _ ≤ (X 0 ω * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j) * a + b := by gcongr
      _ = X 0 ω * (a ^ i * a) + b * ((∑ j ∈ Finset.range i, a ^ j) * a + 1) := by ring
      _ = X 0 ω * (a ^ i * a) + b * ((∑ j ∈ Finset.range i, a ^ (j + 1)) + a ^ 0) := by
        rw [Finset.sum_mul, pow_zero]
        simp_rw [pow_succ]

/-- **Lemma A.1, general filtered conditional-expectation form
(`\label{lem:geometric_arithmetic}`, lines 1356–1379)**:
for any family `ℱ : ℕ → MeasurableSpace Ω` with `ℱ 0 ≤ ℱ i ≤ mΩ`, if `X 0` is `ℱ 0`-measurable,
each `X i` is `P`-integrable, `0 ≤ a < 1`, `0 ≤ b`, and
`P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b` for all `i : ℕ`, then
`P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b / (1 - a)` for all `i : ℕ`. -/
theorem geometric_arithmetic_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ_le : ∀ i : ℕ, ℱ i ≤ mΩ) (hℱ_sub : ∀ i : ℕ, ℱ 0 ≤ ℱ i)
    {X : ℕ → Ω → ℝ} (hX0 : Measurable[ℱ 0] (X 0))
    (hX_int : ∀ i : ℕ, Integrable (X i) P) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hstep : ∀ i : ℕ, P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b) (i : ℕ) :
    P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hsum : ∑ j ∈ Finset.range i, a ^ j ≤ 1 / (1 - a) := by
    rw [le_div_iff₀ h1a, geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg ha0 i)
  refine (geometric_arithmetic_condExp_fin P ℱ hℱ_le hℱ_sub hX0 hX_int ha0 hstep i).mono
    fun ω hω ↦ hω.trans ?_
  calc
    X 0 ω * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j
      ≤ X 0 ω * a ^ i + b * (1 / (1 - a)) := by gcongr
    _ = X 0 ω * a ^ i + b / (1 - a) := by ring

/-- **Lemma A.1 (`\label{lem:geometric_arithmetic}`, finite-sum filtration form, lines
1368–1377)**:
for any filtration `ℱ : Filtration ℕ mΩ`, if `X 0` is `ℱ 0`-measurable, each `X i` is
`P`-integrable, `0 ≤ a`, and `P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b` for all `i : ℕ`,
then `P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j` for all
`i : ℕ`. -/
theorem lem_geometric_arithmetic_fin {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → ℝ} (hX0 : Measurable[ℱ 0] (X 0))
    (hX_int : ∀ i : ℕ, Integrable (X i) P) {a b : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ i : ℕ, P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b) (i : ℕ) :
    P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b * ∑ j ∈ Finset.range i, a ^ j :=
  geometric_arithmetic_condExp_fin P ℱ ℱ.le (fun i ↦ ℱ.mono (Nat.zero_le i))
    hX0 hX_int ha hstep i

/-- **Lemma A.1 (`\label{lem:geometric_arithmetic}`, repaired filtration form, lines 1356–1379)**:
for any filtration `ℱ : Filtration ℕ mΩ`, if `X 0` is `ℱ 0`-measurable, each `X i` is
`P`-integrable, `0 ≤ a < 1`, `0 ≤ b`, and `P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b` for
all `i : ℕ`, then `P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b / (1 - a)` for all `i : ℕ`. -/
theorem lem_geometric_arithmetic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → ℝ} (hX0 : Measurable[ℱ 0] (X 0))
    (hX_int : ∀ i : ℕ, Integrable (X i) P) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hstep : ∀ i : ℕ, P[X (i + 1) | ℱ i] ≤ᵐ[P] fun ω ↦ X i ω * a + b) (i : ℕ) :
    P[X i | ℱ 0] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b / (1 - a) :=
  geometric_arithmetic_condExp P ℱ ℱ.le (fun i ↦ ℱ.mono (Nat.zero_le i))
    hX0 hX_int ha0 ha1 hb hstep i

/-- **Lemma A.1, nested-σ-algebra repair (`\label{lem:geometric_arithmetic}`, lines 1356–1379)**:
when the generated σ-algebras satisfy `σ(X 0) ≤ σ(X i)` for every `i : ℕ` (the hypothesis
implicitly used in the tower equality at `main.tex:1374`), conditioning on `X i` implies
`P[X i | σ(X 0)] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ i + b / (1 - a)`. -/
theorem lem_geometric_arithmetic_of_comap_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (hX_int : ∀ i : ℕ, Integrable (X i) P)
    (hsub : ∀ i : ℕ,
      MeasurableSpace.comap (X 0) inferInstance ≤ MeasurableSpace.comap (X i) inferInstance)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hstep : ∀ i : ℕ,
      P[X (i + 1) | MeasurableSpace.comap (X i) inferInstance] ≤ᵐ[P] fun ω ↦ X i ω * a + b)
    (i : ℕ) :
    P[X i | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
      fun ω ↦ X 0 ω * a ^ i + b / (1 - a) :=
  geometric_arithmetic_condExp P (fun j ↦ MeasurableSpace.comap (X j) inferInstance)
    (fun j ↦ (hX_meas j).comap_le) hsub (comap_measurable (X 0)) hX_int ha0 ha1 hb hstep i

/-- **Counterexample to the literal unfiltered / non-Markov statement of Lemma A.1
(`\label{lem:geometric_arithmetic}`, `main.tex:1356–1366`)**:
on `(ℕ, Ber(1, 0, 1/10))` with `a = 1 / 2 ∈ (0, 1)` and `b = 1 > 0`, the sequence
`X 0 = X 2 = 10 * 1_{1}` and `X i = 0` (`i ∉ {0, 2}`) satisfies
`P[X (i + 1) | σ(X i)] ≤ᵐ[P] fun ω ↦ X i ω * a + b` for all `i : ℕ`, yet
`P.real {ω | X 0 ω * a ^ 2 + b / (1 - a) < P[X 2 | σ(X 0)] ω} = 1 / 10 > 0` (at `ω = 1`,
`P[X 2 | σ(X 0)] 1 = 10 > 4.5`), refuting `P[X 2 | σ(X 0)] ≤ᵐ[P] fun ω ↦ X 0 ω * a ^ 2 +
b / (1 - a)`. -/
theorem lem_geometric_arithmetic_nonMarkov_counterexample :
    let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let P : Measure ℕ := Ber((1 : ℕ), 0, p)
    let X : ℕ → ℕ → ℝ := fun i ω ↦
      match i with
      | 0 => if ω = 1 then 10 else 0
      | 2 => if ω = 1 then 10 else 0
      | _ => 0
    let a : ℝ := 1 / 2
    let b : ℝ := 1
    IsProbabilityMeasure P ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧
      (∀ i : ℕ, Measurable (X i) ∧ Integrable (X i) P) ∧
      (∀ i : ℕ, P[X (i + 1) | MeasurableSpace.comap (X i) inferInstance] ≤ᵐ[P]
        fun ω ↦ X i ω * a + b) ∧
      0 < P.real {ω | X 0 ω * a ^ 2 + b / (1 - a) <
        P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ω} ∧
      ¬ (P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun ω ↦ X 0 ω * a ^ 2 + b / (1 - a)) := by
  intro p P X a b
  have hP : IsProbabilityMeasure P := inferInstance
  have hX_meas : ∀ i : ℕ, Measurable (X i) := fun _ ↦ .of_discrete
  have hX_int : ∀ i : ℕ, Integrable (X i) P := fun i ↦
    (integrable_const (10 : ℝ)).mono' (hX_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rcases i with _ | _ | _ | _ <;> simp only [X, Real.norm_eq_abs] <;>
          (try split_ifs) <;> norm_num)
  have hX2_eq : X 2 = X 0 := rfl
  have hX2_ind : X 2 = ({1} : Set ℕ).indicator (fun _ ↦ (10 : ℝ)) := by
    ext ω; simp [X, Set.indicator]
  have hP1 : P.real {1} = 1 / 10 := by
    simpa only [P, p] using
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
        (by decide) (by decide)
  have hInt_X2 : ∫ ω, X 2 ω ∂P = 1 := by
    rw [hX2_ind, integral_indicator_const (10 : ℝ) (measurableSet_singleton 1), smul_eq_mul,
      hP1]
    norm_num
  have hstep : ∀ i : ℕ,
      P[X (i + 1) | MeasurableSpace.comap (X i) inferInstance] ≤ᵐ[P]
        fun ω ↦ X i ω * a + b := by
    intro i
    rcases i with _ | _ | k
    · have hX1 : X 1 = 0 := rfl
      rw [hX1, condExp_zero]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change 0 ≤ X 0 ω * a + b
      have h0 : 0 ≤ X 0 ω := by simp only [X]; split_ifs <;> norm_num
      dsimp only [a, b]; linarith
    · have hX1 : X 1 = fun _ : ℕ ↦ (0 : ℝ) := rfl
      have hm1 : MeasurableSpace.comap (X 1) inferInstance = ⊥ := by
        rw [hX1, MeasurableSpace.comap_const]
      rw [hm1, condExp_bot' (X 2)]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [probReal_univ, inv_one, one_smul, hInt_X2]
      change 1 ≤ X 1 ω * a + b
      simp only [X, a, b]; norm_num
    · have hXk : X (k + 3) = 0 := rfl
      rw [hXk, condExp_zero]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change 0 ≤ X (k + 2) ω * a + b
      have hk : 0 ≤ X (k + 2) ω := by
        rcases k with _ | _ <;> simp only [X] <;> (try split_ifs) <;> norm_num
      dsimp only [a, b]; linarith
  have hce2 : P[X 2 | MeasurableSpace.comap (X 0) inferInstance] = X 0 := by
    rw [hX2_eq]
    exact condExp_of_stronglyMeasurable (hX_meas 0).comap_le
      (comap_measurable (X 0)).stronglyMeasurable (hX_int 0)
  have hset_sub : {1} ⊆ {ω : ℕ | X 0 ω * a ^ 2 + b / (1 - a) <
      P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ω} := by
    intro ω hω
    simp only [Set.mem_singleton_iff] at hω
    subst hω
    rw [hce2, Set.mem_ofPred_eq]
    simp only [X, a, b]; norm_num
  have hpos : 0 < P.real {ω | X 0 ω * a ^ 2 + b / (1 - a) <
      P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ω} := by
    have hle : P.real {1} ≤ P.real {ω | X 0 ω * a ^ 2 + b / (1 - a) <
        P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ω} :=
      measureReal_mono hset_sub
    linarith [hP1]
  have hnot : ¬ (P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
      fun ω ↦ X 0 ω * a ^ 2 + b / (1 - a)) := by
    intro hae
    have h0 : P {ω | X 0 ω * a ^ 2 + b / (1 - a) <
        P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ω} = 0 := by
      simpa only [not_le] using ae_iff.mp hae
    have h0' : P.real {ω | X 0 ω * a ^ 2 + b / (1 - a) <
        P[X 2 | MeasurableSpace.comap (X 0) inferInstance] ω} = 0 := by
      simp [Measure.real, h0]
    linarith
  exact ⟨hP, by norm_num, by norm_num, by norm_num, fun i ↦ ⟨hX_meas i, hX_int i⟩,
    hstep, hpos, hnot⟩

end GeometricArithmetic

/-! ### 2. Lemma A.2: Majorization Inequality for Non-Increasing Weights -/

section Majorization

/-- Standard dot product `⟨x, y⟩ = ∑ i : Fin n, x i * y i` (line 1381). -/
def vecInner {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Definitional unfolding of `vecInner`. -/
theorem vecInner_def {n : ℕ} (x y : Fin n → ℝ) :
    vecInner x y = ∑ i : Fin n, x i * y i := rfl

/-- Evaluation of `vecInner`. -/
@[simp, grind =]
theorem vecInner_apply {n : ℕ} (x y : Fin n → ℝ) :
    vecInner x y = ∑ i : Fin n, x i * y i := rfl

/-- Prefix-sum majorization on `Fin n → ℝ` (line 1384): `p` majorizes `q` if they have the same
total sum and every prefix sum of `p` is at least the corresponding prefix sum of `q`. -/
def Majorizes {n : ℕ} (p q : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, p i = ∑ i : Fin n, q i) ∧
    ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), q i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i

/-- Definitional unfolding of `Majorizes`. -/
theorem majorizes_def {n : ℕ} (p q : Fin n → ℝ) :
    Majorizes p q =
      ((∑ i : Fin n, p i = ∑ i : Fin n, q i) ∧
        ∀ k : Fin n,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), q i) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i) := rfl

/-- Characterization of `Majorizes`. -/
@[simp, grind =]
theorem majorizes_iff {n : ℕ} (p q : Fin n → ℝ) :
    Majorizes p q ↔
      (∑ i : Fin n, p i = ∑ i : Fin n, q i) ∧
        ∀ k : Fin n,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), q i) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i := Iff.rfl

private lemma filter_le_castSucc_eq_map {m : ℕ} (k : Fin (m + 1)) :
    Finset.univ.filter (fun i : Fin (m + 2) ↦ i ≤ Fin.castSucc k) =
      (Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k)).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castSuccEmb_apply]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · have hlt : i.val < m + 1 := Nat.lt_succ_of_le (le_trans hi (Fin.is_le k))
    refine ⟨⟨i.val, hlt⟩, hi, Fin.ext rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact Fin.castSucc_le_castSucc_iff.mpr hj

private lemma sum_mul_ge_sum_mul_last_of_prefix_nonneg :
    ∀ {m : ℕ} (d c : Fin (m + 1) → ℝ),
      (∀ k : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k), d i) →
      Antitone c →
      (∑ i : Fin (m + 1), d i) * c (Fin.last m) ≤ ∑ i : Fin (m + 1), d i * c i
  | 0, d, c, _, _ => by simp [Fin.last]
  | m + 1, d, c, hpre, hc => by
      let d' : Fin (m + 1) → ℝ := fun i ↦ d (Fin.castSucc i)
      let c' : Fin (m + 1) → ℝ := fun i ↦ c (Fin.castSucc i)
      have hpre' : ∀ k : Fin (m + 1),
          0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k), d' i := fun k ↦ by
        have h := hpre (Fin.castSucc k)
        rw [filter_le_castSucc_eq_map, Finset.sum_map] at h
        exact h
      have hc' : Antitone c' := fun i j hij ↦ hc (Fin.castSucc_le_castSucc_iff.mpr hij)
      have ih := sum_mul_ge_sum_mul_last_of_prefix_nonneg d' c' hpre' hc'
      have hsum_d'_nonneg : 0 ≤ ∑ i : Fin (m + 1), d' i := by
        have h := hpre' (Fin.last m)
        have huniv : Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ Fin.last m) = Finset.univ := by
          ext i; simp [Fin.le_last]
        rwa [huniv] at h
      have hlast_le : c (Fin.last (m + 1)) ≤ c' (Fin.last m) :=
        hc (Fin.le_last (Fin.castSucc (Fin.last m)))
      have hL : (∑ i : Fin (m + 2), d i) * c (Fin.last (m + 1)) =
          (∑ i : Fin (m + 1), d' i) * c (Fin.last (m + 1)) +
            d (Fin.last (m + 1)) * c (Fin.last (m + 1)) := by
        rw [Fin.sum_univ_castSucc, add_mul]
      have hR : (∑ i : Fin (m + 2), d i * c i) =
          (∑ i : Fin (m + 1), d' i * c' i) +
            d (Fin.last (m + 1)) * c (Fin.last (m + 1)) := by
        rw [Fin.sum_univ_castSucc]
      have hmul : (∑ i : Fin (m + 1), d' i) * c (Fin.last (m + 1)) ≤
          (∑ i : Fin (m + 1), d' i) * c' (Fin.last m) :=
        mul_le_mul_of_nonneg_left hlast_le hsum_d'_nonneg
      linarith

/-- **Lemma A.2 (`\label{lem:quasilem2}`, lines 1384–1387)**:
if `p` majorizes `q` on `Fin n` and `c : Fin n → ℝ` is antitone (non-increasing), then
`⟨q, c⟩ ≤ ⟨p, c⟩`. -/
theorem vecInner_le_of_majorizes {n : ℕ} {p q c : Fin n → ℝ}
    (hmaj : Majorizes p q) (hc : Antitone c) :
    vecInner q c ≤ vecInner p c := by
  rcases n with _ | m
  · simp [vecInner]
  · simp only [vecInner]
    have hpre : ∀ k : Fin (m + 1),
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k), (p i - q i) := fun k ↦ by
      rw [Finset.sum_sub_distrib, sub_nonneg]
      exact hmaj.2 k
    have hsum0 : ∑ i : Fin (m + 1), (p i - q i) = 0 := by
      rw [Finset.sum_sub_distrib, hmaj.1, sub_self]
    have h := sum_mul_ge_sum_mul_last_of_prefix_nonneg (fun i ↦ p i - q i) c hpre hc
    rw [hsum0, zero_mul] at h
    have hdiff : (∑ i : Fin (m + 1), (p i - q i) * c i) =
        (∑ i : Fin (m + 1), p i * c i) - ∑ i : Fin (m + 1), q i * c i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_mul (p i) (q i) (c i)
    linarith

/-- **Lemma A.2, verbatim paper signature (`\label{lem:quasilem2}`, lines 1384–1387)**:
for any vectors `p q c : Fin n → ℝ` with `Majorizes p q`, `0 ≤ c i`, and `Antitone c`,
`vecInner q c ≤ vecInner p c`. -/
theorem quasilem2 {n : ℕ} {p q c : Fin n → ℝ}
    (hmaj : Majorizes p q) (_hc_nonneg : ∀ i : Fin n, 0 ≤ c i) (hc_anti : Antitone c) :
    vecInner q c ≤ vecInner p c :=
  vecInner_le_of_majorizes hmaj hc_anti

/-- **Suffix-majorization counterpart of Lemma A.2**: if `∑ i, p i = ∑ i, q i`, every suffix sum
of `p` dominates that of `q`, and `c : Fin n → ℝ` is monotone (non-decreasing), then
`vecInner q c ≤ vecInner p c`. -/
theorem vecInner_le_of_suffix_majorizes_of_monotone {n : ℕ} {p q c : Fin n → ℝ}
    (hsum : ∑ i : Fin n, p i = ∑ i : Fin n, q i)
    (hsuf : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), q i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), p i)
    (hc : Monotone c) :
    vecInner q c ≤ vecInner p c := by
  have hneg : Majorizes q p := by
    refine ⟨hsum.symm, fun k ↦ ?_⟩
    rcases lt_or_ge (k.val + 1) n with hkn | hkn
    · let k' : Fin n := ⟨k.val + 1, hkn⟩
      have hcompl : ∀ v : Fin n → ℝ,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), v i) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k' ≤ i), v i) =
            ∑ i : Fin n, v i := fun v ↦ by
        rw [← Finset.sum_union]
        · congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact le_or_gt i k
        · rw [Finset.disjoint_filter]
          intro i _ hik hik'
          exact Nat.not_le_of_gt hik' hik
      linarith [hcompl p, hcompl q, hsuf k']
    · have huniv : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_of_lt_succ (lt_of_lt_of_le i.isLt hkn)
      rw [huniv, hsum]
  have hanti : Antitone (fun i ↦ -c i) := fun i j hij ↦ neg_le_neg (hc hij)
  have h := vecInner_le_of_majorizes hneg hanti
  simp only [vecInner, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

end Majorization

/-! ### 3. Lemma A.3: Binomial Upper-Tail Anti-Concentration -/

section BinomialAntiConcentration

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h2 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg (-2 * x))
  rw [mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero,
    mul_one, one_mul] at h3
  exact h3

private lemma binomial_real_singleton_succ_mul (m k : ℕ) (p : unitInterval) (hkm : k < m) :
    Bin(m, p).real {k + 1} * ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) =
      Bin(m, p).real {k} * ((m - k : ℕ) : ℝ) * (p : ℝ) := by
  simp only [binomial_real_singleton]
  have hchoose : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m k
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  calc
    (m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1)) *
        ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))
      = ((m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ k * (p : ℝ)) *
          ((1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ))) := by
        rw [pow_succ]; ring
    _ = (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((m - k : ℕ) : ℝ) * (p : ℝ) := by
        rw [hchoose, hsub, pow_succ]; ring

private lemma binomial_real_singleton_le_mode (m k : ℕ) (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    Bin(m, p).real {k} ≤ Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} := by
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hz₀_le_mp : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hp0)
  have hmp_lt_z₀ : ((m + 1 : ℕ) : ℝ) * (p : ℝ) < (z₀ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hz₀_le_m : z₀ ≤ m := by
    have hlt : z₀ < m + 1 := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hp0)).mpr
      (mul_lt_of_lt_one_right (Nat.cast_pos.mpr (Nat.succ_pos m)) hp1)
    omega
  have hup : ∀ j : ℕ, j < z₀ → Bin(m, p).real {j} ≤ Bin(m, p).real {j + 1} := fun j hj ↦ by
    have hjm : j < m := lt_of_lt_of_le hj hz₀_le_m
    have hrec := binomial_real_singleton_succ_mul m j p hjm
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hj
    have hineq : ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ≤ ((m - j : ℕ) : ℝ) * (p : ℝ) := by
      rw [Nat.cast_sub hjm.le]
      push_cast at hj1 hz₀_le_mp ⊢
      linarith
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by positivity
    have hmul : Bin(m, p).real {j} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) ≤
        Bin(m, p).real {j + 1} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by
      calc
        Bin(m, p).real {j} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)))
          ≤ Bin(m, p).real {j} * (((m - j : ℕ) : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hineq measureReal_nonneg
        _ = Bin(m, p).real {j + 1} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by
            linarith [hrec]
    exact le_of_mul_le_mul_right hmul hpos
  have hdown : ∀ j : ℕ, z₀ ≤ j → j < m →
      Bin(m, p).real {j + 1} ≤ Bin(m, p).real {j} := fun j hj hjm ↦ by
    have hrec := binomial_real_singleton_succ_mul m j p hjm
    have hj1 : (z₀ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj
    have hineq : ((m - j : ℕ) : ℝ) * (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by
      rw [Nat.cast_sub hjm.le]
      push_cast at hj1 hmp_lt_z₀ ⊢
      linarith
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by positivity
    have hmul : Bin(m, p).real {j + 1} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) ≤
        Bin(m, p).real {j} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by
      calc
        Bin(m, p).real {j + 1} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)))
          = Bin(m, p).real {j} * (((m - j : ℕ) : ℝ) * (p : ℝ)) := by linarith [hrec]
        _ ≤ Bin(m, p).real {j} * (((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hineq measureReal_nonneg
    exact le_of_mul_le_mul_right hmul hpos
  have hup_iter : ∀ d j : ℕ, j + d ≤ z₀ →
      Bin(m, p).real {j} ≤ Bin(m, p).real {j + d} := by
    intro d
    induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      refine (hup j (by omega)).trans ?_
      rw [show j + (d + 1) = (j + 1) + d by omega]
      exact ih (j + 1) (by omega)
  have hdown_iter : ∀ d : ℕ, z₀ + d ≤ m →
      Bin(m, p).real {z₀ + d} ≤ Bin(m, p).real {z₀} := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hzd
      rw [show z₀ + (d + 1) = (z₀ + d) + 1 by omega]
      exact (hdown (z₀ + d) (by omega) (by omega)).trans (ih (by omega))
  rcases le_or_gt k z₀ with hkz | hkz
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkz
    rw [hd]
    exact hup_iter d k (by omega)
  · rcases le_or_gt k m with hkm | hkm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkz.le
      rw [hd]
      exact hdown_iter d (by omega)
    · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hkm]
      simp [measureReal_nonneg]

private lemma sum_Iic_binomial_real_singleton (m : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.Iic m, Bin(m, p).real {k}) = 1 := by
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂Bin(ℝ, m, p) = 1 := by simp
  rw [integral_map_cast_binomial] at h1
  simpa only [binomial_real_singleton, smul_eq_mul, mul_one] using h1

private lemma sum_Iic_binomial_real_singleton_mul_sub_sq (m : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - (m : ℝ) * (p : ℝ)) ^ 2) =
      (p : ℝ) * (1 - (p : ℝ)) * (m : ℝ) := by
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, m, p) = (p : ℝ) * m :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, p)))
  have hsq : ∫ x : ℝ, x ^ 2 ∂Bin(ℝ, m, p) = (p : ℝ) * (1 - p) * m + ((p : ℝ) * m) ^ 2 :=
    TauCeti.Probability.integral_sq_id_map_cast_binomial m p
  have h1 := sum_Iic_binomial_real_singleton m p
  rw [integral_map_cast_binomial] at hmean hsq
  simp only [smul_eq_mul, ← binomial_real_singleton] at hmean hsq
  calc
    (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - (m : ℝ) * (p : ℝ)) ^ 2)
      = (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * (k : ℝ) ^ 2) -
          2 * ((p : ℝ) * m) * (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * (k : ℝ)) +
          ((p : ℝ) * m) ^ 2 * (∑ k ∈ Finset.Iic m, Bin(m, p).real {k}) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = (p : ℝ) * (1 - (p : ℝ)) * (m : ℝ) := by
        rw [hsq, hmean, h1]
        ring

private lemma three_div_twenty_sqrt_le_binomial_real_singleton_mode {m : ℕ} {p : unitInterval}
    (hp1 : (p : ℝ) ≤ 1 / 2) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    3 / (20 * Real.sqrt ((m : ℝ) * (p : ℝ))) ≤
      Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} := by
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hμ_pos : 0 < μ := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt μ := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  let S : Finset ℕ := (Finset.Iic m).filter (fun k : ℕ ↦ |(k : ℝ) - μ| ≤ 2 * Real.sqrt μ)
  let Sc : Finset ℕ := (Finset.Iic m).filter (fun k : ℕ ↦ ¬ (|(k : ℝ) - μ| ≤ 2 * Real.sqrt μ))
  have hSc_le : (∑ k ∈ Sc, Bin(m, p).real {k}) ≤ 1 / 4 := by
    have hmul : 4 * μ * (∑ k ∈ Sc, Bin(m, p).real {k}) ≤
        ∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2 := by
      calc
        4 * μ * (∑ k ∈ Sc, Bin(m, p).real {k})
          = ∑ k ∈ Sc, Bin(m, p).real {k} * (4 * μ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ k ∈ Sc, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            simp only [Sc, Finset.mem_filter, not_le] at hk
            have hsq : (2 * Real.sqrt μ) ^ 2 ≤ |(k : ℝ) - μ| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hk.2.le 2
            rw [sq_abs, mul_pow, Real.sq_sqrt hμ_pos.le] at hsq
            linarith
        _ ≤ ∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg measureReal_nonneg (sq_nonneg _)
    have hvar : (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2) ≤ μ := by
      rw [sum_Iic_binomial_real_singleton_mul_sub_sq]
      have h1p : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p)
      dsimp only [μ]
      nlinarith [unitInterval.nonneg p, Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have hS_ge : 3 / 4 ≤ ∑ k ∈ S, Bin(m, p).real {k} := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Iic m)
      (fun k : ℕ ↦ |(k : ℝ) - μ| ≤ 2 * Real.sqrt μ) (fun k : ℕ ↦ Bin(m, p).real {k})
    rw [sum_Iic_binomial_real_singleton] at hsplit
    change (∑ k ∈ S, Bin(m, p).real {k}) + (∑ k ∈ Sc, Bin(m, p).real {k}) = 1 at hsplit
    linarith
  have hS_le_card : (∑ k ∈ S, Bin(m, p).real {k}) ≤
      (S.card : ℝ) * Bin(m, p).real {z₀} := by
    calc
      (∑ k ∈ S, Bin(m, p).real {k})
        ≤ ∑ _k ∈ S, Bin(m, p).real {z₀} :=
          Finset.sum_le_sum fun k _ ↦
            binomial_real_singleton_le_mode m k p (by linarith)
      _ = (S.card : ℝ) * Bin(m, p).real {z₀} := by simp
  have hcard_le : (S.card : ℝ) ≤ 5 * Real.sqrt μ := by
    set a : ℕ := ⌈μ - 2 * Real.sqrt μ⌉₊
    set b : ℕ := ⌊μ + 2 * Real.sqrt μ⌋₊
    have hsub_Icc : S ⊆ Finset.Icc a b := fun k hk ↦ by
      simp only [S, Finset.mem_filter, abs_le] at hk
      rw [Finset.mem_Icc]
      refine ⟨Nat.ceil_le.mpr (by linarith),
        (Nat.le_floor_iff (by positivity)).mpr (by linarith)⟩
    have hcard_nat : S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc] at hcard_nat
    have ha_ge : μ - 2 * Real.sqrt μ ≤ (a : ℝ) := Nat.le_ceil _
    have hb_le : (b : ℝ) ≤ μ + 2 * Real.sqrt μ := Nat.floor_le (by positivity)
    rcases le_or_gt a (b + 1) with hab | hab
    · have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
      have h1 : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      linarith
    · have hzero : b + 1 - a = 0 := Nat.sub_eq_zero_of_le hab.le
      rw [hzero] at hcard_nat
      have h0 : (S.card : ℝ) ≤ 0 := by exact_mod_cast hcard_nat
      linarith
  have h5_pos : 0 < 20 * Real.sqrt μ := by positivity
  rw [div_le_iff₀ h5_pos]
  nlinarith [(measureReal_nonneg : 0 ≤ Bin(m, p).real {z₀})]

private lemma binomial_real_singleton_mode_add_ge {m K k : ℕ} {p : unitInterval}
    (hp1 : (p : ℝ) ≤ 1 / 2) (hμ_pos : 0 < (m : ℝ) * (p : ℝ))
    (hK : 4 * (K : ℝ) ≤ (m : ℝ) * (p : ℝ))
    (hzm : ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ + K ≤ m) (hk : k ≤ K) :
    Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} *
        Real.exp (-4 * (K : ℝ) * (k : ℝ) / ((m : ℝ) * (p : ℝ))) ≤
      Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ + k} := by
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have h1p : 1 / 2 ≤ 1 - (p : ℝ) := by linarith
  have hz₀_le : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hp0)
  have hz₀_gt : ((m + 1 : ℕ) : ℝ) * (p : ℝ) < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_succ_le hk
    have hzk_lt_m : z₀ + k < m := by omega
    have hrec := binomial_real_singleton_succ_mul m (z₀ + k) p hzk_lt_m
    set A : ℝ := ((z₀ + k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))
    set B : ℝ := ((m - (z₀ + k) : ℕ) : ℝ) * (p : ℝ)
    have hA_ge : μ / 2 ≤ A := by
      have hz1 : μ ≤ ((z₀ + k + 1 : ℕ) : ℝ) := by
        have : ((m + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (z₀ : ℝ) + (k : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) k]
        push_cast at this ⊢
        dsimp only [μ]
        nlinarith
      dsimp only [A]
      nlinarith
    have hA_pos : 0 < A := by linarith
    have hAB_le : A - B ≤ (K : ℝ) := by
      have hk1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
      dsimp only [A, B]
      rw [Nat.cast_sub hzk_lt_m.le]
      push_cast at hz₀_le ⊢
      linarith
    have hratio : 1 - 2 * (K : ℝ) / μ ≤ B / A := by
      have h1 : (A - B) / A ≤ (K : ℝ) / (μ / 2) :=
        div_le_div₀ (Nat.cast_nonneg K) hAB_le (by linarith) hA_ge
      have h2 : B / A = 1 - (A - B) / A := by field_simp [hA_pos.ne']; ring
      have h3 : (K : ℝ) / (μ / 2) = 2 * (K : ℝ) / μ := by ring
      linarith
    have hexp_step : Real.exp (-4 * (K : ℝ) / μ) ≤ B / A := by
      have hx0 : 0 ≤ 2 * (K : ℝ) / μ := by positivity
      have hx1 : 2 * (K : ℝ) / μ ≤ 1 / 2 := by
        rw [div_le_iff₀ hμ_pos]
        linarith
      have hexp := exp_neg_two_mul_le_one_sub hx0 hx1
      rw [show -2 * (2 * (K : ℝ) / μ) = -4 * (K : ℝ) / μ by ring] at hexp
      exact hexp.trans hratio
    have hstep_eq : Bin(m, p).real {z₀ + (k + 1)} = Bin(m, p).real {z₀ + k} * (B / A) := by
      rw [show z₀ + (k + 1) = z₀ + k + 1 by omega, ← mul_div_assoc, eq_div_iff hA_pos.ne']
      dsimp only [A, B]
      linarith [hrec]
    calc
      Bin(m, p).real {z₀} * Real.exp (-4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) / μ)
        = (Bin(m, p).real {z₀} * Real.exp (-4 * (K : ℝ) * (k : ℝ) / μ)) *
            Real.exp (-4 * (K : ℝ) / μ) := by
          symm
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
      _ ≤ Bin(m, p).real {z₀ + k} * (B / A) :=
          mul_le_mul (ih hk_le) hexp_step (Real.exp_nonneg _) measureReal_nonneg
      _ = Bin(m, p).real {z₀ + (k + 1)} := hstep_eq.symm

/-- **Lemma A.3 with explicit threshold (`\label{lem:binomial}`, lines 1392–1450)**:
for any `ξ ∈ (0, 1)`, integers `m, n : ℕ`, and `p : unitInterval` satisfying
`m ≥ n * Real.log n`, `1 / (2 * n) ≤ p ≤ 1 / 2`, `800 / ξ ≤ Real.log n`, and
`4000 / (3 * ξ) ≤ (n : ℝ) ^ (ξ / 4)`, we have
`Bin(m, p).real {k : ℕ | (m : ℝ) * (p : ℝ) + (ξ / 100) *
  Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log n) ≤ (k : ℝ)} ≥ (n : ℝ) ^ (-ξ / 2)`. -/
theorem binomial_anti_concentration_explicit {m n : ℕ} {p : unitInterval} {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hm : (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ))
    (hp_lo : 1 / (2 * (n : ℝ)) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ 1 / 2)
    (hn_log : 800 / ξ ≤ Real.log (n : ℝ))
    (hn_pow : 4000 / (3 * ξ) ≤ (n : ℝ) ^ (ξ / 4)) :
    (n : ℝ) ^ (-ξ / 2) ≤
      Bin(m, p).real {k : ℕ |
        (m : ℝ) * (p : ℝ) + (ξ / 100) * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤
          (k : ℝ)} := by
  have hlog_ge8 : 8 ≤ Real.log (n : ℝ) := by
    have : 8 ≤ 800 / ξ := by
      rw [le_div_iff₀ hξ0]
      linarith only [hξ1]
    linarith only [this, hn_log]
  have hn_pos : 0 < (n : ℝ) := by
    by_contra! hle
    have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
    rw [h0, Real.log_zero] at hlog_ge8
    linarith only [hlog_ge8]
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set L : ℝ := Real.sqrt (μ * Real.log (n : ℝ))
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hμ_ge_log : Real.log (n : ℝ) / 2 ≤ μ := by
    have h1 : (n : ℝ) * Real.log (n : ℝ) * (1 / (2 * (n : ℝ))) ≤ (m : ℝ) * (p : ℝ) :=
      mul_le_mul hm hp_lo (by positivity) (Nat.cast_nonneg m)
    have h2 : (n : ℝ) * Real.log (n : ℝ) * (1 / (2 * (n : ℝ))) = Real.log (n : ℝ) / 2 := by
      field_simp [hn_pos.ne']
    rwa [h2] at h1
  have hμ_ge4 : 4 ≤ μ := by linarith only [hlog_ge8, hμ_ge_log]
  have hμ_pos : 0 < μ := by linarith only [hμ_ge4]
  have hL_ge : (ξ / 100) * L ≥ 4 := by
    have hL2 : (Real.log (n : ℝ) / 2) ^ 2 ≤ μ * Real.log (n : ℝ) := by
      nlinarith only [hlog_ge8, hμ_ge_log]
    have hL_lb : Real.log (n : ℝ) / 2 ≤ L := by
      dsimp only [L]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.log (n : ℝ) / 2)]
      exact Real.sqrt_le_sqrt hL2
    have h1 : 4 ≤ (ξ / 100) * (Real.log (n : ℝ) / 2) := by
      have := (div_le_iff₀ hξ0).mp hn_log
      linarith only [this]
    have h2 : (ξ / 100) * (Real.log (n : ℝ) / 2) ≤ (ξ / 100) * L :=
      mul_le_mul_of_nonneg_left hL_lb (by positivity)
    linarith only [h1, h2]
  have hL_le_μ : L ≤ 2 * μ := by
    dsimp only [L]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * μ)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith only [hμ_pos, hμ_ge_log]
  set K₁ : ℕ := ⌈(ξ / 100) * L⌉₊
  set K₂ : ℕ := ⌊(ξ / 50) * L⌋₊
  have hK₂_le : (K₂ : ℝ) ≤ (ξ / 50) * L := Nat.floor_le (by positivity)
  have hK₂_gt : (ξ / 50) * L - 1 < (K₂ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((ξ / 50) * L)]
  have hK₁_ge : (ξ / 100) * L ≤ (K₁ : ℝ) := Nat.le_ceil _
  have hK₁_lt : (K₁ : ℝ) < (ξ / 100) * L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hdiff_K : (ξ / 200) * L ≤ (K₂ : ℝ) - (K₁ : ℝ) := by
    linarith only [hL_ge, hK₂_gt, hK₁_lt]
  have hK₁_lt_K₂ : K₁ < K₂ := by
    exact_mod_cast (by linarith only [hL_ge, hdiff_K] : (K₁ : ℝ) < (K₂ : ℝ))
  have h4K₂_le_μ : 4 * (K₂ : ℝ) ≤ μ := by
    have h1 : (K₂ : ℝ) ≤ (1 / 50) * L := by
      have : ξ / 50 ≤ 1 / 50 := by linarith only [hξ1]
      have hL0 : 0 ≤ L := Real.sqrt_nonneg _
      nlinarith only [hK₂_le, this, hL0]
    linarith only [h1, hL_le_μ]
  have hz₀_le : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p))
  have hz₀_gt : μ < (z₀ : ℝ) + 1 := by
    have h1 : ((m + 1 : ℕ) : ℝ) * (p : ℝ) < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((m + 1 : ℕ) : ℝ) * (p : ℝ) = μ + (p : ℝ) := by
      dsimp only [μ]; push_cast; ring
    linarith [unitInterval.nonneg p, h1, h2]
  have hz₀K₂_le_m : z₀ + K₂ ≤ m := by
    have h2 : ((m + 1 : ℕ) : ℝ) * (p : ℝ) = μ + (p : ℝ) := by
      dsimp only [μ]; push_cast; ring
    have hμ_le_m : μ ≤ (m : ℝ) / 2 := by
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp only [μ]
      nlinarith only [hm0, hp_hi]
    have hcast : (z₀ : ℝ) + (K₂ : ℝ) < (m : ℝ) + 1 := by
      linarith only [hz₀_le, h2, hp_hi, h4K₂_le_μ, hμ_le_m, hμ_ge4]
    have hlt : z₀ + K₂ < m + 1 := by exact_mod_cast hcast
    omega
  let T : Finset ℕ := Finset.Icc (z₀ + K₁ + 1) (z₀ + K₂)
  have hT_sub : (↑T : Set ℕ) ⊆ {k : ℕ | μ + (ξ / 100) * L ≤ (k : ℝ)} := by
    intro z hz
    simp only [T, Finset.mem_coe, Finset.mem_Icc] at hz
    rw [Set.mem_ofPred_eq]
    have hz_ge : (z₀ : ℝ) + (K₁ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz.1
    linarith only [hz_ge, hz₀_gt, hK₁_ge]
  have hmeas_ge : (∑ z ∈ T, Bin(m, p).real {z}) ≤
      Bin(m, p).real {k : ℕ | μ + (ξ / 100) * L ≤ (k : ℝ)} := by
    rw [sum_measureReal_singleton]
    exact measureReal_mono hT_sub
  have hsum_T : (∑ z ∈ T, Bin(m, p).real {z}) ≥
      ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} *
        Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := by
    have hpt : ∀ z ∈ T,
        Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) ≤
          Bin(m, p).real {z} := fun z hz ↦ by
      simp only [T, Finset.mem_Icc] at hz
      set k : ℕ := z - z₀
      have hzk : z = z₀ + k := by omega
      have hk_le : k ≤ K₂ := by omega
      rw [hzk]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg).trans
        (binomial_real_singleton_mode_add_ge hp_hi hμ_pos h4K₂_le_μ hz₀K₂_le_m hk_le)
      have hk_le' : (k : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hk_le
      have hnum : 4 * (K₂ : ℝ) * (k : ℝ) ≤ 4 * (K₂ : ℝ) ^ 2 := by
        have hK₂0 : 0 ≤ (K₂ : ℝ) := Nat.cast_nonneg K₂
        nlinarith only [hk_le', hK₂0]
      have hdiv : 4 * (K₂ : ℝ) * (k : ℝ) / μ ≤ 4 * (K₂ : ℝ) ^ 2 / μ :=
        div_le_div_of_nonneg_right hnum hμ_pos.le
      change -4 * (K₂ : ℝ) ^ 2 / μ ≤ -4 * (K₂ : ℝ) * (k : ℝ) / μ
      have hneg1 : -4 * (K₂ : ℝ) ^ 2 / μ = -(4 * (K₂ : ℝ) ^ 2 / μ) := by ring
      have hneg2 : -4 * (K₂ : ℝ) * (k : ℝ) / μ = -(4 * (K₂ : ℝ) * (k : ℝ) / μ) := by ring
      linarith only [hdiv, hneg1, hneg2]
    calc
      ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ)
        = (T.card : ℝ) *
            (Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ)) := by
          dsimp only [T]
          rw [Nat.card_Icc, show z₀ + K₂ + 1 - (z₀ + K₁ + 1) = K₂ - K₁ by omega, mul_assoc]
      _ = ∑ _z ∈ T,
            Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := by simp
      _ ≤ ∑ z ∈ T, Bin(m, p).real {z} :=
          Finset.sum_le_sum hpt
  have hmode := three_div_twenty_sqrt_le_binomial_real_singleton_mode hp_hi hμ_ge4
  have hexp_ge : (n : ℝ) ^ (-ξ / 4) ≤ Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hK₂_sq : 4 * (K₂ : ℝ) ^ 2 ≤ 4 * (ξ / 50) ^ 2 * L ^ 2 := by
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg K₂) hK₂_le 2
      linarith only [hpow]
    have hL_sq : L ^ 2 = μ * Real.log (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h1 : 4 * (K₂ : ℝ) ^ 2 / μ ≤ (4 * (ξ / 50) ^ 2) * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hμ_pos]
      calc
        4 * (K₂ : ℝ) ^ 2 ≤ 4 * (ξ / 50) ^ 2 * L ^ 2 := hK₂_sq
        _ = (4 * (ξ / 50) ^ 2) * Real.log (n : ℝ) * μ := by rw [hL_sq]; ring
    have h2 : (4 * (ξ / 50) ^ 2) * Real.log (n : ℝ) ≤ (ξ / 4) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hξ0, hξ1]) (by linarith only [hlog_ge8])
    have h3 : Real.log (n : ℝ) * (-ξ / 4) = -((ξ / 4) * Real.log (n : ℝ)) := by ring
    have h4 : -4 * (K₂ : ℝ) ^ 2 / μ = -(4 * (K₂ : ℝ) ^ 2 / μ) := by ring
    linarith only [h1, h2, h3, h4]
  have hcoeff_ge : (3 * ξ / 4000) * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) ≤
      ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hK_sub : (ξ / 200) * L ≤ ((K₂ - K₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hK₁_lt_K₂.le]
      exact hdiff_K
    have hL_split : L = Real.sqrt μ * Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_mul hμ_pos.le _
    have hlog_sqrt_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hlog_ge8])
    have hprod : 3 * ξ / 4000 ≤ ((ξ / 200) * L) * (3 / (20 * Real.sqrt μ)) := by
      have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
      rw [hL_split]
      calc
        3 * ξ / 4000 = ((ξ / 200) * (Real.sqrt μ * 1)) * (3 / (20 * Real.sqrt μ)) := by
          field_simp [hsqrt_ne]; ring
        _ ≤ ((ξ / 200) * (Real.sqrt μ * Real.sqrt (Real.log (n : ℝ)))) *
              (3 / (20 * Real.sqrt μ)) := by
          gcongr
    exact hprod.trans (mul_le_mul hK_sub hmode (by positivity) (by positivity))
  have hpow_quarter : (n : ℝ) ^ (-ξ / 4) ≤ 3 * ξ / 4000 := by
    have hinv : (n : ℝ) ^ (-ξ / 4) = ((n : ℝ) ^ (ξ / 4))⁻¹ := by
      rw [show -ξ / 4 = -(ξ / 4) by ring, Real.rpow_neg hn_pos.le]
    rw [hinv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hn_pos _)]
    have h := (div_le_iff₀ (by positivity : 0 < 3 * ξ)).mp hn_pow
    linarith only [h]
  have hpow_split : (n : ℝ) ^ (-ξ / 2) = (n : ℝ) ^ (-ξ / 4) * (n : ℝ) ^ (-ξ / 4) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  calc
    (n : ℝ) ^ (-ξ / 2) = (n : ℝ) ^ (-ξ / 4) * (n : ℝ) ^ (-ξ / 4) := hpow_split
    _ ≤ (3 * ξ / 4000) * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) :=
        mul_le_mul hpow_quarter hexp_ge (Real.rpow_nonneg hn_pos.le _) (by positivity)
    _ ≤ ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) :=
        hcoeff_ge
    _ ≤ ∑ z ∈ T, Bin(m, p).real {z} := hsum_T
    _ ≤ Bin(m, p).real {k : ℕ | μ + (ξ / 100) * L ≤ (k : ℝ)} := hmeas_ge

/-- **Lemma A.3 (`\label{lem:binomial}`, lines 1392–1450)**:
for any constant `ξ ∈ (0, 1)`, there exist a positive constant `κ > 0` (namely `κ = ξ / 100`) and a
threshold `N₀ : ℕ` such that for all `n ≥ N₀`, all `m : ℕ` with `m ≥ n * Real.log n`, and all
`p : unitInterval` with `1 / (2 * n) ≤ p ≤ 1 / 2`,
`Bin(m, p).real {k : ℕ | (m : ℝ) * (p : ℝ) + κ *
  Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log n) ≤ (k : ℝ)} ≥ (n : ℝ) ^ (-ξ / 2)`. -/
theorem binomial_anti_concentration_pos {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ (κ : ℝ) (N₀ : ℕ), 0 < κ ∧
      ∀ {m n : ℕ} {p : unitInterval}, N₀ ≤ n →
        (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) →
        1 / (2 * (n : ℝ)) ≤ (p : ℝ) → (p : ℝ) ≤ 1 / 2 →
        (n : ℝ) ^ (-ξ / 2) ≤
          Bin(m, p).real {k : ℕ |
            (m : ℝ) * (p : ℝ) + κ * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤
              (k : ℝ)} := by
  have hev_log : ∀ᶠ n : ℕ in atTop, 800 / ξ ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (800 / ξ)
  have hev_pow : ∀ᶠ n : ℕ in atTop, 4000 / (3 * ξ) ≤ (n : ℝ) ^ (ξ / 4) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ξ / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (4000 / (3 * ξ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_log.and hev_pow)
  refine ⟨ξ / 100, N₀, by positivity, fun {m n p} hn hm hp_lo hp_hi ↦ ?_⟩
  exact binomial_anti_concentration_explicit hξ0 hξ1 hm hp_lo hp_hi (hN₀ n hn).1 (hN₀ n hn).2

/-- **Lemma A.3 (`\label{lem:binomial}`, lines 1392–1397)** in the paper's `κ ≥ 0` quantifier
format. -/
theorem lem_binomial {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ (κ : ℝ) (N₀ : ℕ), 0 ≤ κ ∧ 0 < κ ∧
      ∀ {m n : ℕ} {p : unitInterval}, N₀ ≤ n →
        (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) →
        1 / (2 * (n : ℝ)) ≤ (p : ℝ) → (p : ℝ) ≤ 1 / 2 →
        (n : ℝ) ^ (-ξ / 2) ≤
          Bin(m, p).real {k : ℕ |
            (m : ℝ) * (p : ℝ) + κ * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤
              (k : ℝ)} := by
  obtain ⟨κ, N₀, hκ, h⟩ := binomial_anti_concentration_pos hξ0 hξ1
  exact ⟨κ, N₀, hκ.le, hκ, h⟩

/-- **Random-variable form of Lemma A.3 (`\label{lem:binomial}`)**: for `HasLaw X Bin(m, p) P`
under the explicit threshold hypotheses of `binomial_anti_concentration_explicit`,
`P.real {ω | (m : ℝ) * (p : ℝ) + (ξ / 100) *
  Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log n) ≤ (X ω : ℝ)} ≥ (n : ℝ) ^ (-ξ / 2)`. -/
theorem measureReal_ge_add_sqrt_mul_log_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {m n : ℕ} {p : unitInterval} {ξ : ℝ} (hX : HasLaw X Bin(m, p) P)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hm : (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ))
    (hp_lo : 1 / (2 * (n : ℝ)) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ 1 / 2)
    (hn_log : 800 / ξ ≤ Real.log (n : ℝ))
    (hn_pow : 4000 / (3 * ξ) ≤ (n : ℝ) ^ (ξ / 4)) :
    (n : ℝ) ^ (-ξ / 2) ≤
      P.real {ω |
        (m : ℝ) * (p : ℝ) + (ξ / 100) * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤
          (X ω : ℝ)} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦
    (m : ℝ) * (p : ℝ) + (ξ / 100) *
      Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ))
    .of_discrete]
  exact binomial_anti_concentration_explicit hξ0 hξ1 hm hp_lo hp_hi hn_log hn_pow

end BinomialAntiConcentration

/-! ### 4. Lemma A.4: Multiplicative Chernoff Bound with Upper Mean Estimate -/

section ChernoffUpperMean

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound with an upper mean estimate
`μ_H ≥ ∑ i ∈ s, P[X i]`**: for mutually independent `[0, 1]`-valued random variables
`(X i)_{i ∈ s}`, any `μ_H ≥ ∑ i ∈ s, P[X i]`, and any `δ ≥ 0`,
`P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-μ_H * bennettRate δ)`. -/
theorem chernoff_upper_mean_bennettRate {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {μ_H δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ_H : (∑ i ∈ s, P[X i]) ≤ μ_H) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-μ_H * bennettRate δ) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, P[X i]
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hexp_t : Real.exp t - 1 = δ := by
    dsimp only [t]
    rw [Real.exp_log h1d]
    ring
  calc
    P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * μ_H)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * μ_H) ht
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * μ_H)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 t
    _ ≤ Real.exp (-t * ((1 + δ) * μ_H)) * Real.exp (μ_H * (Real.exp t - 1)) := by
        gcongr
        rw [hexp_t]
        exact hδ
    _ = Real.exp (-μ_H * bennettRate δ) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        rw [Real.exp_log h1d, bennettRate_def]
        ring

/-- **Unrestricted rational multiplicative Chernoff bound (`0 ≤ δ`) with an upper mean estimate
`μ_H ≥ ∑ i ∈ s, P[X i]`**:
`P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-δ ^ 2 * μ_H / (2 + 2 * δ / 3))`. -/
theorem chernoff_upper_mean_rational {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {μ_H δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ_H : (∑ i ∈ s, P[X i]) ≤ μ_H) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-δ ^ 2 * μ_H / (2 + 2 * δ / 3)) := by
  refine (chernoff_upper_mean_bennettRate h_indep hX h01 hμ_H hδ).trans ?_
  have hm0 : 0 ≤ ∑ i ∈ s, P[X i] :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hμ_H0 : 0 ≤ μ_H := hm0.trans hμ_H
  have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hδ) hμ_H0
  have halg : μ_H * (δ ^ 2 / (2 * (1 + δ / 3))) = δ ^ 2 * μ_H / (2 + 2 * δ / 3) := by
    have hden1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have hden2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]
  rw [halg] at hrate
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(δ ^ 2 * μ_H / (2 + 2 * δ / 3)) = -δ ^ 2 * μ_H / (2 + 2 * δ / 3) := by ring
  linarith

/-- **Lemma A.4 (`\label{lem:chernoff}`, lines 1458–1463)**:
for mutually independent `[0, 1]`-valued random variables `(X i)_{i ∈ s}`, any upper mean estimate
`μ_H ≥ ∑ i ∈ s, P[X i]`, and any `δ ∈ [0, 1]`,
`P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-δ ^ 2 * μ_H / 3)`. -/
theorem chernoff_upper_mean_div_three {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι} {μ_H δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ_H : (∑ i ∈ s, P[X i]) ≤ μ_H) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ_H ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-δ ^ 2 * μ_H / 3) := by
  refine (chernoff_upper_mean_rational h_indep hX h01 hμ_H hδ0).trans ?_
  have hm0 : 0 ≤ ∑ i ∈ s, P[X i] :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hμ_H0 : 0 ≤ μ_H := hm0.trans hμ_H
  have hdiv : δ ^ 2 * μ_H / 3 ≤ δ ^ 2 * μ_H / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(δ ^ 2 * μ_H / (2 + 2 * δ / 3)) = -δ ^ 2 * μ_H / (2 + 2 * δ / 3) := by ring
  have h2 : -(δ ^ 2 * μ_H / 3) = -δ ^ 2 * μ_H / 3 := by ring
  linarith

/-- **Lemma A.4 specialized to a binomial random variable (`\label{lem:chernoff}`, line 1189)**:
if `HasLaw X Bin(b, p) P`, `(b : ℝ) * (p : ℝ) ≤ μ_H`, and `δ ∈ [0, 1]`, then
`P.real {ω | (1 + δ) * μ_H ≤ (X ω : ℝ)} ≤ Real.exp (-δ ^ 2 * μ_H / 3)`. -/
theorem binomial_chernoff_upper_mean_div_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {b : ℕ} {p : unitInterval} {μ_H δ : ℝ}
    (hX : HasLaw X Bin(b, p) P) (hμ_H : (b : ℝ) * (p : ℝ) ≤ μ_H)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ_H ≤ (X ω : ℝ)} ≤ Real.exp (-δ ^ 2 * μ_H / 3) := by
  let μ_pi := Measure.pi fun _ : Fin b ↦ Ber((1 : ℕ), 0, p)
  have hsum_nat : HasLaw (fun ω : Fin b → ℕ ↦ ∑ i : Fin b, ω i) Bin(b, p) μ_pi := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin b) p
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, b, p) Bin(b, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hX_real : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, b, p) P := hcast.fun_comp hX
  have hsum_real : HasLaw (fun ω : Fin b → ℕ ↦ ∑ i ∈ Finset.univ, (ω i : ℝ))
      Bin(ℝ, b, p) μ_pi := by
    simpa [Function.comp_def, Nat.cast_sum] using hcast.comp hsum_nat
  rw [hX_real.measureReal_eq (p := fun y : ℝ ↦ (1 + δ) * μ_H ≤ y) measurableSet_Ici,
    ← hsum_real.measureReal_eq (p := fun y : ℝ ↦ (1 + δ) * μ_H ≤ y) measurableSet_Ici]
  have hindep : iIndepFun (fun (i : Fin b) (ω : Fin b → ℕ) ↦ (ω i : ℝ)) μ_pi := by
    simpa [Function.comp_def] using
      (iIndepFun_eval_pi_bernoulliMeasure (Fin b) p).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hae : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      AEMeasurable (fun ω : Fin b → ℕ ↦ (ω i : ℝ)) μ_pi := fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin b ↦ p) i).aemeasurable
  have h01 : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ᵐ ω ∂μ_pi, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
    have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := Fin b) p i
    have hm : Measurable (fun k : ℕ ↦ (k : ℝ) ∈ Set.Icc (0 : ℝ) 1) := .of_discrete
    rw [hlaw.ae_iff hm, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p .of_discrete
      (by simp) (by simp)
  have hmean :
      (∑ i ∈ (Finset.univ : Finset (Fin b)), ∫ ω, (ω i : ℝ) ∂μ_pi) = (b : ℝ) * (p : ℝ) := by
    have hcoord : ∀ i : Fin b, ∫ ω, (ω i : ℝ) ∂μ_pi = (p : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin b ↦ p) i)
    simp [hcoord]
  exact chernoff_upper_mean_div_three hindep hae h01 (hmean.trans_le hμ_H) hδ0 hδ1

/-- **Counterexample to Lemma A.4 when `δ > 1` is unrestricted**:
on the product space `Ω = Fin 1 → ℕ` equipped with the Bernoulli law of parameter `p = 1 / 12`,
the independent `{0, 1}`-valued family `X i ω = (ω i : ℝ)` has expectation `μ = 1 / 12`, and at
`μ_H = μ = 1 / 12` and `δ = 11 > 1` the tail probability `P.real {ω | (1 + δ) * μ_H ≤ ∑ i, X i ω}`
is `1 / 12`, strictly exceeding `Real.exp (-δ ^ 2 * μ_H / 3) = Real.exp (-121 / 36)`. -/
theorem chernoff_div_three_counterexample_of_one_lt_delta :
    let p : unitInterval := ⟨1 / 12, by norm_num, by norm_num⟩
    let P : Measure (Fin 1 → ℕ) := Measure.pi fun _ : Fin 1 ↦ Ber((1 : ℕ), 0, p)
    let X : Fin 1 → (Fin 1 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    let μ : ℝ := ∑ i : Fin 1, ∫ ω, X i ω ∂P
    let δ : ℝ := 11
    iIndepFun X P ∧
      (∀ i : Fin 1, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) ∧
      0 ≤ δ ∧
      Real.exp (-δ ^ 2 * μ / 3) < P.real {ω | (1 + δ) * μ ≤ ∑ i : Fin 1, X i ω} := by
  intro p P X μ δ
  have hindep : iIndepFun X P := by
    simp only [X]
    exact (iIndepFun_eval_pi_bernoulliMeasure (Fin 1) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have h01 : ∀ i : Fin 1, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1 := fun i ↦ by
    have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := Fin 1) p i
    have hm : Measurable (fun k : ℕ ↦ (k : ℝ) = 0 ∨ (k : ℝ) = 1) := .of_discrete
    rw [hlaw.ae_iff hm, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p .of_discrete (by simp) (by simp)
  have hμ : μ = 1 / 12 := by
    have h0 : ∫ ω, X 0 ω ∂P = (p : ℝ) :=
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 1 ↦ p) 0)
    simp only [μ, Fin.sum_univ_one, h0, p]
  have hprob : P.real {ω | (1 + δ) * μ ≤ ∑ i : Fin 1, X i ω} = 1 / 12 := by
    have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := Fin 1) p (0 : Fin 1)
    have hset : {ω : Fin 1 → ℕ | (1 + δ) * μ ≤ ∑ i : Fin 1, X i ω} =
        {ω : Fin 1 → ℕ | (1 + δ) * μ ≤ (ω 0 : ℝ)} := by
      ext ω
      simp [X]
    rw [hset]
    change (Measure.pi fun _ : Fin 1 ↦ Ber((1 : ℕ), 0, p)).real
      {ω : Fin 1 → ℕ | (1 + δ) * μ ≤ (ω 0 : ℝ)} = 1 / 12
    rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * μ ≤ (k : ℝ)) .of_discrete]
    have hset_nat : {k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} = {k : ℕ | 1 ≤ k} := by
      ext k
      simp only [Set.mem_ofPred_eq, hμ, δ]
      norm_num
    rw [hset_nat]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p .of_discrete
      (by simp) (by simp)
  have hexp_lt : Real.exp (-δ ^ 2 * μ / 3) < 1 / 12 := by
    rw [hμ]
    dsimp only [δ]
    have hle : Real.exp (-121 / 36) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hexp3 : (12 : ℝ) < Real.exp 3 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hinv : Real.exp (-3) < 1 / 12 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp3
    exact lt_of_le_of_lt (by ring_nf; exact hle) hinv
  exact ⟨hindep, h01, by norm_num, by rw [hprob]; exact hexp_lt⟩

end ChernoffUpperMean

end Papers.arxiv_2302_04399
