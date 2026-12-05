module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2306_04016.Defs

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Correlated Bernoulli Coupling and Kim–Sudakov–Vu Concentration

This module formalizes the constructive three-Bernoulli edge coupling and the Bernoulli
bounded-differences concentration inequality from Appendix A (`\label{appendixA}`, preliminaries
for Lemma 3 `\label{lemma:main}`) of Meng, Lou, Lin, Lyzinski, and Fishkind
(`arXiv:2306.04016v2`):

1. **Correlated Bernoulli three-coin coupling**:
   For each unordered vertex pair `(i, j)` with `i < j < max m n`, independent Bernoulli draws
   `Y_{ij} ~ Bernoulli(p_{ij})`, `Y_{ij,Heads} ~ Bernoulli(ρ_{ij} + (1 - ρ_{ij}) p_{ij})`, and
   `Y_{ij,Tails} ~ Bernoulli((1 - ρ_{ij}) p_{ij})` generate the coupled edge indicators
   `(A_{ij}, B_{ij}) = (Y_{ij}, Y_{ij} Y_{ij,Heads} + (1 - Y_{ij}) Y_{ij,Tails})`. We prove
   measurability of `couplingGraphG` and `couplingGraphH`, exact cell probabilities
   `correlatedEdgeCellProb`, marginal edge probabilities `p_{ij}`, Pearson covariance
   `ρ_{ij} p_{ij} (1 - p_{ij})`, and mutual independence across distinct unordered pairs,
   establishing `IsCorrelatedBernoulliGraphs`.

2. **Kim–Sudakov–Vu Bernoulli bounded-differences inequality (`\label{thm:bound}`, Lemma 4)**:
   Using the quadratic exponential bound `exp u ≤ 1 + u + u^2` for `|u| ≤ 1`, single-coordinate
   Bernoulli MGF control `(1 - r) exp(-r x) + r exp((1 - r) x) ≤ exp(r (1 - r) x^2)`, product
   induction along `MeasurableEquiv.piFinSuccAbove`, and Chernoff–Markov optimization, we prove
   `P(|g(Y_1, ..., Y_N) - E[g(Y_1, ..., Y_N)]| > τ σ) ≤ 2 exp(-τ^2 / 4)` for `0 ≤ τ < 2 σ / L`,
   where `σ = L √(∑ r_i (1 - r_i))`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_04016.isProbabilityMeasure_correlatedBernoulliSampleMeasure`: probability
  measure instance on `correlatedBernoulliSampleMeasure θ`.
- `Papers.arxiv_2306_04016.measurable_couplingGraphG`,
  `Papers.arxiv_2306_04016.measurable_couplingGraphH`: measurability of the coupled random
  graphs `G(ω)` and `H(ω)`.
- `Papers.arxiv_2306_04016.correlatedEdgeCellProb_covariance`,
  `Papers.arxiv_2306_04016.correlatedEdgeCellProb_signed_expectation`: Pearson covariance and
  signed-adjacency expectation formulas for `correlatedEdgeCellProb`.
- `Papers.arxiv_2306_04016.isCorrelatedBernoulliGraphs_coupling`: theorem establishing that
  `(couplingGraphG θ, couplingGraphH θ)` under `correlatedBernoulliSampleMeasure θ` realizes
  `IsCorrelatedBernoulliGraphs`.
- `Papers.arxiv_2306_04016.map_pair_eq_coupling_of_isCorrelatedBernoulliGraphs`,
  `Papers.arxiv_2306_04016.measureReal_pair_mem_eq_coupling`: uniqueness of the joint
  graph-pair law and event probabilities for any realization of `IsCorrelatedBernoulliGraphs`.
- `Papers.arxiv_2306_04016.bernoulli_bounded_differences_tail`,
  `Papers.arxiv_2306_04016.bernoulli_bounded_differences_tail_fintype`: Kim–Sudakov–Vu (2002)
  Bernoulli bounded-differences tail inequality (Lemma 4).

## Source correspondence

- `ssSGM.tex`, Appendix A (`\label{appendixA}`, lines 841–855): `correlatedEdgeCellProb_covariance`,
  `isCorrelatedBernoulliGraphs_coupling`.
- `ssSGM.tex`, Appendix A (`\label{appendixA}`,
  Lemma 4, lines 857–863): `bernoulli_bounded_differences_tail`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2306_04016

/-! ### 1. Correlated Bernoulli Three-Coin Coupling -/

section CorrelatedCoupling

/-- The canonical product Bernoulli measure `correlatedBernoulliSampleMeasure θ` is a
probability measure. -/
instance isProbabilityMeasure_correlatedBernoulliSampleMeasure
    (θ : CorrelatedBernoulliParams) :
    IsProbabilityMeasure (correlatedBernoulliSampleMeasure θ) := by
  change IsProbabilityMeasure (Measure.pi _)
  infer_instance

/-- The first coupling graph map `couplingGraphG θ` is measurable. -/
@[fun_prop]
theorem measurable_couplingGraphG (θ : CorrelatedBernoulliParams) :
    Measurable (couplingGraphG θ) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  change Measurable fun ω : CouplingCoord θ → Bool ↦
    if hlt : (u : ℕ) < (v : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_left _ _) u, Fin.castLE (le_max_left _ _) v), hlt⟩
      ω (e, 0) = true
    else if hgt : (v : ℕ) < (u : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_left _ _) v, Fin.castLE (le_max_left _ _) u), hgt⟩
      ω (e, 0) = true
    else False
  split_ifs
  · exact (measurable_pi_apply _).eq measurable_const
  · exact (measurable_pi_apply _).eq measurable_const
  · exact measurable_const

/-- The second coupling graph map `couplingGraphH θ` is measurable. -/
@[fun_prop]
theorem measurable_couplingGraphH (θ : CorrelatedBernoulliParams) :
    Measurable (couplingGraphH θ) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  change Measurable fun ω : CouplingCoord θ → Bool ↦
    if hlt : (u : ℕ) < (v : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_right _ _) u, Fin.castLE (le_max_right _ _) v), hlt⟩
      if (v : ℕ) < θ.K then
        if ω (e, 0) then ω (e, 1) = true else ω (e, 2) = true
      else ω (e, 1) = true
    else if hgt : (v : ℕ) < (u : ℕ) then
      let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_right _ _) v, Fin.castLE (le_max_right _ _) u), hgt⟩
      if (u : ℕ) < θ.K then
        if ω (e, 0) then ω (e, 1) = true else ω (e, 2) = true
      else ω (e, 1) = true
    else False
  split_ifs
  · refine Measurable.ite ?_ ((measurable_pi_apply _).eq measurable_const)
      ((measurable_pi_apply _).eq measurable_const)
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · exact (measurable_pi_apply _).eq measurable_const
  · refine Measurable.ite ?_ ((measurable_pi_apply _).eq measurable_const)
      ((measurable_pi_apply _).eq measurable_const)
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · exact (measurable_pi_apply _).eq measurable_const
  · exact measurable_const

/-- Evaluation of `correlatedEdgeCellProb` at `(true, true)`. -/
@[simp]
theorem correlatedEdgeCellProb_true_true (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true true = pVal ^ 2 + ρVal * pVal * (1 - pVal) := by
  rw [correlatedEdgeCellProb_def]

/-- Evaluation of `correlatedEdgeCellProb` at `(true, false)`. -/
@[simp]
theorem correlatedEdgeCellProb_true_false (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true false = (1 - ρVal) * pVal * (1 - pVal) := by
  rw [correlatedEdgeCellProb_def]

/-- Evaluation of `correlatedEdgeCellProb` at `(false, true)`. -/
@[simp]
theorem correlatedEdgeCellProb_false_true (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal false true = (1 - ρVal) * pVal * (1 - pVal) := by
  rw [correlatedEdgeCellProb_def]

/-- Evaluation of `correlatedEdgeCellProb` at `(false, false)`. -/
@[simp]
theorem correlatedEdgeCellProb_false_false (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal false false =
      (1 - pVal) ^ 2 + ρVal * pVal * (1 - pVal) := by
  rw [correlatedEdgeCellProb_def]

/-- First-coordinate marginal sum of `correlatedEdgeCellProb` equals `pVal`. -/
theorem correlatedEdgeCellProb_true_true_add_true_false (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true true +
      correlatedEdgeCellProb pVal ρVal true false = pVal := by
  simp only [correlatedEdgeCellProb_true_true, correlatedEdgeCellProb_true_false]
  ring

/-- Second-coordinate marginal sum of `correlatedEdgeCellProb` equals `pVal`. -/
theorem correlatedEdgeCellProb_true_true_add_false_true (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true true +
      correlatedEdgeCellProb pVal ρVal false true = pVal := by
  simp only [correlatedEdgeCellProb_true_true, correlatedEdgeCellProb_false_true]
  ring

/-- The four cell probabilities of `correlatedEdgeCellProb` sum to `1`. -/
theorem correlatedEdgeCellProb_sum_eq_one (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true true +
      correlatedEdgeCellProb pVal ρVal true false +
      correlatedEdgeCellProb pVal ρVal false true +
      correlatedEdgeCellProb pVal ρVal false false = 1 := by
  simp only [correlatedEdgeCellProb_true_true, correlatedEdgeCellProb_true_false,
    correlatedEdgeCellProb_false_true, correlatedEdgeCellProb_false_false]
  ring

/-- Pearson covariance identity for `correlatedEdgeCellProb`:
`P(A_{ij} = 1, B_{ij} = 1) - p_{ij}^2 = ρ_{ij} p_{ij} (1 - p_{ij})`. -/
theorem correlatedEdgeCellProb_covariance (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true true - pVal ^ 2 = ρVal * pVal * (1 - pVal) := by
  simp only [correlatedEdgeCellProb_true_true]
  ring

/-- Expected product of `{-1, 1}`-valued correlated Bernoulli edges under
`correlatedEdgeCellProb`. -/
theorem correlatedEdgeCellProb_signed_expectation (pVal ρVal : ℝ) :
    correlatedEdgeCellProb pVal ρVal true true +
      correlatedEdgeCellProb pVal ρVal false false -
      correlatedEdgeCellProb pVal ρVal true false -
      correlatedEdgeCellProb pVal ρVal false true =
      (1 - 2 * pVal) ^ 2 + 4 * ρVal * pVal * (1 - pVal) := by
  simp only [correlatedEdgeCellProb_true_true, correlatedEdgeCellProb_true_false,
    correlatedEdgeCellProb_false_true, correlatedEdgeCellProb_false_false]
  ring

private noncomputable def coordMeasure (θ : CorrelatedBernoulliParams)
    (idx : CouplingCoord θ) : Measure Bool :=
  bernoulliMeasure true false ⟨couplingBernoulliParam θ idx, couplingBernoulliParam_mem_Icc θ idx⟩

private instance instIsProbabilityMeasureCoordMeasure (θ : CorrelatedBernoulliParams)
    (idx : CouplingCoord θ) : IsProbabilityMeasure (coordMeasure θ idx) := by
  dsimp [coordMeasure]
  infer_instance

private lemma coordMeasure_real_singleton (θ : CorrelatedBernoulliParams)
    (idx : CouplingCoord θ) (b : Bool) :
    (coordMeasure θ idx).real {b} =
      if b then couplingBernoulliParam θ idx else 1 - couplingBernoulliParam θ idx := by
  cases b
  · simp [coordMeasure]
  · simp [coordMeasure]

private lemma sampleMeasure_real_coord (θ : CorrelatedBernoulliParams)
    (idx : CouplingCoord θ) (b : Bool) :
    (correlatedBernoulliSampleMeasure θ).real {ω | ω idx = b} =
      if b then couplingBernoulliParam θ idx else 1 - couplingBernoulliParam θ idx := by
  have hmp : MeasurePreserving (fun ω : CouplingCoord θ → Bool ↦ ω idx)
      (correlatedBernoulliSampleMeasure θ) (coordMeasure θ idx) :=
    measurePreserving_eval (coordMeasure θ) idx
  have hset : {ω : CouplingCoord θ → Bool | ω idx = b} =
      (fun ω : CouplingCoord θ → Bool ↦ ω idx) ⁻¹' {b} := rfl
  rw [hset, hmp.measureReal_preimage (MeasurableSet.singleton b).nullMeasurableSet,
    coordMeasure_real_singleton]

private lemma sampleMeasure_real_two_coords (θ : CorrelatedBernoulliParams)
    {idx₁ idx₂ : CouplingCoord θ} (hne : idx₁ ≠ idx₂) (b₁ b₂ : Bool) :
    (correlatedBernoulliSampleMeasure θ).real {ω | ω idx₁ = b₁ ∧ ω idx₂ = b₂} =
      (if b₁ then couplingBernoulliParam θ idx₁ else 1 - couplingBernoulliParam θ idx₁) *
      (if b₂ then couplingBernoulliParam θ idx₂ else 1 - couplingBernoulliParam θ idx₂) := by
  have hmp : MeasurePreserving (fun ω : CouplingCoord θ → Bool ↦ (ω idx₁, ω idx₂))
      (correlatedBernoulliSampleMeasure θ) ((coordMeasure θ idx₁).prod (coordMeasure θ idx₂)) :=
    TauCeti.measurePreserving_eval_pair (coordMeasure θ) hne
  have hset : {ω : CouplingCoord θ → Bool | ω idx₁ = b₁ ∧ ω idx₂ = b₂} =
      (fun ω : CouplingCoord θ → Bool ↦ (ω idx₁, ω idx₂)) ⁻¹' ({b₁} ×ˢ {b₂}) := by
    ext ω
    simp
  have hprod : MeasurableSet (({b₁} : Set Bool) ×ˢ ({b₂} : Set Bool)) :=
    (MeasurableSet.singleton b₁).prod (MeasurableSet.singleton b₂)
  rw [hset, hmp.measureReal_preimage hprod.nullMeasurableSet, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    coordMeasure_real_singleton, coordMeasure_real_singleton]

private def edgeBoolG (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ)
    (ω : CouplingCoord θ → Bool) : Bool :=
  ω (e, 0)

private def edgeBoolH (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ)
    (ω : CouplingCoord θ → Bool) : Bool :=
  if (e.1.2 : ℕ) < θ.K then
    if ω (e, 0) then ω (e, 1) else ω (e, 2)
  else ω (e, 1)

private lemma sampleMeasure_real_edge_cell (θ : CorrelatedBernoulliParams)
    (e : CouplingEdge θ) (hj : (e.1.2 : ℕ) < θ.K) (a b : Bool) :
    (correlatedBernoulliSampleMeasure θ).real
      {ω | edgeBoolG θ e ω = a ∧ edgeBoolH θ e ω = b} =
      correlatedEdgeCellProb (θ.p e.1.1 e.1.2) (θ.ρ e.1.1 e.1.2) a b := by
  have hp0 : couplingBernoulliParam θ (e, 0) = θ.p e.1.1 e.1.2 := rfl
  have hp1 : couplingBernoulliParam θ (e, 1) =
      θ.ρ e.1.1 e.1.2 + (1 - θ.ρ e.1.1 e.1.2) * θ.p e.1.1 e.1.2 := by
    change (if (e.1.2 : ℕ) < θ.K then _ else _) = _
    simp [hj]
  have hp2 : couplingBernoulliParam θ (e, 2) =
      (1 - θ.ρ e.1.1 e.1.2) * θ.p e.1.1 e.1.2 := by
    change (if (e.1.2 : ℕ) < θ.K then _ else _) = _
    simp [hj]
  cases a
  · have hset : {ω : CouplingCoord θ → Bool | edgeBoolG θ e ω = false ∧ edgeBoolH θ e ω = b} =
        {ω : CouplingCoord θ → Bool | ω (e, 0) = false ∧ ω (e, 2) = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, edgeBoolG, edgeBoolH, hj, ↓reduceIte]
      constructor
      · rintro ⟨h0, hH⟩
        rw [h0] at hH
        exact ⟨h0, hH⟩
      · rintro ⟨h0, h2⟩
        rw [h0]
        exact ⟨rfl, h2⟩
    have hne : ((e, (0 : Fin 3)) : CouplingCoord θ) ≠ (e, 2) := by
      intro h
      have h' : (0 : Fin 3) = 2 := congrArg Prod.snd h
      exact absurd h' (by decide)
    rw [hset, sampleMeasure_real_two_coords θ hne false b, hp0, hp2]
    cases b <;> simp <;> ring
  · have hset : {ω : CouplingCoord θ → Bool | edgeBoolG θ e ω = true ∧ edgeBoolH θ e ω = b} =
        {ω : CouplingCoord θ → Bool | ω (e, 0) = true ∧ ω (e, 1) = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, edgeBoolG, edgeBoolH, hj, ↓reduceIte]
      constructor
      · rintro ⟨h0, hH⟩
        rw [h0] at hH
        exact ⟨h0, hH⟩
      · rintro ⟨h0, h1⟩
        rw [h0]
        exact ⟨rfl, h1⟩
    have hne : ((e, (0 : Fin 3)) : CouplingCoord θ) ≠ (e, 1) := by
      intro h
      have h' : (0 : Fin 3) = 1 := congrArg Prod.snd h
      exact absurd h' (by decide)
    rw [hset, sampleMeasure_real_two_coords θ hne true b, hp0, hp1]
    cases b <;> simp <;> ring

private lemma sampleMeasure_real_edge_cell_noncore (θ : CorrelatedBernoulliParams)
    (e : CouplingEdge θ) (hj : θ.K ≤ (e.1.2 : ℕ)) (a b : Bool) :
    (correlatedBernoulliSampleMeasure θ).real
      {ω | edgeBoolG θ e ω = a ∧ edgeBoolH θ e ω = b} =
      correlatedEdgeCellProb (θ.p e.1.1 e.1.2) 0 a b := by
  have hnot : ¬((e.1.2 : ℕ) < θ.K) := Nat.not_lt_of_ge hj
  have hp0 : couplingBernoulliParam θ (e, 0) = θ.p e.1.1 e.1.2 := rfl
  have hp1 : couplingBernoulliParam θ (e, 1) = θ.p e.1.1 e.1.2 := by
    change (if (e.1.2 : ℕ) < θ.K then _ else _) = _
    simp [hnot]
  have hset : {ω : CouplingCoord θ → Bool | edgeBoolG θ e ω = a ∧ edgeBoolH θ e ω = b} =
      {ω : CouplingCoord θ → Bool | ω (e, 0) = a ∧ ω (e, 1) = b} := by
    ext ω
    simp [edgeBoolG, edgeBoolH, hnot]
  have hne : ((e, (0 : Fin 3)) : CouplingCoord θ) ≠ (e, 1) := by
    intro h
    have h' : (0 : Fin 3) = 1 := congrArg Prod.snd h
    exact absurd h' (by decide)
  rw [hset, sampleMeasure_real_two_coords θ hne a b, hp0, hp1]
  cases a <;> cases b <;> simp <;> ring

private lemma sampleMeasure_real_edgeBoolG (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ) :
    (correlatedBernoulliSampleMeasure θ).real {ω | edgeBoolG θ e ω = true} =
      θ.p e.1.1 e.1.2 := by
  have hp0 : couplingBernoulliParam θ (e, 0) = θ.p e.1.1 e.1.2 := rfl
  simpa [edgeBoolG, hp0] using sampleMeasure_real_coord θ (e, 0) true

private lemma sampleMeasure_real_edgeBoolH (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ) :
    (correlatedBernoulliSampleMeasure θ).real {ω | edgeBoolH θ e ω = true} =
      θ.p e.1.1 e.1.2 := by
  by_cases hj : (e.1.2 : ℕ) < θ.K
  · have hdisj : Disjoint
        {ω : CouplingCoord θ → Bool | edgeBoolG θ e ω = true ∧ edgeBoolH θ e ω = true}
        {ω : CouplingCoord θ → Bool | edgeBoolG θ e ω = false ∧ edgeBoolH θ e ω = true} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      have h1' : edgeBoolG θ e ω = true := h1.1
      have h2' : edgeBoolG θ e ω = false := h2.1
      rw [h1'] at h2'
      cases h2'
    have hunion : {ω : CouplingCoord θ → Bool | edgeBoolH θ e ω = true} =
        {ω | edgeBoolG θ e ω = true ∧ edgeBoolH θ e ω = true} ∪
        {ω | edgeBoolG θ e ω = false ∧ edgeBoolH θ e ω = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      cases edgeBoolG θ e ω <;> simp
    have hm : MeasurableSet
        {ω : CouplingCoord θ → Bool | edgeBoolG θ e ω = false ∧ edgeBoolH θ e ω = true} :=
      MeasurableSet.of_discrete
    rw [hunion, measureReal_union hdisj hm,
      sampleMeasure_real_edge_cell θ e hj true true,
      sampleMeasure_real_edge_cell θ e hj false true,
      correlatedEdgeCellProb_true_true_add_false_true]
  · have hp1 : couplingBernoulliParam θ (e, 1) = θ.p e.1.1 e.1.2 := by
      change (if (e.1.2 : ℕ) < θ.K then _ else _) = _
      simp [hj]
    have hset : {ω : CouplingCoord θ → Bool | edgeBoolH θ e ω = true} =
        {ω : CouplingCoord θ → Bool | ω (e, 1) = true} := by
      ext ω
      simp [edgeBoolH, hj]
    rw [hset, sampleMeasure_real_coord θ (e, 1) true, hp1]
    simp

private lemma iIndepFun_edgeBoolPair (θ : CorrelatedBernoulliParams) :
    iIndepFun (fun (e : CouplingEdge θ) (ω : CouplingCoord θ → Bool) ↦
      (edgeBoolG θ e ω, edgeBoolH θ e ω)) (correlatedBernoulliSampleMeasure θ) := by
  let g : ∀ e : CouplingEdge θ, (∀ i : {idx : CouplingCoord θ // idx.1 = e}, Bool) → Bool × Bool :=
    fun e x ↦
      (x ⟨(e, 0), rfl⟩,
       if (e.1.2 : ℕ) < θ.K then
         if x ⟨(e, 0), rfl⟩ then x ⟨(e, 1), rfl⟩ else x ⟨(e, 2), rfl⟩
       else x ⟨(e, 1), rfl⟩)
  let ν : CouplingEdge θ → Measure (Bool × Bool) :=
    fun e ↦ (Measure.pi fun i : {idx : CouplingCoord θ // idx.1 = e} ↦ coordMeasure θ i).map (g e)
  have hg_meas : ∀ e, Measurable (g e) := fun _ ↦ Measurable.of_discrete
  have hν_prob : ∀ e, IsProbabilityMeasure (ν e) := fun e ↦
    (Measure.isProbabilityMeasure_map_iff (hg_meas e).aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving
      (fun (ω : CouplingCoord θ → Bool) (e : CouplingEdge θ) ↦
        (edgeBoolG θ e ω, edgeBoolH θ e ω))
      (correlatedBernoulliSampleMeasure θ) (Measure.pi ν) :=
    TauCeti.measurePreserving_pi_fiberwise Prod.fst (coordMeasure θ) ν
      fun e ↦ ⟨hg_meas e, rfl⟩
  have hcomp_meas : ∀ e : CouplingEdge θ,
      Measurable (fun ω : CouplingCoord θ → Bool ↦ (edgeBoolG θ e ω, edgeBoolH θ e ω)) :=
    fun _ ↦ Measurable.of_discrete
  refine (iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hcomp_meas e).aemeasurable).2 ?_
  rw [hmp.map_eq]
  congr 1
  funext e
  have heval :
      MeasurePreserving (fun z : CouplingEdge θ → Bool × Bool ↦ z e) (Measure.pi ν) (ν e) :=
    measurePreserving_eval ν e
  exact (heval.comp hmp).map_eq.symm

/-- The constructive three-Bernoulli coupling `(couplingGraphG θ, couplingGraphH θ)` under
`correlatedBernoulliSampleMeasure θ` realizes `IsCorrelatedBernoulliGraphs`. -/
theorem isCorrelatedBernoulliGraphs_coupling (θ : CorrelatedBernoulliParams) :
    IsCorrelatedBernoulliGraphs (correlatedBernoulliSampleMeasure θ) θ
      (couplingGraphG θ) (couplingGraphH θ) := by
  refine ⟨measurable_couplingGraphG θ, measurable_couplingGraphH θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    let e : CouplingEdge θ :=
      ⟨(Fin.castLE (le_max_left _ _) i, Fin.castLE (le_max_left _ _) j), hij⟩
    have hadj : ∀ ω : CouplingCoord θ → Bool,
        (couplingGraphG θ ω).Adj i j ↔ edgeBoolG θ e ω = true := by
      intro ω
      change (if hlt : (i : ℕ) < (j : ℕ) then _ else _) ↔ _
      rw [dite_eq_left_of_eq_true (eq_true hij)]
      rfl
    have hset : {ω : CouplingCoord θ → Bool | (couplingGraphG θ ω).Adj i j} =
        {ω | edgeBoolG θ e ω = true} := by
      ext ω
      exact hadj ω
    rw [hset]
    exact sampleMeasure_real_edgeBoolG θ e
  · intro i j hij
    let e : CouplingEdge θ :=
      ⟨(Fin.castLE (le_max_right _ _) i, Fin.castLE (le_max_right _ _) j), hij⟩
    have hadj : ∀ ω : CouplingCoord θ → Bool,
        (couplingGraphH θ ω).Adj i j ↔ edgeBoolH θ e ω = true := by
      intro ω
      change (if hlt : (i : ℕ) < (j : ℕ) then _ else _) ↔ _
      rw [dite_eq_left_of_eq_true (eq_true hij)]
      dsimp only [edgeBoolH, e]
      by_cases hj : (j : ℕ) < θ.K <;> cases ω (e, 0) <;> simp [hj]
    have hset : {ω : CouplingCoord θ → Bool | (couplingGraphH θ ω).Adj i j} =
        {ω | edgeBoolH θ e ω = true} := by
      ext ω
      exact hadj ω
    rw [hset]
    exact sampleMeasure_real_edgeBoolH θ e
  · intro i j a b hij
    let e : CouplingEdge θ :=
      ⟨(Fin.castLE (le_trans θ.K_le_m (le_max_left _ _)) i,
        Fin.castLE (le_trans θ.K_le_m (le_max_left _ _)) j), hij⟩
    have hadjG : ∀ ω : CouplingCoord θ → Bool,
        adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_m j) =
          edgeBoolG θ e ω := by
      intro ω
      cases hval : edgeBoolG θ e ω
      · rw [adjBool_eq_false_iff]
        change ¬ (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        change ¬ (ω (e, 0) = true)
        rw [show ω (e, 0) = false from hval]
        simp
      · rw [adjBool_eq_true_iff]
        change (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        exact hval
    have hadjH : ∀ ω : CouplingCoord θ → Bool,
        adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n i) (Fin.castLE θ.K_le_n j) =
          edgeBoolH θ e ω := by
      intro ω
      cases hval : edgeBoolH θ e ω
      · rw [adjBool_eq_false_iff]
        change ¬ (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        change ¬ (if (j : ℕ) < θ.K then _ else _)
        simp only [j.isLt, ↓reduceIte]
        have hval' : (if ω (e, 0) then ω (e, 1) else ω (e, 2)) = false := by
          simpa [edgeBoolH, e, j.isLt] using hval
        cases h0 : ω (e, 0) <;> simp_all [e]
      · rw [adjBool_eq_true_iff]
        change (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        change (if (j : ℕ) < θ.K then _ else _)
        simp only [j.isLt, ↓reduceIte]
        have hval' : (if ω (e, 0) then ω (e, 1) else ω (e, 2)) = true := by
          simpa [edgeBoolH, e, j.isLt] using hval
        cases h0 : ω (e, 0) <;> simp_all [e]
    have hset : {ω : CouplingCoord θ → Bool |
        adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_m j) = a ∧
        adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n i) (Fin.castLE θ.K_le_n j) = b} =
        {ω | edgeBoolG θ e ω = a ∧ edgeBoolH θ e ω = b} := by
      ext ω
      simp [hadjG ω, hadjH ω]
    rw [hset]
    exact sampleMeasure_real_edge_cell θ e j.isLt a b
  · intro i j a b hij hjK
    let e : CouplingEdge θ :=
      ⟨(Fin.castLE (le_trans (min_le_left _ _) (le_max_left _ _)) i,
        Fin.castLE (le_trans (min_le_left _ _) (le_max_left _ _)) j), hij⟩
    have hjnot : ¬((j : ℕ) < θ.K) := Nat.not_lt_of_ge hjK
    have hadjG : ∀ ω : CouplingCoord θ → Bool,
        adjBool (couplingGraphG θ ω) (Fin.castLE (min_le_left _ _) i)
          (Fin.castLE (min_le_left _ _) j) = edgeBoolG θ e ω := by
      intro ω
      cases hval : edgeBoolG θ e ω
      · rw [adjBool_eq_false_iff]
        change ¬ (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        change ¬ (ω (e, 0) = true)
        rw [show ω (e, 0) = false from hval]
        simp
      · rw [adjBool_eq_true_iff]
        change (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        exact hval
    have hadjH : ∀ ω : CouplingCoord θ → Bool,
        adjBool (couplingGraphH θ ω) (Fin.castLE (min_le_right _ _) i)
          (Fin.castLE (min_le_right _ _) j) = edgeBoolH θ e ω := by
      intro ω
      cases hval : edgeBoolH θ e ω
      · rw [adjBool_eq_false_iff]
        change ¬ (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        change ¬ (if (j : ℕ) < θ.K then _ else _)
        simp only [hjnot, ↓reduceIte]
        have hval' : ω (e, 1) = false := by
          simpa [edgeBoolH, e, hjnot] using hval
        simp [e, hval']
      · rw [adjBool_eq_true_iff]
        change (if hlt : (i : ℕ) < (j : ℕ) then _ else _)
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        change (if (j : ℕ) < θ.K then _ else _)
        simp only [hjnot, ↓reduceIte]
        have hval' : ω (e, 1) = true := by
          simpa [edgeBoolH, e, hjnot] using hval
        simp [e, hval']
    have hset : {ω : CouplingCoord θ → Bool |
        adjBool (couplingGraphG θ ω) (Fin.castLE (min_le_left _ _) i)
          (Fin.castLE (min_le_left _ _) j) = a ∧
        adjBool (couplingGraphH θ ω) (Fin.castLE (min_le_right _ _) i)
          (Fin.castLE (min_le_right _ _) j) = b} =
        {ω | edgeBoolG θ e ω = a ∧ edgeBoolH θ e ω = b} := by
      ext ω
      simp [hadjG ω, hadjH ω]
    rw [hset]
    exact sampleMeasure_real_edge_cell_noncore θ e hjK a b
  · let mask : CouplingEdge θ → Bool × Bool → Bool × Bool := fun e p ↦
      (if (e.1.2 : ℕ) < θ.m then p.1 else false,
       if (e.1.2 : ℕ) < θ.n then p.2 else false)
    have hcomp := (iIndepFun_edgeBoolPair θ).comp mask (fun _ ↦ Measurable.of_discrete)
    have hfun : (fun (e : CouplingEdge θ) (ω : CouplingCoord θ → Bool) ↦
        mask e (edgeBoolG θ e ω, edgeBoolH θ e ω)) =
        fun (e : CouplingEdge θ) (ω : CouplingCoord θ → Bool) ↦
          ((if h1 : (e.1.1 : ℕ) < θ.m then
              if h2 : (e.1.2 : ℕ) < θ.m then
                adjBool (couplingGraphG θ ω) ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
              else false
            else false),
           (if h1 : (e.1.1 : ℕ) < θ.n then
              if h2 : (e.1.2 : ℕ) < θ.n then
                adjBool (couplingGraphH θ ω) ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
              else false
            else false)) := by
      funext e ω
      simp only [mask, Prod.mk.injEq]
      constructor
      · by_cases h2 : (e.1.2 : ℕ) < θ.m
        · have h1 : (e.1.1 : ℕ) < θ.m := lt_trans e.2 h2
          simp only [h2, h1, ↓reduceIte, ↓reduceDIte]
          cases hval : edgeBoolG θ e ω
          · symm
            rw [adjBool_eq_false_iff]
            change ¬ (if hlt : (e.1.1 : ℕ) < (e.1.2 : ℕ) then _ else _)
            rw [dite_eq_left_of_eq_true (eq_true e.2)]
            change ¬ (ω (e, 0) = true)
            rw [show ω (e, 0) = false from hval]
            simp
          · symm
            rw [adjBool_eq_true_iff]
            change (if hlt : (e.1.1 : ℕ) < (e.1.2 : ℕ) then _ else _)
            rw [dite_eq_left_of_eq_true (eq_true e.2)]
            exact hval
        · simp [h2]
      · by_cases h2 : (e.1.2 : ℕ) < θ.n
        · have h1 : (e.1.1 : ℕ) < θ.n := lt_trans e.2 h2
          simp only [h2, h1, ↓reduceIte, ↓reduceDIte]
          cases hval : edgeBoolH θ e ω
          · symm
            rw [adjBool_eq_false_iff]
            change ¬ (if hlt : (e.1.1 : ℕ) < (e.1.2 : ℕ) then _ else _)
            rw [dite_eq_left_of_eq_true (eq_true e.2)]
            change ¬ (if (e.1.2 : ℕ) < θ.K then _ else _)
            by_cases hj : (e.1.2 : ℕ) < θ.K
            · simp only [hj, ↓reduceIte]
              have hval' : (if ω (e, 0) then ω (e, 1) else ω (e, 2)) = false := by
                simpa [edgeBoolH, hj] using hval
              cases h0 : ω (e, 0) <;> simp_all
            · simp only [hj, ↓reduceIte]
              have hval' : ω (e, 1) = false := by
                simpa [edgeBoolH, hj] using hval
              simp [hval']
          · symm
            rw [adjBool_eq_true_iff]
            change (if hlt : (e.1.1 : ℕ) < (e.1.2 : ℕ) then _ else _)
            rw [dite_eq_left_of_eq_true (eq_true e.2)]
            change (if (e.1.2 : ℕ) < θ.K then _ else _)
            by_cases hj : (e.1.2 : ℕ) < θ.K
            · simp only [hj, ↓reduceIte]
              have hval' : (if ω (e, 0) then ω (e, 1) else ω (e, 2)) = true := by
                simpa [edgeBoolH, hj] using hval
              cases h0 : ω (e, 0) <;> simp_all
            · simp only [hj, ↓reduceIte]
              have hval' : ω (e, 1) = true := by
                simpa [edgeBoolH, hj] using hval
              simp [hval']
        · simp [h2]
    rwa [← hfun]

private noncomputable def edgePairMap (θ : CorrelatedBernoulliParams)
    (gh : SimpleGraph (Fin θ.m) × SimpleGraph (Fin θ.n)) (e : CouplingEdge θ) : Bool × Bool :=
  ((if h1 : (e.1.1 : ℕ) < θ.m then
      if h2 : (e.1.2 : ℕ) < θ.m then
        adjBool gh.1 ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
      else false
    else false),
   (if h1 : (e.1.1 : ℕ) < θ.n then
      if h2 : (e.1.2 : ℕ) < θ.n then
        adjBool gh.2 ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
      else false
    else false))

private lemma edgePairMap_injective (θ : CorrelatedBernoulliParams) :
    Function.Injective (edgePairMap θ) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
  have hg : g₁ = g₂ := by
    ext u v
    rcases lt_trichotomy (u : ℕ) (v : ℕ) with huv | huv | hvu
    · let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_left _ _) u, Fin.castLE (le_max_left _ _) v), huv⟩
      have hcoord := congrArg Prod.fst (congrFun heq e)
      simp only [edgePairMap, e, Fin.val_castLE, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
        at hcoord
      rw [← adjBool_eq_true_iff g₁, ← adjBool_eq_true_iff g₂, hcoord]
    · have huv' : u = v := Fin.ext huv
      subst huv'
      simp [SimpleGraph.irrefl]
    · let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_left _ _) v, Fin.castLE (le_max_left _ _) u), hvu⟩
      have hcoord := congrArg Prod.fst (congrFun heq e)
      simp only [edgePairMap, e, Fin.val_castLE, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
        at hcoord
      rw [SimpleGraph.adj_comm g₁, SimpleGraph.adj_comm g₂,
        ← adjBool_eq_true_iff g₁, ← adjBool_eq_true_iff g₂, hcoord]
  have hh : h₁ = h₂ := by
    ext u v
    rcases lt_trichotomy (u : ℕ) (v : ℕ) with huv | huv | hvu
    · let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_right _ _) u, Fin.castLE (le_max_right _ _) v), huv⟩
      have hcoord := congrArg Prod.snd (congrFun heq e)
      simp only [edgePairMap, e, Fin.val_castLE, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
        at hcoord
      rw [← adjBool_eq_true_iff h₁, ← adjBool_eq_true_iff h₂, hcoord]
    · have huv' : u = v := Fin.ext huv
      subst huv'
      simp [SimpleGraph.irrefl]
    · let e : CouplingEdge θ :=
        ⟨(Fin.castLE (le_max_right _ _) v, Fin.castLE (le_max_right _ _) u), hvu⟩
      have hcoord := congrArg Prod.snd (congrFun heq e)
      simp only [edgePairMap, e, Fin.val_castLE, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
        at hcoord
      rw [SimpleGraph.adj_comm h₁, SimpleGraph.adj_comm h₂,
        ← adjBool_eq_true_iff h₁, ← adjBool_eq_true_iff h₂, hcoord]
  exact Prod.ext hg hh

private lemma measurable_of_finite {α β : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private noncomputable def edgePairRealProb (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ)
    (ab : Bool × Bool) : ℝ :=
  if (e.1.2 : ℕ) < θ.K then
    correlatedEdgeCellProb (θ.p e.1.1 e.1.2) (θ.ρ e.1.1 e.1.2) ab.1 ab.2
  else if (e.1.2 : ℕ) < θ.m ∧ (e.1.2 : ℕ) < θ.n then
    correlatedEdgeCellProb (θ.p e.1.1 e.1.2) 0 ab.1 ab.2
  else if (e.1.2 : ℕ) < θ.m then
    if ab.2 then 0 else if ab.1 then θ.p e.1.1 e.1.2 else 1 - θ.p e.1.1 e.1.2
  else
    if ab.1 then 0 else if ab.2 then θ.p e.1.1 e.1.2 else 1 - θ.p e.1.1 e.1.2

private lemma map_edgePairMap_eval_real_singleton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : CorrelatedBernoulliParams}
    {G : Ω → SimpleGraph (Fin θ.m)} {H : Ω → SimpleGraph (Fin θ.n)}
    (hGH : IsCorrelatedBernoulliGraphs P θ G H) (e : CouplingEdge θ) (ab : Bool × Bool) :
    (P.map (fun ω ↦ edgePairMap θ (G ω, H ω) e)).real {ab} = edgePairRealProb θ e ab := by
  rcases hGH with ⟨hGm, hHm, hGedge, hHedge, hcore, hnoncore, _⟩
  rcases ab with ⟨a, b⟩
  have heval_meas : Measurable (fun ω ↦ edgePairMap θ (G ω, H ω) e) :=
    (measurable_of_finite fun gh ↦ edgePairMap θ gh e).comp (hGm.prodMk hHm)
  rw [map_measureReal_apply heval_meas (MeasurableSet.singleton (a, b))]
  have hpre : (fun ω ↦ edgePairMap θ (G ω, H ω) e) ⁻¹' {(a, b)} =
      {ω | (edgePairMap θ (G ω, H ω) e).1 = a ∧ (edgePairMap θ (G ω, H ω) e).2 = b} := by
    ext ω
    simp [Prod.ext_iff]
  rw [hpre]
  by_cases hjK : (e.1.2 : ℕ) < θ.K
  · have hm2 : (e.1.2 : ℕ) < θ.m := lt_of_lt_of_le hjK θ.K_le_m
    have hm1 : (e.1.1 : ℕ) < θ.m := lt_trans e.2 hm2
    have hn2 : (e.1.2 : ℕ) < θ.n := lt_of_lt_of_le hjK θ.K_le_n
    have hn1 : (e.1.1 : ℕ) < θ.n := lt_trans e.2 hn2
    let iK : Fin θ.K := ⟨e.1.1, lt_trans e.2 hjK⟩
    let jK : Fin θ.K := ⟨e.1.2, hjK⟩
    have hGi : Fin.castLE θ.K_le_m iK = ⟨e.1.1, hm1⟩ := rfl
    have hGj : Fin.castLE θ.K_le_m jK = ⟨e.1.2, hm2⟩ := rfl
    have hHi : Fin.castLE θ.K_le_n iK = ⟨e.1.1, hn1⟩ := rfl
    have hHj : Fin.castLE θ.K_le_n jK = ⟨e.1.2, hn2⟩ := rfl
    have hset : {ω : Ω | (edgePairMap θ (G ω, H ω) e).1 = a ∧
        (edgePairMap θ (G ω, H ω) e).2 = b} =
        {ω | adjBool (G ω) (Fin.castLE θ.K_le_m iK) (Fin.castLE θ.K_le_m jK) = a ∧
          adjBool (H ω) (Fin.castLE θ.K_le_n iK) (Fin.castLE θ.K_le_n jK) = b} := by
      ext ω
      simp [edgePairMap, hm1, hm2, hn1, hn2, hGi, hGj, hHi, hHj]
    rw [hset, hcore iK jK a b e.2]
    simp [edgePairRealProb, hjK, iK, jK]
  · by_cases hmn : (e.1.2 : ℕ) < θ.m ∧ (e.1.2 : ℕ) < θ.n
    · have hmin : (e.1.2 : ℕ) < min θ.m θ.n := lt_min hmn.1 hmn.2
      have hm1 : (e.1.1 : ℕ) < θ.m := lt_trans e.2 hmn.1
      have hn1 : (e.1.1 : ℕ) < θ.n := lt_trans e.2 hmn.2
      let iM : Fin (min θ.m θ.n) := ⟨e.1.1, lt_trans e.2 hmin⟩
      let jM : Fin (min θ.m θ.n) := ⟨e.1.2, hmin⟩
      have hGi : Fin.castLE (min_le_left _ _) iM = ⟨e.1.1, hm1⟩ := rfl
      have hGj : Fin.castLE (min_le_left _ _) jM = ⟨e.1.2, hmn.1⟩ := rfl
      have hHi : Fin.castLE (min_le_right _ _) iM = ⟨e.1.1, hn1⟩ := rfl
      have hHj : Fin.castLE (min_le_right _ _) jM = ⟨e.1.2, hmn.2⟩ := rfl
      have hset : {ω : Ω | (edgePairMap θ (G ω, H ω) e).1 = a ∧
          (edgePairMap θ (G ω, H ω) e).2 = b} =
          {ω | adjBool (G ω) (Fin.castLE (min_le_left _ _) iM)
              (Fin.castLE (min_le_left _ _) jM) = a ∧
            adjBool (H ω) (Fin.castLE (min_le_right _ _) iM)
              (Fin.castLE (min_le_right _ _) jM) = b} := by
        ext ω
        simp [edgePairMap, hm1, hmn.1, hn1, hmn.2, hGi, hGj, hHi, hHj]
      rw [hset, hnoncore iM jM a b e.2 (Nat.le_of_not_lt hjK)]
      simp [edgePairRealProb, hjK, hmn, iM, jM]
    · by_cases hm2 : (e.1.2 : ℕ) < θ.m
      · have hn2 : ¬((e.1.2 : ℕ) < θ.n) := fun h ↦ hmn ⟨hm2, h⟩
        have hm1 : (e.1.1 : ℕ) < θ.m := lt_trans e.2 hm2
        let u : Fin θ.m := ⟨e.1.1, hm1⟩
        let v : Fin θ.m := ⟨e.1.2, hm2⟩
        have hsnd : ∀ ω : Ω, (edgePairMap θ (G ω, H ω) e).2 = false := by
          intro ω
          by_cases hn1 : (e.1.1 : ℕ) < θ.n <;> simp [edgePairMap, hn1, hn2]
        cases b
        · have hset : {ω : Ω | (edgePairMap θ (G ω, H ω) e).1 = a ∧
              (edgePairMap θ (G ω, H ω) e).2 = false} =
              {ω | adjBool (G ω) u v = a} := by
            ext ω
            simp [edgePairMap, hm1, hm2, hn2, u, v]
          rw [hset]
          cases a
          · have hcompl : {ω : Ω | adjBool (G ω) u v = false} =
                {ω : Ω | (G ω).Adj u v}ᶜ := by
              ext ω
              simp
            have hmeas_adj : MeasurableSet {ω : Ω | (G ω).Adj u v} :=
              (SimpleGraph.measurable_iff_adj.mp hGm u v).setOf
            rw [hcompl, probReal_compl_eq_one_sub hmeas_adj, hGedge u v e.2]
            simp [edgePairRealProb, hjK, hm2, hn2, u, v]
          · have heq : {ω : Ω | adjBool (G ω) u v = true} = {ω : Ω | (G ω).Adj u v} := by
              ext ω
              simp
            rw [heq, hGedge u v e.2]
            simp [edgePairRealProb, hjK, hm2, hn2, u, v]
        · have hempty : {ω : Ω | (edgePairMap θ (G ω, H ω) e).1 = a ∧
              (edgePairMap θ (G ω, H ω) e).2 = true} = ∅ := by
            ext ω
            simp [hsnd ω]
          rw [hempty, measureReal_empty]
          simp [edgePairRealProb, hjK, hm2, hn2]
      · have hn2 : (e.1.2 : ℕ) < θ.n := by
          have hmax : (e.1.2 : ℕ) < max θ.m θ.n := e.1.2.isLt
          exact (lt_sup_iff.mp hmax).resolve_left hm2
        have hn1 : (e.1.1 : ℕ) < θ.n := lt_trans e.2 hn2
        let u : Fin θ.n := ⟨e.1.1, hn1⟩
        let v : Fin θ.n := ⟨e.1.2, hn2⟩
        have hfst : ∀ ω : Ω, (edgePairMap θ (G ω, H ω) e).1 = false := by
          intro ω
          by_cases hm1 : (e.1.1 : ℕ) < θ.m <;> simp [edgePairMap, hm1, hm2]
        cases a
        · have hset : {ω : Ω | (edgePairMap θ (G ω, H ω) e).1 = false ∧
              (edgePairMap θ (G ω, H ω) e).2 = b} =
              {ω | adjBool (H ω) u v = b} := by
            ext ω
            simp [edgePairMap, hm2, hn1, hn2, u, v]
          rw [hset]
          cases b
          · have hcompl : {ω : Ω | adjBool (H ω) u v = false} =
                {ω : Ω | (H ω).Adj u v}ᶜ := by
              ext ω
              simp
            have hmeas_adj : MeasurableSet {ω : Ω | (H ω).Adj u v} :=
              (SimpleGraph.measurable_iff_adj.mp hHm u v).setOf
            rw [hcompl, probReal_compl_eq_one_sub hmeas_adj, hHedge u v e.2]
            simp [edgePairRealProb, hjK, hm2, u, v]
          · have heq : {ω : Ω | adjBool (H ω) u v = true} = {ω : Ω | (H ω).Adj u v} := by
              ext ω
              simp
            rw [heq, hHedge u v e.2]
            simp [edgePairRealProb, hjK, hm2, u, v]
        · have hempty : {ω : Ω | (edgePairMap θ (G ω, H ω) e).1 = true ∧
              (edgePairMap θ (G ω, H ω) e).2 = b} = ∅ := by
            ext ω
            simp [hfst ω]
          rw [hempty, measureReal_empty]
          simp [edgePairRealProb, hjK, hm2]

/-- Any probability space realization `(G, H)` of `IsCorrelatedBernoulliGraphs` with parameter
`θ` has the same joint distribution on `SimpleGraph (Fin θ.m) × SimpleGraph (Fin θ.n)` as the
constructive three-Bernoulli coupling `(couplingGraphG θ, couplingGraphH θ)` under
`correlatedBernoulliSampleMeasure θ`. -/
theorem map_pair_eq_coupling_of_isCorrelatedBernoulliGraphs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : CorrelatedBernoulliParams}
    {G : Ω → SimpleGraph (Fin θ.m)} {H : Ω → SimpleGraph (Fin θ.n)}
    (hGH : IsCorrelatedBernoulliGraphs P θ G H) :
    P.map (fun ω ↦ (G ω, H ω)) =
      (correlatedBernoulliSampleMeasure θ).map
        (fun ω ↦ (couplingGraphG θ ω, couplingGraphH θ ω)) := by
  let Q := correlatedBernoulliSampleMeasure θ
  have hC : IsCorrelatedBernoulliGraphs Q θ (couplingGraphG θ) (couplingGraphH θ) :=
    isCorrelatedBernoulliGraphs_coupling θ
  let Φ₁ : Ω → CouplingEdge θ → Bool × Bool := fun ω ↦ edgePairMap θ (G ω, H ω)
  let Φ₂ : (CouplingCoord θ → Bool) → CouplingEdge θ → Bool × Bool :=
    fun ω ↦ edgePairMap θ (couplingGraphG θ ω, couplingGraphH θ ω)
  have hGH_meas : Measurable (fun ω ↦ (G ω, H ω)) := hGH.1.prodMk hGH.2.1
  have hCH_meas : Measurable (fun ω ↦ (couplingGraphG θ ω, couplingGraphH θ ω)) :=
    (measurable_couplingGraphG θ).prodMk (measurable_couplingGraphH θ)
  have hΦ_meas : Measurable (edgePairMap θ) := measurable_of_finite (edgePairMap θ)
  have hΦ₁_eval_meas : ∀ e : CouplingEdge θ, Measurable (fun ω ↦ Φ₁ ω e) := fun e ↦
    (measurable_of_finite fun gh ↦ edgePairMap θ gh e).comp hGH_meas
  have hΦ₂_eval_meas : ∀ e : CouplingEdge θ, Measurable (fun ω ↦ Φ₂ ω e) := fun e ↦
    (measurable_of_finite fun gh ↦ edgePairMap θ gh e).comp hCH_meas
  have hmap₁ : P.map Φ₁ = Measure.pi fun e ↦ P.map (fun ω ↦ Φ₁ ω e) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hΦ₁_eval_meas e).aemeasurable).mp
      hGH.2.2.2.2.2.2
  have hmap₂ : Q.map Φ₂ = Measure.pi fun e ↦ Q.map (fun ω ↦ Φ₂ ω e) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hΦ₂_eval_meas e).aemeasurable).mp
      hC.2.2.2.2.2.2
  have hmarg : ∀ e : CouplingEdge θ,
      P.map (fun ω ↦ Φ₁ ω e) = Q.map (fun ω ↦ Φ₂ ω e) := by
    intro e
    have hprob1 : IsProbabilityMeasure (P.map fun ω ↦ Φ₁ ω e) :=
      (Measure.isProbabilityMeasure_map_iff (hΦ₁_eval_meas e).aemeasurable).mpr inferInstance
    have hprob2 : IsProbabilityMeasure (Q.map fun ω ↦ Φ₂ ω e) :=
      (Measure.isProbabilityMeasure_map_iff (hΦ₂_eval_meas e).aemeasurable).mpr inferInstance
    refine Measure.ext_of_measureReal_singleton fun ab ↦ ?_
    rw [map_edgePairMap_eval_real_singleton hGH e ab,
      map_edgePairMap_eval_real_singleton hC e ab]
  have hpi : P.map Φ₁ = Q.map Φ₂ := by
    rw [hmap₁, hmap₂]
    congr 1
    funext e
    exact hmarg e
  refine Measure.ext_of_singleton fun p ↦ ?_
  have hpre : edgePairMap θ ⁻¹' {edgePairMap θ p} = {p} := by
    ext q
    simp [(edgePairMap_injective θ).eq_iff]
  have h1 : (P.map (fun ω ↦ (G ω, H ω))) {p} = (P.map Φ₁) {edgePairMap θ p} := by
    rw [← hpre, ← Measure.map_apply hΦ_meas (MeasurableSet.singleton (edgePairMap θ p)),
      Measure.map_map hΦ_meas hGH_meas]
    rfl
  have h2 : (Q.map (fun ω ↦ (couplingGraphG θ ω, couplingGraphH θ ω))) {p} =
      (Q.map Φ₂) {edgePairMap θ p} := by
    rw [← hpre, ← Measure.map_apply hΦ_meas (MeasurableSet.singleton (edgePairMap θ p)),
      Measure.map_map hΦ_meas hCH_meas]
    rfl
  rw [h1, h2, hpi]

/-- For any realization `(G, H)` of `IsCorrelatedBernoulliGraphs`, the probability of any
graph-pair event `S` equals the probability of `S` under the constructive three-Bernoulli
coupling `(couplingGraphG θ, couplingGraphH θ)`. -/
theorem measureReal_pair_mem_eq_coupling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : CorrelatedBernoulliParams}
    {G : Ω → SimpleGraph (Fin θ.m)} {H : Ω → SimpleGraph (Fin θ.n)}
    (hGH : IsCorrelatedBernoulliGraphs P θ G H)
    (S : Set (SimpleGraph (Fin θ.m) × SimpleGraph (Fin θ.n))) :
    P.real {ω | (G ω, H ω) ∈ S} =
      (correlatedBernoulliSampleMeasure θ).real
        {ω | (couplingGraphG θ ω, couplingGraphH θ ω) ∈ S} := by
  have hGH_meas : Measurable (fun ω ↦ (G ω, H ω)) := hGH.1.prodMk hGH.2.1
  have hCH_meas : Measurable (fun ω ↦ (couplingGraphG θ ω, couplingGraphH θ ω)) :=
    (measurable_couplingGraphG θ).prodMk (measurable_couplingGraphH θ)
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hpre1 : {ω | (G ω, H ω) ∈ S} = (fun ω ↦ (G ω, H ω)) ⁻¹' S := rfl
  have hpre2 : {ω | (couplingGraphG θ ω, couplingGraphH θ ω) ∈ S} =
      (fun ω ↦ (couplingGraphG θ ω, couplingGraphH θ ω)) ⁻¹' S := rfl
  rw [hpre1, hpre2, ← map_measureReal_apply hGH_meas hS, ← map_measureReal_apply hCH_meas hS,
    map_pair_eq_coupling_of_isCorrelatedBernoulliGraphs hGH]

end CorrelatedCoupling

/-! ### 2. Kim–Sudakov–Vu (2002) Bernoulli Bounded-Differences Inequality (Lemma 4) -/

section KimConcentration

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  linarith

private lemma bernoulli_mgf_step_le {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx_abs : |x| ≤ 1) :
    (1 - r) * Real.exp (-r * x) + r * Real.exp ((1 - r) * x) ≤
      Real.exp (r * (1 - r) * x ^ 2) := by
  have h1r0 : 0 ≤ 1 - r := by linarith
  have h1r1 : 1 - r ≤ 1 := by linarith
  have hu1 : |-r * x| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hr0]
    nlinarith [abs_nonneg x]
  have hu2 : |(1 - r) * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h1r0]
    nlinarith [abs_nonneg x]
  have he1 : Real.exp (-r * x) ≤ 1 + (-r * x) + (-r * x) ^ 2 :=
    exp_le_one_add_add_sq hu1
  have he2 : Real.exp ((1 - r) * x) ≤ 1 + (1 - r) * x + ((1 - r) * x) ^ 2 :=
    exp_le_one_add_add_sq hu2
  have hpoly :
      (1 - r) * (1 + (-r * x) + (-r * x) ^ 2) +
        r * (1 + (1 - r) * x + ((1 - r) * x) ^ 2) =
      1 + r * (1 - r) * x ^ 2 := by
    ring
  calc
    (1 - r) * Real.exp (-r * x) + r * Real.exp ((1 - r) * x)
      ≤ (1 - r) * (1 + (-r * x) + (-r * x) ^ 2) +
          r * (1 + (1 - r) * x + ((1 - r) * x) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 h1r0)
          (mul_le_mul_of_nonneg_left he2 hr0)
    _ = r * (1 - r) * x ^ 2 + 1 := by linarith
    _ ≤ Real.exp (r * (1 - r) * x ^ 2) := Real.add_one_le_exp _

private lemma piFinSuccAbove_zero_symm_same_bool {n : ℕ}
    (a : Bool) (w : Fin n → Bool) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Bool) 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove_bool {n : ℕ}
    (a : Bool) (w : Fin n → Bool) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (a, w)
      (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Bool) 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private noncomputable def stdBernoulli (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨r, ⟨hr0, hr1⟩⟩

private instance instIsProbabilityMeasureStdBernoulli (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (stdBernoulli r hr0 hr1) := by
  dsimp [stdBernoulli]
  infer_instance

private lemma integral_exp_mul_centered_bernoulli_succ {n : ℕ}
    {r : Fin (n + 1) → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    {f : (Fin (n + 1) → Bool) → ℝ} {L : ℝ}
    (hbd : HasBoundedDifferences f (fun _ ↦ L)) {t : ℝ} (ht0 : 0 ≤ t) (htL : t * L ≤ 1)
    (ih : ∀ {g : (Fin n → Bool) → ℝ},
      HasBoundedDifferences g (fun _ ↦ L) →
      ∫ w, Real.exp (t * (g w - ∫ w', g w' ∂Measure.pi
        (fun j : Fin n ↦ stdBernoulli (r (Fin.succAbove 0 j))
          (hr0 (Fin.succAbove 0 j)) (hr1 (Fin.succAbove 0 j)))))
        ∂Measure.pi (fun j : Fin n ↦ stdBernoulli (r (Fin.succAbove 0 j))
          (hr0 (Fin.succAbove 0 j)) (hr1 (Fin.succAbove 0 j)))
        ≤ Real.exp (t ^ 2 * L ^ 2 * ∑ j : Fin n,
            r (Fin.succAbove 0 j) * (1 - r (Fin.succAbove 0 j)))) :
    let μ := fun i : Fin (n + 1) ↦ stdBernoulli (r i) (hr0 i) (hr1 i)
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)) ∂Measure.pi μ
      ≤ Real.exp (t ^ 2 * L ^ 2 * ∑ i : Fin (n + 1), r i * (1 - r i)) := by
  intro μ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ inferInstance
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0
  set μ' : Fin n → Measure Bool := fun j ↦ μ (Fin.succAbove 0 j)
  set π' := Measure.pi μ'
  set I : ℝ := ∫ x', f x' ∂Measure.pi μ with hI_def
  have hf_meas : Measurable f := Measurable.of_discrete
  have hf_int : Integrable f (Measure.pi μ) := Integrable.of_finite
  have hf_prod_int : Integrable (fun p : Bool × (Fin n → Bool) ↦ f (e.symm p))
      ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ hf_int
  set g : (Fin n → Bool) → ℝ := fun w ↦ ∫ a : Bool, f (e.symm (a, w)) ∂μ 0 with hg_def
  have hgf : I = ∫ w, g w ∂π' := by
    rw [hI_def, TauCeti.integral_pi_succ μ f, integral_prod_symm _ hf_prod_int]
  have hbd' := ProbabilityTheory.hasBoundedDifferences_iff.mp hbd
  have hg_bd : HasBoundedDifferences g (fun _ ↦ L) := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]
    intro j w w' hww'
    have hpt : ∀ a : Bool, |f (e.symm (a, w)) - f (e.symm (a, w'))| ≤ L := by
      intro a
      refine hbd' (Fin.succAbove 0 j) (e.symm (a, w)) (e.symm (a, w')) fun l hl ↦ ?_
      rcases eq_or_ne l 0 with rfl | hl0
      · simp only [e, piFinSuccAbove_zero_symm_same_bool]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
        have hkj : k ≠ j := fun h ↦ hl (congrArg (Fin.succAbove 0) h)
        simp only [e, piFinSuccAbove_zero_symm_succAbove_bool]
        exact hww' k hkj
    rw [hg_def, ← integral_sub Integrable.of_finite Integrable.of_finite]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (μ 0) fun a ↦ (Real.norm_eq_abs _).trans_le (hpt a))
  have hcoord : ∀ w : Fin n → Bool,
      ∫ a : Bool, Real.exp (t * (f (e.symm (a, w)) - g w)) ∂μ 0
        ≤ Real.exp (t ^ 2 * L ^ 2 * (r 0 * (1 - r 0))) := by
    intro w
    have hg_eval : g w =
        r 0 * f (e.symm (true, w)) + (1 - r 0) * f (e.symm (false, w)) := by
      rw [hg_def]
      simpa [μ, stdBernoulli, smul_eq_mul] using
        integral_bernoulliMeasure true false ⟨r 0, ⟨hr0 0, hr1 0⟩⟩
          (fun a : Bool ↦ f (e.symm (a, w)))
    let Δ := f (e.symm (true, w)) - f (e.symm (false, w))
    have hΔ_abs : |Δ| ≤ L := by
      refine hbd' 0 (e.symm (true, w)) (e.symm (false, w)) fun l hl ↦ ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
      simp only [e, piFinSuccAbove_zero_symm_succAbove_bool]
    have hx_abs : |t * Δ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_left hΔ_abs ht0).trans htL
    have htrue_diff : t * (f (e.symm (true, w)) - g w) = (1 - r 0) * (t * Δ) := by
      rw [hg_eval]
      dsimp only [Δ]
      ring
    have hfalse_diff : t * (f (e.symm (false, w)) - g w) = -r 0 * (t * Δ) := by
      rw [hg_eval]
      dsimp only [Δ]
      ring
    have hint_eval :
        (∫ a : Bool, Real.exp (t * (f (e.symm (a, w)) - g w)) ∂μ 0) =
          (1 - r 0) * Real.exp (-r 0 * (t * Δ)) +
            r 0 * Real.exp ((1 - r 0) * (t * Δ)) := by
      have hbern := integral_bernoulliMeasure true false ⟨r 0, ⟨hr0 0, hr1 0⟩⟩
        (fun a : Bool ↦ Real.exp (t * (f (e.symm (a, w)) - g w)))
      change (∫ a : Bool, Real.exp (t * (f (e.symm (a, w)) - g w))
        ∂bernoulliMeasure true false ⟨r 0, ⟨hr0 0, hr1 0⟩⟩) = _
      rw [hbern, smul_eq_mul, smul_eq_mul, htrue_diff, hfalse_diff, add_comm]
    rw [hint_eval]
    refine (bernoulli_mgf_step_le (hr0 0) (hr1 0) hx_abs).trans ?_
    rw [Real.exp_le_exp]
    have hsq : (t * Δ) ^ 2 ≤ t ^ 2 * L ^ 2 := by
      have hΔ_sq : Δ ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg Δ) hΔ_abs 2
      calc
        (t * Δ) ^ 2 = t ^ 2 * Δ ^ 2 := by ring
        _ ≤ t ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hΔ_sq (sq_nonneg t)
    have hr_nonneg : 0 ≤ r 0 * (1 - r 0) :=
      mul_nonneg (hr0 0) (sub_nonneg.mpr (hr1 0))
    nlinarith
  have hpoint : ∀ w : Fin n → Bool,
      ∫ a : Bool, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0
        ≤ Real.exp (t ^ 2 * L ^ 2 * (r 0 * (1 - r 0))) * Real.exp (t * (g w - I)) := by
    intro w
    have hsplit : (fun a : Bool ↦ Real.exp (t * (f (e.symm (a, w)) - I))) =
        fun a : Bool ↦ Real.exp (t * (f (e.symm (a, w)) - g w)) * Real.exp (t * (g w - I)) := by
      funext a
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcoord w) (Real.exp_nonneg _)
  rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * (f x - I))),
    integral_prod_symm _ Integrable.of_finite]
  calc
    ∫ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0 ∂π'
      ≤ ∫ w, Real.exp (t ^ 2 * L ^ 2 * (r 0 * (1 - r 0))) *
          Real.exp (t * (g w - I)) ∂π' :=
        integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = Real.exp (t ^ 2 * L ^ 2 * (r 0 * (1 - r 0))) *
          ∫ w, Real.exp (t * (g w - I)) ∂π' :=
        integral_const_mul _ _
    _ ≤ Real.exp (t ^ 2 * L ^ 2 * (r 0 * (1 - r 0))) *
          Real.exp (t ^ 2 * L ^ 2 * ∑ j : Fin n,
            r (Fin.succAbove 0 j) * (1 - r (Fin.succAbove 0 j))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [hgf]
        exact ih hg_bd
    _ = Real.exp (t ^ 2 * L ^ 2 * ∑ i : Fin (n + 1), r i * (1 - r i)) := by
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_succAbove (fun i ↦ r i * (1 - r i)) 0]
        ring

private lemma integral_exp_mul_centered_bernoulli_fin :
    ∀ {N : ℕ} {r : Fin N → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
      {g : (Fin N → Bool) → ℝ} {L : ℝ},
      HasBoundedDifferences g (fun _ ↦ L) → ∀ {t : ℝ}, 0 ≤ t → t * L ≤ 1 →
      ∫ x, Real.exp (t * (g x - ∫ x', g x' ∂Measure.pi
        (fun i : Fin N ↦ stdBernoulli (r i) (hr0 i) (hr1 i))))
        ∂Measure.pi (fun i : Fin N ↦ stdBernoulli (r i) (hr0 i) (hr1 i))
        ≤ Real.exp (t ^ 2 * L ^ 2 * ∑ i : Fin N, r i * (1 - r i))
  | 0, r, hr0, hr1, g, L, _, t, _, _ => by
      let μ := fun i : Fin 0 ↦ stdBernoulli (r i) (hr0 i) (hr1 i)
      have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ inferInstance
      have hconst : ∀ x y : Fin 0 → Bool, g x = g y := fun x y ↦ by
        rw [Subsingleton.elim x y]
      have hInt : ∀ x : Fin 0 → Bool, (∫ x', g x' ∂Measure.pi μ) = g x := fun x ↦ by
        have hfun : (fun x' ↦ g x') = fun _ ↦ g x := funext fun y ↦ hconst y x
        rw [hfun]
        simp
      have hone : (fun x : Fin 0 → Bool ↦
          Real.exp (t * (g x - ∫ x', g x' ∂Measure.pi μ))) = fun _ ↦ 1 := by
        funext x
        rw [hInt x]
        simp
      change ∫ x, (fun x : Fin 0 → Bool ↦
        Real.exp (t * (g x - ∫ x', g x' ∂Measure.pi μ))) x ∂Measure.pi μ ≤ _
      rw [hone]
      simp
  | n + 1, r, hr0, hr1, g, L, hbd, t, ht0, htL =>
      integral_exp_mul_centered_bernoulli_succ hr0 hr1 hbd ht0 htL fun hg_bd ↦
        integral_exp_mul_centered_bernoulli_fin
          (fun j ↦ hr0 (Fin.succAbove 0 j))
          (fun j ↦ hr1 (Fin.succAbove 0 j))
          hg_bd ht0 htL

private lemma pi_bernoulli_upper_tail {N : ℕ} {r : Fin N → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    {g : (Fin N → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hbd : HasBoundedDifferences g (fun _ ↦ L))
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_lt : τ < 2 * (L * Real.sqrt (∑ i : Fin N, r i * (1 - r i))) / L) :
    let μ := fun i : Fin N ↦ stdBernoulli (r i) (hr0 i) (hr1 i)
    let σ := L * Real.sqrt (∑ i : Fin N, r i * (1 - r i))
    (Measure.pi μ).real {y | τ * σ ≤ g y - ∫ y', g y' ∂Measure.pi μ} ≤
      Real.exp (-τ ^ 2 / 4) := by
  intro μ σ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ inferInstance
  have hσ_pos : 0 < σ := by
    have hdiv : 0 < 2 * σ / L := lt_of_le_of_lt hτ0 hτ_lt
    by_contra hle
    push Not at hle
    have hdiv_le : 2 * σ / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
    linarith
  have hV_nonneg : 0 ≤ ∑ i : Fin N, r i * (1 - r i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr0 i) (sub_nonneg.mpr (hr1 i))
  have hσ_sq : σ ^ 2 = L ^ 2 * ∑ i : Fin N, r i * (1 - r i) := by
    dsimp only [σ]
    rw [mul_pow, Real.sq_sqrt hV_nonneg]
  let t : ℝ := τ / (2 * σ)
  have ht0 : 0 ≤ t := div_nonneg hτ0 (by linarith)
  have htL : t * L ≤ 1 := by
    have heq : t * L = τ / (2 * σ / L) := by
      dsimp only [t]
      field_simp [hL.ne', hσ_pos.ne']
    rw [heq]
    have hdiv_pos : 0 < 2 * σ / L := lt_of_le_of_lt hτ0 hτ_lt
    exact (div_le_one hdiv_pos).mpr hτ_lt.le
  let Z : (Fin N → Bool) → ℝ := fun y ↦ g y - ∫ y', g y' ∂Measure.pi μ
  have hsub : {y : Fin N → Bool | τ * σ ≤ Z y} ⊆
      {y : Fin N → Bool | Real.exp (t * (τ * σ)) ≤ Real.exp (t * Z y)} := by
    intro y hy
    rw [Set.mem_ofPred_eq, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hy ht0
  have hmarkov : Real.exp (t * (τ * σ)) *
      (Measure.pi μ).real {y | Real.exp (t * (τ * σ)) ≤ Real.exp (t * Z y)} ≤
      ∫ y, Real.exp (t * Z y) ∂Measure.pi μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      Integrable.of_finite _
  have hmgf : ∫ y, Real.exp (t * Z y) ∂Measure.pi μ ≤ Real.exp (t ^ 2 * σ ^ 2) := by
    calc
      ∫ y, Real.exp (t * Z y) ∂Measure.pi μ
        ≤ Real.exp (t ^ 2 * L ^ 2 * ∑ i : Fin N, r i * (1 - r i)) :=
          integral_exp_mul_centered_bernoulli_fin hr0 hr1 hbd ht0 htL
      _ = Real.exp (t ^ 2 * σ ^ 2) := by
          congr 1
          rw [hσ_sq]
          ring
  have hmul : Real.exp (t * (τ * σ)) * (Measure.pi μ).real {y | τ * σ ≤ Z y} ≤
      Real.exp (t ^ 2 * σ ^ 2) := by
    calc
      Real.exp (t * (τ * σ)) * (Measure.pi μ).real {y | τ * σ ≤ Z y}
        ≤ Real.exp (t * (τ * σ)) *
            (Measure.pi μ).real {y | Real.exp (t * (τ * σ)) ≤ Real.exp (t * Z y)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
      _ ≤ ∫ y, Real.exp (t * Z y) ∂Measure.pi μ := hmarkov
      _ ≤ Real.exp (t ^ 2 * σ ^ 2) := hmgf
  have hexp_pos : 0 < Real.exp (t * (τ * σ)) := Real.exp_pos _
  have hdiv_bound : (Measure.pi μ).real {y | τ * σ ≤ Z y} ≤
      Real.exp (t ^ 2 * σ ^ 2) / Real.exp (t * (τ * σ)) :=
    (le_div_iff₀' hexp_pos).mpr hmul
  refine hdiv_bound.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp only [t]
  field_simp [hσ_pos.ne']
  ring

private lemma map_eq_pi_stdBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {Y : Fin N → Ω → Bool} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P)
    {r : Fin N → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr_law : ∀ i, P.real {ω | Y i ω = true} = r i) :
    P.map (fun ω i ↦ Y i ω) =
      Measure.pi (fun i : Fin N ↦ stdBernoulli (r i) (hr0 i) (hr1 i)) := by
  rw [hY_indep.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable]
  congr 1
  funext i
  have hprob : IsProbabilityMeasure (P.map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY_meas i).aemeasurable).mpr inferInstance
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ ht hf
    have huniv : s = Set.univ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [huniv, measure_univ]
  · intro s _ ht hf
    have hsingleton : s = {true} := by
      ext b
      cases b <;> simp [ht, hf]
    rw [hsingleton, Measure.map_apply (hY_meas i) (MeasurableSet.singleton true)]
    have hpre : Y i ⁻¹' {true} = {ω | Y i ω = true} := rfl
    rw [hpre, ← ofReal_measureReal, hr_law i, ENNReal.coe_nnreal_eq]
    rfl
  · intro s _ ht hf
    have hsingleton : s = {false} := by
      ext b
      cases b <;> simp [ht, hf]
    have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b
      cases b <;> simp
    rw [hsingleton, hcompl, prob_compl_eq_one_sub (MeasurableSet.singleton true),
      Measure.map_apply (hY_meas i) (MeasurableSet.singleton true)]
    have hpre : Y i ⁻¹' {true} = {ω | Y i ω = true} := rfl
    rw [hpre, ← ofReal_measureReal, hr_law i, ENNReal.coe_nnreal_eq,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hr0 i)]
    rfl
  · intro s _ ht hf
    have hempty : s = ∅ := by
      ext b
      cases b <;> simp [ht, hf]
    rw [hempty, measure_empty]

/-- **Lemma 4 (`\label{thm:bound}`, Kim–Sudakov–Vu 2002 Bernoulli bounded-differences
inequality).** Let `Y_1, ..., Y_N` be independent `Bool`-valued Bernoulli random variables with
success probabilities `r_1, ..., r_N ∈ [0, 1]`, and let `g : (Fin N → Bool) → ℝ` change by at most
`L > 0` when any single coordinate is flipped. Setting `σ = L √(∑ r_i (1 - r_i))`, for every
`0 ≤ τ < 2 σ / L`,
`P(|g(Y_1, ..., Y_N) - E[g(Y_1, ..., Y_N)]| > τ σ) ≤ 2 exp(-τ^2 / 4)`. -/
theorem bernoulli_bounded_differences_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {Y : Fin N → Ω → Bool} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P)
    {r : Fin N → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr_law : ∀ i, P.real {ω | Y i ω = true} = r i)
    {g : (Fin N → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hbd : ∀ (i : Fin N) (y y' : Fin N → Bool),
      (∀ j, j ≠ i → y j = y' j) → |g y - g y'| ≤ L)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_lt : τ < 2 * (L * Real.sqrt (∑ i : Fin N, r i * (1 - r i))) / L) :
    let σ := L * Real.sqrt (∑ i : Fin N, r i * (1 - r i))
    P.real {ω | τ * σ < |g (fun i ↦ Y i ω) - ∫ ω', g (fun i ↦ Y i ω') ∂P|} ≤
      2 * Real.exp (-τ ^ 2 / 4) := by
  intro σ
  let μ := fun i : Fin N ↦ stdBernoulli (r i) (hr0 i) (hr1 i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ inferInstance
  let Φ : Ω → (Fin N → Bool) := fun ω i ↦ Y i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hY_meas
  have hmap : P.map Φ = Measure.pi μ := map_eq_pi_stdBernoulli hY_meas hY_indep hr0 hr1 hr_law
  have hg_meas : Measurable g := Measurable.of_discrete
  have hint_eq : (∫ ω', g (Φ ω') ∂P) = ∫ y', g y' ∂Measure.pi μ := by
    rw [← hmap, integral_map hΦ_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hbd_g : HasBoundedDifferences g (fun _ ↦ L) :=
    ProbabilityTheory.hasBoundedDifferences_iff.mpr hbd
  have hupper := pi_bernoulli_upper_tail hr0 hr1 hL hbd_g hτ0 hτ_lt
  have hlower_raw := pi_bernoulli_upper_tail hr0 hr1 hL hbd_g.neg hτ0 hτ_lt
  have hlower : (Measure.pi μ).real {y | τ * σ ≤ -(g y - ∫ y', g y' ∂Measure.pi μ)} ≤
      Real.exp (-τ ^ 2 / 4) := by
    have hset : {y : Fin N → Bool | τ * σ ≤ -(g y - ∫ y', g y' ∂Measure.pi μ)} =
        {y : Fin N → Bool | τ * σ ≤ (-g) y - ∫ y', (-g) y' ∂Measure.pi μ} := by
      ext y
      simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact hlower_raw
  have hpi_two_sided :
      (Measure.pi μ).real {y | τ * σ < |g y - ∫ y', g y' ∂Measure.pi μ|} ≤
        2 * Real.exp (-τ ^ 2 / 4) := by
    have hsub_le : {y : Fin N → Bool | τ * σ < |g y - ∫ y', g y' ∂Measure.pi μ|} ⊆
        {y : Fin N → Bool | τ * σ ≤ |g y - ∫ y', g y' ∂Measure.pi μ|} := by
      intro y hy
      rw [Set.mem_ofPred_eq] at hy ⊢
      exact le_of_lt hy
    calc
      (Measure.pi μ).real {y | τ * σ < |g y - ∫ y', g y' ∂Measure.pi μ|}
        ≤ (Measure.pi μ).real {y | τ * σ ≤ |g y - ∫ y', g y' ∂Measure.pi μ|} :=
          measureReal_mono hsub_le
      _ ≤ (Measure.pi μ).real {y | τ * σ ≤ g y - ∫ y', g y' ∂Measure.pi μ} +
            (Measure.pi μ).real {y | τ * σ ≤ -(g y - ∫ y', g y' ∂Measure.pi μ)} :=
          TauCeti.measureReal_le_abs_le_add
      _ ≤ Real.exp (-τ ^ 2 / 4) + Real.exp (-τ ^ 2 / 4) := add_le_add hupper hlower
      _ = 2 * Real.exp (-τ ^ 2 / 4) := by ring
  have hpre : {ω : Ω | τ * σ < |g (Φ ω) - ∫ ω', g (Φ ω') ∂P|} =
      Φ ⁻¹' {y : Fin N → Bool | τ * σ < |g y - ∫ y', g y' ∂Measure.pi μ|} := by
    ext ω
    simp [hint_eq]
  rw [hpre, ← map_measureReal_apply hΦ_meas MeasurableSet.of_discrete, hmap]
  exact hpi_two_sided

/-- `Fintype`-indexed version of Lemma 4 (`bernoulli_bounded_differences_tail`) for an arbitrary
finite coordinate index type `ι`. -/
theorem bernoulli_bounded_differences_tail_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → Bool} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P)
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr_law : ∀ i, P.real {ω | Y i ω = true} = r i)
    {g : (ι → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hbd : ∀ (i : ι) (y y' : ι → Bool),
      (∀ j, j ≠ i → y j = y' j) → |g y - g y'| ≤ L)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_lt : τ < 2 * (L * Real.sqrt (∑ i : ι, r i * (1 - r i))) / L) :
    let σ := L * Real.sqrt (∑ i : ι, r i * (1 - r i))
    P.real {ω | τ * σ < |g (fun i ↦ Y i ω) - ∫ ω', g (fun i ↦ Y i ω') ∂P|} ≤
      2 * Real.exp (-τ ^ 2 / 4) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let gFin : (Fin (Fintype.card ι) → Bool) → ℝ := fun z ↦ g (fun i ↦ z (e.symm i))
  have hbd_fin : ∀ (k : Fin (Fintype.card ι)) (z z' : Fin (Fintype.card ι) → Bool),
      (∀ l, l ≠ k → z l = z' l) → |gFin z - gFin z'| ≤ L := by
    intro k z z' hzz'
    refine hbd (e k) (fun i ↦ z (e.symm i)) (fun i ↦ z' (e.symm i)) fun j hj ↦ ?_
    exact hzz' (e.symm j) fun h ↦ hj (e.symm_apply_eq.mp h)
  have hsum : (∑ k : Fin (Fintype.card ι), r (e k) * (1 - r (e k))) =
      ∑ i : ι, r i * (1 - r i) :=
    e.sum_comp fun i ↦ r i * (1 - r i)
  have hmain := bernoulli_bounded_differences_tail
    (Y := fun k ω ↦ Y (e k) ω)
    (fun k ↦ hY_meas (e k))
    (hY_indep.precomp e.injective)
    (fun k ↦ hr0 (e k))
    (fun k ↦ hr1 (e k))
    (fun k ↦ hr_law (e k))
    hL hbd_fin hτ0 (by simpa only [hsum] using hτ_lt)
  have hg_eq : ∀ ω : Ω, gFin (fun k ↦ Y (e k) ω) = g (fun i ↦ Y i ω) := by
    intro ω
    dsimp only [gFin]
    congr 1
    funext i
    simp
  simpa only [hsum, hg_eq] using hmain

end KimConcentration

end Papers.arxiv_2306_04016
