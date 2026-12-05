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

public import Papers.arxiv_2306_04016.Defs
public import Papers.arxiv_2306_04016.BernoulliConcentration
public import Papers.arxiv_2306_04016.ConsistencyBounds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Edge-Coordinate Evaluations and Expectation Gap for Discrepancy

This module formalizes the unordered edge-coordinate reductions and the strict expectation gap
bound `(eqn:fifteen)` from Appendix A (`\label{appendixA}`, proof of Lemma 3
`\label{lemma:main}`, Equations `(eqn:six)`–`(eqn:fifteen)`, lines 978–1021) of Meng, Lou, Lin,
Lyzinski, and Fishkind (`arXiv:2306.04016v2`), under standard Lean axioms:

- **Unordered coupling edge evaluation**: `unorderedCouplingEdge`, `boolSign`, `couplingHBool`,
  and exact entry evaluations for `zeroDiagSignedAdjMatrix (couplingGraphG θ ω)` and
  `zeroDiagSignedAdjMatrix (couplingGraphH θ ω)`.
- **Edge product expectations**: `coreProd` has expectation
  at least `(1 - 2q)^2 + ε` on `S_I`, while `permProd` on `S_{PQ} \ (S ∪ S')` has independent
  edge factors and expectation at most `(1 - 2q)^2`.
- **Expectation lower bound (`\label{eqn:expect}`–`\label{eqn:fifteen}`)**:
  `integral_discrepancyRV_gt` shows `ε β / 2 < 𝔼[Y_{PQ}]` when `8 ≤ K` and `18 < ε K`.

## Main declarations

- `Papers.arxiv_2306_04016.unorderedCouplingEdge`: canonical ordered `CouplingEdge θ` attached
  to a pair `u ≠ v`.
- `Papers.arxiv_2306_04016.boolSign`, `Papers.arxiv_2306_04016.couplingHBool`: `±1` boolean
  conversion and second-graph three-coin coupling indicator.
- `Papers.arxiv_2306_04016.integral_discrepancyRV_gt`: strict expectation gap
  `ε β / 2 < 𝔼[Y_{PQ}]`.

## Source correspondence

- `ssSGM.tex`, Appendix A (`\label{appendixA}`, proof of Lemma 3
  `\label{lemma:main}`, Equations `(eqn:six)`–`(eqn:fifteen)`, lines 978–1021).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2306_04016

/-! ### 1. Unordered Edge Coordinates and Signed Adjacency Evaluation -/

section CouplingCoords

/-- Canonical ordered `CouplingEdge θ` attached to a distinct pair of natural vertex indices
`u ≠ v` below `max θ.m θ.n`. -/
@[expose] def unorderedCouplingEdge (θ : CorrelatedBernoulliParams)
    (u v : ℕ) (huv : u ≠ v) (hu : u < max θ.m θ.n) (hv : v < max θ.m θ.n) :
    CouplingEdge θ :=
  if h : u < v then ⟨(⟨u, hu⟩, ⟨v, hv⟩), h⟩
  else ⟨(⟨v, hv⟩, ⟨u, hu⟩), lt_of_le_of_ne (Nat.le_of_not_lt h) huv.symm⟩

/-- Definitional equality for `unorderedCouplingEdge`. -/
lemma unorderedCouplingEdge_def (θ : CorrelatedBernoulliParams)
    (u v : ℕ) (huv : u ≠ v) (hu : u < max θ.m θ.n) (hv : v < max θ.m θ.n) :
    unorderedCouplingEdge θ u v huv hu hv =
      if h : u < v then ⟨(⟨u, hu⟩, ⟨v, hv⟩), h⟩
      else ⟨(⟨v, hv⟩, ⟨u, hu⟩), lt_of_le_of_ne (Nat.le_of_not_lt h) huv.symm⟩ := rfl

/-- First vertex index of `unorderedCouplingEdge θ u v` equals `min u v`. -/
theorem unorderedCouplingEdge_fst_val (θ : CorrelatedBernoulliParams)
    (u v : ℕ) (huv : u ≠ v) (hu : u < max θ.m θ.n) (hv : v < max θ.m θ.n) :
    ((unorderedCouplingEdge θ u v huv hu hv).1.1 : ℕ) = min u v := by
  dsimp only [unorderedCouplingEdge]
  split_ifs with h
  · simp [min_eq_left h.le]
  · simp [min_eq_right (Nat.le_of_not_lt h)]

/-- Second vertex index of `unorderedCouplingEdge θ u v` equals `max u v`. -/
theorem unorderedCouplingEdge_snd_val (θ : CorrelatedBernoulliParams)
    (u v : ℕ) (huv : u ≠ v) (hu : u < max θ.m θ.n) (hv : v < max θ.m θ.n) :
    ((unorderedCouplingEdge θ u v huv hu hv).1.2 : ℕ) = max u v := by
  dsimp only [unorderedCouplingEdge]
  split_ifs with h
  · simp [max_eq_right h.le]
  · simp [max_eq_left (Nat.le_of_not_lt h)]

/-- Congruence of `unorderedCouplingEdge` under identical or swapped index pairs. -/
theorem unorderedCouplingEdge_congr (θ : CorrelatedBernoulliParams)
    {u₁ v₁ u₂ v₂ : ℕ} (h₁ : u₁ ≠ v₁) (hu₁ : u₁ < max θ.m θ.n) (hv₁ : v₁ < max θ.m θ.n)
    (h₂ : u₂ ≠ v₂) (hu₂ : u₂ < max θ.m θ.n) (hv₂ : v₂ < max θ.m θ.n)
    (hpair : (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) :
    unorderedCouplingEdge θ u₁ v₁ h₁ hu₁ hv₁ =
      unorderedCouplingEdge θ u₂ v₂ h₂ hu₂ hv₂ := by
  refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · simp only [unorderedCouplingEdge_fst_val]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact min_comm _ _]
  · simp only [unorderedCouplingEdge_snd_val]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact max_comm _ _]

/-- Equality of two `unorderedCouplingEdge` values holds iff the vertex pairs agree up to order. -/
theorem unorderedCouplingEdge_eq_iff (θ : CorrelatedBernoulliParams)
    {u₁ v₁ u₂ v₂ : ℕ} (h₁ : u₁ ≠ v₁) (hu₁ : u₁ < max θ.m θ.n) (hv₁ : v₁ < max θ.m θ.n)
    (h₂ : u₂ ≠ v₂) (hu₂ : u₂ < max θ.m θ.n) (hv₂ : v₂ < max θ.m θ.n) :
    unorderedCouplingEdge θ u₁ v₁ h₁ hu₁ hv₁ = unorderedCouplingEdge θ u₂ v₂ h₂ hu₂ hv₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hmin : min u₁ v₁ = min u₂ v₂ := by
      have hfst := congrArg (fun e : CouplingEdge θ ↦ (e.1.1 : ℕ)) heq
      rwa [unorderedCouplingEdge_fst_val, unorderedCouplingEdge_fst_val] at hfst
    have hmax : max u₁ v₁ = max u₂ v₂ := by
      have hsnd := congrArg (fun e : CouplingEdge θ ↦ (e.1.2 : ℕ)) heq
      rwa [unorderedCouplingEdge_snd_val, unorderedCouplingEdge_snd_val] at hsnd
    omega
  · exact unorderedCouplingEdge_congr θ h₁ hu₁ hv₁ h₂ hu₂ hv₂

/-- Conversion from `Bool` to `{-1, 1} ⊆ ℝ` (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional equality for `boolSign`. -/
lemma boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := rfl

/-- Evaluation of `boolSign true`. -/
@[simp]
theorem boolSign_true : boolSign true = 1 := rfl

/-- Evaluation of `boolSign false`. -/
@[simp]
theorem boolSign_false : boolSign false = -1 := rfl

/-- Every value of `boolSign` has absolute value `1`. -/
theorem boolSign_abs_eq_one (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp

/-- `boolSign a * boolSign b = 1` iff `a = b`. -/
theorem boolSign_mul_boolSign_eq_one_iff (a b : Bool) :
    boolSign a * boolSign b = 1 ↔ a = b := by
  cases a <;> cases b <;> norm_num [boolSign]

/-- Every product `boolSign a * boolSign b` is either `1` or `-1`. -/
theorem boolSign_mul_boolSign_cases (a b : Bool) :
    boolSign a * boolSign b = 1 ∨ boolSign a * boolSign b = -1 := by
  cases a <;> cases b <;> norm_num [boolSign]

/-- Second-graph edge boolean extracted from the 3-Bernoulli coupling coordinate vector `ω`. -/
@[expose] def couplingHBool (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ)
    (ω : CouplingCoord θ → Bool) : Bool :=
  if (e.1.2 : ℕ) < θ.K then
    if ω (e, 0) then ω (e, 1) else ω (e, 2)
  else ω (e, 1)

/-- Definitional equality for `couplingHBool`. -/
lemma couplingHBool_def (θ : CorrelatedBernoulliParams) (e : CouplingEdge θ)
    (ω : CouplingCoord θ → Bool) :
    couplingHBool θ e ω =
      if (e.1.2 : ℕ) < θ.K then
        if ω (e, 0) then ω (e, 1) else ω (e, 2)
      else ω (e, 1) := rfl

/-- Adjacency in `couplingGraphG θ ω` for distinct vertices `i ≠ j` equals `ω (e, 0) = true`. -/
theorem couplingGraphG_adj_iff_bool (θ : CorrelatedBernoulliParams)
    (ω : CouplingCoord θ → Bool) {i j : Fin θ.m} (hij : i ≠ j) :
    (couplingGraphG θ ω).Adj i j ↔
      ω (unorderedCouplingEdge θ i j (fun h ↦ hij (Fin.ext h))
        (lt_of_lt_of_le i.isLt (le_max_left _ _))
        (lt_of_lt_of_le j.isLt (le_max_left _ _)), 0) = true := by
  let e := unorderedCouplingEdge θ i j (fun h ↦ hij (Fin.ext h))
    (lt_of_lt_of_le i.isLt (le_max_left _ _)) (lt_of_lt_of_le j.isLt (le_max_left _ _))
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have he_eq : (⟨(Fin.castLE (le_max_left _ _) i,
        Fin.castLE (le_max_left _ _) j), hlt⟩ : CouplingEdge θ) = e := by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [e, unorderedCouplingEdge_fst_val, min_eq_left hlt.le]
      · simp [e, unorderedCouplingEdge_snd_val, max_eq_right hlt.le]
    change (if h : (i : ℕ) < (j : ℕ) then _ else _) ↔ _
    rw [dite_eq_left_of_eq_true (eq_true hlt), he_eq]
  · exact False.elim (hij (Fin.ext heq))
  · have hnot : ¬((i : ℕ) < (j : ℕ)) := Nat.not_lt_of_gt hgt
    have he_eq : (⟨(Fin.castLE (le_max_left _ _) j,
        Fin.castLE (le_max_left _ _) i), hgt⟩ : CouplingEdge θ) = e := by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [e, unorderedCouplingEdge_fst_val, min_eq_right hgt.le]
      · simp [e, unorderedCouplingEdge_snd_val, max_eq_left hgt.le]
    change (if h : (i : ℕ) < (j : ℕ) then _ else _) ↔ _
    rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      dite_eq_left_of_eq_true (eq_true hgt), he_eq]

/-- Adjacency in `couplingGraphH θ ω` for distinct vertices `i ≠ j` equals
`couplingHBool θ e ω = true`. -/
theorem couplingGraphH_adj_iff_bool (θ : CorrelatedBernoulliParams)
    (ω : CouplingCoord θ → Bool) {i j : Fin θ.n} (hij : i ≠ j) :
    (couplingGraphH θ ω).Adj i j ↔
      couplingHBool θ (unorderedCouplingEdge θ i j (fun h ↦ hij (Fin.ext h))
        (lt_of_lt_of_le i.isLt (le_max_right _ _))
        (lt_of_lt_of_le j.isLt (le_max_right _ _))) ω = true := by
  let e := unorderedCouplingEdge θ i j (fun h ↦ hij (Fin.ext h))
    (lt_of_lt_of_le i.isLt (le_max_right _ _)) (lt_of_lt_of_le j.isLt (le_max_right _ _))
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have he_eq : (⟨(Fin.castLE (le_max_right _ _) i,
        Fin.castLE (le_max_right _ _) j), hlt⟩ : CouplingEdge θ) = e := by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [e, unorderedCouplingEdge_fst_val, min_eq_left hlt.le]
      · simp [e, unorderedCouplingEdge_snd_val, max_eq_right hlt.le]
    have hesnd : (e.1.2 : ℕ) = (j : ℕ) := by
      rw [unorderedCouplingEdge_snd_val]; exact max_eq_right hlt.le
    change (if h : (i : ℕ) < (j : ℕ) then _ else _) ↔ _
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    change (if (j : ℕ) < θ.K then _ else _) ↔ couplingHBool θ e ω = true
    rw [couplingHBool_def, hesnd, ← he_eq]
    by_cases hj : (j : ℕ) < θ.K <;> cases ω _ <;> simp [hj]
  · exact False.elim (hij (Fin.ext heq))
  · have hnot : ¬((i : ℕ) < (j : ℕ)) := Nat.not_lt_of_gt hgt
    have he_eq : (⟨(Fin.castLE (le_max_right _ _) j,
        Fin.castLE (le_max_right _ _) i), hgt⟩ : CouplingEdge θ) = e := by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [e, unorderedCouplingEdge_fst_val, min_eq_right hgt.le]
      · simp [e, unorderedCouplingEdge_snd_val, max_eq_left hgt.le]
    have hesnd : (e.1.2 : ℕ) = (i : ℕ) := by
      rw [unorderedCouplingEdge_snd_val]; exact max_eq_left hgt.le
    change (if h : (i : ℕ) < (j : ℕ) then _ else _) ↔ _
    rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      dite_eq_left_of_eq_true (eq_true hgt)]
    change (if (i : ℕ) < θ.K then _ else _) ↔ couplingHBool θ e ω = true
    rw [couplingHBool_def, hesnd, ← he_eq]
    by_cases hi : (i : ℕ) < θ.K <;> cases ω _ <;> simp [hi]

/-- Off-diagonal entry evaluation of `zeroDiagSignedAdjMatrix (couplingGraphG θ ω)`. -/
theorem zeroDiagSignedAdjMatrix_couplingGraphG_of_ne (θ : CorrelatedBernoulliParams)
    (ω : CouplingCoord θ → Bool) {i j : Fin θ.m} (hij : i ≠ j) :
    let e := unorderedCouplingEdge θ i j (fun h ↦ hij (Fin.ext h))
      (lt_of_lt_of_le i.isLt (le_max_left _ _)) (lt_of_lt_of_le j.isLt (le_max_left _ _))
    zeroDiagSignedAdjMatrix (couplingGraphG θ ω) i j = boolSign (ω (e, 0)) := by
  classical
  intro e
  rw [zeroDiagSignedAdjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
  by_cases hadj : (couplingGraphG θ ω).Adj i j
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)]
    have ht : ω (e, 0) = true := (couplingGraphG_adj_iff_bool θ ω hij).mp hadj
    simp [ht]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h)]
    have hf : ω (e, 0) = false := by
      cases hv : ω (e, 0)
      · rfl
      · exact False.elim (hadj ((couplingGraphG_adj_iff_bool θ ω hij).mpr hv))
    simp [hf]

/-- Off-diagonal entry evaluation of `zeroDiagSignedAdjMatrix (couplingGraphH θ ω)`. -/
theorem zeroDiagSignedAdjMatrix_couplingGraphH_of_ne (θ : CorrelatedBernoulliParams)
    (ω : CouplingCoord θ → Bool) {i j : Fin θ.n} (hij : i ≠ j) :
    let e := unorderedCouplingEdge θ i j (fun h ↦ hij (Fin.ext h))
      (lt_of_lt_of_le i.isLt (le_max_right _ _)) (lt_of_lt_of_le j.isLt (le_max_right _ _))
    zeroDiagSignedAdjMatrix (couplingGraphH θ ω) i j = boolSign (couplingHBool θ e ω) := by
  classical
  intro e
  rw [zeroDiagSignedAdjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
  by_cases hadj : (couplingGraphH θ ω).Adj i j
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)]
    have ht : couplingHBool θ e ω = true := (couplingGraphH_adj_iff_bool θ ω hij).mp hadj
    simp [ht]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h)]
    have hf : couplingHBool θ e ω = false := by
      cases hv : couplingHBool θ e ω
      · rfl
      · exact False.elim (hadj ((couplingGraphH_adj_iff_bool θ ω hij).mpr hv))
    simp [hf]

end CouplingCoords

/-! ### 2. Edge Product Expectations and Strict Expectation Gap -/

section ExpectationGap

private lemma integral_finset_sum_finite {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Ω → ℝ) :
    ∫ ω, (∑ x ∈ s, f x ω) ∂μ = ∑ x ∈ s, ∫ ω, f x ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_signed_indicator_eq (θ : CorrelatedBernoulliParams)
    {f : (CouplingCoord θ → Bool) → ℝ} (hf : ∀ ω, f ω = 1 ∨ f ω = -1) :
    ∫ ω, f ω ∂correlatedBernoulliSampleMeasure θ =
      2 * (correlatedBernoulliSampleMeasure θ).real {ω | f ω = 1} - 1 := by
  let μ := correlatedBernoulliSampleMeasure θ
  let s : Set (CouplingCoord θ → Bool) := {ω | f ω = 1}
  have hf_eq : f = fun ω ↦ 2 * s.indicator 1 ω - 1 := by
    funext ω
    by_cases h : ω ∈ s
    · have h1 : f ω = 1 := h
      simp [h1, h]
      norm_num
    · have h1 : f ω = -1 := (hf ω).resolve_left h
      simp [h1, h]
  calc
    ∫ ω, f ω ∂μ
        = ∫ ω, (2 * s.indicator 1 ω - 1) ∂μ := by rw [hf_eq]
    _ = 2 * ∫ ω, s.indicator 1 ω ∂μ - ∫ _ω, (1 : ℝ) ∂μ := by
          rw [MeasureTheory.integral_sub Integrable.of_finite Integrable.of_finite,
            MeasureTheory.integral_const_mul]
    _ = 2 * μ.real s - 1 := by
          rw [MeasureTheory.integral_indicator_one MeasurableSet.of_discrete,
            MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma integral_coreProd_ge (θ : CorrelatedBernoulliParams)
    {q ε : ℝ}
    (hρ : ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 + ε ≤ θ.ρ i j)
    {p : Fin θ.m × Fin θ.m} (hp : p ∈ setSI θ) :
    (1 - 2 * q) ^ 2 + ε ≤
      ∫ ω, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p ∂correlatedBernoulliSampleMeasure θ := by
  let μ := correlatedBernoulliSampleMeasure θ
  have hpSI := mem_setSI_iff.mp hp
  rcases hpSI with ⟨hp1K, hp2K, hpne⟩
  have hmne : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ hpne (Fin.ext h)
  let e := unorderedCouplingEdge θ p.1 p.2 hmne
    (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
  have heK : (e.1.2 : ℕ) < θ.K := by
    rw [unorderedCouplingEdge_snd_val]
    exact max_lt hp1K hp2K
  let iK : Fin θ.K := ⟨e.1.1, lt_trans e.2 heK⟩
  let jK : Fin θ.K := ⟨e.1.2, heK⟩
  have hval : ∀ ω : CouplingCoord θ → Bool,
      coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p =
        boolSign (adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK)
          (Fin.castLE θ.K_le_m jK)) *
        boolSign (adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK)
          (Fin.castLE θ.K_le_n jK)) := by
    intro ω
    rw [coreProd_of_lt _ _ hp1K hp2K,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω hpne,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω
        (fun h ↦ hpne (Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) h)))]
    have he_eq : unorderedCouplingEdge θ p.1 p.2 hmne
        (lt_of_lt_of_le (lt_of_lt_of_le hp1K θ.K_le_n) (le_max_right _ _))
        (lt_of_lt_of_le (lt_of_lt_of_le hp2K θ.K_le_n) (le_max_right _ _)) = e :=
      unorderedCouplingEdge_congr θ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩)
    rw [he_eq]
    have hK_ne_m : Fin.castLE θ.K_le_m iK ≠ Fin.castLE θ.K_le_m jK :=
      fun h ↦ e.2.ne (congrArg (Fin.val : Fin θ.m → ℕ) h)
    have hK_ne_n : Fin.castLE θ.K_le_n iK ≠ Fin.castLE θ.K_le_n jK :=
      fun h ↦ e.2.ne (congrArg (Fin.val : Fin θ.n → ℕ) h)
    have he_m : unorderedCouplingEdge θ (Fin.castLE θ.K_le_m iK : ℕ)
        (Fin.castLE θ.K_le_m jK : ℕ) (fun h ↦ hK_ne_m (Fin.ext h))
        (lt_of_lt_of_le (Fin.castLE θ.K_le_m iK).isLt (le_max_left _ _))
        (lt_of_lt_of_le (Fin.castLE θ.K_le_m jK).isLt (le_max_left _ _)) = e := by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [unorderedCouplingEdge_fst_val, iK, jK, min_eq_left e.2.le]
      · simp [unorderedCouplingEdge_snd_val, iK, jK, max_eq_right e.2.le]
    have he_n : unorderedCouplingEdge θ (Fin.castLE θ.K_le_n iK : ℕ)
        (Fin.castLE θ.K_le_n jK : ℕ) (fun h ↦ hK_ne_n (Fin.ext h))
        (lt_of_lt_of_le (Fin.castLE θ.K_le_n iK).isLt (le_max_right _ _))
        (lt_of_lt_of_le (Fin.castLE θ.K_le_n jK).isLt (le_max_right _ _)) = e := by
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [unorderedCouplingEdge_fst_val, iK, jK, min_eq_left e.2.le]
      · simp [unorderedCouplingEdge_snd_val, iK, jK, max_eq_right e.2.le]
    have hg_adj : adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK)
        (Fin.castLE θ.K_le_m jK) = ω (e, 0) := by
      have hiff : adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK)
          (Fin.castLE θ.K_le_m jK) = true ↔ ω (e, 0) = true := by
        rw [adjBool_eq_true_iff, couplingGraphG_adj_iff_bool θ ω hK_ne_m, he_m]
      cases h1 : adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK)
          (Fin.castLE θ.K_le_m jK) <;> cases h2 : ω (e, 0) <;> simp_all
    have hh_adj : adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK)
        (Fin.castLE θ.K_le_n jK) = couplingHBool θ e ω := by
      have hiff : adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK)
          (Fin.castLE θ.K_le_n jK) = true ↔ couplingHBool θ e ω = true := by
        rw [adjBool_eq_true_iff, couplingGraphH_adj_iff_bool θ ω hK_ne_n, he_n]
      cases h1 : adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK)
          (Fin.castLE θ.K_le_n jK) <;> cases h2 : couplingHBool θ e ω <;> simp_all
    rw [hg_adj, hh_adj]
  have h11 : ∀ ω, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
      (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p = 1 ∨
      coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p = -1 := fun ω ↦ by
    rw [hval ω]
    exact boolSign_mul_boolSign_cases _ _
  rw [integral_signed_indicator_eq θ h11]
  let E11 : Set (CouplingCoord θ → Bool) := {ω |
    adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK) (Fin.castLE θ.K_le_m jK) = true ∧
    adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK) (Fin.castLE θ.K_le_n jK) = true}
  let E00 : Set (CouplingCoord θ → Bool) := {ω |
    adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK) (Fin.castLE θ.K_le_m jK) = false ∧
    adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK) (Fin.castLE θ.K_le_n jK) = false}
  have hset_eq : {ω : CouplingCoord θ → Bool |
      coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p = 1} = E11 ∪ E00 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E11, E00, hval ω,
      boolSign_mul_boolSign_eq_one_iff]
    cases adjBool (couplingGraphG θ ω) (Fin.castLE θ.K_le_m iK) (Fin.castLE θ.K_le_m jK) <;>
      cases adjBool (couplingGraphH θ ω) (Fin.castLE θ.K_le_n iK) (Fin.castLE θ.K_le_n jK) <;>
      simp
  have hdisj : Disjoint E11 E00 := by
    rw [Set.disjoint_left]
    intro ω h1 h0
    have ha : true = false := h1.1.symm.trans h0.1
    cases ha
  have hlaw := (isCorrelatedBernoulliGraphs_coupling θ).2.2.2.2.1 iK jK
  have h11_prob := hlaw true true e.2
  have h00_prob := hlaw false false e.2
  change μ.real E11 = correlatedEdgeCellProb (θ.p e.1.1 e.1.2) (θ.ρ e.1.1 e.1.2) true true
    at h11_prob
  change μ.real E00 = correlatedEdgeCellProb (θ.p e.1.1 e.1.2) (θ.ρ e.1.1 e.1.2) false false
    at h00_prob
  rw [hset_eq, measureReal_union hdisj MeasurableSet.of_discrete, h11_prob, h00_prob]
  set pVal := θ.p e.1.1 e.1.2
  set ρVal := θ.ρ e.1.1 e.1.2
  have hsum_one := correlatedEdgeCellProb_sum_eq_one pVal ρVal
  have hsgn_eq : 2 * (correlatedEdgeCellProb pVal ρVal true true +
      correlatedEdgeCellProb pVal ρVal false false) - 1 =
      (1 - 2 * pVal) ^ 2 + 4 * ρVal * pVal * (1 - pVal) := by
    have hcell := correlatedEdgeCellProb_signed_expectation pVal ρVal
    linarith
  rw [hsgn_eq]
  have hρ_le : ρVal ≤ 1 := (θ.ρ_mem_Icc e.1.1 e.1.2 e.2 heK).2
  have hρ_lb : (1 - 2 * q) ^ 2 + ε ≤ ρVal := hρ e.1.1 e.1.2 e.2 heK
  have hsq : 0 ≤ (1 - 2 * pVal) ^ 2 := sq_nonneg _
  have hid : (1 - 2 * pVal) ^ 2 * ρVal + 4 * ρVal * pVal * (1 - pVal) = ρVal := by ring
  nlinarith

private lemma permProd_edges_disjoint_or_noncore (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    {p : Fin θ.m × Fin θ.m}
    (hp : p ∈ setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)) :
    let hpPQ := (mem_setSPQ_iff.mp (Finset.mem_sdiff.mp hp).1).1
    let hm1 : (p.1 : ℕ) ≠ (p.2 : ℕ) :=
      fun h ↦ (mem_setSPQ_iff.mp (Finset.mem_sdiff.mp hp).1).2.1 (Fin.ext h)
    let hm2 : (permMap P hpPQ.1 : ℕ) ≠ (permMap Q hpPQ.2 : ℕ) :=
      fun h ↦ (mem_setSPQ_iff.mp (Finset.mem_sdiff.mp hp).1).2.2 (Fin.ext h)
    let e₁ := unorderedCouplingEdge θ p.1 p.2 hm1
      (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
    let e₂ := unorderedCouplingEdge θ (permMap P hpPQ.1) (permMap Q hpPQ.2) hm2
      (lt_of_lt_of_le (permMap P hpPQ.1).isLt (le_max_right _ _))
      (lt_of_lt_of_le (permMap Q hpPQ.2).isLt (le_max_right _ _))
    e₁ ≠ e₂ ∨ θ.K ≤ (e₂.1.2 : ℕ) := by
  intro hpPQ hm1 hm2 e₁ e₂
  by_cases hnot : θ.K ≤ (e₂.1.2 : ℕ)
  · exact Or.inr hnot
  · refine Or.inl fun heq ↦ ?_
    have he2K : (e₂.1.2 : ℕ) < θ.K := Nat.lt_of_not_le hnot
    have he1K : (e₁.1.2 : ℕ) < θ.K := by
      have h := congrArg (fun e : CouplingEdge θ ↦ (e.1.2 : ℕ)) heq
      omega
    have hmax1 : max (p.1 : ℕ) (p.2 : ℕ) < θ.K := by
      rwa [← unorderedCouplingEdge_snd_val θ p.1 p.2 hm1 _ _]
    have hp1K : (p.1 : ℕ) < θ.K := lt_of_le_of_lt (le_max_left _ _) hmax1
    have hp2K : (p.2 : ℕ) < θ.K := lt_of_le_of_lt (le_max_right _ _) hmax1
    have hpSI : p ∈ setSI θ := mem_setSI_iff.mpr ⟨hp1K, hp2K, fun h ↦ hm1 (congrArg Fin.val h)⟩
    have hcases := (unorderedCouplingEdge_eq_iff θ hm1 _ _ hm2 _ _).mp heq
    have hnotU := (Finset.mem_sdiff.mp hp).2
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnotU (Finset.mem_union_left _
        (mem_setSSame_iff.mpr ⟨hpSI, hpPQ, h1.symm, h2.symm⟩))
    · exact hnotU (Finset.mem_union_right _
        (mem_setSSwap_iff.mpr ⟨hpSI, hpPQ, h2.symm, h1.symm⟩))

private lemma integral_permProd_le (θ : CorrelatedBernoulliParams)
    {q : ℝ} (hqhalf : q < 1 / 2)
    (hp_bnd : ∀ i j, i < j → j < max θ.m θ.n → θ.p i j ∈ Set.Icc q (1 - q))
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    {p : Fin θ.m × Fin θ.m}
    (hp : p ∈ setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)) :
    ∫ ω, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
      (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p
      ∂correlatedBernoulliSampleMeasure θ ≤ (1 - 2 * q) ^ 2 := by
  classical
  let μ := correlatedBernoulliSampleMeasure θ
  have hspq := mem_setSPQ_iff.mp (Finset.mem_sdiff.mp hp).1
  rcases hspq with ⟨hpPQ, hne1, hne2⟩
  have hm1 : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ hne1 (Fin.ext h)
  have hm2 : (permMap P hpPQ.1 : ℕ) ≠ (permMap Q hpPQ.2 : ℕ) := fun h ↦ hne2 (Fin.ext h)
  let e₁ := unorderedCouplingEdge θ p.1 p.2 hm1
    (lt_of_lt_of_le p.1.isLt (le_max_left _ _)) (lt_of_lt_of_le p.2.isLt (le_max_left _ _))
  let e₂ := unorderedCouplingEdge θ (permMap P hpPQ.1) (permMap Q hpPQ.2) hm2
    (lt_of_lt_of_le (permMap P hpPQ.1).isLt (le_max_right _ _))
    (lt_of_lt_of_le (permMap Q hpPQ.2).isLt (le_max_right _ _))
  let idx₀ : CouplingCoord θ := (e₁, 0)
  have hdisj := permProd_edges_disjoint_or_noncore θ hp
  have hB_indep : ∀ (ω₁ ω₂ : CouplingCoord θ → Bool),
      (∀ c, c ≠ idx₀ → ω₁ c = ω₂ c) →
      couplingHBool θ e₂ ω₁ = couplingHBool θ e₂ ω₂ := by
    intro ω₁ ω₂ hagree
    dsimp only [couplingHBool]
    rcases hdisj with he | heK
    · have h0 : ((e₂, (0 : Fin 3)) : CouplingCoord θ) ≠ idx₀ := fun h ↦
        he (congrArg Prod.fst h).symm
      have h1 : ((e₂, (1 : Fin 3)) : CouplingCoord θ) ≠ idx₀ := fun h ↦ by
        have h' : (1 : Fin 3) = 0 := congrArg Prod.snd h
        exact absurd h' (by decide)
      have h2 : ((e₂, (2 : Fin 3)) : CouplingCoord θ) ≠ idx₀ := fun h ↦ by
        have h' : (2 : Fin 3) = 0 := congrArg Prod.snd h
        exact absurd h' (by decide)
      rw [hagree _ h0, hagree _ h1, hagree _ h2]
    · have hnot : ¬((e₂.1.2 : ℕ) < θ.K) := Nat.not_lt_of_ge heK
      have h1 : ((e₂, (1 : Fin 3)) : CouplingCoord θ) ≠ idx₀ := fun h ↦ by
        have h' : (1 : Fin 3) = 0 := congrArg Prod.snd h
        exact absurd h' (by decide)
      simp only [hnot, ↓reduceIte, hagree _ h1]
  have hprod_eq : ∀ ω : CouplingCoord θ → Bool,
      permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p =
        boolSign (ω idx₀) * boolSign (couplingHBool θ e₂ ω) := by
    intro ω
    rw [permProd_of_mem _ _ hpPQ.1 hpPQ.2,
      zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω hne1,
      zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω hne2]
  simp_rw [hprod_eq]
  let ν : CouplingCoord θ → Measure Bool := fun idx ↦
    bernoulliMeasure true false ⟨couplingBernoulliParam θ idx, couplingBernoulliParam_mem_Icc θ idx⟩
  have hν_prob : ∀ idx, IsProbabilityMeasure (ν idx) := fun _ ↦ inferInstance
  let eEquiv : (CouplingCoord θ → Bool) ≃ᵐ Bool × ({j : CouplingCoord θ // j ≠ idx₀} → Bool) :=
    { toEquiv := Equiv.piSplitAt idx₀ (fun _ ↦ Bool)
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hmp : MeasurePreserving eEquiv μ ((ν idx₀).prod (Measure.pi fun j ↦ ν j.1)) :=
    TauCeti.measurePreserving_piSplitAt ν idx₀
  let f₁ : Bool → ℝ := fun b ↦ boolSign b
  let f₂ : ({j : CouplingCoord θ // j ≠ idx₀} → Bool) → ℝ := fun y ↦
    boolSign (couplingHBool θ e₂ (eEquiv.symm (true, y)))
  have hcomp_eq : ∀ ω : CouplingCoord θ → Bool,
      boolSign (ω idx₀) * boolSign (couplingHBool θ e₂ ω) =
        f₁ (eEquiv ω).1 * f₂ (eEquiv ω).2 := by
    intro ω
    have hidx : (eEquiv ω).1 = ω idx₀ := by
      simp [eEquiv, Equiv.piSplitAt_apply]
    have hB_z : couplingHBool θ e₂ ω = couplingHBool θ e₂ (eEquiv.symm (true, (eEquiv ω).2)) := by
      refine hB_indep _ _ fun c hc ↦ ?_
      simp [eEquiv, Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_apply, hc]
    rw [hidx, hB_z]
  have hint_prod : ∫ ω, boolSign (ω idx₀) * boolSign (couplingHBool θ e₂ ω) ∂μ =
      (∫ b : Bool, f₁ b ∂ν idx₀) *
        ∫ y, f₂ y ∂(Measure.pi fun j : {j // j ≠ idx₀} ↦ ν j.1) := by
    have hfun : (fun ω ↦ boolSign (ω idx₀) * boolSign (couplingHBool θ e₂ ω)) =
        fun ω ↦ f₁ (eEquiv ω).1 * f₂ (eEquiv ω).2 := funext hcomp_eq
    rw [hfun, hmp.integral_comp' (fun z ↦ f₁ z.1 * f₂ z.2)]
    exact MeasureTheory.integral_prod_mul f₁ f₂
  have hf1_eq : ∫ b : Bool, f₁ b ∂ν idx₀ = 2 * θ.p e₁.1.1 e₁.1.2 - 1 := by
    have hconst1 : (∫ b : Bool, f₁ b ∂ν idx₀) = ∫ ω, boolSign (ω idx₀) ∂μ := by
      have hmul := MeasureTheory.integral_prod_mul f₁
        (fun _ : {j : CouplingCoord θ // j ≠ idx₀} → Bool ↦ (1 : ℝ))
        (μ := ν idx₀) (ν := Measure.pi fun j : {j // j ≠ idx₀} ↦ ν j.1)
      simp only [mul_one, MeasureTheory.integral_const, smul_eq_mul, probReal_univ] at hmul
      rw [← hmp.integral_comp' (fun z ↦ f₁ z.1)] at hmul
      rw [← hmul]
      rfl
    rw [hconst1, integral_signed_indicator_eq θ (fun ω ↦ by cases ω idx₀ <;> simp [boolSign])]
    have hset : {ω : CouplingCoord θ → Bool | boolSign (ω idx₀) = 1} =
        {ω | (couplingGraphG θ ω).Adj p.1 p.2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hg := zeroDiagSignedAdjMatrix_couplingGraphG_of_ne θ ω hne1
      rw [zeroDiagSignedAdjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h)] at hg
      change boolSign (ω idx₀) = 1 ↔ (couplingGraphG θ ω).Adj p.1 p.2
      rw [← hg]
      by_cases hadj : (couplingGraphG θ ω).Adj p.1 p.2 <;> simp [hadj]; norm_num
    have hG_law : μ.real {ω | (couplingGraphG θ ω).Adj p.1 p.2} = θ.p e₁.1.1 e₁.1.2 := by
      rcases lt_trichotomy (p.1 : ℕ) (p.2 : ℕ) with hlt | heq | hgt
      · have h := (isCorrelatedBernoulliGraphs_coupling θ).2.2.1 p.1 p.2 hlt
        have hf1 : (e₁.1.1 : ℕ) = (p.1 : ℕ) := by
          rw [unorderedCouplingEdge_fst_val]; exact min_eq_left hlt.le
        have hf2 : (e₁.1.2 : ℕ) = (p.2 : ℕ) := by
          rw [unorderedCouplingEdge_snd_val]; exact max_eq_right hlt.le
        simpa [hf1, hf2] using h
      · exact False.elim (hm1 heq)
      · have h := (isCorrelatedBernoulliGraphs_coupling θ).2.2.1 p.2 p.1 hgt
        have hcomm : {ω : CouplingCoord θ → Bool | (couplingGraphG θ ω).Adj p.1 p.2} =
            {ω | (couplingGraphG θ ω).Adj p.2 p.1} := by
          ext ω; simp [SimpleGraph.adj_comm]
        have hf1 : (e₁.1.1 : ℕ) = (p.2 : ℕ) := by
          rw [unorderedCouplingEdge_fst_val]; exact min_eq_right hgt.le
        have hf2 : (e₁.1.2 : ℕ) = (p.1 : ℕ) := by
          rw [unorderedCouplingEdge_snd_val]; exact max_eq_left hgt.le
        simpa [hcomm, hf1, hf2] using h
    rw [hset, hG_law]
  have hf2_eq : (∫ y, f₂ y ∂(Measure.pi fun j : {j // j ≠ idx₀} ↦ ν j.1)) =
      2 * θ.p e₂.1.1 e₂.1.2 - 1 := by
    have hconst : (∫ y, f₂ y ∂(Measure.pi fun j : {j // j ≠ idx₀} ↦ ν j.1)) =
        ∫ ω, boolSign (couplingHBool θ e₂ ω) ∂μ := by
      have hmul := MeasureTheory.integral_prod_mul (fun _ : Bool ↦ (1 : ℝ)) f₂
        (μ := ν idx₀) (ν := Measure.pi fun j : {j // j ≠ idx₀} ↦ ν j.1)
      simp only [one_mul, MeasureTheory.integral_const, smul_eq_mul, probReal_univ] at hmul
      rw [← hmp.integral_comp' (fun z ↦ f₂ z.2)] at hmul
      rw [← hmul]
      congr 1
      funext ω
      simp only [f₂]
      congr 1
      symm
      refine hB_indep _ _ fun c hc ↦ ?_
      simp [eEquiv, Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_apply, hc]
    rw [hconst, integral_signed_indicator_eq θ
      (fun ω ↦ by cases couplingHBool θ e₂ ω <;> simp [boolSign])]
    have hset : {ω : CouplingCoord θ → Bool | boolSign (couplingHBool θ e₂ ω) = 1} =
        {ω | (couplingGraphH θ ω).Adj (permMap P hpPQ.1) (permMap Q hpPQ.2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hh := zeroDiagSignedAdjMatrix_couplingGraphH_of_ne θ ω hne2
      rw [zeroDiagSignedAdjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hne2 h)] at hh
      change boolSign (couplingHBool θ e₂ ω) = 1 ↔
        (couplingGraphH θ ω).Adj (permMap P hpPQ.1) (permMap Q hpPQ.2)
      rw [← hh]
      by_cases hadj : (couplingGraphH θ ω).Adj (permMap P hpPQ.1) (permMap Q hpPQ.2) <;>
        simp [hadj]; norm_num
    have hH_law : μ.real {ω | (couplingGraphH θ ω).Adj (permMap P hpPQ.1) (permMap Q hpPQ.2)} =
        θ.p e₂.1.1 e₂.1.2 := by
      rcases lt_trichotomy (permMap P hpPQ.1 : ℕ) (permMap Q hpPQ.2 : ℕ) with hlt | heq | hgt
      · have h := (isCorrelatedBernoulliGraphs_coupling θ).2.2.2.1
          (permMap P hpPQ.1) (permMap Q hpPQ.2) hlt
        have hf1 : (e₂.1.1 : ℕ) = (permMap P hpPQ.1 : ℕ) := by
          rw [unorderedCouplingEdge_fst_val]; exact min_eq_left hlt.le
        have hf2 : (e₂.1.2 : ℕ) = (permMap Q hpPQ.2 : ℕ) := by
          rw [unorderedCouplingEdge_snd_val]; exact max_eq_right hlt.le
        simpa [hf1, hf2] using h
      · exact False.elim (hm2 heq)
      · have h := (isCorrelatedBernoulliGraphs_coupling θ).2.2.2.1
          (permMap Q hpPQ.2) (permMap P hpPQ.1) hgt
        have hcomm :
            {ω : CouplingCoord θ → Bool |
              (couplingGraphH θ ω).Adj (permMap P hpPQ.1) (permMap Q hpPQ.2)} =
            {ω | (couplingGraphH θ ω).Adj (permMap Q hpPQ.2) (permMap P hpPQ.1)} := by
          ext ω; simp [SimpleGraph.adj_comm]
        have hf1 : (e₂.1.1 : ℕ) = (permMap Q hpPQ.2 : ℕ) := by
          rw [unorderedCouplingEdge_fst_val]; exact min_eq_right hgt.le
        have hf2 : (e₂.1.2 : ℕ) = (permMap P hpPQ.1 : ℕ) := by
          rw [unorderedCouplingEdge_snd_val]; exact max_eq_left hgt.le
        simpa [hcomm, hf1, hf2] using h
    rw [hset, hH_law]
  rw [hint_prod, hf1_eq, hf2_eq]
  have hp1 := hp_bnd e₁.1.1 e₁.1.2 e₁.2 e₁.1.2.isLt
  have hp2 := hp_bnd e₂.1.1 e₂.1.2 e₂.2 e₂.1.2.isLt
  have habs1 : |2 * θ.p e₁.1.1 e₁.1.2 - 1| ≤ 1 - 2 * q :=
    abs_le.mpr ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
  have habs2 : |2 * θ.p e₂.1.1 e₂.1.2 - 1| ≤ 1 - 2 * q :=
    abs_le.mpr ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
  calc
    (2 * θ.p e₁.1.1 e₁.1.2 - 1) * (2 * θ.p e₂.1.1 e₂.1.2 - 1)
      ≤ |2 * θ.p e₁.1.1 e₁.1.2 - 1| * |2 * θ.p e₂.1.1 e₂.1.2 - 1| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ (1 - 2 * q) * (1 - 2 * q) :=
        mul_le_mul habs1 habs2 (abs_nonneg _) (by linarith)
    _ = (1 - 2 * q) ^ 2 := by ring

/-- Equation `(eqn:fifteen)`: for `8 ≤ θ.K`, `18 < ε * θ.K`, and `(P, Q) ≠ (I₀, I₀)`, the
expected discrepancy `𝔼[Y_{PQ}]` strictly exceeds `ε β / 2`. -/
theorem integral_discrepancyRV_gt (θ : CorrelatedBernoulliParams)
    {q ε : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) (hε_pos : 0 < ε)
    (hp_bnd : ∀ i j, i < j → j < max θ.m θ.n → θ.p i j ∈ Set.Icc q (1 - q))
    (hρ : ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 + ε ≤ θ.ρ i j)
    (hK : 8 ≤ θ.K) (hεK : 18 < ε * (θ.K : ℝ))
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (hne : (P, Q) ≠ (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K)) :
    ε * betaBound θ P Q / 2 <
      ∫ ω, discrepancyRV θ P Q ω ∂correlatedBernoulliSampleMeasure θ := by
  let μ := correlatedBernoulliSampleMeasure θ
  let U := setSSame P Q ∪ setSSwap P Q
  have hdecomp : (fun ω ↦ discrepancyRV θ P Q ω) = fun ω ↦
      (∑ p ∈ setSI θ \ U, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p) -
      (∑ p ∈ setSPQ P Q \ U, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p) :=
    funext fun ω ↦ discrepancyRV_eq_diff_sdiff θ hP hQ ω
  have hint_eq : ∫ ω, discrepancyRV θ P Q ω ∂μ =
      (∑ p ∈ setSI θ \ U, ∫ ω, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p ∂μ) -
      (∑ p ∈ setSPQ P Q \ U, ∫ ω, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p ∂μ) := by
    rw [hdecomp, MeasureTheory.integral_sub Integrable.of_finite Integrable.of_finite,
      integral_finset_sum_finite, integral_finset_sum_finite]
  have hsumI : ((setSI θ \ U).card : ℝ) * ((1 - 2 * q) ^ 2 + ε) ≤
      ∑ p ∈ setSI θ \ U, ∫ ω, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p ∂μ := by
    calc
      ((setSI θ \ U).card : ℝ) * ((1 - 2 * q) ^ 2 + ε)
          = ∑ _p ∈ setSI θ \ U, ((1 - 2 * q) ^ 2 + ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ setSI θ \ U, ∫ ω, coreProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
            (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) p ∂μ :=
          Finset.sum_le_sum fun p hp ↦ integral_coreProd_ge θ hρ (Finset.mem_sdiff.mp hp).1
  have hsumPQ : ∑ p ∈ setSPQ P Q \ U, ∫ ω, permProd θ
      (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
      (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p ∂μ ≤
      ((setSPQ P Q \ U).card : ℝ) * (1 - 2 * q) ^ 2 := by
    calc
      ∑ p ∈ setSPQ P Q \ U, ∫ ω, permProd θ (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
          (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q p ∂μ
          ≤ ∑ _p ∈ setSPQ P Q \ U, (1 - 2 * q) ^ 2 :=
            Finset.sum_le_sum fun p hp ↦ integral_permProd_le θ hqhalf hp_bnd hp
      _ = ((setSPQ P Q \ U).card : ℝ) * (1 - 2 * q) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hSI_lb := (card_setSI_sdiff_bounds θ hP (Q := Q)).1
  have hSPQ_ub := (card_setSPQ_sdiff_bounds θ hP hQ).2
  have hq_sq_pos : 0 ≤ (1 - 2 * q) ^ 2 := sq_nonneg _
  have hq_sq_lt : (1 - 2 * q) ^ 2 < 1 := by nlinarith
  have hdiff_bg := gammaBound_sub_betaBound θ P Q
  have hexpect : ε * betaBound θ P Q -
      3 * (1 - 2 * q) ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) ≤
      ∫ ω, discrepancyRV θ P Q ω ∂μ := by
    rw [hint_eq]
    have h1 : betaBound θ P Q * ((1 - 2 * q) ^ 2 + ε) ≤
        ((setSI θ \ U).card : ℝ) * ((1 - 2 * q) ^ 2 + ε) :=
      mul_le_mul_of_nonneg_right hSI_lb (by positivity)
    have h2 : ((setSPQ P Q \ U).card : ℝ) * (1 - 2 * q) ^ 2 ≤
        gammaBound θ P Q * (1 - 2 * q) ^ 2 :=
      mul_le_mul_of_nonneg_right hSPQ_ub hq_sq_pos
    have hid : betaBound θ P Q * ((1 - 2 * q) ^ 2 + ε) - gammaBound θ P Q * (1 - 2 * q) ^ 2 =
        ε * betaBound θ P Q - 3 * (1 - 2 * q) ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) := by
      have hgb : gammaBound θ P Q =
          betaBound θ P Q + 3 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) := by linarith
      rw [hgb]
      ring
    linarith
  have hε_le : ε ≤ 1 := by
    have hρ01 := (θ.ρ_mem_Icc 0 1 Nat.zero_lt_one (by omega)).2
    have hlb01 := hρ 0 1 Nat.zero_lt_one (by omega)
    linarith
  have ht_lt : (coreFixedCount θ P Q : ℝ) < (θ.K : ℝ) := by
    exact_mod_cast coreFixedCount_lt_K θ hP hQ hne
  have hKt_pos : 0 < (θ.K : ℝ) - (coreFixedCount θ P Q : ℝ) := by linarith
  have h3_le : 3 * (1 - 2 * q) ^ 2 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) ≤
      3 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) := by
    have hmul : 3 * (1 - 2 * q) ^ 2 ≤ 3 := by linarith
    exact mul_le_mul_of_nonneg_right hmul hKt_pos.le
  have hbeta_ten := betaBound_ge_half_mul θ hP hQ
  have hgap : 0 < ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * (ε * ((θ.K : ℝ) - 6) / 4 - 3) := by
    have hεK6 : 12 < ε * ((θ.K : ℝ) - 6) := by linarith
    exact mul_pos hKt_pos (by linarith)
  have hcomb : ε * betaBound θ P Q / 2 +
      ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * (ε * ((θ.K : ℝ) - 6) / 4 - 3) ≤
      ∫ ω, discrepancyRV θ P Q ω ∂μ := by
    have hhalf_pos : 0 ≤ ε / 2 := div_nonneg hε_pos.le zero_le_two
    have hmul := mul_le_mul_of_nonneg_left hbeta_ten hhalf_pos
    have hid : (ε / 2) * ((1 / 2 : ℝ) * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) *
        ((θ.K : ℝ) - 6)) - 3 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) =
        ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * (ε * ((θ.K : ℝ) - 6) / 4 - 3) := by ring
    linarith
  linarith

end ExpectationGap

end Papers.arxiv_2306_04016
