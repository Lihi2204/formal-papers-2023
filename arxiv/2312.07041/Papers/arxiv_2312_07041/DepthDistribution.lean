module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041 (v1), https://arxiv.org/abs/2312.07041v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_07041.Assumptions
public import Papers.arxiv_2312_07041.ZeroInflatedGains

import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Next-Iteration Depth Distribution and Closed-Form Depth Probabilities

This module formalizes the next-iteration depth recurrence `d*_{i+1}`, the measurable interval
partition for the newly sampled dual gain `g_new`, and the discrete depth probability distribution
`p_d` from Section 4.2 of Mexi, Shamsi, Besançon, and Le Bodic (`arXiv:2312.07041v1`), together
with closed-form cumulative distribution function specializations for the admissible zero-inflated
gain families from Section 5 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_07041.nextMinDepth`: next-iteration minimum known depth
  `min dStar (svbSymDepth G gNew)` in `ℕ`.
- `Papers.arxiv_2312_07041.setOf_nextMinDepth_eq_one_of_eq_one`,
  `Papers.arxiv_2312_07041.setOf_nextMinDepth_eq_one`,
  `Papers.arxiv_2312_07041.setOf_nextMinDepth_eq_of_lt`,
  `Papers.arxiv_2312_07041.setOf_nextMinDepth_eq_self`,
  `Papers.arxiv_2312_07041.measurable_nextMinDepth`: exact interval partition of `ℝ` by
  next-iteration depth and measurability of `nextMinDepth G dStar`.
- `Papers.arxiv_2312_07041.depthProbLaw`, `Papers.arxiv_2312_07041.depthProbRV`,
  `Papers.arxiv_2312_07041.depthProbRV_eq_depthProbLaw_of_hasLaw`,
  `Papers.arxiv_2312_07041.sum_depthProbRV_eq_one`,
  `Papers.arxiv_2312_07041.sum_depthProbLaw_eq_one`: depth probabilities `p_d` for a gain
  distribution `μ` or random variable `gNew`, law invariance, and partition of unity
  `∑ d ∈ Finset.Icc 1 dStar, p_d = 1`.
- `Papers.arxiv_2312_07041.depthProbLaw_one_eq_one_sub_cdf`,
  `Papers.arxiv_2312_07041.depthProbLaw_eq_cdf_sub_cdf`,
  `Papers.arxiv_2312_07041.depthProbLaw_self_eq_cdf`: closed-form cumulative distribution
  formulas for `p_d` when `μ` has no atoms on `(0, ∞)`.
- `Papers.arxiv_2312_07041.depthProbLaw_zeroInflatedGainLaw_one`,
  `Papers.arxiv_2312_07041.depthProbLaw_zeroInflatedGainLaw_eq`,
  `Papers.arxiv_2312_07041.depthProbLaw_zeroInflatedGainLaw_self`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedExpLaw_one`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedExpLaw_eq`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedExpLaw_self`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedParetoLaw_one`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedParetoLaw_eq`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedParetoLaw_self`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedLogNormalLaw_one`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedLogNormalLaw_eq`,
  `Papers.arxiv_2312_07041.depthProbLaw_mixedLogNormalLaw_self`: specializations to general
  zero-inflated gain laws and to the mixed exponential, mixed Pareto, and mixed log-normal
  candidate families.

## Source correspondence

Corresponds to `arXiv:2312.07041v1` (`dynamiclookahead.tex`):
- Section 4.2: next-iteration depth `d*_{i+1}`, interval partition on
  `g_new`, and depth probabilities `p_d` summing to `1` over `{1, ..., d*_i}` (`nextMinDepth`,
  `setOf_nextMinDepth_eq_*`, `depthProbLaw`, `depthProbRV`, `sum_depthProbRV_eq_one`,
  `sum_depthProbLaw_eq_one`).
- Section 5: closed-form depth probabilities under zero-inflated
  dual gain distributions (`depthProbLaw_zeroInflatedGainLaw_*`, `depthProbLaw_mixedExpLaw_*`,
  `depthProbLaw_mixedParetoLaw_*`, `depthProbLaw_mixedLogNormalLaw_*`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-! ### Next-Iteration Depth, Measurable Interval Partition, and Depth Probabilities -/

section NextDepth

/-- Minimum known depth after revealing one additional candidate with geometric mean dual gain
`gNew`, starting from current minimum known depth `dStar`. -/
def nextMinDepth (G : ℝ) (dStar : ℕ) (gNew : ℝ) : ℕ :=
  (min (dStar : ℕ∞) (svbSymDepth G gNew)).toNat

/-- Definitional unfolding of `nextMinDepth`. -/
theorem nextMinDepth_def (G : ℝ) (dStar : ℕ) (gNew : ℝ) :
    nextMinDepth G dStar gNew = (min (dStar : ℕ∞) (svbSymDepth G gNew)).toNat := by
  rfl

/-- Coercing `nextMinDepth G dStar gNew` to `ℕ∞` recovers `min (dStar : ℕ∞) (svbSymDepth G gNew)`
unconditionally. -/
theorem coe_nextMinDepth_eq (G : ℝ) (dStar : ℕ) (gNew : ℝ) :
    ((nextMinDepth G dStar gNew : ℕ) : ℕ∞) = min (dStar : ℕ∞) (svbSymDepth G gNew) := by
  rw [nextMinDepth_def]
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top dStar)
    (min_le_left (dStar : ℕ∞) _))

/-- When `0 < G` and `1 ≤ dStar`, `nextMinDepth G dStar gNew` is at least `1`. -/
theorem one_le_nextMinDepth {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (gNew : ℝ) :
    1 ≤ nextMinDepth G dStar gNew := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_one, coe_nextMinDepth_eq]
  exact le_min (Nat.one_le_cast.mpr hd) (one_le_svbSymDepth hG gNew)

/-- `nextMinDepth G dStar gNew` never exceeds `dStar`. -/
theorem nextMinDepth_le (G : ℝ) (dStar : ℕ) (gNew : ℝ) :
    nextMinDepth G dStar gNew ≤ dStar := by
  rw [← Nat.cast_le (α := ℕ∞), coe_nextMinDepth_eq]
  exact min_le_left (dStar : ℕ∞) _

/-- When `0 < G` and `1 ≤ dStar`, `nextMinDepth G dStar gNew` lies in `Finset.Icc 1 dStar`. -/
theorem nextMinDepth_mem_Icc {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (gNew : ℝ) :
    nextMinDepth G dStar gNew ∈ Finset.Icc 1 dStar :=
  Finset.mem_Icc.mpr ⟨one_le_nextMinDepth hG hd gNew, nextMinDepth_le G dStar gNew⟩

/-- Threshold equivalence for `nextMinDepth`: when `0 < G`, `1 ≤ k`, and `k < dStar`,
`nextMinDepth G dStar y ≤ k` holds if and only if `G / k ≤ y`. -/
theorem nextMinDepth_le_iff_of_lt {G : ℝ} (hG : 0 < G) {dStar k : ℕ} (hk : 1 ≤ k)
    (hkd : k < dStar) (y : ℝ) :
    nextMinDepth G dStar y ≤ k ↔ G / (k : ℝ) ≤ y := by
  rw [← Nat.cast_le (α := ℕ∞), coe_nextMinDepth_eq, min_le_iff, svbSymDepth_le_nat_iff hG hk y]
  have hnot : ¬ ((dStar : ℕ∞) ≤ (k : ℕ∞)) := by
    rw [Nat.cast_le]
    omega
  simp [hnot]

/-- When `dStar = 1` and `0 < G`, `nextMinDepth G 1 y = 1` on all of `ℝ`. -/
theorem setOf_nextMinDepth_eq_one_of_eq_one {G : ℝ} (hG : 0 < G) :
    {y : ℝ | nextMinDepth G 1 y = 1} = Set.univ := by
  ext y
  have hmem := nextMinDepth_mem_Icc hG le_rfl y
  simp only [Finset.mem_Icc] at hmem
  simp [show nextMinDepth G 1 y = 1 by omega]

/-- For `0 < G` and `2 ≤ dStar`, `nextMinDepth G dStar y = 1` iff `y ∈ Set.Ici G`. -/
theorem setOf_nextMinDepth_eq_one {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    {y : ℝ | nextMinDepth G dStar y = 1} = Set.Ici G := by
  ext y
  have h1 : 1 ≤ nextMinDepth G dStar y := one_le_nextMinDepth hG (by omega) y
  have hle : nextMinDepth G dStar y ≤ 1 ↔ G ≤ y := by
    simpa using nextMinDepth_le_iff_of_lt hG le_rfl (by omega : 1 < dStar) y
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · intro h
    exact hle.mp h.le
  · intro hy
    have := hle.mpr hy
    omega

/-- For `0 < G`, `2 ≤ d`, and `d < dStar`, `nextMinDepth G dStar y = d` iff
`y ∈ Set.Ico (G / d) (G / (d - 1))`. -/
theorem setOf_nextMinDepth_eq_of_lt {G : ℝ} (hG : 0 < G) {d dStar : ℕ} (hd2 : 2 ≤ d)
    (hdd : d < dStar) :
    {y : ℝ | nextMinDepth G dStar y = d} =
      Set.Ico (G / (d : ℝ)) (G / ((d - 1 : ℕ) : ℝ)) := by
  ext y
  have hle_d : nextMinDepth G dStar y ≤ d ↔ G / (d : ℝ) ≤ y :=
    nextMinDepth_le_iff_of_lt hG (by omega) hdd y
  have hle_prev : nextMinDepth G dStar y ≤ d - 1 ↔ G / ((d - 1 : ℕ) : ℝ) ≤ y :=
    nextMinDepth_le_iff_of_lt hG (by omega) (by omega) y
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · intro h
    refine ⟨hle_d.mp h.le, ?_⟩
    by_contra hge
    push Not at hge
    have hprev := hle_prev.mpr hge
    omega
  · rintro ⟨hlo, hhi⟩
    have h1 := hle_d.mpr hlo
    have h2 : ¬ (nextMinDepth G dStar y ≤ d - 1) := mt hle_prev.mp (not_le.mpr hhi)
    omega

/-- For `0 < G` and `2 ≤ dStar`, `nextMinDepth G dStar y = dStar` iff
`y ∈ Set.Iio (G / (dStar - 1))`. -/
theorem setOf_nextMinDepth_eq_self {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    {y : ℝ | nextMinDepth G dStar y = dStar} = Set.Iio (G / ((dStar - 1 : ℕ) : ℝ)) := by
  ext y
  have hle : nextMinDepth G dStar y ≤ dStar := nextMinDepth_le G dStar y
  have hle_prev : nextMinDepth G dStar y ≤ dStar - 1 ↔ G / ((dStar - 1 : ℕ) : ℝ) ≤ y :=
    nextMinDepth_le_iff_of_lt hG (by omega) (by omega) y
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hprev := hle_prev.mpr hge
    omega
  · intro hy
    have hnot : ¬ (nextMinDepth G dStar y ≤ dStar - 1) := mt hle_prev.mp (not_le.mpr hy)
    omega

/-- `nextMinDepth G dStar : ℝ → ℕ` is measurable for every `G : ℝ` and `dStar : ℕ`. -/
theorem measurable_nextMinDepth (G : ℝ) (dStar : ℕ) : Measurable (nextMinDepth G dStar) := by
  by_cases hG : G ≤ 0
  · have hconst : nextMinDepth G dStar = fun _ ↦ 0 := by
      ext y
      rw [nextMinDepth_def, svbSymDepth_of_nonpos hG]
      simp
    rw [hconst]
    exact measurable_const
  · push Not at hG
    rcases Nat.lt_trichotomy dStar 1 with hd0 | rfl | hd2
    · obtain rfl : dStar = 0 := by omega
      have hconst : nextMinDepth G 0 = fun _ ↦ 0 := by
        ext y
        rw [nextMinDepth_def]
        simp
      rw [hconst]
      exact measurable_const
    · have hconst : nextMinDepth G 1 = fun _ ↦ 1 := by
        ext y
        have hmem := nextMinDepth_mem_Icc hG le_rfl y
        simp only [Finset.mem_Icc] at hmem
        omega
      rw [hconst]
      exact measurable_const
    · refine measurable_to_countable' fun d ↦ ?_
      change MeasurableSet {y : ℝ | nextMinDepth G dStar y = d}
      rcases lt_or_ge d 1 with hd0 | hd1
      · have hempty : {y : ℝ | nextMinDepth G dStar y = d} = ∅ := by
          ext y
          have hmem : 1 ≤ nextMinDepth G dStar y := one_le_nextMinDepth hG (by omega) y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          omega
        rw [hempty]
        exact MeasurableSet.empty
      · rcases eq_or_lt_of_le hd1 with rfl | hd2'
        · rw [setOf_nextMinDepth_eq_one hG hd2]
          exact measurableSet_Ici
        · rcases lt_trichotomy d dStar with hdd | rfl | hdd
          · rw [setOf_nextMinDepth_eq_of_lt hG hd2' hdd]
            exact measurableSet_Ico
          · rw [setOf_nextMinDepth_eq_self hG hd2]
            exact measurableSet_Iio
          · have hempty : {y : ℝ | nextMinDepth G dStar y = d} = ∅ := by
              ext y
              have hle := nextMinDepth_le G dStar y
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              omega
            rw [hempty]
            exact MeasurableSet.empty

/-- Probability `p_d = μ {y | nextMinDepth G dStar y = d}` assigned by distribution `μ` to
attaining depth `d` at the next strong-branching iteration. -/
def depthProbLaw (μ : Measure ℝ) (G : ℝ) (dStar d : ℕ) : ℝ :=
  μ.real {y : ℝ | nextMinDepth G dStar y = d}

/-- Definitional unfolding of `depthProbLaw`. -/
theorem depthProbLaw_def (μ : Measure ℝ) (G : ℝ) (dStar d : ℕ) :
    depthProbLaw μ G dStar d = μ.real {y : ℝ | nextMinDepth G dStar y = d} := by
  rfl

/-- `depthProbLaw` is always nonnegative. -/
theorem depthProbLaw_nonneg (μ : Measure ℝ) (G : ℝ) (dStar d : ℕ) :
    0 ≤ depthProbLaw μ G dStar d := by
  rw [depthProbLaw_def]
  exact measureReal_nonneg

/-- Probability `p_d = P {ω | nextMinDepth G dStar (gNew ω) = d}` for a random variable `gNew`
under ambient measure `P`. -/
def depthProbRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (gNew : Ω → ℝ)
    (G : ℝ) (dStar d : ℕ) : ℝ :=
  P.real {ω : Ω | nextMinDepth G dStar (gNew ω) = d}

/-- Definitional unfolding of `depthProbRV`. -/
theorem depthProbRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (gNew : Ω → ℝ)
    (G : ℝ) (dStar d : ℕ) :
    depthProbRV P gNew G dStar d = P.real {ω : Ω | nextMinDepth G dStar (gNew ω) = d} := by
  rfl

/-- `depthProbRV` is always nonnegative. -/
theorem depthProbRV_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (gNew : Ω → ℝ)
    (G : ℝ) (dStar d : ℕ) :
    0 ≤ depthProbRV P gNew G dStar d := by
  rw [depthProbRV_def]
  exact measureReal_nonneg

/-- On the identity random variable `id : ℝ → ℝ`, `depthProbRV` reduces to `depthProbLaw`. -/
@[simp, grind =]
theorem depthProbRV_id (μ : Measure ℝ) (G : ℝ) (dStar d : ℕ) :
    depthProbRV μ id G dStar d = depthProbLaw μ G dStar d := by
  rfl

/-- Whenever `gNew` has law `μ` under `P`, `depthProbRV P gNew G dStar d` equals
`depthProbLaw μ G dStar d`. -/
theorem depthProbRV_eq_depthProbLaw_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gNew : Ω → ℝ} {μ : Measure ℝ} (h : HasLaw gNew μ P) (G : ℝ) (dStar d : ℕ) :
    depthProbRV P gNew G dStar d = depthProbLaw μ G dStar d := by
  have hs : MeasurableSet {y : ℝ | nextMinDepth G dStar y = d} :=
    (measurable_nextMinDepth G dStar) (MeasurableSet.singleton d)
  rw [depthProbLaw_def, ← h.map_eq, map_measureReal_apply_of_aemeasurable h.aemeasurable hs,
    depthProbRV_def]
  rfl

/-- Partition of unity for `depthProbRV`: for `0 < G` and `1 ≤ dStar`, the probabilities `p_d`
over `d ∈ {1, ..., dStar}` sum to `1`. -/
theorem sum_depthProbRV_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {gNew : Ω → ℝ} (hg : AEMeasurable gNew P) {G : ℝ} (hG : 0 < G)
    {dStar : ℕ} (hd : 1 ≤ dStar) :
    ∑ d ∈ Finset.Icc 1 dStar, depthProbRV P gNew G dStar d = 1 := by
  let g' : Ω → ℝ := hg.mk gNew
  have hge : gNew =ᵐ[P] g' := hg.ae_eq_mk
  have hg' : Measurable g' := hg.measurable_mk
  have hmeas : ∀ d : ℕ, MeasurableSet {ω : Ω | nextMinDepth G dStar (g' ω) = d} := fun d ↦
    ((measurable_nextMinDepth G dStar).comp hg') (MeasurableSet.singleton d)
  have hcongr : ∀ d : ℕ, depthProbRV P gNew G dStar d =
      P.real {ω : Ω | nextMinDepth G dStar (g' ω) = d} := fun d ↦ by
    rw [depthProbRV_def]
    refine measureReal_congr ?_
    filter_upwards [hge] with ω hω
    simp [hω]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 dStar : Set ℕ)
      (fun d ↦ {ω : Ω | nextMinDepth G dStar (g' ω) = d}) := by
    intro d₁ _ d₂ _ hne
    refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
    exact hω₁.symm.trans hω₂
  have hunion : (⋃ d ∈ Finset.Icc 1 dStar, {ω : Ω | nextMinDepth G dStar (g' ω) = d}) =
      Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨nextMinDepth G dStar (g' ω), nextMinDepth_mem_Icc hG hd (g' ω), rfl⟩
  calc
    ∑ d ∈ Finset.Icc 1 dStar, depthProbRV P gNew G dStar d
        = ∑ d ∈ Finset.Icc 1 dStar, P.real {ω : Ω | nextMinDepth G dStar (g' ω) = d} :=
      Finset.sum_congr rfl fun d _ ↦ hcongr d
    _ = P.real (⋃ d ∈ Finset.Icc 1 dStar, {ω : Ω | nextMinDepth G dStar (g' ω) = d}) :=
      (measureReal_biUnion_finset hdisj (fun d _ ↦ hmeas d)).symm
    _ = P.real Set.univ := by rw [hunion]
    _ = 1 := probReal_univ

/-- Partition of unity for `depthProbLaw`: for any probability measure `μ` on `ℝ`, `0 < G`, and
`1 ≤ dStar`, `∑ d ∈ Finset.Icc 1 dStar, depthProbLaw μ G dStar d = 1`. -/
theorem sum_depthProbLaw_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {G : ℝ} (hG : 0 < G)
    {dStar : ℕ} (hd : 1 ≤ dStar) :
    ∑ d ∈ Finset.Icc 1 dStar, depthProbLaw μ G dStar d = 1 :=
  sum_depthProbRV_eq_one μ measurable_id.aemeasurable hG hd

/-- Closed-form CDF formula for `depthProbLaw μ G dStar 1` when `0 < G`, `2 ≤ dStar`, and `μ`
has no atoms on `(0, ∞)`. -/
theorem depthProbLaw_one_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_atom : ∀ x : ℝ, 0 < x → μ {x} = 0) {G : ℝ} (hG : 0 < G) {dStar : ℕ}
    (hd : 2 ≤ dStar) :
    depthProbLaw μ G dStar 1 = 1 - cdf μ G := by
  rw [depthProbLaw_def, setOf_nextMinDepth_eq_one hG hd]
  exact measureReal_Ici_eq_one_sub_cdf_of_singleton_zero μ (hpos_atom G hG)

/-- Closed-form CDF formula for `depthProbLaw μ G dStar d` when `0 < G`, `2 ≤ d < dStar`, and
`μ` has no atoms on `(0, ∞)`. -/
theorem depthProbLaw_eq_cdf_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_atom : ∀ x : ℝ, 0 < x → μ {x} = 0) {G : ℝ} (hG : 0 < G) {d dStar : ℕ}
    (hd2 : 2 ≤ d) (hdd : d < dStar) :
    depthProbLaw μ G dStar d =
      cdf μ (G / ((d - 1 : ℕ) : ℝ)) - cdf μ (G / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hle : G / (d : ℝ) ≤ G / ((d - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hG.le hd1_pos (Nat.cast_le.mpr (by omega))
  rw [depthProbLaw_def, setOf_nextMinDepth_eq_of_lt hG hd2 hdd]
  exact measureReal_Ico_eq_cdf_sub_cdf_of_singleton_zero μ hle
    (hpos_atom _ (div_pos hG hd_pos)) (hpos_atom _ (div_pos hG hd1_pos))

/-- Closed-form CDF formula for `depthProbLaw μ G dStar dStar` when `0 < G`, `2 ≤ dStar`, and
`μ` has no atoms on `(0, ∞)`. -/
theorem depthProbLaw_self_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_atom : ∀ x : ℝ, 0 < x → μ {x} = 0) {G : ℝ} (hG : 0 < G) {dStar : ℕ}
    (hd : 2 ≤ dStar) :
    depthProbLaw μ G dStar dStar = cdf μ (G / ((dStar - 1 : ℕ) : ℝ)) := by
  have hd1_pos : (0 : ℝ) < (dStar - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [depthProbLaw_def, setOf_nextMinDepth_eq_self hG hd]
  exact measureReal_Iio_eq_cdf_of_singleton_zero μ (hpos_atom _ (div_pos hG hd1_pos))

/-- Specialization of `depthProbLaw_one_eq_one_sub_cdf` to a zero-inflated dual gain law
`zeroInflatedGainLaw ν p₀` for an atomless probability measure `ν`. -/
theorem depthProbLaw_zeroInflatedGainLaw_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p₀ : unitInterval) {G : ℝ} (hG : 0 < G) {dStar : ℕ}
    (hd : 2 ≤ dStar) :
    depthProbLaw (zeroInflatedGainLaw ν p₀) G dStar 1 =
      (1 - (p₀ : ℝ)) * (1 - cdf ν G) := by
  have h := depthProbLaw_one_eq_one_sub_cdf (zeroInflatedGainLaw ν p₀)
    (fun _ hx ↦ zeroInflatedGainLaw_singleton_of_ne_zero ν p₀ hx.ne') hG hd
  rw [h, cdf_zeroInflatedGainLaw_of_nonneg ν p₀ hG.le]
  ring

/-- Specialization of `depthProbLaw_eq_cdf_sub_cdf` to a zero-inflated dual gain law
`zeroInflatedGainLaw ν p₀` for an atomless probability measure `ν`. -/
theorem depthProbLaw_zeroInflatedGainLaw_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p₀ : unitInterval) {G : ℝ} (hG : 0 < G) {d dStar : ℕ}
    (hd2 : 2 ≤ d) (hdd : d < dStar) :
    depthProbLaw (zeroInflatedGainLaw ν p₀) G dStar d =
      (1 - (p₀ : ℝ)) * (cdf ν (G / ((d - 1 : ℕ) : ℝ)) - cdf ν (G / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h := depthProbLaw_eq_cdf_sub_cdf (zeroInflatedGainLaw ν p₀)
    (fun _ hx ↦ zeroInflatedGainLaw_singleton_of_ne_zero ν p₀ hx.ne') hG hd2 hdd
  rw [h, cdf_zeroInflatedGainLaw_of_nonneg ν p₀ (div_pos hG hd1_pos).le,
    cdf_zeroInflatedGainLaw_of_nonneg ν p₀ (div_pos hG hd_pos).le]
  ring

/-- Specialization of `depthProbLaw_self_eq_cdf` to a zero-inflated dual gain law
`zeroInflatedGainLaw ν p₀` for an atomless probability measure `ν`. -/
theorem depthProbLaw_zeroInflatedGainLaw_self (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p₀ : unitInterval) {G : ℝ} (hG : 0 < G) {dStar : ℕ}
    (hd : 2 ≤ dStar) :
    depthProbLaw (zeroInflatedGainLaw ν p₀) G dStar dStar =
      (p₀ : ℝ) + (1 - (p₀ : ℝ)) * cdf ν (G / ((dStar - 1 : ℕ) : ℝ)) := by
  have hd1_pos : (0 : ℝ) < (dStar - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h := depthProbLaw_self_eq_cdf (zeroInflatedGainLaw ν p₀)
    (fun _ hx ↦ zeroInflatedGainLaw_singleton_of_ne_zero ν p₀ hx.ne') hG hd
  rw [h, cdf_zeroInflatedGainLaw_of_nonneg ν p₀ (div_pos hG hd1_pos).le]

/-- Closed-form depth-`1` probability under `mixedExpLaw r p₀` (`0 < r`). -/
theorem depthProbLaw_mixedExpLaw_one {r : ℝ} (hr : 0 < r) (p₀ : unitInterval) {G : ℝ}
    (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    depthProbLaw (mixedExpLaw r p₀) G dStar 1 =
      (1 - (p₀ : ℝ)) * Real.exp (-(r * G)) := by
  have _ : IsProbabilityMeasure (mixedExpLaw r p₀) := isProbabilityMeasure_mixedExpLaw hr p₀
  rw [depthProbLaw_one_eq_one_sub_cdf (mixedExpLaw r p₀)
    (fun _ hx ↦ mixedExpLaw_singleton_of_ne_zero r p₀ hx.ne') hG hd,
    cdf_mixedExpLaw_of_nonneg hr p₀ hG.le]
  ring

/-- Closed-form intermediate-depth probability under `mixedExpLaw r p₀` (`0 < r`). -/
theorem depthProbLaw_mixedExpLaw_eq {r : ℝ} (hr : 0 < r) (p₀ : unitInterval) {G : ℝ}
    (hG : 0 < G) {d dStar : ℕ} (hd2 : 2 ≤ d) (hdd : d < dStar) :
    depthProbLaw (mixedExpLaw r p₀) G dStar d =
      (1 - (p₀ : ℝ)) *
        (Real.exp (-(r * (G / (d : ℝ)))) - Real.exp (-(r * (G / ((d - 1 : ℕ) : ℝ))))) := by
  have _ : IsProbabilityMeasure (mixedExpLaw r p₀) := isProbabilityMeasure_mixedExpLaw hr p₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [depthProbLaw_eq_cdf_sub_cdf (mixedExpLaw r p₀)
    (fun _ hx ↦ mixedExpLaw_singleton_of_ne_zero r p₀ hx.ne') hG hd2 hdd,
    cdf_mixedExpLaw_of_nonneg hr p₀ (div_pos hG hd1_pos).le,
    cdf_mixedExpLaw_of_nonneg hr p₀ (div_pos hG hd_pos).le]
  ring

/-- Closed-form maximal-depth probability under `mixedExpLaw r p₀` (`0 < r`). -/
theorem depthProbLaw_mixedExpLaw_self {r : ℝ} (hr : 0 < r) (p₀ : unitInterval) {G : ℝ}
    (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    depthProbLaw (mixedExpLaw r p₀) G dStar dStar =
      (p₀ : ℝ) +
        (1 - (p₀ : ℝ)) * (1 - Real.exp (-(r * (G / ((dStar - 1 : ℕ) : ℝ))))) := by
  have _ : IsProbabilityMeasure (mixedExpLaw r p₀) := isProbabilityMeasure_mixedExpLaw hr p₀
  have hd1_pos : (0 : ℝ) < (dStar - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [depthProbLaw_self_eq_cdf (mixedExpLaw r p₀)
    (fun _ hx ↦ mixedExpLaw_singleton_of_ne_zero r p₀ hx.ne') hG hd,
    cdf_mixedExpLaw_of_nonneg hr p₀ (div_pos hG hd1_pos).le]

private lemma nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (paretoMeasure t r) := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  infer_instance

/-- Closed-form depth-`1` probability under `mixedParetoLaw t r p₀` (`0 < t`, `0 < r`). -/
theorem depthProbLaw_mixedParetoLaw_one {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p₀ : unitInterval) {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    depthProbLaw (mixedParetoLaw t r p₀) G dStar 1 =
      (1 - (p₀ : ℝ)) * (1 - cdf (paretoMeasure t r) G) := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  have _ : NullSingletonClass (paretoMeasure t r) := nullSingletonClass_paretoMeasure t r
  rw [mixedParetoLaw_def]
  exact depthProbLaw_zeroInflatedGainLaw_one (paretoMeasure t r) p₀ hG hd

/-- Closed-form intermediate-depth probability under `mixedParetoLaw t r p₀` (`0 < t`,
`0 < r`). -/
theorem depthProbLaw_mixedParetoLaw_eq {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p₀ : unitInterval) {G : ℝ} (hG : 0 < G) {d dStar : ℕ} (hd2 : 2 ≤ d)
    (hdd : d < dStar) :
    depthProbLaw (mixedParetoLaw t r p₀) G dStar d =
      (1 - (p₀ : ℝ)) *
        (cdf (paretoMeasure t r) (G / ((d - 1 : ℕ) : ℝ)) -
          cdf (paretoMeasure t r) (G / (d : ℝ))) := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  have _ : NullSingletonClass (paretoMeasure t r) := nullSingletonClass_paretoMeasure t r
  rw [mixedParetoLaw_def]
  exact depthProbLaw_zeroInflatedGainLaw_eq (paretoMeasure t r) p₀ hG hd2 hdd

/-- Closed-form maximal-depth probability under `mixedParetoLaw t r p₀` (`0 < t`, `0 < r`). -/
theorem depthProbLaw_mixedParetoLaw_self {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p₀ : unitInterval) {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    depthProbLaw (mixedParetoLaw t r p₀) G dStar dStar =
      (p₀ : ℝ) +
        (1 - (p₀ : ℝ)) * cdf (paretoMeasure t r) (G / ((dStar - 1 : ℕ) : ℝ)) := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  have _ : NullSingletonClass (paretoMeasure t r) := nullSingletonClass_paretoMeasure t r
  rw [mixedParetoLaw_def]
  exact depthProbLaw_zeroInflatedGainLaw_self (paretoMeasure t r) p₀ hG hd

/-- Closed-form depth-`1` probability under `mixedLogNormalLaw m v p₀` (`v ≠ 0`). -/
theorem depthProbLaw_mixedLogNormalLaw_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (p₀ : unitInterval)
    {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    depthProbLaw (mixedLogNormalLaw m v p₀) G dStar 1 =
      (1 - (p₀ : ℝ)) *
        ((1 - TauCeti.Real.erf ((Real.log G - m) / √(2 * (v : ℝ)))) / 2) := by
  have _ : IsProbabilityMeasure (mixedLogNormalLaw m v p₀) :=
    isProbabilityMeasure_mixedLogNormalLaw m v p₀
  rw [depthProbLaw_one_eq_one_sub_cdf (mixedLogNormalLaw m v p₀)
    (fun _ hx ↦ mixedLogNormalLaw_singleton_of_ne_zero m hv p₀ hx.ne') hG hd,
    cdf_mixedLogNormalLaw_of_pos m hv p₀ hG]
  ring

/-- Closed-form intermediate-depth probability under `mixedLogNormalLaw m v p₀` (`v ≠ 0`). -/
theorem depthProbLaw_mixedLogNormalLaw_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (p₀ : unitInterval)
    {G : ℝ} (hG : 0 < G) {d dStar : ℕ} (hd2 : 2 ≤ d) (hdd : d < dStar) :
    depthProbLaw (mixedLogNormalLaw m v p₀) G dStar d =
      (1 - (p₀ : ℝ)) *
        ((TauCeti.Real.erf ((Real.log (G / ((d - 1 : ℕ) : ℝ)) - m) / √(2 * (v : ℝ))) -
          TauCeti.Real.erf ((Real.log (G / (d : ℝ)) - m) / √(2 * (v : ℝ)))) / 2) := by
  have _ : IsProbabilityMeasure (mixedLogNormalLaw m v p₀) :=
    isProbabilityMeasure_mixedLogNormalLaw m v p₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [depthProbLaw_eq_cdf_sub_cdf (mixedLogNormalLaw m v p₀)
    (fun _ hx ↦ mixedLogNormalLaw_singleton_of_ne_zero m hv p₀ hx.ne') hG hd2 hdd,
    cdf_mixedLogNormalLaw_of_pos m hv p₀ (div_pos hG hd1_pos),
    cdf_mixedLogNormalLaw_of_pos m hv p₀ (div_pos hG hd_pos)]
  ring

/-- Closed-form maximal-depth probability under `mixedLogNormalLaw m v p₀` (`v ≠ 0`). -/
theorem depthProbLaw_mixedLogNormalLaw_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (p₀ : unitInterval)
    {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 2 ≤ dStar) :
    depthProbLaw (mixedLogNormalLaw m v p₀) G dStar dStar =
      (p₀ : ℝ) + (1 - (p₀ : ℝ)) *
        ((1 + TauCeti.Real.erf
          ((Real.log (G / ((dStar - 1 : ℕ) : ℝ)) - m) / √(2 * (v : ℝ)))) / 2) := by
  have _ : IsProbabilityMeasure (mixedLogNormalLaw m v p₀) :=
    isProbabilityMeasure_mixedLogNormalLaw m v p₀
  have hd1_pos : (0 : ℝ) < (dStar - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [depthProbLaw_self_eq_cdf (mixedLogNormalLaw m v p₀)
    (fun _ hx ↦ mixedLogNormalLaw_singleton_of_ne_zero m hv p₀ hx.ne') hG hd,
    cdf_mixedLogNormalLaw_of_pos m hv p₀ (div_pos hG hd1_pos)]

end NextDepth

end Papers.arxiv_2312_07041
