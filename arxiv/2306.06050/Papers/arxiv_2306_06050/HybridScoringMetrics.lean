module

/-
Source paper attribution (adapted work):
Authors: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Title: "Branching via Cutting Plane Selection: Improving Hybrid Branching",
arXiv:2306.06050 (v2), https://arxiv.org/abs/2306.06050v2.
Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in
Section 5). This Lean 4 file is an AI-generated formalization adapted from the source
preprint; the source authors do not endorse this adaptation (no endorsement).
-/

public import Papers.arxiv_2306_06050.Defs

/-!
# History-Augmented Hybrid Branching Scores and Shifted Geometric Mean Metrics

Formalization of the history-augmented hybrid branching rule (`gmi-10^{-x}`) and shifted geometric
mean benchmark evaluation metrics from Section 5 of Mark Turner, Timo Berthold, Mathieu Besançon,
and Thorsten Koch, *"Branching via Cutting Plane Selection: Improving Hybrid Branching"*
(`arXiv:2306.06050v2`):

1. **History-augmented hybrid branching (`HybridBranching`)**:
   - `gmiHybridWeight`, `augmentedHybridScore`, and `IsAugmentedHybridChoice`, modeling the
     additive GMI efficacy history augmentation `hybScore i + 10^{-x} * st.lastNormEff i` over a
     finite candidate set `cands`.
   - `augmentedHybridScore_eq_of_notMem_initialized`, `exists_isAugmentedHybridChoice`,
     `augmentedHybridScore_lt_iff_of_eq`, and `augmentedHybridScore_le_iff_of_eq`, establishing
     zero augmentation on uninitialized variables, existence of a maximizer on nonempty finite
     candidate sets, and exact tie-breaking by most-recent normalised GMI cut efficacy whenever
     `0 < w`.
   - `augmentedHybridScore_lt_of_margin` and `isAugmentedHybridChoice_iff_of_margin`, proving that
     under a normalized GMI history state (`st.IsNormalized`) and nonnegative weight `0 ≤ w`, any
     strict hybrid score margin `w < hybScore j - hybScore i` preserves both pairwise order and the
     unique selected candidate relative to unaugmented hybrid branching (`w = 0`).
   - `overweighting_reverses_hybrid_order` and
     `gmiHybridWeight_two_reverses_five_preserves_fin_two`, proving strict order reversal when the
     hybrid score margin lies strictly between two weights and instantiating the separation
     between `10^{-2}` and `10^{-5}` on `Fin 2`.

2. **Shifted geometric mean benchmark metrics (`ShiftedGeomMean`)**:
   - Standard benchmark shifts `nodeShift` (`100`), `solveTimeShift` (`10`), and `branchTimeShift`
     (`1`), together with `shiftedGeomMean` and `shiftedGeomMeanRatio`.
   - `shiftedGeomMean_add_shift_pos`, `shiftedGeomMean_eq_prod_rpow`,
     `shiftedGeomMeanRatio_lt_one_iff`, and `shiftedGeomMeanRatio_le_one_iff`.
   - `shiftedGeomMean_mono`, `shiftedGeomMean_const`, `shiftedGeomMean_strictMono`,
     `le_shiftedGeomMean_of_forall_le`, `shiftedGeomMean_le_of_forall_le`,
     `shiftedGeomMean_nonneg`, `shiftedGeomMean_pos_of_exists_pos`, and the shifted AM–GM
     inequality `shiftedGeomMean_le_arithMean`.

All declarations are proved in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2306_06050`.
-/

public section

open Set Optimization
open scoped Matrix

namespace Papers.arxiv_2306_06050

/-! ### 1. History-augmented hybrid branching rule (`gmi-10^{-x}`) -/

section HybridBranching

/-- Parametric GMI history weight `10 ^ (-x)` for the history-augmented hybrid branching family. -/
noncomputable def gmiHybridWeight (x : ℝ) : ℝ := (10 : ℝ) ^ (-x)

/-- Unfolding identity for `gmiHybridWeight`. -/
theorem gmiHybridWeight_def (x : ℝ) : gmiHybridWeight x = (10 : ℝ) ^ (-x) := by
  unfold gmiHybridWeight; rfl

/-- At exponent `0`, the GMI history weight equals `1`. -/
@[simp, grind =]
theorem gmiHybridWeight_zero : gmiHybridWeight 0 = 1 := by
  rw [gmiHybridWeight_def, neg_zero, Real.rpow_zero]

/-- Strict positivity `0 < gmiHybridWeight x` for every real exponent `x`. -/
theorem gmiHybridWeight_pos (x : ℝ) : 0 < gmiHybridWeight x := by
  rw [gmiHybridWeight_def]
  exact Real.rpow_pos_of_pos (by norm_num) (-x)

/-- Larger exponents `x₁ < x₂` produce strictly smaller GMI history weights. -/
theorem gmiHybridWeight_lt_gmiHybridWeight {x₁ x₂ : ℝ} (hlt : x₁ < x₂) :
    gmiHybridWeight x₂ < gmiHybridWeight x₁ := by
  rw [gmiHybridWeight_def, gmiHybridWeight_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hlt)

/-- Evaluation of the GMI history weight at exponent `2`: `gmiHybridWeight 2 = 1 / 100`. -/
theorem gmiHybridWeight_two : gmiHybridWeight 2 = 1 / 100 := by
  rw [gmiHybridWeight_def, Real.rpow_neg (by norm_num)]
  norm_num

/-- Evaluation of the GMI history weight at exponent `5`: `gmiHybridWeight 5 = 1 / 100000`. -/
theorem gmiHybridWeight_five : gmiHybridWeight 5 = 1 / 100000 := by
  rw [gmiHybridWeight_def, Real.rpow_neg (by norm_num)]
  norm_num

/-- History-augmented hybrid branching score `hybScore i + w * st.lastNormEff i`. -/
def augmentedHybridScore {n : Type*} (w : ℝ) (hybScore : n → ℝ) (st : GMIHistoryState n)
    (i : n) : ℝ :=
  hybScore i + w * st.lastNormEff i

/-- Unfolding identity for `augmentedHybridScore`. -/
theorem augmentedHybridScore_def {n : Type*} (w : ℝ) (hybScore : n → ℝ)
    (st : GMIHistoryState n) (i : n) :
    augmentedHybridScore w hybScore st i = hybScore i + w * st.lastNormEff i := by
  unfold augmentedHybridScore
  exact (rfl : hybScore i + w * st.lastNormEff i = hybScore i + w * st.lastNormEff i)

/-- Zero GMI history weight recovers the base hybrid score `hybScore i`. -/
@[simp, grind =]
theorem augmentedHybridScore_zero {n : Type*} (hybScore : n → ℝ) (st : GMIHistoryState n)
    (i : n) : augmentedHybridScore 0 hybScore st i = hybScore i := by
  rw [augmentedHybridScore_def 0 hybScore st i, zero_mul, add_zero]

/-- Under a normalized GMI history state `st`, any uninitialized variable `i ∉ st.initialized`
receives zero GMI augmentation, so `augmentedHybridScore w hybScore st i = hybScore i`. -/
theorem augmentedHybridScore_eq_of_notMem_initialized {n : Type*} (w : ℝ) (hybScore : n → ℝ)
    {st : GMIHistoryState n} (hst : st.IsNormalized) {i : n} (hi : i ∉ st.initialized) :
    augmentedHybridScore w hybScore st i = hybScore i := by
  rw [augmentedHybridScore_def, (GMIHistoryState.isNormalized_iff.mp hst).2 i hi, mul_zero,
    add_zero]

/-- Candidate `i` is an augmented hybrid branching choice over `cands` if `i ∈ cands` and `i`
maximizes `augmentedHybridScore w hybScore st` on `cands`. -/
def IsAugmentedHybridChoice {n : Type*} (cands : Finset n) (w : ℝ) (hybScore : n → ℝ)
    (st : GMIHistoryState n) (i : n) : Prop :=
  i ∈ cands ∧ ∀ j ∈ cands,
    augmentedHybridScore w hybScore st j ≤ augmentedHybridScore w hybScore st i

/-- Equality characterization of `IsAugmentedHybridChoice`. -/
theorem isAugmentedHybridChoice_def {n : Type*} (cands : Finset n) (w : ℝ) (hybScore : n → ℝ)
    (st : GMIHistoryState n) (i : n) :
    IsAugmentedHybridChoice cands w hybScore st i =
      (i ∈ cands ∧ ∀ j ∈ cands,
        augmentedHybridScore w hybScore st j ≤ augmentedHybridScore w hybScore st i) := by
  unfold IsAugmentedHybridChoice
  exact (rfl : (i ∈ cands ∧ ∀ j ∈ cands,
    augmentedHybridScore w hybScore st j ≤ augmentedHybridScore w hybScore st i) = _)

/-- Logical equivalence characterization of `IsAugmentedHybridChoice`. -/
@[simp, grind =]
theorem isAugmentedHybridChoice_iff {n : Type*} {cands : Finset n} {w : ℝ} {hybScore : n → ℝ}
    {st : GMIHistoryState n} {i : n} :
    IsAugmentedHybridChoice cands w hybScore st i ↔
      i ∈ cands ∧ ∀ j ∈ cands,
        augmentedHybridScore w hybScore st j ≤ augmentedHybridScore w hybScore st i := by
  unfold IsAugmentedHybridChoice; rfl

/-- Every nonempty finite candidate set admits an augmented hybrid branching maximizer. -/
theorem exists_isAugmentedHybridChoice {n : Type*} {cands : Finset n} (hne : cands.Nonempty)
    (w : ℝ) (hybScore : n → ℝ) (st : GMIHistoryState n) :
    ∃ i, IsAugmentedHybridChoice cands w hybScore st i := by
  simpa only [isAugmentedHybridChoice_iff] using
    Finset.exists_max_image cands (augmentedHybridScore w hybScore st) hne

/-- Strict tie-breaking: for `0 < w` and tied base hybrid scores `hybScore i = hybScore j`,
`augmentedHybridScore` strictly prefers `j` over `i` iff `st.lastNormEff i < st.lastNormEff j`. -/
theorem augmentedHybridScore_lt_iff_of_eq {n : Type*} {w : ℝ} (hw : 0 < w) {hybScore : n → ℝ}
    {st : GMIHistoryState n} {i j : n} (htie : hybScore i = hybScore j) :
    augmentedHybridScore w hybScore st i < augmentedHybridScore w hybScore st j ↔
      st.lastNormEff i < st.lastNormEff j := by
  rw [augmentedHybridScore_def, augmentedHybridScore_def, htie, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ hw]

/-- Weak tie-breaking: for `0 < w` and tied base hybrid scores `hybScore i = hybScore j`,
`augmentedHybridScore w hybScore st i ≤ augmentedHybridScore w hybScore st j` iff
`st.lastNormEff i ≤ st.lastNormEff j`. -/
theorem augmentedHybridScore_le_iff_of_eq {n : Type*} {w : ℝ} (hw : 0 < w) {hybScore : n → ℝ}
    {st : GMIHistoryState n} {i j : n} (htie : hybScore i = hybScore j) :
    augmentedHybridScore w hybScore st i ≤ augmentedHybridScore w hybScore st j ↔
      st.lastNormEff i ≤ st.lastNormEff j := by
  rw [augmentedHybridScore_def, augmentedHybridScore_def, htie, add_le_add_iff_left,
    mul_le_mul_iff_right₀ hw]

/-- Strict margin preservation: under `st.IsNormalized` and `0 ≤ w`, any base hybrid score
advantage `w < hybScore j - hybScore i` is strictly preserved by `augmentedHybridScore`. -/
theorem augmentedHybridScore_lt_of_margin {n : Type*} {w : ℝ} (hw : 0 ≤ w) {hybScore : n → ℝ}
    {st : GMIHistoryState n} (hst : st.IsNormalized) {i j : n}
    (hmargin : w < hybScore j - hybScore i) :
    augmentedHybridScore w hybScore st i < augmentedHybridScore w hybScore st j := by
  rw [GMIHistoryState.isNormalized_iff] at hst
  have hi_le : w * st.lastNormEff i ≤ w := by
    simpa using mul_le_mul_of_nonneg_left (hst.1 i).2 hw
  have hj_nonneg : 0 ≤ w * st.lastNormEff j := mul_nonneg hw (hst.1 j).1
  rw [augmentedHybridScore_def, augmentedHybridScore_def]
  linarith

/-- Unique choice preservation under strict score margin: when `st.IsNormalized`, `0 ≤ w`, and
candidate `j ∈ cands` leads every distinct candidate `i ∈ cands` by more than `w`, `j` is the
unique maximizer on `cands` for both weight `w` and weight `0`. -/
theorem isAugmentedHybridChoice_iff_of_margin {n : Type*} {cands : Finset n} {w : ℝ}
    (hw : 0 ≤ w) {hybScore : n → ℝ} {st : GMIHistoryState n} (hst : st.IsNormalized) {j : n}
    (hj : j ∈ cands) (hmargin : ∀ i ∈ cands, i ≠ j → w < hybScore j - hybScore i) :
    (∀ i, IsAugmentedHybridChoice cands w hybScore st i ↔ i = j) ∧
      (∀ i, IsAugmentedHybridChoice cands 0 hybScore st i ↔ i = j) := by
  have huniq : ∀ {w' : ℝ}, 0 ≤ w' → (∀ i ∈ cands, i ≠ j → w' < hybScore j - hybScore i) →
      ∀ i, IsAugmentedHybridChoice cands w' hybScore st i ↔ i = j := by
    intro w' hw' hm i
    constructor
    · intro hi
      rw [isAugmentedHybridChoice_iff] at hi
      by_contra hij
      exact not_lt_of_ge (hi.2 j hj) (augmentedHybridScore_lt_of_margin hw' hst (hm i hi.1 hij))
    · rintro rfl
      rw [isAugmentedHybridChoice_iff]
      refine ⟨hj, fun k hk ↦ ?_⟩
      rcases eq_or_ne k i with rfl | hki
      · exact le_rfl
      · exact (augmentedHybridScore_lt_of_margin hw' hst (hm k hk hki)).le
  exact ⟨huniq hw hmargin, huniq le_rfl fun i hi hij ↦ lt_of_le_of_lt hw (hmargin i hi hij)⟩

/-- Over-weighting reversal: if `j` leads `i` in `hybScore` by a margin strictly between
`gmiHybridWeight x₂` and `gmiHybridWeight x₁`, while `i` has GMI history `1` and `j` has `0`, then
weight `gmiHybridWeight x₁` reverses the preference whereas `gmiHybridWeight x₂` preserves it. -/
theorem overweighting_reverses_hybrid_order {n : Type*} {x₁ x₂ : ℝ} {hybScore : n → ℝ}
    {st : GMIHistoryState n} {i j : n} (hlarge : hybScore j - hybScore i < gmiHybridWeight x₁)
    (hsmall : gmiHybridWeight x₂ < hybScore j - hybScore i) (hi : st.lastNormEff i = 1)
    (hj : st.lastNormEff j = 0) :
    augmentedHybridScore (gmiHybridWeight x₁) hybScore st j <
        augmentedHybridScore (gmiHybridWeight x₁) hybScore st i ∧
      augmentedHybridScore (gmiHybridWeight x₂) hybScore st i <
        augmentedHybridScore (gmiHybridWeight x₂) hybScore st j := by
  simp only [augmentedHybridScore_def, hi, hj, mul_one, mul_zero, add_zero]
  exact ⟨by linarith, by linarith⟩

/-- Concrete `Fin 2` separation between exponents `2` and `5`: for a normalized GMI history state
and base hybrid score margin `1 / 1000` favoring `1`, weight `gmiHybridWeight 2` reverses the
selected candidate to `0` whereas `gmiHybridWeight 5` uniquely selects `1`. -/
theorem gmiHybridWeight_two_reverses_five_preserves_fin_two :
    ∃ (hybScore : Fin 2 → ℝ) (st : GMIHistoryState (Fin 2)),
      st.IsNormalized ∧ hybScore 0 < hybScore 1 ∧
      IsAugmentedHybridChoice Finset.univ (gmiHybridWeight 2) hybScore st 0 ∧
      ¬ IsAugmentedHybridChoice Finset.univ (gmiHybridWeight 2) hybScore st 1 ∧
      IsAugmentedHybridChoice Finset.univ (gmiHybridWeight 5) hybScore st 1 ∧
      ¬ IsAugmentedHybridChoice Finset.univ (gmiHybridWeight 5) hybScore st 0 := by
  let hybScore : Fin 2 → ℝ := ![0, 1 / 1000]
  let st : GMIHistoryState (Fin 2) := ⟨![1, 0], {0}⟩
  have hst : st.IsNormalized := by
    rw [GMIHistoryState.isNormalized_iff]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp [st]
    · fin_cases i
      · exact (hi rfl).elim
      · rfl
  have hrev := overweighting_reverses_hybrid_order (x₁ := 2) (x₂ := 5) (hybScore := hybScore)
    (st := st) (i := 0) (j := 1) (by rw [gmiHybridWeight_two]; norm_num [hybScore])
    (by rw [gmiHybridWeight_five]; norm_num [hybScore]) rfl rfl
  refine ⟨hybScore, st, hst, by norm_num [hybScore], ?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.mem_univ 0, fun j _ ↦ ?_⟩
    fin_cases j <;> [exact le_rfl; exact hrev.1.le]
  · intro h1
    exact not_lt_of_ge (h1.2 0 (Finset.mem_univ 0)) hrev.1
  · refine ⟨Finset.mem_univ 1, fun j _ ↦ ?_⟩
    fin_cases j <;> [exact hrev.2.le; exact le_rfl]
  · intro h0
    exact not_lt_of_ge (h0.2 1 (Finset.mem_univ 1)) hrev.2

end HybridBranching

/-! ### 2. Shifted geometric mean and ratio metrics -/

section ShiftedGeomMean

/-- Standard node-count shift (`100` nodes) used in shifted geometric means. -/
def nodeShift : ℝ := 100

/-- Unfolding identity for `nodeShift`. -/
theorem nodeShift_def : nodeShift = 100 := by
  unfold nodeShift; rfl

/-- Standard total solve-time shift (`10` seconds) used in shifted geometric means. -/
def solveTimeShift : ℝ := 10

/-- Unfolding identity for `solveTimeShift`. -/
theorem solveTimeShift_def : solveTimeShift = 10 := by
  unfold solveTimeShift; rfl

/-- Standard branching-time shift (`1` second) used in shifted geometric means. -/
def branchTimeShift : ℝ := 1

/-- Unfolding identity for `branchTimeShift`. -/
theorem branchTimeShift_def : branchTimeShift = 1 := by
  unfold branchTimeShift; rfl

/-- Shifted geometric mean `exp ((∑ k, log (v k + s)) / card ι) - s` with shift `s`. -/
noncomputable def shiftedGeomMean {ι : Type*} [Fintype ι] (s : ℝ) (v : ι → ℝ) : ℝ :=
  Real.exp ((∑ k : ι, Real.log (v k + s)) / (Fintype.card ι : ℝ)) - s

/-- Unfolding identity for `shiftedGeomMean`. -/
theorem shiftedGeomMean_def {ι : Type*} [Fintype ι] (s : ℝ) (v : ι → ℝ) :
    shiftedGeomMean s v =
      Real.exp ((∑ k : ι, Real.log (v k + s)) / (Fintype.card ι : ℝ)) - s := by
  unfold shiftedGeomMean; rfl

/-- Ratio of shifted geometric means `shiftedGeomMean s v₁ / shiftedGeomMean s v₂`. -/
noncomputable def shiftedGeomMeanRatio {ι : Type*} [Fintype ι] (s : ℝ) (v₁ v₂ : ι → ℝ) : ℝ :=
  shiftedGeomMean s v₁ / shiftedGeomMean s v₂

/-- Unfolding identity for `shiftedGeomMeanRatio`. -/
theorem shiftedGeomMeanRatio_def {ι : Type*} [Fintype ι] (s : ℝ) (v₁ v₂ : ι → ℝ) :
    shiftedGeomMeanRatio s v₁ v₂ = shiftedGeomMean s v₁ / shiftedGeomMean s v₂ := by
  unfold shiftedGeomMeanRatio; rfl

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Product-power representation of `shiftedGeomMean` on a nonempty finite index type whenever
every shifted entry `v k + s` is strictly positive. -/
theorem shiftedGeomMean_eq_prod_rpow {s : ℝ} {v : ι → ℝ} (hv : ∀ k : ι, 0 < v k + s) :
    shiftedGeomMean s v = (∏ k : ι, (v k + s)) ^ (1 / (Fintype.card ι : ℝ)) - s := by
  have hN : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hN_real : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hprod : 0 < ∏ k : ι, (v k + s) := Finset.prod_pos fun k _ ↦ hv k
  have hLHS : (shiftedGeomMean s v + s) ^ Fintype.card ι = ∏ k : ι, (v k + s) := by
    rw [shiftedGeomMean_def, sub_add_cancel, ← Real.exp_nat_mul, mul_div_cancel₀ _ hN_real,
      Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hv k)
  have hRHS :
      ((∏ k : ι, (v k + s)) ^ (1 / (Fintype.card ι : ℝ))) ^ Fintype.card ι =
        ∏ k : ι, (v k + s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod.le, one_div_mul_cancel hN_real, Real.rpow_one]
  have hpow :
      shiftedGeomMean s v + s = (∏ k : ι, (v k + s)) ^ (1 / (Fintype.card ι : ℝ)) := by
    refine (pow_left_inj₀ ?_ ?_ hN).mp (hLHS.trans hRHS.symm)
    · rw [shiftedGeomMean_def, sub_add_cancel]
      exact (Real.exp_pos _).le
    · exact (Real.rpow_pos_of_pos hprod _).le
  exact eq_sub_of_add_eq hpow

/-- Adding the shift `s` to `shiftedGeomMean s v` yields a strictly positive value whenever every
shifted entry `v k + s` is strictly positive. -/
theorem shiftedGeomMean_add_shift_pos (s : ℝ) (v : ι → ℝ) (hv : ∀ k : ι, 0 < v k + s) :
    0 < shiftedGeomMean s v + s := by
  rw [shiftedGeomMean_eq_prod_rpow hv, sub_add_cancel]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hv k) _

/-- On a nonempty finite index type with `∀ k, 0 < v₁ k + s`, `∀ k, 0 < v₂ k + s`, and
`0 < shiftedGeomMean s v₂`, `shiftedGeomMeanRatio s v₁ v₂ < 1` holds iff
`shiftedGeomMean s v₁ < shiftedGeomMean s v₂`. -/
theorem shiftedGeomMeanRatio_lt_one_iff {s : ℝ} {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ k : ι, 0 < v₁ k + s) (hv₂ : ∀ k : ι, 0 < v₂ k + s)
    (hpos : 0 < shiftedGeomMean s v₂) :
    shiftedGeomMeanRatio s v₁ v₂ < 1 ↔ shiftedGeomMean s v₁ < shiftedGeomMean s v₂ := by
  rw [shiftedGeomMeanRatio_def, shiftedGeomMean_eq_prod_rpow hv₁,
    shiftedGeomMean_eq_prod_rpow hv₂]
  rw [shiftedGeomMean_eq_prod_rpow hv₂] at hpos
  exact div_lt_one hpos

/-- On a nonempty finite index type with `∀ k, 0 < v₁ k + s`, `∀ k, 0 < v₂ k + s`, and
`0 < shiftedGeomMean s v₂`, `shiftedGeomMeanRatio s v₁ v₂ ≤ 1` holds iff
`shiftedGeomMean s v₁ ≤ shiftedGeomMean s v₂`. -/
theorem shiftedGeomMeanRatio_le_one_iff {s : ℝ} {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ k : ι, 0 < v₁ k + s) (hv₂ : ∀ k : ι, 0 < v₂ k + s)
    (hpos : 0 < shiftedGeomMean s v₂) :
    shiftedGeomMeanRatio s v₁ v₂ ≤ 1 ↔ shiftedGeomMean s v₁ ≤ shiftedGeomMean s v₂ := by
  rw [shiftedGeomMeanRatio_def, shiftedGeomMean_eq_prod_rpow hv₁,
    shiftedGeomMean_eq_prod_rpow hv₂]
  rw [shiftedGeomMean_eq_prod_rpow hv₂] at hpos
  exact div_le_one hpos

/-- Pointwise monotonicity of `shiftedGeomMean s` on vectors satisfying `0 < v₁ k + s`. -/
theorem shiftedGeomMean_mono {s : ℝ} {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ k : ι, 0 < v₁ k + s) (hle : ∀ k : ι, v₁ k ≤ v₂ k) :
    shiftedGeomMean s v₁ ≤ shiftedGeomMean s v₂ := by
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) s
  refine (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
  exact Finset.sum_le_sum fun k _ ↦ Real.log_le_log (hv₁ k) (by linarith [hle k])

/-- On a constant vector `fun _ ↦ c` with `0 < c + s`, `shiftedGeomMean s` evaluates to `c`. -/
theorem shiftedGeomMean_const {s c : ℝ} (hcs : 0 < c + s) :
    shiftedGeomMean s (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shiftedGeomMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard, Real.exp_log hcs, add_sub_cancel_right]

/-- Strict monotonicity of `shiftedGeomMean s` when `v₁ ≤ v₂` pointwise and `v₁ k < v₂ k` at some
index `k`. -/
theorem shiftedGeomMean_strictMono {s : ℝ} {v₁ v₂ : ι → ℝ} (hv₁ : ∀ k : ι, 0 < v₁ k + s)
    (hle : ∀ k : ι, v₁ k ≤ v₂ k) (hlt : ∃ k : ι, v₁ k < v₂ k) :
    shiftedGeomMean s v₁ < shiftedGeomMean s v₂ := by
  obtain ⟨k₀, hk₀⟩ := hlt
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  refine sub_lt_sub_right (Real.exp_lt_exp.mpr ?_) s
  refine div_lt_div_of_pos_right ?_ hcard
  exact Finset.sum_lt_sum (fun k _ ↦ Real.log_le_log (hv₁ k) (by linarith [hle k]))
    ⟨k₀, Finset.mem_univ k₀, Real.log_lt_log (hv₁ k₀) (by linarith)⟩

/-- Uniform lower bound `c ≤ shiftedGeomMean s v` whenever `0 < c + s` and `∀ k, c ≤ v k`. -/
theorem le_shiftedGeomMean_of_forall_le {s c : ℝ} {v : ι → ℝ} (hcs : 0 < c + s)
    (hle : ∀ k : ι, c ≤ v k) : c ≤ shiftedGeomMean s v :=
  (shiftedGeomMean_const (ι := ι) hcs).symm.trans_le (shiftedGeomMean_mono (fun _ ↦ hcs) hle)

/-- Uniform upper bound `shiftedGeomMean s v ≤ C` whenever `∀ k, 0 < v k + s` and `∀ k, v k ≤ C`. -/
theorem shiftedGeomMean_le_of_forall_le {s C : ℝ} {v : ι → ℝ} (hv : ∀ k : ι, 0 < v k + s)
    (hle : ∀ k : ι, v k ≤ C) : shiftedGeomMean s v ≤ C := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hCs : 0 < C + s := by linarith [hv k₀, hle k₀]
  exact (shiftedGeomMean_mono hv hle).trans_eq (shiftedGeomMean_const hCs)

/-- Nonnegativity of `shiftedGeomMean s v` for nonnegative entries `0 ≤ v k` and `0 < s`. -/
theorem shiftedGeomMean_nonneg {s : ℝ} {v : ι → ℝ} (hs : 0 < s) (hv : ∀ k : ι, 0 ≤ v k) :
    0 ≤ shiftedGeomMean s v :=
  le_shiftedGeomMean_of_forall_le (by simpa using hs) hv

/-- Strict positivity of `shiftedGeomMean s v` when `0 < s`, `∀ k, 0 ≤ v k`, and `∃ k, 0 < v k`. -/
theorem shiftedGeomMean_pos_of_exists_pos {s : ℝ} {v : ι → ℝ} (hs : 0 < s)
    (hv : ∀ k : ι, 0 ≤ v k) (hpos : ∃ k : ι, 0 < v k) :
    0 < shiftedGeomMean s v :=
  (shiftedGeomMean_const (ι := ι) (c := 0) (by simpa using hs)).symm.trans_lt
    (shiftedGeomMean_strictMono (fun _ ↦ by simpa using hs) hv hpos)

/-- Shifted AM–GM inequality: for any `v : ι → ℝ` with `∀ k, 0 < v k + s`, the shifted geometric
mean never exceeds the arithmetic mean `(∑ k, v k) / Fintype.card ι`. -/
theorem shiftedGeomMean_le_arithMean {s : ℝ} {v : ι → ℝ} (hv : ∀ k : ι, 0 < v k + s) :
    shiftedGeomMean s v ≤ (∑ k : ι, v k) / (Fintype.card ι : ℝ) := by
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  let μ : ℝ := (∑ k : ι, v k) / N
  have hsum_eq : ∑ k : ι, (v k + s) = (μ + s) * N := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul,
      div_mul_cancel₀ _ hN_ne, mul_comm N s]
  have hsum_pos : 0 < ∑ k : ι, (v k + s) :=
    Finset.sum_pos (fun k _ ↦ hv k) Finset.univ_nonempty
  have hμs : 0 < μ + s := pos_of_mul_pos_left (hsum_eq ▸ hsum_pos) hN_pos.le
  have hlog_sum : ∑ k : ι, Real.log (v k + s) ≤ N * Real.log (μ + s) := by
    have hpt (k : ι) : Real.log (v k + s) - Real.log (μ + s) ≤ (v k + s) / (μ + s) - 1 := by
      rw [← Real.log_div (hv k).ne' hμs.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hv k) hμs)
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hsum_eq, mul_div_cancel_left₀ N hμs.ne', sub_self] at hsum_le
    linarith
  have hdiv_le : (∑ k : ι, Real.log (v k + s)) / N ≤ Real.log (μ + s) :=
    (div_le_iff₀' hN_pos).mpr hlog_sum
  have hexp_le : Real.exp ((∑ k : ι, Real.log (v k + s)) / N) ≤ μ + s :=
    (Real.exp_le_exp.mpr hdiv_le).trans_eq (Real.exp_log hμs)
  rw [shiftedGeomMean_def]
  exact sub_le_iff_le_add.mpr hexp_le

end ShiftedGeomMean

end Papers.arxiv_2306_06050
