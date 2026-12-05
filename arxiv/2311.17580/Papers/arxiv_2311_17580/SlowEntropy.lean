module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2311_17580/README.md.
-/

public import Papers.arxiv_2311_17580.ScalingEntropy

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Katok–Thouvenot Slow Entropy and Slow Entropy Growth Gap

This module formalizes Katok–Thouvenot Hamming ball coverings, non-trivial slow-entropy scales, and
lower slow entropy $\underline{\mathrm{ent}}_{\mathbf{a}}(\alpha)$ for
probability-measure-preserving group actions, and proves the equivalence between the scaling entropy
growth gap and uniform positivity of lower slow entropy with respect to a non-trivial scale.

## Main declarations

- `MeasureTheory.groupAvgSemimetric_cutSemimetric`: explicit identification of
  `groupAvgSemimetric F (cutSemimetric P)` with the normalized Hamming pseudometric over `F`.
- `MeasureTheory.IsHammingBallCover`, `MeasureTheory.minHammingBallCover`: Katok–Thouvenot Hamming
  `ε`-ball coverings and minimal Hamming `ε`-ball cover cardinalities, together with two-sided
  comparisons against `epsEntropy μ (groupAvgSemimetric F (cutSemimetric P))`.
- `MeasureTheory.IsSlowScale`, `MeasureTheory.IsNontrivialSlowScale`: slow-entropy scales and
  non-trivial slow-entropy scales `a : ℕ → ℝ → ℝ`.
- `MeasureTheory.lowerSlowEntropyPart`, `MeasureTheory.lowerSlowEntropy`: Katok–Thouvenot partition
  and action lower slow entropy valued in `ℝ≥0∞`.
- `MeasureTheory.hasScalingEntropyGap_iff_exists_isNontrivialSlowScale`,
  `MeasureTheory.hasScalingEntropyGapGroup_iff_exists_isNontrivialSlowScale`,
  `MeasureTheory.hasScalingEntropyGapGroup_iff_forall_exists_isNontrivialSlowScale`:
  characterization of the scaling entropy growth gap via positive lower slow entropy at a
  non-trivial slow scale.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 4.1 (`lines 455–465`):
  - Katok–Thouvenot lower slow entropy and non-trivial scales (`lines 457–462`):
    `MeasureTheory.IsHammingBallCover`, `MeasureTheory.minHammingBallCover`,
    `MeasureTheory.IsSlowScale`, `MeasureTheory.IsNontrivialSlowScale`,
    `MeasureTheory.lowerSlowEntropyPart`, `MeasureTheory.lowerSlowEntropy`.
  - Proposition (`\label{proposition_eqiv_def}`, `lines 458–463`):
    `MeasureTheory.hasScalingEntropyGap_iff_exists_isNontrivialSlowScale`,
    `MeasureTheory.hasScalingEntropyGapGroup_iff_exists_isNontrivialSlowScale`,
    `MeasureTheory.hasScalingEntropyGapGroup_iff_forall_exists_isNontrivialSlowScale`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2311_17580

/-! ### Katok–Thouvenot Hamming ball coverings and two-sided comparison with `epsEntropy` -/

section HammingCover

/-- For any finite subset `F : Finset G` and partition map `P : X → α` with decidable equality on
`α`, the group average `groupAvgSemimetric F (cutSemimetric P) x y` equals the normalized Hamming
distance `(F.card : ℝ)⁻¹ * #{g ∈ F | P (g • x) ≠ P (g • y)}`. -/
theorem groupAvgSemimetric_cutSemimetric {G X α : Type*} [SMul G X] [DecidableEq α]
    (F : Finset G) (P : X → α) (x y : X) :
    groupAvgSemimetric F (cutSemimetric P) x y =
      (F.card : ℝ)⁻¹ * ((F.filter fun g ↦ P (g • x) ≠ P (g • y)).card : ℝ) := by
  rw [groupAvgSemimetric_apply]
  congr 1
  have hsum : ∑ g ∈ F, cutSemimetric P (g • x) (g • y) =
      ∑ g ∈ F, if P (g • x) ≠ P (g • y) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h : P (g • x) = P (g • y)
    · simp [h, cutSemimetric_eq_zero_iff.mpr h]
    · simp [h, cutSemimetric_eq_one_iff.mpr h]
  rw [hsum, Finset.sum_boole]

/-- **Katok–Thouvenot Hamming `ε`-ball cover**: a positive integer `k` is a Hamming `ε`-ball cover
size for `(X, μ)` along `F : Finset G` with respect to a partition map `P : X → Fin m` if there
exist `k` centers `c : Fin k → X` whose open Hamming `ε`-balls cover `X` up to a set of measure
strictly less than `ε`. -/
def IsHammingBallCover {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : Finset G) {m : ℕ} (P : X → Fin m) (ε : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ c : Fin k → X,
    μ (⋃ i : Fin k, {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε})ᶜ <
      ENNReal.ofReal ε

theorem isHammingBallCover_def {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : Finset G) {m : ℕ} (P : X → Fin m) (ε : ℝ) (k : ℕ) :
    IsHammingBallCover μ F P ε k =
      (0 < k ∧ ∃ c : Fin k → X,
        μ (⋃ i : Fin k, {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε})ᶜ <
          ENNReal.ofReal ε) := by rfl

@[simp, grind =]
theorem isHammingBallCover_iff {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ} {k : ℕ} :
    IsHammingBallCover μ F P ε k ↔
      0 < k ∧ ∃ c : Fin k → X,
        μ (⋃ i : Fin k, {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε})ᶜ <
          ENNReal.ofReal ε := by rfl

/-- Any `IsHammingBallCover` has a strictly positive number of centers `0 < k`. -/
theorem IsHammingBallCover.pos {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ} {k : ℕ}
    (h : IsHammingBallCover μ F P ε k) : 0 < k := h.1

/-- Any `IsHammingBallCover` forces `0 < ε`. -/
theorem IsHammingBallCover.eps_pos {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ} {k : ℕ}
    (h : IsHammingBallCover μ F P ε k) : 0 < ε := by
  obtain ⟨_, _, hμ⟩ := h
  exact ENNReal.ofReal_pos.mp (zero_le.trans_lt hμ)

/-- Repeating the first center extends a Hamming `ε`-ball cover from `k₁` to any `k₂ ≥ k₁` when `X`
is nonempty (and automatically from `0 < k₁`, since `Fin k₁ → X` inhabits `X`). -/
theorem IsHammingBallCover.mono_k {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsHammingBallCover μ F P ε k₁) :
    IsHammingBallCover μ F P ε k₂ := by
  obtain ⟨hk₁, c, hμ⟩ := h
  refine ⟨hk₁.trans_le hk, fun i ↦ if hi : i.1 < k₁ then c ⟨i.1, hi⟩ else c ⟨0, hk₁⟩, ?_⟩
  have hsub : (⋃ j : Fin k₁, {x : X | groupAvgSemimetric F (cutSemimetric P) (c j) x < ε}) ⊆
      ⋃ i : Fin k₂, {x : X | groupAvgSemimetric F (cutSemimetric P)
        (if hi : i.1 < k₁ then c ⟨i.1, hi⟩ else c ⟨0, hk₁⟩) x < ε} := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hk⟩, ?_⟩
    simpa [j.2] using hj
  exact (measure_mono (Set.compl_subset_compl.mpr hsub)).trans_lt hμ

/-- Increasing the radius `ε₁ ≤ ε₂` preserves `IsHammingBallCover`. -/
theorem IsHammingBallCover.mono_eps {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε₁ ε₂ : ℝ} {k : ℕ}
    (hε : ε₁ ≤ ε₂) (h : IsHammingBallCover μ F P ε₁ k) :
    IsHammingBallCover μ F P ε₂ k := by
  obtain ⟨hk, c, hμ⟩ := h
  refine ⟨hk, c, ?_⟩
  have hsub : (⋃ i : Fin k, {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε₁}) ⊆
      ⋃ i : Fin k, {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε₂} :=
    Set.iUnion_mono fun _ _ hx ↦ lt_of_lt_of_le hx hε
  exact ((measure_mono (Set.compl_subset_compl.mpr hsub)).trans_lt hμ).trans_le
    (ENNReal.ofReal_le_ofReal hε)

/-- The minimal number of Hamming `ε`-balls covering `(X, μ)` up to measure `< ε`, or `0` if no
finite Hamming `ε`-ball cover exists. -/
noncomputable def minHammingBallCover {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : Finset G) {m : ℕ} (P : X → Fin m) (ε : ℝ) : ℕ :=
  by classical exact if h : ∃ k : ℕ, IsHammingBallCover μ F P ε k then Nat.find h else 0

theorem minHammingBallCover_def {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : Finset G) {m : ℕ} (P : X → Fin m) (ε : ℝ) :
    minHammingBallCover μ F P ε =
      (by classical exact if h : ∃ k : ℕ, IsHammingBallCover μ F P ε k then Nat.find h else 0) := by
  rfl

/-- When a finite Hamming `ε`-ball cover exists, `minHammingBallCover μ F P ε` realizes one. -/
theorem isHammingBallCover_minHammingBallCover {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ}
    (h : ∃ k : ℕ, IsHammingBallCover μ F P ε k) :
    IsHammingBallCover μ F P ε (minHammingBallCover μ F P ε) := by
  classical rw [minHammingBallCover_def]; simp only [h, ↓reduceDIte]; exact Nat.find_spec h

/-- When a finite Hamming `ε`-ball cover exists, `minHammingBallCover μ F P ε` is positive. -/
theorem minHammingBallCover_pos {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ}
    (h : ∃ k : ℕ, IsHammingBallCover μ F P ε k) : 0 < minHammingBallCover μ F P ε :=
  (isHammingBallCover_minHammingBallCover h).pos

/-- Minimality of `minHammingBallCover` among all Hamming `ε`-ball cover sizes. -/
theorem minHammingBallCover_le {G X : Type*} [MeasurableSpace X] [SMul G X]
    {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ} {k : ℕ}
    (hk : IsHammingBallCover μ F P ε k) : minHammingBallCover μ F P ε ≤ k := by
  classical
  have hex : ∃ n : ℕ, IsHammingBallCover μ F P ε n := ⟨k, hk⟩
  rw [minHammingBallCover_def]; simp only [hex, ↓reduceDIte]; exact Nat.find_min' hex hk

/-- Every `ε`-entropy cover on a nonempty space yields a Hamming `ε`-ball cover of the same size by
picking a center in each nonempty cell (and an arbitrary point for empty cells). -/
theorem IsEpsEntropyCover.isHammingBallCover {G X : Type*} [MeasurableSpace X] [Nonempty X]
    [SMul G X] {μ : Measure X} {F : Finset G} {m : ℕ} {P : X → Fin m} {ε : ℝ} {k : ℕ}
    (hcov : IsEpsEntropyCover μ (groupAvgSemimetric F (cutSemimetric P)) ε k) :
    IsHammingBallCover μ F P ε k := by
  classical
  obtain ⟨hk, X₀, Q, _, _, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
  let x₀ : X := Classical.arbitrary X
  let c : Fin k → X := fun i ↦ if hne : (Q i).Nonempty then hne.some else x₀
  refine ⟨hk, c, ?_⟩
  have hsub :
      (⋃ i : Fin k, {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε})ᶜ ⊆ X₀ := by
    intro x hx
    rcases (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ i, Q i) with hx₀ | hxQ
    · exact hx₀
    · rcases Set.mem_iUnion.mp hxQ with ⟨i, hxi⟩
      have hne : (Q i).Nonempty := ⟨x, hxi⟩
      have hc_in : c i ∈ Q i := by simpa [c, hne] using hne.some_mem
      have hlt : groupAvgSemimetric F (cutSemimetric P) (c i) x < ε :=
        lt_of_semimetricDiam_lt_ofReal (hdiam i) hc_in hxi
      exact False.elim (hx (Set.mem_iUnion.mpr ⟨i, hlt⟩))
  exact (measure_mono hsub).trans_lt hμX₀

/-- Existence of a finite Hamming `ε`-ball cover for any measurable finite partition `P : X → Fin m`
on a nonempty probability space with measurable group action. -/
theorem exists_isHammingBallCover {G X : Type*} [Group G] [MeasurableSpace X] [Nonempty X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] (F : Finset G) {m : ℕ} {P : X → Fin m} (hP : Measurable P)
    {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, IsHammingBallCover μ F P ε k := by
  have hadm := (isAdmissibleSemimetric_cutSemimetric μ hP).groupAvgSemimetric F
  obtain ⟨k, hcov⟩ := hadm.exists_isEpsEntropyCover hε
  exact ⟨k, hcov.isHammingBallCover⟩

/-- Every Hamming `ε`-ball cover for a measurable partition `P : X → Fin m` yields a
`(3 * ε)`-entropy cover of the same size, since each open `ε`-ball has diameter at most
`2 * ε < 3 * ε`. -/
theorem IsHammingBallCover.isEpsEntropyCover_three_mul {G X : Type*} [MeasurableSpace X]
    [SMul G X] [MeasurableConstSMul G X] {μ : Measure X} {F : Finset G} {m : ℕ}
    {P : X → Fin m} (hP : Measurable P) {ε : ℝ} {k : ℕ}
    (hcov : IsHammingBallCover μ F P ε k) :
    IsEpsEntropyCover μ (groupAvgSemimetric F (cutSemimetric P)) (3 * ε) k := by
  have hε : 0 < ε := hcov.eps_pos
  have h3ε : 0 < 3 * ε := by positivity
  have hmeas_d : IsMeasurableSemimetric (groupAvgSemimetric F (cutSemimetric P)) :=
    (isMeasurableSemimetric_cutSemimetric hP).groupAvgSemimetric F
  obtain ⟨hk, c, hμ⟩ := hcov
  let B : Fin k → Set X := fun i ↦ {x : X | groupAvgSemimetric F (cutSemimetric P) (c i) x < ε}
  have hB_meas : ∀ i, MeasurableSet (B i) :=
    fun i ↦ (hmeas_d.measurable_right (c i)) measurableSet_Iio
  refine isEpsEntropyCover_iff.mpr ⟨hk, (⋃ i, B i)ᶜ, B, (MeasurableSet.iUnion hB_meas).compl,
    hB_meas, Set.compl_union_self _, hμ.trans_le (ENNReal.ofReal_le_ofReal (by linarith)),
    fun i ↦ ?_⟩
  refine semimetricDiam_lt_ofReal_of_forall_le (δ := 2 * ε) h3ε (by linarith) fun x hx y hy ↦ ?_
  have hx' : groupAvgSemimetric F (cutSemimetric P) (c i) x < ε := hx
  have hy' : groupAvgSemimetric F (cutSemimetric P) (c i) y < ε := hy
  have htri := hmeas_d.triangle x (c i) y
  have hsym := hmeas_d.symm x (c i)
  linarith

/-- Upper bound comparing `epsEntropy` against `minHammingBallCover`: for any measurable finite
partition `P : X → Fin m` and `0 < ε`,
`epsEntropy μ (groupAvgSemimetric F (cutSemimetric P)) (3 * ε)` is at most
`log₂ (minHammingBallCover μ F P ε)`. -/
theorem epsEntropy_three_mul_le_logb_minHammingBallCover {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (F : Finset G) {m : ℕ} {P : X → Fin m} (hP : Measurable P) {ε : ℝ} (hε : 0 < ε) :
    epsEntropy μ (groupAvgSemimetric F (cutSemimetric P)) (3 * ε) ≤
      Real.logb 2 (minHammingBallCover μ F P ε) := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · have hcov1 : IsEpsEntropyCover μ (groupAvgSemimetric F (cutSemimetric P)) (3 * ε) 1 := by
      refine isEpsEntropyCover_iff.mpr ⟨Nat.one_pos, ∅, fun _ ↦ ∅, MeasurableSet.empty,
        fun _ ↦ MeasurableSet.empty, by ext x; exact False.elim (hempty.false x),
        by simpa using ENNReal.ofReal_pos.mpr (by positivity : 0 < 3 * ε),
        fun _ ↦ by simpa using ENNReal.ofReal_pos.mpr (by positivity : 0 < 3 * ε)⟩
    have hmin1 : minEpsEntropyCover μ (groupAvgSemimetric F (cutSemimetric P)) (3 * ε) = 1 :=
      le_antisymm (minEpsEntropyCover_le hcov1) (minEpsEntropyCover_pos ⟨1, hcov1⟩)
    have h0 : epsEntropy μ (groupAvgSemimetric F (cutSemimetric P)) (3 * ε) = 0 := by
      simp [epsEntropy_def, hmin1]
    rw [h0]
    rcases Nat.eq_zero_or_pos (minHammingBallCover μ F P ε) with h0' | hpos'
    · simp [h0']
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos')
  · have hadm := (isAdmissibleSemimetric_cutSemimetric μ hP).groupAvgSemimetric F
    have hex := exists_isHammingBallCover μ F hP hε
    exact (epsEntropy_le_logb_iff hadm (by positivity) (minHammingBallCover_pos hex)).mpr
      ((isHammingBallCover_minHammingBallCover hex).isEpsEntropyCover_three_mul hP)

/-- Lower bound comparing `minHammingBallCover` against `epsEntropy`: on a nonempty probability
space, for any measurable finite partition `P : X → Fin m` and `0 < ε`,
`log₂ (minHammingBallCover μ F P ε) ≤ epsEntropy μ (groupAvgSemimetric F (cutSemimetric P)) ε`. -/
theorem logb_minHammingBallCover_le_epsEntropy {G X : Type*} [Group G]
    [MeasurableSpace X] [Nonempty X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (F : Finset G) {m : ℕ} {P : X → Fin m} (hP : Measurable P) {ε : ℝ} (hε : 0 < ε) :
    Real.logb 2 (minHammingBallCover μ F P ε) ≤
      epsEntropy μ (groupAvgSemimetric F (cutSemimetric P)) ε := by
  have hadm := (isAdmissibleSemimetric_cutSemimetric μ hP).groupAvgSemimetric F
  have hex_eps := hadm.exists_isEpsEntropyCover hε
  have hex_ham := exists_isHammingBallCover μ F hP hε
  have hcov := (isEpsEntropyCover_minEpsEntropyCover hex_eps).isHammingBallCover
  have hle_nat : minHammingBallCover μ F P ε ≤
      minEpsEntropyCover μ (groupAvgSemimetric F (cutSemimetric P)) ε :=
    minHammingBallCover_le hcov
  rw [epsEntropy_def]
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (minHammingBallCover_pos hex_ham)) (Nat.cast_le.mpr hle_nat)

end HammingCover

/-! ### Slow-entropy scales, non-trivial scales, and Katok–Thouvenot lower slow entropy -/

section SlowEntropyDefs

/-- A **slow-entropy scale** `a : ℕ → ℝ → ℝ` is strictly positive for all `t > 0` and non-increasing
(antitone) in `t > 0` for each `n : ℕ`. -/
def IsSlowScale (a : ℕ → ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 < a n t) ∧
    (∀ n : ℕ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → a n t₂ ≤ a n t₁)

theorem isSlowScale_def (a : ℕ → ℝ → ℝ) :
    IsSlowScale a =
      ((∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 < a n t) ∧
        (∀ n : ℕ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → a n t₂ ≤ a n t₁)) := by rfl

@[simp, grind =]
theorem isSlowScale_iff {a : ℕ → ℝ → ℝ} :
    IsSlowScale a ↔
      (∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 < a n t) ∧
        (∀ n : ℕ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → a n t₂ ≤ a n t₁) := by rfl

/-- A **non-trivial slow-entropy scale** `a : ℕ → ℝ → ℝ` is a slow-entropy scale that is unbounded
in `n` at some threshold `t₀ > 0` (i.e., `a ≁ 1`). -/
def IsNontrivialSlowScale (a : ℕ → ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 < a n t) ∧
    (∀ n : ℕ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → a n t₂ ≤ a n t₁) ∧
    (∃ t₀ : ℝ, 0 < t₀ ∧ ¬ BddAbove (Set.range fun n ↦ a n t₀))

theorem isNontrivialSlowScale_def (a : ℕ → ℝ → ℝ) :
    IsNontrivialSlowScale a =
      ((∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 < a n t) ∧
        (∀ n : ℕ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → a n t₂ ≤ a n t₁) ∧
        (∃ t₀ : ℝ, 0 < t₀ ∧ ¬ BddAbove (Set.range fun n ↦ a n t₀))) := by rfl

@[simp, grind =]
theorem isNontrivialSlowScale_iff {a : ℕ → ℝ → ℝ} :
    IsNontrivialSlowScale a ↔
      (∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 < a n t) ∧
        (∀ n : ℕ, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → a n t₂ ≤ a n t₁) ∧
        (∃ t₀ : ℝ, 0 < t₀ ∧ ¬ BddAbove (Set.range fun n ↦ a n t₀)) := by rfl

/-- Every non-trivial slow-entropy scale is a slow-entropy scale. -/
theorem IsNontrivialSlowScale.isSlowScale {a : ℕ → ℝ → ℝ} (ha : IsNontrivialSlowScale a) :
    IsSlowScale a := ⟨ha.1, ha.2.1⟩

/-- Any positive sequence `φ : ℕ → ℝ` tending to `+∞` defines a `t`-independent non-trivial
slow-entropy scale `fun n _ ↦ φ n`. -/
theorem isNontrivialSlowScale_const_eps {φ : ℕ → ℝ} (hpos : ∀ n, 0 < φ n)
    (htend : Tendsto φ atTop atTop) :
    IsNontrivialSlowScale (fun n _ ↦ φ n) := by
  refine ⟨fun n _ _ ↦ hpos n, fun _ _ _ _ _ ↦ le_rfl, 1, zero_lt_one, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop B)).exists
  exact hn.not_ge (hB ⟨n, rfl⟩)

/-- **Katok–Thouvenot partition lower slow entropy** of a finite measurable partition
`P : X → Fin m` along `F : ℕ → Finset G` at scale `a : ℕ → ℝ → ℝ`, valued in `ℝ≥0∞`:
$$\underline{\mathrm{ent}}_{\mathbf{a}}(\alpha, P) =
  \liminf_{\varepsilon \to 0^+} \liminf_{n \to \infty}
    \frac{\log_2 S_P(F_n, \varepsilon)}{a_n(\varepsilon)}.$$ -/
noncomputable def lowerSlowEntropyPart {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (a : ℕ → ℝ → ℝ) {m : ℕ} (P : X → Fin m) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ ↦
    Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal (Real.logb 2 (minHammingBallCover μ (F n) P ε) / a n ε)) atTop)
    (𝓝[>] 0)

theorem lowerSlowEntropyPart_def {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (a : ℕ → ℝ → ℝ) {m : ℕ} (P : X → Fin m) :
    lowerSlowEntropyPart μ F a P =
      Filter.liminf (fun ε : ℝ ↦
        Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal (Real.logb 2 (minHammingBallCover μ (F n) P ε) / a n ε)) atTop)
        (𝓝[>] 0) := by rfl

/-- **Katok–Thouvenot lower slow entropy** $\underline{\mathrm{ent}}_{\mathbf{a}}(\alpha)$ of a
`G`-action on `(X, μ)` along `F : ℕ → Finset G` at scale `a : ℕ → ℝ → ℝ`, defined as the supremum
of `lowerSlowEntropyPart μ F a P` over all nonempty finite measurable partitions `P : X → Fin m`. -/
noncomputable def lowerSlowEntropy (G : Type*) {X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (a : ℕ → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : 0 < m) (P : {f : X → Fin m // Measurable f}),
    lowerSlowEntropyPart μ F a P.1

theorem lowerSlowEntropy_def (G : Type*) {X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (a : ℕ → ℝ → ℝ) :
    lowerSlowEntropy G μ F a =
      ⨆ (m : ℕ) (_ : 0 < m) (P : {f : X → Fin m // Measurable f}),
        lowerSlowEntropyPart μ F a P.1 := by rfl

/-- Partition lower slow entropy bounds action lower slow entropy from below. -/
theorem lowerSlowEntropyPart_le_lowerSlowEntropy {G X : Type*} [MeasurableSpace X] [SMul G X]
    (μ : Measure X) (F : ℕ → Finset G) (a : ℕ → ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    {P : X → Fin m} (hP : Measurable P) :
    lowerSlowEntropyPart μ F a P ≤ lowerSlowEntropy G μ F a := by
  rw [lowerSlowEntropy_def]
  exact le_iSup_of_le m (le_iSup_of_le hm (le_iSup (fun Q : {f : X → Fin m // Measurable f} ↦
    lowerSlowEntropyPart μ F a Q.1) ⟨P, hP⟩))

end SlowEntropyDefs

/-! ### Equivalence with scaling entropy growth gap -/

section GapEquivalence

/-- Approximating a `[0, 1]`-bounded admissible semimetric `d` on `(X, μ)` at resolution `δ₀ > 0`
by a finite measurable partition `P : X → Fin (k + 1)` so that `d x y ≤ δ₀ / 4 + cutSemimetric P x y
+ X₀.indicator 1 x` everywhere and `μ X₀ < ENNReal.ofReal ((δ₀ / 4) ^ 2)`. -/
private lemma exists_partition_approx_of_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {d : X → X → ℝ} (hd_adm : IsAdmissibleSemimetric μ d)
    (hd_le_one : ∀ x y, d x y ≤ 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (k : ℕ) (X₀ : Set X) (P : X → Fin (k + 1)),
      0 < k ∧ MeasurableSet X₀ ∧ Measurable P ∧
      μ X₀ < ENNReal.ofReal ((δ₀ / 4) ^ 2) ∧
      ∀ x y : X, d x y ≤ δ₀ / 4 + cutSemimetric P x y + X₀.indicator 1 x := by
  classical
  let η : ℝ := min (δ₀ / 4) ((δ₀ / 4) ^ 2)
  have hη : 0 < η := by positivity
  obtain ⟨k, hcov⟩ := hd_adm.exists_isEpsEntropyCover hη
  obtain ⟨hk, X₀, Q, hX₀, hQ, hdisj₀, hQ_disj, huniv, hμX₀, hdiam⟩ :=
    isEpsEntropyCover_iff_exists_disjoint.mp hcov
  let P : X → Fin (k + 1) := fun x ↦
    if hx : ∃ j : Fin k, x ∈ Q j then (Classical.choose hx).succ else 0
  have hP_eq_succ : ∀ (j : Fin k) {x : X}, x ∈ Q j → P x = j.succ := fun j {x} hx ↦ by
    have hex : ∃ i : Fin k, x ∈ Q i := ⟨j, hx⟩
    have hch : x ∈ Q (Classical.choose hex) := Classical.choose_spec hex
    have hij : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hQ_disj hne) hch hx
    simp [P, hex, hij]
  have hP_eq_zero : ∀ {x : X}, x ∈ X₀ → P x = 0 := fun {x} hx₀ ↦ by
    have hnot : ¬ ∃ j : Fin k, x ∈ Q j := by
      rintro ⟨j, hxj⟩
      exact Set.disjoint_left.mp hdisj₀ hx₀ (Set.mem_iUnion.mpr ⟨j, hxj⟩)
    simp [P, hnot]
  have hP_meas : Measurable P := by
    refine measurable_to_countable' fun c ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) c
    · have hpre0 : P ⁻¹' {(0 : Fin (k + 1))} = X₀ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h0 ↦ ?_, fun hx₀ ↦ hP_eq_zero hx₀⟩
        rcases (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ j, Q j) with hx₀ | hxQ
        · exact hx₀
        · rcases Set.mem_iUnion.mp hxQ with ⟨j, hxj⟩
          rw [hP_eq_succ j hxj] at h0
          exact False.elim (Fin.succ_ne_zero j h0)
      rw [hpre0]
      exact hX₀
    · have hpre_j : P ⁻¹' {j.succ} = Q j := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun hj ↦ ?_, fun hxj ↦ hP_eq_succ j hxj⟩
        rcases (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ i, Q i) with hx₀ | hxQ
        · rw [hP_eq_zero hx₀] at hj
          exact False.elim (Fin.succ_ne_zero j hj.symm)
        · rcases Set.mem_iUnion.mp hxQ with ⟨i, hxi⟩
          rw [hP_eq_succ i hxi, Fin.succ_inj] at hj
          rwa [← hj]
      rw [hpre_j]
      exact hQ j
  refine ⟨k, X₀, P, hk, hX₀, hP_meas,
    hμX₀.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)), fun x y ↦ ?_⟩
  by_cases hx₀ : x ∈ X₀
  · have hind : X₀.indicator (1 : X → ℝ) x = 1 := Set.indicator_of_mem hx₀ _
    linarith [hd_le_one x y, cutSemimetric_nonneg P x y]
  · have hind : X₀.indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hx₀ _
    have hxQ : x ∈ ⋃ j, Q j := (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ j, Q j).resolve_left hx₀
    rcases Set.mem_iUnion.mp hxQ with ⟨j, hxj⟩
    by_cases hPxy : P x = P y
    · have hy_not0 : y ∉ X₀ := by
        intro hy₀
        have : j.succ = 0 := (hP_eq_succ j hxj).symm.trans (hPxy.trans (hP_eq_zero hy₀))
        exact Fin.succ_ne_zero j this
      have hyQ : y ∈ ⋃ i, Q i :=
        (huniv ▸ Set.mem_univ y : y ∈ X₀ ∪ ⋃ i, Q i).resolve_left hy_not0
      rcases Set.mem_iUnion.mp hyQ with ⟨i, hyi⟩
      have hij : j = i := Fin.succ_inj.mp
        ((hP_eq_succ j hxj).symm.trans (hPxy.trans (hP_eq_succ i hyi)))
      have hyj : y ∈ Q j := hij ▸ hyi
      have hlt_η : d x y < η := lt_of_semimetricDiam_lt_ofReal (hdiam j) hxj hyj
      have hle_δ : d x y ≤ δ₀ / 4 := hlt_η.le.trans (min_le_left _ _)
      linarith [cutSemimetric_nonneg P x y]
    · have hcut : cutSemimetric P x y = 1 := cutSemimetric_eq_one_iff.mpr hPxy
      linarith [hd_le_one x y]

/-- Forward direction of the slow-entropy growth gap characterization along a Følner sequence
`F`. -/
private lemma exists_isNontrivialSlowScale_of_hasScalingEntropyGap {G : Type*} [Group G]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) (hgap : HasScalingEntropyGap G F) :
    ∃ a : ℕ → ℝ → ℝ, IsNontrivialSlowScale a ∧
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
        [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
        0 < lowerSlowEntropy G μ F a := by
  obtain ⟨_, ψ, _, hψ_tendsto, hψ_bound⟩ := hasScalingEntropyGap_iff_tendsto_atTop.mp hgap
  let φ : ℕ → ℝ := fun n ↦ max (ψ n) 1
  have hφ_pos : ∀ n, 0 < φ n := fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_tendsto : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_left (ψ n) 1) hψ_tendsto
  have hφ_eq_ev : ∀ᶠ n in atTop, φ n = ψ n := by
    filter_upwards [hψ_tendsto.eventually (eventually_ge_atTop 1)] with n hn
    exact max_eq_left hn
  let a : ℕ → ℝ → ℝ := fun n _ ↦ φ n
  refine ⟨a, isNontrivialSlowScale_const_eps hφ_pos hφ_tendsto, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  have hdom := hψ_bound X μ
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff] at hdom
  obtain ⟨δ₁, hδ₁, C, hC, hev_C⟩ := hdom 1 zero_lt_one
  let δ₀ : ℝ := min δ₁ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ zero_lt_one
  have hδ₀_le : δ₀ ≤ δ₁ := min_le_left _ _
  let c₀ : ℝ := C⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr hC
  have hev_φ : ∀ᶠ n in atTop,
      c₀ * φ n ≤ scalingEntropyFun μ F (stdBorelMetric X) n δ₀ := by
    filter_upwards [hφ_eq_ev, hev_C] with n hφ_eq hn
    have hanti := scalingEntropyFun_anti_eps F (isAdmissibleSemimetric_stdBorelMetric μ) n
      hδ₀ hδ₀_le
    have h1 : ψ n ≤ C * scalingEntropyFun μ F (stdBorelMetric X) n δ₀ :=
      hn.trans (mul_le_mul_of_nonneg_left hanti hC.le)
    rw [hφ_eq]
    calc c₀ * ψ n ≤ c₀ * (C * scalingEntropyFun μ F (stdBorelMetric X) n δ₀) :=
          mul_le_mul_of_nonneg_left h1 hc₀.le
      _ = scalingEntropyFun μ F (stdBorelMetric X) n δ₀ := by
          dsimp only [c₀]; rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  obtain ⟨k, X₀, P, _, hX₀_meas, hP_meas, hμX₀, hpt_d⟩ :=
    exists_partition_approx_of_le_one μ (isAdmissibleSemimetric_stdBorelMetric μ)
      (stdBorelMetric_le_one X) hδ₀
  let u : X → ℝ := X₀.indicator 1
  have hu_meas : Measurable u := measurable_const.indicator hX₀_meas
  have hu_nonneg : ∀ x, 0 ≤ u x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hu_int : Integrable u μ := (integrable_const (1 : ℝ)).indicator hX₀_meas
  have hu_int_le : ∫ x, u x ∂μ ≤ (δ₀ / 4) ^ 2 := by
    dsimp only [u]
    rw [integral_indicator_one hX₀_meas, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμX₀.le
  have hpert_all : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ δ₀ / 12 →
      scalingEntropyFun μ F (stdBorelMetric X) n δ₀ ≤
        Real.logb 2 (minHammingBallCover μ (F n) P ε) := by
    intro n ε hε hε_le
    let S_n : Set X := {x : X | ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) < δ₀ / 4}
    have hSn_meas : MeasurableSet S_n := by
      refine measurableSet_lt ?_ measurable_const
      exact measurable_const.mul
        (Finset.measurable_sum (F n) fun g _ ↦ hu_meas.comp (measurable_const_smul g))
    have hSn_compl : S_nᶜ = {x : X | δ₀ / 4 ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x)} := by
      ext x; simp [S_n]
    have hμSn : μ S_nᶜ ≤ ENNReal.ofReal (δ₀ / 4) := by
      rw [hSn_compl]
      refine (measure_groupAvg_fun_ge_le μ (F n) (hF.1 n) hu_meas hu_nonneg hu_int
        (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq (δ₀ / 4)]
    have hbound_Sn : ∀ x ∈ S_n, ∀ y ∈ S_n,
        groupAvgSemimetric (F n) (stdBorelMetric X) x y ≤
          1 * groupAvgSemimetric (F n) (cutSemimetric P) x y + δ₀ / 2 := by
      intro x hx y _
      have hcard : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
      have hsum_le : ∑ g ∈ F n, stdBorelMetric X (g • x) (g • y) ≤
          ∑ g ∈ F n, (δ₀ / 4 + cutSemimetric P (g • x) (g • y) + u (g • x)) :=
        Finset.sum_le_sum fun g _ ↦ hpt_d (g • x) (g • y)
      have havg_le : groupAvgSemimetric (F n) (stdBorelMetric X) x y ≤
          δ₀ / 4 + groupAvgSemimetric (F n) (cutSemimetric P) x y +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) := by
        simp only [groupAvgSemimetric_apply]
        calc ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, stdBorelMetric X (g • x) (g • y)
          _ ≤ ((F n).card : ℝ)⁻¹ *
              ∑ g ∈ F n, (δ₀ / 4 + cutSemimetric P (g • x) (g • y) + u (g • x)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard.le)
          _ = δ₀ / 4 + ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, cutSemimetric P (g • x) (g • y) +
              ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) := by
            simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, nsmul_eq_mul,
              inv_mul_cancel_left₀ hcard.ne']
      have hx' : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, u (g • x) < δ₀ / 4 := hx
      linarith
    have h1 : scalingEntropyFun μ F (stdBorelMetric X) n δ₀ ≤
        epsEntropy μ (groupAvgSemimetric (F n) (cutSemimetric P)) (3 * ε) := by
      rw [scalingEntropyFun_apply]
      exact epsEntropy_le_of_perturbation
        ((isAdmissibleSemimetric_stdBorelMetric μ).groupAvgSemimetric (F n))
        ((isAdmissibleSemimetric_cutSemimetric μ hP_meas).groupAvgSemimetric (F n))
        hSn_meas (by positivity) zero_lt_one (by positivity) (by positivity : 0 < 3 * ε)
        hμSn hbound_Sn (by linarith) (by linarith)
    exact h1.trans (epsEntropy_three_mul_le_logb_minHammingBallCover μ (F n) hP_meas hε)
  have hliminf_ge : ENNReal.ofReal c₀ ≤ lowerSlowEntropyPart μ F a P := by
    rw [lowerSlowEntropyPart_def]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hmem : Set.Ioo (0 : ℝ) (δ₀ / 12) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with ε hε
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_φ] with n hn
    have hlog_ge : c₀ * φ n ≤ Real.logb 2 (minHammingBallCover μ (F n) P ε) :=
      hn.trans (hpert_all n ε hε.1 hε.2.le)
    have hdiv_ge : c₀ ≤ Real.logb 2 (minHammingBallCover μ (F n) P ε) / a n ε := by
      dsimp only [a]
      rw [le_div_iff₀ (hφ_pos n)]
      exact hlog_ge
    exact ENNReal.ofReal_le_ofReal hdiv_ge
  have hpos_c₀ : (0 : ℝ≥0∞) < ENNReal.ofReal c₀ := ENNReal.ofReal_pos.mpr hc₀
  exact hpos_c₀.trans_le
    (hliminf_ge.trans (lowerSlowEntropyPart_le_lowerSlowEntropy μ F a (Nat.succ_pos k) hP_meas))

/-- Converse direction of the slow-entropy growth gap characterization along a Følner sequence
`F`. -/
private lemma hasScalingEntropyGap_of_exists_isNontrivialSlowScale {G : Type*} [Group G]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) {a : ℕ → ℝ → ℝ}
    (ha : IsNontrivialSlowScale a)
    (hall_pos : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
      [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
      0 < lowerSlowEntropy G μ F a) :
    HasScalingEntropyGap G F := by
  obtain ⟨ha_pos, ha_anti, t₀, ht₀, h_unb⟩ := isNontrivialSlowScale_iff.mp ha
  refine ⟨hF, fun n ↦ a n t₀, h_unb, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  have : Nonempty X := μ.nonempty_of_neZero
  have hpos_ent : 0 < lowerSlowEntropy G μ F a := hall_pos X μ
  rw [lowerSlowEntropy_def] at hpos_ent
  simp only [lt_iSup_iff] at hpos_ent
  obtain ⟨m, _, Q, hQ_pos⟩ := hpos_ent
  let P : X → Fin m := Q.1
  have hP : Measurable P := Q.2
  obtain ⟨r, hr0, hr_lt⟩ := exists_between hQ_pos
  rw [lowerSlowEntropyPart_def] at hr_lt
  have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      r < Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (Real.logb 2 (minHammingBallCover μ (F n) P ε) / a n ε)) atTop :=
    eventually_lt_of_lt_liminf hr_lt
  have hIoo : Set.Ioo (0 : ℝ) t₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht₀
  obtain ⟨ε₁, hε₁_pair⟩ := (hev_ε.and hIoo).exists
  have hr_ε₁ := hε₁_pair.1
  have hε₁_pos : 0 < ε₁ := hε₁_pair.2.1
  have hε₁_lt : ε₁ < t₀ := hε₁_pair.2.2
  let c : ℝ := if r = ⊤ then 1 else r.toReal
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hr0.ne' htop
  have hofReal_c_lt : ENNReal.ofReal c <
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (Real.logb 2 (minHammingBallCover μ (F n) P ε₁) / a n ε₁)) atTop := by
    dsimp only [c]
    split_ifs with htop
    · rw [htop] at hr_ε₁
      exact False.elim (not_top_lt hr_ε₁)
    · rwa [ENNReal.ofReal_toReal htop]
  have hev_n : ∀ᶠ n in atTop,
      ENNReal.ofReal c <
        ENNReal.ofReal (Real.logb 2 (minHammingBallCover μ (F n) P ε₁) / a n ε₁) :=
    eventually_lt_of_lt_liminf hofReal_c_lt
  have hdom_cut :
      scalingDominates (fun n _ ↦ a n t₀) (scalingEntropyFun μ F (cutSemimetric P)) := by
    intro _ _
    refine ⟨ε₁, hε₁_pos, c⁻¹, inv_pos.mpr hc_pos, hev_n.mono fun n hn ↦ ?_⟩
    have hpos_rhs : 0 < Real.logb 2 (minHammingBallCover μ (F n) P ε₁) / a n ε₁ :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc_pos).trans hn)
    have hc_lt : c < Real.logb 2 (minHammingBallCover μ (F n) P ε₁) / a n ε₁ :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp hn
    have ha_ε₁_pos : 0 < a n ε₁ := ha_pos n ε₁ hε₁_pos
    have ha_le : a n t₀ ≤ a n ε₁ := ha_anti n ε₁ t₀ hε₁_pos hε₁_lt.le
    have hmul_c : c * a n t₀ ≤ Real.logb 2 (minHammingBallCover μ (F n) P ε₁) := by
      calc c * a n t₀ ≤ c * a n ε₁ := mul_le_mul_of_nonneg_left ha_le hc_pos.le
        _ ≤ Real.logb 2 (minHammingBallCover μ (F n) P ε₁) :=
          ((lt_div_iff₀ ha_ε₁_pos).mp hc_lt).le
    have hle_ent : Real.logb 2 (minHammingBallCover μ (F n) P ε₁) ≤
        scalingEntropyFun μ F (cutSemimetric P) n ε₁ := by
      rw [scalingEntropyFun_apply]
      exact logb_minHammingBallCover_le_epsEntropy μ (F n) hP hε₁_pos
    have hchain : c * a n t₀ ≤ scalingEntropyFun μ F (cutSemimetric P) n ε₁ :=
      hmul_c.trans hle_ent
    calc a n t₀ = c⁻¹ * (c * a n t₀) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * scalingEntropyFun μ F (cutSemimetric P) n ε₁ :=
        mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hc_pos.le)
  have hzat := scalingDominates_scalingEntropyFun μ hF
    (isSummableSemimetric_cutSemimetric μ hP)
    (isAdmissibleSemimetric_cutSemimetric μ hP)
    (isAdmissibleSemimetric_stdBorelMetric μ)
    (isGeneratingSemimetric_stdBorelMetric G μ)
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff]
  exact hdom_cut.trans hzat

/-- **Slow entropy growth gap equivalence along a fixed Følner sequence**: for a Følner sequence `F`
in a group `G`, `HasScalingEntropyGap G F` holds if and only if there exists a non-trivial
slow-entropy scale `a` such that every essentially free probability-measure-preserving action of `G`
on a standard Borel probability space has strictly positive Katok–Thouvenot lower slow entropy
`0 < lowerSlowEntropy G μ F a`. -/
theorem hasScalingEntropyGap_iff_exists_isNontrivialSlowScale {G : Type*} [Group G]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) :
    HasScalingEntropyGap G F ↔
      ∃ a : ℕ → ℝ → ℝ, IsNontrivialSlowScale a ∧
        ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
          (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
          [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
          0 < lowerSlowEntropy G μ F a :=
  ⟨exists_isNontrivialSlowScale_of_hasScalingEntropyGap hF,
    fun ⟨_, ha, hall⟩ ↦ hasScalingEntropyGap_of_exists_isNontrivialSlowScale hF ha hall⟩

/-- **Slow entropy growth gap equivalence** (existential Følner sequence version): a group `G` has a
scaling entropy growth gap if and only if there exist a Følner sequence `F` in `G` and a non-trivial
slow-entropy scale `a` such that every essentially free probability-measure-preserving action of `G`
on a standard Borel probability space satisfies `0 < lowerSlowEntropy G μ F a`. -/
theorem hasScalingEntropyGapGroup_iff_exists_isNontrivialSlowScale {G : Type*} [Group G] :
    HasScalingEntropyGapGroup G ↔
      ∃ F : ℕ → Finset G, Group.IsFoelnerSeq F ∧
        ∃ a : ℕ → ℝ → ℝ, IsNontrivialSlowScale a ∧
          ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
            (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
            [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
            0 < lowerSlowEntropy G μ F a := by
  rw [hasScalingEntropyGapGroup_iff]
  refine exists_congr fun F ↦ ?_
  by_cases hF : Group.IsFoelnerSeq F
  · exact ⟨fun hgap ↦ ⟨hF, (hasScalingEntropyGap_iff_exists_isNontrivialSlowScale hF).mp hgap⟩,
      fun ⟨_, hex⟩ ↦ (hasScalingEntropyGap_iff_exists_isNontrivialSlowScale hF).mpr hex⟩
  · refine ⟨fun hgap ↦ False.elim (hF hgap.1), fun h ↦ False.elim (hF h.1)⟩

/-- **Slow entropy growth gap equivalence across all Følner sequences**: for a countable amenable
group `G` (`TauCeti.HasFoelnerSets G`), `HasScalingEntropyGapGroup G` holds if and only if for every
Følner sequence `F` in `G` there exists a non-trivial slow-entropy scale `a` such that every
essentially free probability-measure-preserving action of `G` on a standard Borel probability space
satisfies `0 < lowerSlowEntropy G μ F a`. -/
theorem hasScalingEntropyGapGroup_iff_forall_exists_isNontrivialSlowScale {G : Type*} [Group G]
    [Countable G] (hG : TauCeti.HasFoelnerSets G) :
    HasScalingEntropyGapGroup G ↔
      ∀ F : ℕ → Finset G, Group.IsFoelnerSeq F →
        ∃ a : ℕ → ℝ → ℝ, IsNontrivialSlowScale a ∧
          ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
            (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
            [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
            0 < lowerSlowEntropy G μ F a := by
  rw [hasScalingEntropyGapGroup_iff_forall_isFoelnerSeq hG]
  exact forall₂_congr fun F hF ↦ hasScalingEntropyGap_iff_exists_isNontrivialSlowScale hF

end GapEquivalence

end Papers.arxiv_2311_17580
