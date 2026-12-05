module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Papers.arxiv_2312_09499.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2312_09499.WeakCoupling
import TauCeti.Probability.Cdf
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# Level-Band Point Processes, Thinning Lift, and Product Laplace Uniqueness

Disjoint threshold level bands `levelBandSet`, level-band point processes `levelBandMeasure` and
`levelBandProcess`, exact thinning-lift decompositions for `multilevelExceedanceProcess` and top
order statistics `kthMax`, vague continuity of `multilevelThinningLift`, intensity limits, and
product Laplace uniqueness for finite tuples of locally finite random measures, supporting Theorems
2.4, 2.5, and Corollary 2.6 of Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».levelBandSet`, `Papers.«arxiv-2312.09499».levelBandMeasure`,
  `Papers.«arxiv-2312.09499».levelBandProcess`: disjoint exceedance bands `(u_n(x_r), u_n(x_{r-1})]`
  (with `(u_n(x_0), ∞)` for `r = 0`) and their associated point processes on `(0, 1]`.
- `Papers.«arxiv-2312.09499».multilevelExceedanceProcess_eq_multilevelThinningLift`: exact
  thinning-lift decomposition `\widetilde{N}_n^X = multilevelThinningLift (levelBandProcess ...)`.
- `Papers.«arxiv-2312.09499».forall_mul_sub_kthMax_le_iff_levelBandProcess`: exact equivalence
  between normalized `k` top order statistics `a_n(M_n^{(j+1)} - b_n) ≤ x_j` and cumulative
  level-band counts `∑_{r ≤ j} Δ_{n,r}((0, 1]) ≤ j`.
- `Papers.«arxiv-2312.09499».continuity_multilevelThinningLift`: vague continuity of the
  deterministic thinning-lift map `multilevelThinningLift`.
- `Papers.«arxiv-2312.09499».levelIncrementIntensity_nonneg`,
  `Papers.«arxiv-2312.09499».tendsto_mul_probReal_mem_levelBandSet`,
  `Papers.«arxiv-2312.09499».pi_measure_eq_of_forall_laplace_prod`: rate nonnegativity, asymptotic
  band intensities, and product-Laplace uniqueness on `(Fin s → LocallyFiniteMeasure ℝ)`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Multilevel exceedance & thinning setup (`\label{eqt2.1}`, lines 155–168): `levelBandSet`,
    `levelBandMeasure`, `levelBandProcess`, `multilevelExceedanceProcess_eq_multilevelThinningLift`,
    `continuity_multilevelThinningLift`.
  - Theorem 2.5 (`\label{eq2.5}`, lines 177–184, proof lines 423–429) & Corollary 2.6
    (`\label{eq2.4}`, lines 189–195, proof lines 431–447):
    `forall_mul_sub_kthMax_le_iff_levelBandProcess`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

/-! ### 1. Level-Band Sets and Point Processes -/

/-- The `r`-th threshold band `(u_n(x_0), ∞)` for `r = 0` and `(u_n(x_r), u_n(x_{r-1})]` for
`r > 0`, partitioning `(u_n(x_j), ∞)` for nested levels `x 0 ≥ x 1 ≥ ... ≥ x (s - 1)`. -/
def levelBandSet (a b : ℕ → ℝ) (n : ℕ) {s : ℕ} (x : Fin s → ℝ) (r : Fin s) : Set ℝ :=
  if r.1 = 0 then Set.Ioi (threshold a b n (x r))
  else Set.Ioc (threshold a b n (x r)) (threshold a b n (x ⟨r.1 - 1, by omega⟩))

/-- Definitional unfolding of `levelBandSet`. -/
theorem levelBandSet_def (a b : ℕ → ℝ) (n : ℕ) {s : ℕ} (x : Fin s → ℝ) (r : Fin s) :
    levelBandSet a b n x r =
      if r.1 = 0 then Set.Ioi (threshold a b n (x r))
      else Set.Ioc (threshold a b n (x r)) (threshold a b n (x ⟨r.1 - 1, by omega⟩)) := rfl

/-- Each `levelBandSet` is a Borel measurable subset of `ℝ`. -/
theorem measurableSet_levelBandSet (a b : ℕ → ℝ) (n : ℕ) {s : ℕ} (x : Fin s → ℝ) (r : Fin s) :
    MeasurableSet (levelBandSet a b n x r) := by
  rw [levelBandSet_def]; split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

/-- Point process of hits in the `r`-th threshold band `levelBandSet a b n x r`, as a
`Measure ℝ` supported on `(0, 1]`. -/
def levelBandMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ)
    (n : ℕ) (r : Fin s) (ω : Ω) : Measure ℝ :=
  ∑ i ∈ Finset.range n,
    (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
      Measure.dirac (((i : ℝ) + 1) / (n : ℝ))

/-- Definitional unfolding of `levelBandMeasure`. -/
theorem levelBandMeasure_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ)
    (n : ℕ) (r : Fin s) (ω : Ω) :
    levelBandMeasure X a b s x n r ω =
      ∑ i ∈ Finset.range n,
        (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
          Measure.dirac (((i : ℝ) + 1) / (n : ℝ)) := rfl

private lemma measure_finset_sum_apply_lb {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (B : Set α) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    Measure.map f (∑ i ∈ s, μ i) = ∑ i ∈ s, Measure.map f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

/-- Evaluation of `levelBandMeasure` on any set `B : Set ℝ` as a natural-number count. -/
theorem levelBandMeasure_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ)
    (n : ℕ) (r : Fin s) (ω : Ω) (B : Set ℝ)
    [DecidablePred fun i : ℕ ↦ X i ω ∈ levelBandSet a b n x r ∧ (((i : ℝ) + 1) / (n : ℝ)) ∈ B] :
    levelBandMeasure X a b s x n r ω B =
      (((Finset.range n).filter (fun i : ℕ ↦
        X i ω ∈ levelBandSet a b n x r ∧ (((i : ℝ) + 1) / (n : ℝ)) ∈ B)).card : ℝ≥0∞) := by
  classical
  rw [levelBandMeasure_def, measure_finset_sum_apply_lb, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hX : X i ω ∈ levelBandSet a b n x r <;> by_cases hB : (((i : ℝ) + 1) / (n : ℝ)) ∈ B <;>
    simp [hX, hB]

/-- `levelBandMeasure X a b s x n r ω` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureLevelBandMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (r : Fin s) (ω : Ω) :
    IsFiniteMeasure (levelBandMeasure X a b s x n r ω) := by
  classical
  exact ⟨by rw [levelBandMeasure_apply]; exact ENNReal.natCast_lt_top _⟩

/-- `levelBandMeasure` bundled as a `LocallyFiniteMeasure ℝ`. -/
def levelBandProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ)
    (n : ℕ) (r : Fin s) (ω : Ω) : LocallyFiniteMeasure ℝ :=
  Measure.toLocallyFiniteMeasure ℝ (levelBandMeasure X a b s x n r ω)

/-- Definitional unfolding of `levelBandProcess`. -/
theorem levelBandProcess_def {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ)
    (n : ℕ) (r : Fin s) (ω : Ω) :
    levelBandProcess X a b s x n r ω =
      Measure.toLocallyFiniteMeasure ℝ (levelBandMeasure X a b s x n r ω) := rfl

/-- Coercing `levelBandProcess` back to `Measure ℝ` recovers `levelBandMeasure`. -/
@[simp]
theorem coe_levelBandProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ)
    (n : ℕ) (r : Fin s) (ω : Ω) :
    (levelBandProcess X a b s x n r ω : Measure ℝ) = levelBandMeasure X a b s x n r ω :=
  Measure.toMeasure_toLocallyFiniteMeasure ℝ _

/-- Measurability of `levelBandProcess` when each `X i` is measurable. -/
theorem measurable_levelBandProcess {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ) (n : ℕ) (r : Fin s) :
    Measurable (levelBandProcess X a b s x n r) := by
  refine (Measure.measurable_toLocallyFiniteMeasure (X := ℝ)).comp ?_
  change Measurable fun ω ↦ ∑ i ∈ Finset.range n,
    (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
      Measure.dirac (((i : ℝ) + 1) / (n : ℝ))
  exact Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
    ((measurable_const.indicator (measurableSet_levelBandSet a b n x r)).comp
      (hX i)).smul_measure _

/-! ### 2. Combinatorial Decomposition, Thinning Identities, and Continuity -/

private lemma threshold_mono_lb {a b : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) {u v : ℝ} (huv : u ≤ v) :
    threshold a b n u ≤ threshold a b n v := by
  rw [threshold_def, threshold_def]; linarith [mul_le_mul_of_nonneg_left huv (inv_nonneg.mpr ha.le)]

/-- For `0 < a n` and antitone levels `x`, the threshold bands `levelBandSet a b n x r` are
pairwise disjoint across `r : Fin s`. -/
theorem levelBandSet_pairwiseDisjoint {a b : ℕ → ℝ} {n s : ℕ} (ha : 0 < a n) {x : Fin s → ℝ}
    (hx : Antitone x) :
    Pairwise fun r₁ r₂ : Fin s ↦ Disjoint (levelBandSet a b n x r₁) (levelBandSet a b n x r₂) := by
  have hdisj_lt : ∀ {r₁ r₂ : Fin s}, r₁.1 < r₂.1 →
      Disjoint (levelBandSet a b n x r₁) (levelBandSet a b n x r₂) := fun {r₁ r₂} hlt ↦ by
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [levelBandSet_def, ite_eq_right (by omega : r₂.1 ≠ 0)] at hz₂
    have hle : threshold a b n (x ⟨r₂.1 - 1, by omega⟩) ≤ threshold a b n (x r₁) :=
      threshold_mono_lb ha (hx (Fin.mk_le_mk.mpr (by omega)))
    rw [levelBandSet_def] at hz₁; split_ifs at hz₁
    · exact not_lt_of_ge (hz₂.2.trans hle) hz₁
    · exact not_lt_of_ge (hz₂.2.trans hle) hz₁.1
  intro r₁ r₂ hne
  rcases lt_or_gt_of_ne (mt Fin.ext hne) with hlt | hgt
  · exact hdisj_lt hlt
  · exact (hdisj_lt hgt).symm

/-- For `0 < a n` and antitone levels `x`, the union of `levelBandSet a b n x r` over `r ≤ j`
equals `(u_n(x_j), ∞)`. -/
theorem biUnion_levelBandSet_eq_Ioi {a b : ℕ → ℝ} {n s : ℕ} (ha : 0 < a n) {x : Fin s → ℝ}
    (hx : Antitone x) (j : Fin s) :
    (⋃ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ j.1), levelBandSet a b n x r) =
      Set.Ioi (threshold a b n (x j)) := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero =>
    have hset : Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ 0) = {⟨0, hm⟩} := by
      ext r; simp [Fin.ext_iff]
    rw [hset]; simp [levelBandSet_def]
  | succ m ih =>
    have hset : Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ m + 1) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ m)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hsub : (⟨(⟨m + 1, hm⟩ : Fin s).1 - 1, by omega⟩ : Fin s) = ⟨m, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel m 1)
    rw [hset, Finset.set_biUnion_insert, ih (by omega), levelBandSet_def,
      ite_eq_right (Nat.succ_ne_zero m), hsub]
    have hle : threshold a b n (x ⟨m + 1, hm⟩) ≤ threshold a b n (x ⟨m, by omega⟩) :=
      threshold_mono_lb ha (hx (Fin.mk_le_mk.mpr (by omega)))
    ext z; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]; constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hle.trans_lt h2
    · intro hlt; by_cases hle_z : z ≤ threshold a b n (x ⟨m, by omega⟩)
      · exact Or.inl ⟨hlt, hle_z⟩
      · exact Or.inr (lt_of_not_ge hle_z)

private lemma indicator_Ioi_eq_sum_levelBandSet {a b : ℕ → ℝ} {n s : ℕ} (ha : 0 < a n)
    {x : Fin s → ℝ} (hx : Antitone x) (j : Fin s) (z : ℝ) :
    Set.indicator {z' : ℝ | threshold a b n (x j) < z'} (fun _ ↦ (1 : ℝ≥0∞)) z =
      ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ j.1),
        (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
  classical
  have hdisj := levelBandSet_pairwiseDisjoint (a := a) (b := b) (n := n) ha hx
  change (Set.Ioi (threshold a b n (x j))).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = _
  rw [← biUnion_levelBandSet_eq_Ioi (a := a) (b := b) (n := n) ha hx j]
  by_cases hz : z ∈ ⋃ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ j.1), levelBandSet a b n x r
  · rw [Set.indicator_of_mem hz]; simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨r₀, hr₀_mem, hz_r₀⟩ := hz; symm
    exact (Finset.sum_eq_single (f := fun r : Fin s ↦
        (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) r₀
      (fun r _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne).symm hz_r₀) _)
      (fun hnot ↦ absurd hr₀_mem hnot)).trans (Set.indicator_of_mem hz_r₀ _)
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hz; symm
    exact Finset.sum_eq_zero fun r hr ↦ Set.indicator_of_notMem (hz r hr) _

private lemma finset_sum_smul_measure_lb {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (c : ι → ℝ≥0∞) (μ : Measure α) : (∑ i ∈ s, c i) • μ = ∑ i ∈ s, c i • μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, add_smul, ih]

/-- Single-level exceedance measure at `x j` decomposes as the sum of `levelBandMeasure` over
`r ≤ j` when `0 < a n` and `Antitone x`. -/
theorem exceedanceMeasure_eq_sum_levelBandMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℕ → ℝ}
    {n s : ℕ} (ha : 0 < a n) {x : Fin s → ℝ} (hx : Antitone x) (j : Fin s) (ω : Ω) :
    exceedanceMeasure X a b n (x j) ω =
      ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ j.1),
        levelBandMeasure X a b s x n r ω := by
  rw [exceedanceMeasure_def]
  simp_rw [indicator_Ioi_eq_sum_levelBandSet ha hx j, finset_sum_smul_measure_lb,
    levelBandMeasure_def]
  exact Finset.sum_comm

/-- Exact thinning-lift decomposition `\widetilde{N}_n^X = multilevelThinningLift (Δ_{n,r})`
when `0 < a n` and `Antitone x`. -/
theorem multilevelExceedanceProcess_eq_multilevelThinningLift {Ω : Type*} (X : ℕ → Ω → ℝ)
    {a b : ℕ → ℝ} {s n : ℕ} (ha : 0 < a n) {x : Fin s → ℝ} (hx : Antitone x) (ω : Ω) :
    multilevelExceedanceProcess X a b s x n ω =
      multilevelThinningLift (fun r ↦ levelBandProcess X a b s x n r ω) := by
  apply LocallyFiniteMeasure.toMeasure_injective
  rw [coe_multilevelExceedanceProcess, multilevelExceedanceMeasure_def,
    multilevelThinningLift_def, LocallyFiniteMeasure.toMeasure_sum]
  have h_inner : ∀ r : Fin s,
      (((∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
        Measure.toLocallyFiniteMeasure (ℝ × ℝ)
          ((levelBandProcess X a b s x n r ω : Measure ℝ).map
            (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1))))) : LocallyFiniteMeasure (ℝ × ℝ)) :
        Measure (ℝ × ℝ)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
          ∑ i ∈ Finset.range n,
            (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
              Measure.dirac ((((i : ℝ) + 1) / (n : ℝ)), ((j.1 : ℝ) + 1)) := fun r ↦ by
    rw [LocallyFiniteMeasure.toMeasure_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : Measurable (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1))) := measurable_id.prodMk measurable_const
    have : IsFiniteMeasure (Measure.map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1)))
        (levelBandMeasure X a b s x n r ω)) := inferInstance
    rw [coe_levelBandProcess, Measure.toMeasure_toLocallyFiniteMeasure (ℝ × ℝ),
      levelBandMeasure_def, map_finset_sum_measure _ _ hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_smul]
    · congr 1
      exact Measure.ext fun S hS ↦ by
        rw [Measure.map_apply hm hS, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (hm hS)]
        rfl
    · exact hm.aemeasurable
  simp_rw [h_inner]
  simp_rw [indicator_Ioi_eq_sum_levelBandSet ha hx, finset_sum_smul_measure_lb]
  have h_swap_ji : ∀ j : Fin s,
      (∑ i ∈ Finset.range n, ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ j.1),
        (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
          Measure.dirac ((((i : ℝ) + 1) / (n : ℝ)), ((j.1 : ℝ) + 1))) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 ≤ j.1), ∑ i ∈ Finset.range n,
        (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
          Measure.dirac ((((i : ℝ) + 1) / (n : ℝ)), ((j.1 : ℝ) + 1)) := fun _ ↦ Finset.sum_comm
  simp_rw [h_swap_ji, Finset.sum_filter]
  exact Finset.sum_comm

/-- For `0 < a n`, `1 ≤ k ≤ n`, and `Antitone x`, `a_n (M_n^{(j+1)} - b_n) ≤ x_j` for all
`j : Fin k` is equivalent to cumulative level-band counts on `(0, 1]` being at most `j`. -/
theorem forall_mul_sub_kthMax_le_iff_levelBandProcess {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℕ → ℝ}
    {n k : ℕ} (ha : 0 < a n) (hk : 1 ≤ k) (hkn : k ≤ n) {x : Fin k → ℝ} (hx : Antitone x)
    (ω : Ω) :
    (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ↔
      ∀ j : Fin k,
        (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ j.1),
          (levelBandProcess X a b k x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)) ≤ (j.1 : ℝ≥0∞) := by
  classical
  refine forall_congr' fun j ↦ ?_
  rw [mul_sub_le_iff_le_threshold ha, kthMax_le_iff_card_gt_le X (by omega) (by omega),
    Nat.add_sub_cancel, ← Nat.cast_le (α := ℝ≥0∞)]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ threshold a b n (x j) < X i.1 ω)).card =
      ((Finset.range n).filter (fun i : ℕ ↦
        threshold a b n (x j) < X i ω ∧ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1)).card := by
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi, by positivity,
        (div_le_one hn_pos).mpr (by exact_mod_cast i.2)⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩, rfl⟩
  rw [hcard, ← exceedanceMeasure_apply X a b n (x j) ω (Set.Ioc (0 : ℝ) 1),
    exceedanceMeasure_eq_sum_levelBandMeasure X ha hx j ω, measure_finset_sum_apply_lb]
  simp_rw [coe_levelBandProcess]

private lemma integrable_finset_sum_measure_lb {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure_lb {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add_measure (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_measure_lb s μ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma isLocallyFiniteMeasure_map_prodMk_const (μ : LocallyFiniteMeasure ℝ) (c : ℝ) :
    IsLocallyFiniteMeasure ((μ : Measure ℝ).map (fun t : ℝ ↦ (t, c))) := by
  have hm : Measurable (fun t : ℝ ↦ (t, c)) := measurable_id.prodMk measurable_const
  have hfc : IsFiniteMeasureOnCompacts ((μ : Measure ℝ).map (fun t : ℝ ↦ (t, c))) :=
    { lt_top_of_isCompact := fun K hK ↦ by
        rw [Measure.map_apply hm hK.isClosed.measurableSet]
        have hsub : (fun t : ℝ ↦ (t, c)) ⁻¹' K ⊆ Prod.fst '' K := fun t ht ↦ ⟨(t, c), ht, rfl⟩
        exact (measure_mono hsub).trans_lt (hK.image continuous_fst).measure_lt_top }
  exact inferInstance

private def horzSlice (f : C_c(ℝ × ℝ, ℝ)) (c : ℝ) : C_c(ℝ, ℝ) :=
  { toContinuousMap :=
      ⟨fun t : ℝ ↦ f (t, c), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
    hasCompactSupport' :=
      HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image continuous_fst)
        (fun t ht ↦ ⟨(t, c), subset_tsupport _ ht, rfl⟩) }

private lemma tendsto_finset_sum_lb {α ι : Type*} {f : Filter α}
    (s : Finset ι) {g : ι → α → ℝ} {l : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) f (𝓝 (l i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) f (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Deterministic thinning-lift `multilevelThinningLift` is continuous for the vague topology. -/
theorem continuity_multilevelThinningLift {s : ℕ} :
    Continuous (multilevelThinningLift (s := s)) := by
  classical
  rw [continuous_iff_continuousAt]; intro Δ₀
  rw [ContinuousAt, LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have h_eval : ∀ Δ : Fin s → LocallyFiniteMeasure ℝ,
      ∫ p, f p ∂((multilevelThinningLift Δ : LocallyFiniteMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
        ∑ r : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
          ∫ t, horzSlice f ((j.1 : ℝ) + 1) t ∂(Δ r : Measure ℝ) := fun Δ ↦ by
    rw [multilevelThinningLift_def, LocallyFiniteMeasure.toMeasure_sum]
    have h_inner : ∀ r : Fin s,
        (((∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
          Measure.toLocallyFiniteMeasure (ℝ × ℝ)
            ((Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1))))) :
            LocallyFiniteMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
            (Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1))) := fun r ↦ by
      rw [LocallyFiniteMeasure.toMeasure_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : IsLocallyFiniteMeasure ((Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1)))) :=
        isLocallyFiniteMeasure_map_prodMk_const (Δ r) ((j.1 : ℝ) + 1)
      exact Measure.toMeasure_toLocallyFiniteMeasure (ℝ × ℝ) _
    simp_rw [h_inner]
    rw [integral_finset_sum_measure_lb _ _ (fun r _ ↦ by
      have : IsLocallyFiniteMeasure
          (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1),
            (Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1)))) := by
        rw [← h_inner r]; infer_instance
      exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finset_sum_measure_lb _ _ (fun j _ ↦ by
      have : IsLocallyFiniteMeasure ((Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1)))) :=
        isLocallyFiniteMeasure_map_prodMk_const (Δ r) ((j.1 : ℝ) + 1)
      exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : IsLocallyFiniteMeasure ((Δ r : Measure ℝ).map (fun t : ℝ ↦ (t, ((j.1 : ℝ) + 1)))) :=
      isLocallyFiniteMeasure_map_prodMk_const (Δ r) ((j.1 : ℝ) + 1)
    exact integral_map (measurable_id.prodMk measurable_const).aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [h_eval]
  refine tendsto_finset_sum_lb (Finset.univ : Finset (Fin s)) fun r _ ↦ ?_
  refine tendsto_finset_sum_lb (Finset.univ.filter (fun j : Fin s ↦ r.1 ≤ j.1)) fun j _ ↦ ?_
  exact ((LocallyFiniteMeasure.continuous_integral (horzSlice f ((j.1 : ℝ) + 1))).tendsto
    (Δ₀ r)).comp ((continuous_apply r).tendsto Δ₀)

/-! ### 3. Intensity Rates, Bounds, and Product Laplace Uniqueness -/

/-- For `1 ≤ s`, antitone levels `x`, and `0 < cdf G (x (s - 1))`, each increment intensity
`levelIncrementIntensity G x r` is nonnegative. -/
theorem levelIncrementIntensity_nonneg {G : Measure ℝ} {s : ℕ}
    (hs : 1 ≤ s) {x : Fin s → ℝ} (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩))
    (r : Fin s) : 0 ≤ levelIncrementIntensity G x r := by
  have hx_all : ∀ q : Fin s, 0 < cdf G (x q) := fun q ↦
    hx_pos.trans_le (monotone_cdf G (hx (Fin.mk_le_mk.mpr (by omega))))
  rw [levelIncrementIntensity_def]; split_ifs with hr
  · exact neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg G _) (cdf_le_one G _))
  · let r' : Fin s := ⟨r.1 - 1, by omega⟩
    have hle : cdf G (x r) ≤ cdf G (x r') := monotone_cdf G (hx (Fin.mk_le_mk.mpr (by omega)))
    linarith [Real.log_le_log (hx_all r) hle]

/-- Expected single-observation band hit rate `n * P(X_0 ∈ levelBandSet a b n x r)` converges to
`levelIncrementIntensity G x r`. -/
theorem tendsto_mul_probReal_mem_levelBandSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ} (h : IsStandardIIDMaxDomain P X μ G a b)
    {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ} (hx : Antitone x)
    (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩)) (r : Fin s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | X 0 ω ∈ levelBandSet a b n x r})
      atTop (𝓝 (levelIncrementIntensity G x r)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  have hx_all : ∀ q : Fin s, 0 < cdf G (x q) := fun q ↦
    hx_pos.trans_le (monotone_cdf G (hx (Fin.mk_le_mk.mpr (by omega))))
  obtain ⟨_, _, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  rw [levelIncrementIntensity_def]; split_ifs with hr
  · refine (tendsto_mul_one_sub_cdf_threshold h.maxDomain (hx_all r)).congr fun n ↦ ?_
    congr 1
    have hset : {ω | X 0 ω ∈ levelBandSet a b n x r} =
        (X 0 ⁻¹' Set.Iic (threshold a b n (x r)))ᶜ := by ext ω; simp [levelBandSet_def, hr]
    rw [hset, probReal_compl_eq_one_sub ((h.measurable 0) measurableSet_Iic), Measure.real_def,
      ← Measure.map_apply (h.measurable 0) measurableSet_Iic, (h.hasLaw 0).map_eq,
      ← Measure.real_def, ← cdf_eq_real]
  · let r' : Fin s := ⟨r.1 - 1, by omega⟩
    refine ((tendsto_mul_one_sub_cdf_threshold h.maxDomain (hx_all r)).sub
      (tendsto_mul_one_sub_cdf_threshold h.maxDomain (hx_all r'))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hle_u : threshold a b n (x r) ≤ threshold a b n (x r') :=
      threshold_mono_lb (inv_pos.mp (ha_inv_pos n hn1)) (hx (Fin.mk_le_mk.mpr (by omega)))
    have hset : {ω | X 0 ω ∈ levelBandSet a b n x r} =
        (X 0 ⁻¹' Set.Iic (threshold a b n (x r'))) \
          (X 0 ⁻¹' Set.Iic (threshold a b n (x r))) := by
      ext ω; simp [levelBandSet_def, hr, r', and_comm]
    rw [hset, measureReal_sdiff (preimage_mono (Set.Iic_subset_Iic.mpr hle_u))
        ((h.measurable 0) measurableSet_Iic),
      Measure.real_def, ← Measure.map_apply (h.measurable 0) measurableSet_Iic,
      (h.hasLaw 0).map_eq, ← Measure.real_def, ← cdf_eq_real,
      Measure.real_def, ← Measure.map_apply (h.measurable 0) measurableSet_Iic,
      (h.hasLaw 0).map_eq, ← Measure.real_def, ← cdf_eq_real]; ring

/-- Bounds `0 < ∏ exp (-g i) ≤ 1` when `0 ≤ g i`. -/
theorem finset_prod_exp_neg_bounds {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    0 < ∏ i ∈ s, Real.exp (-g i) ∧ ∏ i ∈ s, Real.exp (-g i) ≤ 1 := by
  classical
  refine ⟨Finset.prod_pos fun _ _ ↦ Real.exp_pos _, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have h1 : Real.exp (-g i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg i (Finset.mem_insert_self i S)))
    exact (mul_le_mul h1 (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) zero_le_one).trans_eq (one_mul _)

/-- Exponentially tilted pushforward probability measure `c⁻¹ • map proj (μ.withDensity w)`. -/
def tiltedMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (proj : α → β) (w : α → ℝ) (c : ℝ) : Measure β :=
  (ENNReal.ofReal c)⁻¹ • Measure.map proj (μ.withDensity (fun a ↦ ENNReal.ofReal (w a)))

/-- Unfolding lemma for `tiltedMap`. -/
theorem tiltedMap_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (proj : α → β) (w : α → ℝ) (c : ℝ) :
    tiltedMap μ proj w c =
      (ENNReal.ofReal c)⁻¹ • Measure.map proj (μ.withDensity (fun a ↦ ENNReal.ofReal (w a))) := rfl

/-- `tiltedMap` is a probability measure whenever `0 ≤ w ≤ 1` has integral `c > 0`. -/
theorem isProbabilityMeasure_tiltedMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {proj : α → β} (hproj : Measurable proj)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ a, 0 ≤ w a) (hw_le1 : ∀ a, w a ≤ 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_eq : (∫ a, w a ∂μ) = c) :
    IsProbabilityMeasure (tiltedMap μ proj w c) := ⟨by
  rw [tiltedMap_def, smul_apply, Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hw_meas.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn a)]; exact hw_le1 a))
      (ae_of_all _ hw_nn),
    hc_eq, smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne'
      ENNReal.ofReal_ne_top]⟩

/-- Integration identity for `tiltedMap` (`Real` codomain). -/
theorem integral_real_tiltedMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {proj : α → β} (hproj : Measurable proj)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ a, 0 ≤ w a)
    {c : ℝ} (hc_pos : 0 < c) {g : β → ℝ} (hg : Measurable g) :
    (∫ b, g b ∂tiltedMap μ proj w c) = c⁻¹ * ∫ a, w a * g (proj a) ∂μ := by
  rw [tiltedMap_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc_pos.le,
    integral_map hproj.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (hw_nn a)]

/-- Integration identity for `tiltedMap` (`Complex` codomain). -/
theorem integral_complex_tiltedMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {proj : α → β} (hproj : Measurable proj)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ a, 0 ≤ w a)
    {c : ℝ} (hc_pos : 0 < c) {g : β → ℂ} (hg : Measurable g) :
    (∫ b, g b ∂tiltedMap μ proj w c) = (c⁻¹ : ℝ) • ∫ a, w a • g (proj a) ∂μ := by
  rw [tiltedMap_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc_pos.le,
    integral_map hproj.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hw_nn a)]

private lemma integral_cons_e_cons {s : ℕ}
    (η : ProbabilityMeasure (Fin (s + 1) → LocallyFiniteMeasure ℝ))
    (f₀ : C_c(ℝ, ℝ)) (f' : Fin s → C_c(ℝ, ℝ)) :
    (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
      Real.exp (-∫ t, f₀ t ∂(p.1 : Measure ℝ)) *
        (∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(p.2 j : Measure ℝ)))
      ∂((η : Measure _).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ LocallyFiniteMeasure ℝ) 0))) =
    ∫ Δ : Fin (s + 1) → LocallyFiniteMeasure ℝ,
      ∏ r : Fin (s + 1),
        Real.exp (-∫ t, (Fin.cons (α := fun _ ↦ C_c(ℝ, ℝ)) f₀ f' r) t ∂(Δ r : Measure ℝ))
      ∂(η : Measure _) := by
  let e_cons := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ LocallyFiniteMeasure ℝ) 0
  let g₀ : LocallyFiniteMeasure ℝ → ℝ := fun ξ ↦ Real.exp (-∫ t, f₀ t ∂(ξ : Measure ℝ))
  let w : (Fin s → LocallyFiniteMeasure ℝ) → ℝ := fun Δ' ↦
    ∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(Δ' j : Measure ℝ))
  have hg₀_m : Measurable g₀ := Real.continuous_exp.measurable.comp
    (LocallyFiniteMeasure.continuous_integral f₀).measurable.neg
  have hw_m : Measurable w := Finset.measurable_fun_prod Finset.univ fun j _ ↦
    Real.continuous_exp.measurable.comp
      ((LocallyFiniteMeasure.continuous_integral (f' j)).measurable.comp
        (measurable_pi_apply j)).neg
  let phi : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) → ℝ :=
    fun q ↦ g₀ q.1 * w q.2
  have hphi_m : Measurable phi := (hg₀_m.comp measurable_fst).mul (hw_m.comp measurable_snd)
  change ∫ p, phi p ∂((η : Measure _).map e_cons) = _
  rw [integral_map e_cons.measurable.aemeasurable hphi_m.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun Δ ↦ ?_)
  dsimp only [phi, g₀, w, e_cons, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
    Equiv.coe_fn_symm_mk]
  rw [Fin.prod_univ_succ]; simp [Fin.tail_def]

private def tiltedProbMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) {proj : α → β} (hproj : Measurable proj)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ a, 0 ≤ w a) (hw_le1 : ∀ a, w a ≤ 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_eq : (∫ a, w a ∂(μ : Measure α)) = c) :
    ProbabilityMeasure β :=
  ⟨tiltedMap (μ : Measure α) proj w c,
    isProbabilityMeasure_tiltedMap (μ : Measure α) hproj hw_meas hw_nn hw_le1 hc_pos hc_eq⟩

private lemma tiltedProbMeasure_coe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) {proj : α → β} (hproj : Measurable proj)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ a, 0 ≤ w a) (hw_le1 : ∀ a, w a ≤ 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_eq : (∫ a, w a ∂(μ : Measure α)) = c) :
    ((tiltedProbMeasure μ hproj hw_meas hw_nn hw_le1 hc_pos hc_eq :
      ProbabilityMeasure β) : Measure β) = tiltedMap (μ : Measure α) proj w c := rfl

private lemma integral_snd_tilted_eq_of_laplace {s : ℕ}
    (ν₁ ν₂ : ProbabilityMeasure (LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ)))
    (A : Set (LocallyFiniteMeasure ℝ)) (hA : MeasurableSet A)
    (w : (Fin s → LocallyFiniteMeasure ℝ) → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ Δ', 0 < w Δ') (hw_le1 : ∀ Δ', w Δ' ≤ 1)
    (hc_eq : (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        w p.2 ∂(ν₁ : Measure _)) =
      ∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ), w p.2 ∂(ν₂ : Measure _))
    (hf_eq : ∀ f₀ : C_c(ℝ, ℝ), (∀ t, 0 ≤ f₀ t) →
      (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        Real.exp (-∫ t, f₀ t ∂(p.1 : Measure ℝ)) * w p.2 ∂(ν₁ : Measure _)) =
      (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        Real.exp (-∫ t, f₀ t ∂(p.1 : Measure ℝ)) * w p.2 ∂(ν₂ : Measure _))) :
    (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        A.indicator (fun _ ↦ (1 : ℝ)) p.1 * w p.2 ∂(ν₁ : Measure _)) =
      ∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        A.indicator (fun _ ↦ (1 : ℝ)) p.1 * w p.2 ∂(ν₂ : Measure _) := by
  let c : ℝ := ∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
    w p.2 ∂(ν₁ : Measure _)
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [integral_pos_iff_support_of_nonneg
      (fun p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) ↦ (hw_pos p.2).le)
      (Integrable.of_bound (hw_meas.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (hw_pos p.2)]; exact hw_le1 p.2))]
    have hsupp : Function.support (fun p : LocallyFiniteMeasure ℝ ×
        (Fin s → LocallyFiniteMeasure ℝ) ↦ w p.2) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun p ↦ (hw_pos p.2).ne'
    rw [hsupp]; simp
  let m₁ := tiltedProbMeasure ν₁ measurable_fst (hw_meas.comp measurable_snd)
    (fun p ↦ (hw_pos p.2).le) (fun p ↦ hw_le1 p.2) hc_pos rfl
  let m₂ := tiltedProbMeasure ν₂ measurable_fst (hw_meas.comp measurable_snd)
    (fun p ↦ (hw_pos p.2).le) (fun p ↦ hw_le1 p.2) hc_pos hc_eq.symm
  have hμ_eq : m₁ = m₂ := by
    have hm₁ : IsProbabilityMeasure (m₁ : Measure (LocallyFiniteMeasure ℝ)) := m₁.prop
    have hm₂ : IsProbabilityMeasure (m₂ : Measure (LocallyFiniteMeasure ℝ)) := m₂.prop
    have hmap : ProbabilityMeasure.map m₁ id = ProbabilityMeasure.map m₂ id :=
      (ProbabilityTheory.probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
        (P₁ := (m₁ : Measure (LocallyFiniteMeasure ℝ)))
        (P₂ := (m₂ : Measure (LocallyFiniteMeasure ℝ)))
        measurable_id measurable_id).mpr fun f₀ hf₀ ↦ by
          have hf₀_m : Measurable fun ξ : LocallyFiniteMeasure ℝ ↦
              Real.exp (-∫ t, f₀ t ∂(ξ : Measure ℝ)) :=
            Real.continuous_exp.measurable.comp
              (LocallyFiniteMeasure.continuous_integral f₀).measurable.neg
          change ∫ ξ : LocallyFiniteMeasure ℝ, Real.exp (-∫ t, f₀ t ∂(ξ : Measure ℝ))
              ∂(m₁ : Measure (LocallyFiniteMeasure ℝ)) =
            ∫ ξ : LocallyFiniteMeasure ℝ, Real.exp (-∫ t, f₀ t ∂(ξ : Measure ℝ))
              ∂(m₂ : Measure (LocallyFiniteMeasure ℝ))
          rw [tiltedProbMeasure_coe, tiltedProbMeasure_coe,
            integral_real_tiltedMap _ measurable_fst (hw_meas.comp measurable_snd)
              (fun p ↦ (hw_pos p.2).le) hc_pos hf₀_m,
            integral_real_tiltedMap _ measurable_fst (hw_meas.comp measurable_snd)
              (fun p ↦ (hw_pos p.2).le) hc_pos hf₀_m]
          have h1 := hf_eq f₀ hf₀
          simp_rw [show ∀ a : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
              Real.exp (-∫ t, f₀ t ∂(a.1 : Measure ℝ)) * w a.2 =
            (w ∘ Prod.snd) a * Real.exp (-∫ t, f₀ t ∂(a.1 : Measure ℝ)) by
              intro a; exact mul_comm _ _] at h1
          exact congrArg (c⁻¹ * ·) h1
    have hid : ∀ m : ProbabilityMeasure (LocallyFiniteMeasure ℝ),
        m = ProbabilityMeasure.map m id := fun m ↦ Subtype.ext Measure.map_id.symm
    rw [hid m₁, hid m₂]; exact hmap
  have hA_meas := congrArg (fun m : ProbabilityMeasure (LocallyFiniteMeasure ℝ) ↦
    (m : Measure _) A) hμ_eq
  rw [tiltedProbMeasure_coe, tiltedProbMeasure_coe,
    tiltedMap_def, tiltedMap_def, smul_apply, smul_apply,
    Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA,
    withDensity_apply _ (measurable_fst hA), withDensity_apply _ (measurable_fst hA),
    smul_eq_mul, smul_eq_mul, ENNReal.mul_right_inj
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc_pos).ne')] at hA_meas
  simp only [Function.comp_apply] at hA_meas
  have h_ind_eq : ∀ (ν : ProbabilityMeasure
      (LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ))),
      ENNReal.ofReal (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        A.indicator (fun _ ↦ (1 : ℝ)) p.1 * w p.2 ∂(ν : Measure _)) =
      ∫⁻ p in Prod.fst ⁻¹' A, ENNReal.ofReal (w p.2) ∂(ν : Measure _) := fun ν ↦ by
    let g_ind : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) → ℝ :=
      fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.1 * w p.2
    have h_nn : ∀ p, 0 ≤ g_ind p := fun p ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hw_pos p.2).le
    have hg_int : Integrable g_ind (ν : Measure _) :=
      Integrable.of_bound ((measurable_const.indicator hA).comp measurable_fst |>.mul
        (hw_meas.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h_nn p)]
        dsimp only [g_ind]; by_cases hp : p.1 ∈ A <;> simp [hp, hw_le1 p.2])
    change ENNReal.ofReal (∫ p, g_ind p ∂(ν : Measure _)) = _
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ h_nn),
      ← lintegral_indicator (measurable_fst hA)]
    refine lintegral_congr fun p ↦ ?_
    dsimp only [g_ind]; by_cases hp : p.1 ∈ A <;> simp [hp]
  rw [← h_ind_eq ν₁, ← h_ind_eq ν₂] at hA_meas
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hw_pos p.2).le)
    (integral_nonneg fun p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hw_pos p.2).le)).mp hA_meas

private lemma measure_prod_eq_of_tilted_snd_eq {s : ℕ}
    (ν₁ ν₂ : ProbabilityMeasure (LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ)))
    (A : Set (LocallyFiniteMeasure ℝ)) (hA : MeasurableSet A)
    (B : Set (Fin s → LocallyFiniteMeasure ℝ)) (hB : MeasurableSet B)
    (h_ih : ∀ (η₁ η₂ : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ)),
      (∀ f : Fin s → C_c(ℝ, ℝ), (∀ r t, 0 ≤ f r t) →
        (∫ Δ : Fin s → LocallyFiniteMeasure ℝ,
          ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(Δ r : Measure ℝ)) ∂(η₁ : Measure _)) =
        ∫ Δ : Fin s → LocallyFiniteMeasure ℝ,
          ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(Δ r : Measure ℝ)) ∂(η₂ : Measure _)) →
      η₁ = η₂)
    (hA_univ : ν₁.toMeasure (A ×ˢ Set.univ) = ν₂.toMeasure (A ×ˢ Set.univ))
    (h_tilt : ∀ f' : Fin s → C_c(ℝ, ℝ), (∀ j t, 0 ≤ f' j t) →
      (∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        A.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(p.2 j : Measure ℝ))) ∂(ν₁ : Measure _)) =
      ∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
        A.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(p.2 j : Measure ℝ))) ∂(ν₂ : Measure _)) :
    ν₁.toMeasure (A ×ˢ B) = ν₂.toMeasure (A ×ˢ B) := by
  by_cases hA0 : ν₁.toMeasure (A ×ˢ Set.univ) = 0
  · have hA0' : ν₂.toMeasure (A ×ˢ Set.univ) = 0 := hA_univ ▸ hA0
    rw [measure_mono_null (Set.prod_mono_right (Set.subset_univ B)) hA0,
      measure_mono_null (Set.prod_mono_right (Set.subset_univ B)) hA0']
  · have hA_pos : 0 < (ν₁.toMeasure (A ×ˢ Set.univ)).toReal :=
      ENNReal.toReal_pos hA0 (measure_ne_top ν₁.toMeasure _)
    let pA : ℝ := (ν₁.toMeasure (A ×ˢ Set.univ)).toReal
    let wA : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) → ℝ :=
      fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.1
    have hwA_meas : Measurable wA := (measurable_const.indicator hA).comp measurable_fst
    have hwA_nn : ∀ p, 0 ≤ wA p := fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hwA_le1 : ∀ p, wA p ≤ 1 := fun p ↦ by
      by_cases hp : p.1 ∈ A <;> simp [wA, hp]
    have hwA_int : ∀ (ν : ProbabilityMeasure (LocallyFiniteMeasure ℝ ×
        (Fin s → LocallyFiniteMeasure ℝ))),
        ν.toMeasure (A ×ˢ Set.univ) = ENNReal.ofReal pA →
          (∫ p, wA p ∂(ν : Measure _)) = pA := fun ν hνA ↦ by
      have hwA_rw : wA = (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext p; by_cases hp : p.1 ∈ A <;> simp [wA, hp]
      rw [hwA_rw, integral_indicator_const (1 : ℝ) (measurable_fst hA), smul_eq_mul,
        mul_one, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) by
          ext p; simp,
        Measure.real_def, show (ν : Measure _) = ν.toMeasure from rfl,
        hνA, ENNReal.toReal_ofReal hA_pos.le]
    let γ₁ := tiltedProbMeasure ν₁ measurable_snd hwA_meas hwA_nn hwA_le1 hA_pos
      (hwA_int ν₁ (ENNReal.ofReal_toReal (measure_ne_top ν₁.toMeasure _)).symm)
    let γ₂ := tiltedProbMeasure ν₂ measurable_snd hwA_meas hwA_nn hwA_le1 hA_pos
      (hwA_int ν₂ (hA_univ ▸ (ENNReal.ofReal_toReal (measure_ne_top ν₁.toMeasure _)).symm))
    have hγ_eq : γ₁ = γ₂ := by
      refine h_ih γ₁ γ₂ fun f' hf' ↦ ?_
      have hf'_m : Measurable fun Δ' : Fin s → LocallyFiniteMeasure ℝ ↦
          ∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(Δ' j : Measure ℝ)) :=
        Finset.measurable_fun_prod Finset.univ fun j _ ↦
          Real.continuous_exp.measurable.comp
            ((LocallyFiniteMeasure.continuous_integral (f' j)).measurable.comp
              (measurable_pi_apply j)).neg
      rw [tiltedProbMeasure_coe, tiltedProbMeasure_coe,
        integral_real_tiltedMap _ measurable_snd hwA_meas hwA_nn hA_pos hf'_m,
        integral_real_tiltedMap _ measurable_snd hwA_meas hwA_nn hA_pos hf'_m]
      exact congrArg (pA⁻¹ * ·) (h_tilt f' hf')
    have hB_meas := congrArg (fun m : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ) ↦
      (m : Measure _) B) hγ_eq
    rw [tiltedProbMeasure_coe, tiltedProbMeasure_coe,
      tiltedMap_def, tiltedMap_def, smul_apply, smul_apply,
      Measure.map_apply measurable_snd hB, Measure.map_apply measurable_snd hB,
      withDensity_apply _ (measurable_snd hB), withDensity_apply _ (measurable_snd hB),
      smul_eq_mul, smul_eq_mul, ENNReal.mul_right_inj
        (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA_pos).ne')] at hB_meas
    have h_indB : ∀ (ν : ProbabilityMeasure _),
        (∫⁻ p in Prod.snd ⁻¹' B, ENNReal.ofReal (wA p) ∂(ν : Measure _)) =
        ν.toMeasure (A ×ˢ B) := fun ν ↦ by
      have h_eq_ind : (fun p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) ↦
          ENNReal.ofReal (wA p)) = (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext p; by_cases hp : p.1 ∈ A <;> simp [wA, hp]
      rw [h_eq_ind, lintegral_indicator_const (measurable_fst hA), one_mul,
        Measure.restrict_apply (measurable_fst hA)]
      congr 1
    rwa [h_indB ν₁, h_indB ν₂] at hB_meas

/-- Product Laplace uniqueness on `Fin s → LocallyFiniteMeasure ℝ`: two probability laws
having identical expectations for all products `∏ r, exp (-∫ f_r dΔ_r)` (`0 ≤ f_r ∈ C_c`) are
equal. -/
theorem pi_measure_eq_of_forall_laplace_prod :
    ∀ (s : ℕ) (η₁ η₂ : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ)),
    (∀ f : Fin s → C_c(ℝ, ℝ), (∀ r t, 0 ≤ f r t) →
      (∫ Δ : Fin s → LocallyFiniteMeasure ℝ,
        ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(Δ r : Measure ℝ))
        ∂(η₁ : Measure (Fin s → LocallyFiniteMeasure ℝ))) =
      ∫ Δ : Fin s → LocallyFiniteMeasure ℝ,
        ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(Δ r : Measure ℝ))
        ∂(η₂ : Measure (Fin s → LocallyFiniteMeasure ℝ))) →
    η₁ = η₂
  | 0, η₁, η₂, _ => Subtype.ext (Measure.ext fun A _ ↦ by
      rcases Set.eq_empty_or_nonempty A with rfl | ⟨Δ, hΔ⟩
      · simp
      · have hA : A = Set.univ := Set.eq_univ_of_forall fun Δ' ↦ Subsingleton.elim Δ' Δ ▸ hΔ
        simp [hA])
  | s + 1, η₁, η₂, hlap => by
      let e_cons : (Fin (s + 1) → LocallyFiniteMeasure ℝ) ≃ᵐ
          LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ LocallyFiniteMeasure ℝ) 0
      let ν₁ : ProbabilityMeasure (LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ)) :=
        ProbabilityMeasure.map η₁ e_cons
      let ν₂ : ProbabilityMeasure (LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ)) :=
        ProbabilityMeasure.map η₂ e_cons
      have hν_eq : ν₁ = ν₂ := by
        apply ProbabilityMeasure.toMeasure_injective
        refine Measure.ext_prod fun {A B} hA hB ↦ ?_
        have h_tilt : ∀ (f' : Fin s → C_c(ℝ, ℝ)), (∀ j t, 0 ≤ f' j t) →
            ∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
              A.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(p.2 j : Measure ℝ)))
              ∂(ν₁ : Measure _) =
            ∫ p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ),
              A.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(p.2 j : Measure ℝ)))
              ∂(ν₂ : Measure _) := by
          intro f' hf'
          let w : (Fin s → LocallyFiniteMeasure ℝ) → ℝ := fun Δ' ↦
            ∏ j : Fin s, Real.exp (-∫ t, f' j t ∂(Δ' j : Measure ℝ))
          have hw_meas : Measurable w :=
            Finset.measurable_fun_prod Finset.univ fun j _ ↦
              Real.continuous_exp.measurable.comp
                ((LocallyFiniteMeasure.continuous_integral (f' j)).measurable.comp
                  (measurable_pi_apply j)).neg
          have hw_bds : ∀ Δ', 0 < w Δ' ∧ w Δ' ≤ 1 := fun Δ' ↦
            finset_prod_exp_neg_bounds Finset.univ fun j _ ↦ integral_nonneg (hf' j)
          refine integral_snd_tilted_eq_of_laplace ν₁ ν₂ A hA w hw_meas
            (fun Δ' ↦ (hw_bds Δ').1) (fun Δ' ↦ (hw_bds Δ').2) ?_ (fun f₀ hf₀ ↦ ?_)
          · have h0 := hlap (Fin.cons (α := fun _ ↦ C_c(ℝ, ℝ)) 0 f')
              (fun r ↦ Fin.cases (fun _ ↦ le_rfl) hf' r)
            have h1 := integral_cons_e_cons η₁ 0 f'
            have h2 := integral_cons_e_cons η₂ 0 f'
            simp only [CompactlySupportedContinuousMap.zero_apply, integral_zero, neg_zero,
              Real.exp_zero, one_mul] at h1 h2
            change ∫ p, w p.2 ∂((η₁ : Measure _).map e_cons) =
              ∫ p, w p.2 ∂((η₂ : Measure _).map e_cons)
            rw [h1, h2]; exact h0
          · have h1 := integral_cons_e_cons η₁ f₀ f'
            have h2 := integral_cons_e_cons η₂ f₀ f'
            change ∫ p, Real.exp (-∫ t, f₀ t ∂(p.1 : Measure ℝ)) * w p.2
                ∂((η₁ : Measure _).map e_cons) =
              ∫ p, Real.exp (-∫ t, f₀ t ∂(p.1 : Measure ℝ)) * w p.2
                ∂((η₂ : Measure _).map e_cons)
            rw [h1, h2]
            exact hlap (Fin.cons (α := fun _ ↦ C_c(ℝ, ℝ)) f₀ f') (fun r ↦ Fin.cases hf₀ hf' r)
        have hA_univ : ν₁.toMeasure (A ×ˢ Set.univ) = ν₂.toMeasure (A ×ˢ Set.univ) := by
          have h0 := h_tilt (fun _ ↦ 0) (fun _ _ ↦ le_rfl)
          simp only [CompactlySupportedContinuousMap.zero_apply, integral_zero, neg_zero,
            Real.exp_zero, Finset.prod_const_one, mul_one] at h0
          have hind_rw : (fun p : LocallyFiniteMeasure ℝ × (Fin s → LocallyFiniteMeasure ℝ) ↦
                A.indicator (fun _ ↦ (1 : ℝ)) p.1) =
              (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
            ext p; by_cases hp : p.1 ∈ A <;> simp [hp]
          simp_rw [hind_rw, integral_indicator_const (1 : ℝ) (measurable_fst hA), smul_eq_mul,
            mul_one, Measure.real_def] at h0
          have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) := by
            ext p; simp
          rw [hpre] at h0
          exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁.toMeasure _)
            (measure_ne_top ν₂.toMeasure _)).mp h0)
        exact measure_prod_eq_of_tilted_snd_eq ν₁ ν₂ A hA B hB
          (pi_measure_eq_of_forall_laplace_prod s) hA_univ h_tilt
      have h1 : η₁ = ProbabilityMeasure.map ν₁ e_cons.symm := Subtype.ext <| by
        change (η₁ : Measure _) = ((η₁ : Measure _).map e_cons).map e_cons.symm
        rw [Measure.map_map e_cons.symm.measurable e_cons.measurable]; simp
      have h2 : η₂ = ProbabilityMeasure.map ν₂ e_cons.symm := Subtype.ext <| by
        change (η₂ : Measure _) = ((η₂ : Measure _).map e_cons).map e_cons.symm
        rw [Measure.map_map e_cons.symm.measurable e_cons.measurable]; simp
      rw [h1, h2, hν_eq]

end Papers.arxiv_2312_09499
