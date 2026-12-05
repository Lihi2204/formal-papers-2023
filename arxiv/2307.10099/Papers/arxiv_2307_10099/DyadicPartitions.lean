module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10099.UnitCube
import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale

/-! # Nested Partitions, Multiresolution Wasserstein Bound, and Dyadic Partitions

This module formalizes Definitions 1–2, Result 3.1, Lemma 1, and Equation (B.1) of
`arXiv:2307.10099v1` under standard Lean axioms:

- `IsSetPartition`, `IsPartitionRefinement`, `IsNestedPartitionSeq`, and `partitionResolution`:
  set partitions, refinements, nested sequences of partitions (Definition 1), and partition
  resolution $\mathrm{Res}(\mathcal{S}) = \max_{S \in \mathcal{S}} \mathrm{diam}(S)$
  (Definition 2).
- `wassersteinMultiRes` and `wassersteinMultiRes_unitCube`: the multiresolution Wasserstein
  upper bound (Result 3.1, adapted Lemma 6 of Singh and Póczos 2018), obtained from
  `MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition'`.
- `dyadicCell`, `dyadicPartition`, `dyadicParent`, `dyadicAncestor`, `dyadicSubIndices`, and
  `nestedPartitionDetails`: dyadic partitions $\mathcal{S}_k$ of $[0, 1)^d$, exact resolution
  $d^{1/p} 2^{-k}$, nesting, uniqueness, and sub-index partitions $I_{S, k, n}$ (Lemma 1).
- `wassersteinDist_rpow_le_dyadicPartition` and `wassersteinDist_rpow_le_dyadic`: the specialized
  dyadic multiresolution Wasserstein upper bound on $([0, 1)^d, \|\cdot\|_p)$ (Equation (B.1)).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Set Partitions, Refinements, Nested Sequences, and Resolution -/

/-- A family `S` of subsets of `Ω` is a partition of `Ω` if every member is nonempty, the members
are pairwise disjoint, and their union is `Set.univ`. -/
def IsSetPartition {Ω : Type*} (S : Set (Set Ω)) : Prop :=
  (∀ A ∈ S, A.Nonempty) ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ

/-- Unapplied definitional characterization of `IsSetPartition`. -/
theorem isSetPartition_def {Ω : Type*} (S : Set (Set Ω)) :
    IsSetPartition S =
      ((∀ A ∈ S, A.Nonempty) ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ) := by
  rfl

/-- Equivalence characterizing `IsSetPartition`. -/
@[simp]
theorem isSetPartition_iff {Ω : Type*} (S : Set (Set Ω)) :
    IsSetPartition S ↔
      (∀ A ∈ S, A.Nonempty) ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ := by
  rfl

/-- A partition `T` is a refinement of `S` if every member of `T` is contained in some member of
`S` (`4ddim_bayes_hist.tex:203`, `\label{def: nested partition}`). -/
def IsPartitionRefinement {Ω : Type*} (S T : Set (Set Ω)) : Prop :=
  ∀ T' ∈ T, ∃ S' ∈ S, T' ⊆ S'

/-- Unapplied definitional characterization of `IsPartitionRefinement`. -/
theorem isPartitionRefinement_def {Ω : Type*} (S T : Set (Set Ω)) :
    IsPartitionRefinement S T = (∀ T' ∈ T, ∃ S' ∈ S, T' ⊆ S') := by
  rfl

/-- Equivalence characterizing `IsPartitionRefinement`. -/
@[simp]
theorem isPartitionRefinement_iff {Ω : Type*} (S T : Set (Set Ω)) :
    IsPartitionRefinement S T ↔ ∀ T' ∈ T, ∃ S' ∈ S, T' ⊆ S' := by
  rfl

/-- A finite sequence `{S k}_{k=0}^K` of subsets of `Set Ω` is a nested sequence of partitions if
each `S k` (`k ≤ K`) is a partition of `Ω` and `S (k + 1)` refines `S k` for every `k < K`
(`4ddim_bayes_hist.tex:203`, `\label{def: nested partition}`). -/
def IsNestedPartitionSeq {Ω : Type*} (K : ℕ) (S : ℕ → Set (Set Ω)) : Prop :=
  (∀ k ≤ K, IsSetPartition (S k)) ∧ ∀ k < K, IsPartitionRefinement (S k) (S (k + 1))

/-- Unapplied definitional characterization of `IsNestedPartitionSeq`. -/
theorem isNestedPartitionSeq_def {Ω : Type*} (K : ℕ) (S : ℕ → Set (Set Ω)) :
    IsNestedPartitionSeq K S =
      ((∀ k ≤ K, IsSetPartition (S k)) ∧ ∀ k < K, IsPartitionRefinement (S k) (S (k + 1))) := by
  rfl

/-- Equivalence characterizing `IsNestedPartitionSeq`. -/
theorem isNestedPartitionSeq_iff {Ω : Type*} (K : ℕ) (S : ℕ → Set (Set Ω)) :
    IsNestedPartitionSeq K S ↔
      (∀ k ≤ K, IsSetPartition (S k)) ∧ ∀ k < K, IsPartitionRefinement (S k) (S (k + 1)) := by
  rfl

/-- Resolution $\mathrm{Res}(\mathcal{S}) = \max_{A \in \mathcal{S}} \mathrm{diam}(A)$ of a finite
collection of sets in a pseudometric space (`4ddim_bayes_hist.tex:206-208`,
`\label{def: partition resolution}`), returning `0` when `S` is empty. -/
def partitionResolution {Ω : Type*} [PseudoMetricSpace Ω] (S : Finset (Set Ω)) : ℝ :=
  sSup (Metric.diam '' (S : Set (Set Ω)))

/-- Unapplied definition of `partitionResolution`. -/
theorem partitionResolution_def {Ω : Type*} [PseudoMetricSpace Ω] (S : Finset (Set Ω)) :
    partitionResolution S = sSup (Metric.diam '' (S : Set (Set Ω))) := by
  rfl

/-- The resolution of the empty collection is `0`. -/
@[simp]
theorem partitionResolution_empty {Ω : Type*} [PseudoMetricSpace Ω] :
    partitionResolution (∅ : Finset (Set Ω)) = 0 := by
  simp [partitionResolution_def]

/-- The resolution of any finite collection of sets is nonnegative. -/
theorem partitionResolution_nonneg {Ω : Type*} [PseudoMetricSpace Ω] (S : Finset (Set Ω)) :
    0 ≤ partitionResolution S := by
  rw [partitionResolution_def]
  exact Real.sSup_nonneg fun r hr ↦ by
    rcases hr with ⟨A, _, rfl⟩
    exact Metric.diam_nonneg

/-- Every member of `S` has diameter at most `partitionResolution S`. -/
theorem diam_le_partitionResolution {Ω : Type*} [PseudoMetricSpace Ω] {S : Finset (Set Ω)}
    {A : Set Ω} (hA : A ∈ S) :
    Metric.diam A ≤ partitionResolution S := by
  rw [partitionResolution_def]
  have hbdd : BddAbove (Metric.diam '' (S : Set (Set Ω))) :=
    (S.finite_toSet.image Metric.diam).bddAbove
  exact le_csSup hbdd ⟨A, hA, rfl⟩

/-- Upper bound criterion for `partitionResolution`. -/
theorem partitionResolution_le {Ω : Type*} [PseudoMetricSpace Ω] {S : Finset (Set Ω)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ A ∈ S, Metric.diam A ≤ c) :
    partitionResolution S ≤ c := by
  rw [partitionResolution_def]
  exact Real.sSup_le (fun r hr ↦ by rcases hr with ⟨A, hA, rfl⟩; exact h A hA) hc

/-- If `S` is nonempty and every member has the same diameter `c`, then
`partitionResolution S = c`. -/
theorem partitionResolution_eq_const {Ω : Type*} [PseudoMetricSpace Ω] {S : Finset (Set Ω)}
    (hS : S.Nonempty) {c : ℝ} (h : ∀ A ∈ S, Metric.diam A = c) :
    partitionResolution S = c := by
  obtain ⟨A₀, hA₀⟩ := hS
  have hc : 0 ≤ c := h A₀ hA₀ ▸ Metric.diam_nonneg
  exact le_antisymm (partitionResolution_le hc fun A hA ↦ (h A hA).le)
    ((h A₀ hA₀) ▸ diam_le_partitionResolution hA₀)

/-- The resolution of a singleton collection `{A}` equals `Metric.diam A`. -/
@[simp]
theorem partitionResolution_singleton {Ω : Type*} [PseudoMetricSpace Ω] (A : Set Ω) :
    partitionResolution ({A} : Finset (Set Ω)) = Metric.diam A :=
  partitionResolution_eq_const (Finset.singleton_nonempty A) fun B hB ↦ by
    rw [Finset.mem_singleton.mp hB]

/-- In a bounded pseudometric space, the extended diameter of every member of `S` is bounded by
`ENNReal.ofReal (partitionResolution S)`. -/
theorem ediam_le_ofReal_partitionResolution {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    {S : Finset (Set Ω)} {A : Set Ω} (hA : A ∈ S) :
    Metric.ediam A ≤ ENNReal.ofReal (partitionResolution S) := by
  have hfin : Metric.ediam A ≠ ∞ := (Bornology.IsBounded.all A).ediam_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (diam_le_partitionResolution hA)

/-! ### 2. Multiresolution Wasserstein Upper Bound (Result 3.1) -/

private lemma isMultiscalePartition_of_nestedFinset
    {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω] [MeasurableSpace Ω]
    (K : ℕ) (S : ℕ → Finset (Set Ω))
    (hS0 : S 0 = {Set.univ})
    (hmeas : ∀ k ≤ K, ∀ A ∈ S k, MeasurableSet A)
    (hnested : IsNestedPartitionSeq K (fun k ↦ (S k : Set (Set Ω)))) :
    MeasureTheory.IsMultiscalePartition K
      (fun k ↦ {A : Set Ω // A ∈ S k})
      (fun _ i ↦ i.1)
      (fun k ↦ partitionResolution (S k)) where
  measurable_cell k hk i := hmeas k hk i.1 i.2
  pairwise_disjoint k hk := by
    intro i j hij
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    exact (hnested.1 k hk).2.1 i.2 j.2 hne
  iUnion_eq_univ k hk := by
    have hU : (⋃ i : {A : Set Ω // A ∈ S k}, i.1) = ⋃₀ (S k : Set (Set Ω)) := by
      ext x
      simp
    rw [hU]
    exact (hnested.1 k hk).2.2
  level_zero_unique := by
    refine ⟨⟨⟨⟨Set.univ, by simp [hS0]⟩⟩, fun i ↦ Subtype.ext ?_⟩⟩
    simpa [hS0] using i.2
  r_nonneg k _ := partitionResolution_nonneg (S k)
  diam_le k _ i := ediam_le_ofReal_partitionResolution i.2
  nested k hk i j := by
    obtain ⟨A, hA, hiA⟩ := hnested.2 k hk i.1 i.2
    by_cases hAj : A = j.1
    · exact Or.inl (hAj ▸ hiA)
    · have hdisj : Disjoint A j.1 := (hnested.1 k (Nat.le_of_lt hk)).2.1 hA j.2 hAj
      exact Or.inr (hdisj.mono_left hiA)

/-- **Result 3.1 (explicit `edist` measurability)**: Multiresolution Wasserstein upper bound
(`4ddim_bayes_hist.tex:211-217`, `\label{wassersteinMultiRes}`, adapted Lemma 6 of Singh and
Póczos 2018) on any bounded pseudometric measurable space with jointly measurable `edist`. -/
theorem wassersteinMultiRes_of_measurable_edist
    {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω] [MeasurableSpace Ω]
    (hd : Measurable fun z : Ω × Ω ↦ edist z.1 z.2)
    (K : ℕ) (S : ℕ → Finset (Set Ω))
    (hS0 : S 0 = {Set.univ})
    (hmeas : ∀ k ≤ K, ∀ A ∈ S k, MeasurableSet A)
    (hnested : IsNestedPartitionSeq K (fun k ↦ (S k : Set (Set Ω))))
    {v : ℝ} (hv : 1 ≤ v)
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist (ENNReal.ofReal v) μ ν).toReal ^ v ≤
      partitionResolution (S K) ^ v +
        ∑ k ∈ Finset.Icc 1 K,
          partitionResolution (S (k - 1)) ^ v *
            ∑ A ∈ S k, |(μ A).toReal - (ν A).toReal| := by
  have hP := isMultiscalePartition_of_nestedFinset K S hS0 hmeas hnested
  have hmass : μ Set.univ = ν Set.univ := by simp
  have hbound := MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition'
    hd (zero_lt_one.trans_le hv) hmass hP
  refine hbound.trans_eq ?_
  rw [measure_univ, ENNReal.toReal_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Finset.sum_coe_sort (S k) (fun A ↦ |(μ A).toReal - (ν A).toReal|)

/-- **Result 3.1**: Multiresolution Wasserstein upper bound (`4ddim_bayes_hist.tex:211-217`,
`\label{wassersteinMultiRes}`, adapted Lemma 6 of Singh and Póczos 2018) for probability measures
on any second-countable bounded Borel pseudometric space. -/
theorem wassersteinMultiRes
    {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω]
    (K : ℕ) (S : ℕ → Finset (Set Ω))
    (hS0 : S 0 = {Set.univ})
    (hmeas : ∀ k ≤ K, ∀ A ∈ S k, MeasurableSet A)
    (hnested : IsNestedPartitionSeq K (fun k ↦ (S k : Set (Set Ω))))
    {v : ℝ} (hv : 1 ≤ v)
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist (ENNReal.ofReal v) μ ν).toReal ^ v ≤
      partitionResolution (S K) ^ v +
        ∑ k ∈ Finset.Icc 1 K,
          partitionResolution (S (k - 1)) ^ v *
            ∑ A ∈ S k, |(μ A).toReal - (ν A).toReal| :=
  wassersteinMultiRes_of_measurable_edist continuous_edist.measurable K S hS0 hmeas hnested hv μ ν

/-- Specialization of Result 3.1 (`wassersteinMultiRes`) to `UnitCube d p` and
`wassersteinDist d p v`. -/
theorem wassersteinMultiRes_unitCube
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : ℕ) (S : ℕ → Finset (Set (UnitCube d p)))
    (hS0 : S 0 = {Set.univ})
    (hmeas : ∀ k ≤ K, ∀ A ∈ S k, MeasurableSet A)
    (hnested : IsNestedPartitionSeq K (fun k ↦ (S k : Set (Set (UnitCube d p)))))
    {v : ℝ} (hv : 1 ≤ v)
    (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν ^ v ≤
      partitionResolution (S K) ^ v +
        ∑ k ∈ Finset.Icc 1 K,
          partitionResolution (S (k - 1)) ^ v *
            ∑ A ∈ S k,
              |((μ : Measure (UnitCube d p)) A).toReal -
                ((ν : Measure (UnitCube d p)) A).toReal| := by
  rw [wassersteinDist_def]
  exact wassersteinMultiRes K S hS0 hmeas hnested hv
    (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p))

/-! ### 3. Dyadic Partitions of $[0, 1)^d$ and Lemma 1 (`nestedPartitionDetails`) -/

/-- Level-`k` dyadic cell $A_{\mathbf{j}, 2^k} \subseteq [0, 1)^d$ (`appendix.tex:36`). -/
def dyadicCell (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (j : GridIdx d (2 ^ k)) : Set (UnitCube d p) :=
  gridCell d p (2 ^ k) j

/-- Unapplied definition of `dyadicCell`. -/
theorem dyadicCell_def (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    dyadicCell d p k = gridCell d p (2 ^ k) := by
  rfl

/-- Applied equality between `dyadicCell` and `gridCell`. -/
theorem dyadicCell_eq_gridCell (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (j : GridIdx d (2 ^ k)) :
    dyadicCell d p k j = gridCell d p (2 ^ k) j := by
  rfl

/-- Coordinatewise membership characterization of `dyadicCell`. -/
@[simp]
theorem mem_dyadicCell_iff {d : ℕ} {p : ℝ≥0∞} {k : ℕ} {j : GridIdx d (2 ^ k)}
    {x : UnitCube d p} :
    x ∈ dyadicCell d p k j ↔
      ∀ l : Fin d,
        x.coord l ∈ Set.Ico ((j l : ℝ) / (2 : ℝ) ^ k) (((j l : ℝ) + 1) / (2 : ℝ) ^ k) := by
  rw [dyadicCell_eq_gridCell, mem_gridCell_iff]
  norm_cast

/-- Every dyadic cell is Borel measurable in `UnitCube d p`. -/
theorem measurableSet_dyadicCell (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (j : GridIdx d (2 ^ k)) :
    MeasurableSet (dyadicCell d p k j) :=
  measurableSet_gridCell d p (2 ^ k) j

private lemma one_le_two_pow (k : ℕ) : 1 ≤ 2 ^ k :=
  Nat.one_le_pow k 2 (by norm_num)

/-- Every dyadic cell is nonempty. -/
theorem dyadicCell_nonempty (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (j : GridIdx d (2 ^ k)) :
    (dyadicCell d p k j).Nonempty :=
  gridCell_nonempty d p (one_le_two_pow k) j

/-- Distinct level-`k` dyadic cells are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicCell (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    Pairwise (Disjoint on dyadicCell d p k) :=
  pairwise_disjoint_gridCell d p (2 ^ k)

/-- Level-`k` dyadic cells cover `[0, 1)^d`. -/
theorem iUnion_dyadicCell (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    (⋃ j : GridIdx d (2 ^ k), dyadicCell d p k j) = Set.univ :=
  iUnion_gridCell d p (one_le_two_pow k)

/-- The map `j ↦ dyadicCell d p k j` is injective. -/
theorem dyadicCell_injective (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    Function.Injective (dyadicCell d p k) :=
  gridCell_injective d p (one_le_two_pow k)

/-- At level `0`, the unique dyadic cell equals `Set.univ`. -/
@[simp]
theorem dyadicCell_zero (d : ℕ) (p : ℝ≥0∞) (j : GridIdx d (2 ^ 0)) :
    dyadicCell d p 0 j = Set.univ := by
  ext x
  simp only [mem_dyadicCell_iff, pow_zero, div_one, Set.mem_univ, iff_true]
  intro l
  have hjl : (j l : ℕ) = 0 := Nat.lt_one_iff.mp (j l).isLt
  simpa [hjl] using x.coord_mem_Ico l

/-- Exact diameter $d^{1/p} 2^{-k}$ of every level-`k` dyadic cell (`1 ≤ p < ∞`). -/
theorem diam_dyadicCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : ℕ)
    (j : GridIdx d (2 ^ k)) :
    Metric.diam (dyadicCell d p k j) = (d : ℝ) ^ (1 / p.toReal) * (2 : ℝ)⁻¹ ^ k := by
  rw [dyadicCell_eq_gridCell, diam_gridCell d p hp (one_le_two_pow k) j,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, inv_pow]

/-- Exact extended diameter of every level-`k` dyadic cell (`1 ≤ p < ∞`). -/
theorem ediam_dyadicCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : ℕ)
    (j : GridIdx d (2 ^ k)) :
    Metric.ediam (dyadicCell d p k j) =
      ENNReal.ofReal ((d : ℝ) ^ (1 / p.toReal) * (2 : ℝ)⁻¹ ^ k) := by
  rw [dyadicCell_eq_gridCell, ediam_gridCell d p hp (one_le_two_pow k) j,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, inv_pow]

/-- The level-`k` dyadic partition $\mathcal{S}_k$ of $[0, 1)^d$ (`appendix.tex:35-36`). -/
def dyadicPartition (d : ℕ) (p : ℝ≥0∞) (k : ℕ) : Finset (Set (UnitCube d p)) :=
  Finset.univ.image (dyadicCell d p k)

/-- Unapplied definition of `dyadicPartition`. -/
theorem dyadicPartition_def (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    dyadicPartition d p k = Finset.univ.image (dyadicCell d p k) := by
  rfl

/-- Membership characterization of `dyadicPartition`. -/
@[simp]
theorem mem_dyadicPartition_iff {d : ℕ} {p : ℝ≥0∞} {k : ℕ} {A : Set (UnitCube d p)} :
    A ∈ dyadicPartition d p k ↔ ∃ j : GridIdx d (2 ^ k), dyadicCell d p k j = A := by
  simp [dyadicPartition_def]

/-- Every dyadic cell belongs to `dyadicPartition`. -/
theorem dyadicCell_mem_dyadicPartition (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (j : GridIdx d (2 ^ k)) :
    dyadicCell d p k j ∈ dyadicPartition d p k :=
  mem_dyadicPartition_iff.mpr ⟨j, rfl⟩

/-- The level-`k` dyadic partition is nonempty. -/
theorem dyadicPartition_nonempty (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    (dyadicPartition d p k).Nonempty :=
  ⟨dyadicCell d p k (fun _ ↦ ⟨0, one_le_two_pow k⟩),
    dyadicCell_mem_dyadicPartition d p k _⟩

/-- At level `0`, the dyadic partition is `{Set.univ}` (`appendix.tex:35`). -/
@[simp]
theorem dyadicPartition_zero (d : ℕ) (p : ℝ≥0∞) :
    dyadicPartition d p 0 = {Set.univ} := by
  ext A
  simp only [mem_dyadicPartition_iff, dyadicCell_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun _ ↦ ⟨0, by norm_num⟩, h.symm⟩⟩

/-- Cardinality $|\mathcal{S}_k| = 2^{kd}$ of the level-`k` dyadic partition. -/
theorem card_dyadicPartition (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    (dyadicPartition d p k).card = 2 ^ (k * d) := by
  rw [dyadicPartition_def, Finset.card_image_of_injective _ (dyadicCell_injective d p k),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]

/-- Every member of `dyadicPartition d p k` is Borel measurable. -/
theorem measurableSet_of_mem_dyadicPartition {d : ℕ} {p : ℝ≥0∞} {k : ℕ} {A : Set (UnitCube d p)}
    (hA : A ∈ dyadicPartition d p k) :
    MeasurableSet A := by
  obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp hA
  exact measurableSet_dyadicCell d p k j

/-- For every level `k`, `dyadicPartition d p k` is a set partition of `UnitCube d p`. -/
theorem isSetPartition_dyadicPartition (d : ℕ) (p : ℝ≥0∞) (k : ℕ) :
    IsSetPartition (dyadicPartition d p k : Set (Set (UnitCube d p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hA)
    exact dyadicCell_nonempty d p k j
  · intro A hA B hB hne
    obtain ⟨i, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hA)
    obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hB)
    exact pairwise_disjoint_dyadicCell d p k (fun hij ↦ hne (hij ▸ rfl))
  · rw [← iUnion_dyadicCell d p k]
    ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, mem_dyadicPartition_iff, Set.mem_iUnion]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦ ⟨dyadicCell d p k j, ⟨j, rfl⟩, hx⟩⟩

/-- Exact resolution $\mathrm{Res}(\mathcal{S}_k) = d^{1/p} 2^{-k}$ of the level-`k` dyadic
partition (`appendix.tex:38`). -/
theorem partitionResolution_dyadicPartition (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (k : ℕ) :
    partitionResolution (dyadicPartition d p k) = (d : ℝ) ^ (1 / p.toReal) * (2 : ℝ)⁻¹ ^ k :=
  partitionResolution_eq_const (dyadicPartition_nonempty d p k) fun A hA ↦ by
    obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp hA
    exact diam_dyadicCell d p hp k j

/-- Parent index at level `k` of a level-`(k + 1)` dyadic grid index, given coordinatewise by
integer division by `2` (`appendix.tex:46`). -/
def dyadicParent {d k : ℕ} (j : GridIdx d (2 ^ (k + 1))) : GridIdx d (2 ^ k) :=
  fun l ↦ ⟨(j l : ℕ) / 2, by
    have hlt : (j l : ℕ) < 2 * 2 ^ k := by
      simpa [pow_succ, mul_comm] using (j l).isLt
    exact Nat.div_lt_of_lt_mul hlt⟩

/-- Unapplied definition of `dyadicParent` on natural-number coordinates. -/
theorem dyadicParent_def {d k : ℕ} :
    ∀ (j : GridIdx d (2 ^ (k + 1))) (l : Fin d), (dyadicParent j l : ℕ) = (j l : ℕ) / 2 := by
  intro _ _
  rfl

/-- Natural-number coordinate value of `dyadicParent`. -/
@[simp]
theorem coe_dyadicParent_apply {d k : ℕ} (j : GridIdx d (2 ^ (k + 1))) (l : Fin d) :
    (dyadicParent j l : ℕ) = (j l : ℕ) / 2 := by
  rfl

/-- Ancestor index at level `k ≤ K` of a level-`K` dyadic grid index, given coordinatewise by
integer division by `2 ^ (K - k)`. -/
def dyadicAncestor {d k K : ℕ} (hk : k ≤ K) (j : GridIdx d (2 ^ K)) : GridIdx d (2 ^ k) :=
  fun l ↦ ⟨(j l : ℕ) / 2 ^ (K - k), by
    have hmul : 2 ^ (K - k) * 2 ^ k = 2 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    exact Nat.div_lt_of_lt_mul (hmul.symm ▸ (j l).isLt)⟩

/-- Unapplied definition of `dyadicAncestor` on natural-number coordinates. -/
theorem dyadicAncestor_def {d k K : ℕ} (hk : k ≤ K) :
    ∀ (j : GridIdx d (2 ^ K)) (l : Fin d),
      (dyadicAncestor hk j l : ℕ) = (j l : ℕ) / 2 ^ (K - k) := by
  intro _ _
  rfl

/-- Natural-number coordinate value of `dyadicAncestor`. -/
@[simp]
theorem coe_dyadicAncestor_apply {d k K : ℕ} (hk : k ≤ K) (j : GridIdx d (2 ^ K)) (l : Fin d) :
    (dyadicAncestor hk j l : ℕ) = (j l : ℕ) / 2 ^ (K - k) := by
  rfl

/-- Taking the ancestor at the same level is the identity. -/
@[simp]
theorem dyadicAncestor_refl {d k : ℕ} (j : GridIdx d (2 ^ k)) :
    dyadicAncestor (le_refl k) j = j := by
  ext l
  simp

/-- One-step ancestor coincides with `dyadicParent`. -/
@[simp]
theorem dyadicAncestor_succ {d k : ℕ} (j : GridIdx d (2 ^ (k + 1))) :
    dyadicAncestor (Nat.le_succ k) j = dyadicParent j := by
  ext l
  simp

/-- Composition of dyadic ancestors across three levels `k₁ ≤ k₂ ≤ k₃`. -/
theorem dyadicAncestor_comp {d k₁ k₂ k₃ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃)
    (j : GridIdx d (2 ^ k₃)) :
    dyadicAncestor h₁ (dyadicAncestor h₂ j) = dyadicAncestor (h₁.trans h₂) j := by
  ext l
  simp only [coe_dyadicAncestor_apply, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- The ancestor map `dyadicAncestor hk : GridIdx d (2 ^ K) → GridIdx d (2 ^ k)` is surjective. -/
theorem dyadicAncestor_surjective {d k K : ℕ} (hk : k ≤ K) :
    Function.Surjective (dyadicAncestor (d := d) hk) := by
  intro i
  have hm_pos : 0 < 2 ^ (K - k) := Nat.pow_pos (by norm_num)
  have hmul : 2 ^ k * 2 ^ (K - k) = 2 ^ K := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  refine ⟨fun l ↦ ⟨(i l : ℕ) * 2 ^ (K - k), hmul ▸ Nat.mul_lt_mul_of_pos_right (i l).isLt hm_pos⟩,
    ?_⟩
  ext l
  simp [Nat.mul_div_cancel _ hm_pos]

/-- Every level-`K` dyadic cell is contained in the level-`k` dyadic cell of its ancestor
(`k ≤ K`). -/
theorem dyadicCell_subset_dyadicAncestor (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K)
    (j : GridIdx d (2 ^ K)) :
    dyadicCell d p K j ⊆ dyadicCell d p k (dyadicAncestor hk j) := by
  intro x hx
  rw [mem_dyadicCell_iff] at hx ⊢
  intro l
  have hxl := hx l
  have hm_pos_nat : 0 < 2 ^ (K - k) := Nat.pow_pos (by norm_num)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ (K - k) := by positivity
  have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ k * (2 : ℝ) ^ (K - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hlo_nat : ((j l : ℕ) / 2 ^ (K - k)) * 2 ^ (K - k) ≤ (j l : ℕ) :=
    Nat.div_mul_le_self _ _
  have hhi_nat : (j l : ℕ) + 1 ≤ ((j l : ℕ) / 2 ^ (K - k) + 1) * 2 ^ (K - k) := by
    have hlt : (j l : ℕ) < ((j l : ℕ) / 2 ^ (K - k) + 1) * 2 ^ (K - k) := by
      have := Nat.lt_mul_div_succ (j l : ℕ) hm_pos_nat
      simpa [mul_comm] using this
    omega
  have hlo : (((j l : ℕ) / 2 ^ (K - k) : ℕ) : ℝ) * (2 : ℝ) ^ (K - k) ≤ (j l : ℝ) := by
    exact_mod_cast hlo_nat
  have hhi : (j l : ℝ) + 1 ≤ ((((j l : ℕ) / 2 ^ (K - k) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (K - k) := by
    exact_mod_cast hhi_nat
  simp only [coe_dyadicAncestor_apply, Set.mem_Ico] at hxl ⊢
  constructor
  · have hstep : (((j l : ℕ) / 2 ^ (K - k) : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (j l : ℝ) / (2 : ℝ) ^ K := by
      rw [hpow, div_le_div_iff₀ h2k_pos (mul_pos h2k_pos hm_pos)]
      nlinarith
    exact hstep.trans hxl.1
  · have hstep : ((j l : ℝ) + 1) / (2 : ℝ) ^ K ≤
        ((((j l : ℕ) / 2 ^ (K - k) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ k := by
      rw [hpow, div_le_div_iff₀ (mul_pos h2k_pos hm_pos) h2k_pos]
      nlinarith
    exact lt_of_lt_of_le hxl.2 hstep

/-- Every level-`(k + 1)` dyadic cell is contained in its parent level-`k` dyadic cell. -/
theorem dyadicCell_subset_dyadicParent (d : ℕ) (p : ℝ≥0∞) (k : ℕ)
    (j : GridIdx d (2 ^ (k + 1))) :
    dyadicCell d p (k + 1) j ⊆ dyadicCell d p k (dyadicParent j) := by
  simpa using dyadicCell_subset_dyadicAncestor d p (Nat.le_succ k) j

/-- The sequence of dyadic partitions `{dyadicPartition d p k}_{k=0}^K` is nested. -/
theorem isNestedPartitionSeq_dyadicPartition (d : ℕ) (p : ℝ≥0∞) (K : ℕ) :
    IsNestedPartitionSeq K
      (fun k ↦ (dyadicPartition d p k : Set (Set (UnitCube d p)))) := by
  refine ⟨fun k _ ↦ isSetPartition_dyadicPartition d p k, fun k _ T' hT' ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hT')
  exact ⟨dyadicCell d p k (dyadicParent j),
    Finset.mem_coe.mpr (dyadicCell_mem_dyadicPartition d p k _),
    dyadicCell_subset_dyadicParent d p k j⟩

/-- Sub-index set $I_{S, k, K} \subseteq [2^K]^d$ of level-`K` dyadic cells contained in the
level-`k` dyadic cell indexed by `i` (`k ≤ K`, `appendix.tex:40, 56`). -/
def dyadicSubIndices (d k K : ℕ) (hk : k ≤ K) (i : GridIdx d (2 ^ k)) :
    Finset (GridIdx d (2 ^ K)) :=
  Finset.univ.filter fun j ↦ dyadicAncestor hk j = i

/-- Unapplied definition of `dyadicSubIndices`. -/
theorem dyadicSubIndices_def (d k K : ℕ) (hk : k ≤ K) :
    dyadicSubIndices d k K hk =
      fun i ↦ Finset.univ.filter fun j ↦ dyadicAncestor hk j = i := by
  rfl

/-- Membership characterization of `dyadicSubIndices`. -/
@[simp]
theorem mem_dyadicSubIndices_iff {d k K : ℕ} {hk : k ≤ K} {i : GridIdx d (2 ^ k)}
    {j : GridIdx d (2 ^ K)} :
    j ∈ dyadicSubIndices d k K hk i ↔ dyadicAncestor hk j = i := by
  simp [dyadicSubIndices_def]

/-- A level-`K` dyadic cell is contained in a level-`k` dyadic cell iff its index belongs to
`dyadicSubIndices`. -/
theorem dyadicCell_subset_iff_mem_dyadicSubIndices (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K)
    (i : GridIdx d (2 ^ k)) (j : GridIdx d (2 ^ K)) :
    dyadicCell d p K j ⊆ dyadicCell d p k i ↔ j ∈ dyadicSubIndices d k K hk i := by
  rw [mem_dyadicSubIndices_iff]
  constructor
  · intro hsub
    obtain ⟨x, hx⟩ := dyadicCell_nonempty d p K j
    have hx₁ : x ∈ dyadicCell d p k i := hsub hx
    have hx₂ : x ∈ dyadicCell d p k (dyadicAncestor hk j) :=
      dyadicCell_subset_dyadicAncestor d p hk j hx
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadicCell d p k hne) hx₂ hx₁
  · rintro rfl
    exact dyadicCell_subset_dyadicAncestor d p hk j

/-- Every coarse dyadic cell `dyadicCell d p k i` is the union of its level-`K` sub-cells indexed
by `dyadicSubIndices d k K hk i`. -/
theorem dyadicCell_eq_biUnion_dyadicSubIndices (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K)
    (i : GridIdx d (2 ^ k)) :
    dyadicCell d p k i = ⋃ j ∈ dyadicSubIndices d k K hk i, dyadicCell d p K j := by
  apply Set.Subset.antisymm
  · intro x hx
    have hmem : x ∈ ⋃ j : GridIdx d (2 ^ K), dyadicCell d p K j := by
      rw [iUnion_dyadicCell d p K]; exact Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    have hanc : dyadicAncestor hk j = i := by
      have hx' : x ∈ dyadicCell d p k (dyadicAncestor hk j) :=
        dyadicCell_subset_dyadicAncestor d p hk j hj
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_dyadicCell d p k hne) hx' hx
    exact Set.mem_biUnion (mem_dyadicSubIndices_iff.mpr hanc) hj
  · exact Set.iUnion₂_subset fun j hj ↦
      (dyadicCell_subset_iff_mem_dyadicSubIndices d p hk i j).mpr hj

/-- Each sub-index finset `dyadicSubIndices d k K hk i` is nonempty. -/
theorem dyadicSubIndices_nonempty (d k K : ℕ) (hk : k ≤ K) (i : GridIdx d (2 ^ k)) :
    (dyadicSubIndices d k K hk i).Nonempty := by
  obtain ⟨j, hj⟩ := dyadicAncestor_surjective (d := d) hk i
  exact ⟨j, mem_dyadicSubIndices_iff.mpr hj⟩

/-- Distinct coarse indices have pairwise disjoint `dyadicSubIndices`. -/
theorem pairwise_disjoint_dyadicSubIndices (d k K : ℕ) (hk : k ≤ K) :
    Pairwise fun i₁ i₂ ↦
      Disjoint (dyadicSubIndices d k K hk i₁) (dyadicSubIndices d k K hk i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact hne ((mem_dyadicSubIndices_iff.mp hj₁).symm.trans (mem_dyadicSubIndices_iff.mp hj₂))

/-- The sub-index finsets `dyadicSubIndices d k K hk i` cover all of `GridIdx d (2 ^ K)`. -/
theorem biUnion_dyadicSubIndices_univ (d k K : ℕ) (hk : k ≤ K) :
    Finset.univ.biUnion (dyadicSubIndices d k K hk) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_dyadicSubIndices_iff, iff_true]
  exact ⟨dyadicAncestor hk j, rfl⟩

/-- Summing any function over `dyadicSubIndices` and then over coarse indices recovers the full
sum over `GridIdx d (2 ^ K)`. -/
theorem sum_over_dyadicSubIndices {d k K : ℕ} (hk : k ≤ K) {M : Type*} [AddCommMonoid M]
    (f : GridIdx d (2 ^ K) → M) :
    ∑ i : GridIdx d (2 ^ k), ∑ j ∈ dyadicSubIndices d k K hk i, f j =
      ∑ j : GridIdx d (2 ^ K), f j := by
  rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ h ↦ pairwise_disjoint_dyadicSubIndices d k K hk h),
    biUnion_dyadicSubIndices_univ]

/-- The measure of any coarse dyadic cell equals the sum of the measures of its level-`K`
sub-cells. -/
theorem measure_dyadicCell_eq_sum_dyadicSubIndices (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K)
    (μ : Measure (UnitCube d p)) (i : GridIdx d (2 ^ k)) :
    μ (dyadicCell d p k i) = ∑ j ∈ dyadicSubIndices d k K hk i, μ (dyadicCell d p K j) := by
  rw [dyadicCell_eq_biUnion_dyadicSubIndices d p hk i, measure_biUnion_finset]
  · intro j₁ _ j₂ _ hne
    exact pairwise_disjoint_dyadicCell d p K hne
  · intro j _
    exact measurableSet_dyadicCell d p K j

/-- **Lemma 1, Part 1** (`appendix.tex:38`, `\label{nestedPartitionDetails}`): exact resolution
$d^{1/p} 2^{-k}$, nestedness of $\{\mathcal{S}_k\}_{k=0}^K$, and unique parent containment with
disjointness from all other cells at level `k - 1`. -/
theorem nestedPartitionDetails_part1 (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (∀ k : ℕ, partitionResolution (dyadicPartition d p k) =
      (d : ℝ) ^ (1 / p.toReal) * (2 : ℝ)⁻¹ ^ k) ∧
    (∀ K : ℕ, IsNestedPartitionSeq K
      (fun k ↦ (dyadicPartition d p k : Set (Set (UnitCube d p))))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ S' ∈ dyadicPartition d p k,
      ∃ S ∈ dyadicPartition d p (k - 1),
        S' ⊆ S ∧ ∀ Sstar ∈ dyadicPartition d p (k - 1), Sstar ≠ S → Disjoint S' Sstar) := by
  refine ⟨partitionResolution_dyadicPartition d p hp,
    isNestedPartitionSeq_dyadicPartition d p, ?_⟩
  intro k hk S' hS'
  obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp hS'
  have hle : k - 1 ≤ k := Nat.sub_le k 1
  refine ⟨dyadicCell d p (k - 1) (dyadicAncestor hle j),
    dyadicCell_mem_dyadicPartition d p (k - 1) _,
    dyadicCell_subset_dyadicAncestor d p hle j, ?_⟩
  intro Sstar hSstar hne
  have hdisj : Disjoint (dyadicCell d p (k - 1) (dyadicAncestor hle j)) Sstar :=
    (isSetPartition_dyadicPartition d p (k - 1)).2.1
      (Finset.mem_coe.mpr (dyadicCell_mem_dyadicPartition d p (k - 1) _))
      (Finset.mem_coe.mpr hSstar) hne.symm
  exact hdisj.mono_left (dyadicCell_subset_dyadicAncestor d p hle j)

/-- **Lemma 1, Part 2** (`appendix.tex:39`, `\label{nestedPartitionDetails}`): for any `k ≤ K`
and every `S' ∈ dyadicPartition d p K`, there is a cell `S ∈ dyadicPartition d p k` containing
`S'` and disjoint from all other members of `dyadicPartition d p k`. -/
theorem nestedPartitionDetails_part2 (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K) :
    ∀ S' ∈ dyadicPartition d p K,
      ∃ S ∈ dyadicPartition d p k,
        S' ⊆ S ∧ ∀ Sstar ∈ dyadicPartition d p k, Sstar ≠ S → Disjoint S' Sstar := by
  intro S' hS'
  obtain ⟨j, rfl⟩ := mem_dyadicPartition_iff.mp hS'
  refine ⟨dyadicCell d p k (dyadicAncestor hk j),
    dyadicCell_mem_dyadicPartition d p k _,
    dyadicCell_subset_dyadicAncestor d p hk j, ?_⟩
  intro Sstar hSstar hne
  have hdisj : Disjoint (dyadicCell d p k (dyadicAncestor hk j)) Sstar :=
    (isSetPartition_dyadicPartition d p k).2.1
      (Finset.mem_coe.mpr (dyadicCell_mem_dyadicPartition d p k _))
      (Finset.mem_coe.mpr hSstar) hne.symm
  exact hdisj.mono_left (dyadicCell_subset_dyadicAncestor d p hk j)

/-- **Lemma 1, Part 3** (`appendix.tex:40`, `\label{nestedPartitionDetails}`): for any `k ≤ K`,
every cell `S ∈ dyadicPartition d p k` is the union of `dyadicCell d p K j` over a sub-index set
`I S ⊆ Finset.univ`, the resulting unions partition `[0, 1)^d`, and `{I S}` partitions
`GridIdx d (2 ^ K)`. -/
theorem nestedPartitionDetails_part3 (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K) :
    ∃ I : Set (UnitCube d p) → Finset (GridIdx d (2 ^ K)),
      (∀ S ∈ dyadicPartition d p k, S = ⋃ j ∈ I S, dyadicCell d p K j) ∧
      IsSetPartition
        ((fun S ↦ ⋃ j ∈ I S, dyadicCell d p K j) ''
          (dyadicPartition d p k : Set (Set (UnitCube d p)))) ∧
      IsSetPartition
        ((fun S ↦ (I S : Set (GridIdx d (2 ^ K)))) ''
          (dyadicPartition d p k : Set (Set (UnitCube d p)))) := by
  classical
  let I : Set (UnitCube d p) → Finset (GridIdx d (2 ^ K)) :=
    fun S ↦ Finset.univ.filter fun j ↦ dyadicCell d p K j ⊆ S
  have hI_cell : ∀ i : GridIdx d (2 ^ k),
      I (dyadicCell d p k i) = dyadicSubIndices d k K hk i := by
    intro i
    ext j
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact dyadicCell_subset_iff_mem_dyadicSubIndices d p hk i j
  have hcover : ∀ S ∈ dyadicPartition d p k, S = ⋃ j ∈ I S, dyadicCell d p K j := by
    intro S hS
    obtain ⟨i, rfl⟩ := mem_dyadicPartition_iff.mp hS
    rw [hI_cell i]
    exact dyadicCell_eq_biUnion_dyadicSubIndices d p hk i
  refine ⟨I, hcover, ?_, ?_⟩
  · have himg :
        ((fun S ↦ ⋃ j ∈ I S, dyadicCell d p K j) ''
          (dyadicPartition d p k : Set (Set (UnitCube d p)))) =
          (dyadicPartition d p k : Set (Set (UnitCube d p))) := by
      ext A
      simp only [Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨S, hS, hSA⟩ ↦ (hSA ▸ (hcover S hS).symm) ▸ hS,
        fun hA ↦ ⟨A, hA, (hcover A hA).symm⟩⟩
    rw [himg]
    exact isSetPartition_dyadicPartition d p k
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      obtain ⟨i, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hS)
      dsimp only
      rw [hI_cell i]
      exact Finset.coe_nonempty.mpr (dyadicSubIndices_nonempty d k K hk i)
    · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
      obtain ⟨i₁, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hS₁)
      obtain ⟨i₂, rfl⟩ := mem_dyadicPartition_iff.mp (Finset.mem_coe.mp hS₂)
      have hi : i₁ ≠ i₂ := fun h ↦ hne (h ▸ rfl)
      dsimp only [Function.onFun, id]
      rw [hI_cell i₁, hI_cell i₂]
      exact Finset.disjoint_coe.mpr (pairwise_disjoint_dyadicSubIndices d k K hk hi)
    · ext j
      simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe, Set.mem_univ, iff_true]
      refine ⟨(dyadicSubIndices d k K hk (dyadicAncestor hk j) : Set _),
        ⟨dyadicCell d p k (dyadicAncestor hk j),
          dyadicCell_mem_dyadicPartition d p k _,
          by rw [hI_cell]⟩,
        by simp⟩

/-- **Lemma 1** (`appendix.tex:33-61`, `\label{nestedPartitionDetails}`): combined statement of
Parts 1, 2, and 3 for the dyadic partition sequence of $[0, 1)^d$. -/
theorem nestedPartitionDetails (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ((∀ k : ℕ, partitionResolution (dyadicPartition d p k) =
        (d : ℝ) ^ (1 / p.toReal) * (2 : ℝ)⁻¹ ^ k) ∧
      (∀ K : ℕ, IsNestedPartitionSeq K
        (fun k ↦ (dyadicPartition d p k : Set (Set (UnitCube d p))))) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ S' ∈ dyadicPartition d p k,
        ∃ S ∈ dyadicPartition d p (k - 1),
          S' ⊆ S ∧ ∀ Sstar ∈ dyadicPartition d p (k - 1), Sstar ≠ S → Disjoint S' Sstar)) ∧
    (∀ {k K : ℕ}, k ≤ K → ∀ S' ∈ dyadicPartition d p K,
      ∃ S ∈ dyadicPartition d p k,
        S' ⊆ S ∧ ∀ Sstar ∈ dyadicPartition d p k, Sstar ≠ S → Disjoint S' Sstar) ∧
    (∀ {k K : ℕ}, k ≤ K →
      ∃ I : Set (UnitCube d p) → Finset (GridIdx d (2 ^ K)),
        (∀ S ∈ dyadicPartition d p k, S = ⋃ j ∈ I S, dyadicCell d p K j) ∧
        IsSetPartition
          ((fun S ↦ ⋃ j ∈ I S, dyadicCell d p K j) ''
            (dyadicPartition d p k : Set (Set (UnitCube d p)))) ∧
        IsSetPartition
          ((fun S ↦ (I S : Set (GridIdx d (2 ^ K)))) ''
            (dyadicPartition d p k : Set (Set (UnitCube d p))))) :=
  ⟨nestedPartitionDetails_part1 d p hp,
    fun hk ↦ nestedPartitionDetails_part2 d p hk,
    fun hk ↦ nestedPartitionDetails_part3 d p hk⟩

/-! ### 4. Dyadic Multiresolution Wasserstein Bound (Equation (B.1)) -/

private lemma partitionResolution_dyadicPartition_rpow (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (v : ℝ) (m : ℕ) :
    partitionResolution (dyadicPartition d p m) ^ v =
      (d : ℝ) ^ (v / p.toReal) * (1 / 2 : ℝ) ^ ((m : ℝ) * v) := by
  rw [partitionResolution_dyadicPartition d p hp m,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg (by positivity) m),
    ← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_eq_div,
    ← one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- **Equation (B.1)** (`appendix.tex:67-70`, `\label{multires}`), indexed over
`S ∈ dyadicPartition d p k`: specialized dyadic multiresolution Wasserstein upper bound on
$([0, 1)^d, \|\cdot\|_p)$ for $1 \le p < \infty$, $1 \le v$, and any depth $K \in \mathbb{N}$. -/
theorem wassersteinDist_rpow_le_dyadicPartition
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {v : ℝ} (hv : 1 ≤ v) (K : ℕ) (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν ^ v ≤
      (d : ℝ) ^ (v / p.toReal) *
        ((1 / 2 : ℝ) ^ ((K : ℝ) * v) +
          ∑ k ∈ Finset.Icc 1 K,
            (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
              ∑ S ∈ dyadicPartition d p k,
                |((μ : Measure (UnitCube d p)) S).toReal -
                  ((ν : Measure (UnitCube d p)) S).toReal|) := by
  have hbase := wassersteinMultiRes_unitCube d p K (dyadicPartition d p)
    (dyadicPartition_zero d p)
    (fun k _ A hA ↦ measurableSet_of_mem_dyadicPartition hA)
    (isNestedPartitionSeq_dyadicPartition d p K) hv μ ν
  refine hbase.trans_eq ?_
  rw [partitionResolution_dyadicPartition_rpow d p hp v K]
  simp_rw [partitionResolution_dyadicPartition_rpow d p hp v, mul_assoc]
  rw [← Finset.mul_sum, ← mul_add]

/-- **Equation (B.1)** (`appendix.tex:67-70`, `\label{multires}`), indexed over
`j : GridIdx d (2 ^ k)`: specialized dyadic multiresolution Wasserstein upper bound on
$([0, 1)^d, \|\cdot\|_p)$ for $1 \le p < \infty$, $1 \le v$, and any depth $K \in \mathbb{N}$. -/
theorem wassersteinDist_rpow_le_dyadic
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {v : ℝ} (hv : 1 ≤ v) (K : ℕ) (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν ^ v ≤
      (d : ℝ) ^ (v / p.toReal) *
        ((1 / 2 : ℝ) ^ ((K : ℝ) * v) +
          ∑ k ∈ Finset.Icc 1 K,
            (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
              ∑ j : GridIdx d (2 ^ k),
                |((μ : Measure (UnitCube d p)) (dyadicCell d p k j)).toReal -
                  ((ν : Measure (UnitCube d p)) (dyadicCell d p k j)).toReal|) := by
  refine (wassersteinDist_rpow_le_dyadicPartition d p hp hv K μ ν).trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [dyadicPartition_def, Finset.sum_image fun j₁ _ j₂ _ h ↦ dyadicCell_injective d p k h]

end Papers.arxiv_2307_10099
