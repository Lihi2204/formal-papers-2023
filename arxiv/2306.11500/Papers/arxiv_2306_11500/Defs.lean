module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.CycleStatistics

/-!
# Permutation Statistics, Parity Refinements, and Classes for `arXiv:2306.11500`

This module defines the combinatorial permutation statistics, `(p, q)`-integers, and permutation
subclasses used throughout Deb and Sokal (arXiv:2306.11500):

1. **The 10-way record-and-cycle classification**: `ereccval`, `ereccdrise`, `eareccpeak`,
   `eareccdfall`, `rar`, `nrcpeak`, `nrcval`, `nrcdrise`, `nrcdfall`, `nrfix`, together with their
   exact nesting characterizations (`unest = 0`, `lnest = 0`, `psnest = 0` vs positive) and sum
   identities.
2. **Refined crossing and nesting counts**: `ucrosscval`, `ucrosscdrise`, `lcrosscpeak`,
   `lcrosscdfall`, `unestcval`, `unestcdrise`, `lnestcpeak`, `lnestcdfall`, together with their
   quadruplet characterization and total sums.
3. **`(p, q)`-integers** `pqInt p q n := [n]_{p, q}` and alternating-sign polynomial identities.
4. **Cycle-alternating permutations** (`IsCycleAlt`, `cycleAltFinset`) and parity-refined
   statistics (`even`/`odd` in 1-based indexing of `[2n]`, corresponding to `Odd (i : ℕ)` /
   `Even (i : ℕ)` on `Fin (2 * n)`).
5. **D-permutations** (`IsDPerm`, `dpermFinset`) and their parity-enforced cycle restrictions.
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open Equiv
open Equiv.Perm

/-! ### 10-way record-and-cycle classification -/

section RecordCyclePartition

variable {n : ℕ}

/-- Cycle valleys that are exclusive records (`ereccval`). -/
def ereccvalSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.exclusiveRecords ∩ σ.cycleValleySet

/-- Cycle double rises that are exclusive records (`ereccdrise`). -/
def ereccdriseSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.exclusiveRecords ∩ σ.cycleDoubleRiseSet

/-- Cycle peaks that are exclusive antirecords (`eareccpeak`). -/
def eareccpeakSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.exclusiveAntirecords ∩ σ.cyclePeakSet

/-- Cycle double falls that are exclusive antirecords (`eareccdfall`). -/
def eareccdfallSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.exclusiveAntirecords ∩ σ.cycleDoubleFallSet

/-- Record-antirecords (`rar`), which are necessarily fixed points. -/
def rarSet (σ : Perm (Fin n)) : Finset (Fin n) := σ.recordAntirecords

/-- Cycle peaks that are neither records nor antirecords (`nrcpeak`). -/
def nrcpeakSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.neitherRecordAntirecords ∩ σ.cyclePeakSet

/-- Cycle valleys that are neither records nor antirecords (`nrcval`). -/
def nrcvalSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.neitherRecordAntirecords ∩ σ.cycleValleySet

/-- Cycle double rises that are neither records nor antirecords (`nrcdrise`). -/
def nrcdriseSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.neitherRecordAntirecords ∩ σ.cycleDoubleRiseSet

/-- Cycle double falls that are neither records nor antirecords (`nrcdfall`). -/
def nrcdfallSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.neitherRecordAntirecords ∩ σ.cycleDoubleFallSet

/-- Fixed points that are neither records nor antirecords (`nrfix`). -/
def nrfixSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.neitherRecordAntirecords ∩ σ.fixedPointFinset

/-- Cardinality of `ereccvalSet σ`. -/
def ereccvalCount (σ : Perm (Fin n)) : ℕ := (ereccvalSet σ).card

/-- Cardinality of `ereccdriseSet σ`. -/
def ereccdriseCount (σ : Perm (Fin n)) : ℕ := (ereccdriseSet σ).card

/-- Cardinality of `eareccpeakSet σ`. -/
def eareccpeakCount (σ : Perm (Fin n)) : ℕ := (eareccpeakSet σ).card

/-- Cardinality of `eareccdfallSet σ`. -/
def eareccdfallCount (σ : Perm (Fin n)) : ℕ := (eareccdfallSet σ).card

/-- Cardinality of `rarSet σ`. -/
def rarCount (σ : Perm (Fin n)) : ℕ := (rarSet σ).card

/-- Cardinality of `nrcpeakSet σ`. -/
def nrcpeakCount (σ : Perm (Fin n)) : ℕ := (nrcpeakSet σ).card

/-- Cardinality of `nrcvalSet σ`. -/
def nrcvalCount (σ : Perm (Fin n)) : ℕ := (nrcvalSet σ).card

/-- Cardinality of `nrcdriseSet σ`. -/
def nrcdriseCount (σ : Perm (Fin n)) : ℕ := (nrcdriseSet σ).card

/-- Cardinality of `nrcdfallSet σ`. -/
def nrcdfallCount (σ : Perm (Fin n)) : ℕ := (nrcdfallSet σ).card

/-- Cardinality of `nrfixSet σ`. -/
def nrfixCount (σ : Perm (Fin n)) : ℕ := (nrfixSet σ).card

theorem ereccvalCount_def (σ : Perm (Fin n)) : ereccvalCount σ = (ereccvalSet σ).card := rfl
theorem ereccdriseCount_def (σ : Perm (Fin n)) :
    ereccdriseCount σ = (ereccdriseSet σ).card := rfl
theorem eareccpeakCount_def (σ : Perm (Fin n)) :
    eareccpeakCount σ = (eareccpeakSet σ).card := rfl
theorem eareccdfallCount_def (σ : Perm (Fin n)) :
    eareccdfallCount σ = (eareccdfallSet σ).card := rfl
theorem rarCount_def (σ : Perm (Fin n)) : rarCount σ = (rarSet σ).card := rfl
theorem nrcpeakCount_def (σ : Perm (Fin n)) : nrcpeakCount σ = (nrcpeakSet σ).card := rfl
theorem nrcvalCount_def (σ : Perm (Fin n)) : nrcvalCount σ = (nrcvalSet σ).card := rfl
theorem nrcdriseCount_def (σ : Perm (Fin n)) : nrcdriseCount σ = (nrcdriseSet σ).card := rfl
theorem nrcdfallCount_def (σ : Perm (Fin n)) : nrcdfallCount σ = (nrcdfallSet σ).card := rfl
theorem nrfixCount_def (σ : Perm (Fin n)) : nrfixCount σ = (nrfixSet σ).card := rfl

@[simp] theorem mem_ereccvalSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ ereccvalSet σ ↔ σ.IsCycleValleyAt i ∧ σ.upperNestingsAt i = 0 := by
  simp only [ereccvalSet, Finset.mem_inter, mem_cycleValleySet_iff, ← isCycleValleyAt_iff]
  refine ⟨fun ⟨hrec, hv⟩ ↦ ⟨hv, (mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hv.2).mp hrec⟩,
    fun ⟨hv, hun⟩ ↦ ⟨(mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hv.2).mpr hun, hv⟩⟩

@[simp] theorem mem_ereccdriseSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ ereccdriseSet σ ↔ σ.IsCycleDoubleRiseAt i ∧ σ.upperNestingsAt i = 0 := by
  simp only [ereccdriseSet, Finset.mem_inter, mem_cycleDoubleRiseSet_iff,
    ← isCycleDoubleRiseAt_iff]
  refine ⟨fun ⟨hrec, hr⟩ ↦ ⟨hr, (mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hr.2).mp hrec⟩,
    fun ⟨hr, hun⟩ ↦ ⟨(mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hr.2).mpr hun, hr⟩⟩

@[simp] theorem mem_eareccpeakSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ eareccpeakSet σ ↔ σ.IsCyclePeakAt i ∧ σ.lowerNestingsAt i = 0 := by
  simp only [eareccpeakSet, Finset.mem_inter, mem_cyclePeakSet_iff, ← isCyclePeakAt_iff]
  refine ⟨fun ⟨ha, hp⟩ ↦ ⟨hp, (mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hp.2).mp ha⟩,
    fun ⟨hp, hln⟩ ↦ ⟨(mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hp.2).mpr hln, hp⟩⟩

@[simp] theorem mem_eareccdfallSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ eareccdfallSet σ ↔ σ.IsCycleDoubleFallAt i ∧ σ.lowerNestingsAt i = 0 := by
  simp only [eareccdfallSet, Finset.mem_inter, mem_cycleDoubleFallSet_iff,
    ← isCycleDoubleFallAt_iff]
  refine ⟨fun ⟨ha, hf⟩ ↦ ⟨hf, (mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hf.1).mp ha⟩,
    fun ⟨hf, hln⟩ ↦ ⟨(mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hf.1).mpr hln, hf⟩⟩

@[simp] theorem mem_rarSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ rarSet σ ↔ σ i = i ∧ σ.pseudoNestingsAt i = 0 := by
  refine ⟨fun hr ↦ ?_, fun ⟨hfix, hps⟩ ↦ ?_⟩
  · have hfix := apply_eq_of_mem_recordAntirecords hr
    exact ⟨hfix, (mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero hfix).mp hr⟩
  · exact (mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero hfix).mpr hps

@[simp] theorem mem_nrcvalSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ nrcvalSet σ ↔ σ.IsCycleValleyAt i ∧ σ.upperNestingsAt i ≠ 0 := by
  simp only [nrcvalSet, Finset.mem_inter, mem_neitherRecordAntirecords_iff,
    mem_cycleValleySet_iff, ← isCycleValleyAt_iff]
  constructor
  · rintro ⟨⟨hnrec, _⟩, hv⟩
    exact ⟨hv, mt (mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero hv.2).mpr hnrec⟩
  · rintro ⟨hv, hun⟩
    refine ⟨⟨mt (mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero hv.2).mp hun, ?_⟩, hv⟩
    exact fun ha ↦ not_lt_of_ge (apply_le_of_mem_rightToLeftMinima ha) hv.2

@[simp] theorem mem_nrcdriseSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ nrcdriseSet σ ↔ σ.IsCycleDoubleRiseAt i ∧ σ.upperNestingsAt i ≠ 0 := by
  simp only [nrcdriseSet, Finset.mem_inter, mem_neitherRecordAntirecords_iff,
    mem_cycleDoubleRiseSet_iff, ← isCycleDoubleRiseAt_iff]
  constructor
  · rintro ⟨⟨hnrec, _⟩, hr⟩
    exact ⟨hr, mt (mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero hr.2).mpr hnrec⟩
  · rintro ⟨hr, hun⟩
    refine ⟨⟨mt (mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero hr.2).mp hun, ?_⟩, hr⟩
    exact fun ha ↦ not_lt_of_ge (apply_le_of_mem_rightToLeftMinima ha) hr.2

@[simp] theorem mem_nrcpeakSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ nrcpeakSet σ ↔ σ.IsCyclePeakAt i ∧ σ.lowerNestingsAt i ≠ 0 := by
  simp only [nrcpeakSet, Finset.mem_inter, mem_neitherRecordAntirecords_iff,
    mem_cyclePeakSet_iff, ← isCyclePeakAt_iff]
  constructor
  · rintro ⟨⟨_, hna⟩, hp⟩
    exact ⟨hp, mt (mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero hp.2).mpr hna⟩
  · rintro ⟨hp, hln⟩
    refine ⟨⟨?_, mt (mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero hp.2).mp hln⟩, hp⟩
    exact fun hr ↦ not_lt_of_ge (le_apply_of_mem_leftToRightMaxima hr) hp.2

@[simp] theorem mem_nrcdfallSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ nrcdfallSet σ ↔ σ.IsCycleDoubleFallAt i ∧ σ.lowerNestingsAt i ≠ 0 := by
  simp only [nrcdfallSet, Finset.mem_inter, mem_neitherRecordAntirecords_iff,
    mem_cycleDoubleFallSet_iff, ← isCycleDoubleFallAt_iff]
  constructor
  · rintro ⟨⟨_, hna⟩, hf⟩
    exact ⟨hf, mt (mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero hf.1).mpr hna⟩
  · rintro ⟨hf, hln⟩
    refine ⟨⟨?_, mt (mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero hf.1).mp hln⟩, hf⟩
    exact fun hr ↦ not_lt_of_ge (le_apply_of_mem_leftToRightMaxima hr) hf.1

@[simp] theorem mem_nrfixSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ nrfixSet σ ↔ σ i = i ∧ σ.pseudoNestingsAt i ≠ 0 := by
  simp only [nrfixSet, Finset.mem_inter, mem_neitherRecordAntirecords_iff,
    mem_fixedPointFinset_iff]
  constructor
  · rintro ⟨⟨hnr, hna⟩, hfix⟩
    exact ⟨hfix, fun h0 ↦
      hnr ((mem_recordAntirecords_iff _ _).mp
        ((mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero hfix).mpr h0)).1⟩
  · rintro ⟨hfix, hps⟩
    refine ⟨⟨fun hr ↦ hps ?_, fun ha ↦ hps ?_⟩, hfix⟩
    · have har : i ∈ σ.rightToLeftMinima := by
        by_contra hna
        have hmem : i ∈ σ.exclusiveRecords := (mem_exclusiveRecords_iff _ _).mpr ⟨hr, hna⟩
        exact absurd (lt_apply_of_mem_exclusiveRecords hmem) hfix.le.not_gt
      exact (mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero hfix).mp
        ((mem_recordAntirecords_iff _ _).mpr ⟨hr, har⟩)
    · have hrec : i ∈ PaperLib.Equiv.Perm.leftToRightMaxima σ := by
        by_contra hnr
        have hmem : i ∈ σ.exclusiveAntirecords := (mem_exclusiveAntirecords_iff _ _).mpr ⟨ha, hnr⟩
        exact absurd (apply_lt_of_mem_exclusiveAntirecords hmem) hfix.ge.not_gt
      exact (mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero hfix).mp
        ((mem_recordAntirecords_iff _ _).mpr ⟨hrec, ha⟩)

theorem ereccvalCount_add_nrcvalCount (σ : Perm (Fin n)) :
    ereccvalCount σ + nrcvalCount σ = σ.cycleValleyCount := by
  rw [ereccvalCount, nrcvalCount, cycleValleyCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Finset.mem_union, isCycleValleyAt_iff]; tauto
  · rw [Finset.disjoint_left]; intro i h1 h2; simp_all

theorem ereccdriseCount_add_nrcdriseCount (σ : Perm (Fin n)) :
    ereccdriseCount σ + nrcdriseCount σ = σ.cycleDoubleRiseCount := by
  rw [ereccdriseCount, nrcdriseCount, cycleDoubleRiseCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Finset.mem_union, isCycleDoubleRiseAt_iff]; tauto
  · rw [Finset.disjoint_left]; intro i h1 h2; simp_all

theorem eareccpeakCount_add_nrcpeakCount (σ : Perm (Fin n)) :
    eareccpeakCount σ + nrcpeakCount σ = σ.cyclePeakCount := by
  rw [eareccpeakCount, nrcpeakCount, cyclePeakCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Finset.mem_union, isCyclePeakAt_iff]; tauto
  · rw [Finset.disjoint_left]; intro i h1 h2; simp_all

theorem eareccdfallCount_add_nrcdfallCount (σ : Perm (Fin n)) :
    eareccdfallCount σ + nrcdfallCount σ = σ.cycleDoubleFallCount := by
  rw [eareccdfallCount, nrcdfallCount, cycleDoubleFallCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Finset.mem_union, isCycleDoubleFallAt_iff]; tauto
  · rw [Finset.disjoint_left]; intro i h1 h2; simp_all

theorem rarCount_add_nrfixCount (σ : Perm (Fin n)) :
    rarCount σ + nrfixCount σ = σ.fixedPointCount := by
  rw [rarCount, nrfixCount, fixedPointCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Finset.mem_union]; tauto
  · rw [Finset.disjoint_left]; intro i h1 h2; simp_all

/-- Record and antirecord totals in terms of the 10-way classification. -/
theorem erecCount_eq_ereccval_add_ereccdrise (σ : Perm (Fin n)) :
    σ.exclusiveRecords.card = ereccvalCount σ + ereccdriseCount σ := by
  rw [ereccvalCount, ereccdriseCount, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, mem_ereccvalSet_iff, mem_ereccdriseSet_iff,
      isCycleValleyAt_iff, isCycleDoubleRiseAt_iff]
    constructor
    · intro h
      have hgt : i < σ i := lt_apply_of_mem_exclusiveRecords h
      rcases lt_trichotomy i (σ⁻¹ i) with hlt | heq | hgt'
      · exact Or.inl ⟨⟨hlt, hgt⟩, (mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hgt).mp h⟩
      · exact absurd (by simpa using congrArg σ heq : σ i = i) hgt.ne'
      · exact Or.inr ⟨⟨hgt', hgt⟩, (mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hgt).mp h⟩
    · rintro (⟨⟨_, hgt⟩, h0⟩ | ⟨⟨_, hgt⟩, h0⟩)
      · exact (mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hgt).mpr h0
      · exact (mem_exclusiveRecords_iff_upperNestingsAt_eq_zero hgt).mpr h0
  · rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_ereccvalSet_iff,
      mem_ereccdriseSet_iff, isCycleValleyAt_iff, isCycleDoubleRiseAt_iff] at h1 h2
    exact lt_asymm h1.1.1 h2.1.1

theorem arecCount_eq_earec_add_rar (σ : Perm (Fin n)) :
    σ.rightToLeftMinima.card = eareccpeakCount σ + eareccdfallCount σ + rarCount σ := by
  have heq : σ.rightToLeftMinima = σ.exclusiveAntirecords ∪ σ.recordAntirecords := by
    ext i; simp only [Finset.mem_union, mem_exclusiveAntirecords_iff, mem_recordAntirecords_iff]
    tauto
  have hdisj : Disjoint σ.exclusiveAntirecords σ.recordAntirecords := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [mem_exclusiveAntirecords_iff, mem_recordAntirecords_iff] at h1 h2
    exact h1.2 h2.1
  have hea : σ.exclusiveAntirecords.card = eareccpeakCount σ + eareccdfallCount σ := by
    rw [eareccpeakCount, eareccdfallCount, ← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_union, mem_eareccpeakSet_iff, mem_eareccdfallSet_iff,
        isCyclePeakAt_iff, isCycleDoubleFallAt_iff]
      constructor
      · intro h
        have hlt : σ i < i := apply_lt_of_mem_exclusiveAntirecords h
        rcases lt_trichotomy (σ⁻¹ i) i with h1 | heq' | h2
        · exact Or.inl ⟨⟨h1, hlt⟩, (mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hlt).mp h⟩
        · exact absurd (by simpa using congrArg σ heq' : i = σ i) hlt.ne'
        · exact Or.inr ⟨⟨hlt, h2⟩, (mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hlt).mp h⟩
      · rintro (⟨⟨_, hlt⟩, h0⟩ | ⟨⟨hlt, _⟩, h0⟩)
        · exact (mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hlt).mpr h0
        · exact (mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero hlt).mpr h0
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_eareccpeakSet_iff, mem_eareccdfallSet_iff,
        isCyclePeakAt_iff, isCycleDoubleFallAt_iff] at h1 h2
      exact lt_asymm h1.1.1 h2.1.2
  rw [heq, Finset.card_union_of_disjoint hdisj, hea, rarCount, rarSet]

end RecordCyclePartition

/-! ### Refined crossing and nesting statistics -/

section RefinedCrossNest

variable {n : ℕ}

/-- Upper crossings of type cycle valley (`ucrosscval`). -/
def ucrosscvalCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cycleValleySet, σ.upperCrossingsAt i

/-- Upper crossings of type cycle double rise (`ucrosscdrise`). -/
def ucrosscdriseCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cycleDoubleRiseSet, σ.upperCrossingsAt i

/-- Lower crossings of type cycle peak (`lcrosscpeak`). -/
def lcrosscpeakCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cyclePeakSet, σ.lowerCrossingsAt i

/-- Lower crossings of type cycle double fall (`lcrosscdfall`). -/
def lcrosscdfallCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cycleDoubleFallSet, σ.lowerCrossingsAt i

/-- Upper nestings of type cycle valley (`unestcval`). -/
def unestcvalCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cycleValleySet, σ.upperNestingsAt i

/-- Upper nestings of type cycle double rise (`unestcdrise`). -/
def unestcdriseCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cycleDoubleRiseSet, σ.upperNestingsAt i

/-- Lower nestings of type cycle peak (`lnestcpeak`). -/
def lnestcpeakCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cyclePeakSet, σ.lowerNestingsAt i

/-- Lower nestings of type cycle double fall (`lnestcdfall`). -/
def lnestcdfallCount (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.cycleDoubleFallSet, σ.lowerNestingsAt i

theorem ucrosscvalCount_def (σ : Perm (Fin n)) :
    ucrosscvalCount σ = ∑ i ∈ σ.cycleValleySet, σ.upperCrossingsAt i := rfl
theorem ucrosscdriseCount_def (σ : Perm (Fin n)) :
    ucrosscdriseCount σ = ∑ i ∈ σ.cycleDoubleRiseSet, σ.upperCrossingsAt i := rfl
theorem lcrosscpeakCount_def (σ : Perm (Fin n)) :
    lcrosscpeakCount σ = ∑ i ∈ σ.cyclePeakSet, σ.lowerCrossingsAt i := rfl
theorem lcrosscdfallCount_def (σ : Perm (Fin n)) :
    lcrosscdfallCount σ = ∑ i ∈ σ.cycleDoubleFallSet, σ.lowerCrossingsAt i := rfl
theorem unestcvalCount_def (σ : Perm (Fin n)) :
    unestcvalCount σ = ∑ i ∈ σ.cycleValleySet, σ.upperNestingsAt i := rfl
theorem unestcdriseCount_def (σ : Perm (Fin n)) :
    unestcdriseCount σ = ∑ i ∈ σ.cycleDoubleRiseSet, σ.upperNestingsAt i := rfl
theorem lnestcpeakCount_def (σ : Perm (Fin n)) :
    lnestcpeakCount σ = ∑ i ∈ σ.cyclePeakSet, σ.lowerNestingsAt i := rfl
theorem lnestcdfallCount_def (σ : Perm (Fin n)) :
    lnestcdfallCount σ = ∑ i ∈ σ.cycleDoubleFallSet, σ.lowerNestingsAt i := rfl

theorem ucrosscvalCount_add_ucrosscdriseCount (σ : Perm (Fin n)) :
    ucrosscvalCount σ + ucrosscdriseCount σ = σ.upperCrossings := by
  rw [ucrosscvalCount, ucrosscdriseCount,
    ← Finset.sum_union (disjoint_cycleValleySet_cycleDoubleRiseSet σ),
    ← excedanceSet_eq_cycleValleySet_union_cycleDoubleRiseSet, upperCrossings_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦
    upperCrossingsAt_eq_zero_of_le (not_lt.mp (mt (mem_excedanceSet_iff _ _).mpr h))

theorem unestcvalCount_add_unestcdriseCount (σ : Perm (Fin n)) :
    unestcvalCount σ + unestcdriseCount σ = σ.upperNestings := by
  rw [unestcvalCount, unestcdriseCount,
    ← Finset.sum_union (disjoint_cycleValleySet_cycleDoubleRiseSet σ),
    ← excedanceSet_eq_cycleValleySet_union_cycleDoubleRiseSet, upperNestings_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦
    upperNestingsAt_eq_zero_of_le (not_lt.mp (mt (mem_excedanceSet_iff _ _).mpr h))

theorem lcrosscpeakCount_add_lcrosscdfallCount (σ : Perm (Fin n)) :
    lcrosscpeakCount σ + lcrosscdfallCount σ = σ.lowerCrossings := by
  rw [lcrosscpeakCount, lcrosscdfallCount,
    ← Finset.sum_union (disjoint_cyclePeakSet_cycleDoubleFallSet σ),
    ← deficiencySet_eq_cyclePeakSet_union_cycleDoubleFallSet, lowerCrossings_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦
    lowerCrossingsAt_eq_zero_of_le (not_lt.mp (mt (mem_deficiencySet_iff _ _).mpr h))

theorem lnestcpeakCount_add_lnestcdfallCount (σ : Perm (Fin n)) :
    lnestcpeakCount σ + lnestcdfallCount σ = σ.lowerNestings := by
  rw [lnestcpeakCount, lnestcdfallCount,
    ← Finset.sum_union (disjoint_cyclePeakSet_cycleDoubleFallSet σ),
    ← deficiencySet_eq_cyclePeakSet_union_cycleDoubleFallSet, lowerNestings_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦
    lowerNestingsAt_eq_zero_of_le (not_lt.mp (mt (mem_deficiencySet_iff _ _).mpr h))

/-- Quadruplet-counting equivalence for `ucrosscvalCount`: `∑_{j ∈ Cval(σ)} ucross(j, σ)` equals
the number of quadruplets `i < j < k < l` with `k = σ i`, `l = σ j`, and `j < σ⁻¹ j`. -/
theorem ucrosscvalCount_eq_card_quadruplets (σ : Perm (Fin n)) :
    ucrosscvalCount σ =
      ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun q ↦
        q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
          q.2.2.1 = σ q.1 ∧ q.2.2.2 = σ q.2.1 ∧ q.2.1 < σ⁻¹ q.2.1).card := by
  rw [ucrosscvalCount]
  simp_rw [upperCrossingsAt_def]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ (x.2, x.1, σ x.2, σ x.1)) ?_ ?_ ?_
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, mem_cycleValleySet_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1, hx.2.2.1, hx.2.2.2, rfl, rfl, hx.1.1⟩
  · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2.1 (heq_of_eq h.1)
  · rintro ⟨i, j, k, l⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hij, hjk, hkl, rfl, rfl, hjinv⟩
    exact ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨(mem_cycleValleySet_iff _ _).mpr
      ⟨hjinv, lt_trans hjk hkl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk, hkl⟩⟩, rfl⟩

end RefinedCrossNest

/-! ### `(p, q)`-integers -/

section PQInteger

/-- The `(p, q)`-integer `[n]_{p, q} = ∑_{j=0}^{n-1} p^j q^{n-1-j}` in a commutative ring `A`. -/
def pqInt {A : Type*} [CommRing A] (p q : A) (n : ℕ) : A :=
  ∑ j ∈ Finset.range n, p ^ j * q ^ (n - 1 - j)

@[simp] theorem pqInt_zero {A : Type*} [CommRing A] (p q : A) : pqInt p q 0 = 0 := by
  simp [pqInt]

@[simp] theorem pqInt_one {A : Type*} [CommRing A] (p q : A) : pqInt p q 1 = 1 := by
  simp [pqInt]

theorem pqInt_succ {A : Type*} [CommRing A] (p q : A) (n : ℕ) :
    pqInt p q (n + 1) = q ^ n + p * pqInt p q n := by
  rw [pqInt, Finset.sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, one_mul, pqInt, Finset.mul_sum]
  rw [add_comm]
  refine congrArg (q ^ n + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hsub : n - (j + 1) = n - 1 - j := by omega
  rw [pow_succ', hsub]
  ring

/-- Evaluation of `[n]_{-1, 1}` as `0` for even `n` and `1` for odd `n`. -/
theorem pqInt_neg_one_one {A : Type*} [CommRing A] (n : ℕ) :
    pqInt (-1 : A) 1 n = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqInt_succ, one_pow, ih]
    by_cases hn : Even n
    · have ho : ¬ Even (n + 1) := (Nat.not_even_iff_odd.mpr hn.add_one)
      simp [hn, ho]
    · have he : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
      simp [hn, he]

/-- Alternating `(p, q)` specialization identity converting master weights into `[m]_{-p, q}`. -/
theorem sum_range_succ_alt_pq {A : Type*} [CommRing A] (p q x u : A) (m : ℕ) :
    (∑ l ∈ Finset.range (m + 1),
      (-1 : A) ^ l * (p ^ l * q ^ (m - l) * (if m - l = 0 then x else u))) =
      (-p) ^ m * x + q * pqInt (-p) q m * u := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, ↓reduceIte, pow_zero, mul_one]
  have hhead :
      ∑ l ∈ Finset.range m,
          (-1 : A) ^ l * (p ^ l * q ^ (m - l) * (if m - l = 0 then x else u)) =
        q * pqInt (-p) q m * u := by
    rw [pqInt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : l < m := Finset.mem_range.mp hl
    have hne : m - l ≠ 0 := by omega
    have hpow : q ^ (m - l) = q * q ^ (m - 1 - l) := by
      have hsucc : m - l = (m - 1 - l) + 1 := by omega
      rw [hsucc, pow_succ']
    rw [ite_eq_right hne, hpow, neg_pow]
    ring
  rw [hhead, add_comm, neg_pow]
  ring

/-- Definitional equation for `pqInt`. -/
theorem pqInt_def {A : Type*} [CommRing A] (p q : A) (n : ℕ) :
    pqInt p q n = ∑ j ∈ Finset.range n, p ^ j * q ^ (n - 1 - j) := rfl

end PQInteger

/-! ### Cycle-alternating permutations and parity-refined statistics on `Fin (2 * n)` -/

section CycleAltAndParity

/-- A permutation of `Fin m` is **cycle-alternating** if it has no cycle double rises, cycle
double falls, or fixed points. -/
def IsCycleAlt {m : ℕ} (σ : Perm (Fin m)) : Prop :=
  σ.cycleDoubleRiseSet = ∅ ∧ σ.cycleDoubleFallSet = ∅ ∧ σ.fixedPointFinset = ∅

theorem isCycleAlt_def {m : ℕ} (σ : Perm (Fin m)) :
    IsCycleAlt σ ↔
      σ.cycleDoubleRiseSet = ∅ ∧ σ.cycleDoubleFallSet = ∅ ∧ σ.fixedPointFinset = ∅ := Iff.rfl

/-- Decidability of `IsCycleAlt` on `Perm (Fin m)`. -/
@[instance_reducible]
def instDecidablePredIsCycleAlt {m : ℕ} : DecidablePred (@IsCycleAlt m) :=
  fun σ ↦ inferInstanceAs
    (Decidable (σ.cycleDoubleRiseSet = ∅ ∧ σ.cycleDoubleFallSet = ∅ ∧ σ.fixedPointFinset = ∅))

attribute [local instance] instDecidablePredIsCycleAlt

/-- Finset of all cycle-alternating permutations in `Perm (Fin (2 * n))`. -/
def cycleAltFinset (n : ℕ) : Finset (Perm (Fin (2 * n))) :=
  let _ : DecidablePred (@IsCycleAlt (2 * n)) := instDecidablePredIsCycleAlt
  Finset.univ.filter IsCycleAlt

@[simp] theorem mem_cycleAltFinset_iff {n : ℕ} (σ : Perm (Fin (2 * n))) :
    σ ∈ cycleAltFinset n ↔ IsCycleAlt σ := by
  simp [cycleAltFinset]

theorem isCycleAlt_iff_peak_or_valley {m : ℕ} (σ : Perm (Fin m)) :
    IsCycleAlt σ ↔ ∀ i : Fin m, σ.IsCyclePeakAt i ∨ σ.IsCycleValleyAt i := by
  rw [IsCycleAlt, Finset.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem,
    Finset.eq_empty_iff_forall_notMem]
  simp only [mem_cycleDoubleRiseSet_iff, mem_cycleDoubleFallSet_iff, mem_fixedPointFinset_iff,
    isCyclePeakAt_iff, isCycleValleyAt_iff]
  constructor
  · rintro ⟨hr, hf, hfix⟩ i
    rcases lt_trichotomy i (σ i) with hgt | heq | hlt
    · rcases lt_trichotomy i (σ⁻¹ i) with hlt' | heq' | hgt'
      · exact Or.inr ⟨hlt', hgt⟩
      · exact absurd (by simpa using congrArg σ heq' : σ i = i) hgt.ne'
      · exact absurd ⟨hgt', hgt⟩ (hr i)
    · exact absurd heq.symm (hfix i)
    · rcases lt_trichotomy (σ⁻¹ i) i with hlt' | heq' | hgt'
      · exact Or.inl ⟨hlt', hlt⟩
      · exact absurd (by simpa using congrArg σ heq' : i = σ i) hlt.ne'
      · exact absurd ⟨hlt, hgt'⟩ (hf i)
  · intro hpv
    refine ⟨fun i ⟨h1, h2⟩ ↦ ?_, fun i ⟨h1, h2⟩ ↦ ?_, fun i hfix ↦ ?_⟩
    · rcases hpv i with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> exact lt_asymm hbad (by assumption)
    · rcases hpv i with ⟨hbad, _⟩ | ⟨_, hbad⟩ <;> exact lt_asymm hbad (by assumption)
    · rcases hpv i with ⟨_, hbad⟩ | ⟨_, hbad⟩
      · exact absurd hfix hbad.ne
      · exact absurd hfix hbad.ne'

section ParityStats

variable {n : ℕ} (σ : Perm (Fin (2 * n)))

/-- Exclusive-antirecord cycle peaks at even 1-based indices (`Odd (i : ℕ)` in 0-based). -/
def eareccpeakevenCount : ℕ := ((eareccpeakSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card

/-- Exclusive-antirecord cycle peaks at odd 1-based indices (`Even (i : ℕ)` in 0-based). -/
def eareccpeakoddCount : ℕ := ((eareccpeakSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card

/-- Exclusive-record cycle valleys at even 1-based indices (`Odd (i : ℕ)` in 0-based). -/
def ereccvalevenCount : ℕ := ((ereccvalSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card

/-- Exclusive-record cycle valleys at odd 1-based indices (`Even (i : ℕ)` in 0-based). -/
def ereccvaloddCount : ℕ := ((ereccvalSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card

/-- Non-antirecord cycle peaks at even 1-based indices (`Odd (i : ℕ)` in 0-based). -/
def nrcpeakevenCount : ℕ := ((nrcpeakSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card

/-- Non-antirecord cycle peaks at odd 1-based indices (`Even (i : ℕ)` in 0-based). -/
def nrcpeakoddCount : ℕ := ((nrcpeakSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card

/-- Non-record cycle valleys at even 1-based indices (`Odd (i : ℕ)` in 0-based). -/
def nrcvalevenCount : ℕ := ((nrcvalSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card

/-- Non-record cycle valleys at odd 1-based indices (`Even (i : ℕ)` in 0-based). -/
def nrcvaloddCount : ℕ := ((nrcvalSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card

/-- Lower crossings at cycle peaks with even 1-based index (`Odd (i : ℕ)`). -/
def lcrosscpeakevenCount : ℕ :=
  ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.lowerCrossingsAt i

/-- Lower crossings at cycle peaks with odd 1-based index (`Even (i : ℕ)`). -/
def lcrosscpeakoddCount : ℕ :=
  ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), σ.lowerCrossingsAt i

/-- Upper crossings at cycle valleys with even 1-based index (`Odd (i : ℕ)`). -/
def ucrosscvalevenCount : ℕ :=
  ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.upperCrossingsAt i

/-- Upper crossings at cycle valleys with odd 1-based index (`Even (i : ℕ)`). -/
def ucrosscvaloddCount : ℕ :=
  ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), σ.upperCrossingsAt i

/-- Lower nestings at cycle peaks with even 1-based index (`Odd (i : ℕ)`). -/
def lnestcpeakevenCount : ℕ :=
  ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.lowerNestingsAt i

/-- Lower nestings at cycle peaks with odd 1-based index (`Even (i : ℕ)`). -/
def lnestcpeakoddCount : ℕ :=
  ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), σ.lowerNestingsAt i

/-- Upper nestings at cycle valleys with even 1-based index (`Odd (i : ℕ)`). -/
def unestcvalevenCount : ℕ :=
  ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.upperNestingsAt i

/-- Upper nestings at cycle valleys with odd 1-based index (`Even (i : ℕ)`). -/
def unestcvaloddCount : ℕ :=
  ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), σ.upperNestingsAt i

/-- Fixed points at even 1-based positions (`Odd (i : ℕ)` in 0-based `Fin (2 * n)`). -/
def evenfixSet : Finset (Fin (2 * n)) :=
  σ.fixedPointFinset.filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)

/-- Fixed points at odd 1-based positions (`Even (i : ℕ)` in 0-based `Fin (2 * n)`). -/
def oddfixSet : Finset (Fin (2 * n)) :=
  σ.fixedPointFinset.filter fun i : Fin (2 * n) ↦ Even (i : ℕ)

/-- Non-rar fixed points at even 1-based indices (`Odd (i : ℕ)`). -/
def evennrfixCount : ℕ := ((nrfixSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card

/-- Non-rar fixed points at odd 1-based indices (`Even (i : ℕ)`). -/
def oddnrfixCount : ℕ := ((nrfixSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card

/-- Record-antirecords at even 1-based indices (`Odd (i : ℕ)`). -/
def evenrarCount : ℕ := ((rarSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card

/-- Record-antirecords at odd 1-based indices (`Even (i : ℕ)`). -/
def oddrarCount : ℕ := ((rarSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card

/-- Sum of `psnest(i, σ)` over fixed points at even 1-based indices (`Odd (i : ℕ)`). -/
def epsnestCount : ℕ := ∑ i ∈ evenfixSet σ, σ.pseudoNestingsAt i

/-- Sum of `psnest(i, σ)` over fixed points at odd 1-based indices (`Even (i : ℕ)`). -/
def opsnestCount : ℕ := ∑ i ∈ oddfixSet σ, σ.pseudoNestingsAt i

theorem evenfixSet_def :
    evenfixSet σ = σ.fixedPointFinset.filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := rfl

@[simp, grind =] theorem mem_evenfixSet_iff (i : Fin (2 * n)) :
    i ∈ evenfixSet σ ↔ σ i = i ∧ Odd (i : ℕ) := by
  simp [evenfixSet]

theorem oddfixSet_def :
    oddfixSet σ = σ.fixedPointFinset.filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := rfl

@[simp, grind =] theorem mem_oddfixSet_iff (i : Fin (2 * n)) :
    i ∈ oddfixSet σ ↔ σ i = i ∧ Even (i : ℕ) := by
  simp [oddfixSet]

theorem eareccpeakevenCount_def :
    eareccpeakevenCount σ = ((eareccpeakSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card :=
  rfl

theorem eareccpeakoddCount_def :
    eareccpeakoddCount σ = ((eareccpeakSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card :=
  rfl

theorem ereccvalevenCount_def :
    ereccvalevenCount σ = ((ereccvalSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card :=
  rfl

theorem ereccvaloddCount_def :
    ereccvaloddCount σ = ((ereccvalSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card :=
  rfl

theorem nrcpeakevenCount_def :
    nrcpeakevenCount σ = ((nrcpeakSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card := rfl

theorem nrcpeakoddCount_def :
    nrcpeakoddCount σ = ((nrcpeakSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card := rfl

theorem nrcvalevenCount_def :
    nrcvalevenCount σ = ((nrcvalSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card := rfl

theorem nrcvaloddCount_def :
    nrcvaloddCount σ = ((nrcvalSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card := rfl

theorem lcrosscpeakevenCount_def :
    lcrosscpeakevenCount σ =
      ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.lowerCrossingsAt i :=
  rfl

theorem lcrosscpeakoddCount_def :
    lcrosscpeakoddCount σ =
      ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), σ.lowerCrossingsAt i :=
  rfl

theorem ucrosscvalevenCount_def :
    ucrosscvalevenCount σ =
      ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.upperCrossingsAt i :=
  rfl

theorem ucrosscvaloddCount_def :
    ucrosscvaloddCount σ =
      ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)),
        σ.upperCrossingsAt i := rfl

theorem lnestcpeakevenCount_def :
    lnestcpeakevenCount σ =
      ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.lowerNestingsAt i :=
  rfl

theorem lnestcpeakoddCount_def :
    lnestcpeakoddCount σ =
      ∑ i ∈ σ.cyclePeakSet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), σ.lowerNestingsAt i :=
  rfl

theorem unestcvalevenCount_def :
    unestcvalevenCount σ =
      ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), σ.upperNestingsAt i :=
  rfl

theorem unestcvaloddCount_def :
    unestcvaloddCount σ =
      ∑ i ∈ σ.cycleValleySet.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)),
        σ.upperNestingsAt i := rfl

theorem evennrfixCount_def :
    evennrfixCount σ = ((nrfixSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card := rfl

theorem oddnrfixCount_def :
    oddnrfixCount σ = ((nrfixSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card := rfl

theorem evenrarCount_def :
    evenrarCount σ = ((rarSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ)).card := rfl

theorem oddrarCount_def :
    oddrarCount σ = ((rarSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).card := rfl

theorem epsnestCount_def : epsnestCount σ = ∑ i ∈ evenfixSet σ, σ.pseudoNestingsAt i := rfl

theorem opsnestCount_def : opsnestCount σ = ∑ i ∈ oddfixSet σ, σ.pseudoNestingsAt i := rfl

theorem evenrarCount_add_oddrarCount : evenrarCount σ + oddrarCount σ = rarCount σ := by
  rw [evenrarCount, oddrarCount, rarCount, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (Nat.even_or_odd i).elim (fun he ↦ Or.inr ⟨h, he⟩) (fun ho ↦ Or.inl ⟨h, ho⟩)⟩
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact (Nat.not_odd_iff_even.mpr h2.2) h1.2

theorem evennrfixCount_add_oddnrfixCount : evennrfixCount σ + oddnrfixCount σ = nrfixCount σ := by
  rw [evennrfixCount, oddnrfixCount, nrfixCount, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (Nat.even_or_odd i).elim (fun he ↦ Or.inr ⟨h, he⟩) (fun ho ↦ Or.inl ⟨h, ho⟩)⟩
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact (Nat.not_odd_iff_even.mpr h2.2) h1.2

theorem epsnestCount_add_opsnestCount : epsnestCount σ + opsnestCount σ = σ.pseudoNestings := by
  rw [epsnestCount, opsnestCount, evenfixSet, oddfixSet, ← Finset.sum_union, pseudoNestings_def]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (Nat.even_or_odd i).elim (fun he ↦ Or.inr ⟨h, he⟩) (fun ho ↦ Or.inl ⟨h, ho⟩)⟩
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact (Nat.not_odd_iff_even.mpr h2.2) h1.2

end ParityStats

end CycleAltAndParity

/-! ### D-permutations -/

section DPermutations

/-- A permutation `σ : Perm (Fin (2 * n))` is a **D-permutation** if `i ≤ σ i` at every odd
1-based index (`Even (i : ℕ)`) and `σ i ≤ i` at every even 1-based index (`Odd (i : ℕ)`). -/
def IsDPerm {n : ℕ} (σ : Perm (Fin (2 * n))) : Prop :=
  ∀ i : Fin (2 * n), (Even (i : ℕ) → i ≤ σ i) ∧ (Odd (i : ℕ) → σ i ≤ i)

theorem isDPerm_def {n : ℕ} (σ : Perm (Fin (2 * n))) :
    IsDPerm σ ↔ ∀ i : Fin (2 * n), (Even (i : ℕ) → i ≤ σ i) ∧ (Odd (i : ℕ) → σ i ≤ i) :=
  Iff.rfl

/-- Decidability of `IsDPerm` on `Perm (Fin (2 * n))`. -/
@[instance_reducible]
def instDecidablePredIsDPerm {n : ℕ} : DecidablePred (@IsDPerm n) :=
  fun σ ↦ inferInstanceAs
    (Decidable (∀ i : Fin (2 * n), (Even (i : ℕ) → i ≤ σ i) ∧ (Odd (i : ℕ) → σ i ≤ i)))

attribute [local instance] instDecidablePredIsDPerm

/-- Finset of all D-permutations in `Perm (Fin (2 * n))`. -/
def dpermFinset (n : ℕ) : Finset (Perm (Fin (2 * n))) :=
  let _ : DecidablePred (@IsDPerm n) := instDecidablePredIsDPerm
  Finset.univ.filter IsDPerm

@[simp] theorem mem_dpermFinset_iff {n : ℕ} (σ : Perm (Fin (2 * n))) :
    σ ∈ dpermFinset n ↔ IsDPerm σ := by
  simp [dpermFinset]

theorem not_isCyclePeakAt_of_isDPerm_even {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsDPerm σ)
    {i : Fin (2 * n)} (hi : Even (i : ℕ)) : ¬ σ.IsCyclePeakAt i :=
  fun hp ↦ hp.2.not_ge ((hσ i).1 hi)

theorem not_isCycleDoubleFallAt_of_isDPerm_even {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsDPerm σ)
    {i : Fin (2 * n)} (hi : Even (i : ℕ)) : ¬ σ.IsCycleDoubleFallAt i :=
  fun hf ↦ hf.1.not_ge ((hσ i).1 hi)

theorem not_isCycleValleyAt_of_isDPerm_odd {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsDPerm σ)
    {i : Fin (2 * n)} (hi : Odd (i : ℕ)) : ¬ σ.IsCycleValleyAt i :=
  fun hv ↦ hv.2.not_ge ((hσ i).2 hi)

theorem not_isCycleDoubleRiseAt_of_isDPerm_odd {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsDPerm σ)
    {i : Fin (2 * n)} (hi : Odd (i : ℕ)) : ¬ σ.IsCycleDoubleRiseAt i :=
  fun hr ↦ hr.2.not_ge ((hσ i).2 hi)

end DPermutations

end Papers.arxiv_2306_11500
