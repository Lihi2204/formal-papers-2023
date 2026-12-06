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
# Variable Branching via GMI, Weak-GMI, and Full Strong Branching

This module formalizes the variable-selection rules and dual-bound properties of Sections 1, 4,
and Subsection 5.1 of Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch,
*"Branching via Cutting Plane Selection: Improving Hybrid Branching"* (`arXiv:2306.06050v2`):

1. **Fractional basic integer branching candidates and elementary subproblem partition**:
   characterizes membership in `branchingCandidates B J b` by non-integrality of `B.basicSol b`,
   establishes equivalence between emptiness of `branchingCandidates B J b` and mixed-integer
   feasibility in `mixedIntPoints J` and `milpStdFeasibleSet A b J`, and proves that elementary
   floor/ceiling branching on any `j ∈ branchingCandidates B J b` excludes `B.basicSol b` from
   both child LP relaxations while covering `milpStdFeasibleSet A b J`.
2. **GMI and weak-GMI cut-selection variable branching rules**: establishes reciprocal Euclidean
   norm formulas for `gmiBranchScore B J b j` and `weakGmiBranchScore B b j`, existence of greedy
   efficacy-maximizing candidates (`IsGMIBranchChoice` and `IsWeakGMIBranchChoice`) whenever
   `B.basicSol b ∉ mixedIntPoints J`, strict positivity on nonempty MILPs, and dominance
   `weakGmiBranchScore B b j ≤ gmiBranchScore B J b j` (strict whenever a nonbasic integer
   coordinate has tableau coefficient outside `[Int.fract (B.basicSol b j) - 1,
   Int.fract (B.basicSol b j)]`).
3. **Full strong branching child LP values and extended-real dual-bound gains**: defines the
   extended-real child LP optimal values `strongBranchDownVal` and `strongBranchUpVal`, the
   extended-real child gains `strongBranchDownGainEReal` and `strongBranchUpGainEReal`, the
   extended-real minimum gain `strongBranchMinGainEReal`, Achterberg (2005)'s `μ`-weighted gain
   `strongBranchWeightedGainEReal` and `ε`-product score `strongBranchProductScoreEReal`, and the
   `.toReal` projection `strongBranchMinGain` (avoiding unguarded `Real.sInf` totalization on empty
   child LPs), proving nonnegativity, infeasible-child `⊤` behavior, and closed-form evaluation
   from child LP minimizers.

## Main declarations

- `Papers.arxiv_2306_06050.mem_branchingCandidates_iff_notMem_intCast`,
  `Papers.arxiv_2306_06050.branchingCandidates_subset_carrier`,
  `Papers.arxiv_2306_06050.branchingCandidates_eq_empty_iff_mem_mixedIntPoints`,
  `Papers.arxiv_2306_06050.branchingCandidates_nonempty_iff_notMem_mixedIntPoints`,
  `Papers.arxiv_2306_06050.branchingCandidates_eq_empty_iff_mem_milpStdFeasibleSet`,
  `Papers.arxiv_2306_06050.elementary_branch_partition_of_mem_branchingCandidates`.
- `Papers.arxiv_2306_06050.gmiBranchScore_eq_one_div_norm`,
  `Papers.arxiv_2306_06050.weakGmiBranchScore_eq_one_div_norm`,
  `Papers.arxiv_2306_06050.exists_isGMIBranchChoice`,
  `Papers.arxiv_2306_06050.exists_isWeakGMIBranchChoice`,
  `Papers.arxiv_2306_06050.weakGmiBranchScore_pos`,
  `Papers.arxiv_2306_06050.weakGmiBranchScore_le_gmiBranchScore`,
  `Papers.arxiv_2306_06050.gmiBranchScore_pos`,
  `Papers.arxiv_2306_06050.weakGmiBranchScore_lt_gmiBranchScore_iff`,
  `Papers.arxiv_2306_06050.weakGmiBranchScore_lt_gmiBranchScore_of_exists_mem_diff`.
- `Papers.arxiv_2306_06050.strongBranchDownVal`,
  `Papers.arxiv_2306_06050.strongBranchUpVal`,
  `Papers.arxiv_2306_06050.strongBranchDownGainEReal`,
  `Papers.arxiv_2306_06050.strongBranchUpGainEReal`,
  `Papers.arxiv_2306_06050.strongBranchMinGainEReal`,
  `Papers.arxiv_2306_06050.strongBranchWeightedGainEReal`,
  `Papers.arxiv_2306_06050.strongBranchProductScoreEReal`,
  `Papers.arxiv_2306_06050.strongBranchMinGain`,
  `Papers.arxiv_2306_06050.le_strongBranchDownVal_and_upVal_of_forall_le`,
  `Papers.arxiv_2306_06050.isLPOptimal_le_strongBranchDownVal_and_upVal`,
  `Papers.arxiv_2306_06050.strongBranchMinGainEReal_nonneg`,
  `Papers.arxiv_2306_06050.strongBranchMinGainEReal_eq_of_child_min`,
  `Papers.arxiv_2306_06050.strongBranchWeightedGainEReal_nonneg`,
  `Papers.arxiv_2306_06050.strongBranchWeightedGainEReal_eq_of_child_min`,
  `Papers.arxiv_2306_06050.strongBranchProductScoreEReal_nonneg`,
  `Papers.arxiv_2306_06050.strongBranchProductScoreEReal_eq_of_child_min`,
  `Papers.arxiv_2306_06050.strongBranchMinGain_nonneg`,
  `Papers.arxiv_2306_06050.strongBranchMinGain_eq_of_child_min`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.06050v2`):

- Section 1: elementary variable-branching candidate sets and floor/ceiling
  subproblem partitions (`mem_branchingCandidates_iff_notMem_intCast`,
  `branchingCandidates_eq_empty_iff_mem_milpStdFeasibleSet`,
  `elementary_branch_partition_of_mem_branchingCandidates`).
- Section 4 and Subsection 5.1 (Table 1): `GMI`, `weak-GMI`, and `fullstrong`
  variable-selection rules
  (`gmiBranchScore_eq_one_div_norm`, `weakGmiBranchScore_eq_one_div_norm`,
  `exists_isGMIBranchChoice`, `exists_isWeakGMIBranchChoice`,
  `weakGmiBranchScore_lt_gmiBranchScore_iff`, `strongBranchDownVal`, `strongBranchUpVal`,
  `strongBranchMinGainEReal`, `strongBranchWeightedGainEReal`,
  `strongBranchProductScoreEReal`, `strongBranchMinGain`).

## Formalization notes

None in this module (the inline set-builder discrepancy in Section 1, line 101 is documented in
`Papers.arxiv_2306_06050.NotationDiscrepancies`).
-/

public section

open Set Optimization
open scoped Matrix

namespace Papers.arxiv_2306_06050

/-! ### 1. Fractional basic integer branching candidates and elementary subproblem partition -/

section BranchingCandidates
variable {m n : Type*} {A : Matrix m n ℝ}

/-- Membership in `branchingCandidates B J b` is equivalent to lying in `B.carrier` and `J` with
non-integral basic value `B.basicSol b j ∉ Set.range Int.cast`. -/
theorem mem_branchingCandidates_iff_notMem_intCast {B : SimplexBasis A} {J : Set n} {b : m → ℝ}
    {j : n} :
    j ∈ branchingCandidates B J b ↔
      j ∈ B.carrier ∧ j ∈ J ∧ B.basicSol b j ∉ range (Int.cast : ℤ → ℝ) := by
  rw [mem_branchingCandidates_iff, fract_pos_iff_notMem_range_intCast]

/-- Every branching candidate belongs to the simplex basis `B.carrier`. -/
theorem branchingCandidates_subset_carrier (B : SimplexBasis A) (J : Set n) (b : m → ℝ) :
    branchingCandidates B J b ⊆ B.carrier :=
  fun _ hj ↦ (mem_branchingCandidates_iff.mp hj).1

/-- `branchingCandidates B J b` is empty if and only if `B.basicSol b` satisfies all integrality
constraints in `J`. -/
theorem branchingCandidates_eq_empty_iff_mem_mixedIntPoints (B : SimplexBasis A) (J : Set n)
    (b : m → ℝ) :
    branchingCandidates B J b = ∅ ↔ B.basicSol b ∈ mixedIntPoints J := by
  rw [Finset.eq_empty_iff_forall_notMem, mem_mixedIntPoints_iff]
  refine ⟨fun hempty j hjJ ↦ ?_, fun hxJ j hj ↦ ?_⟩
  · by_cases hjB : j ∈ B.carrier
    · by_contra hno
      exact hempty j (mem_branchingCandidates_iff_notMem_intCast.mpr ⟨hjB, hjJ, hno⟩)
    · exact ⟨0, by rw [B.basicSol_of_notMem b hjB, Int.cast_zero]⟩
  · rcases mem_branchingCandidates_iff_notMem_intCast.mp hj with ⟨_, hjJ, hnot⟩
    exact hnot (hxJ j hjJ)

/-- `branchingCandidates B J b` is nonempty if and only if `B.basicSol b ∉ mixedIntPoints J`. -/
theorem branchingCandidates_nonempty_iff_notMem_mixedIntPoints (B : SimplexBasis A) (J : Set n)
    (b : m → ℝ) :
    (branchingCandidates B J b).Nonempty ↔ B.basicSol b ∉ mixedIntPoints J := by
  rw [Finset.nonempty_iff_ne_empty, Ne, branchingCandidates_eq_empty_iff_mem_mixedIntPoints]

/-- For a primal-feasible basic solution `B.basicSol b`, `branchingCandidates B J b = ∅` holds if
and only if `B.basicSol b ∈ milpStdFeasibleSet A b J`. -/
theorem branchingCandidates_eq_empty_iff_mem_milpStdFeasibleSet [Fintype n] (B : SimplexBasis A)
    (J : Set n) {b : m → ℝ} (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b)) :
    branchingCandidates B J b = ∅ ↔ B.basicSol b ∈ milpStdFeasibleSet A b J := by
  rw [branchingCandidates_eq_empty_iff_mem_mixedIntPoints, mem_milpStdFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨hfeas, h⟩, And.right⟩

/-- Elementary variable branching on any candidate `j ∈ branchingCandidates B J b` excludes
`B.basicSol b` from both child LP relaxations (`x j ≤ ⌊B.basicSol b j⌋` and
`⌈B.basicSol b j⌉ ≤ x j`) while covering `milpStdFeasibleSet A b J`. -/
theorem elementary_branch_partition_of_mem_branchingCandidates [Fintype n] [DecidableEq n]
    (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hj : j ∈ branchingCandidates B J b) :
    B.basicSol b ∉
        splitLeft {x | LinearProgramming.IsPrimalFeasible A b x} (elemSplitVec j)
          ⌊B.basicSol b j⌋ ∧
      B.basicSol b ∉
        splitRight {x | LinearProgramming.IsPrimalFeasible A b x} (elemSplitVec j)
          ⌊B.basicSol b j⌋ ∧
      splitRight {x | LinearProgramming.IsPrimalFeasible A b x} (elemSplitVec j)
          ⌊B.basicSol b j⌋ =
        {x | LinearProgramming.IsPrimalFeasible A b x} ∩
          {x | (⌈B.basicSol b j⌉ : ℝ) ≤ x j} ∧
      milpStdFeasibleSet A b J ⊆
        splitLeft {x | LinearProgramming.IsPrimalFeasible A b x} (elemSplitVec j)
            ⌊B.basicSol b j⌋ ∪
          splitRight {x | LinearProgramming.IsPrimalFeasible A b x} (elemSplitVec j)
            ⌊B.basicSol b j⌋ := by
  rcases mem_branchingCandidates_iff_notMem_intCast.mp hj with ⟨_, hjJ, hnot⟩
  have hexcl := notMem_splitLeft_and_notMem_splitRight_elemSplitVec_floor
    {x | LinearProgramming.IsPrimalFeasible A b x} hnot
  refine ⟨hexcl.1, hexcl.2, splitRight_elemSplitVec_floor_eq_ceil _ hnot, fun x hx ↦ ?_⟩
  exact (isSplitVector_elemSplitVec hjJ).inter_mixedIntPoints_subset_splitLeft_union_splitRight
    {x | LinearProgramming.IsPrimalFeasible A b x} ⌊B.basicSol b j⌋
    (mem_milpStdFeasibleSet_iff.mp hx)

end BranchingCandidates

/-! ### 2. GMI and weak-GMI cut-selection variable branching rules -/

section GMIBranchingRules
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

/-- Closed-form reciprocal Euclidean norm expression for `gmiBranchScore B J b j` on any
branching candidate `j ∈ branchingCandidates B J b`. -/
theorem gmiBranchScore_eq_one_div_norm (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hj : j ∈ branchingCandidates B J b) :
    gmiBranchScore B J b j =
      1 / ‖WithLp.toLp 2 (gmiCutVec J (B.tableauRowVec j) (B.basicSol b j))‖ := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, hjJ, _⟩
  rw [gmiBranchScore_def]
  exact B.cutEfficacy_neg_gmiCutVec_basicSol b hjB hjJ

/-- Closed-form reciprocal Euclidean norm expression for `weakGmiBranchScore B b j` on any
branching candidate `j ∈ branchingCandidates B J b`. -/
theorem weakGmiBranchScore_eq_one_div_norm (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hj : j ∈ branchingCandidates B J b) :
    weakGmiBranchScore B b j =
      1 / ‖WithLp.toLp 2 (gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j))‖ := by
  rw [weakGmiBranchScore_def]
  exact B.cutEfficacy_neg_gmiCutVec_basicSol b (mem_branchingCandidates_iff.mp hj).1
    (mem_singleton j)

/-- Whenever `B.basicSol b ∉ mixedIntPoints J`, there exists a candidate maximizing
`gmiBranchScore B J b`. -/
theorem exists_isGMIBranchChoice (B : SimplexBasis A) {J : Set n} {b : m → ℝ}
    (hnot : B.basicSol b ∉ mixedIntPoints J) :
    ∃ j, IsGMIBranchChoice B J b j := by
  simp only [isGMIBranchChoice_iff]
  exact Finset.exists_max_image (branchingCandidates B J b) (gmiBranchScore B J b)
    ((branchingCandidates_nonempty_iff_notMem_mixedIntPoints B J b).mpr hnot)

/-- Whenever `B.basicSol b ∉ mixedIntPoints J`, there exists a candidate maximizing
`weakGmiBranchScore B b`. -/
theorem exists_isWeakGMIBranchChoice (B : SimplexBasis A) {J : Set n} {b : m → ℝ}
    (hnot : B.basicSol b ∉ mixedIntPoints J) :
    ∃ j, IsWeakGMIBranchChoice B J b j := by
  simp only [isWeakGMIBranchChoice_iff]
  exact Finset.exists_max_image (branchingCandidates B J b) (weakGmiBranchScore B b)
    ((branchingCandidates_nonempty_iff_notMem_mixedIntPoints B J b).mpr hnot)

/-- On any nonempty MILP, every branching candidate `j ∈ branchingCandidates B J b` has strictly
positive weak-GMI branching score. -/
theorem weakGmiBranchScore_pos (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hne : (milpStdFeasibleSet A b J).Nonempty) (hj : j ∈ branchingCandidates B J b) :
    0 < weakGmiBranchScore B b j := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, hjJ, hfrac⟩
  rw [weakGmiBranchScore_def]
  exact B.cutEfficacy_weakGmi_pos_basicSol hne hjB hjJ hfrac

/-- On any nonempty MILP, `weakGmiBranchScore B b j ≤ gmiBranchScore B J b j` holds for every
`j ∈ branchingCandidates B J b`. -/
theorem weakGmiBranchScore_le_gmiBranchScore (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hne : (milpStdFeasibleSet A b J).Nonempty) (hj : j ∈ branchingCandidates B J b) :
    weakGmiBranchScore B b j ≤ gmiBranchScore B J b j := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, hjJ, hfrac⟩
  rw [weakGmiBranchScore_def, gmiBranchScore_def]
  exact B.cutEfficacy_weakGmi_le_gmi_basicSol hne hjB hjJ hfrac

/-- On any nonempty MILP, every branching candidate `j ∈ branchingCandidates B J b` has strictly
positive strengthened GMI branching score. -/
theorem gmiBranchScore_pos (B : SimplexBasis A) {J : Set n} {b : m → ℝ} {j : n}
    (hne : (milpStdFeasibleSet A b J).Nonempty) (hj : j ∈ branchingCandidates B J b) :
    0 < gmiBranchScore B J b j :=
  (weakGmiBranchScore_pos B hne hj).trans_le (weakGmiBranchScore_le_gmiBranchScore B hne hj)

/-- On any nonempty MILP, `weakGmiBranchScore B b j < gmiBranchScore B J b j` holds for
`j ∈ branchingCandidates B J b` if and only if some nonbasic integer coordinate `i ∈ J` has
`B.tableauCoeff j i` outside `[Int.fract (B.basicSol b j) - 1, Int.fract (B.basicSol b j)]`. -/
theorem weakGmiBranchScore_lt_gmiBranchScore_iff (B : SimplexBasis A) {J : Set n}
    {b : m → ℝ} {j : n} (hne : (milpStdFeasibleSet A b J).Nonempty)
    (hj : j ∈ branchingCandidates B J b) :
    weakGmiBranchScore B b j < gmiBranchScore B J b j ↔
      ∃ i ∉ B.carrier, i ∈ J ∧ B.tableauCoeff j i ∉
        Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j)) := by
  rcases mem_branchingCandidates_iff.mp hj with ⟨hjB, hjJ, hfrac⟩
  rw [weakGmiBranchScore_def, gmiBranchScore_def]
  exact B.cutEfficacy_weakGmi_lt_gmi_basicSol_iff hne hjB hjJ hfrac

/-- Strict strengthening of branching score `weakGmiBranchScore B b j < gmiBranchScore B J b j`
whenever some nonbasic integer coordinate `i ∈ J` has `B.tableauCoeff j i` outside
`[Int.fract (B.basicSol b j) - 1, Int.fract (B.basicSol b j)]`. -/
theorem weakGmiBranchScore_lt_gmiBranchScore_of_exists_mem_diff (B : SimplexBasis A) {J : Set n}
    {b : m → ℝ} {j : n} (hne : (milpStdFeasibleSet A b J).Nonempty)
    (hj : j ∈ branchingCandidates B J b)
    (hex : ∃ i ∉ B.carrier, i ∈ J ∧
      B.tableauCoeff j i ∉
        Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j))) :
    weakGmiBranchScore B b j < gmiBranchScore B J b j :=
  (weakGmiBranchScore_lt_gmiBranchScore_iff B hne hj).mpr hex

end GMIBranchingRules

/-! ### 3. Full strong branching child LP values and extended-real dual-bound gains -/

section StrongBranching
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Extended-real optimal objective value of the down-branch child LP relaxation
`splitLeft P (elemSplitVec j) ⌊xLP j⌋`. -/
noncomputable def strongBranchDownVal (c : n → ℝ) (P : Set (n → ℝ)) (j : n) (xLP : n → ℝ) :
    EReal :=
  milpOptValue c (splitLeft P (elemSplitVec j) ⌊xLP j⌋)

/-- Definitional equality for `strongBranchDownVal c P j xLP`. -/
theorem strongBranchDownVal_def (c : n → ℝ) (P : Set (n → ℝ)) (j : n) (xLP : n → ℝ) :
    strongBranchDownVal c P j xLP = milpOptValue c (splitLeft P (elemSplitVec j) ⌊xLP j⌋) := by
  unfold strongBranchDownVal; rfl

/-- Extended-real optimal objective value of the up-branch child LP relaxation
`splitRight P (elemSplitVec j) ⌊xLP j⌋`. -/
noncomputable def strongBranchUpVal (c : n → ℝ) (P : Set (n → ℝ)) (j : n) (xLP : n → ℝ) :
    EReal :=
  milpOptValue c (splitRight P (elemSplitVec j) ⌊xLP j⌋)

/-- Definitional equality for `strongBranchUpVal c P j xLP`. -/
theorem strongBranchUpVal_def (c : n → ℝ) (P : Set (n → ℝ)) (j : n) (xLP : n → ℝ) :
    strongBranchUpVal c P j xLP = milpOptValue c (splitRight P (elemSplitVec j) ⌊xLP j⌋) := by
  unfold strongBranchUpVal; rfl

/-- Extended-real down-branch dual-bound gain `strongBranchDownVal c P j xLP - c ⬝ᵥ xLP` (yielding
`⊤` when the down-branch child LP is infeasible). -/
noncomputable def strongBranchDownGainEReal (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) : EReal :=
  strongBranchDownVal c P j xLP - ((c ⬝ᵥ xLP : ℝ) : EReal)

/-- Definitional equality for `strongBranchDownGainEReal c P xLP j`. -/
theorem strongBranchDownGainEReal_def (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    strongBranchDownGainEReal c P xLP j =
      strongBranchDownVal c P j xLP - ((c ⬝ᵥ xLP : ℝ) : EReal) := by
  unfold strongBranchDownGainEReal; rfl

/-- Extended-real up-branch dual-bound gain `strongBranchUpVal c P j xLP - c ⬝ᵥ xLP` (yielding
`⊤` when the up-branch child LP is infeasible). -/
noncomputable def strongBranchUpGainEReal (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) : EReal :=
  strongBranchUpVal c P j xLP - ((c ⬝ᵥ xLP : ℝ) : EReal)

/-- Definitional equality for `strongBranchUpGainEReal c P xLP j`. -/
theorem strongBranchUpGainEReal_def (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    strongBranchUpGainEReal c P xLP j =
      strongBranchUpVal c P j xLP - ((c ⬝ᵥ xLP : ℝ) : EReal) := by
  unfold strongBranchUpGainEReal; rfl

/-- Extended-real worst-case dual-bound gain of full strong branching on variable `j` at `xLP`,
defined as `min (strongBranchDownVal c P j xLP) (strongBranchUpVal c P j xLP) - c ⬝ᵥ xLP` in
`EReal` (handling infeasible `⊤` and unbounded `⊥` child LPs faithfully without `Real.sInf`
totalization). -/
noncomputable def strongBranchMinGainEReal (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) : EReal :=
  min (strongBranchDownVal c P j xLP) (strongBranchUpVal c P j xLP) - ((c ⬝ᵥ xLP : ℝ) : EReal)

/-- Definitional equality for `strongBranchMinGainEReal c P xLP j`. -/
theorem strongBranchMinGainEReal_def (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    strongBranchMinGainEReal c P xLP j =
      min (strongBranchDownVal c P j xLP) (strongBranchUpVal c P j xLP) -
        ((c ⬝ᵥ xLP : ℝ) : EReal) := by
  unfold strongBranchMinGainEReal; rfl

private lemma ereal_min_sub_coe (a b : EReal) (r : ℝ) :
    min a b - (r : EReal) = min (a - (r : EReal)) (b - (r : EReal)) := by
  have hmono : Monotone (fun x : EReal ↦ x - (r : EReal)) := by
    intro x y hxy
    simpa only [sub_eq_add_neg] using add_le_add hxy (le_refl (-(r : EReal)))
  exact hmono.map_min

/-- Equivalence of `strongBranchMinGainEReal` with the minimum of the two extended-real child
gains `strongBranchDownGainEReal` and `strongBranchUpGainEReal`. -/
theorem strongBranchMinGainEReal_eq_min_gains (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) :
    strongBranchMinGainEReal c P xLP j =
      min (strongBranchDownGainEReal c P xLP j) (strongBranchUpGainEReal c P xLP j) := by
  rw [strongBranchMinGainEReal_def, strongBranchDownGainEReal_def, strongBranchUpGainEReal_def]
  exact ereal_min_sub_coe _ _ _

/-- Achterberg (2005) `μ`-weighted strong-branching dual-bound gain in `EReal`:
`(1 - μ) * min Δ⁻ Δ⁺ + μ * max Δ⁻ Δ⁺`, generalizing `strongBranchMinGainEReal` (`μ = 0`). -/
noncomputable def strongBranchWeightedGainEReal (μ : ℝ) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) : EReal :=
  let d := strongBranchDownGainEReal c P xLP j
  let u := strongBranchUpGainEReal c P xLP j
  ((1 - μ : ℝ) : EReal) * min d u + ((μ : ℝ) : EReal) * max d u

/-- Definitional equality for `strongBranchWeightedGainEReal μ c P xLP j`. -/
theorem strongBranchWeightedGainEReal_def (μ : ℝ) (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) :
    strongBranchWeightedGainEReal μ c P xLP j =
      ((1 - μ : ℝ) : EReal) *
          min (strongBranchDownGainEReal c P xLP j) (strongBranchUpGainEReal c P xLP j) +
        ((μ : ℝ) : EReal) *
          max (strongBranchDownGainEReal c P xLP j) (strongBranchUpGainEReal c P xLP j) := by
  unfold strongBranchWeightedGainEReal; rfl

/-- At weight `μ = 0`, `strongBranchWeightedGainEReal 0` coincides with `strongBranchMinGainEReal`.
-/
theorem strongBranchWeightedGainEReal_zero (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    strongBranchWeightedGainEReal 0 c P xLP j = strongBranchMinGainEReal c P xLP j := by
  rw [strongBranchWeightedGainEReal_def, strongBranchMinGainEReal_eq_min_gains]
  simp

/-- Achterberg (2005) `ε`-product strong-branching score in `EReal`:
`max Δ⁻ ε * max Δ⁺ ε` (assigning `⊤` whenever `0 < ε`, `xLP` is LP-optimal, and either child LP
is infeasible). -/
noncomputable def strongBranchProductScoreEReal (ε : ℝ) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) : EReal :=
  max (strongBranchDownGainEReal c P xLP j) (ε : EReal) *
    max (strongBranchUpGainEReal c P xLP j) (ε : EReal)

/-- Definitional equality for `strongBranchProductScoreEReal ε c P xLP j`. -/
theorem strongBranchProductScoreEReal_def (ε : ℝ) (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) :
    strongBranchProductScoreEReal ε c P xLP j =
      max (strongBranchDownGainEReal c P xLP j) (ε : EReal) *
        max (strongBranchUpGainEReal c P xLP j) (ε : EReal) := by
  unfold strongBranchProductScoreEReal; rfl

/-- Real-valued worst-case dual-bound gain `(strongBranchMinGainEReal c P xLP j).toReal`
(eliminating `Real.sInf ∅ = 0` totalization when a single child LP is infeasible; general branching
uses `strongBranchMinGainEReal` directly in `EReal`). -/
noncomputable def strongBranchMinGain (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) : ℝ :=
  (strongBranchMinGainEReal c P xLP j).toReal

/-- Definitional equality for `strongBranchMinGain c P xLP j`. -/
theorem strongBranchMinGain_def (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n) :
    strongBranchMinGain c P xLP j = (strongBranchMinGainEReal c P xLP j).toReal := by
  unfold strongBranchMinGain; rfl

/-- Whenever `xLP` minimizes `c ⬝ᵥ ·` across `P`, both strong-branching child LP optimal values
are bounded below by `c ⬝ᵥ xLP`. -/
theorem le_strongBranchDownVal_and_upVal_of_forall_le {c : n → ℝ} {P : Set (n → ℝ)} {xLP : n → ℝ}
    (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x) (j : n) :
    ((c ⬝ᵥ xLP : ℝ) : EReal) ≤ strongBranchDownVal c P j xLP ∧
      ((c ⬝ᵥ xLP : ℝ) : EReal) ≤ strongBranchUpVal c P j xLP := by
  rw [strongBranchDownVal_def, strongBranchUpVal_def]
  exact ⟨le_milpOptValue_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr
      (hopt x (mem_splitLeft_iff.mp hx).1),
    le_milpOptValue_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr
      (hopt x (mem_splitRight_iff.mp hx).1)⟩

/-- Specialization of `le_strongBranchDownVal_and_upVal_of_forall_le` to `IsLPOptimal`. -/
theorem isLPOptimal_le_strongBranchDownVal_and_upVal {m : Type*} {A : Matrix m n ℝ} {b : m → ℝ}
    {l u : n → EReal} {c xLP : n → ℝ} (hopt : IsLPOptimal A b l u c xLP) (j : n) :
    ((c ⬝ᵥ xLP : ℝ) : EReal) ≤ strongBranchDownVal c (lpRelaxSet A b l u) j xLP ∧
      ((c ⬝ᵥ xLP : ℝ) : EReal) ≤ strongBranchUpVal c (lpRelaxSet A b l u) j xLP :=
  le_strongBranchDownVal_and_upVal_of_forall_le (isLPOptimal_iff.mp hopt).2 j

/-- Nonnegativity of `strongBranchDownGainEReal` and `strongBranchUpGainEReal` when `xLP` minimizes
`c ⬝ᵥ ·` across `P`. -/
theorem strongBranchDownGainEReal_and_upGainEReal_nonneg {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP : n → ℝ} (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x) (j : n) :
    0 ≤ strongBranchDownGainEReal c P xLP j ∧ 0 ≤ strongBranchUpGainEReal c P xLP j := by
  have h := le_strongBranchDownVal_and_upVal_of_forall_le hopt j
  rw [strongBranchDownGainEReal_def, strongBranchUpGainEReal_def]
  exact ⟨EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)) |>.mpr h.1,
    EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)) |>.mpr h.2⟩

/-- Whenever `xLP` minimizes `c ⬝ᵥ ·` across `P`, the extended-real strong-branching gain
`strongBranchMinGainEReal c P xLP j` is unconditionally nonnegative. -/
theorem strongBranchMinGainEReal_nonneg {c : n → ℝ} {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n}
    (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x) :
    0 ≤ strongBranchMinGainEReal c P xLP j := by
  rw [strongBranchMinGainEReal_eq_min_gains]
  have h := strongBranchDownGainEReal_and_upGainEReal_nonneg hopt j
  exact le_min h.1 h.2

/-- Nonnegativity of `strongBranchWeightedGainEReal μ` for `μ ∈ [0, 1]` whenever `xLP` minimizes
`c ⬝ᵥ ·` across `P`. -/
theorem strongBranchWeightedGainEReal_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {c : n → ℝ}
    {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x) :
    0 ≤ strongBranchWeightedGainEReal μ c P xLP j := by
  rw [strongBranchWeightedGainEReal_def]
  have hg := strongBranchDownGainEReal_and_upGainEReal_nonneg hopt j
  have hmin : 0 ≤ min (strongBranchDownGainEReal c P xLP j)
      (strongBranchUpGainEReal c P xLP j) := le_min hg.1 hg.2
  have hmax : 0 ≤ max (strongBranchDownGainEReal c P xLP j)
      (strongBranchUpGainEReal c P xLP j) := le_max_of_le_left hg.1
  exact add_nonneg (mul_nonneg (EReal.coe_nonneg.mpr (sub_nonneg.mpr hμ1)) hmin)
    (mul_nonneg (EReal.coe_nonneg.mpr hμ0) hmax)

/-- Nonnegativity of `strongBranchProductScoreEReal ε` for `0 ≤ ε` (unconditionally whenever `xLP`
minimizes `c ⬝ᵥ ·` across `P`, or in general since `max · ε ≥ ε` when `0 ≤ ε`). -/
theorem strongBranchProductScoreEReal_nonneg {ε : ℝ} (hε : 0 ≤ ε) (c : n → ℝ) (P : Set (n → ℝ))
    (xLP : n → ℝ) (j : n) :
    0 ≤ strongBranchProductScoreEReal ε c P xLP j := by
  rw [strongBranchProductScoreEReal_def]
  exact mul_nonneg (le_trans (EReal.coe_nonneg.mpr hε) (le_max_right _ _))
    (le_trans (EReal.coe_nonneg.mpr hε) (le_max_right _ _))

/-- If both child LP subproblems are infeasible (empty), `strongBranchMinGainEReal` equals `⊤`. -/
theorem strongBranchMinGainEReal_eq_top_of_empty (c : n → ℝ) (P : Set (n → ℝ)) (xLP : n → ℝ)
    (j : n) (hL : splitLeft P (elemSplitVec j) ⌊xLP j⌋ = ∅)
    (hR : splitRight P (elemSplitVec j) ⌊xLP j⌋ = ∅) :
    strongBranchMinGainEReal c P xLP j = ⊤ := by
  rw [strongBranchMinGainEReal_def, strongBranchDownVal_def, strongBranchUpVal_def, hL, hR,
    milpOptValue_empty, min_self]
  exact EReal.top_sub_coe (c ⬝ᵥ xLP)

/-- If `0 < μ ≤ 1`, `xLP` minimizes `c ⬝ᵥ ·` on `P`, and at least one child LP is infeasible,
then `strongBranchWeightedGainEReal μ` equals `⊤`. -/
theorem strongBranchWeightedGainEReal_eq_top_of_empty {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {c : n → ℝ} {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n} (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x)
    (hinf : splitLeft P (elemSplitVec j) ⌊xLP j⌋ = ∅ ∨
      splitRight P (elemSplitVec j) ⌊xLP j⌋ = ∅) :
    strongBranchWeightedGainEReal μ c P xLP j = ⊤ := by
  have hg := strongBranchDownGainEReal_and_upGainEReal_nonneg hopt j
  have hmax : max (strongBranchDownGainEReal c P xLP j)
      (strongBranchUpGainEReal c P xLP j) = ⊤ := by
    rcases hinf with hL | hR
    · have hd : strongBranchDownGainEReal c P xLP j = ⊤ := by
        rw [strongBranchDownGainEReal_def, strongBranchDownVal_def, hL, milpOptValue_empty]
        exact EReal.top_sub_coe _
      rw [hd, max_eq_left le_top]
    · have hu : strongBranchUpGainEReal c P xLP j = ⊤ := by
        rw [strongBranchUpGainEReal_def, strongBranchUpVal_def, hR, milpOptValue_empty]
        exact EReal.top_sub_coe _
      rw [hu, max_eq_right le_top]
  rw [strongBranchWeightedGainEReal_def, hmax, EReal.coe_mul_top_of_pos hμ0]
  have ht1 : 0 ≤ ((1 - μ : ℝ) : EReal) * min (strongBranchDownGainEReal c P xLP j)
      (strongBranchUpGainEReal c P xLP j) :=
    mul_nonneg (EReal.coe_nonneg.mpr (sub_nonneg.mpr hμ1)) (le_min hg.1 hg.2)
  exact EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) ht1)

/-- If `0 < ε` and at least one child LP is infeasible, then `strongBranchProductScoreEReal ε`
equals `⊤`. -/
theorem strongBranchProductScoreEReal_eq_top_of_empty {ε : ℝ} (hε : 0 < ε) (c : n → ℝ)
    (P : Set (n → ℝ)) (xLP : n → ℝ) (j : n)
    (hinf : splitLeft P (elemSplitVec j) ⌊xLP j⌋ = ∅ ∨
      splitRight P (elemSplitVec j) ⌊xLP j⌋ = ∅) :
    strongBranchProductScoreEReal ε c P xLP j = ⊤ := by
  have hposL : (0 : EReal) < max (strongBranchDownGainEReal c P xLP j) (ε : EReal) :=
    lt_of_lt_of_le (EReal.coe_pos.mpr hε) (le_max_right _ _)
  have hposR : (0 : EReal) < max (strongBranchUpGainEReal c P xLP j) (ε : EReal) :=
    lt_of_lt_of_le (EReal.coe_pos.mpr hε) (le_max_right _ _)
  rw [strongBranchProductScoreEReal_def]
  rcases hinf with hL | hR
  · have hd : strongBranchDownGainEReal c P xLP j = ⊤ := by
      rw [strongBranchDownGainEReal_def, strongBranchDownVal_def, hL, milpOptValue_empty]
      exact EReal.top_sub_coe _
    rw [hd, max_eq_left le_top]
    exact EReal.top_mul_of_pos hposR
  · have hu : strongBranchUpGainEReal c P xLP j = ⊤ := by
      rw [strongBranchUpGainEReal_def, strongBranchUpVal_def, hR, milpOptValue_empty]
      exact EReal.top_sub_coe _
    rw [hu, max_eq_left le_top]
    exact EReal.mul_top_of_pos hposL

omit [DecidableEq n] in
private lemma milpOptValue_eq_coe_of_child_min {c : n → ℝ} {S : Set (n → ℝ)} {x₀ : n → ℝ}
    (hmem : x₀ ∈ S) (hmin : ∀ x ∈ S, c ⬝ᵥ x₀ ≤ c ⬝ᵥ x) :
    milpOptValue c S = ((c ⬝ᵥ x₀ : ℝ) : EReal) :=
  le_antisymm (milpOptValue_le_of_mem hmem)
    (le_milpOptValue_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hmin x hx))

/-- Closed-form evaluation of `strongBranchDownGainEReal` and `strongBranchUpGainEReal` from
explicit child LP minimizers `xL` and `xR`. -/
theorem strongBranchDownGainEReal_and_upGainEReal_eq_of_child_min {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP xL xR : n → ℝ} {j : n}
    (hxL : xL ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋)
    (hminL : ∀ x ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xL ≤ c ⬝ᵥ x)
    (hxR : xR ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋)
    (hminR : ∀ x ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xR ≤ c ⬝ᵥ x) :
    strongBranchDownGainEReal c P xLP j = ((c ⬝ᵥ xL - c ⬝ᵥ xLP : ℝ) : EReal) ∧
      strongBranchUpGainEReal c P xLP j = ((c ⬝ᵥ xR - c ⬝ᵥ xLP : ℝ) : EReal) := by
  rw [strongBranchDownGainEReal_def, strongBranchUpGainEReal_def,
    strongBranchDownVal_def, strongBranchUpVal_def,
    milpOptValue_eq_coe_of_child_min hxL hminL, milpOptValue_eq_coe_of_child_min hxR hminR,
    ← EReal.coe_sub, ← EReal.coe_sub]
  exact ⟨rfl, rfl⟩

/-- Closed-form evaluation of `strongBranchMinGainEReal c P xLP j` from explicit child LP
minimizers `xL` and `xR`. -/
theorem strongBranchMinGainEReal_eq_of_child_min {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP xL xR : n → ℝ} {j : n}
    (hxL : xL ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋)
    (hminL : ∀ x ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xL ≤ c ⬝ᵥ x)
    (hxR : xR ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋)
    (hminR : ∀ x ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xR ≤ c ⬝ᵥ x) :
    strongBranchMinGainEReal c P xLP j =
      ((min (c ⬝ᵥ xL - c ⬝ᵥ xLP) (c ⬝ᵥ xR - c ⬝ᵥ xLP) : ℝ) : EReal) := by
  have hmono : Monotone (fun r : ℝ ↦ (r : EReal)) := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  obtain ⟨hL, hR⟩ := strongBranchDownGainEReal_and_upGainEReal_eq_of_child_min hxL hminL hxR hminR
  rw [strongBranchMinGainEReal_eq_min_gains, hL, hR, ← hmono.map_min]

/-- Closed-form evaluation of `strongBranchWeightedGainEReal μ c P xLP j` from explicit child LP
minimizers `xL` and `xR`. -/
theorem strongBranchWeightedGainEReal_eq_of_child_min (μ : ℝ) {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP xL xR : n → ℝ} {j : n}
    (hxL : xL ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋)
    (hminL : ∀ x ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xL ≤ c ⬝ᵥ x)
    (hxR : xR ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋)
    (hminR : ∀ x ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xR ≤ c ⬝ᵥ x) :
    strongBranchWeightedGainEReal μ c P xLP j =
      (((1 - μ) * min (c ⬝ᵥ xL - c ⬝ᵥ xLP) (c ⬝ᵥ xR - c ⬝ᵥ xLP) +
        μ * max (c ⬝ᵥ xL - c ⬝ᵥ xLP) (c ⬝ᵥ xR - c ⬝ᵥ xLP) : ℝ) : EReal) := by
  have hmono : Monotone (fun r : ℝ ↦ (r : EReal)) := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  obtain ⟨hL, hR⟩ := strongBranchDownGainEReal_and_upGainEReal_eq_of_child_min hxL hminL hxR hminR
  rw [strongBranchWeightedGainEReal_def, hL, hR, ← hmono.map_min, ← hmono.map_max,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- Closed-form evaluation of `strongBranchProductScoreEReal ε c P xLP j` from explicit child LP
minimizers `xL` and `xR`. -/
theorem strongBranchProductScoreEReal_eq_of_child_min (ε : ℝ) {c : n → ℝ} {P : Set (n → ℝ)}
    {xLP xL xR : n → ℝ} {j : n}
    (hxL : xL ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋)
    (hminL : ∀ x ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xL ≤ c ⬝ᵥ x)
    (hxR : xR ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋)
    (hminR : ∀ x ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xR ≤ c ⬝ᵥ x) :
    strongBranchProductScoreEReal ε c P xLP j =
      ((max (c ⬝ᵥ xL - c ⬝ᵥ xLP) ε * max (c ⬝ᵥ xR - c ⬝ᵥ xLP) ε : ℝ) : EReal) := by
  have hmono : Monotone (fun r : ℝ ↦ (r : EReal)) := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  obtain ⟨hL, hR⟩ := strongBranchDownGainEReal_and_upGainEReal_eq_of_child_min hxL hminL hxR hminR
  rw [strongBranchProductScoreEReal_def, hL, hR, ← hmono.map_max, ← hmono.map_max, ← EReal.coe_mul]

/-- Unconditional nonnegativity of `strongBranchMinGain c P xLP j` whenever `xLP` minimizes
`c ⬝ᵥ ·` across `P`. -/
theorem strongBranchMinGain_nonneg_of_forall_le {c : n → ℝ} {P : Set (n → ℝ)} {xLP : n → ℝ}
    {j : n} (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x) :
    0 ≤ strongBranchMinGain c P xLP j := by
  rw [strongBranchMinGain_def]
  exact EReal.toReal_nonneg (strongBranchMinGainEReal_nonneg hopt)

/-- Whenever `xLP` minimizes `c ⬝ᵥ ·` across `P` and both child subproblems are nonempty,
`strongBranchMinGain c P xLP j` is nonnegative. -/
theorem strongBranchMinGain_nonneg {c : n → ℝ} {P : Set (n → ℝ)} {xLP : n → ℝ} {j : n}
    (hopt : ∀ x ∈ P, c ⬝ᵥ xLP ≤ c ⬝ᵥ x)
    (_hL : (splitLeft P (elemSplitVec j) ⌊xLP j⌋).Nonempty)
    (_hR : (splitRight P (elemSplitVec j) ⌊xLP j⌋).Nonempty) :
    0 ≤ strongBranchMinGain c P xLP j :=
  strongBranchMinGain_nonneg_of_forall_le hopt

/-- Closed-form evaluation of `strongBranchMinGain c P xLP j` from explicit child LP minimizers
`xL` and `xR`. -/
theorem strongBranchMinGain_eq_of_child_min {c : n → ℝ} {P : Set (n → ℝ)} {xLP xL xR : n → ℝ}
    {j : n} (hxL : xL ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋)
    (hminL : ∀ x ∈ splitLeft P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xL ≤ c ⬝ᵥ x)
    (hxR : xR ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋)
    (hminR : ∀ x ∈ splitRight P (elemSplitVec j) ⌊xLP j⌋, c ⬝ᵥ xR ≤ c ⬝ᵥ x) :
    strongBranchMinGain c P xLP j = min (c ⬝ᵥ xL - c ⬝ᵥ xLP) (c ⬝ᵥ xR - c ⬝ᵥ xLP) := by
  rw [strongBranchMinGain_def, strongBranchMinGainEReal_eq_of_child_min hxL hminL hxR hminR,
    EReal.toReal_coe]

end StrongBranching

end Papers.arxiv_2306_06050
