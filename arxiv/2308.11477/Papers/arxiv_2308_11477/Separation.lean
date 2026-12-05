module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krunal Kishor Patel, Guy Desaulniers,
   Andrea Lodi, "An improved column-generation-based matheuristic for learning classification
   trees", arXiv:2308.11477 (v1), https://arxiv.org/abs/2308.11477. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11477.MasterProblem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Separation Model for Unlabeled Row-Coverage Cutting Planes

Formalizes the constraint-programming separation model (`\label{cut_gen}`, Section 3.3) of
Patel, Desaulniers, and Lodi (`arXiv:2308.11477v1`), proving that every unlabeled row induces a
feasible separation solution and conversely every feasible separation solution is realized by an
explicit unlabeled feature vector `v : F → ℝ` whose row-coverage sum (`\ref{beta}`) equals the
separation objective (`\ref{sep_obj1}`).

## Main declarations

- `Papers.arxiv_2308_11477.allCandidateSplits`, `Papers.arxiv_2308_11477.activePaths`,
  `Papers.arxiv_2308_11477.leftSplits`, `Papers.arxiv_2308_11477.rightSplits`: index sets `S`,
  `DP = {p | x^*_p > 0}`, `L_p`, and `R_p` of Table 4.
- `Papers.arxiv_2308_11477.separationObjective`,
  `Papers.arxiv_2308_11477.IsSeparationFeasible`: objective (`\ref{sep_obj1}`) and constraints
  (`\ref{path_split_link}`)--(`\ref{split_consistency}`) of the separation model.
- `Papers.arxiv_2308_11477.rowToSeparation_isFeasible`,
  `separationObjective_rowToSeparation_eq`: soundness of on arbitrary labeled or unlabeled
  feature vectors `v : F → ℝ`.
- `Papers.arxiv_2308_11477.realizeUnlabeledRow`,
  `Papers.arxiv_2308_11477.isSeparationFeasible_realizable`: constructive threshold-interval
  realizability of every feasible separation assignment `(ψ, θ)` by an unlabeled row `v : F → ℝ`.
- `Papers.arxiv_2308_11477.separationObjective_le_one_of_isMasterNewFeasible`,
  `Papers.arxiv_2308_11477.not_isMasterNewFeasible_of_separationObjective_gt_one`: validity of
  the generated beta-cuts on integer master solutions and fractionality certification when the
  separation objective exceeds `1`.

## Source correspondence

Formalizes `DTreeCGNew.tex` (`arXiv:2308.11477v1`, Section 3.3
`\label{sec:sepmasterrow}`, Table 4 `\label{tab:cutgennotations}`, eqs. (6)–(7), and model
`\label{cut_gen}` eqs. (8a)–(8e)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11477

/-! ### 1. Separation Model Index Sets, Objective, and Constraints -/

section SeparationModel
variable {k : ℕ} {F T : Type*} [DecidableEq F] [Fintype T]

/-- Union `S = ⋃_{j ∈ N_{int}} S_j` of all candidate split checks across internal nodes. -/
noncomputable def allCandidateSplits (S : CandidateSplits k F) : Finset (SplitCheck F) := by
  classical
  exact Finset.univ.biUnion S

/-- Set `DP = {p | x^*_p > 0}` of active decision paths with strictly positive RMP weight. -/
noncomputable def activePaths (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    Finset (Σ l : Leaf k, DecisionPath S T l) := by
  classical
  exact Finset.univ.filter fun lp => 0 < x lp.1 lp.2

/-- Set `L_p` of candidate split checks on which path `p ∈ DP_l` takes the left branch. -/
noncomputable def leftSplits {S : CandidateSplits k F} (l : Leaf k)
    (p : DecisionPath S T l) : Finset (SplitCheck F) := by
  classical
  exact ((Finset.univ : Finset (Ancestor l)).filter fun j => IsLeftAncestor j.1 l).image
    fun j => (p.splitAt j).1

/-- Set `R_p` of candidate split checks on which path `p ∈ DP_l` takes the right branch. -/
noncomputable def rightSplits {S : CandidateSplits k F} (l : Leaf k)
    (p : DecisionPath S T l) : Finset (SplitCheck F) := by
  classical
  exact ((Finset.univ : Finset (Ancestor l)).filter fun j => IsRightAncestor j.1 l).image
    fun j => (p.splitAt j).1

/-- Separation model objective (`\ref{sep_obj1}`): `∑_{p ∈ DP} x^*_p θ_p`. -/
noncomputable def separationObjective (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (θ : (Σ l : Leaf k, DecisionPath S T l) → Bool) : ℝ :=
  ∑ lp ∈ activePaths S x, if θ lp = true then x lp.1 lp.2 else 0

/-- Feasible binary assignment `(ψ, θ)` to the separation model (`\label{cut_gen}`, eqs.
(8b)–(8e)), where `ψ_a = true` indicates taking the right branch on split check `a ∈ S` and
`θ_p = true` indicates following path `p ∈ DP`. -/
def IsSeparationFeasible (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (ψ : SplitCheck F → Bool)
    (θ : (Σ l : Leaf k, DecisionPath S T l) → Bool) : Prop :=
  (∀ lp ∈ activePaths S x,
    (θ lp = true ↔
      (∀ a ∈ leftSplits lp.1 lp.2, ψ a = false) ∧
        (∀ a ∈ rightSplits lp.1 lp.2, ψ a = true))) ∧
  (∀ a ∈ allCandidateSplits S, ∀ b ∈ allCandidateSplits S,
    a.feature = b.feature → a.threshold ≤ b.threshold → ψ a = false → ψ b = false)

end SeparationModel

/-! ### 2. Forward Soundness and Backward Threshold-Interval Realizability -/

section Realizability
variable {k : ℕ} {F T : Type*} [DecidableEq F] [Fintype T]

/-- Branch assignment induced by an arbitrary feature vector `v : F → ℝ`. -/
noncomputable def rowBranchVar (v : F → ℝ) (a : SplitCheck F) : Bool :=
  branchBool a v

/-- Path-following indicator induced by an arbitrary feature vector `v : F → ℝ`. -/
noncomputable def rowPathVar {S : CandidateSplits k F} (v : F → ℝ)
    (lp : Σ l : Leaf k, DecisionPath S T l) : Bool :=
  @decide (FollowsPath lp.1 lp.2 v) (Classical.propDecidable _)

/-- **Forward Soundness (Section 3.3):** Any labeled or unlabeled row `v : F → ℝ` defines a
feasible solution `(rowBranchVar v, rowPathVar v)` to the separation model. -/
theorem rowToSeparation_isFeasible (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) (v : F → ℝ) :
    IsSeparationFeasible S x (rowBranchVar v) (rowPathVar v) := by
  classical
  refine ⟨?_, ?_⟩
  · intro lp _
    simp only [rowPathVar, decide_eq_true_iff, rowBranchVar, leftSplits, rightSplits,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨?_, ?_⟩
      · rintro a ⟨j, hjL, rfl⟩
        rw [branchBool_eq_false_iff]
        exact hL j hjL
      · rintro a ⟨j, hjR, rfl⟩
        rw [branchBool_eq_true_iff]
        exact hR j hjR
    · rintro ⟨hL, hR⟩
      refine ⟨fun j hjL => ?_, fun j hjR => ?_⟩
      · have hb := hL (lp.2.splitAt j).1 ⟨j, hjL, rfl⟩
        rwa [branchBool_eq_false_iff] at hb
      · have hb := hR (lp.2.splitAt j).1 ⟨j, hjR, rfl⟩
        rwa [branchBool_eq_true_iff] at hb
  · intro a _ b _ hfeat hle hfa
    simp only [rowBranchVar, branchBool_eq_false_iff, goesLeft_def] at hfa ⊢
    rw [← hfeat]
    linarith

omit [DecidableEq F] in
/-- For any nonnegative RMP solution `x` (`0 ≤ x^*_p`), the separation objective of
`rowPathVar v` equals the exact row-coverage sum (`\ref{beta}`) of `v`. -/
theorem separationObjective_rowToSeparation_eq (S : CandidateSplits k F)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    (hx : ∀ (l : Leaf k) (p : DecisionPath S T l), 0 ≤ x l p) (v : F → ℝ) :
    separationObjective S x (rowPathVar v) = rowCoverageSum S x v := by
  classical
  simp only [separationObjective, activePaths, rowPathVar, decide_eq_true_iff, rowCoverageSum_def]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hpos hfol
  · rfl
  · rfl
  · have hle := hx l p
    linarith
  · rfl

/-- Constructive threshold-interval realization of a branch assignment `ψ : SplitCheck F → Bool`:
for each feature `f`, `realizeUnlabeledRow S ψ f` selects the minimum left-branch threshold
`μ_a` among `{a ∈ S | f_a = f, ψ_a = 0}` if nonempty, else `max {μ_a | f_a = f, ψ_a = 1} + 1`
if nonempty, and `0` otherwise. -/
noncomputable def realizeUnlabeledRow (S : CandidateSplits k F) (ψ : SplitCheck F → Bool)
    (f : F) : ℝ := by
  classical
  let leftSet := (allCandidateSplits S).filter fun a => a.feature = f ∧ ψ a = false
  let rightSet := (allCandidateSplits S).filter fun a => a.feature = f ∧ ψ a = true
  exact if hL : leftSet.Nonempty then
    leftSet.inf' hL SplitCheck.threshold
  else if hR : rightSet.Nonempty then
    rightSet.sup' hR SplitCheck.threshold + 1
  else
    0

/-- **Backward Threshold-Interval Realizability (Section 3.3):** For any feasible solution
`(ψ, θ)` of the separation model, the constructed unlabeled feature vector
`v := realizeUnlabeledRow S ψ` takes the exact branch `ψ_a` on every candidate split check `a ∈ S`,
follows path `p ∈ DP` iff `θ_p = true`, and satisfies
`rowCoverageSum S x v = separationObjective S x θ` whenever `0 ≤ x^*_p`. -/
theorem isSeparationFeasible_realizable (S : CandidateSplits k F)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    (hx : ∀ (l : Leaf k) (p : DecisionPath S T l), 0 ≤ x l p)
    {ψ : SplitCheck F → Bool} {θ : (Σ l : Leaf k, DecisionPath S T l) → Bool}
    (hfeas : IsSeparationFeasible S x ψ θ) :
    let v := realizeUnlabeledRow S ψ
    (∀ a ∈ allCandidateSplits S, branchBool a v = ψ a) ∧
    (∀ lp ∈ activePaths S x, FollowsPath lp.1 lp.2 v ↔ θ lp = true) ∧
    rowCoverageSum S x v = separationObjective S x θ := by
  classical
  rcases hfeas with ⟨hlink, hcons⟩
  intro v
  have hbranch : ∀ a ∈ allCandidateSplits S, branchBool a v = ψ a := by
    intro a ha
    let f := a.feature
    let leftSet := (allCandidateSplits S).filter fun b => b.feature = f ∧ ψ b = false
    let rightSet := (allCandidateSplits S).filter fun b => b.feature = f ∧ ψ b = true
    cases hψa : ψ a
    · have haL : a ∈ leftSet := by
        simp [leftSet, f, ha, hψa]
      have hL : leftSet.Nonempty := ⟨a, haL⟩
      have hv_eq : v f = leftSet.inf' hL SplitCheck.threshold := by
        dsimp only [v, realizeUnlabeledRow]
        exact dite_eq_left hL
      rw [branchBool_eq_false_iff, goesLeft_def]
      change v f ≤ a.threshold
      rw [hv_eq]
      exact Finset.inf'_le SplitCheck.threshold haL
    · have haR : a ∈ rightSet := by
        simp [rightSet, f, ha, hψa]
      rw [branchBool_eq_true_iff, goesRight_def]
      change a.threshold < v f
      by_cases hL : leftSet.Nonempty
      · have hv_eq : v f = leftSet.inf' hL SplitCheck.threshold := by
          dsimp only [v, realizeUnlabeledRow]
          exact dite_eq_left hL
        rw [hv_eq, Finset.lt_inf'_iff]
        intro b hb
        simp only [leftSet, Finset.mem_filter] at hb
        by_contra hle
        push Not at hle
        have hfb := hcons b hb.1 a ha hb.2.1 hle hb.2.2
        rw [hψa] at hfb
        cases hfb
      · have hR : rightSet.Nonempty := ⟨a, haR⟩
        have hv_eq : v f = rightSet.sup' hR SplitCheck.threshold + 1 := by
          dsimp only [v, realizeUnlabeledRow]
          rw [dite_eq_right hL, dite_eq_left hR]
        rw [hv_eq]
        have hle := Finset.le_sup' SplitCheck.threshold haR
        linarith
  have hpath : ∀ lp ∈ activePaths S x, FollowsPath lp.1 lp.2 v ↔ θ lp = true := by
    intro lp hlp
    rw [hlink lp hlp]
    simp only [leftSplits, rightSplits, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨?_, ?_⟩
      · rintro a ⟨j, hjL, rfl⟩
        have hmemS : (lp.2.splitAt j).1 ∈ allCandidateSplits S := by
          simp only [allCandidateSplits, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j.1, (lp.2.splitAt j).2⟩
        rw [← hbranch _ hmemS, branchBool_eq_false_iff]
        exact hL j hjL
      · rintro a ⟨j, hjR, rfl⟩
        have hmemS : (lp.2.splitAt j).1 ∈ allCandidateSplits S := by
          simp only [allCandidateSplits, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j.1, (lp.2.splitAt j).2⟩
        rw [← hbranch _ hmemS, branchBool_eq_true_iff]
        exact hR j hjR
    · rintro ⟨hL, hR⟩
      refine ⟨fun j hjL => ?_, fun j hjR => ?_⟩
      · have hmemS : (lp.2.splitAt j).1 ∈ allCandidateSplits S := by
          simp only [allCandidateSplits, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j.1, (lp.2.splitAt j).2⟩
        have hb := hL (lp.2.splitAt j).1 ⟨j, hjL, rfl⟩
        rw [← hbranch _ hmemS, branchBool_eq_false_iff] at hb
        exact hb
      · have hmemS : (lp.2.splitAt j).1 ∈ allCandidateSplits S := by
          simp only [allCandidateSplits, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j.1, (lp.2.splitAt j).2⟩
        have hb := hR (lp.2.splitAt j).1 ⟨j, hjR, rfl⟩
        rw [← hbranch _ hmemS, branchBool_eq_true_iff] at hb
        exact hb
  refine ⟨hbranch, hpath, ?_⟩
  simp only [rowCoverageSum_def, separationObjective, activePaths]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases hpos : 0 < x l p
  · have hlp : (⟨l, p⟩ : Σ l : Leaf k, DecisionPath S T l) ∈ activePaths S x := by
      simp [activePaths, hpos]
    simp only [hpos, ↓reduceIte]
    by_cases hθ : θ ⟨l, p⟩ = true
    · have hff : FollowsPath l p v := (hpath ⟨l, p⟩ hlp).mpr hθ
      simp only [hθ, hff, ↓reduceIte]
    · have hff : ¬ FollowsPath l p v :=
        fun hf => hθ ((hpath ⟨l, p⟩ hlp).mp hf)
      simp only [hθ, hff, ↓reduceIte, Bool.false_eq_true]
  · simp only [hpos, ↓reduceIte]
    have hle := hx l p
    have hzero : x l p = 0 := by linarith
    split_ifs
    · exact hzero
    · rfl

/-! ### 3. Cut Validity for Integer Master Solutions and Fractionality Certification -/

/-- **Valid Inequality Property (Section 3.3):** For any integer feasible solution `(x, ρ)` of
the reduced master problem, every feasible solution `(ψ, θ)` of the
separation model has objective value at most `1`. -/
theorem separationObjective_le_one_of_isMasterNewFeasible (S : CandidateSplits k F)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    {ρ : InternalNode k → SplitCheck F → ℝ}
    (hnew : IsMasterNewFeasible S x ρ)
    {ψ : SplitCheck F → Bool} {θ : (Σ l : Leaf k, DecisionPath S T l) → Bool}
    (hsep : IsSeparationFeasible S x ψ θ) :
    separationObjective S x θ ≤ 1 := by
  have hx_nonneg : ∀ (l : Leaf k) (p : DecisionPath S T l), 0 ≤ x l p := by
    intro l p
    rcases hnew.2.2.1 l p with h0 | h1 <;> linarith
  have hreal := isSeparationFeasible_realizable S hx_nonneg hsep
  have hcov := rowCoverageSum_eq_one_of_isMasterNewFeasible S hnew (realizeUnlabeledRow S ψ)
  linarith [hreal.2.2]

/-- **Fractionality / Cut-Violation Certificate (Section 3.3):** Whenever the separation model
admits a feasible solution `(ψ, θ)` with objective value strictly greater than
`1`, the current RMP weight vector `x` violates the row-coverage equality (`\ref{beta}`) for the
unlabeled row `realizeUnlabeledRow S ψ` and cannot be feasible for. -/
theorem not_isMasterNewFeasible_of_separationObjective_gt_one (S : CandidateSplits k F)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    {ψ : SplitCheck F → Bool} {θ : (Σ l : Leaf k, DecisionPath S T l) → Bool}
    (hsep : IsSeparationFeasible S x ψ θ)
    (hgt : 1 < separationObjective S x θ) :
    ∀ ρ : InternalNode k → SplitCheck F → ℝ, ¬ IsMasterNewFeasible S x ρ := by
  intro ρ hnew
  have hle := separationObjective_le_one_of_isMasterNewFeasible S hnew hsep
  linarith

end Realizability

end Papers.arxiv_2308_11477
