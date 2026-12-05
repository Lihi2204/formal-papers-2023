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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pricing Subproblems and Exact Multiclass Merging Reformulation

Formalizes the original per-leaf, per-target pricing subproblem (`\label{subold}`, Section 2) and
the merged per-leaf pricing subproblem (`\label{subnew}`, Section 3.1) of Patel, Desaulniers, and
Lodi (`arXiv:2308.11477v1`), proving that merging the `|T|` target subproblems for leaf `l` into
a single MIP preserves exact reduced costs and column-generation pricing optimality.

## Main declarations

- `Papers.arxiv_2308_11477.weightedReducedCost`, `Papers.arxiv_2308_11477.reducedCost`:
  linear programming reduced cost of a path `p ∈ DP_l` with respect to dual variables `(α, β, γ)`.
- `Papers.arxiv_2308_11477.subOldObjective`, `Papers.arxiv_2308_11477.IsSubOldFeasible`:
  objective (`\ref{oldspobj}`) and constraints (`\ref{firats1}`)--(`\ref{firats4}`) of the
  original subproblem for leaf `l` and target `t`.
- `Papers.arxiv_2308_11477.subOldObjective_eq_reducedCost`,
  `Papers.arxiv_2308_11477.exists_isSubOldFeasible_of_path`: exact correspondence between
  feasible solutions of (`\ref{subold}`) and paths `p ∈ DP_l` with `p.target = t`.
- `Papers.arxiv_2308_11477.subNewObjective`, `Papers.arxiv_2308_11477.IsSubNewFeasible`:
  objective and constraints (`\ref{newsp1}`)--(`\ref{newsp8}`) of the merged subproblem for leaf
  `l`.
- `Papers.arxiv_2308_11477.exists_isSubNewFeasible_of_path`,
  `Papers.arxiv_2308_11477.exists_path_weightedReducedCost_ge_of_isSubNewFeasible`,
  `Papers.arxiv_2308_11477.forall_subNewObjective_le_zero_iff`: exact equivalence between the
  single merged subproblem (`\ref{subnew}`) and the `|T|` original subproblems (`\ref{subold}`).

## Source correspondence

Formalizes `DTreeCGNew.tex` (`arXiv:2308.11477v1`, Section 2
`\label{subold}` eqs. (2a)–(2h), and Section 3.1 `\label{sec:mergedsp}` `\label{subnew}`
eqs. (3a)–(3j)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11477

/-! ### 1. Path Reduced Cost with Respect to Master Dual Variables -/

section ReducedCost
variable {k : ℕ} {R F T : Type*} [Fintype R] [DecidableEq T] {S : CandidateSplits k F}

/-- Weighted LP reduced cost of decision path `p ∈ DP_l` for dual multipliers `(α, β, γ)`:
`CP_W(p) - α_l - ∑_{j ∈ p_{BT}(l)} γ_{l, j, s_p(j)} - ∑_{r : r ∈ R^l(p)} β_r`. -/
noncomputable def weightedReducedCost (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) : ℝ :=
  weightedCorrectPredictions features label weight l p - α l -
    (∑ j : Ancestor l, γ l j.1 (p.splitAt j).1) -
    ∑ r : R, if FollowsPath l p (features r) then β r else 0

/-- Definitional equality for `weightedReducedCost`. -/
lemma weightedReducedCost_def (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) :
    weightedReducedCost features label weight α β γ l p =
      weightedCorrectPredictions features label weight l p - α l -
        (∑ j : Ancestor l, γ l j.1 (p.splitAt j).1) -
        ∑ r : R, if FollowsPath l p (features r) then β r else 0 :=
  rfl

/-- Unweighted LP reduced cost of decision path `p ∈ DP_l` (`W_r = 1` for all `r ∈ R`). -/
noncomputable def reducedCost (features : R → F → ℝ) (label : R → T)
    (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) : ℝ :=
  weightedReducedCost features label (fun _ => 1) α β γ l p

/-- With unit row weights `W_r = 1`, `weightedReducedCost` equals `reducedCost`. -/
theorem weightedReducedCost_ones_eq (features : R → F → ℝ) (label : R → T)
    (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) :
    weightedReducedCost features label (fun _ => 1) α β γ l p =
      reducedCost features label α β γ l p :=
  rfl

end ReducedCost

/-! ### 2. Common Split-Selection and Row-Routing Constraints (`\ref{firats1}`--`\ref{firats4}`) -/

section SharedSubproblem
variable {k : ℕ} {R F : Type*}

/-- Shared path-routing constraints (`\ref{firats1}`)--(`\ref{firats4}`) / (`\ref{newsp1}`)--
(`\ref{newsp4}`) for binary variables `u_{j,a}` (`j ∈ p_{BT}(l) ∩ N_{int}`, `a ∈ S_j`) and
`y_r` (`r ∈ R`) at leaf `l`. -/
def IsSubproblemRoutingFeasible (S : CandidateSplits k F) (features : R → F → ℝ) (l : Leaf k)
    (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) : Prop :=
  (∀ j : Ancestor l, ∑ a ∈ S j.1, u j a = 1) ∧
    (∀ (j : Ancestor l) (r : R), IsLeftAncestor j.1 l →
      y r ≤ ∑ a ∈ S j.1 with goesLeft a (features r), u j a) ∧
    (∀ (j : Ancestor l) (r : R), IsRightAncestor j.1 l →
      y r ≤ ∑ a ∈ S j.1 with goesRight a (features r), u j a) ∧
    (∀ r : R,
      (∑ j : Ancestor l with IsLeftAncestor j.1 l,
          ∑ a ∈ S j.1 with goesLeft a (features r), u j a) +
        (∑ j : Ancestor l with IsRightAncestor j.1 l,
          ∑ a ∈ S j.1 with goesRight a (features r), u j a) - ((k : ℝ) - 1) ≤ y r) ∧
    (∀ (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 → u j a = 0 ∨ u j a = 1) ∧
    (∀ r : R, y r = 0 ∨ y r = 1)

private lemma existsUnique_split_of_subproblem_routing (S : CandidateSplits k F)
    (features : R → F → ℝ) (l : Leaf k)
    {u : Ancestor l → SplitCheck F → ℝ} {y : R → ℝ}
    (hrout : IsSubproblemRoutingFeasible S features l u y) (j : Ancestor l) :
    ∃! aStar : SplitCheck F,
      aStar ∈ S j.1 ∧ u j aStar = 1 ∧ ∀ a ∈ S j.1, a ≠ aStar → u j a = 0 := by
  classical
  rcases hrout with ⟨hu1, _, _, _, hubin, _⟩
  have hnonneg : ∀ a ∈ S j.1, 0 ≤ u j a := by
    intro a ha
    rcases hubin j a ha with h0 | h1 <;> linarith
  have hex : ∃ a ∈ S j.1, u j a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ a ∈ S j.1, u j a = 0 := Finset.sum_eq_zero hall
    have := hu1 j
    linarith
  rcases hex with ⟨a₀, ha₀, hne⟩
  have hua₀ : u j a₀ = 1 := (hubin j a₀ ha₀).resolve_left hne
  have hother : ∀ a ∈ S j.1, a ≠ a₀ → u j a = 0 := by
    intro a ha hane
    by_contra ha0
    have hua : u j a = 1 := (hubin j a ha).resolve_left ha0
    have hsub : ({a₀, a} : Finset (SplitCheck F)) ⊆ S j.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnonneg z hz)
    rw [Finset.sum_pair hane.symm, hua₀, hua] at hle
    have := hu1 j
    linarith
  refine ⟨a₀, ⟨ha₀, hua₀, hother⟩, ?_⟩
  rintro a ⟨ha, hua, _⟩
  by_contra hane'
  have := hother a ha hane'
  linarith

private lemma card_left_add_right_ancestor {k : ℕ} (l : Leaf k) :
    ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card +
    ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card = k := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l))
      ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact not_isLeftAncestor_and_isRightAncestor j.1 l ⟨h1, h2⟩
  have hunion :
      ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)) ∪
      ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)) =
        Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact isLeftAncestor_or_isRightAncestor j.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_ancestor]

private lemma y_eq_indicator_followsPath {T : Type*} [DecidableEq F] (S : CandidateSplits k F)
    (features : R → F → ℝ) (l : Leaf k) (p : DecisionPath S T l)
    {u : Ancestor l → SplitCheck F → ℝ} {y : R → ℝ}
    (hrout : IsSubproblemRoutingFeasible S features l u y)
    (hu_eq : ∀ (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 →
      u j a = if a = (p.splitAt j).1 then 1 else 0)
    (r : R) :
    y r = if FollowsPath l p (features r) then 1 else 0 := by
  classical
  rcases hrout with ⟨_, hL, hR, hsum, _, hybin⟩
  have hleft_sum : ∀ j : Ancestor l,
      (∑ a ∈ S j.1 with goesLeft a (features r), u j a) =
        if goesLeft (p.splitAt j).1 (features r) then 1 else 0 := by
    intro j
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · rw [hu_eq j (p.splitAt j).1 (p.splitAt j).2]
      simp
    · intro a ha hne
      rw [hu_eq j a ha]
      simp [hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  have hright_sum : ∀ j : Ancestor l,
      (∑ a ∈ S j.1 with goesRight a (features r), u j a) =
        if goesRight (p.splitAt j).1 (features r) then 1 else 0 := by
    intro j
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · rw [hu_eq j (p.splitAt j).1 (p.splitAt j).2]
      simp
    · intro a ha hne
      rw [hu_eq j a ha]
      simp [hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  by_cases hfol : FollowsPath l p (features r)
  · simp only [hfol, ↓reduceIte]
    have hsr := hsum r
    have hL1 : ∀ j ∈ (Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l),
        (∑ a ∈ S j.1 with goesLeft a (features r), u j a) = 1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hleft_sum j]
      simp only [hfol.1 j hj, ↓reduceIte]
    have hR1 : ∀ j ∈ (Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l),
        (∑ a ∈ S j.1 with goesRight a (features r), u j a) = 1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hright_sum j]
      simp only [hfol.2 j hj, ↓reduceIte]
    rw [Finset.sum_congr rfl hL1, Finset.sum_congr rfl hR1] at hsr
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsr
    have hcast :
        (((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card : ℝ) +
        (((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card : ℝ) =
          (k : ℝ) := by
      exact_mod_cast card_left_add_right_ancestor l
    rcases hybin r with hy0 | hy1 <;> linarith
  · simp only [hfol, ↓reduceIte]
    have hex_bad : ∃ j : Ancestor l, branchBool (p.splitAt j).1 (features r) ≠ l j.1.1 := by
      by_contra hall
      push Not at hall
      exact hfol ((followsPath_iff_forall_branchBool l p (features r)).mpr hall)
    rcases hex_bad with ⟨j, hjbad⟩
    cases hlj : l j.1.1
    · have hle := hL j r ⟨j.2, hlj⟩
      rw [hleft_sum j] at hle
      have hnotL : ¬ goesLeft (p.splitAt j).1 (features r) := by
        intro hgl
        apply hjbad
        rw [hlj, branchBool_eq_false_iff]
        exact hgl
      simp only [hnotL, ↓reduceIte] at hle
      rcases hybin r with hy0 | hy1 <;> linarith
    · have hle := hR j r ⟨j.2, hlj⟩
      rw [hright_sum j] at hle
      have hnotR : ¬ goesRight (p.splitAt j).1 (features r) := by
        intro hgr
        apply hjbad
        rw [hlj, branchBool_eq_true_iff]
        exact hgr
      simp only [hnotR, ↓reduceIte] at hle
      rcases hybin r with hy0 | hy1 <;> linarith

private lemma path_isSubproblemRoutingFeasible {T : Type*} [DecidableEq F] (S : CandidateSplits k F)
    (features : R → F → ℝ) (l : Leaf k) (p : DecisionPath S T l) :
    IsSubproblemRoutingFeasible S features l
      (fun j a => if a = (p.splitAt j).1 then 1 else 0)
      (fun r => if FollowsPath l p (features r) then 1 else 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · simp
    · intro a _ hne
      simp [hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  · intro j r hL
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · simp only [↓reduceIte]
      split_ifs with hfol hgl
      · exact le_refl 1
      · exact absurd (hfol.1 j hL) hgl
      · exact zero_le_one
      · exact le_refl 0
    · intro a _ hne
      simp [hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  · intro j r hR
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · simp only [↓reduceIte]
      split_ifs with hfol hgr
      · exact le_refl 1
      · exact absurd (hfol.2 j hR) hgr
      · exact zero_le_one
      · exact le_refl 0
    · intro a _ hne
      simp [hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  · intro r
    have hleft_sum : ∀ j : Ancestor l,
        (∑ a ∈ S j.1 with goesLeft a (features r),
          if a = (p.splitAt j).1 then (1 : ℝ) else 0) =
          if goesLeft (p.splitAt j).1 (features r) then 1 else 0 := by
      intro j
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single (p.splitAt j).1]
      · simp
      · intro a _ hne
        simp [hne]
      · intro hmem
        exact absurd (p.splitAt j).2 hmem
    have hright_sum : ∀ j : Ancestor l,
        (∑ a ∈ S j.1 with goesRight a (features r),
          if a = (p.splitAt j).1 then (1 : ℝ) else 0) =
          if goesRight (p.splitAt j).1 (features r) then 1 else 0 := by
      intro j
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single (p.splitAt j).1]
      · simp
      · intro a _ hne
        simp [hne]
      · intro hmem
        exact absurd (p.splitAt j).2 hmem
    rw [Finset.sum_congr rfl fun j _ => hleft_sum j]
    rw [Finset.sum_congr rfl fun j _ => hright_sum j]
    dsimp only
    split_ifs with hfol
    · have hL1 : ∀ j ∈ (Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l),
          (if goesLeft (p.splitAt j).1 (features r) then (1 : ℝ) else 0) = 1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hfol.1 j hj, ↓reduceIte]
      have hR1 : ∀ j ∈ (Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l),
          (if goesRight (p.splitAt j).1 (features r) then (1 : ℝ) else 0) = 1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hfol.2 j hj, ↓reduceIte]
      rw [Finset.sum_congr rfl hL1, Finset.sum_congr rfl hR1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcast :
          (((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card : ℝ) +
          (((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card : ℝ) =
            (k : ℝ) := by
        exact_mod_cast card_left_add_right_ancestor l
      linarith
    · have hL_le :
          (∑ j : Ancestor l with IsLeftAncestor j.1 l,
            if goesLeft (p.splitAt j).1 (features r) then (1 : ℝ) else 0) ≤
          ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card := by
        calc
          _ ≤ ∑ _j : Ancestor l with IsLeftAncestor _j.1 l, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs <;> norm_num
          _ = _ := by simp
      have hR_le :
          (∑ j : Ancestor l with IsRightAncestor j.1 l,
            if goesRight (p.splitAt j).1 (features r) then (1 : ℝ) else 0) ≤
          ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card := by
        calc
          _ ≤ ∑ _j : Ancestor l with IsRightAncestor _j.1 l, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs <;> norm_num
          _ = _ := by simp
      have hex_bad : ∃ j : Ancestor l, branchBool (p.splitAt j).1 (features r) ≠ l j.1.1 := by
        by_contra hall
        push Not at hall
        exact hfol ((followsPath_iff_forall_branchBool l p (features r)).mpr hall)
      rcases hex_bad with ⟨j₀, hj₀bad⟩
      have hcast :
          (((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card : ℝ) +
          (((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card : ℝ) =
            (k : ℝ) := by
        exact_mod_cast card_left_add_right_ancestor l
      cases hlj₀ : l j₀.1.1
      · have hnotL : ¬ goesLeft (p.splitAt j₀).1 (features r) := by
          intro hgl
          apply hj₀bad
          rw [hlj₀, branchBool_eq_false_iff]
          exact hgl
        have hmemL :
            j₀ ∈ (Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀.2, hlj₀⟩
        have hstrict :
            (∑ j : Ancestor l with IsLeftAncestor j.1 l,
              if goesLeft (p.splitAt j).1 (features r) then (1 : ℝ) else 0) + 1 ≤
            ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card := by
          have herase := Finset.add_sum_erase
            ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l))
            (fun j : Ancestor l => if goesLeft (p.splitAt j).1 (features r) then (1 : ℝ) else 0)
            hmemL
          simp only [hnotL, ↓reduceIte, zero_add] at herase
          have hrest :
              (∑ j ∈ ((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsLeftAncestor j.1 l)).erase j₀,
                if goesLeft (p.splitAt j).1 (features r) then (1 : ℝ) else 0) ≤
              (((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsLeftAncestor j.1 l)).erase j₀).card := by
            calc
              _ ≤ ∑ _j ∈ ((Finset.univ : Finset (Ancestor l)).filter
                    (fun j => IsLeftAncestor j.1 l)).erase j₀, (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs <;> norm_num
              _ = _ := by simp
          rw [Finset.card_erase_of_mem hmemL] at hrest
          have hcard_pos : 1 ≤
              ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsLeftAncestor j.1 l)).card :=
            Finset.card_pos.mpr ⟨j₀, hmemL⟩
          have hcast' :
              ((((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsLeftAncestor j.1 l)).card - 1 : ℕ) : ℝ) =
              (((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsLeftAncestor j.1 l)).card : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hcard_pos
          linarith
        linarith
      · have hnotR : ¬ goesRight (p.splitAt j₀).1 (features r) := by
          intro hgr
          apply hj₀bad
          rw [hlj₀, branchBool_eq_true_iff]
          exact hgr
        have hmemR :
            j₀ ∈ (Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀.2, hlj₀⟩
        have hstrict :
            (∑ j : Ancestor l with IsRightAncestor j.1 l,
              if goesRight (p.splitAt j).1 (features r) then (1 : ℝ) else 0) + 1 ≤
            ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card := by
          have herase := Finset.add_sum_erase
            ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l))
            (fun j : Ancestor l => if goesRight (p.splitAt j).1 (features r) then (1 : ℝ) else 0)
            hmemR
          simp only [hnotR, ↓reduceIte, zero_add] at herase
          have hrest :
              (∑ j ∈ ((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsRightAncestor j.1 l)).erase j₀,
                if goesRight (p.splitAt j).1 (features r) then (1 : ℝ) else 0) ≤
              (((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsRightAncestor j.1 l)).erase j₀).card := by
            calc
              _ ≤ ∑ _j ∈ ((Finset.univ : Finset (Ancestor l)).filter
                    (fun j => IsRightAncestor j.1 l)).erase j₀, (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs <;> norm_num
              _ = _ := by simp
          rw [Finset.card_erase_of_mem hmemR] at hrest
          have hcard_pos : 1 ≤
              ((Finset.univ : Finset (Ancestor l)).filter (fun j => IsRightAncestor j.1 l)).card :=
            Finset.card_pos.mpr ⟨j₀, hmemR⟩
          have hcast' :
              ((((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsRightAncestor j.1 l)).card - 1 : ℕ) : ℝ) =
              (((Finset.univ : Finset (Ancestor l)).filter
                (fun j => IsRightAncestor j.1 l)).card : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hcard_pos
          linarith
        linarith
  · intro j a _
    by_cases ha : a = (p.splitAt j).1 <;> simp [ha]
  · intro r
    by_cases hfol : FollowsPath l p (features r) <;> simp [hfol]

end SharedSubproblem

/-! ### 3. Original Subproblem and Merged Subproblem -/

section Models
variable {k : ℕ} {R F T : Type*} [Fintype R] [DecidableEq T]

/-- Objective function (`\ref{oldspobj}`) of the original subproblem for leaf
`l` and target class `t`:
`∑_{r ∈ R_t} y_r - α_l - ∑_{j ∈ p_{BT}(l)} ∑_{a ∈ S_j} γ_{l,j,a} u_{j,a} - ∑_{r ∈ R} β_r y_r`. -/
def subOldObjective (S : CandidateSplits k F) (label : R → T)
    (α : Leaf k → ℝ) (β : R → ℝ) (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (t : T) (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) : ℝ :=
  (∑ r : R with label r = t, y r) - α l -
    (∑ j : Ancestor l, ∑ a ∈ S j.1, γ l j.1 a * u j a) -
    ∑ r : R, β r * y r

/-- Feasible solution to the original subproblem (`\label{subold}`, eqs. (2b)–(2h), without the
redundant split-repetition constraint (`\ref{firats5}`)) for leaf `l` and target `t`. -/
def IsSubOldFeasible (S : CandidateSplits k F) (features : R → F → ℝ) (l : Leaf k)
    (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) : Prop :=
  IsSubproblemRoutingFeasible S features l u y

/-- Every decision path `p ∈ DP_l` with `p.target = t` yields a feasible solution of the
original subproblem whose objective equals `reducedCost`. -/
theorem exists_isSubOldFeasible_of_path (S : CandidateSplits k F) (features : R → F → ℝ)
    (label : R → T) (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) :
    ∃ (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ),
      IsSubOldFeasible S features l u y ∧
        subOldObjective S label α β γ l p.target u y =
          reducedCost features label α β γ l p := by
  classical
  let u : Ancestor l → SplitCheck F → ℝ := fun j a => if a = (p.splitAt j).1 then 1 else 0
  let y : R → ℝ := fun r => if FollowsPath l p (features r) then 1 else 0
  refine ⟨u, y, path_isSubproblemRoutingFeasible S features l p, ?_⟩
  simp only [subOldObjective, reducedCost, weightedReducedCost, weightedCorrectPredictions_def]
  have h1 : (∑ r : R with label r = p.target, y r) =
      ∑ r : R, if FollowsPath l p (features r) ∧ label r = p.target then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [y]
    by_cases hfol : FollowsPath l p (features r) <;>
      by_cases hlab : label r = p.target <;>
      simp [hfol, hlab]
  have h2 : (∑ j : Ancestor l, ∑ a ∈ S j.1, γ l j.1 a * u j a) =
      ∑ j : Ancestor l, γ l j.1 (p.splitAt j).1 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · simp [u]
    · intro a _ hne
      simp [u, hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  have h3 : (∑ r : R, β r * y r) = ∑ r : R, if FollowsPath l p (features r) then β r else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [y]
    split_ifs <;> simp
  rw [h1, h2, h3]

/-- Every feasible solution `(u, y)` of the original subproblem for leaf `l`
and target `t` corresponds to a unique decision path `p ∈ DP_l` with `p.target = t` and
identical objective value `reducedCost`. -/
theorem existsUnique_path_of_isSubOldFeasible [DecidableEq F] (S : CandidateSplits k F)
    (features : R → F → ℝ) (label : R → T) (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (t : T) {u : Ancestor l → SplitCheck F → ℝ} {y : R → ℝ}
    (hfeas : IsSubOldFeasible S features l u y) :
    ∃! p : DecisionPath S T l,
      p.target = t ∧
      (∀ (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 →
        u j a = if a = (p.splitAt j).1 then 1 else 0) ∧
      (∀ r : R, y r = if FollowsPath l p (features r) then 1 else 0) ∧
      subOldObjective S label α β γ l t u y = reducedCost features label α β γ l p := by
  classical
  choose aStar haStar using
    fun j : Ancestor l => existsUnique_split_of_subproblem_routing S features l hfeas j
  let p : DecisionPath S T l := ⟨fun j => ⟨aStar j, (haStar j).1.1⟩, t⟩
  have hu_eq : ∀ (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 →
      u j a = if a = (p.splitAt j).1 then 1 else 0 := by
    intro j a ha
    by_cases heq : a = aStar j
    · subst heq
      simp [p, (haStar j).1.2.1]
    · simp [p, heq, (haStar j).1.2.2 a ha heq]
  have hy_eq : ∀ r : R, y r = if FollowsPath l p (features r) then 1 else 0 :=
    y_eq_indicator_followsPath S features l p hfeas hu_eq
  have hobj : subOldObjective S label α β γ l t u y = reducedCost features label α β γ l p := by
    simp only [subOldObjective, reducedCost, weightedReducedCost, weightedCorrectPredictions_def]
    have h1 : (∑ r : R with label r = t, y r) =
        ∑ r : R, if FollowsPath l p (features r) ∧ label r = p.target then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hy_eq r]
      by_cases hfol : FollowsPath l p (features r) <;>
        by_cases hlab : label r = t <;>
        simp [hfol, hlab, p]
    have h2 : (∑ j : Ancestor l, ∑ a ∈ S j.1, γ l j.1 a * u j a) =
        ∑ j : Ancestor l, γ l j.1 (p.splitAt j).1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (p.splitAt j).1]
      · rw [hu_eq j (p.splitAt j).1 (p.splitAt j).2]
        simp
      · intro a ha hne
        rw [hu_eq j a ha]
        simp [hne]
      · intro hmem
        exact absurd (p.splitAt j).2 hmem
    have h3 : (∑ r : R, β r * y r) = ∑ r : R, if FollowsPath l p (features r) then β r else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hy_eq r]
      split_ifs <;> simp
    rw [h1, h2, h3]
  refine ⟨p, ⟨rfl, hu_eq, hy_eq, hobj⟩, ?_⟩
  rintro q ⟨hqt, huq, _, _⟩
  refine DecisionPath.ext (funext fun j => Subtype.ext ?_) hqt
  have h1 := huq j (aStar j) (haStar j).1.1
  rw [(haStar j).1.2.1] at h1
  by_cases heq : aStar j = (q.splitAt j).1
  · exact heq.symm
  · simp only [heq, ↓reduceIte] at h1
    norm_num at h1

/-- Objective function of the merged subproblem (`\label{subnew}`, eq. (3a)) for leaf `l`:
`∑_{r ∈ R} W_r z_r - α_l - ∑_{j ∈ p_{BT}(l)} ∑_{a ∈ S_j} γ_{l,j,a} u_{j,a} - ∑_{r ∈ R} β_r y_r`. -/
def subNewObjective (S : CandidateSplits k F)
    (α : Leaf k → ℝ) (β : R → ℝ) (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (weight : R → ℝ) (l : Leaf k)
    (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) (z : R → ℝ) : ℝ :=
  (∑ r : R, weight r * z r) - α l -
    (∑ j : Ancestor l, ∑ a ∈ S j.1, γ l j.1 a * u j a) -
    ∑ r : R, β r * y r

/-- Feasible solution to the merged subproblem (`\label{subnew}`, eqs. (3b)–(3j)) for leaf `l`,
combining all `|T|` target subproblems into a single MIP via target variables `w_t` and
classification indicator variables `z_r`. -/
def IsSubNewFeasible [Fintype T] (S : CandidateSplits k F) (features : R → F → ℝ) (label : R → T)
    (l : Leaf k)
    (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) (w : T → ℝ) (z : R → ℝ) : Prop :=
  IsSubproblemRoutingFeasible S features l u y ∧
    (∀ r : R, z r ≤ y r) ∧
    (∀ (t : T) (r : R), label r = t → z r ≤ w t) ∧
    (∑ t : T, w t = 1) ∧
    (∀ r : R, z r = 0 ∨ z r = 1) ∧
    (∀ t : T, w t = 0 ∨ w t = 1)

/-- **Merged Subproblem Completeness (Section 3.1):** Every decision path `p ∈ DP_l` (with any
target `p.target ∈ T`) yields a feasible solution `(u, y, w, z)` of the single merged subproblem
achieving objective value equal to
`weightedReducedCost features label weight α β γ l p`. -/
theorem exists_isSubNewFeasible_of_path [Fintype T] (S : CandidateSplits k F)
    (features : R → F → ℝ) (label : R → T) (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ) (weight : R → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) :
    ∃ (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) (w : T → ℝ) (z : R → ℝ),
      IsSubNewFeasible S features label l u y w z ∧
        subNewObjective S α β γ weight l u y z =
          weightedReducedCost features label weight α β γ l p := by
  classical
  let u : Ancestor l → SplitCheck F → ℝ := fun j a => if a = (p.splitAt j).1 then 1 else 0
  let y : R → ℝ := fun r => if FollowsPath l p (features r) then 1 else 0
  let w : T → ℝ := fun t => if t = p.target then 1 else 0
  let z : R → ℝ := fun r => if FollowsPath l p (features r) ∧ label r = p.target then 1 else 0
  refine ⟨u, y, w, z, ⟨path_isSubproblemRoutingFeasible S features l p, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r
    dsimp only [z, y]
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd h1.1 h2
    · exact zero_le_one
    · exact le_refl 0
  · intro t r hrt
    dsimp only [z, w]
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (hrt.symm.trans h1.2) h2
    · exact zero_le_one
    · exact le_refl 0
  · rw [Finset.sum_eq_single p.target]
    · simp [w]
    · intro t _ hne
      simp [w, hne]
    · intro hmem
      exact absurd (Finset.mem_univ p.target) hmem
  · intro r
    by_cases h : FollowsPath l p (features r) ∧ label r = p.target <;> simp [z, h]
  · intro t
    by_cases h : t = p.target <;> simp [w, h]
  · simp only [subNewObjective, weightedReducedCost, weightedCorrectPredictions_def]
    have h1 : (∑ r : R, weight r * z r) =
        ∑ r : R, if FollowsPath l p (features r) ∧ label r = p.target then weight r else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [z]
      split_ifs <;> simp
    have h2 : (∑ j : Ancestor l, ∑ a ∈ S j.1, γ l j.1 a * u j a) =
        ∑ j : Ancestor l, γ l j.1 (p.splitAt j).1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (p.splitAt j).1]
      · simp [u]
      · intro a _ hne
        simp [u, hne]
      · intro hmem
        exact absurd (p.splitAt j).2 hmem
    have h3 : (∑ r : R, β r * y r) = ∑ r : R, if FollowsPath l p (features r) then β r else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [y]
      split_ifs <;> simp
    rw [h1, h2, h3]

/-- **Merged Subproblem Soundness (Section 3.1):** Whenever row weights are nonnegative
(`0 ≤ weight r`), every feasible solution `(u, y, w, z)` of the merged subproblem
for leaf `l` is upper-bounded in objective value by `weightedReducedCost` of a valid decision path
`p ∈ DP_l` (with `p.target` equal to the unique class `t` satisfying `w t = 1`). -/
theorem exists_path_weightedReducedCost_ge_of_isSubNewFeasible [Fintype T]
    (S : CandidateSplits k F) (features : R → F → ℝ) (label : R → T)
    (α : Leaf k → ℝ) (β : R → ℝ) (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    {weight : R → ℝ} (hW : ∀ r : R, 0 ≤ weight r)
    (l : Leaf k) {u : Ancestor l → SplitCheck F → ℝ} {y : R → ℝ} {w : T → ℝ} {z : R → ℝ}
    (hfeas : IsSubNewFeasible S features label l u y w z) :
    ∃ p : DecisionPath S T l,
      subNewObjective S α β γ weight l u y z ≤
        weightedReducedCost features label weight α β γ l p := by
  classical
  rcases hfeas with ⟨hrout, hzy, hzw, hw1, hzbin, hwbin⟩
  choose aStar haStar using
    fun j : Ancestor l => existsUnique_split_of_subproblem_routing S features l hrout j
  have hex_t : ∃ tStar : T, w tStar = 1 ∧ ∀ t : T, t ≠ tStar → w t = 0 := by
    have hnonneg : ∀ t : T, 0 ≤ w t := by
      intro t
      rcases hwbin t with h0 | h1 <;> linarith
    have hex : ∃ t ∈ (Finset.univ : Finset T), w t ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ t : T, w t = 0 := Finset.sum_eq_zero hall
      linarith
    rcases hex with ⟨t₀, _, hne⟩
    have hwt₀ : w t₀ = 1 := (hwbin t₀).resolve_left hne
    refine ⟨t₀, hwt₀, fun t hne' => ?_⟩
    by_contra ht0
    have hwt : w t = 1 := (hwbin t).resolve_left ht0
    have hsub : ({t₀, t} : Finset T) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnonneg x)
    rw [Finset.sum_pair hne'.symm, hwt₀, hwt] at hle
    linarith
  rcases hex_t with ⟨tStar, hwtStar, hwtOther⟩
  let p : DecisionPath S T l := ⟨fun j => ⟨aStar j, (haStar j).1.1⟩, tStar⟩
  refine ⟨p, ?_⟩
  have hu_eq : ∀ (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 →
      u j a = if a = (p.splitAt j).1 then 1 else 0 := by
    intro j a ha
    by_cases heq : a = aStar j
    · subst heq
      simp [p, (haStar j).1.2.1]
    · simp [p, heq, (haStar j).1.2.2 a ha heq]
  have hy_eq : ∀ r : R, y r = if FollowsPath l p (features r) then 1 else 0 :=
    y_eq_indicator_followsPath S features l p hrout hu_eq
  have hz_le : ∀ r : R,
      weight r * z r ≤
        if FollowsPath l p (features r) ∧ label r = p.target then weight r else 0 := by
    intro r
    by_cases hcond : FollowsPath l p (features r) ∧ label r = p.target
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hzbin r with hz0 | hz1
      · rw [hz0, mul_zero]
        exact hW r
      · rw [hz1, mul_one]
    · simp only [hcond, ↓reduceIte]
      have hz0 : z r = 0 := by
        by_cases hfol : FollowsPath l p (features r)
        · have hlab : label r ≠ tStar := fun h => hcond ⟨hfol, h⟩
          have hle := hzw (label r) r rfl
          rw [hwtOther (label r) hlab] at hle
          rcases hzbin r with h0 | h1 <;> linarith
        · have hle := hzy r
          rw [hy_eq r] at hle
          simp only [hfol, ↓reduceIte] at hle
          rcases hzbin r with h0 | h1 <;> linarith
      rw [hz0, mul_zero]
  simp only [subNewObjective, weightedReducedCost, weightedCorrectPredictions_def]
  have h1 : (∑ r : R, weight r * z r) ≤
      ∑ r : R, if FollowsPath l p (features r) ∧ label r = p.target then weight r else 0 :=
    Finset.sum_le_sum fun r _ => hz_le r
  have h2 : (∑ j : Ancestor l, ∑ a ∈ S j.1, γ l j.1 a * u j a) =
      ∑ j : Ancestor l, γ l j.1 (p.splitAt j).1 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (p.splitAt j).1]
    · rw [hu_eq j (p.splitAt j).1 (p.splitAt j).2]
      simp
    · intro a ha hne
      rw [hu_eq j a ha]
      simp [hne]
    · intro hmem
      exact absurd (p.splitAt j).2 hmem
  have h3 : (∑ r : R, β r * y r) = ∑ r : R, if FollowsPath l p (features r) then β r else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hy_eq r]
    split_ifs <;> simp
  rw [h2, h3]
  linarith

/-- **Pricing Optimality Equivalence (Section 3.1):** With unit weights `W_r = 1`, the merged
subproblem for leaf `l` has no positive-reduced-cost solution iff none of the
`|T|` original subproblems for leaf `l` and `t ∈ T` has a
positive-reduced-cost solution. -/
theorem forall_subNewObjective_le_zero_iff [Fintype T]
    (S : CandidateSplits k F) (features : R → F → ℝ)
    (label : R → T) (α : Leaf k → ℝ) (β : R → ℝ)
    (γ : Leaf k → InternalNode k → SplitCheck F → ℝ) (l : Leaf k) :
    (∀ (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ) (w : T → ℝ) (z : R → ℝ),
      IsSubNewFeasible S features label l u y w z →
        subNewObjective S α β γ (fun _ => 1) l u y z ≤ 0) ↔
    (∀ (t : T) (u : Ancestor l → SplitCheck F → ℝ) (y : R → ℝ),
      IsSubOldFeasible S features l u y →
        subOldObjective S label α β γ l t u y ≤ 0) := by
  classical
  constructor
  · intro hnew t u y hold
    rcases existsUnique_path_of_isSubOldFeasible S features label α β γ l t hold with
      ⟨p, ⟨_, _, _, hobj⟩, _⟩
    rcases exists_isSubNewFeasible_of_path S features label α β γ (fun _ => 1) l p with
      ⟨u', y', w', z', hfeas', hobj'⟩
    have hle := hnew u' y' w' z' hfeas'
    rw [hobj]
    linarith [weightedReducedCost_ones_eq features label α β γ l p]
  · intro hold u y w z hnew
    rcases exists_path_weightedReducedCost_ge_of_isSubNewFeasible S features label α β γ
      (fun _ => zero_le_one) l hnew with ⟨p, hle⟩
    rcases exists_isSubOldFeasible_of_path S features label α β γ l p with
      ⟨u', y', hfeas', hobj'⟩
    have hle' := hold p.target u' y' hfeas'
    rw [weightedReducedCost_ones_eq] at hle
    linarith

end Models

end Papers.arxiv_2308_11477
