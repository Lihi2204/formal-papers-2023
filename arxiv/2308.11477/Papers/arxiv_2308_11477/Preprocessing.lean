module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krunal Kishor Patel, Guy Desaulniers,
   Andrea Lodi, "An improved column-generation-based matheuristic for learning classification
   trees", arXiv:2308.11477 (v2), https://arxiv.org/abs/2308.11477. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11477.Subproblem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Reachable-Node Equivalence and Duplicate-Row Weight Compression

Formalizes the dataset preprocessing reduction of Patel, Desaulniers, and Lodi
(`arXiv:2308.11477v2`, Section 4.1 step 5 and Section 4.2):

1. **Reachable internal nodes (`IsReachableNode`)**: an internal node `j ∈ N_{int}` is reachable by
   a feature vector `v` if for every strict ancestor `j'` of `j`, there exists a candidate split
   check `a ∈ S_{j'}` routing `v` toward `j`.
2. **Reachable-node equivalence (`RowEquivalentOnReachable`)**: two feature vectors `v₁, v₂` that
   take the same branch on all candidate split checks of all nodes reachable by `v₁` have the
   exact same reachable node set (proved by strong induction on node depth) and follow the exact
   same set of decision paths `p ∈ DP_l` for every leaf `l ∈ N_{lf}`.
3. **Duplicate-row weight compression (`mergeWeight`)**: merging two distinct training rows
   `r₁ ≠ r₂` with `label r₁ = label r₂` and `RowEquivalentOnReachable S (features r₁) (features r₂)`
   by setting `W'_{r₁} = W_{r₁} + W_{r₂}` and `W'_{r₂} = 0` preserves row-coverage constraints
   (1c), weighted master objectives (1a), and weighted subproblem reduced costs (Model (3))
   identically.

## Main declarations

- `Papers.arxiv_2308_11477.strictAncestor`, `Papers.arxiv_2308_11477.IsReachableNode`,
  `Papers.arxiv_2308_11477.isReachableNode_iff_exists_assignment`: reachable internal nodes for
  a feature vector `v` with respect to candidate split checks `S`.
- `Papers.arxiv_2308_11477.RowEquivalentOnReachable`,
  `Papers.arxiv_2308_11477.isReachableNode_iff_of_rowEquivalentOnReachable`,
  `Papers.arxiv_2308_11477.rowEquivalentOnReachable_symm`,
  `Papers.arxiv_2308_11477.rowEquivalentOnReachable_trans`: equivalence relation property of
  reachable-node branch agreement.
- `Papers.arxiv_2308_11477.followsPath_iff_of_rowEquivalentOnReachable`: exact path-following
  invariance across all leaves `l` and decision paths `p ∈ DP_l`.
- `Papers.arxiv_2308_11477.mergeWeight`,
  `Papers.arxiv_2308_11477.weightedMasterObjective_merge_eq`,
  `Papers.arxiv_2308_11477.weightedReducedCost_merge_eq`: invariance of master and subproblem
  objectives under duplicate-row weight aggregation.

## Source correspondence

Formalizes `Rev1DTreeCG.tex` (`arXiv:2308.11477v2`, Section 4.1 step 5 and Section 4.2).
-/

@[expose] public section

namespace Papers.arxiv_2308_11477

/-! ### 1. Strict Ancestors of Internal Nodes and Reachability -/

section Reachability
variable {k : ℕ} {F : Type*}

/-- The strict ancestor of internal node `j` at depth `i < j.1`. -/
def strictAncestor (j : InternalNode k) (i : Fin j.1) : InternalNode k :=
  ⟨⟨i.1, Nat.lt_trans i.2 j.1.2⟩, fun m : Fin i => j.2 ⟨m.1, Nat.lt_trans m.2 i.2⟩⟩

@[simp, grind =]
lemma strictAncestor_fst (j : InternalNode k) (i : Fin j.1) :
    (strictAncestor j i).1 = ⟨i.1, Nat.lt_trans i.2 j.1.2⟩ :=
  rfl

@[simp, grind =]
lemma strictAncestor_snd (j : InternalNode k) (i : Fin j.1) (m : Fin i) :
    (strictAncestor j i).2 m = j.2 ⟨m.1, Nat.lt_trans m.2 i.2⟩ :=
  rfl

/-- Any strict ancestor of an ancestor `j` of leaf `l` is itself an ancestor of `l`. -/
lemma isAncestor_strictAncestor {j : InternalNode k} {l : Leaf k}
    (hj : IsAncestor j l) (i : Fin j.1) :
    IsAncestor (strictAncestor j i) l := by
  intro m
  exact hj ⟨m.1, Nat.lt_trans m.2 i.2⟩

/-- An internal node `j ∈ N_{int}` is reachable by feature vector `v : F → ℝ` under candidate
split sets `S` if at every strict ancestor depth `i < j.1`, at least one candidate split check
`a ∈ S_{strictAncestor j i}` routes `v` along the branch `j.2 i` leading toward `j`
(Section 4.2). -/
def IsReachableNode (S : CandidateSplits k F) (v : F → ℝ) (j : InternalNode k) : Prop :=
  ∀ i : Fin j.1, ∃ a ∈ S (strictAncestor j i), branchBool a v = j.2 i

/-- Definitional equality for `IsReachableNode`. -/
lemma isReachableNode_def (S : CandidateSplits k F) (v : F → ℝ) (j : InternalNode k) :
    IsReachableNode S v j ↔
      ∀ i : Fin j.1, ∃ a ∈ S (strictAncestor j i), branchBool a v = j.2 i :=
  Iff.rfl

/-- Equivalent choice-function characterization of reachability: `j` is reachable by `v` iff
there exists an assignment of candidate split checks to the strict ancestors of `j` whose branch
outcomes on `v` follow the prefix `j.2`. -/
theorem isReachableNode_iff_exists_assignment (S : CandidateSplits k F) (v : F → ℝ)
    (j : InternalNode k) :
    IsReachableNode S v j ↔
      ∃ s : ∀ i : Fin j.1, S (strictAncestor j i), ∀ i : Fin j.1, branchBool (s i).1 v = j.2 i := by
  constructor
  · intro h
    classical
    choose a ha ha_eq using h
    exact ⟨fun i => ⟨a i, ha i⟩, ha_eq⟩
  · rintro ⟨s, hs⟩ i
    exact ⟨(s i).1, (s i).2, hs i⟩

/-- The root node (depth `0`) is reachable by every feature vector `v`. -/
theorem isReachableNode_root (S : CandidateSplits k F) (v : F → ℝ) (hk : 0 < k) :
    IsReachableNode S v ⟨⟨0, hk⟩, Fin.elim0⟩ := by
  intro i
  exact Fin.elim0 i

/-- Every strict ancestor of a reachable internal node is itself reachable. -/
theorem isReachableNode_strictAncestor {S : CandidateSplits k F} {v : F → ℝ}
    {j : InternalNode k} (hj : IsReachableNode S v j) (i : Fin j.1) :
    IsReachableNode S v (strictAncestor j i) := by
  intro m
  exact hj ⟨m.1, Nat.lt_trans m.2 i.2⟩

/-! ### 2. Reachable-Node Branch Equivalence and Path-Following Invariance -/

/-- Two feature vectors `v₁, v₂ : F → ℝ` agree on all candidate split checks of all nodes
reachable by `v₁` (Section 4.1 step 5). -/
def RowEquivalentOnReachable (S : CandidateSplits k F) (v₁ v₂ : F → ℝ) : Prop :=
  ∀ (j : InternalNode k), IsReachableNode S v₁ j →
    ∀ a ∈ S j, branchBool a v₁ = branchBool a v₂

/-- Definitional equality for `RowEquivalentOnReachable`. -/
lemma rowEquivalentOnReachable_def (S : CandidateSplits k F) (v₁ v₂ : F → ℝ) :
    RowEquivalentOnReachable S v₁ v₂ ↔
      ∀ (j : InternalNode k), IsReachableNode S v₁ j →
        ∀ a ∈ S j, branchBool a v₁ = branchBool a v₂ :=
  Iff.rfl

/-- Reflexivity of `RowEquivalentOnReachable`. -/
theorem rowEquivalentOnReachable_refl (S : CandidateSplits k F) (v : F → ℝ) :
    RowEquivalentOnReachable S v v :=
  fun _ _ _ _ => rfl

/-- Strong induction on node depth: if `v₁` and `v₂` agree on all candidate splits of nodes
reachable by `v₁`, then `v₁` and `v₂` have the exact same set of reachable internal nodes. -/
theorem isReachableNode_iff_of_rowEquivalentOnReachable {S : CandidateSplits k F}
    {v₁ v₂ : F → ℝ} (heq : RowEquivalentOnReachable S v₁ v₂) (j : InternalNode k) :
    IsReachableNode S v₁ j ↔ IsReachableNode S v₂ j := by
  rcases j with ⟨⟨d, hd⟩, σ⟩
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    constructor
    · intro hr₁ i
      have hreach_anc₁ : IsReachableNode S v₁ (strictAncestor ⟨⟨d, hd⟩, σ⟩ i) :=
        isReachableNode_strictAncestor hr₁ i
      rcases hr₁ i with ⟨a, haS, hab⟩
      refine ⟨a, haS, ?_⟩
      rw [← heq (strictAncestor ⟨⟨d, hd⟩, σ⟩ i) hreach_anc₁ a haS, hab]
    · intro hr₂ i
      have hreach_anc₂ : IsReachableNode S v₂ (strictAncestor ⟨⟨d, hd⟩, σ⟩ i) :=
        isReachableNode_strictAncestor hr₂ i
      have hreach_anc₁ : IsReachableNode S v₁ (strictAncestor ⟨⟨d, hd⟩, σ⟩ i) :=
        (ih i.1 i.2 (Nat.lt_trans i.2 hd)
          (fun m : Fin i => σ ⟨m.1, Nat.lt_trans m.2 i.2⟩)).mpr hreach_anc₂
      rcases hr₂ i with ⟨a, haS, hab⟩
      refine ⟨a, haS, ?_⟩
      rw [heq (strictAncestor ⟨⟨d, hd⟩, σ⟩ i) hreach_anc₁ a haS, hab]

/-- Symmetry of `RowEquivalentOnReachable`. -/
theorem rowEquivalentOnReachable_symm {S : CandidateSplits k F} {v₁ v₂ : F → ℝ}
    (heq : RowEquivalentOnReachable S v₁ v₂) :
    RowEquivalentOnReachable S v₂ v₁ := by
  intro j hr₂ a haS
  have hr₁ : IsReachableNode S v₁ j :=
    (isReachableNode_iff_of_rowEquivalentOnReachable heq j).mpr hr₂
  exact (heq j hr₁ a haS).symm

/-- Transitivity of `RowEquivalentOnReachable`. -/
theorem rowEquivalentOnReachable_trans {S : CandidateSplits k F} {v₁ v₂ v₃ : F → ℝ}
    (h12 : RowEquivalentOnReachable S v₁ v₂) (h23 : RowEquivalentOnReachable S v₂ v₃) :
    RowEquivalentOnReachable S v₁ v₃ := by
  intro j hr₁ a haS
  have hr₂ : IsReachableNode S v₂ j :=
    (isReachableNode_iff_of_rowEquivalentOnReachable h12 j).mp hr₁
  exact (h12 j hr₁ a haS).trans (h23 j hr₂ a haS)

/-- Every ancestor `j` of leaf `l` on a decision path `p ∈ DP_l` followed by `v` is reachable by
`v`. -/
lemma isReachableNode_of_followsPath {T : Type*} {S : CandidateSplits k F}
    {l : Leaf k} {p : DecisionPath S T l} {v : F → ℝ}
    (hfol : FollowsPath l p v) (j : Ancestor l) :
    IsReachableNode S v j.1 := by
  intro i
  let j' : Ancestor l := ⟨strictAncestor j.1 i, isAncestor_strictAncestor j.2 i⟩
  refine ⟨(p.splitAt j').1, (p.splitAt j').2, ?_⟩
  rw [(followsPath_iff_forall_branchBool l p v).mp hfol j']
  exact j.2 i

/-- **Path-Following Invariance under Reachable-Node Equivalence (Sections 4.1–4.2):** If `v₁` and
`v₂` take the same branches on all candidate split checks of reachable nodes, then for every
leaf `l ∈ N_{lf}` and every decision path `p ∈ DP_l`, `v₁` follows `p` iff `v₂` follows `p`. -/
theorem followsPath_iff_of_rowEquivalentOnReachable {T : Type*} {S : CandidateSplits k F}
    {v₁ v₂ : F → ℝ} (heq : RowEquivalentOnReachable S v₁ v₂)
    (l : Leaf k) (p : DecisionPath S T l) :
    FollowsPath l p v₁ ↔ FollowsPath l p v₂ := by
  constructor
  · intro hfol₁
    rw [followsPath_iff_forall_branchBool] at hfol₁ ⊢
    intro j
    have hr₁ : IsReachableNode S v₁ j.1 :=
      isReachableNode_of_followsPath ((followsPath_iff_forall_branchBool l p v₁).mpr hfol₁) j
    rw [← heq j.1 hr₁ (p.splitAt j).1 (p.splitAt j).2]
    exact hfol₁ j
  · intro hfol₂
    have heq' := rowEquivalentOnReachable_symm heq
    rw [followsPath_iff_forall_branchBool] at hfol₂ ⊢
    intro j
    have hr₂ : IsReachableNode S v₂ j.1 :=
      isReachableNode_of_followsPath ((followsPath_iff_forall_branchBool l p v₂).mpr hfol₂) j
    rw [← heq' j.1 hr₂ (p.splitAt j).1 (p.splitAt j).2]
    exact hfol₂ j

end Reachability

/-! ### 3. Duplicate-Row Weight Compression in Master and Pricing Subproblems -/

section Compression
variable {k : ℕ} {R F T : Type*}

/-- Updated row weights after merging duplicate row `r₂` into `r₁`: row `r₁` receives
`W'_{r₁} = W_{r₁} + W_{r₂}`, row `r₂` receives `W'_{r₂} = 0` (removing its constraint), and all
other rows keep `W'_r = W_r` (Section 4.1 step 5 and Section 4.2). -/
def mergeWeight [DecidableEq R] (weight : R → ℝ) (r₁ r₂ : R) (r : R) : ℝ :=
  if r = r₁ then weight r₁ + weight r₂ else if r = r₂ then 0 else weight r

/-- Duplicate rows `v₁, v₂` equivalent on reachable nodes have identical row-coverage sums
(`rowCoverageSum`) and identical row-coverage constraints (1c). -/
theorem rowCoverageSum_eq_of_rowEquivalentOnReachable [Fintype T]
    {S : CandidateSplits k F} {v₁ v₂ : F → ℝ}
    (heq : RowEquivalentOnReachable S v₁ v₂)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    rowCoverageSum S x v₁ = rowCoverageSum S x v₂ := by
  classical
  simp only [rowCoverageSum_def]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : FollowsPath l p v₁
  · have h2 : FollowsPath l p v₂ := (followsPath_iff_of_rowEquivalentOnReachable heq l p).mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ FollowsPath l p v₂ :=
      fun h => h1 ((followsPath_iff_of_rowEquivalentOnReachable heq l p).mpr h)
    simp only [h1, h2, ↓reduceIte]

/-- Corollary: constraint (1c) for `r₁` holds iff constraint (1c) for `r₂`
holds whenever `RowEquivalentOnReachable S (features r₁) (features r₂)`. -/
theorem rowCoverageEq_iff_of_rowEquivalentOnReachable [Fintype T]
    {S : CandidateSplits k F} (features : R → F → ℝ) {r₁ r₂ : R}
    (heq : RowEquivalentOnReachable S (features r₁) (features r₂))
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    rowCoverageSum S x (features r₁) = 1 ↔ rowCoverageSum S x (features r₂) = 1 := by
  rw [rowCoverageSum_eq_of_rowEquivalentOnReachable heq x]

/-- **Weighted Accuracy Invariance under Row Merging (Sections 4.1–4.2):** If `r₁ ≠ r₂`,
`label r₁ = label r₂`, and `RowEquivalentOnReachable S (features r₁) (features r₂)`, then
`weightedCorrectPredictions` with `mergeWeight weight r₁ r₂` equals `weightedCorrectPredictions`
with `weight` for every leaf `l` and decision path `p ∈ DP_l`. -/
theorem weightedCorrectPredictions_merge_eq [Fintype R] [DecidableEq R] [DecidableEq T]
    {S : CandidateSplits k F} (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) {r₁ r₂ : R} (hne : r₁ ≠ r₂)
    (hlab : label r₁ = label r₂)
    (heq : RowEquivalentOnReachable S (features r₁) (features r₂))
    (l : Leaf k) (p : DecisionPath S T l) :
    weightedCorrectPredictions features label (mergeWeight weight r₁ r₂) l p =
      weightedCorrectPredictions features label weight l p := by
  classical
  simp only [weightedCorrectPredictions_def]
  have h12 : (FollowsPath l p (features r₁) ∧ label r₁ = p.target) ↔
      (FollowsPath l p (features r₂) ∧ label r₂ = p.target) :=
    and_congr (followsPath_iff_of_rowEquivalentOnReachable heq l p)
      (by rw [hlab])
  have herase₁ := Finset.add_sum_erase (Finset.univ : Finset R)
    (fun r : R => if FollowsPath l p (features r) ∧ label r = p.target then
      mergeWeight weight r₁ r₂ r else 0) (Finset.mem_univ r₁)
  have herase₁' := Finset.add_sum_erase (Finset.univ : Finset R)
    (fun r : R => if FollowsPath l p (features r) ∧ label r = p.target then
      weight r else 0) (Finset.mem_univ r₁)
  have hr₂_mem : r₂ ∈ (Finset.univ : Finset R).erase r₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩
  have herase₂ := Finset.add_sum_erase ((Finset.univ : Finset R).erase r₁)
    (fun r : R => if FollowsPath l p (features r) ∧ label r = p.target then
      mergeWeight weight r₁ r₂ r else 0) hr₂_mem
  have herase₂' := Finset.add_sum_erase ((Finset.univ : Finset R).erase r₁)
    (fun r : R => if FollowsPath l p (features r) ∧ label r = p.target then
      weight r else 0) hr₂_mem
  have hrest :
      (∑ r ∈ ((Finset.univ : Finset R).erase r₁).erase r₂,
        if FollowsPath l p (features r) ∧ label r = p.target then
          mergeWeight weight r₁ r₂ r else 0) =
      ∑ r ∈ ((Finset.univ : Finset R).erase r₁).erase r₂,
        if FollowsPath l p (features r) ∧ label r = p.target then
          weight r else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases Finset.mem_erase.mp hr with ⟨hr2, hr'⟩
    rcases Finset.mem_erase.mp hr' with ⟨hr1, _⟩
    simp [mergeWeight, hr1, hr2]
  rw [← herase₁, ← herase₂, ← herase₁', ← herase₂', hrest]
  simp only [mergeWeight, ↓reduceIte, hne.symm]
  by_cases hc₁ : FollowsPath l p (features r₁) ∧ label r₁ = p.target
  · have hc₂ : FollowsPath l p (features r₂) ∧ label r₂ = p.target := h12.mp hc₁
    simp only [hc₁, hc₂, and_self, ↓reduceIte]
    linarith
  · have hc₂ : ¬ (FollowsPath l p (features r₂) ∧ label r₂ = p.target) :=
      fun h => hc₁ (h12.mpr h)
    simp only [hc₁, hc₂, ↓reduceIte]

/-- **Master Objective Invariance under Duplicate-Row Compression (Sections 4.1–4.2):** Merging two
same-label rows `r₁ ≠ r₂` that agree on all candidate splits of reachable nodes preserves
`weightedMasterObjective` identically for every `x`. -/
theorem weightedMasterObjective_merge_eq [Fintype R] [DecidableEq R]
    [Fintype T] [DecidableEq T]
    {S : CandidateSplits k F} (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) {r₁ r₂ : R} (hne : r₁ ≠ r₂)
    (hlab : label r₁ = label r₂)
    (heq : RowEquivalentOnReachable S (features r₁) (features r₂))
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    weightedMasterObjective features label (mergeWeight weight r₁ r₂) x =
      weightedMasterObjective features label weight x := by
  simp only [weightedMasterObjective_def,
    weightedCorrectPredictions_merge_eq features label weight hne hlab heq]

/-- **Pricing Reduced-Cost Invariance under Duplicate-Row Compression (Sections 4.1–4.2):** Merging
two same-label rows `r₁ ≠ r₂` that agree on all candidate splits of reachable nodes preserves
`weightedReducedCost` identically for every leaf `l` and decision path `p ∈ DP_l`. -/
theorem weightedReducedCost_merge_eq [Fintype R] [DecidableEq R] [DecidableEq T]
    {S : CandidateSplits k F} (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) {r₁ r₂ : R} (hne : r₁ ≠ r₂)
    (hlab : label r₁ = label r₂)
    (heq : RowEquivalentOnReachable S (features r₁) (features r₂))
    (α : Leaf k → ℝ) (β : R → ℝ) (γ : Leaf k → InternalNode k → SplitCheck F → ℝ)
    (l : Leaf k) (p : DecisionPath S T l) :
    weightedReducedCost features label (mergeWeight weight r₁ r₂) α β γ l p =
      weightedReducedCost features label weight α β γ l p := by
  simp only [weightedReducedCost_def,
    weightedCorrectPredictions_merge_eq features label weight hne hlab heq]

end Compression

end Papers.arxiv_2308_11477
