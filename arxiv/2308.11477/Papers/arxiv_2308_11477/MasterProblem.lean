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

public import Papers.arxiv_2308_11477.Tree

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Integer Master Problem Formulations and Redundancy of Row-Coverage Constraints

Formalizes the integer master problem (Model (1), Section 2) and reduced integer master
problem (Model (5), Section 3.2) of Patel, Desaulniers, and Lodi (`arXiv:2308.11477v2`),
proving Lemma 3.1 and Theorem 3.2.

## Main declarations

- `Papers.arxiv_2308_11477.correctPredictions`,
  `Papers.arxiv_2308_11477.weightedCorrectPredictions`,
  `Papers.arxiv_2308_11477.masterObjective`,
  `Papers.arxiv_2308_11477.weightedMasterObjective`: path accuracy coefficients `CP(p)` and
  master problem objective functions (eq. (1a)).
- `Papers.arxiv_2308_11477.leafPartitionEq`, `Papers.arxiv_2308_11477.rowCoverageEq`,
  `Papers.arxiv_2308_11477.splitConsistencyEq`: master problem constraints (1b), (1c), and (1d).
- `Papers.arxiv_2308_11477.IsMasterOldFeasible`,
  `Papers.arxiv_2308_11477.IsMasterNewFeasible`: feasibility predicates for the full integer
  master problem (Model (1)) and the reduced master problem (Model (5)).
- `Papers.arxiv_2308_11477.existsUnique_rho_eq_one`: Lemma 3.1, showing every internal node
  receives a unique candidate split check (eq. (4)).
- `Papers.arxiv_2308_11477.rowCoverageEq_of_isMasterNewFeasible`,
  `Papers.arxiv_2308_11477.isMasterOldFeasible_iff_isMasterNewFeasible`: Theorem 3.2, proving
  that constraints (1c) are implied by (1b) and (1d)–(1f) for every tree of depth `k ≥ 1`.
- `Papers.arxiv_2308_11477.exists_not_rowCoverageEq_without_binaryX`: sharpness counterexample at
  depth `k = 2` showing binary/nonnegativity constraints on `x` are necessary for Theorem 3.2.
- `Papers.arxiv_2308_11477.exists_isMasterOldFeasible_depthTwo`: intended-domain non-vacuity
  witness on a depth-2, 3-class, 2-feature dataset.

## Source correspondence

Formalizes `Rev1DTreeCG.tex` (`arXiv:2308.11477v2`, Section 2 Model (1) eqs. (1a)–(1f), and
Section 3.2: Lemma 3.1 eq. (4) and Theorem 3.2 Model (5) eqs. (5a)–(5e)).
-/

@[expose] public section

namespace Papers.arxiv_2308_11477

/-! ### 1. Correct-Prediction Objective Coefficients and Master Objectives -/

section Objective
variable {k : ℕ} {R F T : Type*} [Fintype R] [DecidableEq T] {S : CandidateSplits k F}

/-- Number of training rows `CP(p)` in `R` that follow path `p ∈ DP_l` and match `p.target`. -/
noncomputable def correctPredictions (features : R → F → ℝ) (label : R → T)
    (l : Leaf k) (p : DecisionPath S T l) : ℕ :=
  (Finset.univ.filter fun r : R => FollowsPath l p (features r) ∧ label r = p.target).card

/-- Definitional equality for `correctPredictions`. -/
lemma correctPredictions_def (features : R → F → ℝ) (label : R → T)
    (l : Leaf k) (p : DecisionPath S T l) :
    correctPredictions features label l p =
      (Finset.univ.filter fun r : R => FollowsPath l p (features r) ∧ label r = p.target).card :=
  rfl

/-- Weighted sum `CP_W(p)` of correctly predicted training rows for path `p ∈ DP_l`. -/
noncomputable def weightedCorrectPredictions (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) (l : Leaf k) (p : DecisionPath S T l) : ℝ :=
  ∑ r : R, if FollowsPath l p (features r) ∧ label r = p.target then weight r else 0

/-- Definitional equality for `weightedCorrectPredictions`. -/
lemma weightedCorrectPredictions_def (features : R → F → ℝ) (label : R → T)
    (weight : R → ℝ) (l : Leaf k) (p : DecisionPath S T l) :
    weightedCorrectPredictions features label weight l p =
      ∑ r : R, if FollowsPath l p (features r) ∧ label r = p.target then weight r else 0 :=
  rfl

/-- When every row has unit weight `1`, `weightedCorrectPredictions` equals `correctPredictions`. -/
theorem weightedCorrectPredictions_ones_eq (features : R → F → ℝ) (label : R → T)
    (l : Leaf k) (p : DecisionPath S T l) :
    weightedCorrectPredictions features label (fun _ => 1) l p =
      (correctPredictions features label l p : ℝ) := by
  rw [weightedCorrectPredictions_def, correctPredictions_def]
  simp

/-- Unweighted master problem objective (eq. (1a)):
`∑_{l ∈ N_{lf}} ∑_{p ∈ DP_l} CP(p) x_p`. -/
noncomputable def masterObjective [Fintype T]
    (features : R → F → ℝ) (label : R → T)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) : ℝ :=
  ∑ l : Leaf k, ∑ p : DecisionPath S T l, (correctPredictions features label l p : ℝ) * x l p

/-- Weighted master problem objective: `∑_{l ∈ N_{lf}} ∑_{p ∈ DP_l} CP_W(p) x_p`. -/
noncomputable def weightedMasterObjective [Fintype T]
    (features : R → F → ℝ) (label : R → T) (weight : R → ℝ)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) : ℝ :=
  ∑ l : Leaf k, ∑ p : DecisionPath S T l,
    weightedCorrectPredictions features label weight l p * x l p

/-- Definitional equality for `weightedMasterObjective`. -/
lemma weightedMasterObjective_def [Fintype T]
    (features : R → F → ℝ) (label : R → T) (weight : R → ℝ)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    weightedMasterObjective features label weight x =
      ∑ l : Leaf k, ∑ p : DecisionPath S T l,
        weightedCorrectPredictions features label weight l p * x l p :=
  rfl

/-- With unit weights, `weightedMasterObjective` coincides with `masterObjective`. -/
theorem weightedMasterObjective_ones_eq [Fintype T]
    (features : R → F → ℝ) (label : R → T)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    weightedMasterObjective features label (fun _ => 1) x =
      masterObjective features label x := by
  simp only [weightedMasterObjective, masterObjective, weightedCorrectPredictions_ones_eq]

end Objective

/-! ### 2. Constraints and Feasibility of Models (1) and (5) -/

section Constraints
variable {k : ℕ} {R F T : Type*} [Fintype T]

/-- Constraint (1b): exactly one decision path `p ∈ DP_l` is selected for each leaf
`l ∈ N_{lf}`. -/
def leafPartitionEq (S : CandidateSplits k F) (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) : Prop :=
  ∀ l : Leaf k, ∑ p : DecisionPath S T l, x l p = 1

/-- Definitional equality for `leafPartitionEq`. -/
lemma leafPartitionEq_def (S : CandidateSplits k F) (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    leafPartitionEq S x ↔ ∀ l : Leaf k, ∑ p : DecisionPath S T l, x l p = 1 :=
  Iff.rfl

/-- Constraint (1c) evaluated on an arbitrary feature vector `v : F → ℝ`: the path
weights on paths followed by `v` sum to `1`. -/
noncomputable def rowCoverageSum (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) (v : F → ℝ) : ℝ :=
  ∑ l : Leaf k, ∑ p : DecisionPath S T l, if FollowsPath l p v then x l p else 0

/-- Definitional equality for `rowCoverageSum`. -/
lemma rowCoverageSum_def (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) (v : F → ℝ) :
    rowCoverageSum S x v =
      ∑ l : Leaf k, ∑ p : DecisionPath S T l, if FollowsPath l p v then x l p else 0 :=
  rfl

/-- Constraint (1c): every training row `r ∈ R` follows paths whose weights sum to `1`. -/
def rowCoverageEq (S : CandidateSplits k F) (features : R → F → ℝ)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) : Prop :=
  ∀ r : R, rowCoverageSum S x (features r) = 1

/-- Definitional equality for `rowCoverageEq`. -/
lemma rowCoverageEq_def (S : CandidateSplits k F) (features : R → F → ℝ)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) :
    rowCoverageEq S features x ↔ ∀ r : R, rowCoverageSum S x (features r) = 1 :=
  Iff.rfl

/-- Constraint (1d): for each leaf `l`, ancestor internal node `j ∈ p_{BT}(l)`, and
candidate split check `a ∈ S_j`, the sum of `x_p` over paths in `DP_l` assigning `a` at `j`
equals `ρ_{j,a}`. -/
def splitConsistencyEq [DecidableEq F] (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (ρ : InternalNode k → SplitCheck F → ℝ) : Prop :=
  ∀ (l : Leaf k) (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 →
    ∑ p : DecisionPath S T l with (p.splitAt j).1 = a, x l p = ρ j.1 a

/-- Definitional equality for `splitConsistencyEq`. -/
lemma splitConsistencyEq_def [DecidableEq F] (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (ρ : InternalNode k → SplitCheck F → ℝ) :
    splitConsistencyEq S x ρ ↔
      ∀ (l : Leaf k) (j : Ancestor l) (a : SplitCheck F), a ∈ S j.1 →
        ∑ p : DecisionPath S T l with (p.splitAt j).1 = a, x l p = ρ j.1 a :=
  Iff.rfl

/-- Integrality (1e): `x_p ∈ {0, 1}` for all `l ∈ N_{lf}` and `p ∈ DP_l`. -/
def binaryPathVars (S : CandidateSplits k F) (x : ∀ l : Leaf k, DecisionPath S T l → ℝ) : Prop :=
  ∀ (l : Leaf k) (p : DecisionPath S T l), x l p = 0 ∨ x l p = 1

/-- Integrality (1f): `ρ_{j,a} ∈ {0, 1}` for all `j ∈ N_{int}` and `a ∈ S_j`. -/
def binarySplitVars (S : CandidateSplits k F) (ρ : InternalNode k → SplitCheck F → ℝ) : Prop :=
  ∀ (j : InternalNode k) (a : SplitCheck F), a ∈ S j → ρ j a = 0 ∨ ρ j a = 1

/-- Feasible solution to the full integer master problem (Model (1), eqs. (1b)–(1f)). -/
def IsMasterOldFeasible [DecidableEq F] (S : CandidateSplits k F) (features : R → F → ℝ)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (ρ : InternalNode k → SplitCheck F → ℝ) : Prop :=
  leafPartitionEq S x ∧
    rowCoverageEq S features x ∧
    splitConsistencyEq S x ρ ∧
    binaryPathVars S x ∧
    binarySplitVars S ρ

/-- Feasible solution to the reduced integer master problem (Model (5), eqs. (5b)–(5e)),
which omits the data-dependent row-coverage constraints (1c). -/
def IsMasterNewFeasible [DecidableEq F] (S : CandidateSplits k F)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (ρ : InternalNode k → SplitCheck F → ℝ) : Prop :=
  leafPartitionEq S x ∧
    splitConsistencyEq S x ρ ∧
    binaryPathVars S x ∧
    binarySplitVars S ρ

end Constraints

/-! ### 3. Lemma 3.1 and Theorem 3.2 -/

section ImpliedBeta
variable {k : ℕ} {R F T : Type*} [DecidableEq F] [Fintype T]

private lemma existsUnique_eq_one_of_binary_sum_eq_one {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) (hbin : ∀ i ∈ s, f i = 0 ∨ f i = 1) (hsum : ∑ i ∈ s, f i = 1) :
    ∃! i : ι, i ∈ s ∧ f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  classical
  have hnonneg : ∀ i ∈ s, 0 ≤ f i := by
    intro i hi
    rcases hbin i hi with h0 | h1 <;> linarith
  have hex : ∃ i ∈ s, f i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero hall
    linarith
  rcases hex with ⟨i₀, hi₀, hne⟩
  have hfi₀ : f i₀ = 1 := (hbin i₀ hi₀).resolve_left hne
  have hother : ∀ j ∈ s, j ≠ i₀ → f j = 0 := by
    intro j hj hjne
    by_contra hj0
    have hfj : f j = 1 := (hbin j hj).resolve_left hj0
    have hsub : ({i₀, j} : Finset ι) ⊆ s := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnonneg z hz)
    rw [Finset.sum_pair hjne.symm, hfi₀, hfj] at hle
    linarith
  refine ⟨i₀, ⟨hi₀, hfi₀, hother⟩, ?_⟩
  rintro i ⟨hi, hfi, _⟩
  by_contra hne'
  have := hother i hi hne'
  linarith

/-- **Lemma 3.1:** In any solution `(x, ρ)` satisfying constraints
(1b), (1d), and (1f), every internal node `j ∈ N_{int}` has
a unique candidate split check `a^*_j ∈ S_j` with `ρ_{j, a^*_j} = 1` and `ρ_{j, a} = 0` for all
`a ∈ S_j \ {a^*_j}` (eq. (4)). -/
theorem existsUnique_rho_eq_one (S : CandidateSplits k F)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    {ρ : InternalNode k → SplitCheck F → ℝ}
    (hα : leafPartitionEq S x) (hγ : splitConsistencyEq S x ρ) (hρ : binarySplitVars S ρ)
    (j : InternalNode k) :
    ∃! aStar : SplitCheck F,
      aStar ∈ S j ∧ ρ j aStar = 1 ∧ ∀ a ∈ S j, a ≠ aStar → ρ j a = 0 := by
  rcases exists_isAncestor j with ⟨l, hj⟩
  let jAnc : Ancestor l := ⟨j, hj⟩
  have hsum : ∑ a ∈ S j, ρ j a = 1 := by
    have h1 : ∑ a ∈ S j, ρ j a =
        ∑ a ∈ S j, ∑ p : DecisionPath S T l with (p.splitAt jAnc).1 = a, x l p :=
      Finset.sum_congr rfl fun a ha => (hγ l jAnc a ha).symm
    rw [h1]
    have hfib : ∑ a ∈ S j, ∑ p : DecisionPath S T l with (p.splitAt jAnc).1 = a, x l p =
        ∑ p : DecisionPath S T l, x l p :=
      Finset.sum_fiberwise_of_maps_to (g := fun p : DecisionPath S T l => (p.splitAt jAnc).1)
        (fun p _ => (p.splitAt jAnc).2) _
    rw [hfib, hα l]
  exact existsUnique_eq_one_of_binary_sum_eq_one (S j) (ρ j) (hρ j) hsum

/-- Any feasible solution `(x, ρ)` of the reduced master problem (Model (5)) satisfies
the row-coverage equality (1c) for every feature vector `v : F → ℝ`. -/
theorem rowCoverageSum_eq_one_of_isMasterNewFeasible (S : CandidateSplits k F)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    {ρ : InternalNode k → SplitCheck F → ℝ}
    (hnew : IsMasterNewFeasible S x ρ) (v : F → ℝ) :
    rowCoverageSum S x v = 1 := by
  classical
  rcases hnew with ⟨hα, hγ, hx, hρ⟩
  choose aStar haStar using fun j : InternalNode k => existsUnique_rho_eq_one S hα hγ hρ j
  let rawAssign : InternalNode k → SplitCheck F := aStar
  let lStar : Leaf k := evalTree rawAssign v
  have hpath_split : ∀ (l : Leaf k) (p : DecisionPath S T l),
      x l p = 1 → ∀ j : Ancestor l, (p.splitAt j).1 = aStar j.1 := by
    intro l p hxp j
    have hnonneg : ∀ q : DecisionPath S T l, 0 ≤ x l q := by
      intro q
      rcases hx l q with h0 | h1 <;> linarith
    have hle :
        x l p ≤ ∑ q : DecisionPath S T l with (q.splitAt j).1 = (p.splitAt j).1, x l q := by
      refine Finset.single_le_sum (fun q _ => hnonneg q) ?_
      simp
    rw [hγ l j (p.splitAt j).1 (p.splitAt j).2, hxp] at hle
    have hbin := hρ j.1 (p.splitAt j).1 (p.splitAt j).2
    have heq1 : ρ j.1 (p.splitAt j).1 = 1 := by
      rcases hbin with h0 | h1 <;> linarith
    by_contra hne
    have hzero := (haStar j.1).1.2.2 (p.splitAt j).1 (p.splitAt j).2 hne
    linarith
  have hlStar_unique : ∃! pStar : DecisionPath S T lStar,
      x lStar pStar = 1 ∧ ∀ q : DecisionPath S T lStar, q ≠ pStar → x lStar q = 0 := by
    rcases existsUnique_eq_one_of_binary_sum_eq_one
      (Finset.univ : Finset (DecisionPath S T lStar))
      (x lStar) (fun p _ => hx lStar p) (hα lStar) with ⟨pStar, ⟨_, hp1, hp0⟩, huniq⟩
    exact ⟨pStar, ⟨hp1, fun q hq => hp0 q (Finset.mem_univ q) hq⟩,
      fun q ⟨hq1, hq0⟩ => huniq q ⟨Finset.mem_univ q, hq1, fun z _ hz => hq0 z hz⟩⟩
  rcases hlStar_unique with ⟨pStar, ⟨hpStar_one, hpStar_zero⟩, _⟩
  have hpStar_follows : FollowsPath lStar pStar v := by
    rw [followsPath_iff_forall_branchBool]
    intro j
    rw [hpath_split lStar pStar hpStar_one j]
    exact branchBool_evalTree rawAssign v j
  rw [rowCoverageSum_def]
  rw [Finset.sum_eq_single lStar]
  · rw [Finset.sum_eq_single pStar]
    · simp [hpStar_follows, hpStar_one]
    · intro q _ hq
      simp [hpStar_zero q hq]
    · intro hmem
      exact absurd (Finset.mem_univ pStar) hmem
  · intro l _ hl
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hfol
    · rcases hx l p with h0 | h1
      · exact h0
      · exfalso
        have hl_eq : l = lStar := by
          apply eq_evalTree_of_forall_ancestor rawAssign v l
          intro j
          dsimp only [rawAssign]
          rw [← hpath_split l p h1 j]
          exact (followsPath_iff_forall_branchBool l p v).mp hfol j
        exact hl hl_eq
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ lStar) hmem

/-- **Theorem 3.2 (part 1):** For any decision tree of depth `k ≥ 1`,
constraints (1c) are implied by constraints (1b) and (1d)–(1f). -/
theorem rowCoverageEq_of_isMasterNewFeasible (_hk : 1 ≤ k) (S : CandidateSplits k F)
    (features : R → F → ℝ)
    {x : ∀ l : Leaf k, DecisionPath S T l → ℝ}
    {ρ : InternalNode k → SplitCheck F → ℝ}
    (hnew : IsMasterNewFeasible S x ρ) :
    rowCoverageEq S features x :=
  fun r => rowCoverageSum_eq_one_of_isMasterNewFeasible S hnew (features r)

/-- **Theorem 3.2 (part 2):** For any decision tree of depth `k ≥ 1`,
the full integer master problem (Model (1)) and the reduced integer master problem
(Model (5)) have the exact same set of feasible solutions. -/
theorem isMasterOldFeasible_iff_isMasterNewFeasible (hk : 1 ≤ k) (S : CandidateSplits k F)
    (features : R → F → ℝ)
    (x : ∀ l : Leaf k, DecisionPath S T l → ℝ)
    (ρ : InternalNode k → SplitCheck F → ℝ) :
    IsMasterOldFeasible S features x ρ ↔ IsMasterNewFeasible S x ρ := by
  constructor
  · rintro ⟨hα, _, hγ, hx, hρ⟩
    exact ⟨hα, hγ, hx, hρ⟩
  · intro hnew
    rcases hnew with ⟨hα, hγ, hx, hρ⟩
    exact ⟨hα, rowCoverageEq_of_isMasterNewFeasible hk S features ⟨hα, hγ, hx, hρ⟩, hγ, hx, hρ⟩

/-! ### 4. Sharpness Counterexample and Non-Vacuity Witness -/

/-- Without the binary/nonnegativity requirement `x_p ∈ {0, 1}` (1e), constraints
(1b), (1d), and (1f) at depth `k = 2` do **not** imply constraint (1c). -/
theorem exists_not_rowCoverageEq_without_binaryX :
    ∃ (S : CandidateSplits 2 Unit) (features : Unit → Unit → ℝ)
      (x : ∀ l : Leaf 2, DecisionPath S Unit l → ℝ)
      (ρ : InternalNode 2 → SplitCheck Unit → ℝ),
      leafPartitionEq S x ∧ splitConsistencyEq S x ρ ∧ binarySplitVars S ρ ∧
        ¬ rowCoverageEq S features x := by
  let a0 : SplitCheck Unit := ⟨(), 0⟩
  let a1 : SplitCheck Unit := ⟨(), -1⟩
  let S : CandidateSplits 2 Unit := fun _ => {a0, a1}
  have ha0 : ∀ j : InternalNode 2, a0 ∈ S j := fun _ => by simp [S]
  have ha1 : ∀ j : InternalNode 2, a1 ∈ S j := fun _ => by simp [S]
  let l00 : Leaf 2 := fun _ => false
  let anc0 : Ancestor l00 := ⟨⟨⟨0, by omega⟩, Fin.elim0⟩, fun i => Fin.elim0 i⟩
  let anc1 : Ancestor l00 := ⟨⟨⟨1, by omega⟩, fun _ => false⟩, fun _ => rfl⟩
  let p00 : DecisionPath S Unit l00 := ⟨fun j => ⟨a0, ha0 j.1⟩, ()⟩
  let p10 : DecisionPath S Unit l00 :=
    ⟨fun j => if j.1.1 = ⟨0, by omega⟩ then ⟨a1, ha1 j.1⟩ else ⟨a0, ha0 j.1⟩, ()⟩
  let p01 : DecisionPath S Unit l00 :=
    ⟨fun j => if j.1.1 = ⟨0, by omega⟩ then ⟨a0, ha0 j.1⟩ else ⟨a1, ha1 j.1⟩, ()⟩
  let p11 : DecisionPath S Unit l00 := ⟨fun j => ⟨a1, ha1 j.1⟩, ()⟩
  have ha0_ne_a1 : a0 ≠ a1 := by
    intro h
    have := congrArg SplitCheck.threshold h
    norm_num [a0, a1] at this
  have hne01 : p00 ≠ p10 := fun h =>
    ha0_ne_a1 (congrArg (fun q => (q.splitAt anc0).1) h)
  have hne02 : p00 ≠ p01 := fun h =>
    ha0_ne_a1 (congrArg (fun q => (q.splitAt anc1).1) h)
  have hne03 : p00 ≠ p11 := fun h =>
    ha0_ne_a1 (congrArg (fun q => (q.splitAt anc0).1) h)
  have hne12 : p10 ≠ p01 := fun h =>
    ha0_ne_a1.symm (congrArg (fun q => (q.splitAt anc0).1) h)
  have hne13 : p10 ≠ p11 := fun h =>
    ha0_ne_a1 (congrArg (fun q => (q.splitAt anc1).1) h)
  have hne23 : p01 ≠ p11 := fun h =>
    ha0_ne_a1 (congrArg (fun q => (q.splitAt anc0).1) h)
  let xL00 : DecisionPath S Unit l00 → ℝ := fun p =>
    (if (p.splitAt anc0).1 = a1 then 1 else 0) +
    (if (p.splitAt anc1).1 = a1 then 1 else 0) -
    3 * (if (p.splitAt anc0).1 = a1 ∧ (p.splitAt anc1).1 = a1 then 1 else 0)
  have hxL00_mem : ∀ p : DecisionPath S Unit l00, p ∈ ({p00, p10, p01, p11} : Finset _) := by
    intro p
    have h0 := (p.splitAt anc0).2
    have h1 := (p.splitAt anc1).2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    have hall : ∀ j : Ancestor l00, j = anc0 ∨ j = anc1 := by
      rintro ⟨⟨⟨m, hm⟩, σ⟩, hj⟩
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl
      · left; ext <;> [rfl; (simp only [heq_eq_eq]; funext i; exact Fin.elim0 i)]
      · right; ext <;> [rfl; (simp only [heq_eq_eq]; funext i; exact (hj i).symm)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; refine DecisionPath.ext (funext fun j => Subtype.ext ?_) rfl
      rcases hall j with rfl | rfl <;> assumption
    · right; right; left; refine DecisionPath.ext (funext fun j => Subtype.ext ?_) rfl
      rcases hall j with rfl | rfl <;> assumption
    · right; left; refine DecisionPath.ext (funext fun j => Subtype.ext ?_) rfl
      rcases hall j with rfl | rfl <;> assumption
    · right; right; right; refine DecisionPath.ext (funext fun j => Subtype.ext ?_) rfl
      rcases hall j with rfl | rfl <;> assumption
  let x : ∀ l : Leaf 2, DecisionPath S Unit l → ℝ := fun l p =>
    if h : l = l00 then xL00 (h ▸ p)
    else if ∀ j : Ancestor l, (p.splitAt j).1 = a0 then 1 else 0
  let ρ : InternalNode 2 → SplitCheck Unit → ℝ := fun _ a => if a = a0 then 1 else 0
  let features : Unit → Unit → ℝ := fun _ _ => 0
  refine ⟨S, features, x, ρ, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = l00
    · subst hl
      have huniv : (Finset.univ : Finset (DecisionPath S Unit l00)) = {p00, p10, p01, p11} := by
        ext p; simp [hxL00_mem p]
      simp only [x, dite_true, huniv, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, hne01, hne02, hne03, hne12, hne13, hne23, or_self,
        not_false_eq_true, Finset.sum_singleton]
      simp [xL00, p00, p10, p01, p11, anc0, anc1, ha0_ne_a1]
      norm_num
    · let p0 : DecisionPath S Unit l := ⟨fun j => ⟨a0, ha0 j.1⟩, ()⟩
      rw [Finset.sum_eq_single p0]
      · simp [x, hl, p0]
      · intro p _ hp
        have hnot : ¬ ∀ j : Ancestor l, (p.splitAt j).1 = a0 := by
          intro hall
          exact hp (DecisionPath.ext (funext fun j => Subtype.ext (hall j)) rfl)
        dsimp only [x]; split_ifs; rfl
      · intro hmem
        exact absurd (Finset.mem_univ p0) hmem
  · intro l j a ha
    by_cases hl : l = l00
    · subst hl
      have huniv : (Finset.univ : Finset (DecisionPath S Unit l00)) = {p00, p10, p01, p11} := by
        ext p; simp [hxL00_mem p]
      rw [Finset.sum_filter]
      simp only [x, dite_true, huniv, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, hne01, hne02, hne03, hne12, hne13, hne23, or_self,
        not_false_eq_true, Finset.sum_singleton]
      have hj_cases : j = anc0 ∨ j = anc1 := by
        rcases j with ⟨⟨⟨m, hm⟩, σ⟩, hj⟩
        have hm2 : m = 0 ∨ m = 1 := by omega
        rcases hm2 with rfl | rfl
        · left; ext <;> [rfl; (simp only [heq_eq_eq]; funext i; exact Fin.elim0 i)]
        · right; ext <;> [rfl; (simp only [heq_eq_eq]; funext i; exact (hj i).symm)]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rcases hj_cases with rfl | rfl
      · simp [xL00, ρ, p00, p10, p01, p11, anc0, anc1, ha0_ne_a1, ha0_ne_a1.symm]
      · simp [xL00, ρ, p00, p10, p01, p11, anc0, anc1, ha0_ne_a1, ha0_ne_a1.symm]
      · simp [xL00, ρ, p00, p10, p01, p11, anc0, anc1, ha0_ne_a1, ha0_ne_a1.symm]; norm_num
      · simp [xL00, ρ, p00, p10, p01, p11, anc0, anc1, ha0_ne_a1, ha0_ne_a1.symm]; norm_num
    · let p0 : DecisionPath S Unit l := ⟨fun j' => ⟨a0, ha0 j'.1⟩, ()⟩
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single p0]
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp [x, ρ, hl, p0]
        · dsimp only [x, ρ, p0]
          split_ifs <;> simp only [ha0_ne_a1, ha0_ne_a1.symm] at *
      · intro p _ hp
        have hnot : ¬ ∀ j' : Ancestor l, (p.splitAt j').1 = a0 := by
          intro hall
          exact hp (DecisionPath.ext (funext fun j' => Subtype.ext (hall j')) rfl)
        dsimp only [x]; split_ifs <;> rfl
      · intro hmem
        exact absurd (Finset.mem_univ p0) hmem
  · intro j a _
    by_cases ha : a = a0 <;> simp [ρ, ha]
  · intro hβ
    have h0 := hβ ()
    rw [rowCoverageSum_def] at h0
    have hsum_zero : ∀ l : Leaf 2,
        (∑ p : DecisionPath S Unit l,
          @ite ℝ (FollowsPath l p (features ())) (Classical.propDecidable _) (x l p) 0) = 0 := by
      intro l
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hfol
      · by_cases hl : l = l00
        · subst hl
          have hnot_a1 : ∀ j : Ancestor l00, (p.splitAt j).1 ≠ a1 := by
            intro j hja1
            have hb := (followsPath_iff_forall_branchBool l00 p (features ())).mp hfol j
            dsimp only [l00] at hb
            rw [hja1, branchBool_eq_false_iff] at hb
            simp only [goesLeft_def, a1, features] at hb
            norm_num at hb
          simp [x, xL00, hnot_a1 anc0, hnot_a1 anc1]
        · by_cases hall : ∀ j : Ancestor l, (p.splitAt j).1 = a0
          · exfalso
            apply hl
            funext i
            let anc : Ancestor l :=
              ⟨⟨i, fun r => l ⟨r.1, Nat.lt_trans r.2 i.2⟩⟩, fun _ => rfl⟩
            have hb := (followsPath_iff_forall_branchBool l p (features ())).mp hfol anc
            rw [hall anc] at hb
            have hfalse : branchBool a0 (features ()) = false := by
              rw [branchBool_eq_false_iff]
              simp [goesLeft_def, a0, features]
            rw [hfalse] at hb
            exact hb.symm
          · dsimp only [x]; split_ifs; rfl
      · rfl
    simp_rw [hsum_zero] at h0
    simp at h0

/-- Intended-domain non-vacuity witness: on a depth-2, 2-feature, 3-class training dataset with
four distinct training rows and multiple candidate splits per node, there exists an integer
master feasible solution `(x, ρ)` achieving full training accuracy `masterObjective = 4`. -/
theorem exists_isMasterOldFeasible_depthTwo :
    ∃ (S : CandidateSplits 2 (Fin 2)) (features : Fin 4 → Fin 2 → ℝ) (label : Fin 4 → Fin 3)
      (x : ∀ l : Leaf 2, DecisionPath S (Fin 3) l → ℝ)
      (ρ : InternalNode 2 → SplitCheck (Fin 2) → ℝ),
      IsMasterOldFeasible S features x ρ ∧ masterObjective features label x = 4 := by
  let s0 : SplitCheck (Fin 2) := ⟨0, 0⟩
  let s1 : SplitCheck (Fin 2) := ⟨1, 0⟩
  let sAlt : SplitCheck (Fin 2) := ⟨0, 5⟩
  let S : CandidateSplits 2 (Fin 2) := fun j =>
    if j.1 = ⟨0, by omega⟩ then {s0, sAlt} else {s1, sAlt}
  let assign : ∀ j : InternalNode 2, {a : SplitCheck (Fin 2) // a ∈ S j} := fun j =>
    if h : j.1 = ⟨0, by omega⟩ then ⟨s0, by simp [S, h]⟩
    else ⟨s1, by dsimp only [S]; split_ifs; simp⟩
  let leafTarget : Leaf 2 → Fin 3 := fun l =>
    if l ⟨0, by omega⟩ = false then
      if l ⟨1, by omega⟩ = false then 0 else 1
    else 2
  let x : ∀ l : Leaf 2, DecisionPath S (Fin 3) l → ℝ := fun l p =>
    if p = restrictAssignToPath assign l (leafTarget l) then 1 else 0
  let ρ : InternalNode 2 → SplitCheck (Fin 2) → ℝ := fun j a =>
    if a = (assign j).1 then 1 else 0
  let features : Fin 4 → Fin 2 → ℝ := fun r f =>
    match r.1, f.1 with
    | 0, 0 => -1
    | 0, _ => -1
    | 1, 0 => -1
    | 1, _ => 1
    | 2, 0 => 1
    | 2, _ => -1
    | _, 0 => 1
    | _, _ => 1
  let label : Fin 4 → Fin 3 := fun r =>
    match r.1 with
    | 0 => 0
    | 1 => 1
    | _ => 2
  have hnew : IsMasterNewFeasible S x ρ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l
      rw [Finset.sum_eq_single (restrictAssignToPath assign l (leafTarget l))]
      · simp [x]
      · intro p _ hp
        simp [x, hp]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro l j a _
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single (restrictAssignToPath assign l (leafTarget l))]
      · simp [x, ρ, restrictAssignToPath_def, eq_comm]
      · intro p _ hp
        simp [x, hp]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro l p
      by_cases hp : p = restrictAssignToPath assign l (leafTarget l) <;> simp [x, hp]
    · intro j a _
      by_cases ha : a = (assign j).1 <;> simp [ρ, ha]
  have hold : IsMasterOldFeasible S features x ρ :=
    (isMasterOldFeasible_iff_isMasterNewFeasible (by omega) S features x ρ).mpr hnew
  refine ⟨S, features, label, x, ρ, hold, ?_⟩
  rw [← weightedMasterObjective_ones_eq]
  simp only [weightedMasterObjective]
  have hswap : ∀ l : Leaf 2,
      (∑ p : DecisionPath S (Fin 3) l,
        weightedCorrectPredictions features label (fun _ => 1) l p * x l p) =
      weightedCorrectPredictions features label (fun _ => 1) l
        (restrictAssignToPath assign l (leafTarget l)) := by
    intro l
    rw [Finset.sum_eq_single (restrictAssignToPath assign l (leafTarget l))]
    · simp [x]
    · intro p _ hp
      simp [x, hp]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hswap, weightedCorrectPredictions_def]
  rw [Finset.sum_comm]
  have hrow : ∀ r : Fin 4,
      (∑ l : Leaf 2,
        if FollowsPath l (restrictAssignToPath assign l (leafTarget l)) (features r) ∧
            label r = (restrictAssignToPath assign l (leafTarget l)).target then
          (1 : ℝ)
        else 0) = 1 := by
    intro r
    rcases existsUnique_leaf_followsPath assign leafTarget (features r) with ⟨lᵣ, hlᵣ, huniq⟩
    rw [Finset.sum_eq_single lᵣ]
    · have hlab : label r = (restrictAssignToPath assign lᵣ (leafTarget lᵣ)).target := by
        rw [restrictAssignToPath_def]
        have hfl0 : branchBool (assign ⟨⟨0, by omega⟩, Fin.elim0⟩).1 (features r) =
            lᵣ ⟨0, by omega⟩ :=
          (followsPath_iff_forall_branchBool lᵣ _ (features r)).mp hlᵣ
            ⟨⟨⟨0, by omega⟩, Fin.elim0⟩, fun i => Fin.elim0 i⟩
        let anc1 : Ancestor lᵣ :=
          ⟨⟨⟨1, by omega⟩, fun i => lᵣ ⟨i.1, Nat.lt_trans i.2 (by omega)⟩⟩, fun _ => rfl⟩
        have hfl1 : branchBool (assign anc1.1).1 (features r) = lᵣ ⟨1, by omega⟩ :=
          (followsPath_iff_forall_branchBool lᵣ _ (features r)).mp hlᵣ anc1
        fin_cases r
        · have b0 : lᵣ ⟨0, by omega⟩ = false := by
            rw [← hfl0, branchBool_eq_false_iff]; simp [assign, s0, goesLeft_def, features]
          have b1 : lᵣ ⟨1, by omega⟩ = false := by
            rw [← hfl1, branchBool_eq_false_iff]; simp [assign, anc1, s1, goesLeft_def, features]
          dsimp only [label, leafTarget]; rw [b0, b1]; rfl
        · have b0 : lᵣ ⟨0, by omega⟩ = false := by
            rw [← hfl0, branchBool_eq_false_iff]; simp [assign, s0, goesLeft_def, features]
          have b1 : lᵣ ⟨1, by omega⟩ = true := by
            rw [← hfl1, branchBool_eq_true_iff]; simp [assign, anc1, s1, goesRight_def, features]
          dsimp only [label, leafTarget]; rw [b0, b1]; rfl
        · have b0 : lᵣ ⟨0, by omega⟩ = true := by
            rw [← hfl0, branchBool_eq_true_iff]; simp [assign, s0, goesRight_def, features]
          dsimp only [label, leafTarget]; rw [b0]; rfl
        · have b0 : lᵣ ⟨0, by omega⟩ = true := by
            rw [← hfl0, branchBool_eq_true_iff]; simp [assign, s0, goesRight_def, features]
          dsimp only [label, leafTarget]; rw [b0]; rfl
      simp [hlᵣ, hlab]
    · intro l _ hl
      have hnot : ¬ FollowsPath l (restrictAssignToPath assign l (leafTarget l)) (features r) :=
        fun h => hl (huniq l h)
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ lᵣ) hmem
  calc
    (∑ y : Fin 4,
        ∑ x : Leaf 2,
          if FollowsPath x (restrictAssignToPath assign x (leafTarget x)) (features y) ∧
            label y = (restrictAssignToPath assign x (leafTarget x)).target then (1 : ℝ) else 0) =
      ∑ _y : Fin 4, (1 : ℝ) :=
        Finset.sum_congr rfl fun r _ => hrow r
    _ = 4 := by norm_num

end ImpliedBeta

end Papers.arxiv_2308_11477
