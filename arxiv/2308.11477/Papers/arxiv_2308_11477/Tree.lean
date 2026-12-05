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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Complete Univariate Binary Decision Trees of Fixed Depth

Combinatorial structures for complete binary classification trees of fixed depth `k`, univariate
split checks `(f, μ) ∈ F × ℝ`, candidate split sets `S_j`, decision paths `DP_l` ending at leaf
`l`, row routing (`FollowsPath`), and unique root-to-leaf traversal (`evalTree`).

## Main declarations

- `Papers.arxiv_2308_11477.Leaf`, `Papers.arxiv_2308_11477.InternalNode`: leaf nodes (`N_{lf}`)
  and internal nodes (`N_{int}`) of a complete binary decision tree of depth `k`.
- `Papers.arxiv_2308_11477.IsAncestor`, `Papers.arxiv_2308_11477.Ancestor`,
  `Papers.arxiv_2308_11477.IsLeftAncestor`, `Papers.arxiv_2308_11477.IsRightAncestor`:
  root-to-leaf ancestor relations `p_{BT}(l)`, `LC(l)`, and `RC(l)`.
- `Papers.arxiv_2308_11477.SplitCheck`, `Papers.arxiv_2308_11477.goesLeft`,
  `Papers.arxiv_2308_11477.goesRight`, `Papers.arxiv_2308_11477.branchBool`: univariate feature
  threshold tests (`v^{f_a} ≤ μ_a` left, `v^{f_a} > μ_a` right).
- `Papers.arxiv_2308_11477.DecisionPath`, `Papers.arxiv_2308_11477.FollowsPath`: root-to-leaf
  paths `DP_l` with candidate split checks and leaf target class, and row path-following.
- `Papers.arxiv_2308_11477.evalTree`,
  `Papers.arxiv_2308_11477.existsUnique_leaf_followsPath`: unique leaf reached by any row under a
  tree-wide split assignment.

## Source correspondence

Formalizes the decision tree preliminaries of `DTreeCGNew.tex`
(`arXiv:2308.11477v1`, Section 2 `\label{sec:firatoverview}`, Tables 1–2
`\label{tab:integermpnotations}` and `\label{tab:suboldnotations}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11477

/-! ### 1. Complete Binary Decision Tree Nodes and Ancestors -/

/-- A leaf node `l ∈ N_{lf}` of a complete binary tree of depth `k`, represented by its sequence
of `k` left (`false`) / right (`true`) branch choices from the root. -/
abbrev Leaf (k : ℕ) : Type := Fin k → Bool

/-- An internal node `j ∈ N_{int}` of a complete binary tree of depth `k`, represented by its
depth `h < k` and the prefix `σ : Fin h → Bool` of branch choices from the root. -/
abbrev InternalNode (k : ℕ) : Type := Σ h : Fin k, (Fin h → Bool)

/-- The number of leaves `|N_{lf}|` in a complete binary tree of depth `k` is `2 ^ k`. -/
theorem card_leaf (k : ℕ) : Fintype.card (Leaf k) = 2 ^ k := by
  simp

/-- The number of internal nodes `|N_{int}|` in a complete binary tree of depth `k` is
`2 ^ k - 1`. -/
theorem card_internalNode (k : ℕ) : Fintype.card (InternalNode k) = 2 ^ k - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Internal node `j` lies on the root-to-leaf path `p_{BT}(l)` of leaf `l`. -/
def IsAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) : Prop :=
  ∀ i : Fin j.1, l ⟨i.1, Nat.lt_trans i.2 j.1.2⟩ = j.2 i

/-- Definitional equality for `IsAncestor`. -/
lemma isAncestor_def {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    IsAncestor j l ↔ ∀ i : Fin j.1, l ⟨i.1, Nat.lt_trans i.2 j.1.2⟩ = j.2 i :=
  Iff.rfl

instance instDecidableIsAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    Decidable (IsAncestor j l) :=
  inferInstanceAs (Decidable (∀ i : Fin j.1, l ⟨i.1, Nat.lt_trans i.2 j.1.2⟩ = j.2 i))

/-- The subtype `{j : InternalNode k // IsAncestor j l}` of internal nodes in `p_{BT}(l)`. -/
abbrev Ancestor {k : ℕ} (l : Leaf k) : Type := {j : InternalNode k // IsAncestor j l}

/-- Internal node `j` is in `LC(l)`: an ancestor of `l` whose left child lies on `p_{BT}(l)`. -/
def IsLeftAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) : Prop :=
  IsAncestor j l ∧ l j.1 = false

/-- Definitional equality for `IsLeftAncestor`. -/
lemma isLeftAncestor_def {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    IsLeftAncestor j l ↔ IsAncestor j l ∧ l j.1 = false :=
  Iff.rfl

instance instDecidableIsLeftAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    Decidable (IsLeftAncestor j l) :=
  inferInstanceAs (Decidable (IsAncestor j l ∧ l j.1 = false))

/-- Internal node `j` is in `RC(l)`: an ancestor of `l` whose right child lies on `p_{BT}(l)`. -/
def IsRightAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) : Prop :=
  IsAncestor j l ∧ l j.1 = true

/-- Definitional equality for `IsRightAncestor`. -/
lemma isRightAncestor_def {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    IsRightAncestor j l ↔ IsAncestor j l ∧ l j.1 = true :=
  Iff.rfl

instance instDecidableIsRightAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    Decidable (IsRightAncestor j l) :=
  inferInstanceAs (Decidable (IsAncestor j l ∧ l j.1 = true))

/-- Every ancestor of `l` is either a left ancestor (`LC(l)`) or a right ancestor (`RC(l)`). -/
lemma isLeftAncestor_or_isRightAncestor {k : ℕ} {j : InternalNode k} {l : Leaf k}
    (hj : IsAncestor j l) : IsLeftAncestor j l ∨ IsRightAncestor j l := by
  cases h : l j.1
  · exact Or.inl ⟨hj, h⟩
  · exact Or.inr ⟨hj, h⟩

/-- No internal node is simultaneously in `LC(l)` and `RC(l)`. -/
lemma not_isLeftAncestor_and_isRightAncestor {k : ℕ} (j : InternalNode k) (l : Leaf k) :
    ¬ (IsLeftAncestor j l ∧ IsRightAncestor j l) := by
  rintro ⟨⟨_, hL⟩, ⟨_, hR⟩⟩
  rw [hL] at hR
  cases hR

/-- Bijection between the internal ancestors `p_{BT}(l) ∩ N_{int}` of a leaf `l` and the depth
levels `Fin k`. -/
def ancestorEquivFin {k : ℕ} (l : Leaf k) : Ancestor l ≃ Fin k where
  toFun j := j.1.1
  invFun h := ⟨⟨h, fun i => l ⟨i.1, Nat.lt_trans i.2 h.2⟩⟩, fun _ => rfl⟩
  left_inv := by
    rintro ⟨⟨h, σ⟩, hj⟩
    ext
    · rfl
    · simp only [heq_eq_eq]
      funext i
      exact hj i
  right_inv _ := rfl

@[simp, grind =]
lemma ancestorEquivFin_apply {k : ℕ} (l : Leaf k) (j : Ancestor l) :
    ancestorEquivFin l j = j.1.1 :=
  rfl

@[simp, grind =]
lemma ancestorEquivFin_symm_apply {k : ℕ} (l : Leaf k) (h : Fin k) :
    ((ancestorEquivFin l).symm h).1 = ⟨h, fun i => l ⟨i.1, Nat.lt_trans i.2 h.2⟩⟩ :=
  rfl

/-- Every leaf `l` has `k` internal ancestors. -/
theorem card_ancestor {k : ℕ} (l : Leaf k) : Fintype.card (Ancestor l) = k := by
  rw [Fintype.card_congr (ancestorEquivFin l), Fintype.card_fin]

/-- Every internal node `j ∈ N_{int}` lies on the path `p_{BT}(l)` to at least one leaf `l`. -/
theorem exists_isAncestor {k : ℕ} (j : InternalNode k) : ∃ l : Leaf k, IsAncestor j l := by
  classical
  refine ⟨fun h => if hh : h.1 < j.1.1 then j.2 ⟨h.1, hh⟩ else false, fun i => ?_⟩
  simp [i.2]

/-! ### 2. Univariate Split Checks and Decision Paths -/

/-- A univariate split check `a = (f_a, μ_a)` consisting of a feature `f_a` and threshold `μ_a`. -/
@[ext]
structure SplitCheck (F : Type*) where
  /-- The feature tested at this split check. -/
  feature : F
  /-- The numerical threshold `μ_a ∈ ℝ`. -/
  threshold : ℝ

noncomputable instance instDecidableEqSplitCheck {F : Type*} [DecidableEq F] :
    DecidableEq (SplitCheck F) :=
  fun a b =>
    if h1 : a.feature = b.feature then
      if h2 : a.threshold = b.threshold then
        isTrue (SplitCheck.ext h1 h2)
      else
        isFalse (fun h => h2 (congrArg SplitCheck.threshold h))
    else
      isFalse (fun h => h1 (congrArg SplitCheck.feature h))

/-- A feature vector `v : F → ℝ` takes the left branch on split check `a` iff `v^{f_a} ≤ μ_a`. -/
def goesLeft {F : Type*} (a : SplitCheck F) (v : F → ℝ) : Prop :=
  v a.feature ≤ a.threshold

/-- Definitional equality for `goesLeft`. -/
lemma goesLeft_def {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    goesLeft a v ↔ v a.feature ≤ a.threshold :=
  Iff.rfl

noncomputable instance instDecidableGoesLeft {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    Decidable (goesLeft a v) :=
  Classical.propDecidable _

/-- A feature vector `v : F → ℝ` takes the right branch on split check `a` iff `v^{f_a} > μ_a`. -/
def goesRight {F : Type*} (a : SplitCheck F) (v : F → ℝ) : Prop :=
  a.threshold < v a.feature

/-- Definitional equality for `goesRight`. -/
lemma goesRight_def {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    goesRight a v ↔ a.threshold < v a.feature :=
  Iff.rfl

noncomputable instance instDecidableGoesRight {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    Decidable (goesRight a v) :=
  Classical.propDecidable _

@[simp, grind =]
lemma not_goesLeft_iff_goesRight {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    ¬ goesLeft a v ↔ goesRight a v :=
  not_le

@[simp, grind =]
lemma not_goesRight_iff_goesLeft {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    ¬ goesRight a v ↔ goesLeft a v :=
  not_lt

/-- Boolean branch outcome of split check `a` on feature vector `v` (`false` = left, `true` =
right). -/
noncomputable def branchBool {F : Type*} (a : SplitCheck F) (v : F → ℝ) : Bool :=
  @decide (goesRight a v) (Classical.propDecidable _)

/-- Definitional equality for `branchBool`. -/
lemma branchBool_def {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    branchBool a v = @decide (goesRight a v) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
lemma branchBool_eq_true_iff {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    branchBool a v = true ↔ goesRight a v := by
  classical
  rw [branchBool_def, decide_eq_true_iff]

@[simp, grind =]
lemma branchBool_eq_false_iff {F : Type*} (a : SplitCheck F) (v : F → ℝ) :
    branchBool a v = false ↔ goesLeft a v := by
  classical
  rw [branchBool_def, decide_eq_false_iff_not, not_goesRight_iff_goesLeft]

/-- Family of candidate split check sets `S_j` indexed by internal nodes `j ∈ N_{int}`. -/
abbrev CandidateSplits (k : ℕ) (F : Type*) : Type _ :=
  InternalNode k → Finset (SplitCheck F)

/-- A decision path `p ∈ DP_l` ending at leaf `l`, assigning a candidate split check
`s_p(j) ∈ S_j` to every internal ancestor `j ∈ p_{BT}(l) ∩ N_{int}` and a target class `t ∈ T`
to leaf `l`. -/
@[ext]
structure DecisionPath {k : ℕ} {F : Type*} (S : CandidateSplits k F) (T : Type*) (l : Leaf k) where
  /-- Split check `s_p(j) ∈ S_j` assigned at each internal ancestor `j` of leaf `l`. -/
  splitAt : ∀ j : Ancestor l, {a : SplitCheck F // a ∈ S j.1}
  /-- Target class assigned to leaf `l`. -/
  target : T

noncomputable instance instDecidableEqDecisionPath {k : ℕ} {F T : Type*} {S : CandidateSplits k F}
    {l : Leaf k} [DecidableEq F] [DecidableEq T] : DecidableEq (DecisionPath S T l) :=
  fun p q =>
    if h1 : p.splitAt = q.splitAt then
      if h2 : p.target = q.target then
        isTrue (DecisionPath.ext h1 h2)
      else
        isFalse (fun h => h2 (congrArg DecisionPath.target h))
    else
      isFalse (fun h => h1 (congrArg DecisionPath.splitAt h))

/-- Equivalence between `DecisionPath S T l` and `(∀ j : Ancestor l, {a // a ∈ S j.1}) × T`. -/
def decisionPathEquivProd {k : ℕ} {F T : Type*} (S : CandidateSplits k F) (l : Leaf k) :
    DecisionPath S T l ≃ (∀ j : Ancestor l, {a : SplitCheck F // a ∈ S j.1}) × T where
  toFun p := (p.splitAt, p.target)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDecisionPath {k : ℕ} {F T : Type*} {S : CandidateSplits k F}
    {l : Leaf k} [Fintype T] : Fintype (DecisionPath S T l) :=
  Fintype.ofEquiv _ (decisionPathEquivProd S l).symm

/-- A feature vector `v` follows decision path `p ∈ DP_l` (`r ∈ R^l(p)`) iff `v` takes the left
branch at every `j ∈ LC(l)` and the right branch at every `j ∈ RC(l)`. -/
def FollowsPath {k : ℕ} {F T : Type*} {S : CandidateSplits k F} (l : Leaf k)
    (p : DecisionPath S T l) (v : F → ℝ) : Prop :=
  (∀ j : Ancestor l, IsLeftAncestor j.1 l → goesLeft (p.splitAt j).1 v) ∧
    (∀ j : Ancestor l, IsRightAncestor j.1 l → goesRight (p.splitAt j).1 v)

/-- Definitional equality for `FollowsPath`. -/
lemma followsPath_def {k : ℕ} {F T : Type*} {S : CandidateSplits k F} (l : Leaf k)
    (p : DecisionPath S T l) (v : F → ℝ) :
    FollowsPath l p v ↔
      (∀ j : Ancestor l, IsLeftAncestor j.1 l → goesLeft (p.splitAt j).1 v) ∧
        (∀ j : Ancestor l, IsRightAncestor j.1 l → goesRight (p.splitAt j).1 v) :=
  Iff.rfl

noncomputable instance instDecidableFollowsPath {k : ℕ} {F T : Type*}
    {S : CandidateSplits k F} (l : Leaf k) (p : DecisionPath S T l) (v : F → ℝ) :
    Decidable (FollowsPath l p v) :=
  Classical.propDecidable _

/-- Characterization of `FollowsPath l p v` via branch booleans at every ancestor of `l`. -/
theorem followsPath_iff_forall_branchBool {k : ℕ} {F T : Type*} {S : CandidateSplits k F}
    (l : Leaf k) (p : DecisionPath S T l) (v : F → ℝ) :
    FollowsPath l p v ↔ ∀ j : Ancestor l, branchBool (p.splitAt j).1 v = l j.1.1 := by
  constructor
  · rintro ⟨hL, hR⟩ j
    cases hj : l j.1.1
    · rw [branchBool_eq_false_iff]
      exact hL j ⟨j.2, hj⟩
    · rw [branchBool_eq_true_iff]
      exact hR j ⟨j.2, hj⟩
  · intro hall
    refine ⟨fun j hL => ?_, fun j hR => ?_⟩
    · have hb := hall j
      rw [hL.2, branchBool_eq_false_iff] at hb
      exact hb
    · have hb := hall j
      rw [hR.2, branchBool_eq_true_iff] at hb
      exact hb

/-! ### 3. Root-to-Leaf Tree Traversal and Unique Leaf Reachability -/

/-- Recursive prefix builder of length `m ≤ k` following split assignment `assign` on row `v`. -/
noncomputable def evalPrefix {k : ℕ} {F : Type*} (assign : InternalNode k → SplitCheck F)
    (v : F → ℝ) : (m : ℕ) → m ≤ k → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := evalPrefix assign v m (Nat.le_of_succ_le hm)
    let node : InternalNode k := ⟨⟨m, hm⟩, prev⟩
    let dir := branchBool (assign node) v
    Fin.snoc prev dir

lemma evalPrefix_castSucc {k : ℕ} {F : Type*} (assign : InternalNode k → SplitCheck F)
    (v : F → ℝ) (m : ℕ) (hm : m + 1 ≤ k) (i : Fin m) :
    evalPrefix assign v (m + 1) hm i.castSucc =
      evalPrefix assign v m (Nat.le_of_succ_le hm) i := by
  simp [evalPrefix, Fin.snoc_castSucc]

lemma evalPrefix_last {k : ℕ} {F : Type*} (assign : InternalNode k → SplitCheck F)
    (v : F → ℝ) (m : ℕ) (hm : m + 1 ≤ k) :
    evalPrefix assign v (m + 1) hm (Fin.last m) =
      branchBool (assign ⟨⟨m, hm⟩, evalPrefix assign v m (Nat.le_of_succ_le hm)⟩) v := by
  simp [evalPrefix, Fin.snoc_last]

lemma evalPrefix_agree {k : ℕ} {F : Type*} (assign : InternalNode k → SplitCheck F)
    (v : F → ℝ) : ∀ (n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) (hnm : n ≤ m) (i : Fin n),
    evalPrefix assign v m hm ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = evalPrefix assign v n hn i
  | n, 0, hn, _, hnm, i => by
    have : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst this
    exact Fin.elim0 i
  | n, m + 1, hn, hm, hnm, i => by
    by_cases hlt : n ≤ m
    · have hidx : (⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ : Fin (m + 1)) =
          (⟨i.1, Nat.lt_of_lt_of_le i.2 hlt⟩ : Fin m).castSucc := rfl
      rw [hidx, evalPrefix_castSucc]
      exact evalPrefix_agree assign v n m hn (Nat.le_of_succ_le hm) hlt i
    · have heq : n = m + 1 := by omega
      subst heq
      rfl

/-- The unique leaf `l ∈ N_{lf}` reached by feature vector `v` when each internal node `j` is
assigned split check `assign j`. -/
noncomputable def evalTree {k : ℕ} {F : Type*} (assign : InternalNode k → SplitCheck F)
    (v : F → ℝ) : Leaf k :=
  evalPrefix assign v k (le_refl k)

/-- At every ancestor `j` of `evalTree assign v`, `v` takes the branch specified by `evalTree`. -/
theorem branchBool_evalTree {k : ℕ} {F : Type*} (assign : InternalNode k → SplitCheck F)
    (v : F → ℝ) (j : Ancestor (evalTree assign v)) :
    branchBool (assign j.1) v = evalTree assign v j.1.1 := by
  rcases j with ⟨⟨h, σ⟩, hj⟩
  have hσ : σ = evalPrefix assign v h.1 (Nat.le_of_lt h.2) := by
    funext i
    have hi := hj i
    dsimp only at hi
    rw [← hi]
    exact evalPrefix_agree assign v h.1 k (Nat.le_of_lt h.2) (le_refl k)
      (Nat.le_of_lt h.2) i
  subst hσ
  have hlast := evalPrefix_last assign v h.1 h.2
  have htop := evalPrefix_agree assign v (h.1 + 1) k h.2 (le_refl k) h.2 (Fin.last h.1)
  have hfin : (⟨(Fin.last h.1).1, Nat.lt_of_lt_of_le (Fin.last h.1).2 h.2⟩ : Fin k) = h := by
    ext
    rfl
  rw [hfin] at htop
  exact hlast.symm.trans htop.symm

/-- Any leaf `l` whose ancestor branch choices match `assign` on `v` equals `evalTree assign v`. -/
theorem eq_evalTree_of_forall_ancestor {k : ℕ} {F : Type*}
    (assign : InternalNode k → SplitCheck F) (v : F → ℝ) (l : Leaf k)
    (hl : ∀ j : Ancestor l, branchBool (assign j.1) v = l j.1.1) :
    l = evalTree assign v := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ k) (i : Fin m),
      l ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ = evalPrefix assign v m hm i := by
    intro m
    induction m with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      intro hm i
      refine Fin.lastCases ?_ ?_ i
      · rw [evalPrefix_last]
        have hprev : (fun r : Fin m => l ⟨r.1, Nat.lt_trans r.2 hm⟩) =
            evalPrefix assign v m (Nat.le_of_succ_le hm) := by
          funext r
          exact ih (Nat.le_of_succ_le hm) r
        let anc : Ancestor l := ⟨⟨⟨m, hm⟩, fun r => l ⟨r.1, Nat.lt_trans r.2 hm⟩⟩, fun _ => rfl⟩
        have hanc := hl anc
        simp only [anc] at hanc
        rw [← hprev]
        exact hanc.symm
      · intro r
        rw [evalPrefix_castSucc]
        exact ih (Nat.le_of_succ_le hm) r
  funext h
  exact hpref k (le_refl k) h

/-- Restrict a global candidate split check assignment to the ancestors of leaf `l` with target
`t`, yielding a decision path `p ∈ DP_l`. -/
def restrictAssignToPath {k : ℕ} {F T : Type*} {S : CandidateSplits k F}
    (assign : ∀ j : InternalNode k, {a : SplitCheck F // a ∈ S j}) (l : Leaf k) (t : T) :
    DecisionPath S T l where
  splitAt j := assign j.1
  target := t

/-- Definitional equality for `restrictAssignToPath`. -/
lemma restrictAssignToPath_def {k : ℕ} {F T : Type*} {S : CandidateSplits k F}
    (assign : ∀ j : InternalNode k, {a : SplitCheck F // a ∈ S j}) (l : Leaf k) (t : T) :
    restrictAssignToPath assign l t = { splitAt := fun j => assign j.1, target := t } :=
  rfl

/-- Under any global candidate split assignment `assign` and leaf target assignment `leafTarget`,
every feature vector `v` follows the induced path at a unique leaf `l = evalTree ... v`. -/
theorem existsUnique_leaf_followsPath {k : ℕ} {F T : Type*} {S : CandidateSplits k F}
    (assign : ∀ j : InternalNode k, {a : SplitCheck F // a ∈ S j})
    (leafTarget : Leaf k → T) (v : F → ℝ) :
    ∃! l : Leaf k, FollowsPath l (restrictAssignToPath assign l (leafTarget l)) v := by
  let rawAssign : InternalNode k → SplitCheck F := fun j => (assign j).1
  refine ⟨evalTree rawAssign v, ?_, ?_⟩
  · dsimp only
    rw [followsPath_iff_forall_branchBool]
    intro j
    exact branchBool_evalTree rawAssign v j
  · intro l hl
    rw [followsPath_iff_forall_branchBool] at hl
    exact eq_evalTree_of_forall_ancestor rawAssign v l hl

end Papers.arxiv_2308_11477
