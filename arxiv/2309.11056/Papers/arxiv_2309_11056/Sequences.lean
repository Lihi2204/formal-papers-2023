module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runming Li, Harrison Grodin, Robert Harper,
   "A Verified Cost Analysis of Joinable Red-Black Trees", arXiv:2309.11056,
   https://arxiv.org/abs/2309.11056. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11056.CostAnalysis

/-!
# Case Study: Algorithms on Sequences and Concrete Witnesses (`arXiv:2309.11056`, §4)

This module formalizes §4 of Runming Li, Harrison Grodin, and Robert Harper,
*A Verified Cost Analysis of Joinable Red-Black Trees* (`arXiv:2309.11056`):

- Generic sequence algorithms written against `OrderedSeq`:
  - `seqSum` (`alg:sum`, §4.1),
  - `seqMap` and `seqReverse` (`code:seq-examples`, §1),
  - `seqSplit`, `seqInsert`, and `seqUnion` (`fig:seq-more-examples`, §4.2).
- **Theorem 4.1 (`sum/bounded`)** (`arXiv:2309.11056`, §4.1):
  `rbtSum_isBounded` and `rbtSum_isBounded_real` — for every red-black tree `t : RBT ℕ`,
  `Sum(t)` incurs at most `|t|` work (in fact exact `|t|` work) and at most
  `1 + 2 * ⌈log₂(1 + |t|)⌉` span, and returns `t.elements.sum` (`rbtSum_ret_eq`).
- Concrete non-vacuity and figure-reproduction witnesses (`fig:rbt-example`,
  `fig:rbts-smaller-join`, `fig:join-equal`, `fig:join-violation`, multi-step `JoinRight` and
  `JoinLeft`, and `rbtSum`).
-/

public section

namespace Papers.arxiv_2309_11056

open Cslib.Algorithms.Lean

/-! ### Generic sequence algorithms (`code:seq-examples`, `alg:sum`, `fig:seq-more-examples`) -/

/-- Parallel sequence sum (`alg:sum` in `arXiv:2309.11056`, §4.1), implemented generically
against any ordered sequence implementation `S : OrderedSeq ℕ`. -/
@[expose]
def seqSum (S : OrderedSeq.{0, 0} ℕ) (s : S.Carrier) : CostM ℕ :=
  S.recSeq (pure 0)
    (fun _ r₁ a _ r₂ ↦ do
      step 1
      let (x₁, x₂) ← parComp r₁ r₂
      pure (x₁ + a + x₂))
    s

/-- Generic sequence map (`code:seq-examples` in `arXiv:2309.11056`, §1), lifted to the
cost-aware sequence signature `OrderedSeq`. -/
@[expose]
def seqMap.{u} {α β : Type u} (S₁ : OrderedSeq.{u, u} α) (S₂ : OrderedSeq.{u, u} β)
    (f : α → β) (s : S₁.Carrier) : CostM S₂.Carrier :=
  S₁.recSeq (pure S₂.empty)
    (fun _ r₁ a _ r₂ ↦ do
      let (s₁, s₂) ← parComp r₁ r₂
      S₂.join s₁ (f a) s₂)
    s

/-- Generic sequence reversal (`code:seq-examples` in `arXiv:2309.11056`, §1), lifted to the
cost-aware sequence signature `OrderedSeq`. -/
@[expose]
def seqReverse.{u} {α : Type u} (S : OrderedSeq.{u, u} α) (s : S.Carrier) : CostM S.Carrier :=
  S.recSeq (pure S.empty)
    (fun _ r₁ a _ r₂ ↦ do
      let (s₁, s₂) ← parComp r₁ r₂
      S.join s₂ a s₁)
    s

/-- Generic finite-set `Split` on sorted sequences (`fig:seq-more-examples` in
`arXiv:2309.11056`, §4.2). -/
@[expose]
def seqSplit.{u} {α : Type u} [LinearOrder α] (S : OrderedSeq.{u, u} α)
    (s : S.Carrier) (a : α) : CostM (S.Carrier × Option α × S.Carrier) :=
  S.recSeq (pure (S.empty, none, S.empty))
    (fun s₁ r₁ a' s₂ r₂ ↦
      match compare a a' with
      | .eq => pure (s₁, some a, s₂)
      | .lt => do
          let (s₁₁, a?, s₁₂) ← r₁
          let s' ← S.join s₁₂ a' s₂
          pure (s₁₁, a?, s')
      | .gt => do
          let (s₂₁, a?, s₂₂) ← r₂
          let s' ← S.join s₁ a' s₂₁
          pure (s', a?, s₂₂))
    s

/-- Generic finite-set `Insert` on sorted sequences (`fig:seq-more-examples` in
`arXiv:2309.11056`, §4.2). -/
@[expose]
def seqInsert.{u} {α : Type u} [LinearOrder α] (S : OrderedSeq.{u, u} α)
    (s : S.Carrier) (a : α) : CostM S.Carrier := do
  let (s₁, _, s₂) ← seqSplit S s a
  S.join s₁ a s₂

/-- Generic parallel finite-set `Union` on sorted sequences (`fig:seq-more-examples` in
`arXiv:2309.11056`, §4.2). -/
@[expose]
def seqUnion.{u} {α : Type u} [LinearOrder α] (S : OrderedSeq.{u, u} α)
    (s₁ : S.Carrier) (s₂ : S.Carrier) : CostM S.Carrier :=
  S.recSeq (fun s ↦ pure s)
    (fun _ f₁ a _ f₂ ↦ fun s ↦ do
      let (s₂₁, _, s₂₂) ← seqSplit S s a
      let (u₁, u₂) ← parComp (f₁ s₂₁) (f₂ s₂₂)
      S.join u₁ a u₂)
    s₁ s₂

/-! ### Specialization of `Sum` to red-black trees and Theorem 4.1 (`sum/bounded`) -/

/-- `Sum` specialized to joinable red-black trees (`arXiv:2309.11056`, §4.1). -/
@[expose]
def rbtSum (t : RBT ℕ) : CostM ℕ :=
  seqSum (rbtOrderedSeq ℕ) t

/-- Equation lemma for `rbtSum` on a leaf tree. -/
theorem rbtSum_leaf :
    rbtSum ⟨.black, 0, [], .leaf⟩ = pure 0 :=
  rfl

/-- Equation lemma for `rbtSum` on a red internal node. -/
theorem rbtSum_red {n : ℕ} {l₁ l₂ : List ℕ} (t₁ : IRBT ℕ .black n l₁) (a : ℕ)
    (t₂ : IRBT ℕ .black n l₂) :
    rbtSum ⟨.red, n, l₁ ++ a :: l₂, .red t₁ a t₂⟩ =
      (do
        step 1
        let (x₁, x₂) ← parComp (rbtSum ⟨.black, n, l₁, t₁⟩) (rbtSum ⟨.black, n, l₂, t₂⟩)
        pure (x₁ + a + x₂)) :=
  rfl

/-- Equation lemma for `rbtSum` on a black internal node. -/
theorem rbtSum_black {y₁ y₂ : Color} {n : ℕ} {l₁ l₂ : List ℕ}
    (t₁ : IRBT ℕ y₁ n l₁) (a : ℕ) (t₂ : IRBT ℕ y₂ n l₂) :
    rbtSum ⟨.black, n + 1, l₁ ++ a :: l₂, .black t₁ a t₂⟩ =
      (do
        step 1
        let (x₁, x₂) ← parComp (rbtSum ⟨y₁, n, l₁, t₁⟩) (rbtSum ⟨y₂, n, l₂, t₂⟩)
        pure (x₁ + a + x₂)) :=
  rfl

/-- Helper: inductive evaluation of `rbtSum` directly on an `IRBT ℕ`. -/
private theorem rbtSum_irbt_spec :
    ∀ {y : Color} {n : ℕ} {l : List ℕ} (t : IRBT ℕ y n l),
      (rbtSum ⟨y, n, l, t⟩).ret = l.sum ∧
      (rbtSum ⟨y, n, l, t⟩).time.work = t.size ∧
      (rbtSum ⟨y, n, l, t⟩).time.span = t.height
  | _, _, _, .leaf => by
    rw [rbtSum_leaf]
    simp
  | _, n, _, .red (l₁ := l₁) (l₂ := l₂) t₁ a t₂ => by
    have ih₁ := rbtSum_irbt_spec t₁
    have ih₂ := rbtSum_irbt_spec t₂
    rw [rbtSum_red]
    refine ⟨?_, ?_, ?_⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ret_parComp, ih₁.1, ih₂.1,
        List.sum_append, List.sum_cons]
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure, time_step, time_parComp, WorkSpan.add_work,
        WorkSpan.stepCost_work, WorkSpan.par_work, WorkSpan.zero_work, ih₁.2.1, ih₂.2.1,
        IRBT.size_red]
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure, time_step, time_parComp, WorkSpan.add_span,
        WorkSpan.stepCost_span, WorkSpan.par_span, WorkSpan.zero_span, ih₁.2.2, ih₂.2.2,
        IRBT.height_red]
      omega
  | _, n + 1, _, .black (y₁ := y₁) (y₂ := y₂) (l₁ := l₁) (l₂ := l₂) t₁ a t₂ => by
    have ih₁ := rbtSum_irbt_spec t₁
    have ih₂ := rbtSum_irbt_spec t₂
    rw [rbtSum_black]
    refine ⟨?_, ?_, ?_⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ret_parComp, ih₁.1, ih₂.1,
        List.sum_append, List.sum_cons]
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure, time_step, time_parComp, WorkSpan.add_work,
        WorkSpan.stepCost_work, WorkSpan.par_work, WorkSpan.zero_work, ih₁.2.1, ih₂.2.1,
        IRBT.size_black]
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure, time_step, time_parComp, WorkSpan.add_span,
        WorkSpan.stepCost_span, WorkSpan.par_span, WorkSpan.zero_span, ih₁.2.2, ih₂.2.2,
        IRBT.height_black]
      omega

/-- Functional correctness of `rbtSum`: `Sum(t)` computes the sum of `t.elements`. -/
theorem rbtSum_ret_eq (t : RBT ℕ) : (rbtSum t).ret = t.elements.sum :=
  (rbtSum_irbt_spec t.tree).1

/-- Exact sequential work of `rbtSum`: `Sum(t)` performs exactly `t.size` recursive steps. -/
theorem rbtSum_work_eq (t : RBT ℕ) : (rbtSum t).time.work = t.size :=
  (rbtSum_irbt_spec t.tree).2.1

/-- Strengthened parallel span bound for `rbtSum` in terms of black height
(`arXiv:2309.11056`, proof of `sum/bounded`): at most `2 * t.bheight` if `t` is black, and at
most `1 + 2 * t.bheight` in general. -/
theorem rbtSum_span_le_bheight (t : RBT ℕ) :
    (rbtSum t).time.span ≤ match t.color with
      | .black => 2 * t.bheight
      | .red => 1 + 2 * t.bheight := by
  rcases t with ⟨y, n, l, t⟩
  have hspan : (rbtSum ⟨y, n, l, t⟩).time.span = t.height := (rbtSum_irbt_spec t).2.2
  have hht := IRBT.height_le_bheight_color t
  cases y <;> dsimp only at hht ⊢ <;> omega

/-- **Theorem 4.1 (`sum/bounded`)** (`arXiv:2309.11056`, §4.1):
for every red-black tree `t : RBT ℕ`, the cost of `Sum(t)` is bounded by
- `t.size` sequential work, and
- `1 + 2 * Nat.clog 2 (1 + t.size)` parallel span. -/
theorem rbtSum_isBounded (t : RBT ℕ) :
    IsBounded (rbtSum t) ⟨t.size, 1 + 2 * Nat.clog 2 (1 + t.size)⟩ := by
  rw [isBounded_iff]
  refine ⟨le_of_eq (rbtSum_work_eq t), ?_⟩
  have hspan := rbtSum_span_le_bheight t
  have hbh := nodes_upper_bound t
  dsimp only
  cases hcol : t.color <;> rw [hcol] at hspan <;> dsimp only at hspan <;> omega

/-- Real-logarithm form of **Theorem 4.1 (`sum/bounded`)**:
for every red-black tree `t : RBT ℕ`, `Sum(t)` incurs at most `t.size` sequential work and at
most `1 + 2 * ⌈Real.logb 2 (1 + t.size)⌉₊` parallel span. -/
theorem rbtSum_isBounded_real (t : RBT ℕ) :
    IsBounded (rbtSum t) ⟨t.size, 1 + 2 * ⌈Real.logb 2 (1 + (t.size : ℝ))⌉₊⟩ := by
  rw [← natClog_two_eq_natCeil_logb]
  exact rbtSum_isBounded t

/-! ### Concrete paper figures and non-vacuity witnesses -/

/-- Sample red-black tree from `fig:rbt-example` (`arXiv:2309.11056`, §1.1):
red root `2`, black height `1`, in-order traversal `[0, 1, 2, 3, 4, 5]`. -/
@[expose]
def figRbtExample : RBT ℕ :=
  ⟨.red, 1, [0, 1, 2, 3, 4, 5],
    .red
      (.black (.red .leaf 0 .leaf) 1 .leaf)
      2
      (.black (.red .leaf 3 .leaf) 4 (.red .leaf 5 .leaf))⟩

/-- First input tree `t₁` of `fig:rbts-smaller-join` (`arXiv:2309.11056`, §1.1):
black root `1`, black height `2`, traversal `[0, 1, 2, 3, 4]`. -/
@[expose]
def figSmallerJoinLeft : RBT ℕ :=
  ⟨.black, 2, [0, 1, 2, 3, 4],
    .black
      (.black .leaf 0 .leaf)
      1
      (.red (.black .leaf 2 .leaf) 3 (.black .leaf 4 .leaf))⟩

/-- Second input tree `t₂` of `fig:rbts-smaller-join` (`arXiv:2309.11056`, §1.1):
black root `6`, black height `1`, traversal `[6, 7]`. -/
@[expose]
def figSmallerJoinRight : RBT ℕ :=
  ⟨.black, 1, [6, 7],
    .black .leaf 6 (.red .leaf 7 .leaf)⟩

/-- Verification of `fig:rbts-smaller-join` (`arXiv:2309.11056`, §1.1): joining
`figSmallerJoinLeft` (`bheight = 2`) with key `5` and `figSmallerJoinRight` (`bheight = 1`)
produces a red-rooted tree of black height `2` with traversal `[0, 1, 2, 3, 4, 5, 6, 7]`. -/
theorem witness_figSmallerJoin :
    (join figSmallerJoinLeft 5 figSmallerJoinRight).ret.color = .red ∧
    (join figSmallerJoinLeft 5 figSmallerJoinRight).ret.bheight = 2 ∧
    (join figSmallerJoinLeft 5 figSmallerJoinRight).ret.elements = [0, 1, 2, 3, 4, 5, 6, 7] ∧
    (join figSmallerJoinLeft 5 figSmallerJoinRight).time = 0 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Right input tree `t₂` of `fig:join-equal` (`arXiv:2309.11056`, §2.1):
black root `8`, black height `1`, traversal `[7, 8, 9]`. -/
@[expose]
def figJoinEqualRight : RBT ℕ :=
  ⟨.black, 1, [7, 8, 9],
    .black (.red .leaf 7 .leaf) 8 (.red .leaf 9 .leaf)⟩

/-- Verification of `fig:join-equal` (`arXiv:2309.11056`, §2.1): joining two black-height-`1`
trees (`figRbtExample` and `figJoinEqualRight`) with key `6` creates a black-rooted tree of
black height `2` with traversal `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]` and zero recursive cost. -/
theorem witness_figJoinEqual :
    (join figRbtExample 6 figJoinEqualRight).ret.color = .black ∧
    (join figRbtExample 6 figJoinEqualRight).ret.bheight = 2 ∧
    (join figRbtExample 6 figJoinEqualRight).ret.elements = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    (join figRbtExample 6 figJoinEqualRight).time = 0 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Single red node `7` (`bheight = 0`), right input tree of `fig:join-violation`. -/
@[expose]
def figJoinViolationRight : RBT ℕ :=
  ⟨.red, 0, [7], .red .leaf 7 .leaf⟩

/-- Verification of `fig:join-violation` (`arXiv:2309.11056`, §2.1): joining the red-rooted
tree `figRbtExample` (`bheight = 1`) with key `6` and `figJoinViolationRight` (`bheight = 0`)
triggers Case I + Case II of `JoinRight` (cost `1`), producing a right red-red violation that
`Join` recolors to a black root of black height `2` with traversal `[0, 1, 2, 3, 4, 5, 6, 7]`. -/
theorem witness_figJoinViolation :
    (join figRbtExample 6 figJoinViolationRight).ret.color = .black ∧
    (join figRbtExample 6 figJoinViolationRight).ret.bheight = 2 ∧
    (join figRbtExample 6 figJoinViolationRight).ret.elements = [0, 1, 2, 3, 4, 5, 6, 7] ∧
    (join figRbtExample 6 figJoinViolationRight).time = WorkSpan.stepCost 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Non-degenerate witness exercising `JoinRight` with black-height gap `2` (Cases I/V/VI) and
`JoinLeft` symmetrically, together with `rbtSum` on `figRbtExample`. -/
theorem witness_join_and_sum_nondegenerate :
    (join figSmallerJoinLeft 5 RBT.empty).ret.elements = [0, 1, 2, 3, 4, 5] ∧
    (join figSmallerJoinLeft 5 RBT.empty).time = WorkSpan.stepCost 2 ∧
    (join RBT.empty 10 figSmallerJoinLeft).ret.elements = [10, 0, 1, 2, 3, 4] ∧
    (join RBT.empty 10 figSmallerJoinLeft).time = WorkSpan.stepCost 1 ∧
    (rbtSum figRbtExample).ret = 15 ∧
    (rbtSum figRbtExample).time = ⟨6, 3⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2309_11056
