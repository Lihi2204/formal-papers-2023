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

public import Papers.arxiv_2309_11056.CostModel
public import Papers.arxiv_2309_11056.Defs

/-!
# Joinable Red-Black Tree Algorithms and Intrinsic Correctness (`arXiv:2309.11056`, §2)

This module formalizes the `JoinRight` (`alg:join-right`), symmetric `JoinLeft`, and `Join`
(`alg:join`) algorithms on intrinsically-correct red-black trees from Runming Li, Harrison Grodin,
and Robert Harper, *A Verified Cost Analysis of Joinable Red-Black Trees*
(`arXiv:2309.11056`, §2), together with their correctness and black-height theorems:

- **Lemma 2.1** (`lem:join`): `join_valid` — `Join(t₁, a, t₂)` returns a valid red-black tree
  preserving the in-order traversal `l₁ ++ [a] ++ l₂`.
- **Lemma 2.2** (`lem:left-black-red`, `lem:left-black`, `lem:left-red`):
  `joinRight_black_isValid` and `joinRight_red_arrbt` (plus symmetric `joinLeft` results).
- **Theorem 2.3** (`thm:bheight-bound`): `join_bheight_bound` — the black height of
  `Join(t₁, a, t₂)` is either `max n₁ n₂` or `1 + max n₁ n₂`.
- Instantiation `rbtOrderedSeq` of the ordered sequence signature (`fig:seq-sig-cbpv`).
-/

public section

namespace Papers.arxiv_2309_11056

open Cslib.Algorithms.Lean

/-! ### Auxiliary rebalancing combinators for `JoinRight` (`alg:join-right`) -/

/-- Case I recombination in `JoinRight` (`alg:join-right`): combines the black left child `t₁₁`
and key `a₁` of a red node with the valid tree returned by the recursive call on its black right
child, yielding either a valid red tree or a right red-red violation. -/
@[expose]
def joinRightRedStep {α : Type*} {n : ℕ} {l₁₁ l' : List α}
    (t₁₁ : IRBT α .black n l₁₁) (a₁ : α) (r : ARRBT α .black n l') :
    ARRBT α .red n (l₁₁ ++ a₁ :: l') :=
  match r with
  | .valid _ (y := .red) t' => .violation t₁₁ a₁ t'
  | .valid _ (y := .black) t' => .valid .red (.red t₁₁ a₁ t')

/-- Base cases II, III, and IV of `JoinRight` (`alg:join-right`) when `t₁ = black(t₁₁, a₁, t₁₂)`
has black height `m + 1 = n₂ + 1` (zero recursive cost). -/
@[expose]
def joinRightBase {α : Type*} {y₁₁ y₁₂ y₂ : Color} {m n₂ : ℕ} {l₁₁ l₁₂ l₂ : List α}
    (t₁₁ : IRBT α y₁₁ m l₁₁) (a₁ : α) (t₁₂ : IRBT α y₁₂ m l₁₂)
    (a : α) (t₂ : IRBT α y₂ n₂ l₂) (heq : m = n₂) :
    ARRBT α .black (m + 1) ((l₁₁ ++ a₁ :: l₁₂) ++ a :: l₂) := by
  subst heq
  cases y₂ with
  | red =>
    cases t₂ with
    | red t₂₁ a₂ t₂₂ =>
      -- Case II: `t₂` is red.
      exact .valid .black (.red (.black t₁₁ a₁ t₁₂) a (.black t₂₁ a₂ t₂₂))
  | black =>
    cases y₁₂ with
    | red =>
      cases t₁₂ with
      | red t₁₂₁ a₁₂ t₁₂₂ =>
        -- Case III: `t₂` is black and `t₁₂` is red.
        exact (ARRBT.valid .black
          (.red (.black t₁₁ a₁ t₁₂₁) a₁₂ (.black t₁₂₂ a t₂))).castList
            (by simp [List.append_assoc])
    | black =>
      -- Case IV: `t₂` is black and `t₁₂` is black (covers both `leaf` and `black` nodes).
      exact (ARRBT.valid .black (.black t₁₁ a₁ (.red t₁₂ a t₂))).castList
        (by simp [List.append_assoc])

/-- Recursive-step cases V and VI of `JoinRight` (`alg:join-right`): recombines `t₁₁` and `a₁`
of a black node with the result `r` of the recursive call on `t₁₂`, performing a left rotation in
Case VI to eliminate a right red-red violation. -/
@[expose]
def joinRightStep {α : Type*} {y₁₁ y₁₂ : Color} {m : ℕ} {l₁₁ l' : List α}
    (t₁₁ : IRBT α y₁₁ m l₁₁) (a₁ : α) (r : ARRBT α y₁₂ m l') :
    ARRBT α .black (m + 1) (l₁₁ ++ a₁ :: l') :=
  match r with
  | .valid _ t' =>
    -- Case V: recursive result is a valid red-black tree.
    .valid .black (.black t₁₁ a₁ t')
  | .violation t'₁ a' (.red t'₂₁ a'₂ t'₂₂) =>
    -- Case VI: recursive result has a right red-red violation; left-rotate.
    (ARRBT.valid .black (.red (.black t₁₁ a₁ t'₁) a' (.black t'₂₁ a'₂ t'₂₂))).castList
      (by simp [List.append_assoc])

/-- The `JoinRight` auxiliary algorithm (`alg:join-right` in `arXiv:2309.11056`, §2.2),
intrinsically typed to return an `ARRBT α y₁ n₁ (l₁ ++ a :: l₂)` with `step 1` cost annotations
on every recursive call (Cases I, V, VI). -/
@[expose]
def joinRight.{u} {α : Type u} :
    ∀ {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α},
      IRBT α y₁ n₁ l₁ → (a : α) → IRBT α y₂ n₂ l₂ → n₁ > n₂ →
      CostM (ARRBT α y₁ n₁ (l₁ ++ a :: l₂))
  | _, _, _, _, _, _, .leaf, _, _, h =>
    False.elim (Nat.not_lt_zero _ h)
  | _, _, _, _, _, _, .red t₁₁ a₁ t₁₂, a, t₂, h => do
    -- Case I: `t₁` is red; recurse on black right child `t₁₂`.
    step 1
    let r ← joinRight t₁₂ a t₂ h
    pure ((joinRightRedStep t₁₁ a₁ r).castList (by simp [List.append_assoc]))
  | _, _, _, n₂, _, _, .black (n := m) t₁₁ a₁ t₁₂, a, t₂, h =>
    if heq : m = n₂ then
      -- Cases II, III, IV: `n₁ = n₂ + 1` (base cases, zero cost).
      pure (joinRightBase t₁₁ a₁ t₁₂ a t₂ heq)
    else
      -- Cases V, VI: `n₁ > n₂ + 1`, so `m > n₂`.
      have hgt : m > n₂ := by omega
      do
        step 1
        let r ← joinRight t₁₂ a t₂ hgt
        pure ((joinRightStep t₁₁ a₁ r).castList (by simp [List.append_assoc]))

/-! ### Symmetric `JoinLeft` algorithm (`alg:join`, case `n₁ < n₂`) -/

/-- Symmetric Case I recombination in `JoinLeft`: combines the valid tree returned by the
recursive call on the black left child of a red node with its key `a₂` and black right child
`t₂₂`, yielding either a valid red tree or a left red-red violation. -/
@[expose]
def joinLeftRedStep {α : Type*} {n : ℕ} {l' l₂₂ : List α}
    (r : ALRBT α .black n l') (a₂ : α) (t₂₂ : IRBT α .black n l₂₂) :
    ALRBT α .red n (l' ++ a₂ :: l₂₂) :=
  match r with
  | .valid _ (y := .red) t' => .violation t' a₂ t₂₂
  | .valid _ (y := .black) t' => .valid .red (.red t' a₂ t₂₂)

/-- Symmetric base cases II, III, and IV of `JoinLeft` when `t₂ = black(t₂₁, a₂, t₂₂)` has
black height `m + 1 = n₁ + 1` (zero recursive cost). -/
@[expose]
def joinLeftBase {α : Type*} {y₁ y₂₁ y₂₂ : Color} {n₁ m : ℕ} {l₁ l₂₁ l₂₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α)
    (t₂₁ : IRBT α y₂₁ m l₂₁) (a₂ : α) (t₂₂ : IRBT α y₂₂ m l₂₂) (heq : m = n₁) :
    ALRBT α .black (m + 1) (l₁ ++ a :: (l₂₁ ++ a₂ :: l₂₂)) := by
  subst heq
  cases y₁ with
  | red =>
    cases t₁ with
    | red t₁₁ a₁ t₁₂ =>
      -- Symmetric Case II: `t₁` is red.
      exact .valid .black (.red (.black t₁₁ a₁ t₁₂) a (.black t₂₁ a₂ t₂₂))
  | black =>
    cases y₂₁ with
    | red =>
      cases t₂₁ with
      | red t₂₁₁ a₂₁ t₂₁₂ =>
        -- Symmetric Case III: `t₁` is black and `t₂₁` is red.
        exact (ALRBT.valid .black
          (.red (.black t₁ a t₂₁₁) a₂₁ (.black t₂₁₂ a₂ t₂₂))).castList
            (by simp [List.append_assoc])
    | black =>
      -- Symmetric Case IV: `t₁` is black and `t₂₁` is black.
      exact (ALRBT.valid .black (.black (.red t₁ a t₂₁) a₂ t₂₂)).castList
        (by simp [List.append_assoc])

/-- Symmetric recursive-step cases V and VI of `JoinLeft`: recombines the recursive result `r`
on `t₂₁` with `a₂` and `t₂₂`, performing a right rotation in Case VI to eliminate a left
red-red violation. -/
@[expose]
def joinLeftStep {α : Type*} {y₂₁ y₂₂ : Color} {m : ℕ} {l' l₂₂ : List α}
    (r : ALRBT α y₂₁ m l') (a₂ : α) (t₂₂ : IRBT α y₂₂ m l₂₂) :
    ALRBT α .black (m + 1) (l' ++ a₂ :: l₂₂) :=
  match r with
  | .valid _ t' =>
    .valid .black (.black t' a₂ t₂₂)
  | .violation (.red t'₁₁ a'₁ t'₁₂) a' t'₂ =>
    (ALRBT.valid .black (.red (.black t'₁₁ a'₁ t'₁₂) a' (.black t'₂ a₂ t₂₂))).castList
      (by simp [List.append_assoc])

/-- Symmetric `JoinLeft` auxiliary algorithm (`alg:join`, `n₁ < n₂` branch in `arXiv:2309.11056`,
§2.1), intrinsically typed to return an `ALRBT α y₂ n₂ (l₁ ++ a :: l₂)` with `step 1` cost
annotations on every recursive call. -/
@[expose]
def joinLeft.{u} {α : Type u} :
    ∀ {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α},
      IRBT α y₁ n₁ l₁ → (a : α) → IRBT α y₂ n₂ l₂ → n₁ < n₂ →
      CostM (ALRBT α y₂ n₂ (l₁ ++ a :: l₂))
  | _, _, _, _, _, _, _, _, .leaf, h =>
    False.elim (Nat.not_lt_zero _ h)
  | _, _, _, _, _, _, t₁, a, .red t₂₁ a₂ t₂₂, h => do
    step 1
    let r ← joinLeft t₁ a t₂₁ h
    pure ((joinLeftRedStep r a₂ t₂₂).castList (by simp [List.append_assoc]))
  | _, _, n₁, _, _, _, t₁, a, .black (n := m) t₂₁ a₂ t₂₂, h =>
    if heq : m = n₁ then
      pure (joinLeftBase t₁ a t₂₁ a₂ t₂₂ heq)
    else
      have hlt : n₁ < m := by omega
      do
        step 1
        let r ← joinLeft t₁ a t₂₁ hlt
        pure ((joinLeftStep r a₂ t₂₂).castList (by simp [List.append_assoc]))

/-! ### The `Join` algorithm (`alg:join`) and `OrderedSeq` instance -/

/-- Equal-height branch of `Join` (`alg:join`, case `n₁ = n₂`): joins two equal black-height
trees by a red node if both are black, and by a black node otherwise. -/
@[expose]
def joinEqual {α : Type*} {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (heq : n₁ = n₂) :
    Σ y : Color, Σ n : ℕ, IRBT α y n (l₁ ++ a :: l₂) := by
  subst heq
  exact match y₁, y₂, t₁, t₂ with
    | .black, .black, t₁, t₂ => ⟨.red, n₁, .red t₁ a t₂⟩
    | _, _, t₁, t₂ => ⟨.black, n₁ + 1, .black t₁ a t₂⟩

/-- Resolve an `ARRBT` into the indexed existential output type `Σ y n, IRBT α y n l` of
`alg:join`. -/
@[expose]
def arrbtToIndexed {α : Type*} {y : Color} {n : ℕ} {l : List α} :
    ARRBT α y n l → Σ y' : Color, Σ n' : ℕ, IRBT α y' n' l
  | .valid _ (y := y') t => ⟨y', n, t⟩
  | .violation t₁ a t₂ => ⟨.black, n + 1, .black t₁ a t₂⟩

/-- Resolve an `ALRBT` into the indexed existential output type `Σ y n, IRBT α y n l` of
`alg:join`. -/
@[expose]
def alrbtToIndexed {α : Type*} {y : Color} {n : ℕ} {l : List α} :
    ALRBT α y n l → Σ y' : Color, Σ n' : ℕ, IRBT α y' n' l
  | .valid _ (y := y') t => ⟨y', n, t⟩
  | .violation t₁ a t₂ => ⟨.black, n + 1, .black t₁ a t₂⟩

/-- Intrinsically-typed `Join` algorithm (`alg:join` in `arXiv:2309.11056`, §2.1), returning
a cost-instrumented valid red-black tree with exact in-order traversal `l₁ ++ a :: l₂`. -/
@[expose]
def joinIndexed.{u} {α : Type u} {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) :
    CostM (Σ y : Color, Σ n : ℕ, IRBT α y n (l₁ ++ a :: l₂)) :=
  if hgt : n₂ < n₁ then do
    let r ← joinRight t₁ a t₂ hgt
    pure (arrbtToIndexed r)
  else if hlt : n₁ < n₂ then do
    let r ← joinLeft t₁ a t₂ hlt
    pure (alrbtToIndexed r)
  else
    have heq : n₁ = n₂ := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
    pure (joinEqual t₁ a t₂ heq)

/-- The `Join` operation on unindexed `RBT α` (`join : rbt_α → α → rbt_α → F(rbt_α)` in
`arXiv:2309.11056`, §2). -/
@[expose]
def join.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α) : CostM (RBT α) := do
  let ⟨y, n, t⟩ ← joinIndexed t₁.tree a t₂.tree
  pure ⟨y, n, t₁.elements ++ a :: t₂.elements, t⟩

/-- Instantiation of the ordered sequence signature (`fig:seq-sig-cbpv`) using joinable red-black
trees (`arXiv:2309.11056`, §2). -/
@[expose]
def rbtOrderedSeq.{u, v} (α : Type u) : OrderedSeq.{u, v} α where
  Carrier := RBT α
  empty := RBT.empty
  join := join
  recSeq := RBT.recRBT

/-- The empty sequence of `rbtOrderedSeq α` is `RBT.empty`. -/
@[simp]
theorem rbtOrderedSeq_empty.{u, v} (α : Type u) :
    (rbtOrderedSeq.{u, v} α).empty = RBT.empty :=
  rfl

/-- The join operation of `rbtOrderedSeq α` is `join`. -/
@[simp]
theorem rbtOrderedSeq_join.{u, v} (α : Type u) (t₁ : RBT α) (a : α) (t₂ : RBT α) :
    (rbtOrderedSeq.{u, v} α).join t₁ a t₂ = join t₁ a t₂ :=
  rfl

/-- The recursor of `rbtOrderedSeq α` is `RBT.recRBT`. -/
@[simp]
theorem rbtOrderedSeq_recSeq.{u, v} (α : Type u) {ρ : Type v} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ) (t : RBT α) :
    (rbtOrderedSeq.{u, v} α).recSeq base stepFn t = RBT.recRBT base stepFn t :=
  rfl

/-! ### Correctness lemmas and black-height theorem (`§2.2`) -/

/-- **Lemma 2.2 (Part 1, `lem:left-black`)** (`arXiv:2309.11056`, §2.2):
if `t₁` is colored black with black height `n₁ > n₂`, then `JoinRight(t₁, a, t₂)` returns a valid
red-black tree with the same black height `n₁` and in-order traversal `l₁ ++ [a] ++ l₂`. -/
theorem joinRight_black_isValid.{u} {α : Type u} {y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α .black n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂) :
    (joinRight t₁ a t₂ h).ret.IsValid ∧
      ∃ (y' : Color) (t' : IRBT α y' n₁ (l₁ ++ a :: l₂)),
        (joinRight t₁ a t₂ h).ret = ARRBT.valid .black t' ∧
        t'.toList = l₁ ++ [a] ++ l₂ := by
  refine ⟨ARRBT.isValid_of_black _, ?_⟩
  cases hr : (joinRight t₁ a t₂ h).ret with
  | valid _ t' =>
    refine ⟨_, t', rfl, ?_⟩
    simp [IRBT.toList_eq]

/-- Characterization of an `ARRBT α .red n l`: either a valid red-black tree or a single
right red-red violation. -/
private theorem arrbt_cases_red {α : Type*} {n : ℕ} {l : List α} (r : ARRBT α .red n l) :
    (∃ (y' : Color) (t' : IRBT α y' n l), r = ARRBT.valid .red t') ∨
    (∃ (l₁' l₂' : List α) (a' : α) (t₁' : IRBT α .black n l₁') (t₂' : IRBT α .red n l₂')
      (hl : l₁' ++ a' :: l₂' = l), r = (ARRBT.violation t₁' a' t₂').castList hl) := by
  cases r with
  | valid _ t' => exact Or.inl ⟨_, t', rfl⟩
  | violation t₁' a' t₂' => exact Or.inr ⟨_, _, _, t₁', t₂', rfl, rfl⟩

/-- Characterization of an `ALRBT α .red n l`: either a valid red-black tree or a single
left red-red violation. -/
private theorem alrbt_cases_red {α : Type*} {n : ℕ} {l : List α} (r : ALRBT α .red n l) :
    (∃ (y' : Color) (t' : IRBT α y' n l), r = ALRBT.valid .red t') ∨
    (∃ (l₁' l₂' : List α) (a' : α) (t₁' : IRBT α .red n l₁') (t₂' : IRBT α .black n l₂')
      (hl : l₁' ++ a' :: l₂' = l), r = (ALRBT.violation t₁' a' t₂').castList hl) := by
  cases r with
  | valid _ t' => exact Or.inl ⟨_, t', rfl⟩
  | violation t₁' a' t₂' => exact Or.inr ⟨_, _, _, t₁', t₂', rfl, rfl⟩

/-- **Lemma 2.2 (Part 2, `lem:left-red`)** (`arXiv:2309.11056`, §2.2):
if `t₁` is colored red with black height `n₁ > n₂`, then `JoinRight(t₁, a, t₂)` returns an
almost-right red-black tree (either valid or with a right red-red violation) with the same black
height `n₁` and in-order traversal `l₁ ++ [a] ++ l₂`. -/
theorem joinRight_red_arrbt.{u} {α : Type u} {y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α .red n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂) :
    (∃ (y' : Color) (t' : IRBT α y' n₁ (l₁ ++ a :: l₂)),
        (joinRight t₁ a t₂ h).ret = ARRBT.valid .red t' ∧ t'.toList = l₁ ++ [a] ++ l₂) ∨
    (∃ (l₁' l₂' : List α) (a' : α) (t₁' : IRBT α .black n₁ l₁') (t₂' : IRBT α .red n₁ l₂')
        (hl : l₁' ++ a' :: l₂' = l₁ ++ a :: l₂),
        (joinRight t₁ a t₂ h).ret = (ARRBT.violation t₁' a' t₂').castList hl ∧
        t₁'.toList ++ [a'] ++ t₂'.toList = l₁ ++ [a] ++ l₂) := by
  rcases arrbt_cases_red (joinRight t₁ a t₂ h).ret with
    ⟨y', t', hr⟩ | ⟨l₁', l₂', a', t₁', t₂', hl, hr⟩
  · exact Or.inl ⟨y', t', hr, by simp [IRBT.toList_eq]⟩
  · refine Or.inr ⟨l₁', l₂', a', t₁', t₂', hl, hr, ?_⟩
    simpa [IRBT.toList_eq] using hl

/-- Symmetric counterpart of Lemma 2.2 (Part 2) for `JoinLeft`: if `t₂` is red with `n₁ < n₂`,
then `JoinLeft(t₁, a, t₂)` returns an almost-left red-black tree (either valid or with a left
red-red violation) with black height `n₂` and traversal `l₁ ++ [a] ++ l₂`. -/
theorem joinLeft_red_alrbt.{u} {α : Type u} {y₁ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α .red n₂ l₂) (h : n₁ < n₂) :
    (∃ (y' : Color) (t' : IRBT α y' n₂ (l₁ ++ a :: l₂)),
        (joinLeft t₁ a t₂ h).ret = ALRBT.valid .red t' ∧ t'.toList = l₁ ++ [a] ++ l₂) ∨
    (∃ (l₁' l₂' : List α) (a' : α) (t₁' : IRBT α .red n₂ l₁') (t₂' : IRBT α .black n₂ l₂')
        (hl : l₁' ++ a' :: l₂' = l₁ ++ a :: l₂),
        (joinLeft t₁ a t₂ h).ret = (ALRBT.violation t₁' a' t₂').castList hl ∧
        t₁'.toList ++ [a'] ++ t₂'.toList = l₁ ++ [a] ++ l₂) := by
  rcases alrbt_cases_red (joinLeft t₁ a t₂ h).ret with
    ⟨y', t', hr⟩ | ⟨l₁', l₂', a', t₁', t₂', hl, hr⟩
  · exact Or.inl ⟨y', t', hr, by simp [IRBT.toList_eq]⟩
  · refine Or.inr ⟨l₁', l₂', a', t₁', t₂', hl, hr, ?_⟩
    simpa [IRBT.toList_eq] using hl

/-- Symmetric counterpart of Lemma 2.2 (Part 1) for `JoinLeft`: if `t₂` is black with `n₁ < n₂`,
then `JoinLeft(t₁, a, t₂)` returns a valid red-black tree of black height `n₂` with traversal
`l₁ ++ [a] ++ l₂`. -/
theorem joinLeft_black_isValid.{u} {α : Type u} {y₁ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α .black n₂ l₂) (h : n₁ < n₂) :
    (joinLeft t₁ a t₂ h).ret.IsValid ∧
      ∃ (y' : Color) (t' : IRBT α y' n₂ (l₁ ++ a :: l₂)),
        (joinLeft t₁ a t₂ h).ret = ALRBT.valid .black t' ∧
        t'.toList = l₁ ++ [a] ++ l₂ := by
  refine ⟨ALRBT.isValid_of_black _, ?_⟩
  cases hr : (joinLeft t₁ a t₂ h).ret with
  | valid _ t' =>
    refine ⟨_, t', rfl, ?_⟩
    simp [IRBT.toList_eq]

/-- **Lemma 2.1 (`lem:join`)** (`arXiv:2309.11056`, §2.2):
for all well-typed red-black trees `t₁`, `t₂` and key `a`, `Join(t₁, a, t₂)` returns a valid
red-black tree whose in-order traversal is `t₁.elements ++ [a] ++ t₂.elements` and whose node
count is `t₁.size + 1 + t₂.size`. -/
theorem join_valid.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α) :
    (join t₁ a t₂).ret.elements = t₁.elements ++ [a] ++ t₂.elements ∧
      (join t₁ a t₂).ret.tree.toList = t₁.elements ++ [a] ++ t₂.elements ∧
      (join t₁ a t₂).ret.size = t₁.size + 1 + t₂.size := by
  have helem : (join t₁ a t₂).ret.elements = t₁.elements ++ a :: t₂.elements := rfl
  refine ⟨by simp [helem], ?_, ?_⟩
  · simp [IRBT.toList_eq, helem]
  · simp only [RBT.size_eq_elements_length, helem, List.length_append, List.length_cons]
    omega

/-- Helper: `arrbtToIndexed` produces black height `n` or `n + 1`. -/
private theorem arrbtToIndexed_bheight {α : Type*} {y : Color} {n : ℕ} {l : List α}
    (r : ARRBT α y n l) :
    (arrbtToIndexed r).2.1 = n ∨ (arrbtToIndexed r).2.1 = 1 + n := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr (Nat.add_comm n 1)

/-- Helper: `alrbtToIndexed` produces black height `n` or `n + 1`. -/
private theorem alrbtToIndexed_bheight {α : Type*} {y : Color} {n : ℕ} {l : List α}
    (r : ALRBT α y n l) :
    (alrbtToIndexed r).2.1 = n ∨ (alrbtToIndexed r).2.1 = 1 + n := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr (Nat.add_comm n 1)

/-- Helper: `joinEqual` produces black height `n₁` or `1 + n₁`. -/
private theorem joinEqual_bheight {α : Type*} {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (heq : n₁ = n₂) :
    (joinEqual t₁ a t₂ heq).2.1 = n₁ ∨ (joinEqual t₁ a t₂ heq).2.1 = 1 + n₁ := by
  subst heq
  cases y₁ <;> cases y₂ <;> simp [joinEqual, Nat.add_comm]

/-- **Theorem 2.3 (`thm:bheight-bound`)** (`arXiv:2309.11056`, §2.2):
if `t₁` and `t₂` have black heights `n₁` and `n₂`, then the black height of the red-black tree
returned by `Join(t₁, a, t₂)` is either `max n₁ n₂` or `1 + max n₁ n₂`. -/
theorem join_bheight_bound.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α) :
    (join t₁ a t₂).ret.bheight = max t₁.bheight t₂.bheight ∨
      (join t₁ a t₂).ret.bheight = 1 + max t₁.bheight t₂.bheight := by
  change (joinIndexed t₁.tree a t₂.tree).ret.2.1 = max t₁.bheight t₂.bheight ∨
    (joinIndexed t₁.tree a t₂.tree).ret.2.1 = 1 + max t₁.bheight t₂.bheight
  by_cases hgt : t₂.bheight < t₁.bheight
  · have hmax : max t₁.bheight t₂.bheight = t₁.bheight := Nat.max_eq_left (Nat.le_of_lt hgt)
    rw [hmax, joinIndexed, dite_eq_left_of_eq_true (eq_true hgt)]
    exact arrbtToIndexed_bheight (joinRight t₁.tree a t₂.tree hgt).ret
  · by_cases hlt : t₁.bheight < t₂.bheight
    · have hmax : max t₁.bheight t₂.bheight = t₂.bheight := Nat.max_eq_right (Nat.le_of_lt hlt)
      rw [hmax, joinIndexed, dite_eq_right_of_eq_false (eq_false hgt),
        dite_eq_left_of_eq_true (eq_true hlt)]
      exact alrbtToIndexed_bheight (joinLeft t₁.tree a t₂.tree hlt).ret
    · have heq : t₁.bheight = t₂.bheight :=
        Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
      have hmax : max t₁.bheight t₂.bheight = t₁.bheight := by rw [heq, max_self]
      rw [hmax, joinIndexed, dite_eq_right_of_eq_false (eq_false hgt),
        dite_eq_right_of_eq_false (eq_false hlt)]
      exact joinEqual_bheight t₁.tree a t₂.tree heq

/-! ### Semantic cost equation lemmas for `JoinRight`, `JoinLeft`, and `Join` -/

/-- Cost recurrence for `JoinRight` Case I (`t₁` is red). -/
@[simp]
theorem joinRight_time_red.{u} {α : Type u} {y₂ : Color} {n₁ n₂ : ℕ}
    {l₁₁ l₁₂ l₂ : List α} (t₁₁ : IRBT α .black n₁ l₁₁) (a₁ : α)
    (t₁₂ : IRBT α .black n₁ l₁₂) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂) :
    (joinRight (.red t₁₁ a₁ t₁₂) a t₂ h).time =
      WorkSpan.stepCost 1 + (joinRight t₁₂ a t₂ h).time := by
  simp [joinRight]

/-- Cost equation for `JoinRight` Cases II–IV (`t₁` is black and `n₁ = n₂ + 1`). -/
theorem joinRight_time_black_eq.{u} {α : Type u} {y₁₁ y₁₂ y₂ : Color} {m n₂ : ℕ}
    {l₁₁ l₁₂ l₂ : List α} (t₁₁ : IRBT α y₁₁ m l₁₁) (a₁ : α)
    (t₁₂ : IRBT α y₁₂ m l₁₂) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : m + 1 > n₂)
    (heq : m = n₂) :
    (joinRight (.black t₁₁ a₁ t₁₂) a t₂ h).time = 0 := by
  simp [joinRight, heq]

/-- Cost recurrence for `JoinRight` Cases V–VI (`t₁` is black and `n₁ > n₂ + 1`). -/
theorem joinRight_time_black_gt.{u} {α : Type u} {y₁₁ y₁₂ y₂ : Color} {m n₂ : ℕ}
    {l₁₁ l₁₂ l₂ : List α} (t₁₁ : IRBT α y₁₁ m l₁₁) (a₁ : α)
    (t₁₂ : IRBT α y₁₂ m l₁₂) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : m + 1 > n₂)
    (hgt : m > n₂) :
    (joinRight (.black t₁₁ a₁ t₁₂) a t₂ h).time =
      WorkSpan.stepCost 1 + (joinRight t₁₂ a t₂ hgt).time := by
  have hne : m ≠ n₂ := Nat.ne_of_gt hgt
  simp [joinRight, hne]

/-- Cost recurrence for `JoinLeft` Case I (`t₂` is red). -/
@[simp]
theorem joinLeft_time_red.{u} {α : Type u} {y₁ : Color} {n₁ n₂ : ℕ}
    {l₁ l₂₁ l₂₂ : List α} (t₁ : IRBT α y₁ n₁ l₁) (a : α)
    (t₂₁ : IRBT α .black n₂ l₂₁) (a₂ : α) (t₂₂ : IRBT α .black n₂ l₂₂) (h : n₁ < n₂) :
    (joinLeft t₁ a (.red t₂₁ a₂ t₂₂) h).time =
      WorkSpan.stepCost 1 + (joinLeft t₁ a t₂₁ h).time := by
  simp [joinLeft]

/-- Cost equation for `JoinLeft` Cases II–IV (`t₂` is black and `n₂ = n₁ + 1`). -/
theorem joinLeft_time_black_eq.{u} {α : Type u} {y₁ y₂₁ y₂₂ : Color} {n₁ m : ℕ}
    {l₁ l₂₁ l₂₂ : List α} (t₁ : IRBT α y₁ n₁ l₁) (a : α)
    (t₂₁ : IRBT α y₂₁ m l₂₁) (a₂ : α) (t₂₂ : IRBT α y₂₂ m l₂₂) (h : n₁ < m + 1)
    (heq : m = n₁) :
    (joinLeft t₁ a (.black t₂₁ a₂ t₂₂) h).time = 0 := by
  simp [joinLeft, heq]

/-- Cost recurrence for `JoinLeft` Cases V–VI (`t₂` is black and `n₂ > n₁ + 1`). -/
theorem joinLeft_time_black_lt.{u} {α : Type u} {y₁ y₂₁ y₂₂ : Color} {n₁ m : ℕ}
    {l₁ l₂₁ l₂₂ : List α} (t₁ : IRBT α y₁ n₁ l₁) (a : α)
    (t₂₁ : IRBT α y₂₁ m l₂₁) (a₂ : α) (t₂₂ : IRBT α y₂₂ m l₂₂) (h : n₁ < m + 1)
    (hlt : n₁ < m) :
    (joinLeft t₁ a (.black t₂₁ a₂ t₂₂) h).time =
      WorkSpan.stepCost 1 + (joinLeft t₁ a t₂₁ hlt).time := by
  have hne : m ≠ n₁ := Nat.ne_of_gt hlt
  simp [joinLeft, hne]

/-- Cost of `join` when `t₁.bheight > t₂.bheight` equals the cost of `joinRight`. -/
theorem join_time_of_gt.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α)
    (h : t₁.bheight > t₂.bheight) :
    (join t₁ a t₂).time = (joinRight t₁.tree a t₂.tree h).time := by
  simp [join, joinIndexed, h]

/-- Cost of `join` when `t₁.bheight < t₂.bheight` equals the cost of `joinLeft`. -/
theorem join_time_of_lt.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α)
    (h : t₁.bheight < t₂.bheight) :
    (join t₁ a t₂).time = (joinLeft t₁.tree a t₂.tree h).time := by
  have hng : ¬ t₂.bheight < t₁.bheight := Nat.not_lt.mpr (Nat.le_of_lt h)
  simp [join, joinIndexed, hng, h]

/-- Cost of `join` when `t₁.bheight = t₂.bheight` is zero. -/
theorem join_time_of_eq.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α)
    (h : t₁.bheight = t₂.bheight) :
    (join t₁ a t₂).time = 0 := by
  have hng : ¬ t₂.bheight < t₁.bheight := by omega
  have hnl : ¬ t₁.bheight < t₂.bheight := by omega
  simp [join, joinIndexed, hng, hnl]

end Papers.arxiv_2309_11056
