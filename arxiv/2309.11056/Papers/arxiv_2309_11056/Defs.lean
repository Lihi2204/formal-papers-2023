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

public import Mathlib.Data.Tree.Basic

/-!
# Intrinsically-Correct Red-Black Trees (`arXiv:2309.11056`, §1.1 & §2)

This module defines intrinsically-typed red-black trees (`IRBT`, `code:irbt`), their total space
(`RBT`), and the auxiliary almost-right (`ARRBT`, `code:arrbt`) and symmetric almost-left
(`ALRBT`) red-black tree types from Runming Li, Harrison Grodin, and Robert Harper,
*A Verified Cost Analysis of Joinable Red-Black Trees* (`arXiv:2309.11056`, §2).

We also verify that every indexed red-black tree satisfies all four structural invariants of
§1.1 (`sec:intro-rbt`), has in-order traversal equal to its list index, has node count equal to
the length of its list index, and has true tree height bounded by `2n + 1` (and `2n` when black).

## Main definitions

- `Papers.arxiv_2309_11056.Color`: node colors `red` and `black`.
- `Papers.arxiv_2309_11056.IRBT`: indexed red-black trees indexed by root color, black height,
  and in-order traversal (`code:irbt`).
- `Papers.arxiv_2309_11056.RBT`: total space of `IRBT` (`rbt_α` in `code:irbt`).
- `Papers.arxiv_2309_11056.ARRBT`: almost-right red-black trees (`code:arrbt`).
- `Papers.arxiv_2309_11056.ALRBT`: symmetric almost-left red-black trees.
-/

public section

namespace Papers.arxiv_2309_11056

/-- Node color in a red-black tree (`color` in `arXiv:2309.11056`, §1.1 & §2). -/
inductive Color : Type
  /-- Red node color. -/
  | red
  /-- Black node color. -/
  | black
  deriving DecidableEq, Repr

/-- Intrinsically-correct red-black tree indexed by root color, black height, and in-order
traversal (`irbt_α` in `arXiv:2309.11056`, `code:irbt`). Leaves are black with black height `0`
and empty traversal; red nodes have black children of equal black height; black nodes have
children of arbitrary color and equal black height, increasing the black height by `1`. -/
inductive IRBT (α : Type*) : Color → ℕ → List α → Type _
  /-- Empty leaf: black-colored with black height `0` and traversal `[]`. -/
  | leaf : IRBT α .black 0 []
  /-- Red internal node with two black children of black height `n`. -/
  | red {n : ℕ} {l₁ l₂ : List α} :
      IRBT α .black n l₁ → (a : α) → IRBT α .black n l₂ →
      IRBT α .red n (l₁ ++ a :: l₂)
  /-- Black internal node with two children of arbitrary colors and black height `n`. -/
  | black {y₁ y₂ : Color} {n : ℕ} {l₁ l₂ : List α} :
      IRBT α y₁ n l₁ → (a : α) → IRBT α y₂ n l₂ →
      IRBT α .black (n + 1) (l₁ ++ a :: l₂)

namespace IRBT

/-- Transport an `IRBT` along an equality of its in-order traversal index. -/
@[expose]
def castList {α : Type*} {y : Color} {n : ℕ} {l l' : List α} (h : l = l')
    (t : IRBT α y n l) : IRBT α y n l' :=
  h ▸ t

@[simp]
theorem castList_rfl {α : Type*} {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l) :
    t.castList rfl = t :=
  rfl

/-- Number of internal nodes in an indexed red-black tree (`|t|` in `arXiv:2309.11056`, §3.2). -/
@[expose]
def size {α : Type*} : ∀ {y : Color} {n : ℕ} {l : List α}, IRBT α y n l → ℕ
  | _, _, _, .leaf => 0
  | _, _, _, .red t₁ _ t₂ => 1 + t₁.size + t₂.size
  | _, _, _, .black t₁ _ t₂ => 1 + t₁.size + t₂.size

@[simp] theorem size_leaf {α : Type*} : (IRBT.leaf : IRBT α .black 0 []).size = 0 := rfl

@[simp] theorem size_red {α : Type*} {n : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α .black n l₁) (a : α) (t₂ : IRBT α .black n l₂) :
    (IRBT.red t₁ a t₂).size = 1 + t₁.size + t₂.size := rfl

@[simp] theorem size_black {α : Type*} {y₁ y₂ : Color} {n : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n l₁) (a : α) (t₂ : IRBT α y₂ n l₂) :
    (IRBT.black t₁ a t₂).size = 1 + t₁.size + t₂.size := rfl

/-- Transporting an `IRBT` along a list equality preserves its node count. -/
theorem size_castList {α : Type*} {y : Color} {n : ℕ} {l l' : List α}
    (h : l = l') (t : IRBT α y n l) :
    (t.castList h).size = t.size := by
  subst h
  rfl

/-- In-order traversal of an indexed red-black tree. -/
@[expose]
def toList {α : Type*} : ∀ {y : Color} {n : ℕ} {l : List α}, IRBT α y n l → List α
  | _, _, _, .leaf => []
  | _, _, _, .red t₁ a t₂ => t₁.toList ++ a :: t₂.toList
  | _, _, _, .black t₁ a t₂ => t₁.toList ++ a :: t₂.toList

/-- The in-order traversal of any `t : IRBT α y n l` equals its list index `l`. -/
@[simp]
theorem toList_eq {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l), t.toList = l
  | _, _, _, .leaf => rfl
  | _, _, _, .red t₁ a t₂ => by simp [toList, toList_eq t₁, toList_eq t₂]
  | _, _, _, .black t₁ a t₂ => by simp [toList, toList_eq t₁, toList_eq t₂]

/-- The node count of any `t : IRBT α y n l` equals the length of its traversal index `l`. -/
@[simp]
theorem size_eq_length {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l), t.size = l.length
  | _, _, _, .leaf => rfl
  | _, _, _, .red t₁ _ t₂ => by
    simp only [size_red, size_eq_length t₁, size_eq_length t₂, List.length_append, List.length_cons]
    omega
  | _, _, _, .black t₁ _ t₂ => by
    simp only [size_black, size_eq_length t₁, size_eq_length t₂, List.length_append,
      List.length_cons]
    omega

/-- Underlying uncolored `Mathlib` `BinaryTree` of an `IRBT`. -/
@[expose]
def toBinaryTree {α : Type*} : ∀ {y : Color} {n : ℕ} {l : List α}, IRBT α y n l → BinaryTree α
  | _, _, _, .leaf => .nil
  | _, _, _, .red t₁ a t₂ => .node a t₁.toBinaryTree t₂.toBinaryTree
  | _, _, _, .black t₁ a t₂ => .node a t₁.toBinaryTree t₂.toBinaryTree

/-- True height (maximum number of internal nodes on a root-to-leaf path) of an `IRBT`. -/
@[expose]
def height {α : Type*} : ∀ {y : Color} {n : ℕ} {l : List α}, IRBT α y n l → ℕ
  | _, _, _, .leaf => 0
  | _, _, _, .red t₁ _ t₂ => 1 + max t₁.height t₂.height
  | _, _, _, .black t₁ _ t₂ => 1 + max t₁.height t₂.height

@[simp] theorem height_leaf {α : Type*} : (IRBT.leaf : IRBT α .black 0 []).height = 0 := rfl

@[simp] theorem height_red {α : Type*} {n : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α .black n l₁) (a : α) (t₂ : IRBT α .black n l₂) :
    (IRBT.red t₁ a t₂).height = 1 + max t₁.height t₂.height := rfl

@[simp] theorem height_black {α : Type*} {y₁ y₂ : Color} {n : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n l₁) (a : α) (t₂ : IRBT α y₂ n l₂) :
    (IRBT.black t₁ a t₂).height = 1 + max t₁.height t₂.height := rfl

/-- The height of an `IRBT` agrees with the `BinaryTree.height` of its underlying binary tree. -/
theorem height_eq_toBinaryTree_height {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l), t.height = t.toBinaryTree.height
  | _, _, _, .leaf => rfl
  | _, _, _, .red t₁ _ t₂ => by
    simp [height, toBinaryTree, BinaryTree.height,
      height_eq_toBinaryTree_height t₁, height_eq_toBinaryTree_height t₂, Nat.add_comm]
  | _, _, _, .black t₁ _ t₂ => by
    simp [height, toBinaryTree, BinaryTree.height,
      height_eq_toBinaryTree_height t₁, height_eq_toBinaryTree_height t₂, Nat.add_comm]

/-- Strengthened height bound in terms of black height (`arXiv:2309.11056`, §3.1):
a black-rooted tree of black height `n` has height `≤ 2n`, and a red-rooted tree has height
`≤ 2n + 1`. -/
theorem height_le_bheight_color {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l),
      t.height ≤ match y with | .black => 2 * n | .red => 2 * n + 1
  | _, _, _, .leaf => by simp
  | _, _, _, .red t₁ _ t₂ => by
    have h₁ := height_le_bheight_color t₁
    have h₂ := height_le_bheight_color t₂
    dsimp only at h₁ h₂ ⊢
    simp only [height_red]
    omega
  | _, _, _, .black (y₁ := y₁) (y₂ := y₂) t₁ _ t₂ => by
    have h₁ := height_le_bheight_color t₁
    have h₂ := height_le_bheight_color t₂
    cases y₁ <;> cases y₂ <;> dsimp only at h₁ h₂ ⊢ <;> simp only [height_black] <;> omega

/-- Every red-black tree of black height `n` has true height at most `2n + 1`
(`arXiv:2309.11056`, §3.1). -/
theorem height_le_two_mul_bheight_add_one {α : Type*} {y : Color} {n : ℕ} {l : List α}
    (t : IRBT α y n l) : t.height ≤ 2 * n + 1 := by
  have h := height_le_bheight_color t
  cases y <;> dsimp only at h <;> omega

/-- Every root-to-leaf path in `t : IRBT α y n l` contains the exact same number `n` of black
internal nodes (invariant 4 of `arXiv:2309.11056`, §1.1), verified via the set of black-node
counts along all root-to-leaf paths. -/
@[expose]
def pathBlackCounts {α : Type*} : ∀ {y : Color} {n : ℕ} {l : List α}, IRBT α y n l → List ℕ
  | _, _, _, .leaf => [0]
  | _, _, _, .red t₁ _ t₂ => t₁.pathBlackCounts ++ t₂.pathBlackCounts
  | _, _, _, .black t₁ _ t₂ =>
      t₁.pathBlackCounts.map (· + 1) ++ t₂.pathBlackCounts.map (· + 1)

/-- Invariant 4 (`arXiv:2309.11056`, §1.1): every root-to-leaf path in `t : IRBT α y n l` has
exactly `n` black internal nodes. -/
theorem mem_pathBlackCounts_eq {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l) {k : ℕ},
      k ∈ t.pathBlackCounts → k = n
  | _, _, _, .leaf, _, hk => by
    simp only [pathBlackCounts, List.mem_singleton] at hk
    exact hk
  | _, _, _, .red t₁ _ t₂, _, hk => by
    simp only [pathBlackCounts, List.mem_append] at hk
    rcases hk with h₁ | h₂
    · exact mem_pathBlackCounts_eq t₁ h₁
    · exact mem_pathBlackCounts_eq t₂ h₂
  | _, _, _, .black t₁ _ t₂, _, hk => by
    simp only [pathBlackCounts, List.mem_append, List.mem_map] at hk
    rcases hk with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact congrArg (· + 1) (mem_pathBlackCounts_eq t₁ hm)
    · exact congrArg (· + 1) (mem_pathBlackCounts_eq t₂ hm)

/-- A red-black tree with black height `0` and black root must be `IRBT.leaf`. -/
theorem eq_leaf_of_black_zero {α : Type*} {l : List α} (t : IRBT α .black 0 l) :
    l = [] := by
  cases t
  rfl

end IRBT

/-- Total space of indexed red-black trees (`rbt_α = Σ y n l, irbt_α y n l` in
`arXiv:2309.11056`, `code:irbt`). -/
structure RBT (α : Type*) where
  /-- Root color of the red-black tree. -/
  color : Color
  /-- Black height of the red-black tree. -/
  bheight : ℕ
  /-- In-order traversal of the red-black tree. -/
  elements : List α
  /-- Underlying intrinsically-correct red-black tree. -/
  tree : IRBT α color bheight elements

namespace RBT

/-- The empty red-black tree (`empty` in `arXiv:2309.11056`, §2). -/
@[expose]
def empty {α : Type*} : RBT α :=
  ⟨.black, 0, [], .leaf⟩

/-- Number of internal nodes in a red-black tree (`|t|`). -/
@[expose]
def size {α : Type*} (t : RBT α) : ℕ :=
  t.tree.size

@[simp]
theorem size_eq_elements_length {α : Type*} (t : RBT α) :
    t.size = t.elements.length :=
  t.tree.size_eq_length

@[simp] theorem empty_color {α : Type*} : (RBT.empty : RBT α).color = .black := rfl
@[simp] theorem empty_bheight {α : Type*} : (RBT.empty : RBT α).bheight = 0 := rfl
@[simp] theorem empty_elements {α : Type*} : (RBT.empty : RBT α).elements = [] := rfl
@[simp] theorem empty_size {α : Type*} : (RBT.empty : RBT α).size = 0 := rfl

/-- Structural recursor on indexed red-black trees (`rec_ρ` for `RBT` in `arXiv:2309.11056`, §2). -/
@[expose]
def recIRBT {α : Type*} {ρ : Type*} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ) :
    ∀ {y : Color} {n : ℕ} {l : List α}, IRBT α y n l → ρ
  | _, _, _, .leaf => base
  | _, n, _, .red (l₁ := l₁) (l₂ := l₂) t₁ a t₂ =>
      stepFn ⟨.black, n, l₁, t₁⟩ (recIRBT base stepFn t₁) a
        ⟨.black, n, l₂, t₂⟩ (recIRBT base stepFn t₂)
  | _, n + 1, _, .black (y₁ := y₁) (y₂ := y₂) (l₁ := l₁) (l₂ := l₂) t₁ a t₂ =>
      stepFn ⟨y₁, n, l₁, t₁⟩ (recIRBT base stepFn t₁) a
        ⟨y₂, n, l₂, t₂⟩ (recIRBT base stepFn t₂)

/-- Structural recursor on `RBT α` implementing `rec_ρ` from `fig:seq-sig-cbpv`. -/
@[expose]
def recRBT {α : Type*} {ρ : Type*} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ) (t : RBT α) : ρ :=
  recIRBT base stepFn t.tree

@[simp]
theorem recRBT_empty {α : Type*} {ρ : Type*} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ) :
    recRBT base stepFn RBT.empty = base :=
  rfl

/-- Equation lemma for `recRBT` on a leaf tree. -/
@[simp]
theorem recRBT_leaf {α : Type*} {ρ : Type*} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ) :
    recRBT base stepFn ⟨.black, 0, [], .leaf⟩ = base :=
  rfl

/-- Equation lemma for `recRBT` on a red internal node. -/
@[simp]
theorem recRBT_red {α : Type*} {ρ : Type*} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ)
    {n : ℕ} {l₁ l₂ : List α} (t₁ : IRBT α .black n l₁) (a : α) (t₂ : IRBT α .black n l₂) :
    recRBT base stepFn ⟨.red, n, l₁ ++ a :: l₂, .red t₁ a t₂⟩ =
      stepFn ⟨.black, n, l₁, t₁⟩ (recRBT base stepFn ⟨.black, n, l₁, t₁⟩) a
        ⟨.black, n, l₂, t₂⟩ (recRBT base stepFn ⟨.black, n, l₂, t₂⟩) :=
  rfl

/-- Equation lemma for `recRBT` on a black internal node. -/
@[simp]
theorem recRBT_black {α : Type*} {ρ : Type*} (base : ρ)
    (stepFn : RBT α → ρ → α → RBT α → ρ → ρ)
    {y₁ y₂ : Color} {n : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n l₁) (a : α) (t₂ : IRBT α y₂ n l₂) :
    recRBT base stepFn ⟨.black, n + 1, l₁ ++ a :: l₂, .black t₁ a t₂⟩ =
      stepFn ⟨y₁, n, l₁, t₁⟩ (recRBT base stepFn ⟨y₁, n, l₁, t₁⟩) a
        ⟨y₂, n, l₂, t₂⟩ (recRBT base stepFn ⟨y₂, n, l₂, t₂⟩) :=
  rfl

end RBT

/-- Almost-right red-black tree (`arrbt_α` in `arXiv:2309.11056`, `code:arrbt`):
either a valid red-black tree (for any `leftColor`), or a single red-red violation between
a red root and its red right child (only permitted when `leftColor = .red`). -/
inductive ARRBT (α : Type*) : Color → ℕ → List α → Type _
  /-- A valid red-black tree of any root color `y` and black height `n`. -/
  | valid (leftColor : Color) {y : Color} {n : ℕ} {l : List α} :
      IRBT α y n l → ARRBT α leftColor n l
  /-- A red root with a black left child and a red right child (red-red violation on the right),
  only allowed when `leftColor = .red`. -/
  | violation {n : ℕ} {l₁ l₂ : List α} :
      IRBT α .black n l₁ → (a : α) → IRBT α .red n l₂ →
      ARRBT α .red n (l₁ ++ a :: l₂)

namespace ARRBT

/-- Transport an `ARRBT` along an equality of its in-order traversal index. -/
@[expose]
def castList {α : Type*} {y : Color} {n : ℕ} {l l' : List α} (h : l = l')
    (r : ARRBT α y n l) : ARRBT α y n l' :=
  h ▸ r

@[simp]
theorem castList_rfl {α : Type*} {y : Color} {n : ℕ} {l : List α} (r : ARRBT α y n l) :
    r.castList rfl = r :=
  rfl

/-- Predicate stating that an `ARRBT` is already a valid red-black tree (not a violation). -/
@[expose]
def IsValid {α : Type*} {y : Color} {n : ℕ} {l : List α} : ARRBT α y n l → Prop
  | .valid _ _ => True
  | .violation _ _ _ => False

/-- Any almost-right red-black tree with `leftColor = .black` is automatically valid. -/
theorem isValid_of_black {α : Type*} {n : ℕ} {l : List α} (r : ARRBT α .black n l) :
    r.IsValid := by
  cases r
  trivial

/-- Extract the underlying valid `IRBT` when `leftColor = .black`, witnessing `lem:left-black`. -/
@[expose]
def toValidOfBlack {α : Type*} {n : ℕ} {l : List α} :
    ARRBT α .black n l → Σ y : Color, IRBT α y n l
  | .valid _ t => ⟨_, t⟩

/-- Resolve a possible root red-red violation in an `ARRBT` by recoloring the root to black
(`alg:join`, `fig:join-violation`), yielding a valid `RBT` with the same elements and black height
either `n` (if valid) or `n + 1` (if a violation was recolored). -/
@[expose]
def resolve {α : Type*} {y : Color} {n : ℕ} {l : List α} : ARRBT α y n l → RBT α
  | .valid _ (y := y') t => ⟨y', n, l, t⟩
  | .violation t₁ a t₂ => ⟨.black, n + 1, _, .black t₁ a t₂⟩

/-- Resolving an `ARRBT` preserves its in-order traversal `l`. -/
@[simp]
theorem resolve_elements {α : Type*} {y : Color} {n : ℕ} {l : List α} (r : ARRBT α y n l) :
    r.resolve.elements = l := by
  cases r <;> rfl

/-- Resolving an `ARRBT` of black height `n` produces black height `n` or `n + 1`. -/
theorem resolve_bheight {α : Type*} {y : Color} {n : ℕ} {l : List α} (r : ARRBT α y n l) :
    r.resolve.bheight = n ∨ r.resolve.bheight = n + 1 := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

end ARRBT

/-- Symmetric almost-left red-black tree (`ALRBT`), dual to `ARRBT` for the symmetric
`JoinLeft` case (`n₁ < n₂`) of `alg:join`: either a valid red-black tree (for any `rightColor`),
or a single red-red violation between a red root and its red left child (only when
`rightColor = .red`). -/
inductive ALRBT (α : Type*) : Color → ℕ → List α → Type _
  /-- A valid red-black tree of any root color `y` and black height `n`. -/
  | valid (rightColor : Color) {y : Color} {n : ℕ} {l : List α} :
      IRBT α y n l → ALRBT α rightColor n l
  /-- A red root with a red left child and a black right child (red-red violation on the left),
  only allowed when `rightColor = .red`. -/
  | violation {n : ℕ} {l₁ l₂ : List α} :
      IRBT α .red n l₁ → (a : α) → IRBT α .black n l₂ →
      ALRBT α .red n (l₁ ++ a :: l₂)

namespace ALRBT

/-- Transport an `ALRBT` along an equality of its in-order traversal index. -/
@[expose]
def castList {α : Type*} {y : Color} {n : ℕ} {l l' : List α} (h : l = l')
    (r : ALRBT α y n l) : ALRBT α y n l' :=
  h ▸ r

@[simp]
theorem castList_rfl {α : Type*} {y : Color} {n : ℕ} {l : List α} (r : ALRBT α y n l) :
    r.castList rfl = r :=
  rfl

/-- Predicate stating that an `ALRBT` is already a valid red-black tree (not a violation). -/
@[expose]
def IsValid {α : Type*} {y : Color} {n : ℕ} {l : List α} : ALRBT α y n l → Prop
  | .valid _ _ => True
  | .violation _ _ _ => False

/-- Any almost-left red-black tree with `rightColor = .black` is automatically valid. -/
theorem isValid_of_black {α : Type*} {n : ℕ} {l : List α} (r : ALRBT α .black n l) :
    r.IsValid := by
  cases r
  trivial

/-- Extract the underlying valid `IRBT` when `rightColor = .black`. -/
@[expose]
def toValidOfBlack {α : Type*} {n : ℕ} {l : List α} :
    ALRBT α .black n l → Σ y : Color, IRBT α y n l
  | .valid _ t => ⟨_, t⟩

/-- Resolve a possible root red-red violation in an `ALRBT` by recoloring the root to black,
yielding a valid `RBT` with the same elements and black height `n` or `n + 1`. -/
@[expose]
def resolve {α : Type*} {y : Color} {n : ℕ} {l : List α} : ALRBT α y n l → RBT α
  | .valid _ (y := y') t => ⟨y', n, l, t⟩
  | .violation t₁ a t₂ => ⟨.black, n + 1, _, .black t₁ a t₂⟩

/-- Resolving an `ALRBT` preserves its in-order traversal `l`. -/
@[simp]
theorem resolve_elements {α : Type*} {y : Color} {n : ℕ} {l : List α} (r : ALRBT α y n l) :
    r.resolve.elements = l := by
  cases r <;> rfl

/-- Resolving an `ALRBT` of black height `n` produces black height `n` or `n + 1`. -/
theorem resolve_bheight {α : Type*} {y : Color} {n : ℕ} {l : List α} (r : ALRBT α y n l) :
    r.resolve.bheight = n ∨ r.resolve.bheight = n + 1 := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

end ALRBT

end Papers.arxiv_2309_11056
