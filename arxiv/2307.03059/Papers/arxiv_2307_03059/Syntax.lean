module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v2),
   https://arxiv.org/abs/2307.03059v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Basic
public import Mathlib.Data.Set.Basic

/-!
# Syntax, Classical Formulas, Structures, and Contexts

Syntactic foundations of classical non-associative non-commutative subexponential linear logic
($\mathsf{CacLL}_\Sigma$) from Section 2 of Eben Blaisdell, Max I. Kanovich, Stepan L. Kuznetsov,
Elaine Pimentel, and Andre Scedrov, *"Explorations in Subexponential non-associative
non-commutative Linear Logic (extended version)"* (`arXiv:2307.03059v2`). Proven under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.SubexpAxiom`: subexponential structural axioms
  $\mathcal{A} = \{\mathsf{C}, \mathsf{W}, \mathsf{A1}, \mathsf{A2}, \mathsf{E}\}$.
- `Papers.arxiv_2307_03059.SDML`: simply dependent multimodal linear logic signature
  $\Sigma = (I, \preccurlyeq, f)$ with upward-closed axiom assignment $f : I \to 2^{\mathcal{A}}$.
- `Papers.arxiv_2307_03059.ClassForm`, `ClassForm.neg`, `ClassForm.size`: classical formulas
  with involutive tight negation reversing $\otimes$ and $\parr$ and preserving $\oplus$ and
  $\with$.
- `Papers.arxiv_2307_03059.BinTree`, `Papers.arxiv_2307_03059.Struct`: non-empty binary tree
  structures and unit-quotiented structures (`Option (BinTree α)`).
- `Papers.arxiv_2307_03059.Ctx`, `Papers.arxiv_2307_03059.Ctx2`: single-hole and two-hole
  contexts with unit-erasing structure filling and mirror reversal.

## Source correspondence

- Section 2 (`def:sdmls`): `SubexpAxiom`, `SDML`, `SDML.mono`.
- Section 2 (`eq:gram`): `ClassForm`, `ClassForm.neg`, `ClassForm.neg_neg`.
- Section 2 (Structured sequents and contexts): `BinTree`, `Struct`, `Ctx`, `Ctx2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Subexponential Axioms and SDML Signatures -/

/-- Subexponential structural axioms $\mathcal{A} = \{\mathsf{C}, \mathsf{W}, \mathsf{A1},
\mathsf{A2}, \mathsf{E}\}$ licensing contraction, weakening, left associativity, right
associativity, and exchange. -/
inductive SubexpAxiom : Type
  | C
  | W
  | A1
  | A2
  | E
  deriving DecidableEq, Repr

/-- Simply dependent multimodal linear logic ($\mathsf{SDML}$) signature over a preordered label
type `I`, assigning to each label `i` an upward-closed set `f i` of structural axioms. -/
@[ext]
structure SDML (I : Type*) [Preorder I] where
  /-- Structural axioms licensed by subexponential label `i`. -/
  f : I → Set SubexpAxiom
  /-- Upward closure of axiom assignments along the label preorder. -/
  mono : ∀ {i j : I}, i ≤ j → f i ⊆ f j

/-- Constant `SDML` signature assigning the same axiom set `S` to every label. -/
def SDML.const (I : Type*) [Preorder I] (S : Set SubexpAxiom) : SDML I where
  f := fun _ => S
  mono := fun _ _ hx => hx

@[simp] theorem SDML.const_f {I : Type*} [Preorder I] (S : Set SubexpAxiom) (i : I) :
    (SDML.const I S).f i = S := by rfl

instance : Inhabited (SDML Unit) where
  default := SDML.const Unit ∅

/-- Membership in `sig.f` is upward closed along the label preorder. -/
theorem SDML.mono_mem {I : Type*} [Preorder I] (sig : SDML I) {i j : I} {ax : SubexpAxiom}
    (hij : i ≤ j) (hax : ax ∈ sig.f i) : ax ∈ sig.f j :=
  sig.mono hij hax

/-! ### Classical Formulas and Tight Negation -/

/-- Formulas of classical non-associative non-commutative subexponential linear logic
($\mathsf{CacLL}_\Sigma$) with label type `I` and atomic proposition type `At`. -/
inductive ClassForm (I At : Type*) : Type _
  | atom (p : At) : ClassForm I At
  | coatom (p : At) : ClassForm I At
  | tensor (F G : ClassForm I At) : ClassForm I At
  | one : ClassForm I At
  | parr (F G : ClassForm I At) : ClassForm I At
  | bot : ClassForm I At
  | oplus (F G : ClassForm I At) : ClassForm I At
  | zero : ClassForm I At
  | amp (F G : ClassForm I At) : ClassForm I At
  | top : ClassForm I At
  | bang (i : I) (F : ClassForm I At) : ClassForm I At
  | quest (i : I) (F : ClassForm I At) : ClassForm I At
  deriving DecidableEq, Repr

namespace ClassForm

variable {I At : Type*}

/-- Involutive tight negation `F⊥`, pushing negation inward to atomic literals and reversing
multiplicative connectives (`(F ⊗ G)⊥ = G⊥ ⅋ F⊥` and `(F ⅋ G)⊥ = G⊥ ⊗ F⊥`) while preserving the
order of additive connectives. -/
def neg : ClassForm I At → ClassForm I At
  | atom p => coatom p
  | coatom p => atom p
  | tensor F G => parr (neg G) (neg F)
  | one => bot
  | parr F G => tensor (neg G) (neg F)
  | bot => one
  | oplus F G => amp (neg F) (neg G)
  | zero => top
  | amp F G => oplus (neg F) (neg G)
  | top => zero
  | bang i F => quest i (neg F)
  | quest i F => bang i (neg F)

@[simp] theorem neg_atom (p : At) : (atom p : ClassForm I At).neg = coatom p := by rfl
@[simp] theorem neg_coatom (p : At) : (coatom p : ClassForm I At).neg = atom p := by rfl
@[simp] theorem neg_tensor (F G : ClassForm I At) : (tensor F G).neg = parr G.neg F.neg := by rfl
@[simp] theorem neg_one : (one : ClassForm I At).neg = bot := by rfl
@[simp] theorem neg_parr (F G : ClassForm I At) : (parr F G).neg = tensor G.neg F.neg := by rfl
@[simp] theorem neg_bot : (bot : ClassForm I At).neg = one := by rfl
@[simp] theorem neg_oplus (F G : ClassForm I At) : (oplus F G).neg = amp F.neg G.neg := by rfl
@[simp] theorem neg_zero : (zero : ClassForm I At).neg = top := by rfl
@[simp] theorem neg_amp (F G : ClassForm I At) : (amp F G).neg = oplus F.neg G.neg := by rfl
@[simp] theorem neg_top : (top : ClassForm I At).neg = zero := by rfl
@[simp] theorem neg_bang (i : I) (F : ClassForm I At) : (bang i F).neg = quest i F.neg := by rfl
@[simp] theorem neg_quest (i : I) (F : ClassForm I At) : (quest i F).neg = bang i F.neg := by rfl

/-- Syntactic complexity (connective/literal count) of a classical formula. -/
def size : ClassForm I At → ℕ
  | atom _ => 1
  | coatom _ => 1
  | tensor F G => F.size + G.size + 1
  | one => 1
  | parr F G => F.size + G.size + 1
  | bot => 1
  | oplus F G => F.size + G.size + 1
  | zero => 1
  | amp F G => F.size + G.size + 1
  | top => 1
  | bang _ F => F.size + 1
  | quest _ F => F.size + 1

@[simp] theorem size_atom (p : At) : (atom p : ClassForm I At).size = 1 := by rfl
@[simp] theorem size_coatom (p : At) : (coatom p : ClassForm I At).size = 1 := by rfl
@[simp] theorem size_tensor (F G : ClassForm I At) :
    (tensor F G).size = F.size + G.size + 1 := by rfl
@[simp] theorem size_one : (one : ClassForm I At).size = 1 := by rfl
@[simp] theorem size_parr (F G : ClassForm I At) :
    (parr F G).size = F.size + G.size + 1 := by rfl
@[simp] theorem size_bot : (bot : ClassForm I At).size = 1 := by rfl
@[simp] theorem size_oplus (F G : ClassForm I At) :
    (oplus F G).size = F.size + G.size + 1 := by rfl
@[simp] theorem size_zero : (zero : ClassForm I At).size = 1 := by rfl
@[simp] theorem size_amp (F G : ClassForm I At) :
    (amp F G).size = F.size + G.size + 1 := by rfl
@[simp] theorem size_top : (top : ClassForm I At).size = 1 := by rfl
@[simp] theorem size_bang (i : I) (F : ClassForm I At) : (bang i F).size = F.size + 1 := by rfl
@[simp] theorem size_quest (i : I) (F : ClassForm I At) : (quest i F).size = F.size + 1 := by rfl

@[simp] theorem neg_neg (F : ClassForm I At) : F.neg.neg = F := by
  induction F <;> simp [*]

@[simp] theorem neg_inj {F G : ClassForm I At} : F.neg = G.neg ↔ F = G :=
  ⟨fun h => by have h' := congrArg neg h; simpa using h', fun h => h ▸ rfl⟩

theorem neg_eq_iff_eq_neg {F G : ClassForm I At} : F.neg = G ↔ F = G.neg := by
  constructor <;> rintro rfl <;> simp

@[simp] theorem size_pos (F : ClassForm I At) : 0 < F.size := by
  cases F <;> simp

@[simp] theorem size_neg (F : ClassForm I At) : F.neg.size = F.size := by
  induction F <;> simp [*] <;> omega

end ClassForm

/-! ### Non-Empty Binary Tree Structures and Unit-Quotiented Structures -/

/-- Non-empty rooted binary trees with leaves labelled by `α`, representing non-empty structured
sequents `(Γ, Δ)` in $\mathsf{CacLL}_\Sigma$. -/
inductive BinTree (α : Type*) : Type _
  | leaf (a : α) : BinTree α
  | node (l r : BinTree α) : BinTree α
  deriving DecidableEq, Repr

namespace BinTree

variable {α β γ : Type*}

/-- Map a function across all leaves of a binary tree. -/
def map (f : α → β) : BinTree α → BinTree β
  | leaf a => leaf (f a)
  | node l r => node (l.map f) (r.map f)

/-- Mirror reversal of a binary tree, swapping left and right subtrees recursively. -/
def rev : BinTree α → BinTree α
  | leaf a => leaf a
  | node l r => node r.rev l.rev

/-- Left-to-right list of leaves of a binary tree. -/
def leaves : BinTree α → List α
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-- Number of leaves of a binary tree. -/
def leafCount : BinTree α → ℕ
  | leaf _ => 1
  | node l r => l.leafCount + r.leafCount

@[simp] theorem map_leaf (f : α → β) (a : α) : (leaf a).map f = leaf (f a) := by rfl
@[simp] theorem map_node (f : α → β) (l r : BinTree α) :
    (node l r).map f = node (l.map f) (r.map f) := by rfl
@[simp] theorem rev_leaf (a : α) : (leaf a).rev = leaf a := by rfl
@[simp] theorem rev_node (l r : BinTree α) : (node l r).rev = node r.rev l.rev := by rfl
@[simp] theorem leaves_leaf (a : α) : (leaf a).leaves = [a] := by rfl
@[simp] theorem leaves_node (l r : BinTree α) :
    (node l r).leaves = l.leaves ++ r.leaves := by rfl
@[simp] theorem leafCount_leaf (a : α) : (leaf a).leafCount = 1 := by rfl
@[simp] theorem leafCount_node (l r : BinTree α) :
    (node l r).leafCount = l.leafCount + r.leafCount := by rfl

@[simp] theorem map_id (t : BinTree α) : t.map id = t := by induction t <;> simp [*]
@[simp] theorem map_map (g : β → γ) (f : α → β) (t : BinTree α) :
    (t.map f).map g = t.map (fun x => g (f x)) := by induction t <;> simp [*]
@[simp] theorem rev_rev (t : BinTree α) : t.rev.rev = t := by induction t <;> simp [*]
@[simp] theorem rev_inj {t₁ t₂ : BinTree α} : t₁.rev = t₂.rev ↔ t₁ = t₂ :=
  ⟨fun h => by have h' := congrArg rev h; simpa using h', fun h => h ▸ rfl⟩
@[simp] theorem map_rev (f : α → β) (t : BinTree α) : t.rev.map f = (t.map f).rev := by
  induction t <;> simp [*]
@[simp] theorem leaves_rev (t : BinTree α) : t.rev.leaves = t.leaves.reverse := by
  induction t <;> simp [List.reverse_append, *]
@[simp] theorem leaves_map (f : α → β) (t : BinTree α) : (t.map f).leaves = t.leaves.map f := by
  induction t <;> simp [*]
@[simp] theorem length_leaves (t : BinTree α) : t.leaves.length = t.leafCount := by
  induction t <;> simp [*]
@[simp] theorem leafCount_rev (t : BinTree α) : t.rev.leafCount = t.leafCount := by
  induction t <;> simp [Nat.add_comm, *]
@[simp] theorem leafCount_map (f : α → β) (t : BinTree α) : (t.map f).leafCount = t.leafCount := by
  induction t <;> simp [*]
@[simp] theorem leafCount_pos (t : BinTree α) : 0 < t.leafCount := by
  induction t <;> simp; omega
theorem leaves_ne_nil (t : BinTree α) : t.leaves ≠ [] := by
  induction t with
  | leaf a => simp
  | node l r ihl _ => exact List.append_ne_nil_of_left_ne_nil ihl r.leaves

end BinTree

/-- Possibly empty structures `Struct α := Option (BinTree α)`, quotienting out empty
substructures `(∅, Γ) = Γ = (Γ, ∅)` via `Struct.merge`. -/
abbrev Struct (α : Type*) := Option (BinTree α)

namespace Struct

variable {α β : Type*}

/-- Empty structure $\varnothing$. -/
def empty : Struct α := none

/-- Singleton structure containing a single leaf `a`. -/
def single (a : α) : Struct α := some (.leaf a)

/-- Pairing `(Γ, Δ)` on structures, eliminating empty units `none`. -/
def merge : Struct α → Struct α → Struct α
  | none, s => s
  | some l, none => some l
  | some l, some r => some (.node l r)

/-- Pair a possibly empty left structure with a non-empty right tree. -/
def mergeRight : Struct α → BinTree α → BinTree α
  | none, r => r
  | some l, r => .node l r

/-- Pair a non-empty left tree with a possibly empty right structure. -/
def mergeLeft : BinTree α → Struct α → BinTree α
  | l, none => l
  | l, some r => .node l r

/-- Mirror reversal of a structure. -/
def rev : Struct α → Struct α
  | none => none
  | some t => some t.rev

/-- Map a function across all leaves of a structure. -/
def map (f : α → β) : Struct α → Struct β
  | none => none
  | some t => some (t.map f)

/-- Left-to-right list of leaves of a structure. -/
def leaves : Struct α → List α
  | none => []
  | some t => t.leaves

/-- Number of leaves of a structure (`0` for the empty structure). -/
def leafCount : Struct α → ℕ
  | none => 0
  | some t => t.leafCount

@[simp] theorem merge_empty_left (s : Struct α) : merge empty s = s := by rfl
@[simp] theorem merge_none_left (s : Struct α) : merge none s = s := by rfl
@[simp] theorem merge_empty_right (s : Struct α) : merge s empty = s := by cases s <;> rfl
@[simp] theorem merge_none_right (s : Struct α) : merge s none = s := by cases s <;> rfl
@[simp] theorem merge_some_some (l r : BinTree α) :
    merge (some l) (some r) = some (.node l r) := by rfl
@[simp] theorem some_mergeRight (s : Struct α) (r : BinTree α) :
    some (mergeRight s r) = merge s (some r) := by cases s <;> rfl
@[simp] theorem some_mergeLeft (l : BinTree α) (s : Struct α) :
    some (mergeLeft l s) = merge (some l) s := by cases s <;> rfl
@[simp] theorem mergeRight_empty (r : BinTree α) : mergeRight empty r = r := by rfl
@[simp] theorem mergeRight_none (r : BinTree α) : mergeRight none r = r := by rfl
@[simp] theorem mergeRight_some (l r : BinTree α) : mergeRight (some l) r = .node l r := by rfl
@[simp] theorem mergeLeft_empty (l : BinTree α) : mergeLeft l empty = l := by rfl
@[simp] theorem mergeLeft_none (l : BinTree α) : mergeLeft l none = l := by rfl
@[simp] theorem mergeLeft_some (l r : BinTree α) : mergeLeft l (some r) = .node l r := by rfl
@[simp] theorem rev_empty : rev (empty : Struct α) = empty := by rfl
@[simp] theorem rev_none : rev (none : Struct α) = none := by rfl
@[simp] theorem rev_some (t : BinTree α) : rev (some t) = some t.rev := by rfl
@[simp] theorem rev_single (a : α) : rev (single a) = single a := by rfl
@[simp] theorem rev_rev (s : Struct α) : rev (rev s) = s := by cases s <;> simp
@[simp] theorem rev_merge (s₁ s₂ : Struct α) :
    rev (merge s₁ s₂) = merge (rev s₂) (rev s₁) := by cases s₁ <;> cases s₂ <;> rfl
@[simp] theorem map_empty (f : α → β) : map f (empty : Struct α) = empty := by rfl
@[simp] theorem map_none (f : α → β) : map f (none : Struct α) = none := by rfl
@[simp] theorem map_some (f : α → β) (t : BinTree α) :
    map f (some t) = some (t.map f) := by rfl
@[simp] theorem map_single (f : α → β) (a : α) : map f (single a) = single (f a) := by rfl
@[simp] theorem map_merge (f : α → β) (s₁ s₂ : Struct α) :
    map f (merge s₁ s₂) = merge (map f s₁) (map f s₂) := by cases s₁ <;> cases s₂ <;> rfl
@[simp] theorem map_rev (f : α → β) (s : Struct α) : map f (rev s) = rev (map f s) := by
  cases s <;> simp
@[simp] theorem leaves_empty : leaves (empty : Struct α) = [] := by rfl
@[simp] theorem leaves_none : leaves (none : Struct α) = [] := by rfl
@[simp] theorem leaves_some (t : BinTree α) : leaves (some t) = t.leaves := by rfl
@[simp] theorem leaves_single (a : α) : leaves (single a) = [a] := by rfl
@[simp] theorem leaves_merge (s₁ s₂ : Struct α) :
    leaves (merge s₁ s₂) = leaves s₁ ++ leaves s₂ := by cases s₁ <;> cases s₂ <;> simp
@[simp] theorem leaves_rev (s : Struct α) : leaves (rev s) = (leaves s).reverse := by
  cases s <;> simp
@[simp] theorem leaves_map (f : α → β) (s : Struct α) :
    leaves (map f s) = (leaves s).map f := by cases s <;> simp
@[simp] theorem leafCount_empty : leafCount (empty : Struct α) = 0 := by rfl
@[simp] theorem leafCount_none : leafCount (none : Struct α) = 0 := by rfl
@[simp] theorem leafCount_some (t : BinTree α) : leafCount (some t) = t.leafCount := by rfl
@[simp] theorem leafCount_single (a : α) : leafCount (single a) = 1 := by rfl
@[simp] theorem leafCount_merge (s₁ s₂ : Struct α) :
    leafCount (merge s₁ s₂) = leafCount s₁ + leafCount s₂ := by cases s₁ <;> cases s₂ <;> simp
@[simp] theorem leafCount_rev (s : Struct α) : leafCount (rev s) = leafCount s := by
  cases s <;> simp
@[simp] theorem leafCount_map (f : α → β) (s : Struct α) :
    leafCount (map f s) = leafCount s := by cases s <;> simp
@[simp] theorem length_leaves (s : Struct α) : (leaves s).length = leafCount s := by
  cases s <;> simp
@[simp] theorem merge_eq_none_iff (s₁ s₂ : Struct α) :
    merge s₁ s₂ = none ↔ s₁ = none ∧ s₂ = none := by cases s₁ <;> cases s₂ <;> simp
@[simp] theorem leafCount_eq_zero_iff (s : Struct α) : leafCount s = 0 ↔ s = none := by
  cases s with
  | none => simp
  | some t => simp [Nat.ne_of_gt]

end Struct

/-! ### Single-Hole and Two-Hole Contexts -/

/-- Single-hole context $\Gamma\{\cdot\}$ in a non-empty binary tree. -/
inductive Ctx (α : Type*) : Type _
  | hole : Ctx α
  | left (c : Ctx α) (r : BinTree α) : Ctx α
  | right (l : BinTree α) (c : Ctx α) : Ctx α
  deriving DecidableEq, Repr

namespace Ctx

variable {α β : Type*}

/-- Plug a non-empty tree `t` into the hole of `c`, yielding `c{t}`. -/
def fill : Ctx α → BinTree α → BinTree α
  | hole, t => t
  | left c r, t => .node (c.fill t) r
  | right l c, t => .node l (c.fill t)

/-- Plug a possibly empty structure `s` into the hole of `c`, erasing empty units. -/
def fillStruct : Ctx α → Struct α → Struct α
  | hole, s => s
  | left c r, s => Struct.merge (c.fillStruct s) (some r)
  | right l c, s => Struct.merge (some l) (c.fillStruct s)

/-- Plug the empty structure $\varnothing$ into a non-trivial context `c ≠ .hole`, yielding the
non-empty tree `Γ{∅}` used in rules such as `⊥` and `?W`. -/
def fillEmpty : (c : Ctx α) → c ≠ hole → BinTree α
  | hole, h => absurd rfl h
  | left c r, _ => Struct.mergeRight (c.fillStruct none) r
  | right l c, _ => Struct.mergeLeft l (c.fillStruct none)

/-- Context composition `c₁.comp c₂`, plugging `c₂` into the hole of `c₁`. -/
def comp : Ctx α → Ctx α → Ctx α
  | hole, c₂ => c₂
  | left c₁ r, c₂ => left (c₁.comp c₂) r
  | right l c₁, c₂ => right l (c₁.comp c₂)

/-- Mirror reversal of a single-hole context. -/
def rev : Ctx α → Ctx α
  | hole => hole
  | left c r => right r.rev c.rev
  | right l c => left c.rev l.rev

/-- Map a function across all non-hole leaves of a context. -/
def map (f : α → β) : Ctx α → Ctx β
  | hole => hole
  | left c r => left (c.map f) (r.map f)
  | right l c => right (l.map f) (c.map f)

@[simp] theorem fill_hole (t : BinTree α) : (hole : Ctx α).fill t = t := by rfl
@[simp] theorem fill_left (c : Ctx α) (r t : BinTree α) :
    (left c r).fill t = .node (c.fill t) r := by rfl
@[simp] theorem fill_right (l : BinTree α) (c : Ctx α) (t : BinTree α) :
    (right l c).fill t = .node l (c.fill t) := by rfl
@[simp] theorem fillStruct_hole (s : Struct α) : (hole : Ctx α).fillStruct s = s := by rfl
@[simp] theorem fillStruct_left (c : Ctx α) (r : BinTree α) (s : Struct α) :
    (left c r).fillStruct s = Struct.merge (c.fillStruct s) (some r) := by rfl
@[simp] theorem fillStruct_right (l : BinTree α) (c : Ctx α) (s : Struct α) :
    (right l c).fillStruct s = Struct.merge (some l) (c.fillStruct s) := by rfl
@[simp] theorem fillStruct_some (c : Ctx α) (t : BinTree α) :
    c.fillStruct (some t) = some (c.fill t) := by induction c <;> simp [*]
@[simp] theorem fillStruct_ne_hole {c : Ctx α} (hc : c ≠ hole) :
    c.fillStruct none = some (c.fillEmpty hc) := by
  cases c with
  | hole => exact absurd rfl hc
  | left c r => simp [fillEmpty]
  | right l c => simp [fillEmpty]
@[simp] theorem fillStruct_eq_none_iff (c : Ctx α) (s : Struct α) :
    c.fillStruct s = none ↔ c = hole ∧ s = none := by cases c <;> simp
theorem fillStruct_ne_none_of_ne_hole {c : Ctx α} (hc : c ≠ hole) (s : Struct α) :
    c.fillStruct s ≠ none := by simp [hc]
@[simp] theorem comp_hole (c : Ctx α) : c.comp hole = c := by induction c <;> simp [comp, *]
@[simp] theorem hole_comp (c : Ctx α) : (hole : Ctx α).comp c = c := by rfl
@[simp] theorem comp_left (c₁ : Ctx α) (r : BinTree α) (c₂ : Ctx α) :
    (left c₁ r).comp c₂ = left (c₁.comp c₂) r := by rfl
@[simp] theorem comp_right (l : BinTree α) (c₁ c₂ : Ctx α) :
    (right l c₁).comp c₂ = right l (c₁.comp c₂) := by rfl
theorem comp_assoc (c₁ c₂ c₃ : Ctx α) : (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₁ <;> simp [*]
@[simp] theorem fill_comp (c₁ c₂ : Ctx α) (t : BinTree α) :
    (c₁.comp c₂).fill t = c₁.fill (c₂.fill t) := by induction c₁ <;> simp [*]
@[simp] theorem fillStruct_comp (c₁ c₂ : Ctx α) (s : Struct α) :
    (c₁.comp c₂).fillStruct s = c₁.fillStruct (c₂.fillStruct s) := by
  induction c₁ <;> simp [comp, *]
@[simp] theorem comp_eq_hole_iff (c₁ c₂ : Ctx α) :
    c₁.comp c₂ = hole ↔ c₁ = hole ∧ c₂ = hole := by cases c₁ <;> simp [comp]
@[simp] theorem rev_hole : (hole : Ctx α).rev = hole := by rfl
@[simp] theorem rev_left (c : Ctx α) (r : BinTree α) :
    (left c r).rev = right r.rev c.rev := by rfl
@[simp] theorem rev_right (l : BinTree α) (c : Ctx α) :
    (right l c).rev = left c.rev l.rev := by rfl
@[simp] theorem rev_rev (c : Ctx α) : c.rev.rev = c := by induction c <;> simp [*]
@[simp] theorem rev_eq_hole_iff (c : Ctx α) : c.rev = hole ↔ c = hole := by
  cases c <;> simp
@[simp] theorem rev_fill (c : Ctx α) (t : BinTree α) : c.rev.fill t.rev = (c.fill t).rev := by
  induction c <;> simp [*]
@[simp] theorem rev_fillStruct (c : Ctx α) (s : Struct α) :
    c.rev.fillStruct (Struct.rev s) = Struct.rev (c.fillStruct s) := by
  induction c <;> simp [*]
theorem rev_fillEmpty {c : Ctx α} (hc : c ≠ hole) :
    c.rev.fillEmpty (by simpa using hc) = (c.fillEmpty hc).rev := by
  have h1 : some (c.rev.fillEmpty (by simpa using hc)) = some (c.fillEmpty hc).rev := by
    rw [← fillStruct_ne_hole (by simpa using hc), ← Struct.rev_none, rev_fillStruct,
      fillStruct_ne_hole hc]
    rfl
  exact Option.some.inj h1
@[simp] theorem rev_comp (c₁ c₂ : Ctx α) : (c₁.comp c₂).rev = c₁.rev.comp c₂.rev := by
  induction c₁ <;> simp [comp, *]
@[simp] theorem map_hole (f : α → β) : (hole : Ctx α).map f = hole := by rfl
@[simp] theorem map_left (f : α → β) (c : Ctx α) (r : BinTree α) :
    (left c r).map f = left (c.map f) (r.map f) := by rfl
@[simp] theorem map_right (f : α → β) (l : BinTree α) (c : Ctx α) :
    (right l c).map f = right (l.map f) (c.map f) := by rfl
@[simp] theorem map_fill (f : α → β) (c : Ctx α) (t : BinTree α) :
    (c.fill t).map f = (c.map f).fill (t.map f) := by
  induction c <;> simp [*]
@[simp] theorem map_fillStruct (f : α → β) (c : Ctx α) (s : Struct α) :
    Struct.map f (c.fillStruct s) = (c.map f).fillStruct (Struct.map f s) := by
  induction c <;> simp [*]
@[simp] theorem map_rev (f : α → β) (c : Ctx α) : c.rev.map f = (c.map f).rev := by
  induction c <;> simp [*]
@[simp] theorem map_comp (f : α → β) (c₁ c₂ : Ctx α) :
    (c₁.comp c₂).map f = (c₁.map f).comp (c₂.map f) := by induction c₁ <;> simp [comp, *]
@[simp] theorem map_eq_hole_iff (f : α → β) (c : Ctx α) : c.map f = hole ↔ c = hole := by
  cases c <;> simp

end Ctx

/-- Two-hole context $\Gamma\{\cdot_1\}\{\cdot_2\}$ in a non-empty binary tree, split at the
lowest common ancestor of the two holes into `leftRight outer c₁ c₂` (hole 1 in `c₁` on the left,
hole 2 in `c₂` on the right) and `rightLeft outer c₂ c₁` (hole 2 in `c₂` on the left, hole 1 in
`c₁` on the right). -/
inductive Ctx2 (α : Type*) : Type _
  | leftRight (outer c₁ c₂ : Ctx α) : Ctx2 α
  | rightLeft (outer c₂ c₁ : Ctx α) : Ctx2 α
  deriving DecidableEq, Repr

namespace Ctx2

variable {α β : Type*}

/-- Fill hole 1 with a non-empty tree `t`, leaving a single-hole context for hole 2. -/
def fill1 : Ctx2 α → BinTree α → Ctx α
  | leftRight outer c₁ c₂, t => outer.comp (.right (c₁.fill t) c₂)
  | rightLeft outer c₂ c₁, t => outer.comp (.left c₂ (c₁.fill t))

/-- Fill hole 2 with a non-empty tree `u`, leaving a single-hole context for hole 1. -/
def fill2 : Ctx2 α → BinTree α → Ctx α
  | leftRight outer c₁ c₂, u => outer.comp (.left c₁ (c₂.fill u))
  | rightLeft outer c₂ c₁, u => outer.comp (.right (c₂.fill u) c₁)

/-- Fill hole 1 with a possibly empty structure `s`, leaving a single-hole context for hole 2. -/
def fill1Struct : Ctx2 α → Struct α → Ctx α
  | leftRight outer c₁ c₂, s =>
    match c₁.fillStruct s with
    | none => outer.comp c₂
    | some l => outer.comp (.right l c₂)
  | rightLeft outer c₂ c₁, s =>
    match c₁.fillStruct s with
    | none => outer.comp c₂
    | some r => outer.comp (.left c₂ r)

/-- Fill hole 2 with a possibly empty structure `s`, leaving a single-hole context for hole 1. -/
def fill2Struct : Ctx2 α → Struct α → Ctx α
  | leftRight outer c₁ c₂, s =>
    match c₂.fillStruct s with
    | none => outer.comp c₁
    | some r => outer.comp (.left c₁ r)
  | rightLeft outer c₂ c₁, s =>
    match c₂.fillStruct s with
    | none => outer.comp c₁
    | some l => outer.comp (.right l c₁)

/-- Mirror reversal of a two-hole context. -/
def rev : Ctx2 α → Ctx2 α
  | leftRight outer c₁ c₂ => rightLeft outer.rev c₂.rev c₁.rev
  | rightLeft outer c₂ c₁ => leftRight outer.rev c₁.rev c₂.rev

/-- Map a function across all non-hole leaves of a two-hole context. -/
def map (f : α → β) : Ctx2 α → Ctx2 β
  | leftRight outer c₁ c₂ => leftRight (outer.map f) (c₁.map f) (c₂.map f)
  | rightLeft outer c₂ c₁ => rightLeft (outer.map f) (c₂.map f) (c₁.map f)

@[simp] theorem fill1_leftRight (outer c₁ c₂ : Ctx α) (t : BinTree α) :
    (leftRight outer c₁ c₂).fill1 t = outer.comp (.right (c₁.fill t) c₂) := by rfl
@[simp] theorem fill1_rightLeft (outer c₂ c₁ : Ctx α) (t : BinTree α) :
    (rightLeft outer c₂ c₁).fill1 t = outer.comp (.left c₂ (c₁.fill t)) := by rfl
@[simp] theorem fill2_leftRight (outer c₁ c₂ : Ctx α) (u : BinTree α) :
    (leftRight outer c₁ c₂).fill2 u = outer.comp (.left c₁ (c₂.fill u)) := by rfl
@[simp] theorem fill2_rightLeft (outer c₂ c₁ : Ctx α) (u : BinTree α) :
    (rightLeft outer c₂ c₁).fill2 u = outer.comp (.right (c₂.fill u) c₁) := by rfl
theorem fill1Struct_leftRight (outer c₁ c₂ : Ctx α) (s : Struct α) :
    (leftRight outer c₁ c₂).fill1Struct s =
      match c₁.fillStruct s with
      | none => outer.comp c₂
      | some l => outer.comp (.right l c₂) := by rfl
theorem fill1Struct_rightLeft (outer c₂ c₁ : Ctx α) (s : Struct α) :
    (rightLeft outer c₂ c₁).fill1Struct s =
      match c₁.fillStruct s with
      | none => outer.comp c₂
      | some r => outer.comp (.left c₂ r) := by rfl
theorem fill2Struct_leftRight (outer c₁ c₂ : Ctx α) (s : Struct α) :
    (leftRight outer c₁ c₂).fill2Struct s =
      match c₂.fillStruct s with
      | none => outer.comp c₁
      | some r => outer.comp (.left c₁ r) := by rfl
theorem fill2Struct_rightLeft (outer c₂ c₁ : Ctx α) (s : Struct α) :
    (rightLeft outer c₂ c₁).fill2Struct s =
      match c₂.fillStruct s with
      | none => outer.comp c₁
      | some l => outer.comp (.right l c₁) := by rfl

/-- Commutativity of plugging the two holes of a `Ctx2`:
`(x.fill1 t).fill u = (x.fill2 u).fill t`. -/
theorem fill1_fill2 (x : Ctx2 α) (t u : BinTree α) :
    (x.fill1 t).fill u = (x.fill2 u).fill t := by
  cases x <;> simp

@[simp] theorem fill1Struct_some (x : Ctx2 α) (t : BinTree α) :
    x.fill1Struct (some t) = x.fill1 t := by
  cases x <;> simp [fill1Struct]

@[simp] theorem fill2Struct_some (x : Ctx2 α) (u : BinTree α) :
    x.fill2Struct (some u) = x.fill2 u := by
  cases x <;> simp [fill2Struct]

theorem fill1Struct_none_fill (x : Ctx2 α) (u : BinTree α) :
    some ((x.fill1Struct none).fill u) = (x.fill2 u).fillStruct none := by
  cases x with
  | leftRight outer c₁ c₂ =>
    cases h : c₁.fillStruct none <;>
      simp only [fill1Struct, fill2_leftRight, Ctx.fillStruct_comp, Ctx.fillStruct_left,
        Ctx.fillStruct_some, Ctx.fill_comp, Ctx.fill_right, h, Struct.merge_none_left,
        Struct.merge_some_some]
  | rightLeft outer c₂ c₁ =>
    cases h : c₁.fillStruct none <;>
      simp only [fill1Struct, fill2_rightLeft, Ctx.fillStruct_comp, Ctx.fillStruct_right,
        Ctx.fillStruct_some, Ctx.fill_comp, Ctx.fill_left, h, Struct.merge_none_right,
        Struct.merge_some_some]

theorem fill2Struct_none_fill (x : Ctx2 α) (t : BinTree α) :
    some ((x.fill2Struct none).fill t) = (x.fill1 t).fillStruct none := by
  cases x with
  | leftRight outer c₁ c₂ =>
    cases h : c₂.fillStruct none <;>
      simp only [fill2Struct, fill1_leftRight, Ctx.fillStruct_comp, Ctx.fillStruct_right,
        Ctx.fillStruct_some, Ctx.fill_comp, Ctx.fill_left, h, Struct.merge_none_right,
        Struct.merge_some_some]
  | rightLeft outer c₂ c₁ =>
    cases h : c₂.fillStruct none <;>
      simp only [fill2Struct, fill1_rightLeft, Ctx.fillStruct_comp, Ctx.fillStruct_left,
        Ctx.fillStruct_some, Ctx.fill_comp, Ctx.fill_right, h, Struct.merge_none_left,
        Struct.merge_some_some]

@[simp] theorem fillStruct_none_fill2 (x : Ctx2 α) (u : BinTree α) :
    (x.fill2 u).fillStruct none = some ((x.fill1Struct none).fill u) :=
  (fill1Struct_none_fill x u).symm
@[simp] theorem fillStruct_none_fill1 (x : Ctx2 α) (t : BinTree α) :
    (x.fill1 t).fillStruct none = some ((x.fill2Struct none).fill t) :=
  (fill2Struct_none_fill x t).symm
theorem fill1_ne_hole (x : Ctx2 α) (t : BinTree α) : x.fill1 t ≠ .hole := by
  cases x <;> simp
theorem fill2_ne_hole (x : Ctx2 α) (u : BinTree α) : x.fill2 u ≠ .hole := by
  cases x <;> simp
theorem fillEmpty_fill2 (x : Ctx2 α) (u : BinTree α) :
    (x.fill2 u).fillEmpty (x.fill2_ne_hole u) = (x.fill1Struct none).fill u := by
  have h : some ((x.fill2 u).fillEmpty (x.fill2_ne_hole u)) =
      some ((x.fill1Struct none).fill u) := by
    rw [← Ctx.fillStruct_ne_hole (x.fill2_ne_hole u), ← fill1Struct_none_fill]
  exact Option.some.inj h
theorem fillEmpty_fill1 (x : Ctx2 α) (t : BinTree α) :
    (x.fill1 t).fillEmpty (x.fill1_ne_hole t) = (x.fill2Struct none).fill t := by
  have h : some ((x.fill1 t).fillEmpty (x.fill1_ne_hole t)) =
      some ((x.fill2Struct none).fill t) := by
    rw [← Ctx.fillStruct_ne_hole (x.fill1_ne_hole t), ← fill2Struct_none_fill]
  exact Option.some.inj h
@[simp] theorem rev_rev (x : Ctx2 α) : x.rev.rev = x := by cases x <;> simp [rev]
@[simp] theorem rev_fill1 (x : Ctx2 α) (t : BinTree α) :
    x.rev.fill1 t.rev = (x.fill1 t).rev := by cases x <;> simp [rev]
@[simp] theorem rev_fill2 (x : Ctx2 α) (u : BinTree α) :
    x.rev.fill2 u.rev = (x.fill2 u).rev := by cases x <;> simp [rev]
@[simp] theorem rev_fill1Struct (x : Ctx2 α) (s : Struct α) :
    x.rev.fill1Struct (Struct.rev s) = (x.fill1Struct s).rev := by
  cases x with
  | leftRight outer c₁ c₂ =>
    simp only [rev, fill1Struct, Ctx.rev_fillStruct]
    cases c₁.fillStruct s <;> simp
  | rightLeft outer c₂ c₁ =>
    simp only [rev, fill1Struct, Ctx.rev_fillStruct]
    cases c₁.fillStruct s <;> simp
@[simp] theorem rev_fill2Struct (x : Ctx2 α) (s : Struct α) :
    x.rev.fill2Struct (Struct.rev s) = (x.fill2Struct s).rev := by
  cases x with
  | leftRight outer c₁ c₂ =>
    simp only [rev, fill2Struct, Ctx.rev_fillStruct]
    cases c₂.fillStruct s <;> simp
  | rightLeft outer c₂ c₁ =>
    simp only [rev, fill2Struct, Ctx.rev_fillStruct]
    cases c₂.fillStruct s <;> simp
@[simp] theorem map_fill1 (f : α → β) (x : Ctx2 α) (t : BinTree α) :
    (x.map f).fill1 (t.map f) = (x.fill1 t).map f := by cases x <;> simp [map]
@[simp] theorem map_fill2 (f : α → β) (x : Ctx2 α) (u : BinTree α) :
    (x.map f).fill2 (u.map f) = (x.fill2 u).map f := by cases x <;> simp [map]

end Ctx2

end Papers.arxiv_2307_03059
