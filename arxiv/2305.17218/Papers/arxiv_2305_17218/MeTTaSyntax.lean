module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.Context
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# Algebra of States, Contexts, and Unification for MeTTa

This module formalizes the MeTTa syntax, extensional 1-holed contexts `∂Term`, finite
substitutions, sound first-order Robinson unification `unify`, insensitivity predicate
`insensitive`, and four-register states `⟨i, k, w, o⟩` from Sections 3.3.1 and 4.1 of
Meredith, Goertzel, Warrell, and Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa"
(`arXiv:2305.17218`).

## Main definitions

- `Ground`, `Builtin`, `Atom`, `TermVar`: literals, builtins (`::=`, `=`, `transform`,
  `addAtom`, `remAtom`, `+`, `*`), atoms, and term variables.
- `Term`, `Name`, `AtomSource`, `LinearBind`, `RepeatedBind`, `PeekBind`, `Receipt`:
  full mutually inductive term and comprehension-binding grammar (§3.3.1).
- `TermContext` and `Cslib.HasContext Term`: 1-holed extensional contexts `K ∈ ∂Term`
  (McBride's derivative) together with exact finite decomposition `contextDecomps`.
- `Subst`, `substOne`, `applySubst`, `unify`: finite substitutions and Robinson unification
  with occurs-check.
- `insensitive`, `MeTTaState`, `StateReg`, `StateContext`: insensitivity predicate (§3.3.3)
  and four-register states `⟨i, k, w, o⟩` over Mathlib `Multiset Term`.

## Main results

- `mem_contextDecomps_iff`: exact characterization of all 1-holed context decompositions.
- `unify_sound` and `unify_self`: soundness and reflexivity of Robinson unification `unify`.
-/

public section

namespace Papers.arxiv_2305_17218

/-- Ground literals of MeTTa (§3.3.1 and §4.1): Booleans, signed and unsigned 64-bit integers,
exact rationals modeling finite floating-point literals, strings, and URIs. -/
inductive Ground : Type where
  | bool (b : Bool) : Ground
  | int64 (n : Int64) : Ground
  | uint64 (n : UInt64) : Ground
  | rat (q : ℚ) : Ground
  | str (s : String) : Ground
  | uri (u : String) : Ground
  deriving DecidableEq

/-- Builtin atoms of MeTTa (§3.3.1 and §4.2). -/
inductive Builtin : Type where
  | defOp : Builtin
  | eq : Builtin
  | transform : Builtin
  | addAtom : Builtin
  | remAtom : Builtin
  | add : Builtin
  | mul : Builtin
  deriving DecidableEq

/-- MeTTa atoms (§3.3.1): ground literals, builtins, or variables. -/
inductive Atom : Type where
  | ground (g : Ground) : Atom
  | builtin (b : Builtin) : Atom
  | var (v : String) : Atom
  deriving DecidableEq

/-- Term variable or wildcard `_` used in remainders (§3.3.1). -/
inductive TermVar : Type where
  | wildcard : TermVar
  | var (v : String) : TermVar
  deriving DecidableEq

mutual
  /-- MeTTa terms (§3.3.1): extensional lists `(Term [Term])`/`()`, extensional multisets
  `{Term [Term]}`/`{}`, intensional list and multiset comprehensions, and atoms. -/
  inductive Term : Type where
    | atom (a : Atom) : Term
    | list (ts : List Term) : Term
    | mset (ts : List Term) : Term
    | listComp (head : Term) (receipts : List Receipt) (guards : List Term) : Term
    | msetComp (head : Term) (receipts : List Receipt) (guards : List Term) : Term

  /-- Channel/process names in comprehension bindings (§3.3.1): `_`, `Var`, or `@Term`. -/
  inductive Name : Type where
    | wildcard : Name
    | var (v : String) : Name
    | quote (t : Term) : Name

  /-- Atom sources in linear comprehension bindings (§3.3.1): `Name`, `Name ?!`, or
  `Name !? ([Term])`. -/
  inductive AtomSource : Type where
    | simple (n : Name) : AtomSource
    | peekSend (n : Name) : AtomSource
    | sendPeek (n : Name) (args : List Term) : AtomSource

  /-- Linear comprehension binding `[Name] NameRemainder ← AtomSource` (§3.3.1). -/
  inductive LinearBind : Type where
    | mk (names : List Name) (rem : Option TermVar) (src : AtomSource) : LinearBind

  /-- Repeated comprehension binding `[Name] NameRemainder ⇐ Atom` (§3.3.1). -/
  inductive RepeatedBind : Type where
    | mk (names : List Name) (rem : Option TermVar) (src : Atom) : RepeatedBind

  /-- Peek comprehension binding `[Name] NameRemainder ↼ Atom` (§3.3.1). -/
  inductive PeekBind : Type where
    | mk (names : List Name) (rem : Option TermVar) (src : Atom) : PeekBind

  /-- Comprehension receipts (§3.3.1): linear, repeated, or peek bind conjunctions. -/
  inductive Receipt : Type where
    | linear (binds : List LinearBind) : Receipt
    | repeated (binds : List RepeatedBind) : Receipt
    | peek (binds : List PeekBind) : Receipt
end

section DecidableEquality

mutual
  /-- Structural Boolean equality on MeTTa terms. -/
  @[expose]
  def beqTerm : Term → Term → Bool
    | .atom a₁, .atom a₂ => decide (a₁ = a₂)
    | .list l₁, .list l₂ => beqTermList l₁ l₂
    | .mset l₁, .mset l₂ => beqTermList l₁ l₂
    | .listComp h₁ r₁ g₁, .listComp h₂ r₂ g₂ =>
        beqTerm h₁ h₂ && beqReceiptList r₁ r₂ && beqTermList g₁ g₂
    | .msetComp h₁ r₁ g₁, .msetComp h₂ r₂ g₂ =>
        beqTerm h₁ h₂ && beqReceiptList r₁ r₂ && beqTermList g₁ g₂
    | _, _ => false

  /-- Structural Boolean equality on lists of terms. -/
  @[expose]
  def beqTermList : List Term → List Term → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqTerm x y && beqTermList xs ys
    | _, _ => false

  /-- Structural Boolean equality on comprehension names. -/
  @[expose]
  def beqName : Name → Name → Bool
    | .wildcard, .wildcard => true
    | .var v₁, .var v₂ => decide (v₁ = v₂)
    | .quote t₁, .quote t₂ => beqTerm t₁ t₂
    | _, _ => false

  /-- Structural Boolean equality on lists of comprehension names. -/
  @[expose]
  def beqNameList : List Name → List Name → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqName x y && beqNameList xs ys
    | _, _ => false

  /-- Structural Boolean equality on atom sources. -/
  @[expose]
  def beqAtomSource : AtomSource → AtomSource → Bool
    | .simple n₁, .simple n₂ => beqName n₁ n₂
    | .peekSend n₁, .peekSend n₂ => beqName n₁ n₂
    | .sendPeek n₁ a₁, .sendPeek n₂ a₂ => beqName n₁ n₂ && beqTermList a₁ a₂
    | _, _ => false

  /-- Structural Boolean equality on linear binds. -/
  @[expose]
  def beqLinearBind : LinearBind → LinearBind → Bool
    | .mk ns₁ r₁ s₁, .mk ns₂ r₂ s₂ =>
        beqNameList ns₁ ns₂ && decide (r₁ = r₂) && beqAtomSource s₁ s₂

  /-- Structural Boolean equality on lists of linear binds. -/
  @[expose]
  def beqLinearBindList : List LinearBind → List LinearBind → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqLinearBind x y && beqLinearBindList xs ys
    | _, _ => false

  /-- Structural Boolean equality on repeated binds. -/
  @[expose]
  def beqRepeatedBind : RepeatedBind → RepeatedBind → Bool
    | .mk ns₁ r₁ s₁, .mk ns₂ r₂ s₂ =>
        beqNameList ns₁ ns₂ && decide (r₁ = r₂) && decide (s₁ = s₂)

  /-- Structural Boolean equality on lists of repeated binds. -/
  @[expose]
  def beqRepeatedBindList : List RepeatedBind → List RepeatedBind → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqRepeatedBind x y && beqRepeatedBindList xs ys
    | _, _ => false

  /-- Structural Boolean equality on peek binds. -/
  @[expose]
  def beqPeekBind : PeekBind → PeekBind → Bool
    | .mk ns₁ r₁ s₁, .mk ns₂ r₂ s₂ =>
        beqNameList ns₁ ns₂ && decide (r₁ = r₂) && decide (s₁ = s₂)

  /-- Structural Boolean equality on lists of peek binds. -/
  @[expose]
  def beqPeekBindList : List PeekBind → List PeekBind → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqPeekBind x y && beqPeekBindList xs ys
    | _, _ => false

  /-- Structural Boolean equality on comprehension receipts. -/
  @[expose]
  def beqReceipt : Receipt → Receipt → Bool
    | .linear b₁, .linear b₂ => beqLinearBindList b₁ b₂
    | .repeated b₁, .repeated b₂ => beqRepeatedBindList b₁ b₂
    | .peek b₁, .peek b₂ => beqPeekBindList b₁ b₂
    | _, _ => false

  /-- Structural Boolean equality on lists of receipts. -/
  @[expose]
  def beqReceiptList : List Receipt → List Receipt → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqReceipt x y && beqReceiptList xs ys
    | _, _ => false
end

mutual
  theorem beqTerm_eq_true_iff : ∀ t₁ t₂ : Term, beqTerm t₁ t₂ = true ↔ t₁ = t₂
    | .atom a₁, .atom a₂ => by simp [beqTerm]
    | .list l₁, .list l₂ => by simp [beqTerm, beqTermList_eq_true_iff l₁ l₂]
    | .mset l₁, .mset l₂ => by simp [beqTerm, beqTermList_eq_true_iff l₁ l₂]
    | .listComp h₁ r₁ g₁, .listComp h₂ r₂ g₂ => by
        simp [beqTerm, beqTerm_eq_true_iff h₁ h₂, beqReceiptList_eq_true_iff r₁ r₂,
          beqTermList_eq_true_iff g₁ g₂, and_assoc]
    | .msetComp h₁ r₁ g₁, .msetComp h₂ r₂ g₂ => by
        simp [beqTerm, beqTerm_eq_true_iff h₁ h₂, beqReceiptList_eq_true_iff r₁ r₂,
          beqTermList_eq_true_iff g₁ g₂, and_assoc]
    | .atom _, .list _ | .atom _, .mset _ | .atom _, .listComp _ _ _ | .atom _, .msetComp _ _ _
    | .list _, .atom _ | .list _, .mset _ | .list _, .listComp _ _ _ | .list _, .msetComp _ _ _
    | .mset _, .atom _ | .mset _, .list _ | .mset _, .listComp _ _ _ | .mset _, .msetComp _ _ _
    | .listComp _ _ _, .atom _ | .listComp _ _ _, .list _ | .listComp _ _ _, .mset _
    | .listComp _ _ _, .msetComp _ _ _
    | .msetComp _ _ _, .atom _ | .msetComp _ _ _, .list _ | .msetComp _ _ _, .mset _
    | .msetComp _ _ _, .listComp _ _ _ => by simp [beqTerm]
  termination_by t₁ _ => sizeOf t₁

  private theorem beqTermList_eq_true_iff :
      ∀ l₁ l₂ : List Term, beqTermList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqTermList]
    | [], _ :: _ => by simp [beqTermList]
    | _ :: _, [] => by simp [beqTermList]
    | x :: xs, y :: ys => by
        simp [beqTermList, beqTerm_eq_true_iff x y, beqTermList_eq_true_iff xs ys]
  termination_by l₁ _ => sizeOf l₁

  private theorem beqName_eq_true_iff : ∀ n₁ n₂ : Name, beqName n₁ n₂ = true ↔ n₁ = n₂
    | .wildcard, .wildcard => by simp [beqName]
    | .var v₁, .var v₂ => by simp [beqName]
    | .quote t₁, .quote t₂ => by simp [beqName, beqTerm_eq_true_iff t₁ t₂]
    | .wildcard, .var _ | .wildcard, .quote _ | .var _, .wildcard | .var _, .quote _
    | .quote _, .wildcard | .quote _, .var _ => by simp [beqName]
  termination_by n₁ _ => sizeOf n₁

  private theorem beqNameList_eq_true_iff :
      ∀ l₁ l₂ : List Name, beqNameList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqNameList]
    | [], _ :: _ => by simp [beqNameList]
    | _ :: _, [] => by simp [beqNameList]
    | x :: xs, y :: ys => by
        simp [beqNameList, beqName_eq_true_iff x y, beqNameList_eq_true_iff xs ys]
  termination_by l₁ _ => sizeOf l₁

  private theorem beqAtomSource_eq_true_iff :
      ∀ s₁ s₂ : AtomSource, beqAtomSource s₁ s₂ = true ↔ s₁ = s₂
    | .simple n₁, .simple n₂ => by simp [beqAtomSource, beqName_eq_true_iff n₁ n₂]
    | .peekSend n₁, .peekSend n₂ => by simp [beqAtomSource, beqName_eq_true_iff n₁ n₂]
    | .sendPeek n₁ a₁, .sendPeek n₂ a₂ => by
        simp [beqAtomSource, beqName_eq_true_iff n₁ n₂, beqTermList_eq_true_iff a₁ a₂]
    | .simple _, .peekSend _ | .simple _, .sendPeek _ _
    | .peekSend _, .simple _ | .peekSend _, .sendPeek _ _
    | .sendPeek _ _, .simple _ | .sendPeek _ _, .peekSend _ => by simp [beqAtomSource]
  termination_by s₁ _ => sizeOf s₁

  private theorem beqLinearBind_eq_true_iff :
      ∀ b₁ b₂ : LinearBind, beqLinearBind b₁ b₂ = true ↔ b₁ = b₂
    | .mk ns₁ r₁ s₁, .mk ns₂ r₂ s₂ => by
        simp [beqLinearBind, beqNameList_eq_true_iff ns₁ ns₂,
          beqAtomSource_eq_true_iff s₁ s₂, and_assoc]
  termination_by b₁ _ => sizeOf b₁

  private theorem beqLinearBindList_eq_true_iff :
      ∀ l₁ l₂ : List LinearBind, beqLinearBindList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqLinearBindList]
    | [], _ :: _ => by simp [beqLinearBindList]
    | _ :: _, [] => by simp [beqLinearBindList]
    | x :: xs, y :: ys => by
        simp [beqLinearBindList, beqLinearBind_eq_true_iff x y,
          beqLinearBindList_eq_true_iff xs ys]
  termination_by l₁ _ => sizeOf l₁

  private theorem beqRepeatedBind_eq_true_iff :
      ∀ b₁ b₂ : RepeatedBind, beqRepeatedBind b₁ b₂ = true ↔ b₁ = b₂
    | .mk ns₁ r₁ s₁, .mk ns₂ r₂ s₂ => by
        simp [beqRepeatedBind, beqNameList_eq_true_iff ns₁ ns₂, and_assoc]
  termination_by b₁ _ => sizeOf b₁

  private theorem beqRepeatedBindList_eq_true_iff :
      ∀ l₁ l₂ : List RepeatedBind, beqRepeatedBindList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqRepeatedBindList]
    | [], _ :: _ => by simp [beqRepeatedBindList]
    | _ :: _, [] => by simp [beqRepeatedBindList]
    | x :: xs, y :: ys => by
        simp [beqRepeatedBindList, beqRepeatedBind_eq_true_iff x y,
          beqRepeatedBindList_eq_true_iff xs ys]
  termination_by l₁ _ => sizeOf l₁

  private theorem beqPeekBind_eq_true_iff :
      ∀ b₁ b₂ : PeekBind, beqPeekBind b₁ b₂ = true ↔ b₁ = b₂
    | .mk ns₁ r₁ s₁, .mk ns₂ r₂ s₂ => by
        simp [beqPeekBind, beqNameList_eq_true_iff ns₁ ns₂, and_assoc]
  termination_by b₁ _ => sizeOf b₁

  private theorem beqPeekBindList_eq_true_iff :
      ∀ l₁ l₂ : List PeekBind, beqPeekBindList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqPeekBindList]
    | [], _ :: _ => by simp [beqPeekBindList]
    | _ :: _, [] => by simp [beqPeekBindList]
    | x :: xs, y :: ys => by
        simp [beqPeekBindList, beqPeekBind_eq_true_iff x y, beqPeekBindList_eq_true_iff xs ys]
  termination_by l₁ _ => sizeOf l₁

  private theorem beqReceipt_eq_true_iff :
      ∀ r₁ r₂ : Receipt, beqReceipt r₁ r₂ = true ↔ r₁ = r₂
    | .linear b₁, .linear b₂ => by simp [beqReceipt, beqLinearBindList_eq_true_iff b₁ b₂]
    | .repeated b₁, .repeated b₂ => by simp [beqReceipt, beqRepeatedBindList_eq_true_iff b₁ b₂]
    | .peek b₁, .peek b₂ => by simp [beqReceipt, beqPeekBindList_eq_true_iff b₁ b₂]
    | .linear _, .repeated _ | .linear _, .peek _ | .repeated _, .linear _
    | .repeated _, .peek _ | .peek _, .linear _ | .peek _, .repeated _ => by simp [beqReceipt]
  termination_by r₁ _ => sizeOf r₁

  private theorem beqReceiptList_eq_true_iff :
      ∀ l₁ l₂ : List Receipt, beqReceiptList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beqReceiptList]
    | [], _ :: _ => by simp [beqReceiptList]
    | _ :: _, [] => by simp [beqReceiptList]
    | x :: xs, y :: ys => by
        simp [beqReceiptList, beqReceipt_eq_true_iff x y, beqReceiptList_eq_true_iff xs ys]
  termination_by l₁ _ => sizeOf l₁
end

instance instDecidableEqTerm : DecidableEq Term := fun t₁ t₂ ↦
  if h : beqTerm t₁ t₂ = true then isTrue ((beqTerm_eq_true_iff t₁ t₂).mp h)
  else isFalse (fun heq ↦ h ((beqTerm_eq_true_iff t₁ t₂).mpr heq))

end DecidableEquality

namespace Term

/-- Empty list term `()`. -/
@[expose]
def unit : Term := .list []

/-- Variable term. -/
@[expose]
def var (v : String) : Term := .atom (.var v)

/-- Boolean literal term. -/
@[expose]
def bool (b : Bool) : Term := .atom (.ground (.bool b))

/-- Signed 64-bit integer literal term. -/
@[expose]
def int64 (n : Int64) : Term := .atom (.ground (.int64 n))

/-- Unsigned 64-bit integer literal term. -/
@[expose]
def uint64 (n : UInt64) : Term := .atom (.ground (.uint64 n))

/-- Exact rational / floating-point literal term. -/
@[expose]
def rat (q : ℚ) : Term := .atom (.ground (.rat q))

/-- String literal term. -/
@[expose]
def str (s : String) : Term := .atom (.ground (.str s))

/-- Equation term `(= t u)`. -/
@[expose]
def eqTerm (t u : Term) : Term := .list [.atom (.builtin .eq), t, u]

/-- Transform term `(transform t u)`. -/
@[expose]
def transformTerm (t u : Term) : Term := .list [.atom (.builtin .transform), t, u]

/-- Add-atom term `(addAtom t)`. -/
@[expose]
def addAtomTerm (t : Term) : Term := .list [.atom (.builtin .addAtom), t]

/-- Remove-atom term `(remAtom t)`. -/
@[expose]
def remAtomTerm (t : Term) : Term := .list [.atom (.builtin .remAtom), t]

/-- Builtin binary `+` application `(+ t u)`. -/
@[expose]
def addTerm (t u : Term) : Term := .list [.atom (.builtin .add), t, u]

/-- Builtin binary `*` application `(* t u)`. -/
@[expose]
def mulTerm (t u : Term) : Term := .list [.atom (.builtin .mul), t, u]

end Term

/-- One-hole context `K ∈ ∂Term` for extensionally defined MeTTa terms (McBride's derivative
of the extensional term functor, §3.3.1). -/
inductive TermContext : Type where
  | hole : TermContext
  | list (before : List Term) (ctx : TermContext) (after : List Term) : TermContext
  | mset (before : List Term) (ctx : TermContext) (after : List Term) : TermContext
  deriving DecidableEq

namespace TermContext

/-- Plug term `t` into 1-holed context `K`, written `K[t]`. -/
@[expose]
def fill : TermContext → Term → Term
  | .hole, t => t
  | .list before ctx after, t => .list (before ++ fill ctx t :: after)
  | .mset before ctx after, t => .mset (before ++ fill ctx t :: after)

/-- Enumerate all `(before, x, after)` splits of a list `l` such that `l = before ++ x :: after`. -/
@[expose]
def listSplits : List Term → List (List Term × Term × List Term)
  | [] => []
  | x :: xs =>
      ([], x, xs) :: (listSplits xs).map fun (b, y, a) ↦ (x :: b, y, a)

theorem mem_listSplits_iff {l : List Term} {before after : List Term} {x : Term} :
    (before, x, after) ∈ listSplits l ↔ l = before ++ x :: after := by
  induction l generalizing before with
  | nil =>
      simp only [listSplits, List.not_mem_nil, false_iff]
      intro h
      cases before <;> simp at h
  | cons hd tl ih =>
      simp only [listSplits, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨b, y, a, hmem, rfl, rfl, rfl⟩)
        · rfl
        · rw [ih.mp hmem]; rfl
      · intro h
        cases before with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
        | cons b bs =>
            simp only [List.cons_append, List.cons.injEq] at h
            rcases h with ⟨rfl, htl⟩
            exact Or.inr ⟨bs, x, after, ih.mpr htl, rfl, rfl, rfl⟩

private theorem sizeOf_lt_of_mem_listSplits {ts before after : List Term} {x : Term}
    (h : (before, x, after) ∈ listSplits ts) : sizeOf x < sizeOf ts := by
  have hsp := mem_listSplits_iff.mp h
  subst hsp
  have hmem : x ∈ before ++ x :: after := List.mem_append_right _ (List.mem_cons_self ..)
  exact List.sizeOf_lt_of_mem hmem

/-- Finite list of all `(K, u)` pairs with `K.fill u = t`. -/
def contextDecomps (t : Term) : List (TermContext × Term) :=
  (.hole, t) ::
    match t with
    | .list ts =>
        (listSplits ts).attach.flatMap fun ⟨(before, x, after), hsp⟩ ↦
          have : sizeOf x < 1 + sizeOf ts := by
            have := sizeOf_lt_of_mem_listSplits hsp
            omega
          (contextDecomps x).map fun (ctx, u) ↦ (.list before ctx after, u)
    | .mset ts =>
        (listSplits ts).attach.flatMap fun ⟨(before, x, after), hsp⟩ ↦
          have : sizeOf x < 1 + sizeOf ts := by
            have := sizeOf_lt_of_mem_listSplits hsp
            omega
          (contextDecomps x).map fun (ctx, u) ↦ (.mset before ctx after, u)
    | _ => []
termination_by sizeOf t

theorem mem_contextDecomps_iff (t : Term) (K : TermContext) (u : Term) :
    (K, u) ∈ contextDecomps t ↔ K.fill u = t := by
  cases K with
  | hole =>
      unfold contextDecomps
      cases t <;> simp [fill]
  | list before ctx after =>
      cases t with
      | list ts =>
          unfold contextDecomps
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
            List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map,
            Prod.exists, TermContext.list.injEq, fill, Term.list.injEq]
          constructor
          · rintro ⟨b, x, a, hsp, c, u', hdec, ⟨rfl, rfl, rfl⟩, rfl⟩
            have hfill := (mem_contextDecomps_iff x c u').mp hdec
            rw [mem_listSplits_iff.mp hsp, hfill]
          · intro hEq
            refine ⟨before, ctx.fill u, after, mem_listSplits_iff.mpr hEq.symm, ctx, u,
              (mem_contextDecomps_iff (ctx.fill u) ctx u).mpr rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
      | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ =>
          unfold contextDecomps
          simp [fill]
  | mset before ctx after =>
      cases t with
      | mset ts =>
          unfold contextDecomps
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
            List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map,
            Prod.exists, TermContext.mset.injEq, fill, Term.mset.injEq]
          constructor
          · rintro ⟨b, x, a, hsp, c, u', hdec, ⟨rfl, rfl, rfl⟩, rfl⟩
            have hfill := (mem_contextDecomps_iff x c u').mp hdec
            rw [mem_listSplits_iff.mp hsp, hfill]
          · intro hEq
            refine ⟨before, ctx.fill u, after, mem_listSplits_iff.mpr hEq.symm, ctx, u,
              (mem_contextDecomps_iff (ctx.fill u) ctx u).mpr rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
      | atom _ | list _ | listComp _ _ _ | msetComp _ _ _ =>
          unfold contextDecomps
          simp [fill]

end TermContext

instance instHasContextTerm : Cslib.HasContext Term where
  Context := TermContext
  fill := TermContext.fill

/-- Multiset structural congruence on MeTTa terms (§3.3.1): `{..., t, u, ...} = {..., u, t, ...}`,
closed as a congruence under extensional list and multiset constructors. -/
inductive TermCong : Term → Term → Prop where
  | refl (t) : TermCong t t
  | symm {t u} : TermCong t u → TermCong u t
  | trans {t u v} : TermCong t u → TermCong u v → TermCong t v
  | list_congr {l₁ l₂} : List.Forall₂ TermCong l₁ l₂ → TermCong (.list l₁) (.list l₂)
  | mset_congr {l₁ l₂} : List.Forall₂ TermCong l₁ l₂ → TermCong (.mset l₁) (.mset l₂)
  | mset_perm {l₁ l₂} : l₁.Perm l₂ → TermCong (.mset l₁) (.mset l₂)

section Unification

/-- Finite substitution represented as a list of sequential variable bindings. -/
abbrev Subst : Type := List (String × Term)

/-- Structural size of a term used for Robinson unification termination. -/
@[expose]
def termSize : Term → ℕ
  | .atom _ => 1
  | .list ts => 1 + termListSize ts
  | .mset ts => 1 + termListSize ts
  | .listComp _ _ _ => 1
  | .msetComp _ _ _ => 1
where
  /-- Structural size of a list of terms. -/
  termListSize : List Term → ℕ
    | [] => 0
    | t :: ts => termSize t + 1 + termListSize ts

/-- Set of extensional variable names occurring in a term. -/
@[expose]
def freeVars : Term → Finset String
  | .atom (.var v) => {v}
  | .atom _ => ∅
  | .list ts => freeVarsList ts
  | .mset ts => freeVarsList ts
  | .listComp _ _ _ => ∅
  | .msetComp _ _ _ => ∅
where
  /-- Set of extensional variable names occurring in a list of terms. -/
  freeVarsList : List Term → Finset String
    | [] => ∅
    | t :: ts => freeVars t ∪ freeVarsList ts

/-- Single-variable extensional substitution `t{s / v}`. -/
@[expose]
def substOne (v : String) (s : Term) : Term → Term
  | .atom (.var w) => if w = v then s else .atom (.var w)
  | .atom a => .atom a
  | .list ts => .list (substOneList v s ts)
  | .mset ts => .mset (substOneList v s ts)
  | .listComp h r g => .listComp h r g
  | .msetComp h r g => .msetComp h r g
where
  /-- Single-variable extensional substitution mapped over a list of terms. -/
  substOneList (v : String) (s : Term) : List Term → List Term
    | [] => []
    | t :: ts => substOne v s t :: substOneList v s ts

theorem substOneList_eq_map (v : String) (s : Term) (ts : List Term) :
    substOne.substOneList v s ts = ts.map (substOne v s) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [substOne.substOneList, List.map_cons, ih]

/-- Apply a finite substitution `σ` sequentially to term `t` (postfix `tσ`, §3.3.1). -/
@[expose]
def applySubst : Subst → Term → Term
  | [], t => t
  | (v, s) :: σ, t => applySubst σ (substOne v s t)

theorem applySubst_list (σ : Subst) (ts : List Term) :
    applySubst σ (.list ts) = .list (ts.map (applySubst σ)) := by
  induction σ generalizing ts with
  | nil => simp [applySubst]
  | cons p σ ih =>
      rcases p with ⟨v, s⟩
      simp only [applySubst, substOne, substOneList_eq_map, ih, List.map_map]
      rfl

theorem applySubst_mset (σ : Subst) (ts : List Term) :
    applySubst σ (.mset ts) = .mset (ts.map (applySubst σ)) := by
  induction σ generalizing ts with
  | nil => simp [applySubst]
  | cons p σ ih =>
      rcases p with ⟨v, s⟩
      simp only [applySubst, substOne, substOneList_eq_map, ih, List.map_map]
      rfl

theorem substOne_of_not_mem (v : String) (s t : Term) (hv : v ∉ freeVars t) :
    substOne v s t = t := by
  cases t with
  | atom a =>
      cases a with
      | var w =>
          simp only [freeVars, Finset.mem_singleton] at hv
          simp [substOne, Ne.symm hv]
      | ground _ | builtin _ => rfl
  | list ts =>
      simp only [substOne, Term.list.injEq]
      exact substOneList_of_not_mem v s ts hv
  | mset ts =>
      simp only [substOne, Term.mset.injEq]
      exact substOneList_of_not_mem v s ts hv
  | listComp _ _ _ | msetComp _ _ _ => rfl
where
  substOneList_of_not_mem (v : String) (s : Term) :
      ∀ (ts : List Term), v ∉ freeVars.freeVarsList ts → substOne.substOneList v s ts = ts
    | [], _ => rfl
    | t :: ts, hv => by
        simp only [freeVars.freeVarsList, Finset.mem_union, not_or] at hv
        simp only [substOne.substOneList, substOne_of_not_mem v s t hv.1,
          substOneList_of_not_mem v s ts hv.2]

theorem freeVars_substOne_subset (v : String) (s t : Term) :
    freeVars (substOne v s t) ⊆ (freeVars t).erase v ∪ freeVars s := by
  cases t with
  | atom a =>
      cases a with
      | var w =>
          simp only [substOne, freeVars]
          split_ifs with hw
          · exact Finset.subset_union_right
          · intro x hx
            simp only [freeVars, Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw, Finset.mem_singleton_self _⟩)
      | ground _ | builtin _ => simp [substOne, freeVars]
  | list ts =>
      simp only [substOne, freeVars]
      exact freeVarsList_substOneList_subset v s ts
  | mset ts =>
      simp only [substOne, freeVars]
      exact freeVarsList_substOneList_subset v s ts
  | listComp _ _ _ | msetComp _ _ _ => simp [substOne, freeVars]
where
  freeVarsList_substOneList_subset (v : String) (s : Term) :
      ∀ (ts : List Term),
        freeVars.freeVarsList (substOne.substOneList v s ts) ⊆
          (freeVars.freeVarsList ts).erase v ∪ freeVars s
    | [] => by simp [substOne.substOneList, freeVars.freeVarsList]
    | t :: ts => by
        intro x hx
        simp only [substOne.substOneList, freeVars.freeVarsList, Finset.mem_union] at hx
        rcases hx with ht | hts
        · have hsub := freeVars_substOne_subset v s t ht
          simp only [Finset.mem_union, Finset.mem_erase] at hsub ⊢
          rcases hsub with ⟨hne, hmem⟩ | hs
          · exact Or.inl ⟨hne, Finset.mem_union_left _ hmem⟩
          · exact Or.inr hs
        · have hsub := freeVarsList_substOneList_subset v s ts hts
          simp only [Finset.mem_union, Finset.mem_erase] at hsub ⊢
          rcases hsub with ⟨hne, hmem⟩ | hs
          · exact Or.inl ⟨hne, Finset.mem_union_right _ hmem⟩
          · exact Or.inr hs

/-- Set of extensional variable names occurring in a unification equation list. -/
@[expose]
def eqsVars : List (Term × Term) → Finset String
  | [] => ∅
  | (a, b) :: rest => freeVars a ∪ freeVars b ∪ eqsVars rest

/-- Total structural size of a unification equation list. -/
@[expose]
def eqsSize : List (Term × Term) → ℕ
  | [] => 0
  | (a, b) :: rest => termSize a + termSize b + 1 + eqsSize rest

private theorem eqsVars_append (l₁ l₂ : List (Term × Term)) :
    eqsVars (l₁ ++ l₂) = eqsVars l₁ ∪ eqsVars l₂ := by
  induction l₁ with
  | nil => simp [eqsVars]
  | cons p l₁ ih =>
      rcases p with ⟨a, b⟩
      simp only [List.cons_append, eqsVars, ih, Finset.union_assoc]

private theorem eqsSize_append (l₁ l₂ : List (Term × Term)) :
    eqsSize (l₁ ++ l₂) = eqsSize l₁ + eqsSize l₂ := by
  induction l₁ with
  | nil => simp [eqsSize]
  | cons p l₁ ih =>
      rcases p with ⟨a, b⟩
      simp only [List.cons_append, eqsSize, ih]
      omega

private theorem eqsVars_zip_subset :
    ∀ (l₁ l₂ : List Term),
      eqsVars (l₁.zip l₂) ⊆ freeVars.freeVarsList l₁ ∪ freeVars.freeVarsList l₂
  | [], _ => by simp [eqsVars]
  | _ :: _, [] => by simp [eqsVars]
  | a :: l₁, b :: l₂ => by
      intro x hx
      simp only [List.zip_cons_cons, eqsVars, Finset.mem_union] at hx
      simp only [freeVars.freeVarsList, Finset.mem_union]
      rcases hx with (ha | hb) | hr
      · exact Or.inl (Or.inl ha)
      · exact Or.inr (Or.inl hb)
      · have hsub := eqsVars_zip_subset l₁ l₂ hr
        simp only [Finset.mem_union] at hsub
        exact hsub.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inr h))

private theorem eqsSize_zip_le :
    ∀ (l₁ l₂ : List Term),
      eqsSize (l₁.zip l₂) ≤ termSize.termListSize l₁ + termSize.termListSize l₂
  | [], _ => by simp [eqsSize]
  | _ :: _, [] => by simp [eqsSize]
  | a :: l₁, b :: l₂ => by
      have ih := eqsSize_zip_le l₁ l₂
      simp only [List.zip_cons_cons, eqsSize, termSize.termListSize]
      omega

/-- Apply a single-variable substitution to every equation in a unification worklist. -/
@[expose]
def substEqs (v : String) (s : Term) (eqs : List (Term × Term)) : List (Term × Term) :=
  eqs.map fun (a, b) ↦ (substOne v s a, substOne v s b)

private theorem eqsVars_substEqs_subset (v : String) (s : Term) (eqs : List (Term × Term)) :
    eqsVars (substEqs v s eqs) ⊆ (eqsVars eqs).erase v ∪ freeVars s := by
  induction eqs with
  | nil => simp [substEqs, eqsVars]
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      intro x hx
      simp only [substEqs, List.map_cons, eqsVars, Finset.mem_union] at hx
      simp only [eqsVars, Finset.mem_union, Finset.mem_erase]
      rcases hx with (ha | hb) | hr
      · have hsub := freeVars_substOne_subset v s a ha
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        exact hsub.elim (fun ⟨hne, hm⟩ ↦ Or.inl ⟨hne, Or.inl (Or.inl hm)⟩) Or.inr
      · have hsub := freeVars_substOne_subset v s b hb
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        exact hsub.elim (fun ⟨hne, hm⟩ ↦ Or.inl ⟨hne, Or.inl (Or.inr hm)⟩) Or.inr
      · have hsub := ih hr
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        exact hsub.elim (fun ⟨hne, hm⟩ ↦ Or.inl ⟨hne, Or.inr hm⟩) Or.inr

private theorem card_eqsVars_subst_lt (v : String) (s : Term) (rest : List (Term × Term))
    (hnot : v ∉ freeVars s) :
    (eqsVars (substEqs v s rest)).card < (eqsVars ((.atom (.var v), s) :: rest)).card := by
  have hsub : eqsVars (substEqs v s rest) ⊆ (eqsVars ((.atom (.var v), s) :: rest)).erase v := by
    intro x hx
    have h1 := eqsVars_substEqs_subset v s rest hx
    simp only [Finset.mem_union, Finset.mem_erase] at h1
    refine Finset.mem_erase.mpr ?_
    rcases h1 with ⟨hne, hrest⟩ | hs
    · exact ⟨hne, by simp [eqsVars, hrest]⟩
    · exact ⟨fun hEq ↦ hnot (hEq ▸ hs), by simp [eqsVars, hs]⟩
  have hv_mem : v ∈ eqsVars ((.atom (.var v), s) :: rest) := by
    simp [eqsVars, freeVars]
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hv_mem)

private theorem card_eqsVars_subst_lt_right (v : String) (s : Term) (rest : List (Term × Term))
    (hnot : v ∉ freeVars s) :
    (eqsVars (substEqs v s rest)).card < (eqsVars ((s, .atom (.var v)) :: rest)).card := by
  have hsub : eqsVars (substEqs v s rest) ⊆ (eqsVars ((s, .atom (.var v)) :: rest)).erase v := by
    intro x hx
    have h1 := eqsVars_substEqs_subset v s rest hx
    simp only [Finset.mem_union, Finset.mem_erase] at h1
    refine Finset.mem_erase.mpr ?_
    rcases h1 with ⟨hne, hrest⟩ | hs
    · exact ⟨hne, by simp [eqsVars, hrest]⟩
    · exact ⟨fun hEq ↦ hnot (hEq ▸ hs), by simp [eqsVars, hs]⟩
  have hv_mem : v ∈ eqsVars ((s, .atom (.var v)) :: rest) := by
    simp [eqsVars, freeVars]
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hv_mem)

private theorem prod_lex_of_le_lt {a₁ a₂ b₁ b₂ : ℕ} (hle : a₁ ≤ a₂) (hlt : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt₁
  · exact Prod.Lex.right _ hlt
  · exact Prod.Lex.left _ _ hlt₁

private def asVar? : Term → Option String
  | .atom (.var v) => some v
  | _ => none

private theorem eq_var_of_asVar?_eq_some {t : Term} {v : String} (h : asVar? t = some v) :
    t = .atom (.var v) := by
  cases t with
  | atom a =>
      cases a with
      | var w =>
          simp only [asVar?, Option.some.injEq] at h
          rw [h]
      | ground _ | builtin _ => simp [asVar?] at h
  | list _ | mset _ | listComp _ _ _ | msetComp _ _ _ => simp [asVar?] at h

private def unifyStep (t₁ t₂ : Term) :
    Option (Sum (String × Term) (List (Term × Term))) :=
  match asVar? t₁, asVar? t₂ with
  | some v, _ => if v ∈ freeVars t₂ then none else some (.inl (v, t₂))
  | none, some v => if v ∈ freeVars t₁ then none else some (.inl (v, t₁))
  | none, none =>
      match t₁, t₂ with
      | .list l₁, .list l₂ =>
          if l₁.length = l₂.length then some (.inr (l₁.zip l₂)) else none
      | .mset l₁, .mset l₂ =>
          if l₁.length = l₂.length then some (.inr (l₁.zip l₂)) else none
      | _, _ => none

private theorem map_eq_of_forall_zip {α β : Type*} {f : α → β} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (∀ p ∈ l₁.zip l₂, f p.1 = f p.2) → l₁.map f = l₂.map f
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hlen, hall => by
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨hall (a, b) (by simp), map_eq_of_forall_zip (by simpa using hlen)
        (fun p hp ↦ hall p (by simp [hp]))⟩

private theorem unifyStep_inl_spec {t₁ t₂ : Term} {v : String} {t : Term}
    (h : unifyStep t₁ t₂ = some (.inl (v, t))) :
    v ∉ freeVars t ∧ ((t₁ = .atom (.var v) ∧ t₂ = t) ∨ (t₂ = .atom (.var v) ∧ t₁ = t)) := by
  unfold unifyStep at h
  rcases h₁ : asVar? t₁ with _ | v₁ <;> rcases h₂ : asVar? t₂ with _ | v₂
  · rw [h₁, h₂] at h
    cases t₁ <;> cases t₂ <;> simp at h
  · rw [h₁, h₂] at h
    dsimp only at h
    by_cases hocc : v₂ ∈ freeVars t₁
    · simp [hocc] at h
    · simp only [hocc, ↓reduceIte, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hocc, Or.inr ⟨eq_var_of_asVar?_eq_some h₂, rfl⟩⟩
  · rw [h₁, h₂] at h
    dsimp only at h
    by_cases hocc : v₁ ∈ freeVars t₂
    · simp [hocc] at h
    · simp only [hocc, ↓reduceIte, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hocc, Or.inl ⟨eq_var_of_asVar?_eq_some h₁, rfl⟩⟩
  · rw [h₁, h₂] at h
    dsimp only at h
    by_cases hocc : v₁ ∈ freeVars t₂
    · simp [hocc] at h
    · simp only [hocc, ↓reduceIte, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hocc, Or.inl ⟨eq_var_of_asVar?_eq_some h₁, rfl⟩⟩

private theorem unifyStep_inl_lt {t₁ t₂ : Term} {v : String} {t : Term}
    (rest : List (Term × Term)) (h : unifyStep t₁ t₂ = some (.inl (v, t))) :
    Prod.Lex (· < ·) (· < ·)
      ((eqsVars (substEqs v t rest)).card, eqsSize (substEqs v t rest))
      ((eqsVars ((t₁, t₂) :: rest)).card, eqsSize ((t₁, t₂) :: rest)) := by
  rcases unifyStep_inl_spec h with ⟨hocc, ⟨ht₁, ht₂⟩ | ⟨ht₂, ht₁⟩⟩
  · rw [ht₁, ht₂]
    exact Prod.Lex.left _ _ (card_eqsVars_subst_lt v t rest hocc)
  · rw [ht₁, ht₂]
    exact Prod.Lex.left _ _ (card_eqsVars_subst_lt_right v t rest hocc)

private theorem unifyStep_inr_spec {t₁ t₂ : Term} {sub : List (Term × Term)}
    (h : unifyStep t₁ t₂ = some (.inr sub)) :
    (∀ rest, Prod.Lex (· < ·) (· < ·)
      ((eqsVars (sub ++ rest)).card, eqsSize (sub ++ rest))
      ((eqsVars ((t₁, t₂) :: rest)).card, eqsSize ((t₁, t₂) :: rest))) ∧
    (∀ σ, (∀ p ∈ sub, applySubst σ p.1 = applySubst σ p.2) →
      applySubst σ t₁ = applySubst σ t₂) := by
  unfold unifyStep at h
  rcases h₁ : asVar? t₁ with _ | v₁ <;> rcases h₂ : asVar? t₂ with _ | v₂
  · rw [h₁, h₂] at h
    dsimp only at h
    cases t₁ with
    | list l₁ =>
        cases t₂ with
        | list l₂ =>
            by_cases hlen : l₁.length = l₂.length
            · simp only [hlen, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at h
              subst h
              refine ⟨fun rest ↦ ?_, fun σ hall ↦ ?_⟩
              · have hsub : eqsVars (l₁.zip l₂ ++ rest) ⊆
                    eqsVars ((.list l₁, .list l₂) :: rest) := by
                  rw [eqsVars_append]
                  intro x hx
                  simp only [Finset.mem_union] at hx
                  simp only [eqsVars, freeVars, Finset.mem_union]
                  rcases hx with hzip | hrest
                  · exact Or.inl (Finset.mem_union.mp (eqsVars_zip_subset l₁ l₂ hzip))
                  · exact Or.inr hrest
                have hsz : eqsSize (l₁.zip l₂ ++ rest) <
                    eqsSize ((.list l₁, .list l₂) :: rest) := by
                  rw [eqsSize_append]
                  have hz := eqsSize_zip_le l₁ l₂
                  simp only [eqsSize, termSize]
                  omega
                exact prod_lex_of_le_lt (Finset.card_le_card hsub) hsz
              · rw [applySubst_list, applySubst_list]
                exact congrArg Term.list (map_eq_of_forall_zip hlen hall)
            · simp [hlen] at h
        | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ => simp at h
    | mset l₁ =>
        cases t₂ with
        | mset l₂ =>
            by_cases hlen : l₁.length = l₂.length
            · simp only [hlen, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at h
              subst h
              refine ⟨fun rest ↦ ?_, fun σ hall ↦ ?_⟩
              · have hsub : eqsVars (l₁.zip l₂ ++ rest) ⊆
                    eqsVars ((.mset l₁, .mset l₂) :: rest) := by
                  rw [eqsVars_append]
                  intro x hx
                  simp only [Finset.mem_union] at hx
                  simp only [eqsVars, freeVars, Finset.mem_union]
                  rcases hx with hzip | hrest
                  · exact Or.inl (Finset.mem_union.mp (eqsVars_zip_subset l₁ l₂ hzip))
                  · exact Or.inr hrest
                have hsz : eqsSize (l₁.zip l₂ ++ rest) <
                    eqsSize ((.mset l₁, .mset l₂) :: rest) := by
                  rw [eqsSize_append]
                  have hz := eqsSize_zip_le l₁ l₂
                  simp only [eqsSize, termSize]
                  omega
                exact prod_lex_of_le_lt (Finset.card_le_card hsub) hsz
              · rw [applySubst_mset, applySubst_mset]
                exact congrArg Term.mset (map_eq_of_forall_zip hlen hall)
            · simp [hlen] at h
        | atom _ | list _ | listComp _ _ _ | msetComp _ _ _ => simp at h
    | atom _ | listComp _ _ _ | msetComp _ _ _ => simp at h
  · rw [h₁, h₂] at h; dsimp only at h; split_ifs at h; simp at h
  · rw [h₁, h₂] at h; dsimp only at h; split_ifs at h; simp at h
  · rw [h₁, h₂] at h; dsimp only at h; split_ifs at h; simp at h

/-- Robinson unification worklist solver terminating on `((eqsVars eqs).card, eqsSize eqs)`. -/
def unifyEqs (eqs : List (Term × Term)) : Option Subst :=
  match eqs with
  | [] => some []
  | (t₁, t₂) :: rest =>
      if t₁ = t₂ then
        unifyEqs rest
      else
        match _h : unifyStep t₁ t₂ with
        | none => none
        | some (.inl (v, t)) =>
            (unifyEqs (substEqs v t rest)).map ((v, t) :: ·)
        | some (.inr sub) =>
            unifyEqs (sub ++ rest)
termination_by ((eqsVars eqs).card, eqsSize eqs)
decreasing_by
  · exact prod_lex_of_le_lt (Finset.card_le_card (by intro x hx; simp [eqsVars, hx]))
      (by simp [eqsSize])
  · exact unifyStep_inl_lt rest _h
  · exact (unifyStep_inr_spec _h).1 rest

theorem unifyEqs_sound : ∀ (eqs : List (Term × Term)) (σ : Subst),
    unifyEqs eqs = some σ → ∀ p ∈ eqs, applySubst σ p.1 = applySubst σ p.2
  | [], _, _, _, hp => by cases hp
  | (t₁, t₂) :: rest, σ, h, p, hp => by
      rw [unifyEqs.eq_def] at h
      by_cases heq : t₁ = t₂
      · simp only [heq, ↓reduceIte] at h
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact congrArg (applySubst σ) heq
        · exact unifyEqs_sound rest σ h p hrest
      · simp only [heq, ↓reduceIte] at h
        split at h
        · simp at h
        · rename_i v t hstep
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨σ', hrec, rfl⟩
          have ih := unifyEqs_sound (substEqs v t rest) σ' hrec
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hrest
          · rcases unifyStep_inl_spec hstep with ⟨hocc, ⟨ht₁, ht₂⟩ | ⟨ht₂, ht₁⟩⟩
            · rw [ht₁, ht₂, applySubst, applySubst, substOne_of_not_mem v t t hocc]
              simp [substOne]
            · rw [ht₁, ht₂, applySubst, applySubst, substOne_of_not_mem v t t hocc]
              simp [substOne]
          · exact ih (substOne v t p.1, substOne v t p.2) (List.mem_map.mpr ⟨p, hrest, rfl⟩)
        · rename_i sub hstep
          have ih := unifyEqs_sound (sub ++ rest) σ h
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hrest
          · exact (unifyStep_inr_spec hstep).2 σ (fun q hq ↦ ih q (List.mem_append_left _ hq))
          · exact ih p (List.mem_append_right _ hrest)
termination_by eqs => ((eqsVars eqs).card, eqsSize eqs)
decreasing_by
  · exact prod_lex_of_le_lt (Finset.card_le_card (by intro x hx; simp [eqsVars, hx]))
      (by simp [eqsSize])
  · exact unifyStep_inl_lt rest (by assumption)
  · exact (unifyStep_inr_spec (by assumption)).1 rest

/-- First-order unification `unify(t₁, t₂)` (§3.3.3). -/
def unify (t₁ t₂ : Term) : Option Subst :=
  unifyEqs [(t₁, t₂)]

/-- Soundness of MeTTa unification: any substitution returned by `unify t₁ t₂` unifies `t₁` and
`t₂`. -/
theorem unify_sound {t₁ t₂ : Term} {σ : Subst} (h : unify t₁ t₂ = some σ) :
    applySubst σ t₁ = applySubst σ t₂ :=
  unifyEqs_sound [(t₁, t₂)] σ h (t₁, t₂) (by simp)

/-- Every term unifies with itself via the empty substitution. -/
theorem unify_self (t : Term) : unify t t = some [] := by
  rw [unify, unifyEqs.eq_def]
  simp only [↓reduceIte]
  rw [unifyEqs.eq_def]

/-- Unifying a variable `v` with a term `t` not containing `v` succeeds with `[(v, t)]`. -/
theorem unify_var_left {v : String} {t : Term} (hne : Term.var v ≠ t) (hocc : v ∉ freeVars t) :
    unify (.var v) t = some [(v, t)] := by
  rw [unify, unifyEqs.eq_def]
  have hne' : Term.atom (.var v) ≠ t := hne
  have hstep : unifyStep (.atom (.var v)) t = some (.inl (v, t)) := by
    simp [unifyStep, asVar?, hocc]
  simp only [Term.var, hne', ↓reduceIte]
  split
  · rename_i h'; rw [hstep] at h'; cases h'
  · rename_i v' t' h'
    rw [hstep] at h'
    simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩
    simp only [substEqs, List.map_nil]
    rw [unifyEqs.eq_def]
    rfl
  · rename_i sub h'; rw [hstep] at h'; cases h'

/-- Distinct ground atoms do not unify. -/
theorem unify_ground_ne {g₁ g₂ : Ground} (hne : g₁ ≠ g₂) :
    unify (.atom (.ground g₁)) (.atom (.ground g₂)) = none := by
  rw [unify, unifyEqs.eq_def]
  have hne' : Term.atom (.ground g₁) ≠ Term.atom (.ground g₂) := by
    intro h; cases h; exact hne rfl
  have hstep : unifyStep (.atom (.ground g₁)) (.atom (.ground g₂)) = none := by
    simp [unifyStep, asVar?]
  simp only [hne', ↓reduceIte]
  split
  · rfl
  · rename_i _ _ h'; rw [hstep] at h'; cases h'
  · rename_i _ h'; rw [hstep] at h'; cases h'

/-- Insensitivity predicate `insensitive(t, k)` (§3.3.3, L685): no equation `(= t' u)` in `k`
has a left-hand side unifying with `t`. -/
@[expose]
def insensitive (t : Term) (k : Multiset Term) : Prop :=
  ∀ t' u, Term.eqTerm t' u ∈ k → unify t t' = none

end Unification

/-- Four-register MeTTa state `⟨i, k, w, o⟩` (§3.3.1, L647-658): input `i`, knowledge base `k`,
workspace `w`, and output `o`, each represented as a Mathlib `Multiset Term`. -/
@[ext]
structure MeTTaState : Type where
  /-- Input register `i` where queries are issued (`π₁`). -/
  i : Multiset Term
  /-- Knowledge base `k` (`π₂`). -/
  k : Multiset Term
  /-- Workspace `w` (`π₃`). -/
  w : Multiset Term
  /-- Output register `o` (`π₄`). -/
  o : Multiset Term
  deriving DecidableEq

/-- Register selector `r ∈ {i, k, w, o}` (§3.3.1, L664). -/
inductive StateReg : Type where
  | i : StateReg
  | k : StateReg
  | w : StateReg
  | o : StateReg
  deriving DecidableEq

/-- Lift a 1-holed term context `K` to a state by replacing one occurrence of `u` in register `r`
with `K[u]` (§3.3.1, L663-664). -/
@[expose]
def StateContext.replace (r : StateReg) (K : TermContext) (u : Term) (S : MeTTaState) :
    MeTTaState :=
  match r with
  | .i => { S with i := (S.i.erase u) + {K.fill u} }
  | .k => { S with k := (S.k.erase u) + {K.fill u} }
  | .w => { S with w := (S.w.erase u) + {K.fill u} }
  | .o => { S with o := (S.o.erase u) + {K.fill u} }

section SyntaxAPI

@[simp] theorem TermContext.fill_hole (t : Term) : TermContext.hole.fill t = t := rfl
@[simp] theorem TermContext.fill_list (before : List Term) (ctx : TermContext)
    (after : List Term) (t : Term) :
    (TermContext.list before ctx after).fill t = .list (before ++ ctx.fill t :: after) := rfl
@[simp] theorem TermContext.fill_mset (before : List Term) (ctx : TermContext)
    (after : List Term) (t : Term) :
    (TermContext.mset before ctx after).fill t = .mset (before ++ ctx.fill t :: after) := rfl

@[simp] theorem applySubst_nil (t : Term) : applySubst [] t = t := rfl
@[simp] theorem applySubst_cons (v : String) (s : Term) (σ : Subst) (t : Term) :
    applySubst ((v, s) :: σ) t = applySubst σ (substOne v s t) := rfl

@[simp] theorem substOne_var (v s_var : String) (s : Term) :
    substOne v s (.var s_var) = if s_var = v then s else .var s_var := rfl
@[simp] theorem substOne_atom_ground (v : String) (s : Term) (g : Ground) :
    substOne v s (.atom (.ground g)) = .atom (.ground g) := rfl
@[simp] theorem substOne_atom_builtin (v : String) (s : Term) (b : Builtin) :
    substOne v s (.atom (.builtin b)) = .atom (.builtin b) := rfl
@[simp] theorem substOne_str (v : String) (s : Term) (str : String) :
    substOne v s (.str str) = .str str := rfl
@[simp] theorem substOne_int64 (v : String) (s : Term) (n : Int64) :
    substOne v s (.int64 n) = .int64 n := rfl
@[simp] theorem substOne_bool (v : String) (s : Term) (b : Bool) :
    substOne v s (.bool b) = .bool b := rfl
@[simp] theorem substOne_list (v : String) (s : Term) (ts : List Term) :
    substOne v s (.list ts) = .list (ts.map (substOne v s)) := by
  simp only [substOne, substOneList_eq_map]
@[simp] theorem substOne_addTerm (v : String) (s t₁ t₂ : Term) :
    substOne v s (.addTerm t₁ t₂) = .addTerm (substOne v s t₁) (substOne v s t₂) := by
  simp [Term.addTerm, substOne]

@[simp] theorem freeVars_var (v : String) : freeVars (.var v) = {v} := rfl
@[simp] theorem freeVars_str (s : String) : freeVars (.str s) = ∅ := rfl
@[simp] theorem freeVars_int64 (n : Int64) : freeVars (.int64 n) = ∅ := rfl
@[simp] theorem freeVars_bool (b : Bool) : freeVars (.bool b) = ∅ := rfl

@[simp] theorem insensitive_zero (t : Term) : insensitive t 0 := by
  intro _ _ h; simp at h

theorem insensitive_iff {t : Term} {k : Multiset Term} :
    insensitive t k ↔ ∀ t' u, Term.eqTerm t' u ∈ k → unify t t' = none := Iff.rfl

@[simp] theorem Term.str_inj {s₁ s₂ : String} : Term.str s₁ = Term.str s₂ ↔ s₁ = s₂ := by
  simp [Term.str]
@[simp] theorem Term.int64_inj {n₁ n₂ : Int64} : Term.int64 n₁ = Term.int64 n₂ ↔ n₁ = n₂ := by
  simp [Term.int64]
theorem Term.eqTerm_inj {t₁ u₁ t₂ u₂ : Term} :
    Term.eqTerm t₁ u₁ = Term.eqTerm t₂ u₂ ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [Term.eqTerm]
@[simp] theorem Term.addAtomTerm_inj {t₁ t₂ : Term} :
    Term.addAtomTerm t₁ = Term.addAtomTerm t₂ ↔ t₁ = t₂ := by
  simp [Term.addAtomTerm]
@[simp] theorem Term.remAtomTerm_inj {t₁ t₂ : Term} :
    Term.remAtomTerm t₁ = Term.remAtomTerm t₂ ↔ t₁ = t₂ := by
  simp [Term.remAtomTerm]
theorem Term.transformTerm_inj {t₁ u₁ t₂ u₂ : Term} :
    Term.transformTerm t₁ u₁ = Term.transformTerm t₂ u₂ ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [Term.transformTerm]

@[simp] theorem Term.addAtomTerm_ne_eqTerm (t t₁ u₁ : Term) :
    Term.addAtomTerm t ≠ Term.eqTerm t₁ u₁ := by simp [Term.addAtomTerm, Term.eqTerm]
@[simp] theorem Term.remAtomTerm_ne_eqTerm (t t₁ u₁ : Term) :
    Term.remAtomTerm t ≠ Term.eqTerm t₁ u₁ := by simp [Term.remAtomTerm, Term.eqTerm]
@[simp] theorem Term.str_ne_transformTerm (s : String) (t u : Term) :
    Term.str s ≠ Term.transformTerm t u := by simp [Term.str, Term.transformTerm]
@[simp] theorem Term.str_ne_addAtomTerm (s : String) (t : Term) :
    Term.str s ≠ Term.addAtomTerm t := by simp [Term.str, Term.addAtomTerm]
@[simp] theorem Term.str_ne_remAtomTerm (s : String) (t : Term) :
    Term.str s ≠ Term.remAtomTerm t := by simp [Term.str, Term.remAtomTerm]
@[simp] theorem Term.transformTerm_ne_str (t u : Term) (s : String) :
    Term.transformTerm t u ≠ Term.str s := by simp [Term.str, Term.transformTerm]
@[simp] theorem Term.addAtomTerm_ne_str (t : Term) (s : String) :
    Term.addAtomTerm t ≠ Term.str s := by simp [Term.str, Term.addAtomTerm]
@[simp] theorem Term.remAtomTerm_ne_str (t : Term) (s : String) :
    Term.remAtomTerm t ≠ Term.str s := by simp [Term.str, Term.remAtomTerm]

theorem Term.eqTerm_eq_list (t u : Term) :
    Term.eqTerm t u = .list [.atom (.builtin .eq), t, u] := rfl
theorem Term.transformTerm_eq_list (t u : Term) :
    Term.transformTerm t u = .list [.atom (.builtin .transform), t, u] := rfl
theorem Term.addAtomTerm_eq_list (t : Term) :
    Term.addAtomTerm t = .list [.atom (.builtin .addAtom), t] := rfl
theorem Term.remAtomTerm_eq_list (t : Term) :
    Term.remAtomTerm t = .list [.atom (.builtin .remAtom), t] := rfl
theorem Term.str_eq_atom (s : String) :
    Term.str s = .atom (.ground (.str s)) := rfl
theorem Term.int64_eq_atom (n : Int64) :
    Term.int64 n = .atom (.ground (.int64 n)) := rfl
theorem Term.bool_eq_atom (b : Bool) :
    Term.bool b = .atom (.ground (.bool b)) := rfl
theorem Term.var_eq_atom (v : String) :
    Term.var v = .atom (.var v) := rfl
theorem Term.addTerm_eq_list (t₁ t₂ : Term) :
    Term.addTerm t₁ t₂ = .list [.atom (.builtin .add), t₁, t₂] := rfl
theorem Term.mulTerm_eq_list (t₁ t₂ : Term) :
    Term.mulTerm t₁ t₂ = .list [.atom (.builtin .mul), t₁, t₂] := rfl

theorem unify_str_ne {s₁ s₂ : String} (hne : s₁ ≠ s₂) :
    unify (.str s₁) (.str s₂) = none :=
  unify_ground_ne (fun h ↦ hne (by injection h))

theorem unify_int64_ne {n₁ n₂ : Int64} (hne : n₁ ≠ n₂) :
    unify (.int64 n₁) (.int64 n₂) = none :=
  unify_ground_ne (fun h ↦ hne (by injection h))

end SyntaxAPI

end Papers.arxiv_2305_17218
