module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, "Denotational Semantics and
   a Fast Interpreter for jq", arXiv:2302.10576, https://arxiv.org/abs/2302.10576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Seq.Defs
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.Data.Seq.Basic

/-!
# Streams and Partial Streams for jq Denotational Semantics

This module defines finite stream approximations (`PartialStream`) and the ω-complete partial
order of lazy streams (`LazyStream`), used as the semantic domain for jq filter evaluation in
Michael Färber, *Denotational Semantics and a Fast Interpreter for jq* (`arXiv:2302.10576`).

## Main definitions

- `PartialStream`: finite prefix approximations (`div`, `nil`, `cons`) with computable `append`
  and `bind`.
- `LazyStream`: potentially infinite or divergent streams represented by a `Stream'.Seq` paired
  with a termination flag, forming an `OmegaCompletePartialOrder` with bottom `LazyStream.div`.
- `LazyStream.append`, `LazyStream.bind`: stream concatenation and monadic flat-map (`∑_{x ∈ s}`).

## Main results

- `LazyStream.instOmegaCompletePartialOrder`: `LazyStream α` is an ω-CPO.
- `LazyStream.append_assoc`, `LazyStream.bind_append`, `LazyStream.bind_assoc`: monoid and monad
  laws for lazy streams.
- `LazyStream.ωSup_append`, `LazyStream.ωSup_bind`: ω-Scott continuity of concatenation and bind.
-/

public section

namespace Papers.arxiv_2302_10576

open OmegaCompletePartialOrder

/-- Helper to build an `OmegaCompletePartialOrder.Chain` from a monotone function `ℕ → β`. -/
@[expose] public def mkChain {β : Type*} [Preorder β] (f : ℕ → β)
    (hf : ∀ i j, i ≤ j → f i ≤ f j) : Chain β :=
  ⟨f, fun _ _ h ↦ hf _ _ h⟩

/-- Evaluation of `mkChain`. -/
@[simp] public theorem mkChain_apply {β : Type*} [Preorder β] (f : ℕ → β)
    (hf : ∀ i j, i ≤ j → f i ≤ f j) (n : ℕ) : mkChain f hf n = f n := rfl

/-- Monotonicity of a `Chain` stated directly in terms of its coercion `⇑c`. -/
public theorem chain_mono {β : Type*} [Preorder β] (c : Chain β) {i j : ℕ} (h : i ≤ j) :
    c i ≤ c j :=
  c.monotone h

/-- Pointwise extensionality for `Chain`. -/
private theorem chain_ext {β : Type*} [Preorder β] {c₁ c₂ : Chain β} (h : ∀ n, c₁ n = c₂ n) :
    c₁ = c₂ :=
  Chain.ext (funext h)

/-! ### Finite Prefix Streams (`PartialStream`) -/

/-- A finite prefix approximation of a lazy stream, distinguishing clean termination (`nil`)
from out-of-fuel / non-termination (`div`). -/
public inductive PartialStream (α : Type*) : Type _ where
  /-- Non-termination / bottom approximation. -/
  | div
  /-- Cleanly terminated empty stream. -/
  | nil
  /-- Stream emitting `head` followed by `tail`. -/
  | cons (head : α) (tail : PartialStream α)
  deriving DecidableEq, Repr

namespace PartialStream

variable {α β γ : Type*}

/-- Singleton finite stream containing `a`. -/
@[expose] public def singleton (a : α) : PartialStream α := .cons a .nil

/-- Embed a finite `List` as a terminated `PartialStream`. -/
@[expose] public def ofList : List α → PartialStream α
  | [] => .nil
  | a :: l => .cons a (ofList l)

/-- Number of produced elements in a `PartialStream`. -/
@[expose] public def length : PartialStream α → ℕ
  | .div => 0
  | .nil => 0
  | .cons _ s => s.length + 1

/-- Prefix-refinement order on `PartialStream`: `.div` is bottom. -/
public inductive Le : PartialStream α → PartialStream α → Prop where
  | div (s : PartialStream α) : Le .div s
  | nil : Le .nil .nil
  | cons {a : α} {s t : PartialStream α} : Le s t → Le (.cons a s) (.cons a t)

public instance : LE (PartialStream α) := ⟨Le⟩

/-- Reflexivity of `PartialStream.Le`. -/
public theorem le_refl_aux : ∀ s : PartialStream α, Le s s
  | .div => .div _
  | .nil => .nil
  | .cons _ s => .cons (le_refl_aux s)

/-- Transitivity of `PartialStream.Le`. -/
public theorem le_trans_aux : ∀ {s t u : PartialStream α}, Le s t → Le t u → Le s u
  | .div, _, _, .div _, _ => .div _
  | .nil, .nil, .nil, .nil, .nil => .nil
  | .cons _ _, .cons _ _, .cons _ _, .cons h₁, .cons h₂ => .cons (le_trans_aux h₁ h₂)

/-- Antisymmetry of `PartialStream.Le`. -/
public theorem le_antisymm_aux : ∀ {s t : PartialStream α}, Le s t → Le t s → s = t
  | .div, .div, _, _ => rfl
  | .nil, .nil, _, _ => rfl
  | .cons _ _, .cons _ _, .cons h₁, .cons h₂ => congrArg _ (le_antisymm_aux h₁ h₂)

public instance : PartialOrder (PartialStream α) where
  le := Le
  le_refl := le_refl_aux
  le_trans _ _ _ := le_trans_aux
  le_antisymm _ _ := le_antisymm_aux

/-- Every `PartialStream` refines `.div`. -/
@[simp] public theorem div_le (s : PartialStream α) : PartialStream.div ≤ s := .div s

/-- `.cons` preserves prefix order. -/
public theorem cons_le_cons {a : α} {s t : PartialStream α} (h : s ≤ t) :
    PartialStream.cons a s ≤ PartialStream.cons a t := .cons h

/-- Concatenation of `PartialStream`s (strict in the first argument reaching `.nil`). -/
@[expose] public def append : PartialStream α → PartialStream α → PartialStream α
  | .div, _ => .div
  | .nil, t => t
  | .cons a s, t => .cons a (append s t)

/-- Monadic bind (`∑_{x ∈ s} f x`) on `PartialStream`. -/
@[expose] public def bind : PartialStream α → (α → PartialStream β) → PartialStream β
  | .div, _ => .div
  | .nil, _ => .nil
  | .cons a s, f => append (f a) (bind s f)

/-- `append` on `.div`. -/
@[simp] public theorem div_append (t : PartialStream α) : append .div t = .div := rfl

/-- `append` on `.nil` on the left. -/
@[simp] public theorem nil_append (t : PartialStream α) : append .nil t = t := rfl

/-- `append` on `.cons`. -/
@[simp] public theorem cons_append (a : α) (s t : PartialStream α) :
    append (.cons a s) t = .cons a (append s t) := rfl

/-- `append` on `.nil` on the right. -/
@[simp] public theorem append_nil : ∀ s : PartialStream α, append s .nil = s
  | .div => rfl
  | .nil => rfl
  | .cons a s => by simp [append_nil s]

/-- Associativity of `PartialStream.append`. -/
public theorem append_assoc : ∀ s t u : PartialStream α,
    append (append s t) u = append s (append t u)
  | .div, _, _ => rfl
  | .nil, _, _ => rfl
  | .cons a s, t, u => by simp [append_assoc s t u]

/-- Monotonicity of `PartialStream.append`. -/
public theorem append_mono {s₁ s₂ t₁ t₂ : PartialStream α} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    append s₁ t₁ ≤ append s₂ t₂ := by
  induction hs with
  | div _ => exact .div _
  | nil => exact ht
  | cons _ ih => exact .cons ih

/-- `bind` on `.div`. -/
@[simp] public theorem bind_div (f : α → PartialStream β) : bind .div f = .div := rfl

/-- `bind` on `.nil`. -/
@[simp] public theorem bind_nil (f : α → PartialStream β) : bind .nil f = .nil := rfl

/-- `bind` on `.cons`. -/
@[simp] public theorem bind_cons (a : α) (s : PartialStream α) (f : α → PartialStream β) :
    bind (.cons a s) f = append (f a) (bind s f) := rfl

/-- `bind` on `.singleton`. -/
@[simp] public theorem bind_singleton (a : α) (f : α → PartialStream β) :
    bind (singleton a) f = f a := by
  simp [singleton]

/-- `bind` distributes over `append`. -/
public theorem bind_append (s t : PartialStream α) (f : α → PartialStream β) :
    bind (append s t) f = append (bind s f) (bind t f) := by
  induction s with
  | div => rfl
  | nil => rfl
  | cons a s ih => simp [ih, append_assoc]

/-- Associativity of `PartialStream.bind`. -/
public theorem bind_assoc (s : PartialStream α) (f : α → PartialStream β)
    (g : β → PartialStream γ) :
    bind (bind s f) g = bind s (fun a ↦ bind (f a) g) := by
  induction s with
  | div => rfl
  | nil => rfl
  | cons a s ih => simp [bind_append, ih]

/-- Monotonicity of `PartialStream.bind`. -/
public theorem bind_mono {s₁ s₂ : PartialStream α} {f₁ f₂ : α → PartialStream β}
    (hs : s₁ ≤ s₂) (hf : ∀ a, f₁ a ≤ f₂ a) :
    bind s₁ f₁ ≤ bind s₂ f₂ := by
  induction hs with
  | div _ => exact .div _
  | nil => exact .nil
  | cons _ ih => exact append_mono (hf _) ih

/-- Congruence of `PartialStream.bind` on the function argument. -/
public theorem bind_congr_fun {s : PartialStream α} {f g : α → PartialStream β}
    (h : ∀ a, f a = g a) : bind s f = bind s g := by
  induction s with
  | div => rfl
  | nil => rfl
  | cons a s ih => simp [h a, ih]

/-- `ofList` sends `[]` to `.nil`. -/
@[simp] public theorem ofList_nil : ofList ([] : List α) = .nil := rfl

/-- `ofList` sends `a :: l` to `.cons a (ofList l)`. -/
@[simp] public theorem ofList_cons (a : α) (l : List α) :
    ofList (a :: l) = .cons a (ofList l) := rfl

/-- `singleton a` equals `.cons a .nil`. -/
public theorem singleton_eq_cons (a : α) : singleton a = .cons a .nil := rfl

/-- `ofList` on a singleton list equals `singleton`. -/
public theorem ofList_singleton (a : α) : ofList [a] = singleton a := rfl

/-- `ofList` preserves concatenation. -/
public theorem ofList_append (l₁ l₂ : List α) :
    ofList (l₁ ++ l₂) = append (ofList l₁) (ofList l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- `ofList` intertwines `List.flatMap` with `PartialStream.bind`. -/
public theorem ofList_flatMap (l : List α) (f : α → List β) :
    ofList (l.flatMap f) = bind (ofList l) (fun a ↦ ofList (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ofList_append, ih]

end PartialStream

/-! ### Lazy Streams (`LazyStream`) as an ω-CPO -/

/-- A potentially infinite or divergent lazy stream over `α`, represented by its underlying
`Stream'.Seq α` together with a termination flag `isFinished` distinguishing clean termination
from divergence. -/
@[ext]
public structure LazyStream (α : Type*) : Type _ where
  /-- The underlying stream of produced elements. -/
  seq : Stream'.Seq α
  /-- Whether the stream terminates cleanly after finitely many elements. -/
  isFinished : Bool
  /-- Every cleanly finished stream has a terminating underlying sequence. -/
  terminates_of_finished : isFinished = true → seq.Terminates

namespace LazyStream

variable {α β γ : Type*}

/-- Predicate asserting that the stream terminates cleanly after finitely many elements. -/
@[expose] public def finished (s : LazyStream α) : Prop := s.isFinished = true

/-- Element at 0-based index `n`, if produced. -/
public def get? (s : LazyStream α) (n : ℕ) : Option α := s.seq.get? n

/-- Divergent (bottom) stream producing no elements and never finishing. -/
public def div : LazyStream α where
  seq := .nil
  isFinished := false
  terminates_of_finished h := by cases h

/-- Empty cleanly finished stream `⟨⟩`. -/
public def nil : LazyStream α where
  seq := .nil
  isFinished := true
  terminates_of_finished _ := Stream'.Seq.terminates_nil

/-- Prepend an element `a` to a lazy stream `s`. -/
public def cons (a : α) (s : LazyStream α) : LazyStream α where
  seq := .cons a s.seq
  isFinished := s.isFinished
  terminates_of_finished h := Stream'.Seq.terminates_cons_iff.mpr (s.terminates_of_finished h)

/-- Singleton stream `⟨a⟩`. -/
public def singleton (a : α) : LazyStream α := cons a nil

/-- Tail of a lazy stream. -/
public def tail (s : LazyStream α) : LazyStream α where
  seq := s.seq.tail
  isFinished := s.isFinished
  terminates_of_finished h := by
    obtain ⟨n, hn⟩ := s.terminates_of_finished h
    refine ⟨n, ?_⟩
    change s.seq.tail.get? n = none
    rw [Stream'.Seq.get?_tail]
    exact Stream'.Seq.le_stable s.seq (Nat.le_succ n) hn

/-- Embed a finite `List` as a cleanly finished `LazyStream`. -/
public def ofList (l : List α) : LazyStream α where
  seq := Stream'.Seq.ofList l
  isFinished := true
  terminates_of_finished _ := ⟨l.length, by
    change (Stream'.Seq.ofList l).get? l.length = none
    rw [Stream'.Seq.ofList_get?]
    exact List.getElem?_eq_none (le_refl _)⟩

/-- Embed a `PartialStream` into `LazyStream`. -/
public def ofPartial : PartialStream α → LazyStream α
  | .div => div
  | .nil => nil
  | .cons a s => cons a (ofPartial s)

public instance : Inhabited (LazyStream α) := ⟨div⟩

/-- Extensionality in terms of `get?` and `finished`. -/
public theorem ext_get? {s t : LazyStream α} (hget : ∀ n, s.get? n = t.get? n)
    (hfin : s.finished ↔ t.finished) : s = t :=
  LazyStream.ext (Stream'.Seq.ext hget) (Bool.eq_iff_iff.mpr hfin)

/-- `get?` on `div`. -/
@[simp] public theorem get?_div (n : ℕ) : (@div α).get? n = none :=
  Stream'.Seq.get?_nil n

/-- `get?` on `nil`. -/
@[simp] public theorem get?_nil (n : ℕ) : (@nil α).get? n = none :=
  Stream'.Seq.get?_nil n

/-- `get?` at 0 on `cons`. -/
@[simp] public theorem get?_cons_zero (a : α) (s : LazyStream α) :
    (cons a s).get? 0 = some a :=
  Stream'.Seq.get?_cons_zero a s.seq

/-- `get?` at `n + 1` on `cons`. -/
@[simp] public theorem get?_cons_succ (a : α) (s : LazyStream α) (n : ℕ) :
    (cons a s).get? (n + 1) = s.get? n :=
  Stream'.Seq.get?_cons_succ a s.seq n

/-- `get?` on `tail`. -/
@[simp] public theorem get?_tail (s : LazyStream α) (n : ℕ) :
    s.tail.get? n = s.get? (n + 1) :=
  Stream'.Seq.get?_tail s.seq n

/-- `get?` on `ofList`. -/
@[simp] public theorem get?_ofList (l : List α) (n : ℕ) :
    (ofList l).get? n = l[n]? :=
  Stream'.Seq.ofList_get? l n

/-- `finished` of `div`. -/
@[simp] public theorem finished_div : ¬ (div : LazyStream α).finished := by
  simp [finished, div]

/-- `finished` of `nil`. -/
@[simp] public theorem finished_nil : (nil : LazyStream α).finished := by rfl

/-- `finished` of `cons`. -/
@[simp] public theorem finished_cons (a : α) (s : LazyStream α) :
    (cons a s).finished ↔ s.finished := by rfl

/-- `finished` of `singleton`. -/
@[simp] public theorem finished_singleton (a : α) : (singleton a).finished := by rfl

/-- `finished` of `ofList`. -/
@[simp] public theorem finished_ofList (l : List α) : (ofList l).finished := by rfl

/-- `finished` of `tail`. -/
@[simp] public theorem finished_tail (s : LazyStream α) : s.tail.finished ↔ s.finished := by rfl

/-- `tail` of `cons`. -/
@[simp] public theorem tail_cons (a : α) (s : LazyStream α) : (cons a s).tail = s :=
  ext_get? (fun n ↦ Stream'.Seq.get?_cons_succ a s.seq n) Iff.rfl

/-- `ofList` on `[]`. -/
@[simp] public theorem ofList_nil : ofList ([] : List α) = nil :=
  ext_get? (fun n ↦ by simp) Iff.rfl

/-- `ofList` on `a :: l`. -/
@[simp] public theorem ofList_cons (a : α) (l : List α) :
    ofList (a :: l) = cons a (ofList l) :=
  ext_get? (fun n ↦ by cases n <;> simp) Iff.rfl

/-- `ofList` on a singleton list. -/
public theorem ofList_singleton (a : α) : ofList [a] = singleton a := by
  simp [singleton]

/-- `ofList` is injective. -/
public theorem ofList_injective : Function.Injective (ofList : List α → LazyStream α) := by
  intro l₁ l₂ h
  exact Stream'.Seq.ofList_injective (congrArg LazyStream.seq h)

/-- Monotonicity of `get?`: if index `n` is defined, every earlier index `m ≤ n` is defined. -/
public theorem get?_ge_stable (s : LazyStream α) {a : α} {n m : ℕ} (hmn : m ≤ n)
    (h : s.get? n = some a) : ∃ b, s.get? m = some b :=
  Stream'.Seq.ge_stable s.seq hmn h

/-- If `s.get? 0 = some a`, then `s = cons a s.tail`. -/
public theorem eq_cons_tail_of_get?_zero {s : LazyStream α} {a : α} (h : s.get? 0 = some a) :
    s = cons a s.tail :=
  ext_get? (fun n ↦ by cases n with | zero => simpa using h | succ k => simp) Iff.rfl

/-- If `s.get? 0 = none` and `s.finished`, then `s = nil`. -/
public theorem eq_nil_of_get?_zero_none {s : LazyStream α} (h : s.get? 0 = none)
    (hfin : s.finished) : s = nil :=
  ext_get? (fun n ↦ Stream'.Seq.le_stable s.seq (Nat.zero_le n) h) (by simp [hfin])

/-- If `s.get? 0 = none` and `¬ s.finished`, then `s = div`. -/
public theorem eq_div_of_get?_zero_none {s : LazyStream α} (h : s.get? 0 = none)
    (hfin : ¬ s.finished) : s = div :=
  ext_get? (fun n ↦ Stream'.Seq.le_stable s.seq (Nat.zero_le n) h) (by simp [hfin])

/-- `ofPartial` on `.div`. -/
@[simp] public theorem ofPartial_div : ofPartial (.div : PartialStream α) = div := by
  simp [ofPartial]

/-- `ofPartial` on `.nil`. -/
@[simp] public theorem ofPartial_nil : ofPartial (.nil : PartialStream α) = nil := by
  simp [ofPartial]

/-- `ofPartial` on `.cons`. -/
@[simp] public theorem ofPartial_cons (a : α) (s : PartialStream α) :
    ofPartial (.cons a s) = cons a (ofPartial s) := by
  simp [ofPartial]

/-- `ofPartial` on `.singleton`. -/
@[simp] public theorem ofPartial_singleton (a : α) :
    ofPartial (PartialStream.singleton a) = singleton a := by
  simp [PartialStream.singleton, singleton]

/-- `ofPartial` on `PartialStream.ofList`. -/
@[simp] public theorem ofPartial_ofList (l : List α) :
    ofPartial (PartialStream.ofList l) = ofList l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-! #### Partial Order and ω-CPO Structure -/

public instance : PartialOrder (LazyStream α) where
  le s t := (∀ n a, s.get? n = some a → t.get? n = some a) ∧ (s.finished → t = s)
  le_refl _ := ⟨fun _ _ h ↦ h, fun _ ↦ rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨fun n a ha ↦ h₂.1 n a (h₁.1 n a ha),
     fun hf ↦ by have h21 := h₁.2 hf; subst h21; exact h₂.2 hf⟩
  le_antisymm s t h₁ h₂ := by
    apply ext_get?
    · intro n
      cases hs : s.get? n with
      | none =>
        cases ht : t.get? n with
        | none => rfl
        | some a => have := h₂.1 n a ht; rw [hs] at this; cases this
      | some a => exact (h₁.1 n a hs).symm
    · exact ⟨fun hf ↦ h₁.2 hf ▸ hf, fun hf ↦ h₂.2 hf ▸ hf⟩

/-- Characterization of `≤` on `LazyStream`. -/
public theorem le_iff {s t : LazyStream α} :
    s ≤ t ↔ (∀ n a, s.get? n = some a → t.get? n = some a) ∧ (s.finished → t = s) :=
  Iff.rfl

/-- `div` is the least element of `LazyStream α`. -/
@[simp] public theorem div_le (s : LazyStream α) : div ≤ s :=
  ⟨fun _ _ h ↦ by simp at h, fun h ↦ False.elim (finished_div h)⟩

/-- Any finished stream is maximal in `LazyStream α`. -/
public theorem eq_of_finished_le {s t : LazyStream α} (hf : s.finished) (h : s ≤ t) : t = s :=
  h.2 hf

/-- `cons` is monotone in its tail. -/
public theorem cons_mono {a : α} {s t : LazyStream α} (h : s ≤ t) :
    cons a s ≤ cons a t := by
  refine ⟨fun n b hb ↦ ?_, fun hf ↦ ?_⟩
  · cases n with
    | zero => simpa using hb
    | succ k => simpa using h.1 k b (by simpa using hb)
  · rw [h.2 hf]

/-- `tail` is monotone. -/
public theorem tail_mono {s t : LazyStream α} (h : s ≤ t) : s.tail ≤ t.tail := by
  refine ⟨fun n a ha ↦ ?_, fun hf ↦ ?_⟩
  · simpa using h.1 (n + 1) a (by simpa using ha)
  · rw [h.2 hf]

/-- `ofPartial` is monotone. -/
public theorem ofPartial_mono {s t : PartialStream α} (h : s ≤ t) :
    ofPartial s ≤ ofPartial t := by
  induction h with
  | div _ => exact div_le _
  | nil => exact le_refl _
  | cons _ ih => exact cons_mono ih

private theorem chain_get?_agree (c : Chain (LazyStream α)) {i j n : ℕ} {a b : α}
    (hi : (c i).get? n = some a) (hj : (c j).get? n = some b) : a = b := by
  rcases le_total i j with hij | hji
  · have h := (chain_mono c hij).1 n a hi
    rw [hj] at h; exact (Option.some.inj h).symm
  · have h := (chain_mono c hji).1 n b hj
    rw [hi] at h; exact Option.some.inj h

/-- Supremum of an ω-chain of `LazyStream`s. -/
public noncomputable def ωSupStream (c : Chain (LazyStream α)) : LazyStream α := by
  classical
  refine
    { seq :=
        ⟨fun n ↦
            if h : ∃ k, ((c k).get? n).isSome then (c (Classical.choose h)).get? n else none,
         ?_⟩
      isFinished := decide (∃ k, (c k).finished)
      terminates_of_finished := ?_ }
  · intro n hn
    dsimp only at hn ⊢
    split_ifs at hn with h0
    · exfalso
      have hspec := Classical.choose_spec h0
      rw [hn] at hspec
      simp at hspec
    · split_ifs with h1
      · exfalso
        have hspec := Classical.choose_spec h1
        cases hval : (c (Classical.choose h1)).get? (n + 1) with
        | none => simp [hval] at hspec
        | some a =>
          obtain ⟨b, hb⟩ := Stream'.Seq.ge_stable (c (Classical.choose h1)).seq (Nat.le_succ n) hval
          exact h0 ⟨Classical.choose h1, by rw [get?, hb]; rfl⟩
      · rfl
  · intro hfin
    rw [decide_eq_true_iff] at hfin
    rcases hfin with ⟨k, hk⟩
    obtain ⟨n, hn⟩ := (c k).terminates_of_finished hk
    refine ⟨n, ?_⟩
    change (if h : ∃ m, ((c m).get? n).isSome then (c (Classical.choose h)).get? n else none) = none
    split_ifs with h
    · set m := Classical.choose h
      have hm : ((c m).get? n).isSome := Classical.choose_spec h
      cases hmv : (c m).get? n with
      | none => simp [hmv] at hm
      | some a =>
        have hle : c m ≤ c k := by
          rcases le_total m k with hmk | hkm
          · exact chain_mono c hmk
          · rw [eq_of_finished_le hk (chain_mono c hkm)]
        have hck := hle.1 n a hmv
        have hnone : (c k).get? n = none := hn
        rw [hnone] at hck
        cases hck
    · rfl

/-- Characterization of `get? = some a` on `ωSupStream`. -/
public theorem get?_ωSupStream_eq_some (c : Chain (LazyStream α)) (n : ℕ) (a : α) :
    (ωSupStream c).get? n = some a ↔ ∃ k, (c k).get? n = some a := by
  classical
  constructor
  · intro h
    change (if h' : ∃ k, ((c k).get? n).isSome then
      (c (Classical.choose h')).get? n else none) = some a at h
    split_ifs at h with h'
    · exact ⟨Classical.choose h', h⟩
  · rintro ⟨k, hk⟩
    have hex : ∃ m, ((c m).get? n).isSome := ⟨k, by simp [hk]⟩
    change (if h' : ∃ m, ((c m).get? n).isSome then
      (c (Classical.choose h')).get? n else none) = some a
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    cases hval : (c (Classical.choose hex)).get? n with
    | none => simp [hval] at hspec
    | some b => exact congrArg some (chain_get?_agree c hval hk)

/-- Characterization of `get? = none` on `ωSupStream`. -/
public theorem get?_ωSupStream_eq_none (c : Chain (LazyStream α)) (n : ℕ) :
    (ωSupStream c).get? n = none ↔ ∀ k, (c k).get? n = none := by
  constructor
  · intro h k
    cases hk : (c k).get? n with
    | none => rfl
    | some a =>
      have := (get?_ωSupStream_eq_some c n a).mpr ⟨k, hk⟩
      rw [h] at this; cases this
  · intro h
    cases hs : (ωSupStream c).get? n with
    | none => rfl
    | some a =>
      obtain ⟨k, hk⟩ := (get?_ωSupStream_eq_some c n a).mp hs
      rw [h k] at hk; cases hk

/-- Characterization of `finished` on `ωSupStream`. -/
private theorem finished_ωSupStream (c : Chain (LazyStream α)) :
    (ωSupStream c).finished ↔ ∃ k, (c k).finished := by
  classical
  simp only [finished, ωSupStream]
  exact decide_eq_true_iff

/-- Every element of a chain lies below its `ωSupStream`. -/
public theorem le_ωSupStream (c : Chain (LazyStream α)) (k : ℕ) : c k ≤ ωSupStream c := by
  refine ⟨fun n a ha ↦ (get?_ωSupStream_eq_some c n a).mpr ⟨k, ha⟩, fun hk ↦ ?_⟩
  apply ext_get?
  · intro n
    cases hval : (c k).get? n with
    | some a => exact (get?_ωSupStream_eq_some c n a).mpr ⟨k, hval⟩
    | none =>
      rw [get?_ωSupStream_eq_none]
      intro m
      have hle : c m ≤ c k := by
        rcases le_total m k with hmk | hkm
        · exact chain_mono c hmk
        · rw [eq_of_finished_le hk (chain_mono c hkm)]
      cases hmv : (c m).get? n with
      | none => rfl
      | some a => have := hle.1 n a hmv; rw [hval] at this; cases this
  · rw [finished_ωSupStream]
    exact ⟨fun _ ↦ hk, fun _ ↦ ⟨k, hk⟩⟩

public noncomputable instance : OmegaCompletePartialOrder (LazyStream α) where
  ωSup := ωSupStream
  le_ωSup := le_ωSupStream
  ωSup_le c s hs := by
    refine ⟨fun n a ha ↦ ?_, fun hf ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (get?_ωSupStream_eq_some c n a).mp ha
      exact (hs k).1 n a hk
    · obtain ⟨k, hk⟩ := (finished_ωSupStream c).mp hf
      have hsk : s = c k := eq_of_finished_le hk (hs k)
      have hω : ωSupStream c = c k := eq_of_finished_le hk (le_ωSupStream c k)
      rw [hsk, hω]

/-- Pointwise congruence for `ωSup` on `LazyStream` chains. -/
public theorem ωSup_congr {c₁ c₂ : Chain (LazyStream α)} (h : ∀ n, c₁ n = c₂ n) :
    ωSup c₁ = ωSup c₂ :=
  congrArg ωSup (chain_ext h)

/-- `get? = some a` on `ωSup`. -/
public theorem get?_ωSup_eq_some (c : Chain (LazyStream α)) (n : ℕ) (a : α) :
    (ωSup c).get? n = some a ↔ ∃ k, (c k).get? n = some a :=
  get?_ωSupStream_eq_some c n a

/-- `get? = none` on `ωSup`. -/
public theorem get?_ωSup_eq_none (c : Chain (LazyStream α)) (n : ℕ) :
    (ωSup c).get? n = none ↔ ∀ k, (c k).get? n = none :=
  get?_ωSupStream_eq_none c n

/-- `finished` on `ωSup`. -/
public theorem finished_ωSup (c : Chain (LazyStream α)) :
    (ωSup c).finished ↔ ∃ k, (c k).finished :=
  finished_ωSupStream c

/-- Shifting a chain by `+ 1` does not change its `ωSup`. -/
public theorem ωSup_shift {β : Type*} [OmegaCompletePartialOrder β] (c : Chain β) :
    ωSup (mkChain (fun n ↦ c (n + 1)) (fun _ _ h ↦ chain_mono c (Nat.add_le_add_right h 1))) =
      ωSup c := by
  apply le_antisymm
  · rw [ωSup_le_iff]; intro i; exact le_ωSup c (i + 1)
  · rw [ωSup_le_iff]; intro i
    exact le_trans (chain_mono c (Nat.le_succ i))
      (le_ωSup (mkChain (fun n ↦ c (n + 1))
        (fun _ _ h ↦ chain_mono c (Nat.add_le_add_right h 1))) i)

/-- A chain that is eventually constant at `x` has `ωSup = x`. -/
public theorem ωSup_of_eventually_eq {β : Type*} [OmegaCompletePartialOrder β]
    (c : Chain β) (x : β) (N : ℕ) (hN : ∀ n ≥ N, c n = x) : ωSup c = x := by
  apply le_antisymm
  · rw [ωSup_le_iff]; intro i
    rcases le_total i N with hi | hi
    · exact le_trans (chain_mono c hi) (le_of_eq (hN N (le_refl _)))
    · exact le_of_eq (hN i hi)
  · rw [← hN N (le_refl _)]
    exact le_ωSup c N

/-- A constant chain has `ωSup` equal to its constant value. -/
public theorem ωSup_const {β : Type*} [OmegaCompletePartialOrder β] (x : β) :
    ωSup (mkChain (fun _ ↦ x) (fun _ _ _ ↦ le_refl _)) = x :=
  ωSup_of_eventually_eq _ x 0 (fun _ _ ↦ rfl)

/-- Pointwise dominance of chains implies `ωSup` inequality. -/
public theorem ωSup_mono_pointwise {β : Type*} [OmegaCompletePartialOrder β]
    {c₁ c₂ : Chain β} (h : ∀ n, c₁ n ≤ c₂ n) : ωSup c₁ ≤ ωSup c₂ :=
  ωSup_le_ωSup_of_le (fun i ↦ ⟨i, h i⟩)

/-- Swapping two nested `ωSup`s of a doubly monotone family. -/
public theorem ωSup_comm {β : Type*} [OmegaCompletePartialOrder β]
    (f : ℕ → ℕ → β)
    (hf₁ : ∀ m i j, i ≤ j → f i m ≤ f j m)
    (hf₂ : ∀ n i j, i ≤ j → f n i ≤ f n j) :
    ωSup (mkChain (fun n ↦ ωSup (mkChain (fun m ↦ f n m) (hf₂ n)))
      (fun _ _ h ↦ ωSup_mono_pointwise (fun m ↦ hf₁ m _ _ h))) =
    ωSup (mkChain (fun m ↦ ωSup (mkChain (fun n ↦ f n m) (hf₁ m)))
      (fun _ _ h ↦ ωSup_mono_pointwise (fun n ↦ hf₂ n _ _ h))) := by
  apply le_antisymm
  · rw [ωSup_le_iff]; intro n
    change ωSup (mkChain (fun m ↦ f n m) (hf₂ n)) ≤ _
    rw [ωSup_le_iff]; intro m
    exact le_trans (le_ωSup (mkChain (fun k ↦ f k m) (hf₁ m)) n)
      (le_ωSup (mkChain (fun j ↦ ωSup (mkChain (fun k ↦ f k j) (hf₁ j)))
        (fun _ _ h ↦ ωSup_mono_pointwise (fun k ↦ hf₂ k _ _ h))) m)
  · rw [ωSup_le_iff]; intro m
    change ωSup (mkChain (fun n ↦ f n m) (hf₁ m)) ≤ _
    rw [ωSup_le_iff]; intro n
    exact le_trans (le_ωSup (mkChain (fun j ↦ f n j) (hf₂ n)) m)
      (le_ωSup (mkChain (fun k ↦ ωSup (mkChain (fun j ↦ f k j) (hf₂ k)))
        (fun _ _ h ↦ ωSup_mono_pointwise (fun j ↦ hf₁ j _ _ h))) n)

/-- Diagonal equals nested `ωSup` for a doubly monotone family. -/
public theorem ωSup_diag {β : Type*} [OmegaCompletePartialOrder β]
    (f : ℕ → ℕ → β)
    (hf₁ : ∀ m i j, i ≤ j → f i m ≤ f j m)
    (hf₂ : ∀ n i j, i ≤ j → f n i ≤ f n j) :
    ωSup (mkChain (fun n ↦ f n n) (fun _ _ h ↦ le_trans (hf₁ _ _ _ h) (hf₂ _ _ _ h))) =
    ωSup (mkChain (fun n ↦ ωSup (mkChain (fun m ↦ f n m) (hf₂ n)))
      (fun _ _ h ↦ ωSup_mono_pointwise (fun m ↦ hf₁ m _ _ h))) := by
  apply le_antisymm
  · rw [ωSup_le_iff]; intro n
    exact le_trans (le_ωSup (mkChain (fun m ↦ f n m) (hf₂ n)) n)
      (le_ωSup (mkChain (fun k ↦ ωSup (mkChain (fun m ↦ f k m) (hf₂ k)))
        (fun _ _ h ↦ ωSup_mono_pointwise (fun m ↦ hf₁ m _ _ h))) n)
  · rw [ωSup_le_iff]; intro n
    change ωSup (mkChain (fun m ↦ f n m) (hf₂ n)) ≤ _
    rw [ωSup_le_iff]; intro m
    exact le_trans (le_trans (hf₁ m _ _ (le_max_left n m)) (hf₂ (max n m) _ _ (le_max_right n m)))
      (le_ωSup (mkChain (fun k ↦ f k k)
        (fun _ _ h ↦ le_trans (hf₁ _ _ _ h) (hf₂ _ _ _ h))) (max n m))

/-- `cons` preserves `ωSup`. -/
public theorem cons_ωSup (a : α) (c : Chain (LazyStream α)) :
    cons a (ωSup c) =
      ωSup (mkChain (fun n ↦ cons a (c n)) (fun _ _ h ↦ cons_mono (chain_mono c h))) := by
  apply ext_get?
  · intro n
    cases n with
    | zero =>
      rw [get?_cons_zero]
      symm; rw [get?_ωSup_eq_some]; exact ⟨0, get?_cons_zero a (c 0)⟩
    | succ k =>
      rw [get?_cons_succ]
      cases hval : (ωSup c).get? k with
      | some b =>
        symm; rw [get?_ωSup_eq_some]
        obtain ⟨m, hm⟩ := (get?_ωSup_eq_some c k b).mp hval
        exact ⟨m, by rw [mkChain_apply, get?_cons_succ]; exact hm⟩
      | none =>
        symm; rw [get?_ωSup_eq_none]; intro m
        rw [mkChain_apply, get?_cons_succ]
        exact (get?_ωSup_eq_none c k).mp hval m
  · simp [finished_ωSup]

/-- `tail` preserves `ωSup`. -/
public theorem tail_ωSup (c : Chain (LazyStream α)) :
    (ωSup c).tail =
      ωSup (mkChain (fun n ↦ (c n).tail) (fun _ _ h ↦ tail_mono (chain_mono c h))) := by
  apply ext_get?
  · intro n
    rw [get?_tail]
    cases hval : (ωSup c).get? (n + 1) with
    | some b =>
      symm; rw [get?_ωSup_eq_some]
      obtain ⟨m, hm⟩ := (get?_ωSup_eq_some c (n + 1) b).mp hval
      exact ⟨m, by rw [mkChain_apply, get?_tail]; exact hm⟩
    | none =>
      symm; rw [get?_ωSup_eq_none]; intro m
      rw [mkChain_apply, get?_tail]
      exact (get?_ωSup_eq_none c (n + 1)).mp hval m
  · simp [finished_ωSup]

/-! #### Stream Length (for Finished Streams) and Concatenation (`append`) -/

/-- Exact finite length of a finished `LazyStream`. -/
public noncomputable def finLength (s : LazyStream α) (h : s.finished) : ℕ :=
  s.seq.length (s.terminates_of_finished h)

/-- Elements strictly below `finLength` are `some`, and at/above `finLength` are `none`. -/
public theorem get?_eq_none_iff_finLength_le (s : LazyStream α) (h : s.finished) (n : ℕ) :
    s.get? n = none ↔ s.finLength h ≤ n := by
  have hterm := s.terminates_of_finished h
  change s.seq.TerminatedAt n ↔ Nat.find hterm ≤ n
  exact ⟨Nat.find_min' hterm,
    fun hle ↦ Stream'.Seq.terminated_stable s.seq hle (Nat.find_spec hterm)⟩

/-- Elements strictly below `finLength` are `isSome`. -/
public theorem isSome_get?_of_lt_finLength (s : LazyStream α) (h : s.finished) {n : ℕ}
    (hn : n < s.finLength h) : (s.get? n).isSome := by
  cases hval : s.get? n with
  | some _ => rfl
  | none =>
    have := (get?_eq_none_iff_finLength_le s h n).mp hval
    omega

/-- `finLength` of `nil` is `0`. -/
@[simp] public theorem finLength_nil : (nil : LazyStream α).finLength finished_nil = 0 := by
  have := (get?_eq_none_iff_finLength_le (nil : LazyStream α) finished_nil 0).mp (get?_nil 0)
  omega

/-- `finLength` of `cons a s` is `s.finLength + 1`. -/
@[simp] public theorem finLength_cons (a : α) (s : LazyStream α) (h : s.finished) :
    (cons a s).finLength ((finished_cons a s).mpr h) = s.finLength h + 1 := by
  have hc : (cons a s).finished := (finished_cons a s).mpr h
  apply le_antisymm
  · rw [← get?_eq_none_iff_finLength_le (cons a s) hc, get?_cons_succ]
    exact (get?_eq_none_iff_finLength_le s h (s.finLength h)).mpr (le_refl _)
  · by_contra hlt
    push Not at hlt
    have hpos : (cons a s).finLength hc ≠ 0 := by
      intro h0
      have hnone := (get?_eq_none_iff_finLength_le (cons a s) hc 0).mpr (by omega)
      simp at hnone
    have hnone := (get?_eq_none_iff_finLength_le (cons a s) hc ((cons a s).finLength hc)).mpr
      (le_refl _)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hk, get?_cons_succ] at hnone
    have hle := (get?_eq_none_iff_finLength_le s h k).mp hnone
    omega

/-- Concatenation `s₁ + s₂` of two `LazyStream`s. If `s₁` is unfinished (divergent or infinite),
`s₂` is never reached and `append s₁ s₂ = s₁`. -/
public noncomputable def append (s₁ s₂ : LazyStream α) : LazyStream α := by
  classical
  by_cases h₁ : s₁.finished
  · refine
      { seq :=
          ⟨fun n ↦ if n < s₁.finLength h₁ then s₁.get? n else s₂.get? (n - s₁.finLength h₁),
           ?_⟩
        isFinished := s₂.isFinished
        terminates_of_finished := ?_ }
    · intro n hn
      dsimp only at hn ⊢
      split_ifs at hn with h0
      · exfalso
        have := isSome_get?_of_lt_finLength s₁ h₁ h0
        simp [hn] at this
      · split_ifs with h1
        · omega
        · have hsub : n + 1 - s₁.finLength h₁ = (n - s₁.finLength h₁) + 1 := by omega
          rw [hsub]
          exact Stream'.Seq.le_stable s₂.seq (Nat.le_succ _) hn
    · intro h₂
      refine ⟨s₁.finLength h₁ + s₂.finLength h₂, ?_⟩
      change (if s₁.finLength h₁ + s₂.finLength h₂ < s₁.finLength h₁ then
        s₁.get? (s₁.finLength h₁ + s₂.finLength h₂) else
        s₂.get? (s₁.finLength h₁ + s₂.finLength h₂ - s₁.finLength h₁)) = none
      split_ifs with hlt
      · omega
      · rw [Nat.add_sub_cancel_left]
        exact (get?_eq_none_iff_finLength_le s₂ h₂ _).mpr (le_refl _)
  · exact s₁

/-- `append` when the first stream is unfinished. -/
public theorem append_of_not_finished {s₁ : LazyStream α} (h : ¬ s₁.finished) (s₂ : LazyStream α) :
    append s₁ s₂ = s₁ := by
  classical
  simp [append, h]

/-- `get?` of `append` when the first stream is finished. -/
public theorem get?_append_of_finished {s₁ : LazyStream α} (h₁ : s₁.finished)
    (s₂ : LazyStream α) (n : ℕ) :
    (append s₁ s₂).get? n =
      if n < s₁.finLength h₁ then s₁.get? n else s₂.get? (n - s₁.finLength h₁) := by
  classical
  simp only [append, h₁, ↓reduceDIte, get?]
  rfl

/-- `finished` of `append`. -/
@[simp] public theorem finished_append (s₁ s₂ : LazyStream α) :
    (append s₁ s₂).finished ↔ s₁.finished ∧ s₂.finished := by
  classical
  unfold append
  split_ifs with h₁ <;> simp [finished] at h₁ ⊢ <;> simp [h₁]

/-- `finLength` of `append` of two finished streams. -/
public theorem finLength_append {s₁ s₂ : LazyStream α} (h₁ : s₁.finished) (h₂ : s₂.finished) :
    (append s₁ s₂).finLength ((finished_append s₁ s₂).mpr ⟨h₁, h₂⟩) =
      s₁.finLength h₁ + s₂.finLength h₂ := by
  have h12 : (append s₁ s₂).finished := (finished_append s₁ s₂).mpr ⟨h₁, h₂⟩
  apply le_antisymm
  · rw [← get?_eq_none_iff_finLength_le _ h12, get?_append_of_finished h₁]
    split_ifs with hlt
    · omega
    · rw [Nat.add_sub_cancel_left]
      exact (get?_eq_none_iff_finLength_le s₂ h₂ _).mpr (le_refl _)
  · by_contra hlt
    push Not at hlt
    have hnone := (get?_eq_none_iff_finLength_le _ h12 _).mpr (le_refl _)
    rw [get?_append_of_finished h₁] at hnone
    split_ifs at hnone with hlt1
    · have := isSome_get?_of_lt_finLength s₁ h₁ hlt1; simp [hnone] at this
    · have hlt2 : (append s₁ s₂).finLength h12 - s₁.finLength h₁ < s₂.finLength h₂ := by omega
      have := isSome_get?_of_lt_finLength s₂ h₂ hlt2; simp [hnone] at this

/-- `div` is a left zero for `append`. -/
@[simp] public theorem div_append (s : LazyStream α) : append div s = div :=
  append_of_not_finished finished_div s

/-- `nil` is a left unit for `append`. -/
@[simp] public theorem nil_append (s : LazyStream α) : append nil s = s := by
  apply ext_get?
  · intro n; rw [get?_append_of_finished (s₂ := s) finished_nil]; simp
  · simp

/-- `nil` is a right unit for `append`. -/
@[simp] public theorem append_nil (s : LazyStream α) : append s nil = s := by
  by_cases h : s.finished
  · apply ext_get?
    · intro n
      rw [get?_append_of_finished h]
      split_ifs with hlt
      · rfl
      · simp [(get?_eq_none_iff_finLength_le s h n).mpr (by omega)]
    · simp [h]
  · exact append_of_not_finished h nil

/-- `cons` pulls out of `append`. -/
@[simp] public theorem cons_append (a : α) (s t : LazyStream α) :
    append (cons a s) t = cons a (append s t) := by
  by_cases h : s.finished
  · apply ext_get?
    · intro n
      have hc : (cons a s).finished := (finished_cons a s).mpr h
      rw [get?_append_of_finished hc, finLength_cons a s h]
      cases n with
      | zero => simp
      | succ k =>
        rw [get?_cons_succ (a := a) (s := append s t), get?_append_of_finished h]
        split_ifs with h1 h2 h2
        · exact get?_cons_succ a s k
        · omega
        · omega
        · congr 1; omega
    · simp [h]
  · have hnc : ¬ (cons a s).finished := by simpa using h
    rw [append_of_not_finished hnc, append_of_not_finished h]

/-- `singleton` followed by `append` is `cons`. -/
@[simp] public theorem singleton_append (a : α) (s : LazyStream α) :
    append (singleton a) s = cons a s := by
  rw [singleton, cons_append, nil_append s]

/-- Associativity of `LazyStream.append`. -/
public theorem append_assoc (s₁ s₂ s₃ : LazyStream α) :
    append (append s₁ s₂) s₃ = append s₁ (append s₂ s₃) := by
  by_cases h₁ : s₁.finished
  · by_cases h₂ : s₂.finished
    · apply ext_get?
      · intro n
        have h12 : (append s₁ s₂).finished := (finished_append s₁ s₂).mpr ⟨h₁, h₂⟩
        rw [get?_append_of_finished h12, finLength_append h₁ h₂, get?_append_of_finished h₁]
        by_cases h1lt : n < s₁.finLength h₁
        · have h12lt : n < s₁.finLength h₁ + s₂.finLength h₂ := by omega
          simp only [h12lt, h1lt, ↓reduceIte, get?_append_of_finished h₁]
        · by_cases h12lt : n < s₁.finLength h₁ + s₂.finLength h₂
          · have h2lt : n - s₁.finLength h₁ < s₂.finLength h₂ := by omega
            simp only [h12lt, h1lt, h2lt, ↓reduceIte, get?_append_of_finished h₁,
              get?_append_of_finished h₂]
          · have h2lt : ¬ (n - s₁.finLength h₁ < s₂.finLength h₂) := by omega
            rw [get?_append_of_finished h₁]
            simp only [h12lt, h1lt, ↓reduceIte]
            rw [get?_append_of_finished h₂]
            simp only [h2lt, ↓reduceIte]
            congr 1; omega
      · simp [h₁, h₂]
    · have h12 : ¬ (append s₁ s₂).finished := by simp [h₂]
      rw [append_of_not_finished h12, append_of_not_finished h₂]
  · have h12 : ¬ (append s₁ s₂).finished := by simp [h₁]
    rw [append_of_not_finished h12, append_of_not_finished h₁, append_of_not_finished h₁]

/-- `ofList` preserves `append`. -/
public theorem ofList_append (l₁ l₂ : List α) :
    ofList (l₁ ++ l₂) = append (ofList l₁) (ofList l₂) := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]

/-- `ofPartial` preserves `append`. -/
public theorem ofPartial_append (s t : PartialStream α) :
    ofPartial (PartialStream.append s t) = append (ofPartial s) (ofPartial t) := by
  induction s with
  | div => simp
  | nil => simp
  | cons a s ih => simp [ih]

/-- Monotonicity of `LazyStream.append` in both arguments. -/
public theorem append_mono {s₁ s₂ t₁ t₂ : LazyStream α} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    append s₁ t₁ ≤ append s₂ t₂ := by
  by_cases h₁ : s₁.finished
  · have heq := eq_of_finished_le h₁ hs
    rw [heq]
    refine ⟨fun n a ha ↦ ?_, fun hf ↦ ?_⟩
    · rw [get?_append_of_finished h₁] at ha ⊢
      split_ifs at ha ⊢ with hlt
      · exact ha
      · exact ht.1 _ a ha
    · have ht1 : t₁.finished := ((finished_append s₁ t₁).mp hf).2
      rw [eq_of_finished_le ht1 ht]
  · rw [append_of_not_finished h₁]
    by_cases h₂ : s₂.finished
    · refine ⟨fun n a ha ↦ ?_, fun hf ↦ absurd hf h₁⟩
      have ha2 := hs.1 n a ha
      have hlt : n < s₂.finLength h₂ := by
        by_contra hge
        have := (get?_eq_none_iff_finLength_le s₂ h₂ n).mpr (by omega)
        rw [ha2] at this; cases this
      rw [get?_append_of_finished h₂]
      simp [hlt, ha2]
    · rw [append_of_not_finished h₂]
      exact hs

/-- ω-Scott continuity of `LazyStream.append` in both arguments simultaneously. -/
public theorem ωSup_append (c₁ c₂ : Chain (LazyStream α)) :
    append (ωSup c₁) (ωSup c₂) =
      ωSup (mkChain (fun n ↦ append (c₁ n) (c₂ n))
        (fun _ _ h ↦ append_mono (chain_mono c₁ h) (chain_mono c₂ h))) := by
  apply le_antisymm
  · by_cases h₁ : (ωSup c₁).finished
    · obtain ⟨N, hN⟩ := (finished_ωSup c₁).mp h₁
      have hconst : ∀ n ≥ N, c₁ n = c₁ N := fun n hn ↦ eq_of_finished_le hN (chain_mono c₁ hn)
      have hω1 : ωSup c₁ = c₁ N := ωSup_of_eventually_eq c₁ (c₁ N) N hconst
      rw [hω1]
      refine ⟨fun n a ha ↦ ?_, fun hf ↦ ?_⟩
      · rw [get?_append_of_finished hN] at ha
        rw [get?_ωSup_eq_some]
        split_ifs at ha with hlt
        · refine ⟨N, ?_⟩
          rw [mkChain_apply, get?_append_of_finished hN]
          simp [hlt, ha]
        · obtain ⟨M, hM⟩ := (get?_ωSup_eq_some c₂ _ a).mp ha
          refine ⟨max N M, ?_⟩
          rw [mkChain_apply, hconst (max N M) (le_max_left N M), get?_append_of_finished hN]
          simp only [hlt, ↓reduceIte]
          exact (chain_mono c₂ (le_max_right N M)).1 _ a hM
      · have h₂ : (ωSup c₂).finished := ((finished_append (c₁ N) (ωSup c₂)).mp hf).2
        obtain ⟨M, hM⟩ := (finished_ωSup c₂).mp h₂
        have hconst₂ : ∀ n ≥ M, c₂ n = c₂ M := fun n hn ↦ eq_of_finished_le hM (chain_mono c₂ hn)
        have hω2 : ωSup c₂ = c₂ M := ωSup_of_eventually_eq c₂ (c₂ M) M hconst₂
        rw [hω2]
        exact ωSup_of_eventually_eq _ (append (c₁ N) (c₂ M)) (max N M) fun n hn ↦ by
          rw [mkChain_apply, hconst n (le_trans (le_max_left N M) hn),
            hconst₂ n (le_trans (le_max_right N M) hn)]
    · rw [append_of_not_finished h₁, ωSup_le_iff]
      intro k
      have hnk : ¬ (c₁ k).finished := fun hk ↦ h₁ ((finished_ωSup c₁).mpr ⟨k, hk⟩)
      have heq : c₁ k = append (c₁ k) (c₂ k) := (append_of_not_finished hnk (c₂ k)).symm
      rw [heq]
      exact le_ωSup (mkChain (fun n ↦ append (c₁ n) (c₂ n))
        (fun _ _ h ↦ append_mono (chain_mono c₁ h) (chain_mono c₂ h))) k
  · rw [ωSup_le_iff]
    intro k
    exact append_mono (le_ωSup c₁ k) (le_ωSup c₂ k)

/-! #### Finite Prefix Extraction and Monadic `bind` -/

/-- Extract a finite `PartialStream` prefix of length at most `k` from a `LazyStream`. -/
public noncomputable def takePrefix : ℕ → LazyStream α → PartialStream α
  | 0, _ => .div
  | k + 1, s =>
    match s.get? 0 with
    | some a => .cons a (takePrefix k s.tail)
    | none => if s.isFinished then .nil else .div

/-- `takePrefix` at `0`. -/
@[simp] public theorem takePrefix_zero (s : LazyStream α) : takePrefix 0 s = .div := by rfl

/-- `takePrefix` at `k + 1` on `div`. -/
@[simp] public theorem takePrefix_succ_div (k : ℕ) :
    takePrefix (k + 1) (@div α) = .div := by
  simp only [takePrefix, get?_div]
  rfl

/-- `takePrefix` at `k + 1` on `nil`. -/
@[simp] public theorem takePrefix_succ_nil (k : ℕ) :
    takePrefix (k + 1) (@nil α) = .nil := by
  simp only [takePrefix, get?_nil]
  rfl

/-- `takePrefix` at `k + 1` on `cons`. -/
@[simp] public theorem takePrefix_succ_cons (k : ℕ) (a : α) (s : LazyStream α) :
    takePrefix (k + 1) (cons a s) = .cons a (takePrefix k s) := by
  rw [takePrefix]
  simp [tail_cons a s]

/-- `takePrefix` is monotone in `k : ℕ`. -/
public theorem takePrefix_mono_nat {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (s : LazyStream α) :
    takePrefix k₁ s ≤ takePrefix k₂ s := by
  induction k₁ generalizing k₂ s with
  | zero => exact PartialStream.div_le _
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    simp only [takePrefix]
    cases h0 : s.get? 0 with
    | some a => exact PartialStream.cons_le_cons (ih (Nat.le_of_succ_le_succ hk) s.tail)
    | none => exact le_refl _

/-- `takePrefix` is monotone in the stream `s`. -/
public theorem takePrefix_mono_stream (k : ℕ) {s t : LazyStream α} (h : s ≤ t) :
    takePrefix k s ≤ takePrefix k t := by
  induction k generalizing s t with
  | zero => exact PartialStream.div_le _
  | succ k ih =>
    simp only [takePrefix]
    cases hs0 : s.get? 0 with
    | some a =>
      have ht0 := h.1 0 a hs0
      simp only [ht0]
      exact PartialStream.cons_le_cons (ih (tail_mono h))
    | none =>
      by_cases hsf : s.finished
      · have heq := eq_of_finished_le hsf h
        rw [heq, hs0]
      · have hfalse : s.isFinished = false := Bool.eq_false_iff.mpr hsf
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact PartialStream.div_le _

/-- `ofPartial (takePrefix k s)` approximates `s` from below. -/
public theorem ofPartial_takePrefix_le (k : ℕ) (s : LazyStream α) :
    ofPartial (takePrefix k s) ≤ s := by
  induction k generalizing s with
  | zero => exact div_le s
  | succ k ih =>
    simp only [takePrefix]
    cases h0 : s.get? 0 with
    | some a =>
      rw [ofPartial_cons, eq_cons_tail_of_get?_zero h0]
      exact cons_mono (ih s.tail)
    | none =>
      dsimp only
      split_ifs with hf
      · rw [ofPartial_nil, eq_nil_of_get?_zero_none h0 hf]
      · exact div_le s

/-- `takePrefix` recovers a `PartialStream` once `k > ps.length`. -/
public theorem takePrefix_ofPartial_eq {k : ℕ} {ps : PartialStream α} (hk : ps.length < k) :
    takePrefix k (ofPartial ps) = ps := by
  induction ps generalizing k with
  | div => obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp
  | nil => obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp
  | cons a s ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [PartialStream.length] at hk
    have hlt : s.length < m := Nat.lt_of_succ_lt_succ hk
    simp [ih hlt]

/-- Every `LazyStream` is the `ωSup` of its finite prefixes. -/
public theorem ωSup_takePrefix (s : LazyStream α) :
    ωSup (mkChain (fun k ↦ ofPartial (takePrefix k s))
      (fun _ _ h ↦ ofPartial_mono (takePrefix_mono_nat h s))) = s := by
  apply le_antisymm
  · rw [ωSup_le_iff]; intro k; exact ofPartial_takePrefix_le k s
  · refine ⟨fun n a ha ↦ ?_, fun hf ↦ ?_⟩
    · rw [get?_ωSup_eq_some]
      refine ⟨n + 1, ?_⟩
      induction n generalizing s with
      | zero =>
        rw [mkChain_apply, eq_cons_tail_of_get?_zero ha, takePrefix_succ_cons,
          ofPartial_cons, get?_cons_zero]
      | succ n ih =>
        rw [mkChain_apply]
        obtain ⟨b, hb⟩ := Stream'.Seq.ge_stable s.seq (Nat.zero_le (n + 1)) ha
        rw [eq_cons_tail_of_get?_zero hb, takePrefix_succ_cons, ofPartial_cons, get?_cons_succ]
        exact ih s.tail (by simpa [get?_tail] using ha)
    · have hk : ∀ (m : ℕ) (t : LazyStream α) (ht : t.finished),
          t.finLength ht ≤ m → ofPartial (takePrefix (m + 1) t) = t := by
        intro m
        induction m with
        | zero =>
          intro t ht hlen
          have h0 : t.get? 0 = none := (get?_eq_none_iff_finLength_le t ht 0).mpr (by omega)
          rw [eq_nil_of_get?_zero_none h0 ht]; simp
        | succ m ih =>
          intro t ht hlen
          cases h0 : t.get? 0 with
          | none => rw [eq_nil_of_get?_zero_none h0 ht]; simp
          | some a =>
            have ht' := eq_cons_tail_of_get?_zero h0
            have htail : t.tail.finished := (finished_tail t).mpr ht
            have hlen_cons : t.finLength ht = t.tail.finLength htail + 1 := by
              have hcongr : ∀ {u v : LazyStream α} (hu : u.finished) (hv : v.finished),
                  u = v → u.finLength hu = v.finLength hv := by
                rintro u _ hu hv rfl; rfl
              rw [hcongr ht ((finished_cons a t.tail).mpr htail) ht', finLength_cons a t.tail htail]
            conv_lhs => rw [ht', takePrefix_succ_cons, ofPartial_cons]
            rw [ih t.tail htail (by omega)]
            exact ht'.symm
      exact ωSup_of_eventually_eq _ s (s.finLength hf + 1) fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact hk m s hf (by omega)

/-- Fold a `PartialStream` with a function into `LazyStream` using `append`. -/
public noncomputable def bindPartial : PartialStream α → (α → LazyStream β) → LazyStream β
  | .div, _ => div
  | .nil, _ => nil
  | .cons a s, f => append (f a) (bindPartial s f)

/-- `bindPartial` on `.div`. -/
@[simp] public theorem bindPartial_div (f : α → LazyStream β) :
    bindPartial .div f = div := by rfl

/-- `bindPartial` on `.nil`. -/
@[simp] public theorem bindPartial_nil (f : α → LazyStream β) :
    bindPartial .nil f = nil := by rfl

/-- `bindPartial` on `.cons`. -/
@[simp] public theorem bindPartial_cons (a : α) (s : PartialStream α) (f : α → LazyStream β) :
    bindPartial (.cons a s) f = append (f a) (bindPartial s f) := by rfl

/-- Monotonicity of `bindPartial`. -/
public theorem bindPartial_mono {s₁ s₂ : PartialStream α} {f₁ f₂ : α → LazyStream β}
    (hs : s₁ ≤ s₂) (hf : ∀ a, f₁ a ≤ f₂ a) :
    bindPartial s₁ f₁ ≤ bindPartial s₂ f₂ := by
  induction hs with
  | div _ => exact div_le _
  | nil => exact le_refl _
  | cons _ ih => exact append_mono (hf _) ih

/-- Monadic bind (`∑_{x ∈ s} f x`) on `LazyStream`, defined as the ω-supremum over finite
prefixes of `s`. -/
public noncomputable def bind (s : LazyStream α) (f : α → LazyStream β) : LazyStream β :=
  ωSup (mkChain (fun k ↦ bindPartial (takePrefix k s) f)
    (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_nat h s) (fun _ ↦ le_refl _)))

/-- `bind` on `div`. -/
@[simp] public theorem bind_div (f : α → LazyStream β) : bind div f = div := by
  unfold bind
  exact ωSup_of_eventually_eq _ div 1 fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp

/-- `bind` on `nil`. -/
@[simp] public theorem bind_nil (f : α → LazyStream β) : bind nil f = nil := by
  unfold bind
  exact ωSup_of_eventually_eq _ nil 1 fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp

/-- `bind` on `cons`. -/
@[simp] public theorem bind_cons (a : α) (s : LazyStream α) (f : α → LazyStream β) :
    bind (cons a s) f = append (f a) (bind s f) := by
  unfold bind
  rw [← ωSup_shift]
  have h2 := ωSup_append
    (mkChain (fun _ ↦ f a) (fun _ _ _ ↦ le_refl _))
    (mkChain (fun n ↦ bindPartial (takePrefix n s) f)
      (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_nat h s) (fun _ ↦ le_refl _)))
  rw [ωSup_const] at h2
  rw [h2]
  exact congrArg ωSup (chain_ext fun n ↦ by simp)

/-- `bind` on `singleton`. -/
@[simp] public theorem bind_singleton (a : α) (f : α → LazyStream β) :
    bind (singleton a) f = f a := by
  simp [singleton]

/-- `bind` on `ofPartial` equals `bindPartial`. -/
public theorem bind_ofPartial (ps : PartialStream α) (f : α → LazyStream β) :
    bind (ofPartial ps) f = bindPartial ps f := by
  induction ps with
  | div => simp
  | nil => simp
  | cons a s ih => simp [ih]

/-- `ofPartial` preserves `bind`. -/
public theorem ofPartial_bind (ps : PartialStream α) (f : α → PartialStream β) :
    ofPartial (PartialStream.bind ps f) = bind (ofPartial ps) (fun a ↦ ofPartial (f a)) := by
  induction ps with
  | div => simp
  | nil => simp
  | cons a s ih => simp [ofPartial_append, ih]

/-- `ofList` intertwines `List.flatMap` with `LazyStream.bind`. -/
public theorem ofList_flatMap (l : List α) (f : α → List β) :
    ofList (l.flatMap f) = bind (ofList l) (fun a ↦ ofList (f a)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ofList_append, ih]

/-- Monotonicity of `LazyStream.bind`. -/
public theorem bind_mono {s₁ s₂ : LazyStream α} {f₁ f₂ : α → LazyStream β}
    (hs : s₁ ≤ s₂) (hf : ∀ a, f₁ a ≤ f₂ a) :
    bind s₁ f₁ ≤ bind s₂ f₂ :=
  ωSup_mono_pointwise fun k ↦ bindPartial_mono (takePrefix_mono_stream k hs) hf

/-- Congruence of `LazyStream.bind` on the function argument. -/
public theorem bind_congr_fun {s : LazyStream α} {f g : α → LazyStream β}
    (h : ∀ a, f a = g a) : bind s f = bind s g := by
  have hf : f = g := funext h
  rw [hf]

private theorem bindPartial_takePrefix_ωSup (k : ℕ) (c : Chain (LazyStream α))
    (f : ℕ → α → LazyStream β) (hf : ∀ a i j, i ≤ j → f i a ≤ f j a) :
    bindPartial (takePrefix k (ωSup c)) (fun a ↦ ωSup (mkChain (fun n ↦ f n a) (hf a))) =
      ωSup (mkChain (fun n ↦ bindPartial (takePrefix k (c n)) (f n))
        (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_stream k (chain_mono c h))
          (fun a ↦ hf a _ _ h))) := by
  induction k generalizing c with
  | zero => simp [ωSup_const]
  | succ k ih =>
    cases h0 : (ωSup c).get? 0 with
    | some a =>
      obtain ⟨N, hN⟩ := (get?_ωSup_eq_some c 0 a).mp h0
      have hge : ∀ n ≥ N, (c n).get? 0 = some a := fun n hn ↦ (chain_mono c hn).1 0 a hN
      have htail := tail_ωSup c
      have hlhs : bindPartial (takePrefix (k + 1) (ωSup c))
            (fun x ↦ ωSup (mkChain (fun n ↦ f n x) (hf x))) =
          append (ωSup (mkChain (fun n ↦ f n a) (hf a)))
            (bindPartial (takePrefix k (ωSup c).tail)
              (fun x ↦ ωSup (mkChain (fun n ↦ f n x) (hf x)))) := by
        simp [takePrefix, h0]
      rw [hlhs, htail, ih, ωSup_append]
      apply le_antisymm
      · rw [ωSup_le_iff]; intro n
        have hm := le_max_left n N
        have hmN := le_max_right n N
        have hstep : append (f n a) (bindPartial (takePrefix k (c n).tail) (f n)) ≤
            bindPartial (takePrefix (k + 1) (c (max n N))) (f (max n N)) := by
          simp only [takePrefix, hge (max n N) hmN, bindPartial_cons]
          exact append_mono (hf a _ _ hm)
            (bindPartial_mono (takePrefix_mono_stream k (tail_mono (chain_mono c hm)))
              (fun x ↦ hf x _ _ hm))
        exact le_trans hstep
          (le_ωSup (mkChain (fun m ↦ bindPartial (takePrefix (k + 1) (c m)) (f m))
            (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_stream (k + 1) (chain_mono c h))
              (fun x ↦ hf x _ _ h))) (max n N))
      · rw [ωSup_le_iff]; intro n
        have hm := le_max_left n N
        have hmN := le_max_right n N
        have hstep : bindPartial (takePrefix (k + 1) (c n)) (f n) ≤
            append (f (max n N) a)
              (bindPartial (takePrefix k (c (max n N)).tail) (f (max n N))) := by
          have := bindPartial_mono (takePrefix_mono_stream (k + 1) (chain_mono c hm))
            (fun x ↦ hf x _ _ hm)
          simpa [takePrefix, hge (max n N) hmN] using this
        refine le_trans hstep ?_
        have hle := le_ωSup (mkChain (fun m ↦
          append (mkChain (fun j ↦ f j a) (hf a) m)
            (mkChain (fun j ↦ bindPartial (takePrefix k (mkChain (fun r ↦ (c r).tail)
              (fun _ _ h ↦ tail_mono (chain_mono c h)) j)) (f j))
              (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_stream k (tail_mono (chain_mono c h)))
                (fun x ↦ hf x _ _ h)) m))
          (fun _ _ h ↦ append_mono (hf a _ _ h)
            (bindPartial_mono (takePrefix_mono_stream k (tail_mono (chain_mono c h)))
              (fun x ↦ hf x _ _ h)))) (max n N)
        simpa only [mkChain_apply] using hle
    | none =>
      by_cases hfin : (ωSup c).finished
      · obtain ⟨N, hN⟩ := (finished_ωSup c).mp hfin
        have hnil : c N = nil := eq_nil_of_get?_zero_none ((get?_ωSup_eq_none c 0).mp h0 N) hN
        have hconst : ∀ n ≥ N, c n = nil := fun n hn ↦ by
          rw [eq_of_finished_le hN (chain_mono c hn), hnil]
        have hlhs : takePrefix (k + 1) (ωSup c) = .nil := by
          have ht : (ωSup c).isFinished = true := hfin
          simp [takePrefix, h0, ht]
        rw [hlhs, bindPartial_nil]
        symm
        exact ωSup_of_eventually_eq _ nil N fun n hn ↦ by
          rw [mkChain_apply, hconst n hn, takePrefix_succ_nil, bindPartial_nil]
      · have hdiv : ∀ n, c n = div := fun n ↦
          eq_div_of_get?_zero_none ((get?_ωSup_eq_none c 0).mp h0 n)
            (fun hf ↦ hfin ((finished_ωSup c).mpr ⟨n, hf⟩))
        have hlhs : takePrefix (k + 1) (ωSup c) = .div := by
          have hf : (ωSup c).isFinished = false := Bool.eq_false_iff.mpr hfin
          simp [takePrefix, h0, hf]
        rw [hlhs, bindPartial_div]
        symm
        exact ωSup_of_eventually_eq _ div 0 fun n _ ↦ by
          rw [mkChain_apply, hdiv n, takePrefix_succ_div, bindPartial_div]

/-- ω-Scott continuity of `LazyStream.bind` in both arguments simultaneously. -/
public theorem ωSup_bind (c : Chain (LazyStream α)) (f : ℕ → α → LazyStream β)
    (hf : ∀ a i j, i ≤ j → f i a ≤ f j a) :
    bind (ωSup c) (fun a ↦ ωSup (mkChain (fun n ↦ f n a) (hf a))) =
      ωSup (mkChain (fun n ↦ bind (c n) (f n))
        (fun _ _ h ↦ bind_mono (chain_mono c h) (fun a ↦ hf a _ _ h))) := by
  have h1 : ∀ k, bindPartial (takePrefix k (ωSup c))
      (fun a ↦ ωSup (mkChain (fun n ↦ f n a) (hf a))) =
      ωSup (mkChain (fun n ↦ bindPartial (takePrefix k (c n)) (f n))
        (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_stream k (chain_mono c h))
          (fun a ↦ hf a _ _ h))) :=
    fun k ↦ bindPartial_takePrefix_ωSup k c f hf
  unfold bind
  have hchain : mkChain (fun k ↦ bindPartial (takePrefix k (ωSup c))
        (fun a ↦ ωSup (mkChain (fun n ↦ f n a) (hf a))))
      (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_nat h (ωSup c)) (fun _ ↦ le_refl _)) =
    mkChain (fun k ↦ ωSup (mkChain (fun n ↦ bindPartial (takePrefix k (c n)) (f n))
        (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_stream k (chain_mono c h))
          (fun a ↦ hf a _ _ h))))
      (fun _ _ h ↦ ωSup_mono_pointwise fun n ↦
        bindPartial_mono (takePrefix_mono_nat h (c n)) (fun _ ↦ le_refl _)) :=
    chain_ext h1
  rw [hchain]
  exact ωSup_comm (fun k n ↦ bindPartial (takePrefix k (c n)) (f n))
    (fun n _ _ h ↦ bindPartial_mono (takePrefix_mono_nat h (c n)) (fun _ ↦ le_refl _))
    (fun k _ _ h ↦ bindPartial_mono (takePrefix_mono_stream k (chain_mono c h))
      (fun a ↦ hf a _ _ h))

/-- `bind` distributes over `append`. -/
public theorem bind_append (s₁ s₂ : LazyStream α) (f : α → LazyStream β) :
    bind (append s₁ s₂) f = append (bind s₁ f) (bind s₂ f) := by
  set c₁ := mkChain (fun k ↦ ofPartial (takePrefix k s₁))
    (fun _ _ h ↦ ofPartial_mono (takePrefix_mono_nat h s₁))
  set c₂ := mkChain (fun _ ↦ s₂) (fun _ _ _ ↦ le_refl _)
  have hs₁ : s₁ = ωSup c₁ := (ωSup_takePrefix s₁).symm
  have hs₂ : s₂ = ωSup c₂ := (ωSup_const s₂).symm
  have happ : append s₁ s₂ =
      ωSup (mkChain (fun n ↦ append (c₁ n) (c₂ n))
        (fun _ _ h ↦ append_mono (chain_mono c₁ h) (chain_mono c₂ h))) := by
    conv_lhs => rw [hs₁, hs₂]
    exact ωSup_append c₁ c₂
  rw [happ]
  have hbind := ωSup_bind
    (mkChain (fun n ↦ append (c₁ n) (c₂ n))
      (fun _ _ h ↦ append_mono (chain_mono c₁ h) (chain_mono c₂ h)))
    (fun _ ↦ f) (fun _ _ _ _ ↦ le_refl _)
  simp only [ωSup_const] at hbind
  rw [hbind]
  have hstep : ∀ ps : PartialStream α,
      bind (append (ofPartial ps) s₂) f = append (bindPartial ps f) (bind s₂ f) := by
    intro ps
    induction ps with
    | div => simp
    | nil => simp
    | cons a s ih => simp [ih, append_assoc]
  have happ2 := ωSup_append
    (mkChain (fun k ↦ bindPartial (takePrefix k s₁) f)
      (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_nat h s₁) (fun _ ↦ le_refl _)))
    (mkChain (fun _ ↦ bind s₂ f) (fun _ _ _ ↦ le_refl _))
  rw [ωSup_const] at happ2
  have hbind_eq : bind s₁ f =
      ωSup (mkChain (fun k ↦ bindPartial (takePrefix k s₁) f)
        (fun _ _ h ↦ bindPartial_mono (takePrefix_mono_nat h s₁) (fun _ ↦ le_refl _))) := rfl
  rw [hbind_eq, happ2]
  exact congrArg ωSup (chain_ext fun k ↦ hstep (takePrefix k s₁))

/-- Associativity of `LazyStream.bind`. -/
public theorem bind_assoc (s : LazyStream α) (f : α → LazyStream β) (g : β → LazyStream γ) :
    bind (bind s f) g = bind s (fun a ↦ bind (f a) g) := by
  set c := mkChain (fun k ↦ ofPartial (takePrefix k s))
    (fun _ _ h ↦ ofPartial_mono (takePrefix_mono_nat h s))
  have hs : s = ωSup c := (ωSup_takePrefix s).symm
  have h1 := ωSup_bind c (fun _ ↦ f) (fun _ _ _ _ ↦ le_refl _)
  simp only [ωSup_const] at h1
  have h2 := ωSup_bind
    (mkChain (fun n ↦ bind (c n) f) (fun _ _ h ↦ bind_mono (chain_mono c h) (fun _ ↦ le_refl _)))
    (fun _ ↦ g) (fun _ _ _ _ ↦ le_refl _)
  simp only [ωSup_const] at h2
  calc
    bind (bind s f) g = bind (bind (ωSup c) f) g := by rw [← hs]
    _ = bind (ωSup (mkChain (fun n ↦ bind (c n) f)
          (fun _ _ h ↦ bind_mono (chain_mono c h) (fun _ ↦ le_refl _)))) g := by rw [h1]
    _ = ωSup (mkChain (fun n ↦ bind (bind (c n) f) g)
          (fun _ _ h ↦ bind_mono (bind_mono (chain_mono c h) (fun _ ↦ le_refl _))
            (fun _ ↦ le_refl _))) := h2
    _ = bind s (fun a ↦ bind (f a) g) := by
      have hstep : ∀ ps : PartialStream α,
          bind (bind (ofPartial ps) f) g = bindPartial ps (fun a ↦ bind (f a) g) := by
        intro ps
        induction ps with
        | div => simp
        | nil => simp
        | cons a t ih => simp [bind_append, ih]
      exact congrArg ωSup (chain_ext fun k ↦ hstep (takePrefix k s))

end LazyStream

end Papers.arxiv_2302_10576
