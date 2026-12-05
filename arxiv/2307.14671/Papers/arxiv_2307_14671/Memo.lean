module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Thiemann, Elias Wenninger, "A Verified
   Efficient Implementation of the Weighted Path Order", arXiv:2307.14671,
   https://arxiv.org/abs/2307.14671. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Std.Data.TreeMap
public import Mathlib.Data.Set.Image
public import Papers.arxiv_2307_14671.IndexedTerm

/-!
# Valid Memories and Higher-Order Memoized Combinators

This module formalizes the generic memoization infrastructure from Section 4 of René Thiemann
and Elias Wenninger, *A Verified Efficient Implementation of the Weighted Path Order*
(`arXiv:2307.14671`, lines 791–866):

* Balanced search tree maps (`Std.TreeMap`) keyed by numeric index pairs `(Index × Index)`,
* `ValidMemory` (`valid_memory`, `main.tex:814–815`),
* `MemoizeFun` (`memoize_fun`, `main.tex:858–860`),
* The higher-order memoized combinators `existsMem` (`exists_mem`, `main.tex:826`),
  `forallMem` (`forall_mem`, `main.tex:794`), and `lexExtMem` (`lex_ext_mem`, `main.tex:795`),
  together with their soundness lemmas (`existsMem_spec`, `forallMem_spec`, `lexExtMem_spec`).

## Main definitions

* `indexPairCmp`: lexicographic comparator on `Index × Index`.
* `WpoMemo`: balanced search tree dictionary `Std.TreeMap (Index × Index) (Bool × Bool)`.
* `ValidMemory`: soundness invariant for a dictionary with respect to a reverse-index map.
* `MemoizeFun`: specification that a stateful function implements a pure function on a domain `A`.
* `existsMem`, `forallMem`, `lexExtMem`: higher-order memoized list combinators.

## Main results

* `validMemory_empty`, `validMemory_insert`: preservation of `ValidMemory` on empty and updated
  dictionaries.
* `existsMem_spec` (Lemma `exists_mem`, `main.tex:862–866`), `forallMem_spec`, `lexExtMem_spec`:
  soundness of the higher-order memoized combinators.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v w x

/-! ### Index-Pair Comparator and WPO Dictionary -/

/-- Lexicographic comparator on pairs of subterm indices `Index × Index`, used to key the
balanced search tree dictionary `WpoMemo`. -/
def indexPairCmp (p q : Index × Index) : Ordering :=
  compareLex (compareOn Prod.fst) (compareOn Prod.snd) p q

/-- `indexPairCmp` is a transitive comparator (`Std.TransCmp`). -/
instance instTransCmpIndexPairCmp : Std.TransCmp indexPairCmp := by
  have h : Std.TransCmp (compareLex (compareOn (Prod.fst : Index × Index → Index))
      (compareOn (Prod.snd : Index × Index → Index))) := inferInstance
  exact {
    eq_swap := h.eq_swap
    isLE_trans := h.isLE_trans
  }

/-- `indexPairCmp` reflects equality (`Std.LawfulEqCmp`). -/
instance instLawfulEqCmpIndexPairCmp : Std.LawfulEqCmp indexPairCmp where
  eq_of_compare {p q} h := by
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    change compareLex (compareOn Prod.fst) (compareOn Prod.snd) (p₁, p₂) (q₁, q₂) = .eq at h
    unfold compareLex compareOn at h
    dsimp only at h
    cases h1 : compare p₁ q₁ with
    | lt => simp [h1] at h
    | gt => simp [h1] at h
    | eq =>
      simp only [h1, Ordering.then] at h
      have hp1 : p₁ = q₁ := Std.LawfulEqCmp.eq_of_compare h1
      have hp2 : p₂ = q₂ := Std.LawfulEqCmp.eq_of_compare h
      rw [hp1, hp2]

/-- Balanced search tree dictionary mapping pairs of numeric indices `(Index × Index)` to
cached `(Bool × Bool)` WPO comparison results (`(index × index, bool × bool) mapping` in
`arXiv:2307.14671`). -/
abbrev WpoMemo := Std.TreeMap (Index × Index) (Bool × Bool) indexPairCmp

/-! ### Valid Memory and `MemoizeFun` -/

section ValidMemory

variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type x} {cmp : ι → ι → Ordering}

/-- Validity of a dictionary `mem` for a function `f` under a reverse-index map `revInd`
(`valid_memory` in `arXiv:2307.14671`, Section 4, lines 814–815): every stored entry `(i, b)`
satisfies `f (revInd i) = b`. -/
def ValidMemory (f : α → β) (revInd : ι → α) (mem : Std.TreeMap ι β cmp) : Prop :=
  ∀ i b, mem.get? i = some b → f (revInd i) = b

/-- Lookup soundness for a valid memory. -/
theorem ValidMemory.lookup_eq {f : α → β} {revInd : ι → α} {mem : Std.TreeMap ι β cmp}
    (hmem : ValidMemory f revInd mem) {i : ι} {b : β} (hget : mem.get? i = some b) :
    f (revInd i) = b :=
  hmem i b hget

/-- The empty dictionary is valid for any function and reverse-index map. -/
theorem validMemory_empty [Std.TransCmp cmp] (f : α → β) (revInd : ι → α) :
    ValidMemory f revInd (Std.TreeMap.empty : Std.TreeMap ι β cmp) := by
  intro i b h
  rw [Std.TreeMap.get?_eq_getElem?] at h
  change (∅ : Std.TreeMap ι β cmp)[i]? = some b at h
  rw [Std.TreeMap.getElem?_emptyc] at h
  cases h

/-- Updating a valid dictionary at key `i` with the value `b = f (revInd i)` preserves
`ValidMemory`. -/
theorem validMemory_insert [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    {f : α → β} {revInd : ι → α} {mem : Std.TreeMap ι β cmp}
    (hmem : ValidMemory f revInd mem) {i : ι} {b : β} (hb : b = f (revInd i)) :
    ValidMemory f revInd (mem.insert i b) := by
  intro j c hget
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hget
  split at hget
  · rename_i hcmp
    have hij : i = j := Std.LawfulEqCmp.eq_of_compare hcmp
    subst hij
    cases hget
    exact hb.symm
  · rw [← Std.TreeMap.get?_eq_getElem?] at hget
    exact hmem j c hget

/-- Specification that a memoized implementation `impl` faithfully computes `f ∘ g` on inputs in
`A` while preserving `ValidMemory f revInd` (`memoize_fun` in `arXiv:2307.14671`, Section 4,
lines 858–860). -/
def MemoizeFun (impl : Std.TreeMap ι β cmp → γ → β × Std.TreeMap ι β cmp)
    (f : α → β) (g : γ → α) (revInd : ι → α) (A : Set γ) : Prop :=
  ∀ x m y m', ValidMemory f revInd m → impl m x = (y, m') → x ∈ A →
    y = f (g x) ∧ ValidMemory f revInd m'

/-- Unfolding characterization of `MemoizeFun` for downstream modules. -/
theorem memoizeFun_iff {impl : Std.TreeMap ι β cmp → γ → β × Std.TreeMap ι β cmp}
    {f : α → β} {g : γ → α} {revInd : ι → α} {A : Set γ} :
    MemoizeFun impl f g revInd A ↔
      ∀ x m y m', ValidMemory f revInd m → impl m x = (y, m') → x ∈ A →
        y = f (g x) ∧ ValidMemory f revInd m' := by rfl

/-- Restricting the domain `A` of `MemoizeFun` to a subset `B ⊆ A`. -/
theorem MemoizeFun.mono {impl : Std.TreeMap ι β cmp → γ → β × Std.TreeMap ι β cmp}
    {f : α → β} {g : γ → α} {revInd : ι → α} {A B : Set γ}
    (h : MemoizeFun impl f g revInd A) (hBA : B ⊆ A) :
    MemoizeFun impl f g revInd B :=
  fun x m y m' hm himpl hx => h x m y m' hm himpl (hBA hx)

end ValidMemory

/-! ### Higher-Order Memoized Combinators -/

section Combinators

variable {α : Type u} {β : Type v} {γ : Type w} {M : Type x}

/-- Memoized existential test over a list (`exists_mem` in `arXiv:2307.14671`, Section 4,
line 826): converts each list element via `f`, evaluates `impl` threading memory `m`, and
short-circuits as soon as `h` returns `true`. -/
def existsMem (f : α → β) (impl : M → β → γ × M) (h : γ → Bool) (m : M) :
    List α → Bool × M
  | [] => (false, m)
  | x :: xs =>
    let p := impl m (f x)
    if h p.1 then (true, p.2)
    else existsMem f impl h p.2 xs

@[simp]
theorem existsMem_nil (f : α → β) (impl : M → β → γ × M) (h : γ → Bool) (m : M) :
    existsMem f impl h m [] = (false, m) := by rfl

@[simp]
theorem existsMem_cons (f : α → β) (impl : M → β → γ × M) (h : γ → Bool) (m : M)
    (x : α) (xs : List α) :
    existsMem f impl h m (x :: xs) =
      let p := impl m (f x)
      if h p.1 then (true, p.2)
      else existsMem f impl h p.2 xs := by rfl

/-- Mapping the input list of `existsMem` commutes with pre-composing `f`. -/
theorem existsMem_map {α' : Type*} (k : α' → α) (f : α → β) (impl : M → β → γ × M)
    (h : γ → Bool) (m : M) (xs : List α') :
    existsMem f impl h m (xs.map k) = existsMem (f ∘ k) impl h m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, existsMem_cons, Function.comp_apply]
    split
    · rfl
    · exact ih _

/-- Lifting `existsMem` through `List.attach` and a value map `wrap` leaves the result unchanged. -/
theorem existsMem_attach {β' : Type*} (f : α → β) (impl : M → β → γ × M)
    (h : γ → Bool) (m : M) (xs : List α)
    (f' : {a // a ∈ xs} → β') (impl' : M → β' → γ × M)
    (heq : ∀ (m : M) (a : {a // a ∈ xs}), impl' m (f' a) = impl m (f a.1)) :
    existsMem f' impl' h m xs.attach = existsMem f impl h m xs := by
  have hgen : ∀ (ys : List {a // a ∈ xs}) (m : M),
      existsMem f' impl' h m ys = existsMem f impl h m (ys.map Subtype.val) := by
    intro ys
    induction ys with
    | nil => intro m; rfl
    | cons y ys ih =>
      intro m
      simp only [List.map_cons, existsMem_cons, heq m y]
      split
      · rfl
      · exact ih _
  simpa using hgen xs.attach m

/-- Memoized universal test over a list (`forall_mem` in `arXiv:2307.14671`, Section 4,
line 794): converts each list element via `f`, evaluates `impl` threading memory `m`, and
short-circuits as soon as `h` returns `false`. -/
def forallMem (f : α → β) (impl : M → β → γ × M) (h : γ → Bool) (m : M) :
    List α → Bool × M
  | [] => (true, m)
  | x :: xs =>
    let p := impl m (f x)
    if h p.1 then forallMem f impl h p.2 xs
    else (false, p.2)

@[simp]
theorem forallMem_nil (f : α → β) (impl : M → β → γ × M) (h : γ → Bool) (m : M) :
    forallMem f impl h m [] = (true, m) := by rfl

@[simp]
theorem forallMem_cons (f : α → β) (impl : M → β → γ × M) (h : γ → Bool) (m : M)
    (x : α) (xs : List α) :
    forallMem f impl h m (x :: xs) =
      let p := impl m (f x)
      if h p.1 then forallMem f impl h p.2 xs
      else (false, p.2) := by rfl

/-- Lifting `forallMem` through `List.attach` leaves the result unchanged. -/
theorem forallMem_attach {β' : Type*} (f : α → β) (impl : M → β → γ × M)
    (h : γ → Bool) (m : M) (xs : List α)
    (f' : {a // a ∈ xs} → β') (impl' : M → β' → γ × M)
    (heq : ∀ (m : M) (a : {a // a ∈ xs}), impl' m (f' a) = impl m (f a.1)) :
    forallMem f' impl' h m xs.attach = forallMem f impl h m xs := by
  have hgen : ∀ (ys : List {a // a ∈ xs}) (m : M),
      forallMem f' impl' h m ys = forallMem f impl h m (ys.map Subtype.val) := by
    intro ys
    induction ys with
    | nil => intro m; rfl
    | cons y ys ih =>
      intro m
      simp only [List.map_cons, forallMem_cons, heq m y]
      split
      · exact ih _
      · rfl
  simpa using hgen xs.attach m

/-- Memoized lexicographic extension on equal-length lists (`lex_ext_mem` in `arXiv:2307.14671`,
Section 4, line 795), threading memory `m` through each pairwise call to `impl`. -/
def lexExtMem (impl : M → α × β → (Bool × Bool) × M) (m : M) :
    List α → List β → (Bool × Bool) × M
  | [], [] => ((false, true), m)
  | s :: ss, t :: ts =>
    let p := impl m (s, t)
    if p.1.1 then ((true, true), p.2)
    else if p.1.2 then lexExtMem impl p.2 ss ts
    else ((false, false), p.2)
  | _, _ => ((false, false), m)

@[simp]
theorem lexExtMem_nil_nil (impl : M → α × β → (Bool × Bool) × M) (m : M) :
    lexExtMem impl m [] [] = ((false, true), m) := by rfl

@[simp]
theorem lexExtMem_nil_cons (impl : M → α × β → (Bool × Bool) × M) (m : M)
    (t : β) (ts : List β) :
    lexExtMem impl m [] (t :: ts) = ((false, false), m) := by rfl

@[simp]
theorem lexExtMem_cons_nil (impl : M → α × β → (Bool × Bool) × M) (m : M)
    (s : α) (ss : List α) :
    lexExtMem impl m (s :: ss) [] = ((false, false), m) := by rfl

@[simp]
theorem lexExtMem_cons_cons (impl : M → α × β → (Bool × Bool) × M) (m : M)
    (s : α) (t : β) (ss : List α) (ts : List β) :
    lexExtMem impl m (s :: ss) (t :: ts) =
      let p := impl m (s, t)
      if p.1.1 then ((true, true), p.2)
      else if p.1.2 then lexExtMem impl p.2 ss ts
      else ((false, false), p.2) := by rfl

/-- Lifting `lexExtMem` through `List.attach` on both lists leaves the result unchanged. -/
theorem lexExtMem_attach (impl : M → α × β → (Bool × Bool) × M) (m : M)
    (ss : List α) (ts : List β)
    (impl' : M → {a // a ∈ ss} × {b // b ∈ ts} → (Bool × Bool) × M)
    (heq : ∀ (m : M) (a : {a // a ∈ ss}) (b : {b // b ∈ ts}),
      impl' m (a, b) = impl m (a.1, b.1)) :
    lexExtMem impl' m ss.attach ts.attach = lexExtMem impl m ss ts := by
  have hgen : ∀ (us : List {a // a ∈ ss}) (vs : List {b // b ∈ ts}) (m : M),
      lexExtMem impl' m us vs =
        lexExtMem impl m (us.map Subtype.val) (vs.map Subtype.val) := by
    intro us
    induction us with
    | nil =>
      intro vs m
      cases vs <;> rfl
    | cons u us ih =>
      intro vs m
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.map_cons, lexExtMem_cons_cons, heq m u v]
        split
        · rfl
        · split
          · exact ih vs _
          · rfl
  simpa using hgen ss.attach ts.attach m

end Combinators

/-! ### Soundness Lemmas for the Memoized Combinators -/

section CombinatorSoundness

variable {α β γ δ ι : Type*} {cmp : ι → ι → Ordering}

/-- Lemma `exists_mem` (`arXiv:2307.14671`, Section 4, lines 862–866):
if `m` is valid for `fn` under `revInd`, `existsMem f impl h m xs = (b, m')`, and `impl`
implements `fn ∘ g` on `f '' {x | x ∈ xs}`, then `b` decides `∃ x ∈ xs, h (fn (g (f x)))`
and `m'` remains valid. -/
theorem existsMem_spec
    {fn : δ → γ} {g : β → δ} {revInd : ι → δ}
    {f : α → β} {impl : Std.TreeMap ι γ cmp → β → γ × Std.TreeMap ι γ cmp}
    {h : γ → Bool} {m m' : Std.TreeMap ι γ cmp} {xs : List α} {b : Bool}
    (hm : ValidMemory fn revInd m)
    (heq : existsMem f impl h m xs = (b, m'))
    (himpl : MemoizeFun impl fn g revInd (f '' {x | x ∈ xs})) :
    (b = true ↔ ∃ x ∈ xs, h (fn (g (f x))) = true) ∧ ValidMemory fn revInd m' := by
  induction xs generalizing m b m' with
  | nil =>
    simp only [existsMem_nil, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨by simp, hm⟩
  | cons x xs ih =>
    rw [existsMem_cons] at heq
    cases hstep : impl m (f x) with
    | mk c m₁ =>
      have hx_mem : f x ∈ f '' {a | a ∈ x :: xs} := ⟨x, List.mem_cons_self .., rfl⟩
      have ⟨hc, hm₁⟩ := himpl (f x) m c m₁ hm hstep hx_mem
      simp only [hstep] at heq
      cases hhc : h c with
      | true =>
        simp only [hhc, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        refine ⟨?_, hm₁⟩
        constructor
        · intro _
          exact ⟨x, List.mem_cons_self .., hc ▸ hhc⟩
        · intro _; rfl
      | false =>
        simp only [hhc, Bool.false_eq_true, ↓reduceIte] at heq
        have himpl_tail : MemoizeFun impl fn g revInd (f '' {a | a ∈ xs}) :=
          himpl.mono (fun y ⟨a, ha, hay⟩ => ⟨a, List.mem_cons_of_mem _ ha, hay⟩)
        have ⟨htail, hm'⟩ := ih hm₁ heq himpl_tail
        refine ⟨?_, hm'⟩
        rw [htail]
        constructor
        · rintro ⟨a, ha, hfa⟩
          exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
        · rintro ⟨a, ha, hfa⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · rw [← hc, hhc] at hfa
            cases hfa
          · exact ⟨a, ha, hfa⟩

/-- Soundness lemma for `forallMem` (`forall_mem`, `arXiv:2307.14671`, Section 4, line 794):
if `m` is valid, `forallMem f impl h m xs = (b, m')`, and `impl` implements `fn ∘ g` on
`f '' {x | x ∈ xs}`, then `b` decides `∀ x ∈ xs, h (fn (g (f x)))` and `m'` remains valid. -/
theorem forallMem_spec
    {fn : δ → γ} {g : β → δ} {revInd : ι → δ}
    {f : α → β} {impl : Std.TreeMap ι γ cmp → β → γ × Std.TreeMap ι γ cmp}
    {h : γ → Bool} {m m' : Std.TreeMap ι γ cmp} {xs : List α} {b : Bool}
    (hm : ValidMemory fn revInd m)
    (heq : forallMem f impl h m xs = (b, m'))
    (himpl : MemoizeFun impl fn g revInd (f '' {x | x ∈ xs})) :
    (b = true ↔ ∀ x ∈ xs, h (fn (g (f x))) = true) ∧ ValidMemory fn revInd m' := by
  induction xs generalizing m b m' with
  | nil =>
    simp only [forallMem_nil, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨by simp, hm⟩
  | cons x xs ih =>
    rw [forallMem_cons] at heq
    cases hstep : impl m (f x) with
    | mk c m₁ =>
      have hx_mem : f x ∈ f '' {a | a ∈ x :: xs} := ⟨x, List.mem_cons_self .., rfl⟩
      have ⟨hc, hm₁⟩ := himpl (f x) m c m₁ hm hstep hx_mem
      simp only [hstep] at heq
      cases hhc : h c with
      | false =>
        simp only [hhc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        refine ⟨?_, hm₁⟩
        constructor
        · intro hf; cases hf
        · intro hall
          have hx := hall x (List.mem_cons_self ..)
          rw [← hc, hhc] at hx
          cases hx
      | true =>
        simp only [hhc, ↓reduceIte] at heq
        have himpl_tail : MemoizeFun impl fn g revInd (f '' {a | a ∈ xs}) :=
          himpl.mono (fun y ⟨a, ha, hay⟩ => ⟨a, List.mem_cons_of_mem _ ha, hay⟩)
        have ⟨htail, hm'⟩ := ih hm₁ heq himpl_tail
        refine ⟨?_, hm'⟩
        rw [htail]
        constructor
        · intro hall a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hc ▸ hhc
          · exact hall a ha
        · intro hall a ha
          exact hall a (List.mem_cons_of_mem _ ha)

/-- Soundness lemma for `lexExtMem` (`lex_ext_mem`, `arXiv:2307.14671`, Section 4, line 795):
if `m` is valid for `fn` under `revInd`, `lexExtMem impl m ss ts = (res, m')`, and `impl`
implements `fn ∘ g` on pairs from `ss × ts`, then `res = lexExt (fn ∘ g) ss ts` and `m'`
remains valid. -/
theorem lexExtMem_spec
    {fn : δ → Bool × Bool} {g : α × β → δ} {revInd : ι → δ}
    {impl : Std.TreeMap ι (Bool × Bool) cmp → α × β →
      (Bool × Bool) × Std.TreeMap ι (Bool × Bool) cmp}
    {m m' : Std.TreeMap ι (Bool × Bool) cmp} {ss : List α} {ts : List β}
    {res : Bool × Bool}
    (hm : ValidMemory fn revInd m)
    (heq : lexExtMem impl m ss ts = (res, m'))
    (himpl : MemoizeFun impl fn g revInd {p | p.1 ∈ ss ∧ p.2 ∈ ts}) :
    res = lexExt (fun p => fn (g p)) ss ts ∧ ValidMemory fn revInd m' := by
  induction ss generalizing ts m res m' with
  | nil =>
    cases ts with
    | nil =>
      simp only [lexExtMem_nil_nil, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨by simp, hm⟩
    | cons _ _ =>
      simp only [lexExtMem, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨by simp, hm⟩
  | cons s ss ih =>
    cases ts with
    | nil =>
      simp only [lexExtMem, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨by simp, hm⟩
    | cons t ts =>
      rw [lexExtMem_cons_cons] at heq
      cases hstep : impl m (s, t) with
      | mk c m₁ =>
        have hp_mem : (s, t) ∈ {p : α × β | p.1 ∈ s :: ss ∧ p.2 ∈ t :: ts} :=
          ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        have ⟨hc, hm₁⟩ := himpl (s, t) m c m₁ hm hstep hp_mem
        simp only [hstep] at heq
        rw [lexExt_cons_cons]
        dsimp only
        rw [← hc]
        cases hc1 : c.1 with
        | true =>
          simp only [hc1, ↓reduceIte, Prod.mk.injEq] at heq ⊢
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨rfl, hm₁⟩
        | false =>
          cases hc2 : c.2 with
          | false =>
            simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨rfl, hm₁⟩
          | true =>
            simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at heq ⊢
            have himpl_tail :
                MemoizeFun impl fn g revInd {p : α × β | p.1 ∈ ss ∧ p.2 ∈ ts} :=
              himpl.mono (fun p ⟨h1, h2⟩ =>
                ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
            exact ih hm₁ heq himpl_tail

end CombinatorSoundness

end Papers.arxiv_2307_14671
