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

public import Cslib.Foundations.Relation.Defs

/-!
# Term Rewriting Preliminaries for the Weighted Path Order

This module formalizes the Section 2 preliminaries of René Thiemann and Elias Wenninger,
*A Verified Efficient Implementation of the Weighted Path Order* (`arXiv:2307.14671`):
first-order terms with list-valued arguments, subterms, substitutions, contexts, reduction pairs,
precedences, and the strict and non-strict lexicographic extensions on lists.

## Main definitions

* `Term`: first-order terms built from function symbols `F` and variables `V`.
* `Term.size`: number of nodes (subterm occurrences) in a term.
* `Subterm`: reflexive-transitive subterm relation (`Subterm t s` means `t` is a subterm of `s`).
* `Term.subst`: parallel substitution application on terms.
* `TermContext` and `TermContext.fill`: single-hole contexts and hole filling.
* `IsReductionPair`: reduction pair `(gt, ge)` using `Cslib`'s `Relation.Terminating` and
  `Relation.UpTo`.
* `IsPrecedence`: transitive, well-founded precedence on function symbols.
* `LexExtStrict`, `LexExtWeak`, and `lexExt`: relational and executable lexicographic extensions.

## Main results

* `Subterm.refl`, `Subterm.trans`, `Subterm.antisymm`: `Subterm` is a partial order on terms.
* `lexExt_fst_iff`, `lexExt_snd_iff`: equivalence between executable `lexExt` and relational
  `LexExtStrict` / `LexExtWeak`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v w

/-! ### First-order terms -/

/-- A first-order term built from function symbols `F` and variables `V`, where function
application carries a list of argument terms (Section 2 and Section 4 of `arXiv:2307.14671`). -/
inductive Term (F : Type u) (V : Type v) : Type (max u v)
  | var (x : V) : Term F V
  | func (f : F) (args : List (Term F V)) : Term F V
  deriving Repr

section TermAPI

variable {F : Type u} {V : Type v}

/-- Structural decidable equality on `Term F V`. -/
def Term.decEq [DecidableEq F] [DecidableEq V] :
    (s t : Term F V) → Decidable (s = t)
  | .var x, .var y =>
    if h : x = y then isTrue (congrArg Term.var h)
    else isFalse (fun heq => h (Term.var.inj heq))
  | .var _, .func _ _ => isFalse (fun h => by cases h)
  | .func _ _, .var _ => isFalse (fun h => by cases h)
  | .func f ss, .func g ts =>
    if hf : f = g then
      match listDecEq ss ts with
      | isTrue hss => isTrue (by rw [hf, hss])
      | isFalse hss => isFalse (fun heq => hss (Term.func.inj heq).2)
    else isFalse (fun heq => hf (Term.func.inj heq).1)
where
  /-- Structural decidable equality on lists of terms. -/
  listDecEq : (ss ts : List (Term F V)) → Decidable (ss = ts)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | a :: as, b :: bs =>
      match Term.decEq a b with
      | isFalse h => isFalse (fun heq => h (List.cons.inj heq).1)
      | isTrue ha =>
        match listDecEq as bs with
        | isFalse h => isFalse (fun heq => h (List.cons.inj heq).2)
        | isTrue has => isTrue (by rw [ha, has])

/-- Decidable equality on `Term F V` whenever `F` and `V` have decidable equality. -/
instance instDecidableEqTerm [DecidableEq F] [DecidableEq V] : DecidableEq (Term F V) :=
  Term.decEq

/-- The size `|t|` of a term, counting the total number of subterm occurrences (nodes). -/
def Term.size : Term F V → ℕ
  | .var _ => 1
  | .func _ ss => 1 + listSize ss
where
  /-- Sum of term sizes over a list of terms. -/
  listSize : List (Term F V) → ℕ
    | [] => 0
    | t :: ts => Term.size t + listSize ts

@[simp]
theorem Term.size_var (x : V) : (Term.var x : Term F V).size = 1 := by rfl

/-- Sum of `Term.size` over a list equals `Term.size.listSize`. -/
private theorem Term.size_listSize_eq_sum (ss : List (Term F V)) :
    Term.size.listSize ss = (ss.map Term.size).sum := by
  induction ss with
  | nil => rfl
  | cons a as ih => simp [Term.size.listSize, ih]

@[simp]
theorem Term.size_func (f : F) (ss : List (Term F V)) :
    (Term.func f ss).size = 1 + (ss.map Term.size).sum := by
  simp [Term.size, Term.size_listSize_eq_sum]

/-- Every term has strictly positive size. -/
theorem Term.size_pos (t : Term F V) : 0 < t.size := by
  cases t with
  | var _ => simp
  | func _ _ =>
    rw [Term.size_func]
    omega

/-- Every argument of a function application has strictly smaller size than the application. -/
theorem Term.size_lt_of_mem_args {f : F} {ss : List (Term F V)} {u : Term F V}
    (hu : u ∈ ss) : u.size < (Term.func f ss).size := by
  rw [Term.size_func]
  have hle : u.size ≤ (ss.map Term.size).sum := by
    induction ss with
    | nil => cases hu
    | cons a as ih =>
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp
      · simp only [List.map_cons, List.sum_cons]
        have := ih hu
        omega
  omega

/-- Strong induction principle on `Term F V`: to prove `P t`, it suffices to handle variables and
function applications assuming `P` holds on all immediate arguments. -/
theorem Term.ind {P : Term F V → Prop}
    (hvar : ∀ x, P (.var x))
    (hfunc : ∀ f ss, (∀ u ∈ ss, P u) → P (.func f ss)) (t : Term F V) : P t := by
  have hstrong : ∀ n (s : Term F V), s.size ≤ n → P s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have := s.size_pos
      omega
    | succ k ih =>
      intro s hs
      cases s with
      | var x => exact hvar x
      | func f ss =>
        apply hfunc
        intro u hu
        have hlt : u.size < (Term.func f ss).size := Term.size_lt_of_mem_args hu
        exact ih u (by omega)
  exact hstrong t.size t le_rfl

/-- Number of immediate arguments of a term (`0` for variables, `ss.length` for `func f ss`). -/
def Term.arity : Term F V → ℕ
  | .var _ => 0
  | .func _ ss => ss.length

@[simp]
theorem Term.arity_var (x : V) : (Term.var x : Term F V).arity = 0 := by rfl

@[simp]
theorem Term.arity_func (f : F) (ss : List (Term F V)) :
    (Term.func f ss).arity = ss.length := by rfl

/-! ### Subterms -/

/-- `Subterm t s` holds when `t` is a subterm of `s` (`s ⊵ t` in `arXiv:2307.14671`). -/
inductive Subterm : Term F V → Term F V → Prop
  | refl (t : Term F V) : Subterm t t
  | step {t u : Term F V} {f : F} {ss : List (Term F V)}
      (hu : u ∈ ss) (h : Subterm t u) : Subterm t (.func f ss)

/-- Transitivity of the subterm relation. -/
theorem Subterm.trans {r s t : Term F V} (hrs : Subterm r s) (hst : Subterm s t) :
    Subterm r t := by
  induction hst with
  | refl => exact hrs
  | step hu _ ih => exact Subterm.step hu ih

/-- Every immediate argument of a function application is a subterm of it. -/
theorem Subterm.of_mem_args {f : F} {ss : List (Term F V)} {u : Term F V} (hu : u ∈ ss) :
    Subterm u (.func f ss) :=
  Subterm.step hu (Subterm.refl u)

/-- A subterm of a variable must be that variable itself. -/
@[simp]
theorem Subterm.var_iff {t : Term F V} {x : V} : Subterm t (.var x) ↔ t = .var x := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Subterm.refl _

/-- Characterization of subterms of a function application `func f ss`. -/
theorem Subterm.func_iff {t : Term F V} {f : F} {ss : List (Term F V)} :
    Subterm t (.func f ss) ↔ t = .func f ss ∨ ∃ u ∈ ss, Subterm t u := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hu h' => exact Or.inr ⟨_, hu, h'⟩
  · rintro (rfl | ⟨u, hu, h'⟩)
    · exact Subterm.refl _
    · exact Subterm.step hu h'

/-- Every subterm has size at most that of the ambient term. -/
theorem Subterm.size_le {t s : Term F V} (h : Subterm t s) : t.size ≤ s.size := by
  induction h with
  | refl => exact le_rfl
  | @step _ f _ hu _ ih =>
    have hlt := Term.size_lt_of_mem_args (f := f) hu
    omega

/-- A subterm of equal size is equal to the ambient term. -/
theorem Subterm.eq_of_size_eq {t s : Term F V} (h : Subterm t s) (hs : t.size = s.size) :
    t = s := by
  cases h with
  | refl => rfl
  | @step _ f _ hu h' =>
    have hle := h'.size_le
    have hlt := Term.size_lt_of_mem_args (f := f) hu
    omega

/-- Antisymmetry of the subterm relation. -/
theorem Subterm.antisymm {s t : Term F V} (hst : Subterm s t) (hts : Subterm t s) : s = t :=
  hst.eq_of_size_eq (le_antisymm hst.size_le hts.size_le)

/-! ### Substitutions and Contexts -/

/-- Apply a parallel substitution `σ : V → Term F V` to a term. -/
def Term.subst (σ : V → Term F V) : Term F V → Term F V
  | .var x => σ x
  | .func f ss => .func f (listSubst ss)
where
  /-- Map `Term.subst σ` across a list of terms. -/
  listSubst : List (Term F V) → List (Term F V)
    | [] => []
    | t :: ts => Term.subst σ t :: listSubst ts

@[simp]
theorem Term.subst_var (σ : V → Term F V) (x : V) : (Term.var x).subst σ = σ x := by rfl

private theorem Term.subst_listSubst_eq_map (σ : V → Term F V) (ss : List (Term F V)) :
    Term.subst.listSubst σ ss = ss.map (Term.subst σ) := by
  induction ss with
  | nil => rfl
  | cons a as ih => simp [Term.subst.listSubst, ih]

@[simp]
theorem Term.subst_func (σ : V → Term F V) (f : F) (ss : List (Term F V)) :
    (Term.func f ss).subst σ = .func f (ss.map (Term.subst σ)) := by
  simp [Term.subst, Term.subst_listSubst_eq_map]

/-- A single-hole term context over function symbols `F` and variables `V`. -/
inductive TermContext (F : Type u) (V : Type v) : Type (max u v)
  | hole : TermContext F V
  | more (f : F) (left : List (Term F V)) (ctx : TermContext F V)
      (right : List (Term F V)) : TermContext F V

/-- Plug a term `t` into the hole of a single-hole context `C`. -/
def TermContext.fill : TermContext F V → Term F V → Term F V
  | .hole, t => t
  | .more f l c r, t => .func f (l ++ c.fill t :: r)

@[simp]
theorem TermContext.fill_hole (t : Term F V) : (TermContext.hole : TermContext F V).fill t = t := by
  rfl

@[simp]
theorem TermContext.fill_more (f : F) (l : List (Term F V)) (c : TermContext F V)
    (r : List (Term F V)) (t : Term F V) :
    (TermContext.more f l c r).fill t = .func f (l ++ c.fill t :: r) := by rfl

/-! ### Reduction Pairs and Precedences -/

/-- A reduction pair `(gt, ge)` on first-order terms (Section 2 of `arXiv:2307.14671`):
`gt` is terminating (well-founded), `ge` and `gt` are compatible (`ge ∘ gt ∘ ge ⊆ gt`, expressed
via `Cslib`'s `Relation.UpTo`), both relations are closed under substitutions, and `ge` is closed
under contexts. -/
structure IsReductionPair (gt ge : Term F V → Term F V → Prop) : Prop where
  /-- The strict component `gt` is well-founded (terminating). -/
  terminating : Relation.Terminating gt
  /-- Compatibility: `ge ∘ gt ∘ ge ⊆ gt`. -/
  compat : Relation.UpTo gt ge ≤ gt
  /-- The strict component is closed under substitutions. -/
  subst_gt : ∀ (σ : V → Term F V) {s t}, gt s t → gt (s.subst σ) (t.subst σ)
  /-- The weak component is closed under substitutions. -/
  subst_ge : ∀ (σ : V → Term F V) {s t}, ge s t → ge (s.subst σ) (t.subst σ)
  /-- The weak component is closed under single-hole contexts. -/
  context_ge : ∀ (C : TermContext F V) {s t}, ge s t → ge (C.fill s) (C.fill t)

/-- A precedence `prec` on function symbols `F` is a transitive, well-founded relation
(Section 2 of `arXiv:2307.14671`). -/
structure IsPrecedence (prec : F → F → Prop) : Prop where
  /-- Transitivity of the precedence. -/
  trans : ∀ {f g h}, prec f g → prec g h → prec f h
  /-- Well-foundedness (termination) of the precedence. -/
  terminating : Relation.Terminating prec

/-- A precedence is irreflexive (follows from well-foundedness). -/
theorem IsPrecedence.irrefl {prec : F → F → Prop} (hp : IsPrecedence prec) (f : F) :
    ¬ prec f f := by
  have hacc : Acc (fun a b => prec b a) f := hp.terminating.apply f
  induction hacc with
  | intro x _ ih => exact fun hxx => ih x hxx hxx

end TermAPI

/-! ### Lexicographic Extensions -/

section LexExt

variable {α : Type u}

/-- Strict left-to-right lexicographic extension of `(gt, ge)` on equal-length lists
(Section 2 of `arXiv:2307.14671`): `[s₁, ..., sₙ] ≻ˡᵉˣ [t₁, ..., tₙ]` iff there is `i < n` such
that `ge sⱼ tⱼ` for all `j < i` and `gt sᵢ tᵢ`. -/
def LexExtStrict (gt ge : α → α → Prop) (ss ts : List α) : Prop :=
  ∃ hlen : ss.length = ts.length,
    ∃ (i : ℕ) (hi : i < ss.length),
      (∀ (j : ℕ) (hj : j < i),
        ge (ss[j]'(lt_trans hj hi)) (ts[j]'(hlen ▸ lt_trans hj hi))) ∧
      gt (ss[i]'hi) (ts[i]'(hlen ▸ hi))

/-- Non-strict left-to-right lexicographic extension of `(gt, ge)` on equal-length lists:
either `LexExtStrict gt ge ss ts` holds, or `ss` and `ts` have equal length and `ge` holds
componentwise. -/
def LexExtWeak (gt ge : α → α → Prop) (ss ts : List α) : Prop :=
  LexExtStrict gt ge ss ts ∨
    ∃ hlen : ss.length = ts.length,
      ∀ (i : ℕ) (hi : i < ss.length), ge (ss[i]'hi) (ts[i]'(hlen ▸ hi))

/-- Unfolding characterization of `LexExtStrict` for downstream modules. -/
theorem lexExtStrict_iff {gt ge : α → α → Prop} {ss ts : List α} :
    LexExtStrict gt ge ss ts ↔
      ∃ hlen : ss.length = ts.length,
        ∃ (i : ℕ) (hi : i < ss.length),
          (∀ (j : ℕ) (hj : j < i),
            ge (ss[j]'(lt_trans hj hi)) (ts[j]'(hlen ▸ lt_trans hj hi))) ∧
          gt (ss[i]'hi) (ts[i]'(hlen ▸ hi)) := by rfl

/-- Unfolding characterization of `LexExtWeak` for downstream modules. -/
theorem lexExtWeak_iff {gt ge : α → α → Prop} {ss ts : List α} :
    LexExtWeak gt ge ss ts ↔
      LexExtStrict gt ge ss ts ∨
        ∃ hlen : ss.length = ts.length,
          ∀ (i : ℕ) (hi : i < ss.length), ge (ss[i]'hi) (ts[i]'(hlen ▸ hi)) := by rfl

/-- Strict lexicographic extension implies non-strict lexicographic extension. -/
theorem LexExtStrict.toWeak {gt ge : α → α → Prop} {ss ts : List α}
    (h : LexExtStrict gt ge ss ts) : LexExtWeak gt ge ss ts :=
  Or.inl h

@[simp]
theorem lexExtStrict_nil_nil {gt ge : α → α → Prop} :
    ¬ LexExtStrict gt ge [] [] := by
  rintro ⟨_, i, hi, _⟩
  exact Nat.not_lt_zero i hi

@[simp]
theorem lexExtWeak_nil_nil {gt ge : α → α → Prop} :
    LexExtWeak gt ge [] [] :=
  Or.inr ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- Recursive characterization of `LexExtStrict` on cons lists. -/
theorem lexExtStrict_cons_cons {gt ge : α → α → Prop} {s t : α} {ss ts : List α} :
    LexExtStrict gt ge (s :: ss) (t :: ts) ↔
      (ss.length = ts.length ∧ gt s t) ∨ (ge s t ∧ LexExtStrict gt ge ss ts) := by
  constructor
  · rintro ⟨hlen, i, hi, hlt, hgt⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    cases i with
    | zero =>
      exact Or.inl ⟨hlen, hgt⟩
    | succ k =>
      refine Or.inr ⟨hlt 0 (Nat.zero_lt_succ k), hlen, k, by simpa using hi, ?_, ?_⟩
      · intro j hj
        exact hlt (j + 1) (Nat.succ_lt_succ hj)
      · exact hgt
  · rintro (⟨hlen, hgt⟩ | ⟨hge, hlen, k, hk, hlt, hgt⟩)
    · refine ⟨by simp [hlen], 0, Nat.zero_lt_succ _, ?_, hgt⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    · refine ⟨by simp [hlen], k + 1, Nat.succ_lt_succ hk, ?_, hgt⟩
      intro j hj
      cases j with
      | zero => exact hge
      | succ m => exact hlt m (Nat.lt_of_succ_lt_succ hj)

/-- Recursive characterization of `LexExtWeak` on cons lists. -/
theorem lexExtWeak_cons_cons {gt ge : α → α → Prop} {s t : α} {ss ts : List α} :
    LexExtWeak gt ge (s :: ss) (t :: ts) ↔
      (ss.length = ts.length ∧ gt s t) ∨ (ge s t ∧ LexExtWeak gt ge ss ts) := by
  constructor
  · rintro (hstrict | ⟨hlen, hall⟩)
    · rw [lexExtStrict_cons_cons] at hstrict
      rcases hstrict with h | ⟨hge, htail⟩
      · exact Or.inl h
      · exact Or.inr ⟨hge, htail.toWeak⟩
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine Or.inr ⟨hall 0 (Nat.zero_lt_succ _), Or.inr ⟨hlen, ?_⟩⟩
      intro i hi
      exact hall (i + 1) (Nat.succ_lt_succ hi)
  · rintro (⟨hlen, hgt⟩ | ⟨hge, htail | ⟨hlen, hall⟩⟩)
    · exact Or.inl (lexExtStrict_cons_cons.mpr (Or.inl ⟨hlen, hgt⟩))
    · exact Or.inl (lexExtStrict_cons_cons.mpr (Or.inr ⟨hge, htail⟩))
    · refine Or.inr ⟨by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact hge
      | succ k => exact hall k (Nat.lt_of_succ_lt_succ hi)

/-- Executable lexicographic extension returning `(strict, weak)` on equal-length lists. -/
def lexExt {α : Type u} {β : Type v} (r : α × β → Bool × Bool) :
    List α → List β → Bool × Bool
  | [], [] => (false, true)
  | s :: ss, t :: ts =>
    let res := r (s, t)
    if res.1 then (true, true)
    else if res.2 then lexExt r ss ts
    else (false, false)
  | _, _ => (false, false)

@[simp]
theorem lexExt_nil_nil {α : Type u} {β : Type v} (r : α × β → Bool × Bool) :
    lexExt r [] [] = (false, true) := by rfl

@[simp]
theorem lexExt_nil_cons {α : Type u} {β : Type v} (r : α × β → Bool × Bool)
    (t : β) (ts : List β) :
    lexExt r [] (t :: ts) = (false, false) := by rfl

@[simp]
theorem lexExt_cons_nil {α : Type u} {β : Type v} (r : α × β → Bool × Bool)
    (s : α) (ss : List α) :
    lexExt r (s :: ss) [] = (false, false) := by rfl

@[simp]
theorem lexExt_cons_cons {α : Type u} {β : Type v} (r : α × β → Bool × Bool)
    (s : α) (t : β) (ss : List α) (ts : List β) :
    lexExt r (s :: ss) (t :: ts) =
      let res := r (s, t)
      if res.1 then (true, true)
      else if res.2 then lexExt r ss ts
      else (false, false) := by rfl

/-- Executable `lexExt` agrees with `LexExtStrict` on its first component for equal-length lists. -/
theorem lexExt_fst_iff (r : α × α → Bool × Bool) {ss ts : List α} (hlen : ss.length = ts.length) :
    (lexExt r ss ts).1 = true ↔
      LexExtStrict (fun s t => (r (s, t)).1 = true) (fun s t => (r (s, t)).2 = true) ss ts := by
  induction ss generalizing ts with
  | nil =>
    cases ts with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [lexExt_cons_cons, lexExtStrict_cons_cons]
      cases h1 : (r (s, t)).1
      · cases h2 : (r (s, t)).2
        · simp [h1, h2]
        · simp [h1, h2, ih hlen]
      · simp [h1, hlen]

/-- Executable `lexExt` agrees with `LexExtWeak` on its second component for equal-length lists. -/
theorem lexExt_snd_iff (r : α × α → Bool × Bool) {ss ts : List α} (hlen : ss.length = ts.length) :
    (lexExt r ss ts).2 = true ↔
      LexExtWeak (fun s t => (r (s, t)).1 = true) (fun s t => (r (s, t)).2 = true) ss ts := by
  induction ss generalizing ts with
  | nil =>
    cases ts with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons s ss ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [lexExt_cons_cons, lexExtWeak_cons_cons]
      cases h1 : (r (s, t)).1
      · cases h2 : (r (s, t)).2
        · simp [h1, h2]
        · simp [h1, h2, ih hlen]
      · simp [h1, hlen]

/-- Mapping two lists before `lexExt` equals composing the comparator with the maps. -/
theorem lexExt_map₂ {α₁ α₂ β₁ β₂ : Type*} (r : β₁ × β₂ → Bool × Bool)
    (g₁ : α₁ → β₁) (g₂ : α₂ → β₂) (ss : List α₁) (ts : List α₂) :
    lexExt r (ss.map g₁) (ts.map g₂) = lexExt (fun p => r (g₁ p.1, g₂ p.2)) ss ts := by
  induction ss generalizing ts with
  | nil =>
    cases ts <;> rfl
  | cons s ss ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [List.map_cons, lexExt_cons_cons]
      cases (r (g₁ s, g₂ t)).1
      · cases (r (g₁ s, g₂ t)).2
        · rfl
        · simpa using ih ts
      · rfl

/-- If two lists of equal length are mapped by `g`, `lexExt r` on the mapped lists equals
`lexExt (fun p => r (g p.1, g p.2))` on the original lists. -/
theorem lexExt_map {β : Type v} (r : β × β → Bool × Bool) (g : α → β) (ss ts : List α) :
    lexExt r (ss.map g) (ts.map g) = lexExt (fun p => r (g p.1, g p.2)) ss ts :=
  lexExt_map₂ r g g ss ts

/-- Stripping `List.attach` from both arguments of `lexExt`. -/
theorem lexExt_attach {α₁ α₂ : Type*} (r : α₁ × α₂ → Bool × Bool)
    (ss : List α₁) (ts : List α₂) :
    lexExt (fun p : {x // x ∈ ss} × {y // y ∈ ts} => r (p.1.1, p.2.1)) ss.attach ts.attach =
      lexExt r ss ts := by
  have h := lexExt_map₂ r (Subtype.val : {x // x ∈ ss} → α₁)
    (Subtype.val : {y // y ∈ ts} → α₂) ss.attach ts.attach
  simpa using h.symm

end LexExt

end Papers.arxiv_2307_14671
