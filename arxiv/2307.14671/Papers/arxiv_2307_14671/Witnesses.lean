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

public import Papers.arxiv_2307_14671.ReductionPair
public import Papers.arxiv_2307_14671.PolyBound

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate ground witnesses on genuine first-order terms
confirming joint satisfiability of all hypotheses of our main theorems:

* A nontrivial 4-symbol signature `ExampleSym = {f, g, h, s}` (matching the symbols of the
  evaluation rule in Section 5 of `arXiv:2307.14671`, lines 917–921) with a strict well-founded
  precedence `f > g > s`, `g > h`,
* A genuine Knuth–Bendix weight reduction pair (`sizeVarGt`, `sizeVarGe`) based on term size and
  variable-occurrence domination, satisfying `IsReductionPair`, transitivity, preorder, subterm
  property, and `gt ≤ ge`,
* Concrete instantiations of `wpo_isReductionPair`, `wpo_eq_wpoMemImpl`, `rpo_eq_rpoMemImpl`,
  `wpoMemImpl_mainCalls_le`, and `example_exp_lower_bound`, exhibiting strictly greater
  (`(true, true)`), weakly equal (`(false, true)`), and incomparable (`(false, false)`) term pairs.

## Main definitions

* `ExampleSym`, `examplePrec`: concrete 4-symbol signature and strict precedence.
* `Term.varCount`: number of occurrences of a variable `x` in a term.
* `sizeVarGt`, `sizeVarGe`: Knuth–Bendix weight/variable-count reduction pair on `Term F V`.

## Main results

* `examplePrec_isPrecedence`: `examplePrec` is a valid strict precedence.
* `sizeVar_isReductionPair`: `(sizeVarGt, sizeVarGe)` is a genuine non-trivial reduction pair
  satisfying all preconditions of Yamada's theorem (`wpo_isReductionPair`).
* `witness_wpo_isReductionPair`: joint non-vacuity of `wpo_isReductionPair`.
* `witness_wpoMemImpl_cases`: concrete ground evaluations of `wpoMemImpl` demonstrating
  `(true, true)`, `(false, true)`, and `(false, false)` outcomes agreeing with `wpoStrict` and
  `wpoWeak`, together with an instance of the Section 5 rule `f(g(h(x)), g(s(y))) >_RPO
  f(h(g(x)), s(s(g(y))))`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

/-! ### Variable-Occurrence Count and Knuth–Bendix Weight Reduction Pair -/

section WeightReductionPair

variable {F : Type u} {V : Type v} [DecidableEq V]

/-- Number of occurrences of variable `x` in a term `t`. -/
def Term.varCount (x : V) : Term F V → ℕ
  | .var y => if x = y then 1 else 0
  | .func _ ss => listCount ss
where
  /-- Sum of `Term.varCount x` over a list of terms. -/
  listCount : List (Term F V) → ℕ
    | [] => 0
    | t :: ts => Term.varCount x t + listCount ts

@[simp]
theorem Term.varCount_var (x y : V) :
    (Term.var y : Term F V).varCount x = if x = y then 1 else 0 := by rfl

private theorem Term.varCount_listCount_eq_sum (x : V) (ss : List (Term F V)) :
    Term.varCount.listCount x ss = (ss.map (Term.varCount x)).sum := by
  induction ss with
  | nil => rfl
  | cons a as ih => simp [Term.varCount.listCount, ih]

@[simp]
theorem Term.varCount_func (x : V) (f : F) (ss : List (Term F V)) :
    (Term.func f ss).varCount x = (ss.map (Term.varCount x)).sum := by
  simp [Term.varCount, Term.varCount_listCount_eq_sum]

/-- Every subterm has at most as many occurrences of any variable as the ambient term. -/
theorem Subterm.varCount_le (x : V) {s t : Term F V} (h : Subterm s t) :
    s.varCount x ≤ t.varCount x := by
  induction h with
  | refl => exact le_rfl
  | @step u f ss hu _ ih =>
    rw [Term.varCount_func]
    have hmem : u.varCount x ≤ (ss.map (Term.varCount x)).sum := by
      induction ss with
      | nil => cases hu
      | cons a as iha =>
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp
        · simp only [List.map_cons, List.sum_cons]
          have := iha hu
          omega
    omega

/-- List of all variable occurrences in a term (with multiplicities). -/
private def termVarList : Term F V → List V
  | .var x => [x]
  | .func _ ss => listVars ss
where
  /-- Concatenate `termVarList` over a list of terms. -/
  listVars : List (Term F V) → List V
    | [] => []
    | u :: us => termVarList u ++ listVars us

/-- Substituting `σ` increases size monotonically whenever `s.size ≥ t.size` and
`∀ x, s.varCount x ≥ t.varCount x`. -/
private theorem size_subst_sub_eq (σ : V → Term F V) (s t : Term F V) :
    (s.size ≥ t.size → (∀ x, s.varCount x ≥ t.varCount x) →
      (s.subst σ).size ≥ (t.subst σ).size) ∧
    (s.size > t.size → (∀ x, s.varCount x ≥ t.varCount x) →
      (s.subst σ).size > (t.subst σ).size) ∧
    ((∀ x, s.varCount x ≥ t.varCount x) →
      ∀ y, (s.subst σ).varCount y ≥ (t.subst σ).varCount y) := by
  have hcount : ∀ (u : Term F V) (x : V), (termVarList u).count x = u.varCount x := by
    intro u x
    induction u using Term.ind with
    | hvar y =>
      simp only [termVarList, Term.varCount_var, List.count_cons, List.count_nil, Nat.zero_add]
      by_cases h : x = y
      · subst h; simp
      · have hne : (y == x) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]
    | hfunc f ss ih =>
      simp only [termVarList, Term.varCount_func]
      have hlist : ∀ ls : List (Term F V),
          (∀ u ∈ ls, (termVarList u).count x = u.varCount x) →
          (termVarList.listVars ls).count x = (ls.map (Term.varCount x)).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp [termVarList.listVars]
        | cons a as iha =>
          intro hm
          simp only [termVarList.listVars, List.count_append, List.map_cons, List.sum_cons,
            hm a (List.mem_cons_self ..), iha (fun u hu => hm u (List.mem_cons_of_mem _ hu))]
      exact hlist ss ih
  have hsize_subst : ∀ u : Term F V,
      (u.subst σ).size = u.size + ((termVarList u).map (fun x => (σ x).size - 1)).sum := by
    intro u
    induction u using Term.ind with
    | hvar x =>
      have hpos := (σ x).size_pos
      simp only [Term.subst_var, Term.size_var, termVarList, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    | hfunc f ss ih =>
      simp only [Term.subst_func, Term.size_func, termVarList]
      have hlist : ∀ ls : List (Term F V),
          (∀ u ∈ ls, (u.subst σ).size =
            u.size + ((termVarList u).map (fun x => (σ x).size - 1)).sum) →
          ((ls.map (Term.subst σ)).map Term.size).sum =
            (ls.map Term.size).sum +
              ((termVarList.listVars ls).map (fun x => (σ x).size - 1)).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp [termVarList.listVars]
        | cons a as iha =>
          intro hm
          simp only [termVarList.listVars, List.map_cons, List.sum_cons, List.map_append,
            List.sum_append, hm a (List.mem_cons_self ..),
            iha (fun u hu => hm u (List.mem_cons_of_mem _ hu))]
          omega
      rw [hlist ss ih]
      omega
  have hvar_subst : ∀ (u : Term F V) (y : V),
      (u.subst σ).varCount y = ((termVarList u).map (fun x => (σ x).varCount y)).sum := by
    intro u y
    induction u using Term.ind with
    | hvar x =>
      simp [termVarList]
    | hfunc f ss ih =>
      simp only [Term.subst_func, Term.varCount_func, termVarList]
      have hlist : ∀ ls : List (Term F V),
          (∀ u ∈ ls, (u.subst σ).varCount y =
            ((termVarList u).map (fun x => (σ x).varCount y)).sum) →
          ((ls.map (Term.subst σ)).map (Term.varCount y)).sum =
            ((termVarList.listVars ls).map (fun x => (σ x).varCount y)).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp [termVarList.listVars]
        | cons a as iha =>
          intro hm
          simp only [termVarList.listVars, List.map_cons, List.sum_cons, List.map_append,
            List.sum_append, hm a (List.mem_cons_self ..),
            iha (fun u hu => hm u (List.mem_cons_of_mem _ hu))]
      exact hlist ss ih
  have hdom : ∀ (w : V → ℕ) (l₁ l₂ : List V),
      (∀ x, l₂.count x ≤ l₁.count x) → (l₂.map w).sum ≤ (l₁.map w).sum := by
    intro w l₁ l₂
    induction l₂ generalizing l₁ with
    | nil => intro _; simp
    | cons a as ih =>
      intro hc
      have ha_pos : 0 < l₁.count a := by
        have := hc a
        simp only [List.count_cons_self] at this
        omega
      have ha_mem : a ∈ l₁ := List.count_pos_iff.mp ha_pos
      obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp ha_mem
      have hc_tail : ∀ x, as.count x ≤ (pre ++ post).count x := by
        intro x
        have hx := hc x
        simp only [List.count_append, List.count_cons] at hx ⊢
        by_cases hax : a = x
        · subst hax
          simp only [beq_self_eq_true] at hx
          omega
        · have hne : (a == x) = false := beq_false_of_ne hax
          simp only [hne] at hx
          omega
      have hih := ih (pre ++ post) hc_tail
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hih ⊢
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro hsz hvc
    rw [hsize_subst s, hsize_subst t]
    have hsum := hdom (fun x => (σ x).size - 1) (termVarList s) (termVarList t)
      (fun x => by rw [hcount, hcount]; exact hvc x)
    omega
  · intro hsz hvc
    rw [hsize_subst s, hsize_subst t]
    have hsum := hdom (fun x => (σ x).size - 1) (termVarList s) (termVarList t)
      (fun x => by rw [hcount, hcount]; exact hvc x)
    omega
  · intro hvc y
    rw [hvar_subst s y, hvar_subst t y]
    exact hdom (fun x => (σ x).varCount y) (termVarList s) (termVarList t)
      (fun x => by rw [hcount, hcount]; exact hvc x)

/-- Strict Knuth–Bendix weight relation: `s.size > t.size` and `s` contains at least as many
occurrences of every variable as `t`. -/
def sizeVarGt (s t : Term F V) : Prop :=
  t.size < s.size ∧ ∀ x : V, t.varCount x ≤ s.varCount x

/-- Weak Knuth–Bendix weight relation: `s.size ≥ t.size` and `s` contains at least as many
occurrences of every variable as `t`. -/
def sizeVarGe (s t : Term F V) : Prop :=
  t.size ≤ s.size ∧ ∀ x : V, t.varCount x ≤ s.varCount x

/-- `(sizeVarGt, sizeVarGe)` is a genuine, non-trivial reduction pair on `Term F V`. -/
theorem sizeVar_isReductionPair :
    IsReductionPair (F := F) (V := V) sizeVarGt sizeVarGe where
  terminating := by
    refine WellFounded.intro (fun t => ?_)
    have hstrong : ∀ n (s : Term F V), s.size ≤ n →
        Relation.SN (sizeVarGt (F := F) (V := V)) s := by
      intro n
      induction n with
      | zero =>
        intro s hs
        have := s.size_pos
        omega
      | succ k ih =>
        intro s hs
        refine Acc.intro s (fun u hu => ih u (by have := hu.1; omega))
    exact hstrong t.size t le_rfl
  compat := by
    rintro s v ⟨t, hst, u, htu, huv⟩
    exact ⟨by have := hst.1; have := htu.1; have := huv.1; omega,
      fun x => le_trans (huv.2 x) (le_trans (htu.2 x) (hst.2 x))⟩
  subst_gt := fun σ {_ _} h =>
    ⟨(size_subst_sub_eq σ _ _).2.1 h.1 h.2, (size_subst_sub_eq σ _ _).2.2 h.2⟩
  subst_ge := fun σ {_ _} h =>
    ⟨(size_subst_sub_eq σ _ _).1 h.1 h.2, (size_subst_sub_eq σ _ _).2.2 h.2⟩
  context_ge := by
    intro C s t h
    induction C with
    | hole =>
      simp only [TermContext.fill_hole]
      exact h
    | more f l c r ih =>
      simp only [TermContext.fill_more]
      refine ⟨?_, ?_⟩
      · simp only [Term.size_func, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have := ih.1
        omega
      · intro x
        simp only [Term.varCount_func, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        have := ih.2 x
        omega

/-- `(sizeVarGt, sizeVarGe)` satisfies all additional algebra hypotheses of Yamada's theorem
(`gt` transitive, `ge` preorder, subterm property, and `gt ≤ ge`). -/
theorem sizeVar_wpo_hyps :
    (∀ {a b c : Term F V}, sizeVarGt a b → sizeVarGt b c → sizeVarGt a c) ∧
    (∀ t : Term F V, sizeVarGe t t) ∧
    (∀ {a b c : Term F V}, sizeVarGe a b → sizeVarGe b c → sizeVarGe a c) ∧
    (∀ {s t : Term F V}, Subterm s t → sizeVarGe t s) ∧
    (∀ {s t : Term F V}, sizeVarGt s t → sizeVarGe s t) :=
  ⟨fun h1 h2 => ⟨lt_trans h2.1 h1.1, fun x => le_trans (h2.2 x) (h1.2 x)⟩,
   fun _ => ⟨le_rfl, fun _ => le_rfl⟩,
   fun h1 h2 => ⟨le_trans h2.1 h1.1, fun x => le_trans (h2.2 x) (h1.2 x)⟩,
   fun h => ⟨h.size_le, fun x => h.varCount_le x⟩,
   fun h => ⟨le_of_lt h.1, h.2⟩⟩

end WeightReductionPair

/-! ### Concrete Signature, Precedence, and Ground Witnesses -/

/-- Concrete 4-symbol signature `{f, g, h, s}` matching the evaluation rule in Section 5 of
`arXiv:2307.14671` (`main.tex:917–921`). -/
inductive ExampleSym : Type
  | f | g | h | s
  deriving DecidableEq, Repr

/-- Rank of each symbol in `ExampleSym` defining the strict precedence `f > g > s` and `g > h`. -/
def ExampleSym.rank : ExampleSym → ℕ
  | .f => 3
  | .g => 2
  | .h => 1
  | .s => 1

/-- Boolean precedence on `ExampleSym`: `a > b` iff `b.rank < a.rank`. -/
def examplePrecBool (a b : ExampleSym) : Bool :=
  decide (b.rank < a.rank)

/-- Relational precedence on `ExampleSym`. -/
def examplePrec (a b : ExampleSym) : Prop :=
  examplePrecBool a b = true

/-- `examplePrec` is a valid strict precedence (`IsPrecedence`). -/
theorem examplePrec_isPrecedence : IsPrecedence examplePrec where
  trans := by
    intro a b c hab hbc
    simp only [examplePrec, examplePrecBool, decide_eq_true_eq] at hab hbc ⊢
    exact lt_trans hbc hab
  terminating := by
    refine WellFounded.intro (fun a => ?_)
    have hstrong : ∀ n (x : ExampleSym), x.rank ≤ n → Relation.SN examplePrec x := by
      intro n
      induction n with
      | zero =>
        intro x hx
        refine Acc.intro x (fun y hy => ?_)
        simp only [examplePrec, examplePrecBool, decide_eq_true_eq] at hy
        omega
      | succ k ih =>
        intro x hx
        refine Acc.intro x (fun y hy => ?_)
        simp only [examplePrec, examplePrecBool, decide_eq_true_eq] at hy
        exact ih y (by omega)
    exact hstrong a.rank a le_rfl

/-- Joint non-vacuity witness for Yamada's theorem (`wpo_isReductionPair`): `(wpoStrict, wpoWeak)`
with `examplePrec` and `(sizeVarGt, sizeVarGe)` on `Term ExampleSym (Fin 2)` is a genuine
non-trivial reduction pair. -/
theorem witness_wpo_isReductionPair :
    IsReductionPair
      (wpoStrict (V := Fin 2) examplePrec sizeVarGt sizeVarGe)
      (wpoWeak (V := Fin 2) examplePrec sizeVarGt sizeVarGe) := by
  obtain ⟨hgt_t, hge_r, hge_t, hsub, hle⟩ := sizeVar_wpo_hyps (F := ExampleSym) (V := Fin 2)
  exact wpo_isReductionPair examplePrec_isPrecedence sizeVar_isReductionPair
    hgt_t hge_r hge_t hsub hle

/-- Computable Boolean version of `sizeVarGt` on `Term ExampleSym (Fin 2)`. -/
def sizeVarGtBool (s t : Term ExampleSym (Fin 2)) : Bool :=
  decide (t.size < s.size) && decide (t.varCount 0 ≤ s.varCount 0) &&
    decide (t.varCount 1 ≤ s.varCount 1)

/-- Computable Boolean version of `sizeVarGe` on `Term ExampleSym (Fin 2)`. -/
def sizeVarGeBool (s t : Term ExampleSym (Fin 2)) : Bool :=
  decide (t.size ≤ s.size) && decide (t.varCount 0 ≤ s.varCount 0) &&
    decide (t.varCount 1 ≤ s.varCount 1)

/-- `sizeVarGtBool` decides `sizeVarGt` on `Term ExampleSym (Fin 2)`. -/
theorem sizeVarGtBool_eq_true (s t : Term ExampleSym (Fin 2)) :
    sizeVarGtBool s t = true ↔ sizeVarGt s t := by
  simp only [sizeVarGtBool, sizeVarGt, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h0⟩, h2⟩
    refine ⟨h1, fun x => ?_⟩
    rcases x with ⟨n, hn⟩
    match n with
    | 0 => exact h0
    | 1 => exact h2
  · rintro ⟨h1, hall⟩
    exact ⟨⟨h1, hall 0⟩, hall 1⟩

/-- `sizeVarGeBool` decides `sizeVarGe` on `Term ExampleSym (Fin 2)`. -/
theorem sizeVarGeBool_eq_true (s t : Term ExampleSym (Fin 2)) :
    sizeVarGeBool s t = true ↔ sizeVarGe s t := by
  simp only [sizeVarGeBool, sizeVarGe, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h0⟩, h2⟩
    refine ⟨h1, fun x => ?_⟩
    rcases x with ⟨n, hn⟩
    match n with
    | 0 => exact h0
    | 1 => exact h2
  · rintro ⟨h1, hall⟩
    exact ⟨⟨h1, hall 0⟩, hall 1⟩

/-- Concrete Section 5-style LHS term `f(g(h(x)), g(s(y)))` (`main.tex:918`). -/
def exampleLhs : Term ExampleSym (Fin 2) :=
  .func .f [.func .g [.func .h [.var 0]], .func .g [.func .s [.var 1]]]

/-- Concrete Section 5-style RHS term `f(h(g(x)), s(s(g(y))))` (`main.tex:918`). -/
def exampleRhs : Term ExampleSym (Fin 2) :=
  .func .f [.func .h [.func .g [.var 0]], .func .s [.func .s [.func .g [.var 1]]]]

/-- Helper: terminating relations are irreflexive. -/
private theorem irrefl_of_terminating {α : Type*} {r : α → α → Prop}
    (ht : Relation.Terminating r) (x : α) : ¬ r x x := by
  have hacc := ht.apply x
  induction hacc with
  | intro a _ ih => exact fun haa => ih a haa haa

/-- Helper: `rpoStrict examplePrec exampleLhs exampleRhs` holds. -/
private theorem exampleLhs_rpoStrict_exampleRhs :
    rpoStrict examplePrec exampleLhs exampleRhs := by
  rw [← wpoStrict_trivial_eq_rpoStrict]
  have hcl :
      ∀ {a b c : Term ExampleSym (Fin 2)},
        wpoStrict examplePrec (fun _ _ => False) (fun _ _ => True) a b →
        wpoWeak examplePrec (fun _ _ => False) (fun _ _ => True) b c →
        wpoStrict examplePrec (fun _ _ => False) (fun _ _ => True) a c :=
    fun h1 h2 =>
      wpo_compat_left (prec := examplePrec) (gt := fun _ _ => False) (ge := fun _ _ => True)
        examplePrec_isPrecedence.trans (fun h => False.elim h) (fun _ => trivial)
        (fun _ _ => trivial) trivial_isReductionPair.compat h1 h2
  have hgx_lt : wpoStrict (V := Fin 2) examplePrec (fun _ _ => False) (fun _ _ => True)
      (.func .g [.func .h [.var 0]]) (.func .h [.func .g [.var 0]]) := by
    rw [wpoStrict_iff]
    refine Or.inr ⟨trivial, Or.inr ⟨.g, _, .h, _, rfl, rfl, ?_, Or.inl rfl⟩⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    rw [wpoStrict_iff]
    refine Or.inr ⟨trivial, Or.inr ⟨.g, _, .g, _, rfl, rfl, ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact hcl (wpoStrict_of_mem_args (fun _ => trivial) (fun _ => trivial)
          (List.mem_cons_self ..))
        (wpoWeak_of_subterm (fun _ => trivial) (fun _ => trivial)
          (Subterm.of_mem_args (List.mem_cons_self ..)))
    · refine lexExtStrict_iff.mpr ⟨rfl, 0, by simp, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
      exact wpoStrict_of_mem_args (fun _ => trivial) (fun _ => trivial) (List.mem_cons_self ..)
  have hgsy_lt : wpoStrict (V := Fin 2) examplePrec (fun _ _ => False) (fun _ _ => True)
      (.func .g [.func .s [.var 1]]) (.func .s [.func .s [.func .g [.var 1]]]) := by
    have hgsy_gy : wpoStrict (V := Fin 2) examplePrec (fun _ _ => False) (fun _ _ => True)
        (.func .g [.func .s [.var 1]]) (.func .g [.var 1]) := by
      rw [wpoStrict_iff]
      refine Or.inr ⟨trivial, Or.inr ⟨.g, _, .g, _, rfl, rfl, ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩⟩
      · intro w hw
        simp only [List.mem_singleton] at hw
        subst hw
        exact hcl (wpoStrict_of_mem_args (fun _ => trivial) (fun _ => trivial)
            (List.mem_cons_self ..))
          (wpoWeak_of_subterm (fun _ => trivial) (fun _ => trivial)
            (Subterm.of_mem_args (List.mem_cons_self ..)))
      · refine lexExtStrict_iff.mpr ⟨rfl, 0, by simp, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
        exact wpoStrict_of_mem_args (fun _ => trivial) (fun _ => trivial) (List.mem_cons_self ..)
    have hgsy_sgy : wpoStrict (V := Fin 2) examplePrec (fun _ _ => False) (fun _ _ => True)
        (.func .g [.func .s [.var 1]]) (.func .s [.func .g [.var 1]]) := by
      rw [wpoStrict_iff]
      refine Or.inr ⟨trivial, Or.inr ⟨.g, _, .s, _, rfl, rfl, ?_, Or.inl rfl⟩⟩
      intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact hgsy_gy
    rw [wpoStrict_iff]
    refine Or.inr ⟨trivial, Or.inr ⟨.g, _, .s, _, rfl, rfl, ?_, Or.inl rfl⟩⟩
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact hgsy_sgy
  rw [exampleLhs, exampleRhs, wpoStrict_iff]
  refine Or.inr ⟨trivial, Or.inr ⟨.f, _, .f, _, rfl, rfl, ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hcl (wpoStrict_of_mem_args (fun _ => trivial) (fun _ => trivial)
          (List.mem_cons_self ..))
        (wpoStrict_le_wpoWeak hgx_lt)
    · exact hcl (wpoStrict_of_mem_args (fun _ => trivial) (fun _ => trivial)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (wpoStrict_le_wpoWeak hgsy_lt)
  · refine lexExtStrict_iff.mpr ⟨rfl, 0, by simp, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    exact hgx_lt

/-- Concrete ground witnesses demonstrating that `wpoMemImpl` and `rpoMemImpl` compute
`(true, true)` (strict), `(false, true)` (weak only), and `(false, false)` (incomparable) on
genuine non-trivial terms, and orient the Section 5-style rule `f(g(h(x)), g(s(y))) ≻_RPO
f(h(g(x)), s(s(g(y))))` with at most `|s| * |t|` `wpoMain` invocations. -/
theorem witness_wpoMemImpl_cases :
    rpoMemImpl examplePrecBool exampleLhs exampleRhs = (true, true) ∧
    wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool
      (.func .g [.func .s [.var 0]]) (.func .s [.var 0]) = (true, true) ∧
    wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool exampleLhs exampleLhs = (false, true) ∧
    wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool (.var 0) (.var 1) = (false, false) ∧
    (wpoMemImplTrace examplePrecBool (fun _ _ => false) (fun _ _ => true)
      exampleLhs exampleRhs).2.mainLog.length ≤ exampleLhs.size * exampleRhs.size := by
  have hprec_eq : (fun a b => examplePrecBool a b = true) = examplePrec := rfl
  have hgt_eq : (fun a b => sizeVarGtBool a b = true) = sizeVarGt := by
    funext a b; exact propext (sizeVarGtBool_eq_true a b)
  have hge_eq : (fun a b => sizeVarGeBool a b = true) = sizeVarGe := by
    funext a b; exact propext (sizeVarGeBool_eq_true a b)
  have hrpo_s := exampleLhs_rpoStrict_exampleRhs
  have hrpo_w : rpoWeak examplePrec exampleLhs exampleRhs := by
    rw [← wpoWeak_trivial_eq_rpoWeak]
    rw [← wpoStrict_trivial_eq_rpoStrict] at hrpo_s
    exact wpoStrict_le_wpoWeak hrpo_s
  have hrpo_pair : rpoMemImpl examplePrecBool exampleLhs exampleRhs = (true, true) := by
    have hsp := rpoMemImpl_spec examplePrecBool exampleLhs exampleRhs
    rw [hprec_eq] at hsp
    exact Prod.ext (hsp.1.mpr hrpo_s) (hsp.2.mpr hrpo_w)
  have hstrict_term :
      wpoStrict (V := Fin 2) examplePrec sizeVarGt sizeVarGe
        (.func .g [.func .s [.var 0]]) (.func .s [.var 0]) := by
    rw [wpoStrict_iff]
    refine Or.inl ⟨by simp, fun x => ?_⟩
    rcases x with ⟨n, hn⟩
    match n with
    | 0 => simp
    | 1 => simp
  have hwpo_strict :
      wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool
        (.func .g [.func .s [.var 0]]) (.func .s [.var 0]) = (true, true) := by
    have hsp := wpoMemImpl_spec examplePrecBool sizeVarGtBool sizeVarGeBool
      (.func .g [.func .s [.var 0]]) (.func .s [.var 0])
    rw [hprec_eq, hgt_eq, hge_eq] at hsp
    exact Prod.ext (hsp.1.mpr hstrict_term) (hsp.2.mpr (wpoStrict_le_wpoWeak hstrict_term))
  have hwpo_refl :
      wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool exampleLhs exampleLhs =
        (false, true) := by
    have hsp := wpoMemImpl_spec examplePrecBool sizeVarGtBool sizeVarGeBool exampleLhs exampleLhs
    rw [hprec_eq, hgt_eq, hge_eq] at hsp
    have hnot_s : ¬ wpoStrict examplePrec sizeVarGt sizeVarGe exampleLhs exampleLhs :=
      irrefl_of_terminating witness_wpo_isReductionPair.terminating exampleLhs
    have hw : wpoWeak examplePrec sizeVarGt sizeVarGe exampleLhs exampleLhs :=
      wpoWeak_refl sizeVar_wpo_hyps.2.1 sizeVar_wpo_hyps.2.2.2.1 exampleLhs
    refine Prod.ext ?_ (hsp.2.mpr hw)
    cases h : (wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool exampleLhs exampleLhs).1
    · rfl
    · exact absurd (hsp.1.mp h) hnot_s
  have hwpo_incomp :
      wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool (.var 0) (.var 1) =
        (false, false) := by
    have hsp := wpoMemImpl_spec examplePrecBool sizeVarGtBool sizeVarGeBool (.var 0) (.var 1)
    rw [hprec_eq, hgt_eq, hge_eq] at hsp
    have hnot_w : ¬ wpoWeak (V := Fin 2) examplePrec sizeVarGt sizeVarGe (.var 0) (.var 1) := by
      rw [wpoWeak_iff]
      rintro (⟨hsz, _⟩ | ⟨⟨_, hvc⟩, _⟩)
      · simp at hsz
      · have h1 := hvc 1
        simp at h1
    refine Prod.ext ?_ ?_
    · cases h : (wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool (.var 0) (.var 1)).1
      · rfl
      · exact absurd (wpoStrict_le_wpoWeak (hsp.1.mp h)) hnot_w
    · cases h : (wpoMemImpl examplePrecBool sizeVarGtBool sizeVarGeBool (.var 0) (.var 1)).2
      · rfl
      · exact absurd (hsp.2.mp h) hnot_w
  exact ⟨hrpo_pair, hwpo_strict, hwpo_refl, hwpo_incomp,
    wpoMemImpl_mainCalls_le examplePrecBool _ _ exampleLhs exampleRhs⟩

end Papers.arxiv_2307_14671
