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

public import Papers.arxiv_2307_14671.WPO

/-!
# Example 1 (`ex:exp`): Exponential Worst-Case Call Count of Direct Recursive WPO

This module formalizes Example 1 (`\label{ex:exp}`, `main.tex:714–727`) of René Thiemann and
Elias Wenninger, *A Verified Efficient Implementation of the Weighted Path Order*
(`arXiv:2307.14671`):

Under the trivial reduction pair `(false, true)` and empty precedence, evaluating direct recursive
`wpo` on `(f^{n+1}(x), f^{n+1}(x))` triggers at least two invocations of `(f^n(x), f^n(x))`
(via Case 2a / 2b(i) and Case 2b(ii.2)), hence at least `2^k` invocations of
`(f^{n+1-k}(x), f^{n+1-k}(x))` for every `k ≤ n + 1`, and at least `2^{n+1}` recursive calls in
total.

## Main definitions

* `iterFunc`: iterated unary function application `f^n(x)`.
* `wpoTrace`: exact call-logging instrumentation of direct recursive `wpo`.

## Main results

* `wpoTrace_fst_eq_wpo`: `wpoTrace` computes the exact same Boolean pair as `wpo`.
* `wpo_trivial_iterFunc`: closed-form evaluation of trivial `wpo` on `(f^n(x), f^m(x))`.
* `example_exp_doubling`: doubling recurrence between `f^n(x)` and `f^{n+1}(x)`.
* `example_exp_lower_bound`: at least `2^k` invocations of `(f^{n-k}(x), f^{n-k}(x))`.
* `example_exp_total_calls_ge`: at least `2^n` recursive calls in total on `(f^n(x), f^n(x))`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

section ExponentialExample

variable {F : Type u} {V : Type v}

/-- Iterated unary function application `f^n(x)` used in Example 1 (`ex:exp`, `main.tex:717`). -/
def iterFunc (f : F) : ℕ → V → Term F V
  | 0, x => .var x
  | n + 1, x => .func f [iterFunc f n x]

@[simp]
theorem iterFunc_zero (f : F) (x : V) : iterFunc f 0 x = .var x := by rfl

@[simp]
theorem iterFunc_succ (f : F) (n : ℕ) (x : V) :
    iterFunc f (n + 1) x = .func f [iterFunc f n x] := by rfl

/-- Size of `f^n(x)` is `n + 1`. -/
@[simp]
theorem size_iterFunc (f : F) (n : ℕ) (x : V) : (iterFunc f n x).size = n + 1 := by
  induction n with
  | zero => simp [iterFunc_zero]
  | succ k ih =>
    simp only [iterFunc_succ, Term.size_func, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, ih]
    omega

/-- Call-logging helper mirroring `List.any` left-to-right short-circuit evaluation. -/
def anyTrace {α β : Type*} (f : α → Bool × List β) : List α → Bool × List β
  | [] => (false, [])
  | a :: as =>
    let p := f a
    if p.1 then (true, p.2)
    else
      let q := anyTrace f as
      (q.1, p.2 ++ q.2)

private theorem anyTrace_fst {α β : Type*} (f : α → Bool × List β) (l : List α) :
    (anyTrace f l).1 = l.any (fun a => (f a).1) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [anyTrace, List.any_cons]
    cases (f a).1
    · simpa using ih
    · rfl

private theorem anyTrace_attach {α β : Type*} (f : α → Bool × List β) (l : List α) :
    anyTrace (fun u : {a // a ∈ l} => f u.1) l.attach = anyTrace f l := by
  have hgen : ∀ (us : List {a // a ∈ l}),
      anyTrace (fun u => f u.1) us = anyTrace f (us.map Subtype.val) := by
    intro us
    induction us with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, anyTrace]
      cases (f u.1).1
      · simp [ih]
      · rfl
  simpa using hgen l.attach

/-- Call-logging helper mirroring `List.all` left-to-right short-circuit evaluation. -/
def allTrace {α β : Type*} (f : α → Bool × List β) : List α → Bool × List β
  | [] => (true, [])
  | a :: as =>
    let p := f a
    if p.1 then
      let q := allTrace f as
      (q.1, p.2 ++ q.2)
    else (false, p.2)

private theorem allTrace_fst {α β : Type*} (f : α → Bool × List β) (l : List α) :
    (allTrace f l).1 = l.all (fun a => (f a).1) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [allTrace, List.all_cons]
    cases (f a).1
    · rfl
    · simpa using ih

private theorem allTrace_attach {α β : Type*} (f : α → Bool × List β) (l : List α) :
    allTrace (fun u : {a // a ∈ l} => f u.1) l.attach = allTrace f l := by
  have hgen : ∀ (us : List {a // a ∈ l}),
      allTrace (fun u => f u.1) us = allTrace f (us.map Subtype.val) := by
    intro us
    induction us with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, allTrace]
      cases (f u.1).1
      · rfl
      · simp [ih]
  simpa using hgen l.attach

/-- Call-logging helper mirroring `lexExt` left-to-right short-circuit evaluation. -/
def lexExtTrace {α β γ : Type*} (r : α × β → (Bool × Bool) × List γ) :
    List α → List β → (Bool × Bool) × List γ
  | [], [] => ((false, true), [])
  | s :: ss, t :: ts =>
    let p := r (s, t)
    if p.1.1 then ((true, true), p.2)
    else if p.1.2 then
      let q := lexExtTrace r ss ts
      (q.1, p.2 ++ q.2)
    else ((false, false), p.2)
  | _, _ => ((false, false), [])

private theorem lexExtTrace_fst {α β γ : Type*} (r : α × β → (Bool × Bool) × List γ)
    (ss : List α) (ts : List β) :
    (lexExtTrace r ss ts).1 = lexExt (fun p => (r p).1) ss ts := by
  induction ss generalizing ts with
  | nil =>
    cases ts <;> simp [lexExtTrace]
  | cons s ss ih =>
    cases ts with
    | nil => simp [lexExtTrace]
    | cons t ts =>
      simp only [lexExtTrace, lexExt_cons_cons]
      cases (r (s, t)).1.1
      · cases (r (s, t)).1.2
        · rfl
        · simpa using ih ts
      · rfl

private theorem lexExtTrace_attach {α β γ : Type*} (r : α × β → (Bool × Bool) × List γ)
    (ss : List α) (ts : List β) :
    lexExtTrace (fun q : {a // a ∈ ss} × {b // b ∈ ts} => r (q.1.1, q.2.1))
      ss.attach ts.attach = lexExtTrace r ss ts := by
  have hgen : ∀ (us : List {a // a ∈ ss}) (vs : List {b // b ∈ ts}),
      lexExtTrace (fun q => r (q.1.1, q.2.1)) us vs =
        lexExtTrace r (us.map Subtype.val) (vs.map Subtype.val) := by
    intro us
    induction us with
    | nil => intro vs; cases vs <;> rfl
    | cons u us ih =>
      intro vs
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.map_cons, lexExtTrace]
        cases (r (u.1, v.1)).1.1
        · cases (r (u.1, v.1)).1.2
          · rfl
          · simp [ih vs]
        · rfl
  simpa using hgen ss.attach ts.attach

/-- Exact call-logging instrumentation of direct recursive `wpo`: returns the Boolean pair
computed by `wpo` together with the exact list of `(s, t)` argument pairs on which `wpo` is
invoked during evaluation. -/
def wpoTrace [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) :
    Term F V × Term F V → (Bool × Bool) × List (Term F V × Term F V)
  | (s, t) =>
    if gt s t then ((true, true), [(s, t)])
    else if !ge s t then ((false, false), [(s, t)])
    else
      match s with
      | .var x =>
        match t with
        | .var y => ((false, decide (x = y)), [(s, t)])
        | .func _ _ => ((false, false), [(s, t)])
      | .func f ss =>
        let p2a := anyTrace (fun (u : {u // u ∈ ss}) =>
          let r := wpoTrace prec gt ge (u.1, t)
          (r.1.2, r.2)) ss.attach
        if p2a.1 then ((true, true), (s, t) :: p2a.2)
        else
          match t with
          | .var _ => ((false, false), (s, t) :: p2a.2)
          | .func g ts =>
            let p2bi := allTrace (fun (v : {v // v ∈ ts}) =>
              let r := wpoTrace prec gt ge (.func f ss, v.1)
              (r.1.1, r.2)) ts.attach
            if p2bi.1 then
              if prec f g then ((true, true), (s, t) :: (p2a.2 ++ p2bi.2))
              else if f == g && ss.length == ts.length then
                let plex := lexExtTrace (fun q : {u // u ∈ ss} × {v // v ∈ ts} =>
                  wpoTrace prec gt ge (q.1.1, q.2.1)) ss.attach ts.attach
                (plex.1, (s, t) :: (p2a.2 ++ p2bi.2 ++ plex.2))
              else ((false, false), (s, t) :: (p2a.2 ++ p2bi.2))
            else ((false, false), (s, t) :: (p2a.2 ++ p2bi.2))
termination_by p => p.1.size + p.2.size
decreasing_by
  · have hlt := Term.size_lt_of_mem_args (f := f) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := g) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := f) q.1.2
    have h2 := Term.size_lt_of_mem_args (f := g) q.2.2
    omega

/-- Unattached unfolding equation for `wpoTrace`. -/
theorem wpoTrace_eq [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    wpoTrace prec gt ge (s, t) =
      if gt s t then ((true, true), [(s, t)])
      else if !ge s t then ((false, false), [(s, t)])
      else
        match s with
        | .var x =>
          match t with
          | .var y => ((false, decide (x = y)), [(s, t)])
          | .func _ _ => ((false, false), [(s, t)])
        | .func f ss =>
          let p2a := anyTrace (fun u =>
            let r := wpoTrace prec gt ge (u, t)
            (r.1.2, r.2)) ss
          if p2a.1 then ((true, true), (s, t) :: p2a.2)
          else
            match t with
            | .var _ => ((false, false), (s, t) :: p2a.2)
            | .func g ts =>
              let p2bi := allTrace (fun v =>
                let r := wpoTrace prec gt ge (.func f ss, v)
                (r.1.1, r.2)) ts
              if p2bi.1 then
                if prec f g then ((true, true), (s, t) :: (p2a.2 ++ p2bi.2))
                else if f == g && ss.length == ts.length then
                  let plex := lexExtTrace (wpoTrace prec gt ge) ss ts
                  (plex.1, (s, t) :: (p2a.2 ++ p2bi.2 ++ plex.2))
                else ((false, false), (s, t) :: (p2a.2 ++ p2bi.2))
              else ((false, false), (s, t) :: (p2a.2 ++ p2bi.2)) := by
  rw [wpoTrace.eq_def]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases s with
      | var x => cases t <;> rfl
      | func f ss =>
        dsimp only
        rw [anyTrace_attach (fun u =>
          let r := wpoTrace prec gt ge (u, t)
          (r.1.2, r.2)) ss]
        split
        · rfl
        · cases t with
          | var y => rfl
          | func g ts =>
            dsimp only
            rw [allTrace_attach (fun v =>
              let r := wpoTrace prec gt ge (.func f ss, v)
              (r.1.1, r.2)) ts]
            split
            · split
              · rfl
              · split
                · dsimp only
                  rw [lexExtTrace_attach (wpoTrace prec gt ge) ss ts]
                · rfl
            · rfl

private theorem list_any_congr {α : Type*} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_all_congr {α : Type*} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem lexExt_congr {α β : Type*} {r₁ r₂ : α × β → Bool × Bool}
    {ss : List α} {ts : List β}
    (h : ∀ a ∈ ss, ∀ b ∈ ts, r₁ (a, b) = r₂ (a, b)) :
    lexExt r₁ ss ts = lexExt r₂ ss ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp
  | cons s ss ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [lexExt_cons_cons, h s (List.mem_cons_self ..) t (List.mem_cons_self ..)]
      cases (r₂ (s, t)).1
      · cases (r₂ (s, t)).2
        · rfl
        · simpa using ih (fun a ha b hb =>
            h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      · rfl

/-- `wpoTrace` computes the exact same `(Bool × Bool)` value as `wpo`. -/
theorem wpoTrace_fst_eq_wpo [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (p : Term F V × Term F V) :
    (wpoTrace prec gt ge p).1 = wpo prec gt ge p := by
  have hstrong : ∀ n (s t : Term F V), s.size + t.size ≤ n →
      (wpoTrace prec gt ge (s, t)).1 = wpo prec gt ge (s, t) := by
    intro n
    induction n with
    | zero =>
      intro s t hle
      have := s.size_pos
      omega
    | succ k ih =>
      intro s t hle
      rw [wpoTrace_eq, wpo_eq]
      dsimp only
      split
      · rfl
      · split
        · rfl
        · cases s with
          | var x => cases t <;> rfl
          | func f ss =>
            dsimp only
            have hany :
                (anyTrace (fun u =>
                  ((wpoTrace prec gt ge (u, t)).1.2, (wpoTrace prec gt ge (u, t)).2)) ss).1 =
                ss.any (fun u => (wpo prec gt ge (u, t)).2) := by
              rw [anyTrace_fst]
              exact list_any_congr (fun u hu => by
                have hlt := Term.size_lt_of_mem_args (f := f) hu
                rw [ih u t (by omega)])
            rw [hany]
            split
            · rfl
            · cases t with
              | var y => rfl
              | func g ts =>
                dsimp only
                have hall :
                    (allTrace (fun v =>
                      ((wpoTrace prec gt ge (.func f ss, v)).1.1,
                        (wpoTrace prec gt ge (.func f ss, v)).2)) ts).1 =
                    ts.all (fun v => (wpo prec gt ge (.func f ss, v)).1) := by
                  rw [allTrace_fst]
                  exact list_all_congr (fun v hv => by
                    have hlt := Term.size_lt_of_mem_args (f := g) hv
                    rw [ih (.func f ss) v (by omega)])
                rw [hall]
                split
                · split
                  · rfl
                  · split
                    · dsimp only
                      rw [lexExtTrace_fst]
                      exact lexExt_congr (fun a ha b hb => by
                        have h1 := Term.size_lt_of_mem_args (f := f) ha
                        have h2 := Term.size_lt_of_mem_args (f := g) hb
                        exact ih a b (by omega))
                    · rfl
                · rfl
  exact hstrong (p.1.size + p.2.size) p.1 p.2 le_rfl

/-- Evaluation of trivial WPO (`prec = false`, `gt = false`, `ge = true`) on `(f^n(x), f^m(x))`. -/
theorem wpo_trivial_iterFunc [DecidableEq F] [DecidableEq V] (f : F) (x : V) (n m : ℕ) :
    wpo (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
      (iterFunc f n x, iterFunc f m x) =
      if m < n then (true, true)
      else if n = m then (false, true)
      else (false, false) := by
  have hstrong : ∀ k n m, n + m ≤ k →
      wpo (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f n x, iterFunc f m x) =
        if m < n then (true, true)
        else if n = m then (false, true)
        else (false, false) := by
    intro k
    induction k with
    | zero =>
      intro n m hle
      have hn : n = 0 := by omega
      have hm : m = 0 := by omega
      subst hn; subst hm
      rw [wpo_eq]
      simp [iterFunc_zero]
    | succ k ih =>
      intro n m hle
      cases n with
      | zero =>
        cases m with
        | zero =>
          rw [wpo_eq]
          simp [iterFunc_zero]
        | succ m' =>
          rw [wpo_eq]
          simp [iterFunc_zero, iterFunc_succ]
      | succ n' =>
        rw [wpo_eq]
        simp only [iterFunc_succ, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
          List.any_cons, List.any_nil, Bool.or_false]
        rw [ih n' m (by omega)]
        by_cases hmn : m < n' + 1
        · have h2a : (if m < n' then (true, true) else if n' = m then (false, true)
              else (false, false)).2 = true := by
            by_cases hlt : m < n'
            · simp [hlt]
            · have heq : n' = m := by omega
              simp [heq]
          simp [hmn, h2a]
        · have hnotlt : ¬ m < n' := by omega
          have hnotne : ¬ n' = m := by omega
          simp only [hnotlt, hnotne, ↓reduceIte]
          cases m with
          | zero => omega
          | succ m' =>
            simp only [iterFunc_succ, List.all_cons, List.all_nil, Bool.and_true]
            have hrec := ih (n' + 1) m' (by omega)
            simp only [iterFunc_succ] at hrec
            rw [hrec]
            by_cases heq : n' + 1 = m' + 1
            · have hm'lt : m' < n' + 1 := by omega
              simp only [hm'lt, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true,
                List.length_cons, List.length_nil, Bool.and_self, lexExt_cons_cons,
                lexExt_nil_nil]
              rw [ih n' m' (by omega)]
              have hn'm' : n' = m' := by omega
              simp [hn'm']
            · have hnotlt' : ¬ m' < n' + 1 := by omega
              have hnotlt'' : ¬ m' < n' := by omega
              have hn'ne : ¬ n' = m' := by omega
              simp only [hnotlt', ↓reduceIte]
              by_cases hnm' : n' + 1 = m'
              · simp [hnm']
              · simp [hnm', hnotlt'', hn'ne]
  exact hstrong (n + m) n m le_rfl

/-- Every evaluation of `wpoTrace prec gt ge (s, t)` begins its trace log with `(s, t)`. -/
private theorem wpoTrace_snd_head [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    ∃ rest, (wpoTrace prec gt ge (s, t)).2 = (s, t) :: rest := by
  rw [wpoTrace_eq]
  dsimp only
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨[], rfl⟩
    · cases s with
      | var x => cases t <;> exact ⟨[], rfl⟩
      | func f ss =>
        dsimp only
        split
        · exact ⟨_, rfl⟩
        · cases t with
          | var y => exact ⟨_, rfl⟩
          | func g ts =>
            dsimp only
            split
            · split
              · exact ⟨_, rfl⟩
              · split
                · exact ⟨_, rfl⟩
                · exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩

/-- Helper: trace of `wpoTrace` on `(f^{n+1}(x), f^{n+2}(x))` includes the full trace of
`(f^{n+1}(x), f^{n+1}(x))` via Case 2b(i). -/
private theorem wpoTrace_step_lt_contains [DecidableEq F] [DecidableEq V] (f : F) (x : V)
    (n : ℕ) (q : Term F V × Term F V) :
    ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f (n + 1) x, iterFunc f (n + 1) x)).2).count q ≤
    ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f (n + 1) x, iterFunc f (n + 2) x)).2).count q := by
  have h1 :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f n x, Term.func f [Term.func f [iterFunc f n x]])).1.2 = false := by
    change (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
      (fun _ _ : Term F V => true) (iterFunc f n x, iterFunc f (n + 2) x)).1.2 = false
    rw [wpoTrace_fst_eq_wpo, wpo_trivial_iterFunc]
    have h1' : ¬ n + 2 < n := by omega
    simp [h1']
  have h2 :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (Term.func f [iterFunc f n x], Term.func f [iterFunc f n x])).1.1 = false := by
    change (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
      (fun _ _ : Term F V => true) (iterFunc f (n + 1) x, iterFunc f (n + 1) x)).1.1 = false
    rw [wpoTrace_fst_eq_wpo, wpo_trivial_iterFunc]
    simp
  conv_rhs => rw [wpoTrace_eq]
  simp only [iterFunc_succ, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    anyTrace, allTrace, h1, h2, List.append_nil, List.count_cons, List.count_append]
  omega

/-- Helper: trace of `wpoTrace` on `(f(x), x)` includes the full trace of `(x, x)` via Case 2a. -/
private theorem wpoTrace_one_zero_contains [DecidableEq F] [DecidableEq V] (f : F) (x : V)
    (q : Term F V × Term F V) :
    ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f 0 x, iterFunc f 0 x)).2).count q ≤
    ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f 1 x, iterFunc f 0 x)).2).count q := by
  have h0 :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (Term.var x, Term.var x)).1.2 = true := by
    change (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
      (fun _ _ : Term F V => true) (iterFunc f 0 x, iterFunc f 0 x)).1.2 = true
    rw [wpoTrace_fst_eq_wpo]
    have ht := wpo_trivial_iterFunc f x 0 0
    simp only [Nat.lt_irrefl, ↓reduceIte] at ht
    rw [ht]
  conv_rhs => rw [wpoTrace_eq]
  simp only [iterFunc_succ, iterFunc_zero, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    anyTrace, h0, List.count_cons]
  omega

/-- Example 1 (`ex:exp`, `main.tex:714–727`) doubling step: for every `n : ℕ` and any query pair
`q`, evaluating direct recursive `wpo` on `(f^{n+1}(x), f^{n+1}(x))` produces at least twice as
many invocations of `q` as evaluating `(f^n(x), f^n(x))` (via Case 2a / 2b(i) and Case 2b(ii.2)). -/
theorem example_exp_doubling [DecidableEq F] [DecidableEq V] (f : F) (x : V)
    (n : ℕ) (q : Term F V × Term F V) :
    2 * ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
        (fun _ _ : Term F V => true) (iterFunc f n x, iterFunc f n x)).2).count q ≤
    ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
        (fun _ _ : Term F V => true) (iterFunc f (n + 1) x, iterFunc f (n + 1) x)).2).count q := by
  have h2a :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f n x, Term.func f [iterFunc f n x])).1.2 = false := by
    change (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
      (fun _ _ : Term F V => true) (iterFunc f n x, iterFunc f (n + 1) x)).1.2 = false
    rw [wpoTrace_fst_eq_wpo, wpo_trivial_iterFunc]
    have h1' : ¬ n + 1 < n := by omega
    simp [h1']
  have h2bi :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (Term.func f [iterFunc f n x], iterFunc f n x)).1.1 = true := by
    change (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
      (fun _ _ : Term F V => true) (iterFunc f (n + 1) x, iterFunc f n x)).1.1 = true
    rw [wpoTrace_fst_eq_wpo, wpo_trivial_iterFunc]
    simp
  have hlex1 :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f n x, iterFunc f n x)).1.1 = false := by
    rw [wpoTrace_fst_eq_wpo, wpo_trivial_iterFunc]
    simp
  have hlex2 :
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
        (iterFunc f n x, iterFunc f n x)).1.2 = true := by
    rw [wpoTrace_fst_eq_wpo, wpo_trivial_iterFunc]
    simp
  conv_rhs => rw [wpoTrace_eq]
  simp only [iterFunc_succ, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    anyTrace, allTrace, lexExtTrace, h2a, h2bi, hlex1, hlex2, beq_self_eq_true,
    List.length_cons, List.length_nil, Bool.and_self, List.append_nil,
    List.count_cons, List.count_append]
  cases n with
  | zero =>
    have h := wpoTrace_one_zero_contains f x q
    simp only [iterFunc_succ, iterFunc_zero] at h ⊢
    omega
  | succ m =>
    have h := wpoTrace_step_lt_contains f x m q
    simp only [iterFunc_succ] at h ⊢
    omega

/-- Example 1 (`ex:exp`, `main.tex:714–727`) exponential lower bound:
for every `n : ℕ` and every `k ≤ n`, direct recursive `wpo` on `(f^n(x), f^n(x))`
invokes `(f^{n-k}(x), f^{n-k}(x))` at least `2 ^ k` times. -/
theorem example_exp_lower_bound [DecidableEq F] [DecidableEq V] (f : F) (x : V) :
    ∀ (n k : ℕ), k ≤ n →
      2 ^ k ≤
        ((wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
          (fun _ _ : Term F V => true) (iterFunc f n x, iterFunc f n x)).2).count
            (iterFunc f (n - k) x, iterFunc f (n - k) x) := by
  intro n k hk
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_zero]
    obtain ⟨rest, hrest⟩ := wpoTrace_snd_head (fun _ _ : F => false)
      (fun _ _ : Term F V => false) (fun _ _ : Term F V => true)
      (iterFunc f n x) (iterFunc f n x)
    rw [hrest, List.count_cons_self]
    omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
      have hdoub := example_exp_doubling f x m (iterFunc f (m - k) x, iterFunc f (m - k) x)
      have hih := ih m hkm
      rw [Nat.pow_succ]
      omega

/-- Direct recursive `wpo` on `(f^n(x), f^n(x))` makes at least `2 ^ n` recursive calls in total
(exponential in `|f^n(x)| = n + 1`). -/
theorem example_exp_total_calls_ge [DecidableEq F] [DecidableEq V] (f : F) (x : V) (n : ℕ) :
    2 ^ n ≤
      (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
        (fun _ _ : Term F V => true) (iterFunc f n x, iterFunc f n x)).2.length := by
  have h1 := example_exp_lower_bound f x n n le_rfl
  have h2 := List.count_le_length (a := (iterFunc f (n - n) x, iterFunc f (n - n) x))
    (l := (wpoTrace (fun _ _ : F => false) (fun _ _ : Term F V => false)
      (fun _ _ : Term F V => true) (iterFunc f n x, iterFunc f n x)).2)
  omega

end ExponentialExample

end Papers.arxiv_2307_14671
