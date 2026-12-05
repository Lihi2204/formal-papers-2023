module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Automata.Piterman
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Reusable Polynomial-Time Combinators for Automata and Parity Games

Provides generic `ComputableInPolyTime` combinators over `List.range` (`any`, `all`, `find?`,
`filter.length`), budget-clamped exponentiation (`powBounded`), mixed-radix packing/unpacking
(`packDigitsBounded`, `unpackDigits`), and iterated division.

## Main definitions

* `Papers.arxiv_2307_05076.powBounded`: unary-budgeted exponentiation `min (B ^ e) M`.

## Main results

* `Papers.arxiv_2307_05076.computableInPolyTime_unary_min'`: polytime unary minimum combinator.
* `Papers.arxiv_2307_05076.computableInPolyTime_anyRange`: polytime existential over `range`.
* `Papers.arxiv_2307_05076.computableInPolyTime_allRange`: polytime universal over `range`.
* `Papers.arxiv_2307_05076.computableInPolyTime_findRange`: polytime `find?.getD` over `range`.
* `Papers.arxiv_2307_05076.computableInPolyTime_countRange`: polytime count over `range`.
* `Papers.arxiv_2307_05076.computableInPolyTime_packDigitsBounded`: polytime digit packing.
* `Papers.arxiv_2307_05076.computableInPolyTime_unpackDigits`: polytime digit unpacking.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Basic Unary and Boolean Combinators -/

theorem computableInPolyTime_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext h
  rwa [← heq]

theorem computableInPolyTime_unary_lt' {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool := by
  have h1 := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)) hg
  have heq : (fun x => decide (f x < g x)) = (fun x => decide (f x + 1 ≤ g x)) := by
    funext x; simp only [Nat.lt_iff_add_one_le]
  rw [heq]; exact h1

theorem computableInPolyTime_ite_lt {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {a b : α → ℕ} {t e : α → β}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary)
    (ht : ComputableInPolyTime t encIn encOut) (he : ComputableInPolyTime e encIn encOut) :
    ComputableInPolyTime (fun x => if a x < b x then t x else e x) encIn encOut :=
  computableInPolyTime_congr
    (ComputableInPolyTime.ite (encMid := encOut) (computableInPolyTime_unary_lt' ha hb) ht he)
    fun x => by simp only [decide_eq_true_eq]

theorem computableInPolyTime_unary_min' {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encUnary :=
  ComputableInPolyTime.unary_min.comp (hf.prod hg)

theorem computableInPolyTime_bool_beq {α : Type} {encIn : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  have h1 := ComputableInPolyTime.ite (encMid := encBool) hf hg
    (ComputableInPolyTime.bool_not.comp hg)
  have heq : (fun x => f x == g x) = (fun x => if f x = true then g x else (not ∘ g) x) := by
    funext x; dsimp only [Function.comp_apply]; cases f x <;> cases g x <;> rfl
  rw [heq]; exact h1

theorem computableInPolyTime_bool_bne {α : Type} {encIn : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x != g x) encIn encBool := by
  have h1 := ComputableInPolyTime.bool_not.comp (computableInPolyTime_bool_beq hf hg)
  have heq : (fun x => f x != g x) = (not ∘ fun x => f x == g x) := by
    funext x; dsimp only [Function.comp_apply]; cases f x <;> cases g x <;> rfl
  rw [heq]; exact h1

theorem computableInPolyTime_unary_bne {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => f x != g x) encIn encBool := by
  have h1 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hf hg)
  have heq : (fun x => f x != g x) = (not ∘ fun x => f x == g x) := by
    funext x; simp [bne]
  rw [heq]; exact h1

/-! ### Generic `List.range` Combinators (`any`, `all`, `find?`, `filter.length`) -/

private lemma foldl_or_eq_any {α : Type*} (l : List α) (p : α → Bool) (b : Bool) :
    l.foldl (fun acc x => acc || p x) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons a ls ih => simp [List.foldl_cons, ih, Bool.or_assoc]

private lemma foldl_and_eq_all {α : Type*} (l : List α) (p : α → Bool) (b : Bool) :
    l.foldl (fun acc x => acc && p x) b = (b && l.all p) := by
  induction l generalizing b with
  | nil => simp
  | cons a ls ih => simp [List.foldl_cons, ih, Bool.and_assoc]

private lemma foldl_find_eq_find?_getD {α : Type*} (l : List α) (p : α → Bool) :
    ∀ (st : Bool × α),
      (l.foldl (fun s x => if s.1 then s else if p x then (true, x) else s) st).2 =
        if st.1 then st.2 else (l.find? p).getD st.2 := by
  induction l with
  | nil => intro st; cases st.1 <;> simp
  | cons a ls ih =>
    intro ⟨b, v⟩
    cases b with
    | true =>
      have h1 := ih (true, v)
      simpa [List.foldl_cons] using h1
    | false =>
      simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases hp : p a with
      | true => simpa [hp] using ih (true, a)
      | false => simpa [hp] using ih (false, v)

private lemma foldl_count_eq_filter_length {α : Type*} (l : List α) (p : α → Bool) :
    ∀ n : ℕ, l.foldl (fun acc x => if p x then acc + 1 else acc) n = n + (l.filter p).length := by
  induction l with
  | nil => intro n; simp
  | cons a ls ih =>
    intro n
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a
    · simp [ih]
    · simp [ih]; omega

theorem computableInPolyTime_anyRange {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {len : γ → ℕ} {pred : π → ℕ → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hp : ComputableInPolyTime (fun p : π × ℕ => pred p.1 p.2) (encPair encP encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (len x)).any (pred (par x))) encIn encBool := by
  have hacc := (ComputableInPolyTime.snd encP encBool).comp
    (ComputableInPolyTime.fst (encPair encP encBool) encUnary)
  have hpr := hp.comp (((ComputableInPolyTime.fst encP encBool).comp
    (ComputableInPolyTime.fst (encPair encP encBool) encUnary)).prod
    (ComputableInPolyTime.snd (encPair encP encBool) encUnary))
  have hstep : ComputableInPolyTime (fun q : (π × Bool) × ℕ => q.1.2 || pred q.1.1 q.2)
      (encPair (encPair encP encBool) encUnary) encBool :=
    ComputableInPolyTime.bool_or' hacc hpr
  have hres := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encB := encBool)
    (step := fun p b i => b || pred p i)
    hpar (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.const (encOut := encBool) false) hstep
    (PolyBounded.const 0)
    (fun _ _ _ _ => by simp only [encBool_apply, List.length_singleton, Nat.add_zero, le_rfl])
  have heq : (fun x => (List.range (len x)).any (pred (par x))) =
      (fun x => (List.range (len x)).foldl (fun b i => b || pred (par x) i) false) := by
    funext x; rw [foldl_or_eq_any, Bool.false_or]
  rw [heq]; exact hres

theorem computableInPolyTime_allRange {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {len : γ → ℕ} {pred : π → ℕ → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hp : ComputableInPolyTime (fun p : π × ℕ => pred p.1 p.2) (encPair encP encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (len x)).all (pred (par x))) encIn encBool := by
  have hacc := (ComputableInPolyTime.snd encP encBool).comp
    (ComputableInPolyTime.fst (encPair encP encBool) encUnary)
  have hpr := hp.comp (((ComputableInPolyTime.fst encP encBool).comp
    (ComputableInPolyTime.fst (encPair encP encBool) encUnary)).prod
    (ComputableInPolyTime.snd (encPair encP encBool) encUnary))
  have hstep : ComputableInPolyTime (fun q : (π × Bool) × ℕ => q.1.2 && pred q.1.1 q.2)
      (encPair (encPair encP encBool) encUnary) encBool :=
    ComputableInPolyTime.bool_and' hacc hpr
  have hres := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encB := encBool)
    (step := fun p b i => b && pred p i)
    hpar (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.const (encOut := encBool) true) hstep
    (PolyBounded.const 0)
    (fun _ _ _ _ => by simp only [encBool_apply, List.length_singleton, Nat.add_zero, le_rfl])
  have heq : (fun x => (List.range (len x)).all (pred (par x))) =
      (fun x => (List.range (len x)).foldl (fun b i => b && pred (par x) i) true) := by
    funext x; rw [foldl_and_eq_all, Bool.true_and]
  rw [heq]; exact hres

theorem computableInPolyTime_findRange {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {par : γ → π} {len : γ → ℕ} {defVal : γ → ℕ} {pred : π → ℕ → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hdef : ComputableInPolyTime defVal encIn encUnary)
    (hp : ComputableInPolyTime (fun p : π × ℕ => pred p.1 p.2) (encPair encP encUnary) encBool) :
    ComputableInPolyTime
      (fun x => ((List.range (len x)).find? (pred (par x))).getD (defVal x)) encIn encUnary := by
  let eSt := encPair encBool encUnary
  have hst := (ComputableInPolyTime.snd encP eSt).comp
    (ComputableInPolyTime.fst (encPair encP eSt) encUnary)
  have hfound := (ComputableInPolyTime.fst encBool encUnary).comp hst
  have hi := ComputableInPolyTime.snd (encPair encP eSt) encUnary
  have hpr := hp.comp (((ComputableInPolyTime.fst encP eSt).comp
    (ComputableInPolyTime.fst (encPair encP eSt) encUnary)).prod hi)
  have hstep : ComputableInPolyTime
      (fun q : (π × Bool × ℕ) × ℕ =>
        if q.1.2.1 then q.1.2 else if pred q.1.1 q.2 then (true, q.2) else q.1.2)
      (encPair (encPair encP eSt) encUnary) eSt :=
    ComputableInPolyTime.ite (encMid := eSt) hfound hst
      (ComputableInPolyTime.ite (encMid := eSt) hpr
        ((ComputableInPolyTime.const true).prod hi) hst)
  have hinit : ComputableInPolyTime (fun x => (false, defVal x)) encIn eSt :=
    (ComputableInPolyTime.const false).prod hdef
  have hBlen : PolyBounded (fun x => (encIn x).length) len := by
    have := hlen.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using this
  have hBdef : PolyBounded (fun x => (encIn x).length) defVal := by
    have := hdef.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using this
  have hBsize : PolyBounded (fun x => (encIn x).length)
      (fun x => 3 + (len x + defVal x)) :=
    (PolyBounded.const 3).add (hBlen.add hBdef)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encA := encUnary) (encB := eSt)
    (step := fun p (s : Bool × ℕ) i => if s.1 then s else if pred p i then (true, i) else s)
    hpar (ComputableInPolyTime.range.comp hlen) hinit hstep
    (fun x _ st => st.2 ≤ len x + defVal x)
    (fun x => by dsimp only; omega)
    (fun x _ st i hpref hst' => by
      have hiMem : i ∈ List.range (len x) := hpref.subset (by simp)
      have hiLt : i < len x := List.mem_range.mp hiMem
      split_ifs <;> omega)
    (size := fun x => 3 + (len x + defVal x))
    hBsize
    (fun x _ st _ hst' => by
      simp only [eSt, length_encPair, encBool_apply, List.length_singleton,
        encUnary_apply, List.length_replicate]
      omega)
  have hres := (ComputableInPolyTime.snd encBool encUnary).comp hfold.1
  have heq : (fun x => ((List.range (len x)).find? (pred (par x))).getD (defVal x)) =
      ((fun p : Bool × ℕ => p.2) ∘ fun x =>
        (List.range (len x)).foldl
          (fun s i => if s.1 then s else if pred (par x) i then (true, i) else s)
          (false, defVal x)) := by
    funext x
    simp only [Function.comp_apply, foldl_find_eq_find?_getD, Bool.false_eq_true, ↓reduceIte]
  rw [heq]; exact hres

theorem computableInPolyTime_countRange {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {len : γ → ℕ} {pred : π → ℕ → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hp : ComputableInPolyTime (fun p : π × ℕ => pred p.1 p.2) (encPair encP encUnary) encBool) :
    ComputableInPolyTime
      (fun x => ((List.range (len x)).filter (pred (par x))).length) encIn encUnary := by
  have hacc := (ComputableInPolyTime.snd encP encUnary).comp
    (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
  have hpr := hp.comp (((ComputableInPolyTime.fst encP encUnary).comp
    (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)).prod
    (ComputableInPolyTime.snd (encPair encP encUnary) encUnary))
  have hstep : ComputableInPolyTime
      (fun q : (π × ℕ) × ℕ => if pred q.1.1 q.2 then q.1.2 + 1 else q.1.2)
      (encPair (encPair encP encUnary) encUnary) encUnary :=
    ComputableInPolyTime.ite (encMid := encUnary) hpr
      (ComputableInPolyTime.unary_add' hacc (ComputableInPolyTime.const 1)) hacc
  have hres := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encB := encUnary)
    (step := fun p acc i => if pred p i then acc + 1 else acc)
    hpar (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.const (encOut := encUnary) 0) hstep
    (PolyBounded.const 1)
    (fun _ st _ _ => by
      simp only [encUnary_apply, List.length_replicate]
      split_ifs <;> omega)
  have heq : (fun x => ((List.range (len x)).filter (pred (par x))).length) =
      (fun x => (List.range (len x)).foldl
        (fun acc i => if pred (par x) i then acc + 1 else acc) 0) := by
    funext x; rw [foldl_count_eq_filter_length, Nat.zero_add]
  rw [heq]; exact hres

/-! ### Budgeted Exponentiation, Mixed-Radix Packing/Unpacking, and Iterated Division -/

/-- Budget-clamped exponentiation `min (B ^ e) M` via `e` clamped multiplications. -/
@[expose] def powBounded (B e M : ℕ) : ℕ :=
  (fun acc => min (B * acc) M)^[e] (min 1 M)

theorem powBounded_le (B e M : ℕ) : powBounded B e M ≤ M := by
  unfold powBounded
  induction e with
  | zero => exact min_le_right 1 M
  | succ e _ => rw [Function.iterate_succ_apply']; exact min_le_right _ M

theorem powBounded_eq {B e M : ℕ} (hB : 1 ≤ B) (hM : B ^ e ≤ M) :
    powBounded B e M = B ^ e := by
  unfold powBounded
  induction e with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero] at hM ⊢
    exact Nat.min_eq_left hM
  | succ e ih =>
    have hpow : B ^ e ≤ B ^ (e + 1) := by rw [pow_succ']; exact Nat.le_mul_of_pos_left _ hB
    rw [Function.iterate_succ_apply', ih (hpow.trans hM), ← pow_succ']
    exact Nat.min_eq_left hM

theorem computableInPolyTime_powBounded :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => powBounded p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let ePar := encPair encUnary encUnary
  let eIn := encPair ePar encUnary
  have hB := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst ePar encUnary)
  have hE := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst ePar encUnary)
  have hM := ComputableInPolyTime.snd ePar encUnary
  have hparam := hB.prod hM
  have hinit := computableInPolyTime_unary_min' (ComputableInPolyTime.const 1) hM
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min (q.1.1 * q.2) q.1.2)
      (encPair ePar encUnary) encUnary :=
    computableInPolyTime_unary_min'
      (ComputableInPolyTime.unary_mul'
        ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst ePar encUnary))
        (ComputableInPolyTime.snd ePar encUnary))
      ((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst ePar encUnary))
  have hres := ComputableInPolyTime.iterateWith_spec
    (step := fun (bm : ℕ × ℕ) acc => min (bm.1 * acc) bm.2)
    hparam hE hinit hstep
    (fun p _ st => st ≤ p.2)
    (fun p => min_le_right 1 p.2)
    (fun _ _ _ _ _ => min_le_right _ _)
    (size := fun p => (eIn p).length)
    PolyBounded.self
    (fun p _ st _ hst => by
      simp only [eIn, ePar, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact hres.1

private lemma foldl_reverse_eq_foldr {α β : Type*} (f : α → β → β) (z : β) (l : List α) :
    l.reverse.foldl (fun acc x => f x acc) z = l.foldr f z := by
  induction l with
  | nil => rfl
  | cons a ls ih => simp [List.reverse_cons, List.foldl_append, ih]

theorem computableInPolyTime_packDigitsBounded :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => packDigitsBounded p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary := by
  let ePar := encPair encUnary encUnary
  let eIn := encPair ePar (encList encUnary)
  have hpar := ComputableInPolyTime.fst ePar (encList encUnary)
  have hrev := (ComputableInPolyTime.listReverse encUnary).comp
    (ComputableInPolyTime.snd ePar (encList encUnary))
  have hFst := (ComputableInPolyTime.fst ePar encUnary).comp
    (ComputableInPolyTime.fst (encPair ePar encUnary) encUnary)
  have hB := (ComputableInPolyTime.fst encUnary encUnary).comp hFst
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp hFst
  have hAcc := (ComputableInPolyTime.snd ePar encUnary).comp
    (ComputableInPolyTime.fst (encPair ePar encUnary) encUnary)
  have hD := ComputableInPolyTime.snd (encPair ePar encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => min (q.2 + q.1.1.1 * q.1.2) q.1.1.2)
      (encPair (encPair ePar encUnary) encUnary) encUnary :=
    computableInPolyTime_unary_min'
      (ComputableInPolyTime.unary_add' hD (ComputableInPolyTime.unary_mul' hB hAcc)) hM
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encA := encUnary) (encB := encUnary)
    (step := fun (bm : ℕ × ℕ) acc d => min (d + bm.1 * acc) bm.2)
    hpar hrev (ComputableInPolyTime.const (encOut := encUnary) 0) hstep
    (fun p _ st => st ≤ p.1.2)
    (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ _ => min_le_right _ _)
    (size := fun p => (eIn p).length)
    PolyBounded.self
    (fun p _ st _ hst => by
      simp only [eIn, ePar, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  have heq : (fun p : (ℕ × ℕ) × List ℕ => packDigitsBounded p.1.1 p.1.2 p.2) =
      (fun p => p.2.reverse.foldl (fun acc d => min (d + p.1.1 * acc) p.1.2) 0) := by
    funext ⟨⟨B, M⟩, ds⟩
    rw [packDigitsBounded_eq_foldr]
    exact (foldl_reverse_eq_foldr (fun d acc => min (d + B * acc) M) 0 ds).symm
  rw [heq]; exact hfold.1

private lemma unpackDigits_iter_spec (B : ℕ) :
    ∀ m x acc,
      (fun st : ℕ × List ℕ => (st.1 / B, (st.1 % B) :: st.2))^[m] (x, acc) =
        ((fun y => y / B)^[m] x, (unpackDigits B m x).reverse ++ acc) := by
  intro m
  induction m with
  | zero => intro x acc; simp [unpackDigits_zero]
  | succ m ih =>
    intro x acc
    simp only [Function.iterate_succ_apply, unpackDigits_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (x / B) ((x % B) :: acc)

theorem computableInPolyTime_unpackDigits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => unpackDigits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  let ePar := encPair encUnary encUnary
  let eIn := encPair ePar encUnary
  let eSt := encPair encUnary (encList encUnary)
  have hB := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst ePar encUnary)
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst ePar encUnary)
  have hX := ComputableInPolyTime.snd ePar encUnary
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.2, ([] : List ℕ))) eIn eSt :=
    hX.prod (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List ℕ) => (q.2.1 / q.1, (q.2.1 % q.1) :: q.2.2))
      (encPair encUnary eSt) eSt := by
    have hb := ComputableInPolyTime.fst encUnary eSt
    have hst := ComputableInPolyTime.snd encUnary eSt
    have hx := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hst
    have hacc := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hst
    exact (ComputableInPolyTime.unary_div' hx hb).prod
      ((ComputableInPolyTime.cons encUnary).comp
        ((ComputableInPolyTime.unary_mod' hx hb).prod hacc))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun B (st : ℕ × List ℕ) => (st.1 / B, (st.1 % B) :: st.2))
    hB hM hinit hstep
    (fun p k st => st.1 ≤ p.2 ∧ st.2.length ≤ k ∧ ∀ d ∈ st.2, d ≤ p.2)
    (fun _ => ⟨le_rfl, le_rfl, fun _ h => by cases h⟩)
    (fun p k st _ hst => by
      obtain ⟨hxLe, hlenLe, hdLe⟩ := hst
      refine ⟨(Nat.div_le_self _ _).trans hxLe, by simp; omega, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact (Nat.mod_le _ _).trans hxLe
      · exact hdLe d hd')
    (size := fun p =>
      let S := (eIn p).length
      2 * S + 1 + S * (2 * S + 1))
    (PolyBounded.of_forall_le 10 2 fun p => by
      dsimp only; set S := (eIn p).length; nlinarith [sq_nonneg S])
    (fun p k st hk hst => by
      obtain ⟨hxLe, hlenLe, hdLe⟩ := hst
      set S := (eIn p).length
      have hpLen : p.1.2 ≤ S ∧ p.2 ≤ S := by
        have hS : S = 2 * (2 * p.1.1 + 1 + p.1.2) + 1 + p.2 := by
          simp only [S, eIn, ePar, length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hL : (encList encUnary st.2).length ≤ S * (2 * S + 1) := by
        have h1 := length_encList_le encUnary st.2 (b := S) fun d hd => by
          rw [encUnary_apply, List.length_replicate]; exact (hdLe d hd).trans hpLen.2
        exact h1.trans (Nat.mul_le_mul_right _ (hlenLe.trans (hk.trans hpLen.1)))
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  have hrev := (ComputableInPolyTime.listReverse encUnary).comp
    ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp hiter.1)
  have heq : (fun p : (ℕ × ℕ) × ℕ => unpackDigits p.1.1 p.1.2 p.2) =
      ((fun l : List ℕ => l.reverse) ∘ (fun q : ℕ × List ℕ => q.2) ∘ fun p : (ℕ × ℕ) × ℕ =>
        (fun st : ℕ × List ℕ => (st.1 / p.1.1, (st.1 % p.1.1) :: st.2))^[p.1.2] (p.2, [])) := by
    funext ⟨⟨B, m⟩, x⟩
    simp only [Function.comp_apply, unpackDigits_iter_spec, List.append_nil, List.reverse_reverse]
  rw [heq]; exact hrev

theorem computableInPolyTime_divIter :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (fun x => x / p.1.1)^[p.1.2] p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let ePar := encPair encUnary encUnary
  have hB := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst ePar encUnary)
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst ePar encUnary)
  have hX := ComputableInPolyTime.snd ePar encUnary
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 / q.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.snd encUnary encUnary) (ComputableInPolyTime.fst encUnary encUnary)
  exact ComputableInPolyTime.iterateWith_of_bounded_growth
    (step := fun B x => x / B) hB hM hX hstep (PolyBounded.const 0)
    (fun _ st => by
      simp only [encUnary_apply, List.length_replicate, Nat.add_zero]
      exact Nat.div_le_self st _)

theorem computableInPolyTime_replicateUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  have hmap := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.fst encUnary encUnary)
    (ComputableInPolyTime.snd encUnary encUnary)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary))
  have heq : (fun p : ℕ × ℕ => List.replicate p.1 p.2) =
      (fun p : ℕ × ℕ => (List.range p.1).map (fun _ => p.2)) := by
    funext ⟨n, x⟩; simp
  rw [heq]; exact hmap

end

end Papers.arxiv_2307_05076
