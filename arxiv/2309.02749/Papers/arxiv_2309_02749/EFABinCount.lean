module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2309_02749.EFABinCountDefs
public import Papers.arxiv_2309_02749.EFAGoldstine
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 3b): `O(log n)` Group Memory Complexity over `F₂ × ℤ₂` and `F₂`

1-counter EFA accepting `langBinCount` with `O(log n)` group memory complexity, transported to
`F₂ × ℤ₂` and `F₂`, from Section 4 of Victor Mitrana and Mihaela Păun, *"On the Degree of
Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`,
`main.tex:474-486`).

## Main definitions

* `Papers.arxiv_2309_02749.BinMismatchState`, `binMismatchEFA`: 1-counter EFA over
  `Multiplicative ℤ` detecting adjacent block mismatches `binSucc u ≠ v`.
* `Papers.arxiv_2309_02749.binCountEFA`: EFA over `Multiplicative ℤ` accepting
  `langBinCount` with `gmc ∈ O(log n)`.

## Main results

* `binCountEFA_language`, `binCountEFA_gmc_bigO_log`.
* `exists_efa_freeGroup2_prod_zmod2_gmc_log` (Lemma `ante_log`, `main.tex:477-479`): EFA over
  `F₂ × ℤ₂` accepting a non-regular language with `gmc ∈ O(log n)`.
* `exists_efa_freeGroup2_gmc_log` (Theorem `log`, `main.tex:483-485`): EFA over `F₂` accepting
  a non-regular language with `gmc ∈ O(log n)`.
-/

public section

namespace Papers.arxiv_2309_02749

private def zOneB : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
private def zNegOneB : Multiplicative ℤ := Multiplicative.ofAdd (-1 : ℤ)

private lemma zOneB_ne_one : zOneB ≠ 1 := fun h ↦ by
  have : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h; omega

private lemma one_ne_zOneB : (1 : Multiplicative ℤ) ≠ zOneB := zOneB_ne_one.symm

private lemma zNegOneB_ne_one : zNegOneB ≠ 1 := fun h ↦ by
  have : (-1 : ℤ) = 0 := congrArg Multiplicative.toAdd h; omega

private lemma one_ne_zNegOneB : (1 : Multiplicative ℤ) ≠ zNegOneB := zNegOneB_ne_one.symm

/-- State space of the 1-counter EFA checking adjacent block mismatches `binSucc u ≠ v`. -/
inductive BinMismatchState
  | start
  | skip
  | c1ReadU (carry : Bool)
  | c1SkipU (exp : Bool)
  | c1ReadV (exp : Bool)
  | c2ReadU
  | c2SkipU
  | c2ReadV
  | c3ReadU
  | c3ReadV
  | c4ReadU (seenFalse : Bool)
  | c4ReadV
  | c5ReadU
  | c5ReadV
  | c5AfterTrue
  | done
deriving DecidableEq

/-- `BinMismatchState` is finite (20 states). -/
instance : Finite BinMismatchState := by
  let f : BinMismatchState → Fin 20 := fun s ↦
    match s with
    | .start => 0 | .skip => 1
    | .c1ReadU false => 2 | .c1ReadU true => 3
    | .c1SkipU false => 4 | .c1SkipU true => 5
    | .c1ReadV false => 6 | .c1ReadV true => 7
    | .c2ReadU => 8 | .c2SkipU => 9 | .c2ReadV => 10
    | .c3ReadU => 11 | .c3ReadV => 12
    | .c4ReadU false => 13 | .c4ReadU true => 14 | .c4ReadV => 15
    | .c5ReadU => 16 | .c5ReadV => 17 | .c5AfterTrue => 18 | .done => 19
  let g : Fin 20 → BinMismatchState := fun n ↦
    match n.val with
    | 0 => .start | 1 => .skip
    | 2 => .c1ReadU false | 3 => .c1ReadU true
    | 4 => .c1SkipU false | 5 => .c1SkipU true
    | 6 => .c1ReadV false | 7 => .c1ReadV true
    | 8 => .c2ReadU | 9 => .c2SkipU | 10 => .c2ReadV
    | 11 => .c3ReadU | 12 => .c3ReadV
    | 13 => .c4ReadU false | 14 => .c4ReadU true | 15 => .c4ReadV
    | 16 => .c5ReadU | 17 => .c5ReadV | 18 => .c5AfterTrue | _ => .done
  refine Finite.of_injective f (Function.LeftInverse.injective (g := g) fun s ↦ ?_)
  cases s with
  | c1ReadU b | c1SkipU b | c1ReadV b | c4ReadU b => cases b <;> rfl
  | _ => rfl

private def fin3Case {α : Type*} (a : Fin 3) (v0 v1 v2 : α) : α :=
  match a.val with
  | 0 => v0
  | 1 => v1
  | _ => v2

private lemma fin3Case_zero {α : Type*} (v0 v1 v2 : α) : fin3Case 0 v0 v1 v2 = v0 := rfl
private lemma fin3Case_one {α : Type*} (v0 v1 v2 : α) : fin3Case 1 v0 v1 v2 = v1 := rfl
private lemma fin3Case_two {α : Type*} (v0 v1 v2 : α) : fin3Case 2 v0 v1 v2 = v2 := rfl

private lemma fin3Case_ite {α : Type*} (b : Bool) (v0 v1 v2 : α) :
    fin3Case (if b then 1 else 0) v0 v1 v2 = if b then v1 else v0 := by
  cases b <;> rfl

/-- 1-counter EFA over `Multiplicative ℤ` detecting adjacent block mismatches `binSucc u ≠ v`. -/
def binMismatchEFA : EFA BinMismatchState (Fin 3) (Multiplicative ℤ) where
  start := .start
  accept := {.done}
  trans q a :=
    match q with
    | .start => fin3Case a ∅ ∅
        {(.skip, 1), (.c1ReadU true, 1), (.c2ReadU, 1), (.c3ReadU, 1),
         (.c4ReadU false, 1), (.c5ReadU, 1)}
    | .skip => fin3Case a {(.skip, 1)} {(.skip, 1)}
        {(.skip, 1), (.c1ReadU true, 1), (.c2ReadU, 1), (.c3ReadU, 1),
         (.c4ReadU false, 1), (.c5ReadU, 1)}
    | .c1ReadU c => fin3Case a
        {(.c1ReadU false, zOneB), (.c1SkipU (xor false c), 1)}
        {(.c1ReadU c, zOneB), (.c1SkipU (xor true c), 1)} ∅
    | .c1SkipU e => fin3Case a {(.c1SkipU e, 1)} {(.c1SkipU e, 1)} {(.c1ReadV e, 1)}
    | .c1ReadV e => fin3Case a
        (if e = true then {(.c1ReadV e, zNegOneB), (.done, 1)} else {(.c1ReadV e, zNegOneB)})
        (if e = false then {(.c1ReadV e, zNegOneB), (.done, 1)} else {(.c1ReadV e, zNegOneB)}) ∅
    | .c2ReadU => fin3Case a
        {(.c2ReadU, zOneB), (.c2SkipU, 1)} {(.c2ReadU, zOneB), (.c2SkipU, 1)} ∅
    | .c2SkipU => fin3Case a {(.c2SkipU, 1)} {(.c2SkipU, 1)} {(.c2ReadV, 1)}
    | .c2ReadV => fin3Case a {(.c2ReadV, zNegOneB)} {(.c2ReadV, zNegOneB)} {(.done, 1)}
    | .c3ReadU => fin3Case a ∅ {(.c3ReadU, zOneB)} {(.c3ReadV, 1)}
    | .c3ReadV => fin3Case a {(.c3ReadV, zNegOneB)} {(.c3ReadV, zNegOneB)} {(.done, 1)}
    | .c4ReadU sf => fin3Case a
        {(.c4ReadU true, zOneB)} {(.c4ReadU sf, zOneB)} (if sf then {(.c4ReadV, 1)} else ∅)
    | .c4ReadV => fin3Case a
        {(.c4ReadV, zNegOneB), (.done, 1)} {(.c4ReadV, zNegOneB), (.done, 1)} ∅
    | .c5ReadU => fin3Case a ∅ {(.c5ReadU, zOneB)} {(.c5ReadV, 1)}
    | .c5ReadV => fin3Case a
        {(.c5ReadV, zNegOneB), (.done, 1)} {(.c5ReadV, zNegOneB), (.c5AfterTrue, 1)} ∅
    | .c5AfterTrue => fin3Case a {(.done, 1)} {(.done, 1)} ∅
    | .done => {(.done, 1)}

private lemma bm_done_sound {w : List (Fin 3)} {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.done, w, m) (.done, [], 1) k) : m = 1 := by
  induction w generalizing m k with
  | nil => exact hr.inv_nil.2.1
  | cons a ws ih =>
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · simp only [binMismatchEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, _⟩; exact ih hrest
    · simp only [binMismatchEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
      exact absurd htr.2 hr1

private lemma bm_done_run (w : List (Fin 3)) :
    binMismatchEFA.Run (.done, w, 1) (.done, [], 1) 0 := by
  induction w with
  | nil => exact EFA.Run.refl _
  | cons a ws ih =>
    exact EFA.Run.reg (s := .done) (by simp [binMismatchEFA]) ih

private lemma bm_no_hash_run {st : BinMismatchState} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (ht : binMismatchEFA.trans st 2 = ∅)
    (hr : binMismatchEFA.Run (st, encBits [] ++ 2 :: rest, m) (.done, [], 1) k) : False := by
  rw [encBits_nil, List.nil_append] at hr
  rcases hr.inv_cons with ⟨_, htr, _⟩ | ⟨_, _, _, _, _, htr, _⟩ <;> simp [ht] at htr

private lemma bm_c1ReadV_sound {e : Bool} {v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c1ReadV e, encBits v ++ 2 :: rest, m) (.done, [], 1) k) :
    ∃ (t : ℕ) (ht : t < v.length), Multiplicative.toAdd m = (t : ℤ) ∧ v[t] ≠ e := by
  induction v generalizing m k with
  | nil => exact (bm_no_hash_run (by simp [binMismatchEFA, fin3Case_two]) hr).elim
  | cons b vs ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · cases b <;> cases e <;>
        simp only [binMismatchEFA, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          fin3Case_zero, fin3Case_one, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at htr
      · exact absurd htr.2 one_ne_zNegOneB
      · rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩
        · exact absurd hbad one_ne_zNegOneB
        · exact ⟨0, Nat.zero_lt_succ _, by rw [bm_done_sound hrest]; rfl, by simp⟩
      · rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩
        · exact absurd hbad one_ne_zNegOneB
        · exact ⟨0, Nat.zero_lt_succ _, by rw [bm_done_sound hrest]; rfl, by simp⟩
      · exact absurd htr.2 one_ne_zNegOneB
    · have hs : s = .c1ReadV e ∧ r = zNegOneB := by
        cases b <;> cases e <;>
          simp only [binMismatchEFA, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            fin3Case_zero, fin3Case_one, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at htr
        · exact htr
        · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
        · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
        · exact htr
      rcases hs with ⟨rfl, rfl⟩
      rcases ih hrest with ⟨t, ht, htm, hne⟩
      refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, hne⟩
      simp only [toAdd_mul, zNegOneB, toAdd_ofAdd] at htm; omega

private lemma bm_c1SkipU_sound {e : Bool} {u_rem v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c1SkipU e, encBits u_rem ++ 2 :: (encBits v ++ 2 :: rest), m)
      (.done, [], 1) k) :
    ∃ (t : ℕ) (ht : t < v.length), Multiplicative.toAdd m = (t : ℤ) ∧ v[t] ≠ e := by
  induction u_rem generalizing k with
  | nil =>
    rw [encBits_nil, List.nil_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, _⟩; exact bm_c1ReadV_sound hrest
    · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
      exact absurd htr.2 hr1
  | cons b us ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · have hs : s = .c1SkipU e := by
        cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact htr.1
      subst hs; exact ih hrest
    · cases b <;>
        simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
          Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact absurd htr.2 hr1

private lemma bm_c1ReadU_sound {c : Bool} {u v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c1ReadU c, encBits u ++ 2 :: (encBits v ++ 2 :: rest), m)
      (.done, [], 1) k) :
    ∃ (p u_rem : List Bool) (bu : Bool) (t : ℕ) (ht : t < v.length),
      u = p ++ bu :: u_rem ∧ Multiplicative.toAdd m + (p.length : ℤ) = (t : ℤ) ∧
      v[t] ≠ xor bu (c && p.all id) := by
  induction u generalizing c m k with
  | nil => exact (bm_no_hash_run (by simp [binMismatchEFA, fin3Case_two]) hr).elim
  | cons b us ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · have hs : s = .c1SkipU (xor b c) := by
        cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
        · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) (fun ⟨h, _⟩ ↦ h)
        · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) (fun ⟨h, _⟩ ↦ h)
      subst hs
      rcases bm_c1SkipU_sound hrest with ⟨t, ht, htm, hne⟩
      exact ⟨[], us, b, t, ht, rfl, by simpa using htm, by simpa using hne⟩
    · have hs : s = .c1ReadU (c && b) ∧ r = zOneB := by
        cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
        · exact htr.elim (fun h ↦ by simpa using h) (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
        · exact htr.elim (fun h ↦ by simpa using h) (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      rcases hs with ⟨rfl, rfl⟩
      rcases ih hrest with ⟨p, u_rem, bu, t, ht, rfl, htm, hne⟩
      refine ⟨b :: p, u_rem, bu, t, ht, rfl, ?_, by simpa [List.all_cons, Bool.and_assoc] using hne⟩
      simp only [toAdd_mul, zOneB, toAdd_ofAdd] at htm
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma bm_decToHash_sound {st : BinMismatchState}
    (hst : st = .c2ReadV ∨ st = .c3ReadV) {v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (st, encBits v ++ 2 :: rest, m) (.done, [], 1) k) :
    Multiplicative.toAdd m = (v.length : ℤ) := by
  induction v generalizing m k with
  | nil =>
    rw [encBits_nil, List.nil_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · have hs : s = .done := by
        rcases hst with rfl | rfl <;>
          simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr <;>
          exact htr.1
      subst hs; rw [bm_done_sound hrest]; rfl
    · rcases hst with rfl | rfl <;>
        simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr <;>
        exact absurd htr.2 hr1
  | cons b vs ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨_, htr, _⟩ | ⟨s, r, k', _, _, htr, hrest⟩
    · rcases hst with rfl | rfl <;> cases b <;>
        simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
          Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact absurd htr.2 one_ne_zNegOneB
    · have hs : s = st ∧ r = zNegOneB := by
        rcases hst with rfl | rfl <;> cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact htr
      rcases hs with ⟨rfl, rfl⟩
      have hih := ih hrest
      simp only [toAdd_mul, zNegOneB, toAdd_ofAdd] at hih
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma bm_c2_sound {u v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c2ReadU, encBits u ++ 2 :: (encBits v ++ 2 :: rest), m)
      (.done, [], 1) k) :
    (v.length : ℤ) < Multiplicative.toAdd m + (u.length : ℤ) := by
  have hskip : ∀ {us : List Bool} {m' : Multiplicative ℤ} {k' : ℕ},
      binMismatchEFA.Run (.c2SkipU, encBits us ++ 2 :: (encBits v ++ 2 :: rest), m')
        (.done, [], 1) k' → Multiplicative.toAdd m' = (v.length : ℤ) := by
    intro us; induction us with
    | nil =>
      intro m' k' h; rw [encBits_nil, List.nil_append] at h
      rcases h.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
      · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩; exact bm_decToHash_sound (Or.inl rfl) hrest
      · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
        exact absurd htr.2 hr1
    | cons b us' ih =>
      intro m' k' h; rw [encBits_cons, List.cons_append] at h
      rcases h.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
      · have hs : s = .c2SkipU := by
          cases b <;>
            simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
              Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact htr.1
        subst hs; exact ih hrest
      · cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact absurd htr.2 hr1
  induction u generalizing m k with
  | nil => exact (bm_no_hash_run (by simp [binMismatchEFA, fin3Case_two]) hr).elim
  | cons b us ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · have hs : s = .c2SkipU := by
        cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
        · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) (fun ⟨h, _⟩ ↦ h)
        · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) (fun ⟨h, _⟩ ↦ h)
      subst hs; have hvm := hskip hrest
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
    · have hs : s = .c2ReadU ∧ r = zOneB := by
        cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
        · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
        · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      rcases hs with ⟨rfl, rfl⟩
      have hih := ih hrest
      simp only [toAdd_mul, zOneB, toAdd_ofAdd] at hih
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma bm_c3_sound {u v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c3ReadU, encBits u ++ 2 :: (encBits v ++ 2 :: rest), m)
      (.done, [], 1) k) :
    u.all id = true ∧ Multiplicative.toAdd m + (u.length : ℤ) = (v.length : ℤ) := by
  induction u generalizing m k with
  | nil =>
    rw [encBits_nil, List.nil_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, _⟩; exact ⟨rfl, by simpa using bm_decToHash_sound (Or.inr rfl) hrest⟩
    · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
      exact absurd htr.2 hr1
  | cons b us ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨_, htr, _⟩ | ⟨s, r, k', _, _, htr, hrest⟩
    · cases b with
      | false => simp [binMismatchEFA, fin3Case_zero] at htr
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_one, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        exact absurd htr.2 one_ne_zOneB
    · cases b with
      | false => simp [binMismatchEFA, fin3Case_zero] at htr
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_one, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        rcases ih hrest with ⟨hall, hlen⟩
        refine ⟨by simpa using hall, ?_⟩
        simp only [toAdd_mul, zOneB, toAdd_ofAdd] at hlen
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma bm_c4_sound {sf : Bool} {u v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c4ReadU sf, encBits u ++ 2 :: (encBits v ++ 2 :: rest), m)
      (.done, [], 1) k) :
    (sf = true ∨ u.all id = false) ∧ Multiplicative.toAdd m + (u.length : ℤ) < (v.length : ℤ) := by
  have hc4V : ∀ {vs : List Bool} {m' : Multiplicative ℤ} {k' : ℕ},
      binMismatchEFA.Run (.c4ReadV, encBits vs ++ 2 :: rest, m') (.done, [], 1) k' →
      Multiplicative.toAdd m' < (vs.length : ℤ) := by
    intro vs; induction vs with
    | nil =>
      intro m' k' h; rw [encBits_nil, List.nil_append] at h
      rcases h.inv_cons with ⟨_, htr, _⟩ | ⟨_, _, _, _, _, htr, _⟩ <;>
        simp [binMismatchEFA, fin3Case_two] at htr
    | cons b vs' ih =>
      intro m' k' h; rw [encBits_cons, List.cons_append] at h
      rcases h.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k'', _, hr1, htr, hrest⟩
      · have hs : s = .done := by
          cases b <;>
            simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zNegOneB) (fun ⟨h, _⟩ ↦ h)
          · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zNegOneB) (fun ⟨h, _⟩ ↦ h)
        subst hs; rw [bm_done_sound hrest]; simp
      · have hs : s = .c4ReadV ∧ r = zNegOneB := by
          cases b <;>
            simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
          · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
        rcases hs with ⟨rfl, rfl⟩
        have hih := ih hrest
        simp only [toAdd_mul, zNegOneB, toAdd_ofAdd] at hih
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
  induction u generalizing sf m k with
  | nil =>
    rw [encBits_nil, List.nil_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · cases sf with
      | false => simp [binMismatchEFA, fin3Case_two] at htr
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_two, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩; exact ⟨Or.inl rfl, by simpa using hc4V hrest⟩
    · cases sf with
      | false => simp [binMismatchEFA, fin3Case_two] at htr
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_two, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        exact absurd htr.2 hr1
  | cons b us ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨_, htr, _⟩ | ⟨s, r, k', _, _, htr, hrest⟩
    · cases b <;>
        simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
          Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact absurd htr.2 one_ne_zOneB
    · cases b with
      | false =>
        simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero,
          Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        rcases ih hrest with ⟨_, hlt⟩
        refine ⟨Or.inr (by simp), ?_⟩
        simp only [toAdd_mul, zOneB, toAdd_ofAdd] at hlt
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_one, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        rcases ih hrest with ⟨hsf, hlt⟩
        refine ⟨hsf.elim Or.inl (fun h ↦ Or.inr (by simp [h])), ?_⟩
        simp only [toAdd_mul, zOneB, toAdd_ofAdd] at hlt
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma bm_c5_sound {u v : List Bool} {rest : List (Fin 3)}
    {m : Multiplicative ℤ} {k : ℕ}
    (hr : binMismatchEFA.Run (.c5ReadU, encBits u ++ 2 :: (encBits v ++ 2 :: rest), m)
      (.done, [], 1) k) :
    u.all id = true ∧
      ((∃ v_rem, 0 ≤ Multiplicative.toAdd m + (u.length : ℤ) ∧
        v.drop (Multiplicative.toAdd m + (u.length : ℤ)).toNat = false :: v_rem) ∨
       Multiplicative.toAdd m + (u.length : ℤ) + 1 < (v.length : ℤ)) := by
  have hc5V : ∀ {vs : List Bool} {m' : Multiplicative ℤ} {k' : ℕ},
      binMismatchEFA.Run (.c5ReadV, encBits vs ++ 2 :: rest, m') (.done, [], 1) k' →
      (∃ v_rem, 0 ≤ Multiplicative.toAdd m' ∧
        vs.drop (Multiplicative.toAdd m').toNat = false :: v_rem) ∨
      Multiplicative.toAdd m' + 1 < (vs.length : ℤ) := by
    intro vs; induction vs with
    | nil =>
      intro m' k' h; rw [encBits_nil, List.nil_append] at h
      rcases h.inv_cons with ⟨_, htr, _⟩ | ⟨_, _, _, _, _, htr, _⟩ <;>
        simp [binMismatchEFA, fin3Case_two] at htr
    | cons b vs' ih =>
      intro m' k' h; rw [encBits_cons, List.cons_append] at h
      rcases h.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k'', _, hr1, htr, hrest⟩
      · cases b with
        | false =>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩
          · exact absurd hbad one_ne_zNegOneB
          · rw [bm_done_sound hrest]; exact Or.inl ⟨vs', le_rfl, rfl⟩
        | true =>
          simp only [binMismatchEFA, ↓reduceIte, fin3Case_one, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩
          · exact absurd hbad one_ne_zNegOneB
          · cases vs' with
            | nil =>
              rw [encBits_nil, List.nil_append] at hrest
              rcases hrest.inv_cons with ⟨_, htr₂, _⟩ | ⟨_, _, _, _, _, htr₂, _⟩ <;>
                simp [binMismatchEFA, fin3Case_two] at htr₂
            | cons b₂ vs₂ =>
              rw [encBits_cons, List.cons_append] at hrest
              rcases hrest.inv_cons with ⟨s₂, htr₂, hrest₂⟩ | ⟨_, _, _, _, hr1₂, htr₂, _⟩
              · have hs₂ : s₂ = .done := by
                  cases b₂ <;>
                    simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero,
                      fin3Case_one, Finset.mem_singleton, Prod.mk.injEq] at htr₂ <;> exact htr₂.1
                subst hs₂; rw [bm_done_sound hrest₂]; right; simp
              · cases b₂ <;>
                  simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero,
                    fin3Case_one, Finset.mem_singleton, Prod.mk.injEq] at htr₂ <;>
                  exact absurd htr₂.2 hr1₂
      · have hs : s = .c5ReadV ∧ r = zNegOneB := by
          cases b <;>
            simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
          · exact htr.elim id (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
        rcases hs with ⟨rfl, rfl⟩
        rcases ih hrest with ⟨v_rem, hnn, hdrop⟩ | hlt
        · left
          simp only [toAdd_mul, zNegOneB, toAdd_ofAdd] at hnn hdrop
          refine ⟨v_rem, by omega, ?_⟩
          rw [show (Multiplicative.toAdd m').toNat = (Multiplicative.toAdd m' + -1).toNat + 1
            by omega]
          simpa using hdrop
        · right
          simp only [toAdd_mul, zNegOneB, toAdd_ofAdd] at hlt
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
  induction u generalizing m k with
  | nil =>
    rw [encBits_nil, List.nil_append] at hr
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, _⟩; exact ⟨rfl, by simpa using hc5V hrest⟩
    · simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
      exact absurd htr.2 hr1
  | cons b us ih =>
    rw [encBits_cons, List.cons_append] at hr
    rcases hr.inv_cons with ⟨_, htr, _⟩ | ⟨s, r, k', _, _, htr, hrest⟩
    · cases b with
      | false => simp [binMismatchEFA, fin3Case_zero] at htr
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_one, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        exact absurd htr.2 one_ne_zOneB
    · cases b with
      | false => simp [binMismatchEFA, fin3Case_zero] at htr
      | true =>
        simp only [binMismatchEFA, ↓reduceIte, fin3Case_one, Finset.mem_singleton,
          Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        rcases ih hrest with ⟨hall, hres⟩
        refine ⟨by simpa using hall, ?_⟩
        have hadd : Multiplicative.toAdd (m * zOneB) + (us.length : ℤ) =
            Multiplicative.toAdd m + ((true :: us).length : ℤ) := by simp [zOneB]; omega
        rwa [hadd] at hres

private lemma bm_single_no_acc (st : BinMismatchState) (u : List Bool) (m : Multiplicative ℤ)
    (k : ℕ)
    (hst : st = .c1ReadU true ∨ st = .c1ReadU false ∨ st = .c2ReadU ∨ st = .c3ReadU ∨
           st = .c4ReadU true ∨ st = .c4ReadU false ∨ st = .c5ReadU) :
    ¬ binMismatchEFA.Run (st, encBits u ++ [2], m) (.done, [], 1) k := by
  have hskip_no : ∀ (s : BinMismatchState) (us : List Bool) (m' : Multiplicative ℤ) (k' : ℕ),
      (s = .c1SkipU true ∨ s = .c1SkipU false ∨ s = .c2SkipU) →
      ¬ binMismatchEFA.Run (s, encBits us ++ [2], m') (.done, [], 1) k' := by
    intro s us; induction us with
    | nil =>
      intro m' k' hs h; rw [encBits_nil, List.nil_append] at h
      rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
      · rcases hs with rfl | rfl | rfl <;>
          (simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
           rcases htr with ⟨rfl, _⟩; exact absurd hrest.inv_nil.1 (by decide))
      · rcases hs with rfl | rfl | rfl <;>
          (simp only [binMismatchEFA, fin3Case_two, Finset.mem_singleton, Prod.mk.injEq] at htr
           exact absurd htr.2 hr1)
    | cons b us' ih =>
      intro m' k' hs h; rw [encBits_cons, List.cons_append] at h
      rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
      · have hs₁ : s₁ = s := by
          rcases hs with rfl | rfl | rfl <;> cases b <;>
            simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
              Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact htr.1
        subst hs₁; exact ih m' k' hs hrest
      · rcases hs with rfl | rfl | rfl <;> cases b <;>
          simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
            Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact absurd htr.2 hr1
  induction u generalizing st m k with
  | nil =>
    intro h; rw [encBits_nil, List.nil_append] at h
    rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
    · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [binMismatchEFA, fin3Case_two, ↓reduceIte, Bool.false_eq_true,
          Finset.notMem_empty, Finset.mem_singleton, Prod.mk.injEq] at htr
      · rcases htr with ⟨rfl, _⟩; exact absurd hrest.inv_nil.1 (by decide)
      · rcases htr with ⟨rfl, _⟩; exact absurd hrest.inv_nil.1 (by decide)
      · rcases htr with ⟨rfl, _⟩; exact absurd hrest.inv_nil.1 (by decide)
    · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [binMismatchEFA, fin3Case_two, ↓reduceIte, Bool.false_eq_true,
          Finset.notMem_empty, Finset.mem_singleton, Prod.mk.injEq] at htr <;>
        exact absurd htr.2 hr1
  | cons b us' ih =>
    intro h; rw [encBits_cons, List.cons_append] at h
    rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨s₁, r, k', _, hr1, htr, hrest⟩
    · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
        simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
          Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
      · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) fun ⟨hs₁, _⟩ ↦ by
          subst hs₁; exact hskip_no _ _ _ _ (Or.inl rfl) hrest
      · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) fun ⟨hs₁, _⟩ ↦ by
          subst hs₁; exact hskip_no _ _ _ _ (Or.inr (Or.inl rfl)) hrest
      · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) fun ⟨hs₁, _⟩ ↦ by
          subst hs₁; exact hskip_no _ _ _ _ (Or.inr (Or.inl rfl)) hrest
      · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) fun ⟨hs₁, _⟩ ↦ by
          subst hs₁; exact hskip_no _ _ _ _ (Or.inl rfl) hrest
      · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) fun ⟨hs₁, _⟩ ↦ by
          subst hs₁; exact hskip_no _ _ _ _ (Or.inr (Or.inr rfl)) hrest
      · exact htr.elim (fun ⟨_, hbad⟩ ↦ absurd hbad one_ne_zOneB) fun ⟨hs₁, _⟩ ↦ by
          subst hs₁; exact hskip_no _ _ _ _ (Or.inr (Or.inr rfl)) hrest
      · exact absurd htr.2 one_ne_zOneB
      · exact absurd htr.2 one_ne_zOneB
      · exact absurd htr.2 one_ne_zOneB
      · exact absurd htr.2 one_ne_zOneB
      · exact absurd htr.2 one_ne_zOneB
      · exact absurd htr.2 one_ne_zOneB
    · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;>
        simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero, fin3Case_one,
          Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
      · exact htr.elim (fun ⟨hs₁, _⟩ ↦ by subst hs₁; exact ih _ _ _ (Or.inr (Or.inl rfl)) hrest)
          (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      · exact htr.elim (fun ⟨hs₁, _⟩ ↦ by subst hs₁; exact ih _ _ _ (Or.inl rfl) hrest)
          (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      · exact htr.elim (fun ⟨hs₁, _⟩ ↦ by subst hs₁; exact ih _ _ _ (Or.inr (Or.inl rfl)) hrest)
          (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      · exact htr.elim (fun ⟨hs₁, _⟩ ↦ by subst hs₁; exact ih _ _ _ (Or.inr (Or.inl rfl)) hrest)
          (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      · exact htr.elim
          (fun ⟨hs₁, _⟩ ↦ by subst hs₁; exact ih _ _ _ (Or.inr (Or.inr (Or.inl rfl))) hrest)
          (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      · exact htr.elim
          (fun ⟨hs₁, _⟩ ↦ by subst hs₁; exact ih _ _ _ (Or.inr (Or.inr (Or.inl rfl))) hrest)
          (fun ⟨_, h1⟩ ↦ absurd h1 hr1)
      · rcases htr with ⟨rfl, _⟩
        exact ih _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hrest
      · rcases htr with ⟨rfl, _⟩
        exact ih _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hrest
      · rcases htr with ⟨rfl, _⟩
        exact ih _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hrest
      · rcases htr with ⟨rfl, _⟩
        exact ih _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hrest
      · rcases htr with ⟨rfl, _⟩
        exact ih _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hrest
      · rcases htr with ⟨rfl, _⟩
        exact ih _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hrest

private lemma binMismatchEFA_sound (blocks : List (List Bool))
    (hacc : binBlockWord blocks ∈ binMismatchEFA.language) :
    ∃ j : ℕ, ∃ h : j + 1 < blocks.length, binSucc (blocks[j]'(by omega)) ≠ blocks[j + 1] := by
  have hbranch : ∀ (st : BinMismatchState) (bs : List (List Bool)) (k : ℕ),
      (st = .c1ReadU true ∨ st = .c2ReadU ∨ st = .c3ReadU ∨ st = .c4ReadU false ∨ st = .c5ReadU) →
      binMismatchEFA.Run (st, (bs.map fun b ↦ encBits b ++ [2]).flatten, 1) (.done, [], 1) k →
      ∃ j : ℕ, ∃ h : j + 1 < bs.length, binSucc (bs[j]'(by omega)) ≠ bs[j + 1] := by
    intro st bs k hst hr
    cases bs with
    | nil => rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact absurd hr.inv_nil.1 (by decide)
    | cons u rest_bs =>
      cases rest_bs with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hr
        rcases hst with rfl | rfl | rfl | rfl | rfl
        · exact absurd hr (bm_single_no_acc _ u 1 k (Or.inl rfl))
        · exact absurd hr (bm_single_no_acc _ u 1 k (Or.inr (Or.inr (Or.inl rfl))))
        · exact absurd hr (bm_single_no_acc _ u 1 k (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd hr
            (bm_single_no_acc _ u 1 k (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact absurd hr
            (bm_single_no_acc _ u 1 k (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      | cons v tail_bs =>
        refine ⟨0, by simp, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        simp only [List.map_cons, List.flatten_cons, List.append_assoc,
          List.singleton_append] at hr
        rw [binSucc_ne_iff_cases]
        rcases hst with rfl | rfl | rfl | rfl | rfl
        · rcases bm_c1ReadU_sound hr with ⟨p, u_rem, bu, t, ht, rfl, htm, hne⟩
          simp only [toAdd_one, zero_add, Nat.cast_inj] at htm; subst htm
          exact Or.inl ⟨p, u_rem, v.drop (p.length + 1), bu, v[p.length], rfl, ht,
            List.drop_eq_getElem_cons ht, by simpa using hne⟩
        · have hlt := bm_c2_sound hr
          simp only [toAdd_one, zero_add, Nat.cast_lt] at hlt
          exact Or.inr (Or.inl hlt)
        · rcases bm_c3_sound hr with ⟨hall, hlen⟩
          simp only [toAdd_one, zero_add, Nat.cast_inj] at hlen
          exact Or.inr (Or.inr (Or.inl ⟨hall, hlen.symm⟩))
        · rcases bm_c4_sound hr with ⟨hsf, hlt⟩
          rcases hsf with hbad | hfalse
          · cases hbad
          · simp only [toAdd_one, zero_add, Nat.cast_lt] at hlt
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfalse, hlt⟩)))
        · rcases bm_c5_sound hr with ⟨hall, ⟨v_rem, _, hdrop⟩ | hlt⟩
          · simp only [toAdd_one, zero_add, Int.toNat_natCast] at hdrop
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hall, v_rem, hdrop⟩))))
          · simp only [toAdd_one, zero_add] at hlt
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hall, by omega⟩))))
  have hskip : ∀ (bs : List (List Bool)) (k : ℕ),
      binMismatchEFA.Run (.skip, (bs.map fun b ↦ encBits b ++ [2]).flatten, 1) (.done, [], 1) k →
      ∃ j : ℕ, ∃ h : j + 1 < bs.length, binSucc (bs[j]'(by omega)) ≠ bs[j + 1] := by
    intro bs; induction bs with
    | nil => intro k hr; exact absurd hr.inv_nil.1 (by decide)
    | cons u rest_bs ih =>
      intro k hr
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append] at hr
      have hconsume : ∀ (us : List Bool) {k' : ℕ},
          binMismatchEFA.Run
            (.skip, encBits us ++ 2 :: (rest_bs.map fun b ↦ encBits b ++ [2]).flatten, 1)
            (.done, [], 1) k' →
          ∃ s₁ k'',
            (s₁ = .skip ∨ s₁ = .c1ReadU true ∨ s₁ = .c2ReadU ∨ s₁ = .c3ReadU ∨
             s₁ = .c4ReadU false ∨ s₁ = .c5ReadU) ∧
            binMismatchEFA.Run (s₁, (rest_bs.map fun b ↦ encBits b ++ [2]).flatten, 1)
              (.done, [], 1) k'' := by
        intro us; induction us with
        | nil =>
          intro k' h; rw [encBits_nil, List.nil_append] at h
          rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
          · simp only [binMismatchEFA, fin3Case_two, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ⟨.skip, k', Or.inl rfl, hrest⟩
            · exact ⟨.c1ReadU true, k', Or.inr (Or.inl rfl), hrest⟩
            · exact ⟨.c2ReadU, k', Or.inr (Or.inr (Or.inl rfl)), hrest⟩
            · exact ⟨.c3ReadU, k', Or.inr (Or.inr (Or.inr (Or.inl rfl))), hrest⟩
            · exact ⟨.c4ReadU false, k', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hrest⟩
            · exact ⟨.c5ReadU, k', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hrest⟩
          · simp only [binMismatchEFA, fin3Case_two, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq] at htr
            rcases htr with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
              exact absurd h1 hr1
        | cons b us' ihu =>
          intro k' h; rw [encBits_cons, List.cons_append] at h
          rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
          · have hs : s₁ = .skip := by
              cases b <;>
                simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero,
                  fin3Case_one, Finset.mem_singleton, Prod.mk.injEq] at htr <;> exact htr.1
            subst hs; exact ihu hrest
          · cases b <;>
              simp only [binMismatchEFA, Bool.false_eq_true, ↓reduceIte, fin3Case_zero,
                fin3Case_one, Finset.mem_singleton, Prod.mk.injEq] at htr <;>
              exact absurd htr.2 hr1
      rcases hconsume u hr with ⟨s₁, k'', hs₁, hrest⟩
      rcases hs₁ with rfl | hst
      · rcases ih k'' hrest with ⟨j, hj, hne⟩; exact ⟨j + 1, Nat.succ_lt_succ hj, hne⟩
      · rcases hbranch s₁ rest_bs k'' hst hrest with ⟨j, hj, hne⟩
        exact ⟨j + 1, Nat.succ_lt_succ hj, hne⟩
  rw [binMismatchEFA.mem_language_iff] at hacc
  rcases hacc with ⟨f, hf, k, hr⟩
  have hf_eq : f = .done := hf
  subst hf_eq
  rw [binBlockWord_eq] at hr
  rcases hr.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨_, _, _, _, hr1, htr, _⟩
  · simp only [binMismatchEFA, fin3Case_two, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hskip blocks k hrest
    · exact hbranch _ blocks k (Or.inl rfl) hrest
    · exact hbranch _ blocks k (Or.inr (Or.inl rfl)) hrest
    · exact hbranch _ blocks k (Or.inr (Or.inr (Or.inl rfl))) hrest
    · exact hbranch _ blocks k (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hrest
    · exact hbranch _ blocks k (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hrest
  · simp only [binMismatchEFA, fin3Case_two, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at htr
    rcases htr with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      exact absurd h1 hr1

private lemma bm_dec_bits_loop (st : BinMismatchState)
    (hstep : ∀ b : Bool, (st, zNegOneB) ∈ binMismatchEFA.trans st (if b then 1 else 0))
    (xs : List Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)) :
    binMismatchEFA.Run (st, encBits xs ++ tail, m)
      (st, tail, m * Multiplicative.ofAdd (-(xs.length : ℤ))) xs.length := by
  induction xs generalizing m with
  | nil =>
    rw [encBits_nil, List.nil_append, List.length_nil, Nat.cast_zero, neg_zero]
    have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
    rw [h1, mul_one]; exact EFA.Run.refl _
  | cons b xs' ih =>
    rw [encBits_cons, List.cons_append]
    have hcomb := EFA.Run.nonreg (s := st) zNegOneB_ne_one (hstep b) (ih (m * zNegOneB))
    have hmul : m * zNegOneB * Multiplicative.ofAdd (-(xs'.length : ℤ)) =
        m * Multiplicative.ofAdd (-((b :: xs').length : ℤ)) := by
      apply Multiplicative.toAdd.injective; simp [zNegOneB]; omega
    rw [hmul, show xs'.length + 1 = (b :: xs').length from rfl] at hcomb
    exact hcomb

private lemma bm_allTrue_loop (st st' : BinMismatchState)
    (h1 : (st, zOneB) ∈ binMismatchEFA.trans st 1)
    (h2 : (st', 1) ∈ binMismatchEFA.trans st 2)
    (xs : List Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)) (hxs : xs.all id = true) :
    binMismatchEFA.Run (st, encBits xs ++ 2 :: tail, m)
      (st', tail, m * Multiplicative.ofAdd (xs.length : ℤ)) xs.length := by
  induction xs generalizing m with
  | nil =>
    rw [encBits_nil, List.nil_append, List.length_nil, Nat.cast_zero]
    have h0 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
    rw [h0, mul_one]; exact EFA.Run.reg (s := st') h2 (EFA.Run.refl _)
  | cons b xs' ih =>
    cases b with
    | false => simp at hxs
    | true =>
      simp only [List.all_cons, id_eq, Bool.true_and] at hxs
      rw [encBits_cons, List.cons_append]
      have hcomb := EFA.Run.nonreg (s := st) zOneB_ne_one h1 (ih (m * zOneB) hxs)
      have hmul : m * zOneB * Multiplicative.ofAdd (xs'.length : ℤ) =
          m * Multiplicative.ofAdd ((true :: xs').length : ℤ) := by
        apply Multiplicative.toAdd.injective; simp [zOneB]; omega
      rw [hmul, show xs'.length + 1 = (true :: xs').length from rfl] at hcomb
      exact hcomb

private lemma binMismatchEFA_complete_at (blocks : List (List Bool)) (j : ℕ)
    (hj : j + 1 < blocks.length) (hne : binSucc (blocks[j]'(by omega)) ≠ blocks[j + 1]) :
    ∃ k ≤ 2 * (blocks[j]'(by omega)).length,
      binMismatchEFA.Run (.start, binBlockWord blocks, 1) (.done, [], 1) k := by
  set u := blocks[j]'(by omega)
  set v := blocks[j + 1]
  have hpair : ∀ (rest : List (Fin 3)),
      ∃ (st₀ : BinMismatchState) (k : ℕ),
        (st₀ = .c1ReadU true ∨ st₀ = .c2ReadU ∨ st₀ = .c3ReadU ∨
         st₀ = .c4ReadU false ∨ st₀ = .c5ReadU) ∧
        k ≤ 2 * u.length ∧
        binMismatchEFA.Run (st₀, encBits u ++ 2 :: (encBits v ++ 2 :: rest), 1)
          (.done, [], 1) k := by
    intro rest
    rw [binSucc_ne_iff_cases] at hne
    rcases hne with
      ⟨p, u_rem, v_rem, bu, bv, hu, hplen, hdrop, hbit_ne⟩ | hlt | ⟨hall, hlen⟩ | ⟨hfalse, hgt⟩ |
        ⟨hall, v_rem, hdrop⟩ | ⟨hall, hgt⟩
    · refine ⟨.c1ReadU true, 2 * p.length, Or.inl rfl,
        by rw [hu, List.length_append, List.length_cons]; omega, ?_⟩
      have hreadU : ∀ (xs : List Bool) (c : Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)),
          binMismatchEFA.Run (.c1ReadU c, encBits xs ++ tail, m)
            (.c1ReadU (c && xs.all id), tail, m * Multiplicative.ofAdd (xs.length : ℤ))
            xs.length := by
        intro xs; induction xs with
        | nil =>
          intro c m tail
          rw [encBits_nil, List.nil_append, List.length_nil, Nat.cast_zero]
          have h0 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
          rw [h0, mul_one]; simpa using EFA.Run.refl (A := binMismatchEFA) (.c1ReadU c, tail, m)
        | cons b xs' ih =>
          intro c m tail; rw [encBits_cons, List.cons_append]
          have hstep : (BinMismatchState.c1ReadU (c && b), zOneB) ∈
              binMismatchEFA.trans (.c1ReadU c) (if b then 1 else 0) := by
            cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
          have hcomb := EFA.Run.nonreg (s := BinMismatchState.c1ReadU (c && b)) zOneB_ne_one hstep
            (ih (c && b) (m * zOneB) tail)
          have hmul : m * zOneB * Multiplicative.ofAdd (xs'.length : ℤ) =
              m * Multiplicative.ofAdd ((b :: xs').length : ℤ) := by
            apply Multiplicative.toAdd.injective; simp [zOneB]; omega
          rw [hmul, Bool.and_assoc, show xs'.length + 1 = (b :: xs').length from rfl] at hcomb
          simpa [List.all_cons] using hcomb
      have hskipU : ∀ (e : Bool) (xs : List Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)),
          binMismatchEFA.Run (.c1SkipU e, encBits xs ++ 2 :: tail, m) (.c1ReadV e, tail, m) 0 := by
        intro e xs m tail; induction xs with
        | nil =>
          rw [encBits_nil, List.nil_append]
          exact EFA.Run.reg (s := .c1ReadV e) (by simp [binMismatchEFA, fin3Case_two])
            (EFA.Run.refl _)
        | cons b xs' ih =>
          rw [encBits_cons, List.cons_append]
          refine EFA.Run.reg (s := .c1SkipU e) ?_ ih
          cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
      generalize he : xor bu (p.all id) = e at hbit_ne
      have hv_eq : v = v.take p.length ++ bv :: v_rem := by rw [← hdrop, List.take_append_drop]
      have hvp_len : (v.take p.length).length = p.length := List.length_take_of_le (le_of_lt hplen)
      have r1 := hreadU p true 1 (encBits (bu :: u_rem) ++ 2 :: (encBits v ++ 2 :: rest))
      have htr_bu : (BinMismatchState.c1SkipU e, (1 : Multiplicative ℤ)) ∈
          binMismatchEFA.trans (.c1ReadU (true && p.all id)) (if bu then 1 else 0) := by
        subst he; cases bu <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
      have r2 : binMismatchEFA.Run (.c1ReadU (true && p.all id),
          encBits (bu :: u_rem) ++ 2 :: (encBits v ++ 2 :: rest),
          1 * Multiplicative.ofAdd (p.length : ℤ))
          (.c1ReadV e, encBits v ++ 2 :: rest, 1 * Multiplicative.ofAdd (p.length : ℤ)) 0 := by
        rw [encBits_cons, List.cons_append]
        exact EFA.Run.reg (s := .c1SkipU e) htr_bu
          (hskipU e u_rem (1 * Multiplicative.ofAdd (p.length : ℤ)) (encBits v ++ 2 :: rest))
      have r3 := bm_dec_bits_loop (.c1ReadV e)
        (fun b ↦ by cases b <;> cases e <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one])
        (v.take p.length) (1 * Multiplicative.ofAdd (p.length : ℤ))
        (encBits (bv :: v_rem) ++ 2 :: rest)
      have hcancel : (1 : Multiplicative ℤ) * Multiplicative.ofAdd (p.length : ℤ) *
          Multiplicative.ofAdd (-((v.take p.length).length : ℤ)) = 1 := by
        rw [hvp_len]; apply Multiplicative.toAdd.injective; simp
      rw [hcancel] at r3
      have htr_bv : (BinMismatchState.done, (1 : Multiplicative ℤ)) ∈
          binMismatchEFA.trans (.c1ReadV e) (if bv then 1 else 0) := by
        cases bv <;> cases e <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one] at hbit_ne ⊢
      have r4 : binMismatchEFA.Run (.c1ReadV e, encBits (bv :: v_rem) ++ 2 :: rest, 1)
          (.done, [], 1) 0 := by
        rw [encBits_cons, List.cons_append]
        exact EFA.Run.reg (s := .done) htr_bv (bm_done_run (encBits v_rem ++ 2 :: rest))
      have hfull := r1.trans (r2.trans (by
        rw [hv_eq, encBits_append, List.append_assoc]; exact r3.trans r4))
      rw [hu, encBits_append, List.append_assoc]
      rw [hvp_len, Nat.add_zero, Nat.zero_add, ← two_mul] at hfull; exact hfull
    · refine ⟨.c2ReadU, 2 * v.length, Or.inr (Or.inl rfl), by omega, ?_⟩
      have hu_eq : u = u.take v.length ++ u[v.length] :: u.drop (v.length + 1) := by
        rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      have hup_len : (u.take v.length).length = v.length := List.length_take_of_le (le_of_lt hlt)
      have hreadU : ∀ (xs : List Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)),
          binMismatchEFA.Run (.c2ReadU, encBits xs ++ tail, m)
            (.c2ReadU, tail, m * Multiplicative.ofAdd (xs.length : ℤ)) xs.length := by
        intro xs; induction xs with
        | nil =>
          intro m tail
          rw [encBits_nil, List.nil_append, List.length_nil, Nat.cast_zero]
          have h0 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
          rw [h0, mul_one]; exact EFA.Run.refl _
        | cons b xs' ih =>
          intro m tail; rw [encBits_cons, List.cons_append]
          have hstep : (BinMismatchState.c2ReadU, zOneB) ∈
              binMismatchEFA.trans .c2ReadU (if b then 1 else 0) := by
            cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
          have hcomb := EFA.Run.nonreg (s := BinMismatchState.c2ReadU) zOneB_ne_one hstep
            (ih (m * zOneB) tail)
          have hmul : m * zOneB * Multiplicative.ofAdd (xs'.length : ℤ) =
              m * Multiplicative.ofAdd ((b :: xs').length : ℤ) := by
            apply Multiplicative.toAdd.injective; simp [zOneB]; omega
          rw [hmul, show xs'.length + 1 = (b :: xs').length from rfl] at hcomb; exact hcomb
      have hskipU : ∀ (xs : List Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)),
          binMismatchEFA.Run (.c2SkipU, encBits xs ++ 2 :: tail, m) (.c2ReadV, tail, m) 0 := by
        intro xs m tail; induction xs with
        | nil =>
          rw [encBits_nil, List.nil_append]
          exact EFA.Run.reg (s := .c2ReadV) (by simp [binMismatchEFA, fin3Case_two])
            (EFA.Run.refl _)
        | cons b xs' ih =>
          rw [encBits_cons, List.cons_append]
          refine EFA.Run.reg (s := .c2SkipU) ?_ ih
          cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
      have r1 := hreadU (u.take v.length) 1
        (encBits (u[v.length] :: u.drop (v.length + 1)) ++ 2 :: (encBits v ++ 2 :: rest))
      have htr_ex : (BinMismatchState.c2SkipU, (1 : Multiplicative ℤ)) ∈
          binMismatchEFA.trans .c2ReadU (if u[v.length] then 1 else 0) := by
        cases u[v.length] <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
      have r2 : binMismatchEFA.Run (.c2ReadU,
          encBits (u[v.length] :: u.drop (v.length + 1)) ++ 2 :: (encBits v ++ 2 :: rest),
          1 * Multiplicative.ofAdd ((u.take v.length).length : ℤ))
          (.c2ReadV, encBits v ++ 2 :: rest,
           1 * Multiplicative.ofAdd ((u.take v.length).length : ℤ)) 0 := by
        rw [encBits_cons, List.cons_append]
        exact EFA.Run.reg (s := .c2SkipU) htr_ex
          (hskipU (u.drop (v.length + 1)) (1 * Multiplicative.ofAdd ((u.take v.length).length : ℤ))
            (encBits v ++ 2 :: rest))
      have r3 := bm_dec_bits_loop .c2ReadV
        (fun b ↦ by cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one])
        v (1 * Multiplicative.ofAdd ((u.take v.length).length : ℤ)) (2 :: rest)
      have hcancel : (1 : Multiplicative ℤ) * Multiplicative.ofAdd ((u.take v.length).length : ℤ) *
          Multiplicative.ofAdd (-(v.length : ℤ)) = 1 := by
        rw [hup_len]; apply Multiplicative.toAdd.injective; simp
      rw [hcancel] at r3
      have r4 : binMismatchEFA.Run (.c2ReadV, 2 :: rest, 1) (.done, [], 1) 0 :=
        EFA.Run.reg (s := .done) (by simp [binMismatchEFA, fin3Case_two]) (bm_done_run rest)
      have hfull := r1.trans (r2.trans (r3.trans r4))
      rw [hu_eq, encBits_append, List.append_assoc]
      simpa [hup_len, two_mul] using hfull
    · refine ⟨.c3ReadU, 2 * u.length, Or.inr (Or.inr (Or.inl rfl)), le_rfl, ?_⟩
      have r1 := bm_allTrue_loop .c3ReadU .c3ReadV
        (by simp [binMismatchEFA, fin3Case_one]) (by simp [binMismatchEFA, fin3Case_two])
        u 1 (encBits v ++ 2 :: rest) hall
      have r2 := bm_dec_bits_loop .c3ReadV
        (fun b ↦ by cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one])
        v (1 * Multiplicative.ofAdd (u.length : ℤ)) (2 :: rest)
      have hcancel : (1 : Multiplicative ℤ) * Multiplicative.ofAdd (u.length : ℤ) *
          Multiplicative.ofAdd (-(v.length : ℤ)) = 1 := by
        rw [hlen]; apply Multiplicative.toAdd.injective; simp
      rw [hcancel] at r2
      have r3 : binMismatchEFA.Run (.c3ReadV, 2 :: rest, 1) (.done, [], 1) 0 :=
        EFA.Run.reg (s := .done) (by simp [binMismatchEFA, fin3Case_two]) (bm_done_run rest)
      have hfull := r1.trans (r2.trans r3)
      rw [hlen, Nat.add_zero, ← two_mul] at hfull; exact hfull
    · refine ⟨.c4ReadU false, 2 * u.length, Or.inr (Or.inr (Or.inr (Or.inl rfl))), le_rfl, ?_⟩
      have hreadU : ∀ (xs : List Bool) (sf : Bool) (m : Multiplicative ℤ) (tail : List (Fin 3)),
          (sf = true ∨ xs.all id = false) →
          binMismatchEFA.Run (.c4ReadU sf, encBits xs ++ 2 :: tail, m)
            (.c4ReadV, tail, m * Multiplicative.ofAdd (xs.length : ℤ)) xs.length := by
        intro xs; induction xs with
        | nil =>
          intro sf m tail hsf
          rcases hsf with rfl | hbad
          · rw [encBits_nil, List.nil_append, List.length_nil, Nat.cast_zero]
            have h0 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
            rw [h0, mul_one]
            exact EFA.Run.reg (s := .c4ReadV) (by simp [binMismatchEFA, fin3Case_two])
              (EFA.Run.refl _)
          · simp at hbad
        | cons b xs' ih =>
          intro sf m tail hsf; rw [encBits_cons, List.cons_append]
          cases b with
          | false =>
            have htr : (BinMismatchState.c4ReadU true, zOneB) ∈
                binMismatchEFA.trans (.c4ReadU sf) (if false then 1 else 0) := by
              simp [binMismatchEFA, fin3Case_zero]
            have hcomb := EFA.Run.nonreg (s := BinMismatchState.c4ReadU true) zOneB_ne_one htr
              (ih true (m * zOneB) tail (Or.inl rfl))
            have hmul : m * zOneB * Multiplicative.ofAdd (xs'.length : ℤ) =
                m * Multiplicative.ofAdd ((false :: xs').length : ℤ) := by
              apply Multiplicative.toAdd.injective; simp [zOneB]; omega
            rw [hmul, show xs'.length + 1 = (false :: xs').length from rfl] at hcomb; exact hcomb
          | true =>
            have hsf' : sf = true ∨ xs'.all id = false :=
              hsf.elim Or.inl (fun h ↦ Or.inr (by simpa using h))
            have htr : (BinMismatchState.c4ReadU sf, zOneB) ∈
                binMismatchEFA.trans (.c4ReadU sf) (if true then 1 else 0) := by
              simp [binMismatchEFA, fin3Case_one]
            have hcomb := EFA.Run.nonreg (s := BinMismatchState.c4ReadU sf) zOneB_ne_one htr
              (ih sf (m * zOneB) tail hsf')
            have hmul : m * zOneB * Multiplicative.ofAdd (xs'.length : ℤ) =
                m * Multiplicative.ofAdd ((true :: xs').length : ℤ) := by
              apply Multiplicative.toAdd.injective; simp [zOneB]; omega
            rw [hmul, show xs'.length + 1 = (true :: xs').length from rfl] at hcomb; exact hcomb
      have hv_eq : v = v.take u.length ++ v[u.length] :: v.drop (u.length + 1) := by
        rw [← List.drop_eq_getElem_cons hgt, List.take_append_drop]
      have hvp_len : (v.take u.length).length = u.length := List.length_take_of_le (le_of_lt hgt)
      have r1 := hreadU u false 1 (encBits v ++ 2 :: rest) (Or.inr hfalse)
      have r2 := bm_dec_bits_loop .c4ReadV
        (fun b ↦ by cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one])
        (v.take u.length) (1 * Multiplicative.ofAdd (u.length : ℤ))
        (encBits (v[u.length] :: v.drop (u.length + 1)) ++ 2 :: rest)
      have hcancel : (1 : Multiplicative ℤ) * Multiplicative.ofAdd (u.length : ℤ) *
          Multiplicative.ofAdd (-((v.take u.length).length : ℤ)) = 1 := by
        rw [hvp_len]; apply Multiplicative.toAdd.injective; simp
      rw [hcancel] at r2
      have htr_ex : (BinMismatchState.done, (1 : Multiplicative ℤ)) ∈
          binMismatchEFA.trans .c4ReadV (if v[u.length] then 1 else 0) := by
        cases v[u.length] <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
      have r3 : binMismatchEFA.Run (.c4ReadV,
          encBits (v[u.length] :: v.drop (u.length + 1)) ++ 2 :: rest, 1) (.done, [], 1) 0 := by
        rw [encBits_cons, List.cons_append]
        exact EFA.Run.reg (s := .done) htr_ex
          (bm_done_run (encBits (v.drop (u.length + 1)) ++ 2 :: rest))
      have hfull := r1.trans (by
        rw [hv_eq, encBits_append, List.append_assoc]; exact r2.trans r3)
      rw [hvp_len, Nat.add_zero, ← two_mul] at hfull; exact hfull
    · refine ⟨.c5ReadU, 2 * u.length, Or.inr (Or.inr (Or.inr (Or.inr rfl))), le_rfl, ?_⟩
      have hlt_v : u.length < v.length := by
        have := congrArg List.length hdrop; simp at this; omega
      have hv_eq : v = v.take u.length ++ false :: v_rem := by rw [← hdrop, List.take_append_drop]
      have hvp_len : (v.take u.length).length = u.length := List.length_take_of_le (le_of_lt hlt_v)
      have r1 := bm_allTrue_loop .c5ReadU .c5ReadV
        (by simp [binMismatchEFA, fin3Case_one]) (by simp [binMismatchEFA, fin3Case_two])
        u 1 (encBits v ++ 2 :: rest) hall
      have r2 := bm_dec_bits_loop .c5ReadV
        (fun b ↦ by cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one])
        (v.take u.length) (1 * Multiplicative.ofAdd (u.length : ℤ))
        (encBits (false :: v_rem) ++ 2 :: rest)
      have hcancel : (1 : Multiplicative ℤ) * Multiplicative.ofAdd (u.length : ℤ) *
          Multiplicative.ofAdd (-((v.take u.length).length : ℤ)) = 1 := by
        rw [hvp_len]; apply Multiplicative.toAdd.injective; simp
      rw [hcancel] at r2
      have r3 : binMismatchEFA.Run (.c5ReadV, encBits (false :: v_rem) ++ 2 :: rest, 1)
          (.done, [], 1) 0 := by
        rw [encBits_cons, List.cons_append]
        exact EFA.Run.reg (s := .done) (by simp [binMismatchEFA, fin3Case_zero])
          (bm_done_run (encBits v_rem ++ 2 :: rest))
      have hfull := r1.trans (by
        rw [hv_eq, encBits_append, List.append_assoc]; exact r2.trans r3)
      rw [hvp_len, Nat.add_zero, ← two_mul] at hfull; exact hfull
    · refine ⟨.c5ReadU, 2 * u.length, Or.inr (Or.inr (Or.inr (Or.inr rfl))), le_rfl, ?_⟩
      let b₁ := v[u.length]'(by omega)
      let b₂ := v[u.length + 1]'hgt
      let v_tail := v.drop (u.length + 2)
      have hv_eq : v = v.take u.length ++ b₁ :: b₂ :: v_tail := by
        have h1 := List.take_append_drop u.length v
        have h2 : v.drop u.length = b₁ :: v.drop (u.length + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have h3 : v.drop (u.length + 1) = b₂ :: v_tail := List.drop_eq_getElem_cons hgt
        rw [h2, h3] at h1; exact h1.symm
      have hvp_len : (v.take u.length).length = u.length := List.length_take_of_le (by omega)
      have r1 := bm_allTrue_loop .c5ReadU .c5ReadV
        (by simp [binMismatchEFA, fin3Case_one]) (by simp [binMismatchEFA, fin3Case_two])
        u 1 (encBits v ++ 2 :: rest) hall
      have r2 := bm_dec_bits_loop .c5ReadV
        (fun b ↦ by cases b <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one])
        (v.take u.length) (1 * Multiplicative.ofAdd (u.length : ℤ))
        (encBits (b₁ :: b₂ :: v_tail) ++ 2 :: rest)
      have hcancel : (1 : Multiplicative ℤ) * Multiplicative.ofAdd (u.length : ℤ) *
          Multiplicative.ofAdd (-((v.take u.length).length : ℤ)) = 1 := by
        rw [hvp_len]; apply Multiplicative.toAdd.injective; simp
      rw [hcancel] at r2
      have r3 : binMismatchEFA.Run (.c5ReadV, encBits (b₁ :: b₂ :: v_tail) ++ 2 :: rest, 1)
          (.done, [], 1) 0 := by
        rw [encBits_cons, encBits_cons, List.cons_append, List.cons_append]
        cases hb1 : b₁ with
        | false =>
          exact EFA.Run.reg (s := .done) (by simp [binMismatchEFA, fin3Case_zero])
            (bm_done_run ((if b₂ then 1 else 0) :: (encBits v_tail ++ 2 :: rest)))
        | true =>
          have htr2 : (BinMismatchState.done, (1 : Multiplicative ℤ)) ∈
              binMismatchEFA.trans .c5AfterTrue (if b₂ then 1 else 0) := by
            cases b₂ <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
          exact EFA.Run.reg (s := .c5AfterTrue) (by simp [binMismatchEFA, fin3Case_one])
            (EFA.Run.reg (s := .done) htr2 (bm_done_run (encBits v_tail ++ 2 :: rest)))
      have hfull := r1.trans (by
        rw [hv_eq, encBits_append, List.append_assoc]; exact r2.trans r3)
      rw [hvp_len, Nat.add_zero, ← two_mul] at hfull; exact hfull
  let pre := blocks.take j
  let suf := blocks.drop (j + 2)
  have hblocks_eq : blocks = pre ++ u :: v :: suf := by
    have h1 := List.take_append_drop j blocks
    have h2 : blocks.drop j = u :: blocks.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : blocks.drop (j + 1) = v :: suf := List.drop_eq_getElem_cons hj
    rw [h2, h3] at h1; exact h1.symm
  let rest := (suf.map fun b ↦ encBits b ++ [2]).flatten
  rcases hpair rest with ⟨st₀, k, hst₀, hk, hrun_pair⟩
  have hword_eq : binBlockWord blocks =
      2 :: ((pre.map fun b ↦ encBits b ++ [2]).flatten ++
        (encBits u ++ 2 :: (encBits v ++ 2 :: rest))) := by
    conv_lhs => rw [hblocks_eq, binBlockWord_eq]
    simp [rest, List.flatten_append, List.append_assoc]
  have hskip_run : ∀ (bs : List (List Bool)) (tail : List (Fin 3)),
      binMismatchEFA.Run (.skip, (bs.map fun b ↦ encBits b ++ [2]).flatten ++ tail, 1)
        (.skip, tail, 1) 0 := by
    intro bs tail; induction bs with
    | nil => exact EFA.Run.refl _
    | cons b bs' ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append]
      have hbits : ∀ xs, binMismatchEFA.Run
          (.skip, encBits xs ++ 2 :: ((bs'.map fun b ↦ encBits b ++ [2]).flatten ++ tail), 1)
          (.skip, (bs'.map fun b ↦ encBits b ++ [2]).flatten ++ tail, 1) 0 := by
        intro xs; induction xs with
        | nil =>
          rw [encBits_nil, List.nil_append]
          exact EFA.Run.reg (s := .skip) (by simp [binMismatchEFA, fin3Case_two]) (EFA.Run.refl _)
        | cons bit xs' ihx =>
          rw [encBits_cons, List.cons_append]
          refine EFA.Run.reg (s := .skip) ?_ ihx
          cases bit <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
      exact (hbits b).trans ih
  have htr_start : (st₀, (1 : Multiplicative ℤ)) ∈ binMismatchEFA.trans .start 2 := by
    rcases hst₀ with rfl | rfl | rfl | rfl | rfl <;> simp [binMismatchEFA, fin3Case_two]
  have htr_skip : (st₀, (1 : Multiplicative ℤ)) ∈ binMismatchEFA.trans .skip 2 := by
    rcases hst₀ with rfl | rfl | rfl | rfl | rfl <;> simp [binMismatchEFA, fin3Case_two]
  refine ⟨k, hk, ?_⟩
  rw [hword_eq]
  cases hpre : pre with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    exact EFA.Run.reg (s := st₀) htr_start hrun_pair
  | cons b₀ pre' =>
    have hne : pre ≠ [] := by rw [hpre]; exact List.cons_ne_nil _ _
    have hpre_eq : pre = pre.dropLast ++ [pre.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    let init := pre.dropLast
    let last := pre.getLast hne
    rw [← hpre, hpre_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      List.singleton_append]
    have r_start : binMismatchEFA.Run (.start,
        2 :: ((init.map fun b ↦ encBits b ++ [2]).flatten ++
          (encBits last ++ 2 :: (encBits u ++ 2 :: (encBits v ++ 2 :: rest)))), 1)
        (.skip, (init.map fun b ↦ encBits b ++ [2]).flatten ++
          (encBits last ++ 2 :: (encBits u ++ 2 :: (encBits v ++ 2 :: rest))), 1) 0 :=
      EFA.Run.reg (s := .skip) (by simp [binMismatchEFA, fin3Case_two]) (EFA.Run.refl _)
    have r_init := hskip_run init
      (encBits last ++ 2 :: (encBits u ++ 2 :: (encBits v ++ 2 :: rest)))
    have r_last : binMismatchEFA.Run (.skip,
        encBits last ++ 2 :: (encBits u ++ 2 :: (encBits v ++ 2 :: rest)), 1)
        (st₀, encBits u ++ 2 :: (encBits v ++ 2 :: rest), 1) 0 := by
      induction last with
      | nil =>
        rw [encBits_nil, List.nil_append]
        exact EFA.Run.reg (s := st₀) htr_skip (EFA.Run.refl _)
      | cons bit ls ihl =>
        rw [encBits_cons, List.cons_append]
        refine EFA.Run.reg (s := .skip) ?_ ihl
        cases bit <;> simp [binMismatchEFA, fin3Case_zero, fin3Case_one]
    have htot := ((r_start.trans r_init).trans r_last).trans hrun_pair
    simp only [Nat.zero_add] at htot
    exact htot

/-- EFA over `Multiplicative ℤ` accepting `langBinCount` with `gmc ∈ O(log n)`. -/
noncomputable def binCountEFA :
    EFA (Option (Fin 6 ⊕ BinMismatchState)) (Fin 3) (Multiplicative ℤ) :=
  efaUnion (efaOfDFA formatFailDFA6) binMismatchEFA

/-- `binCountEFA` accepts exactly `langBinCount`. -/
theorem binCountEFA_language : binCountEFA.language = langBinCount := by
  ext w
  rw [binCountEFA, mem_efaUnion_language_iff, efaOfDFA_language, formatFailDFA6_accepts,
    mem_langBinCount_iff]
  change (¬ IsValidBlockFormat w ∨ w ∈ binMismatchEFA.language) ↔ ∀ m ≥ 1, w ≠ goodBinWord m
  constructor
  · rintro (hfmt | hmis) m hm rfl
    · apply hfmt
      rw [isValidBlockFormat_iff, goodBinWord_eq]
      refine ⟨(List.range' 1 m).map binRev, by simp; omega, ?_, rfl⟩
      cases m with
      | zero => omega
      | succ m' => simp [List.range'_succ, binRev_one]
    · rw [goodBinWord_eq] at hmis
      rcases binMismatchEFA_sound ((List.range' 1 m).map binRev) hmis with ⟨j, hj, hne⟩
      simp only [List.length_map, List.length_range'] at hj
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul] at hne
      have hsucc := binRev_succ (1 + j)
      have hidx : 1 + (j + 1) = 1 + j + 1 := by omega
      rw [hidx, hsucc] at hne; exact hne rfl
  · intro hw
    by_cases hfmt : IsValidBlockFormat w
    · right
      rw [isValidBlockFormat_iff] at hfmt
      rcases hfmt with ⟨blocks, hlen, h0, rfl⟩
      have hex : ∃ j : ℕ, ∃ h : j + 1 < blocks.length,
          binSucc (blocks[j]'(by omega)) ≠ blocks[j + 1] := by
        by_contra hall; push Not at hall
        have hblocks_eq : blocks = (List.range' 1 blocks.length).map binRev := by
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          induction i with
          | zero =>
            simp only [List.getElem_map, List.getElem_range']
            have hget0 : blocks[0]? = some (blocks[0]'hi₁) := List.getElem?_eq_getElem hi₁
            rw [hget0, Option.some.injEq] at h0; rw [h0, binRev_one]
          | succ i' ih =>
            have hstep := (hall i' hi₁).symm
            rw [hstep, ih (by omega) (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
            rw [← binRev_succ, Nat.add_assoc]
        exact hw blocks.length hlen (by rw [goodBinWord_eq, ← hblocks_eq])
      rcases hex with ⟨j, hj, hne⟩
      rcases binMismatchEFA_complete_at blocks j hj hne with ⟨k, _, hr⟩
      exact (binMismatchEFA.mem_language_iff _).mpr ⟨.done, rfl, k, hr⟩
    · exact Or.inl hfmt

/-- `binCountEFA` has group memory complexity in `O(log n)`. -/
theorem binCountEFA_gmc_bigO_log : IsBigO binCountEFA.gmc (Nat.log 2) := by
  rw [isBigO_iff]
  refine ⟨4, by decide, 2, by decide, fun n hn ↦ ?_⟩
  rw [binCountEFA.gmc_le_iff]
  intro w hw
  by_cases hfmt : IsValidBlockFormat w
  · by_cases hmem : w ∈ langBinCount
    · rw [isValidBlockFormat_iff] at hfmt
      rcases hfmt with ⟨blocks, hlen, h0, rfl⟩
      have hex : ∃ j : ℕ, ∃ h : j + 1 < blocks.length,
          binSucc (blocks[j]'(by omega)) ≠ blocks[j + 1] := by
        by_contra hall; push Not at hall
        have hblocks_eq : blocks = (List.range' 1 blocks.length).map binRev := by
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          induction i with
          | zero =>
            simp only [List.getElem_map, List.getElem_range']
            have hget0 : blocks[0]? = some (blocks[0]'hi₁) := List.getElem?_eq_getElem hi₁
            rw [hget0, Option.some.injEq] at h0; rw [h0, binRev_one]
          | succ i' ih =>
            have hstep := (hall i' hi₁).symm
            rw [hstep, ih (by omega) (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
            rw [← binRev_succ, Nat.add_assoc]
        exact (mem_langBinCount_iff _).mp hmem blocks.length hlen
          (by rw [goodBinWord_eq, ← hblocks_eq])
      classical
      let j₀ := Nat.find hex
      rcases Nat.find_spec hex with ⟨hj₀_lt, hj₀_ne⟩
      have hj₀_min : ∀ i < j₀, ∀ hi : i + 1 < blocks.length,
          binSucc (blocks[i]'(by omega)) = blocks[i + 1] := by
        intro i hi hilt; by_contra hne; exact Nat.find_min hex hi ⟨hilt, hne⟩
      have hblock_j₀ : blocks[j₀]'(by omega) = binRev (j₀ + 1) := by
        have hrec : ∀ i ≤ j₀, ∀ hi : i < blocks.length, blocks[i]'hi = binRev (i + 1) := by
          intro i; induction i with
          | zero =>
            intro _ hi
            have hget0 : blocks[0]? = some (blocks[0]'hi) := List.getElem?_eq_getElem hi
            rw [hget0, Option.some.injEq] at h0; rw [h0, binRev_one]
          | succ i' ih =>
            intro hle hi
            have hstep := (hj₀_min i' (by omega) hi).symm
            rw [hstep, ih (by omega) (by omega), ← binRev_succ]
        exact hrec j₀ le_rfl (by omega)
      have hlen_ge : j₀ + 1 ≤ (binBlockWord blocks).length := by
        have hflat : ∀ bs : List (List Bool),
            bs.length ≤ (bs.map fun b ↦ encBits b ++ [2]).flatten.length := by
          intro bs; induction bs with
          | nil => simp
          | cons b bs' ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
              List.length_cons]; omega
        have := hflat blocks
        rw [binBlockWord_eq, List.length_cons]; omega
      have hu_len : (blocks[j₀]'(by omega)).length ≤ Nat.log 2 n + 1 := by
        rw [hblock_j₀, binRev_length (j₀ + 1) (by omega)]
        have hmono : Nat.log 2 (j₀ + 1) ≤ Nat.log 2 n := Nat.log_mono_right (hw ▸ hlen_ge)
        omega
      rcases binMismatchEFA_complete_at blocks j₀ hj₀_lt hj₀_ne with ⟨k, hk, hr⟩
      have hmem_mis : binBlockWord blocks ∈ binMismatchEFA.language :=
        (binMismatchEFA.mem_language_iff _).mpr ⟨.done, rfl, k, hr⟩
      have hle_union := efaUnion_gmcWord_le_right (efaOfDFA formatFailDFA6) binMismatchEFA hmem_mis
      have hle_k := binMismatchEFA.gmcWord_le_of_run rfl hr
      have hlog_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
      change binCountEFA.gmcWord (binBlockWord blocks) ≤ 4 * Nat.log 2 n
      dsimp only [binCountEFA]; omega
    · rw [binCountEFA.gmcWord_eq_zero_of_not_mem (by rw [binCountEFA_language]; exact hmem)]
      exact Nat.zero_le _
  · have hmem_dfa : w ∈ (efaOfDFA (M := Multiplicative ℤ) formatFailDFA6).language := by
      rw [efaOfDFA_language, formatFailDFA6_accepts]; exact hfmt
    have hle := efaUnion_gmcWord_le_left (efaOfDFA (M := Multiplicative ℤ) formatFailDFA6)
      binMismatchEFA hmem_dfa
    rw [efaOfDFA_gmcWord] at hle
    change binCountEFA.gmcWord w ≤ 4 * Nat.log 2 n
    dsimp only [binCountEFA]; omega

private def mulZToFreeGroup2 : Multiplicative ℤ →* FreeGroup (Fin 2) :=
  zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of 0)

private lemma mulZToFreeGroup2_injective : Function.Injective mulZToFreeGroup2 := by
  let proj : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
  have hcomp : ∀ x : Multiplicative ℤ, proj (mulZToFreeGroup2 x) = x := by
    intro x
    change proj ((FreeGroup.of (0 : Fin 2)) ^ Multiplicative.toAdd x) = x
    rw [map_zpow, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective; simp
  intro x y h
  have := congrArg proj h; rwa [hcomp, hcomp] at this

/-- **Lemma `ante_log` (`main.tex:477-479`)**: There exists a finite-state EFA `A` over
`F₂ × ℤ₂` such that `L(A)` is not regular and `gmc_A(n) ∈ O(log n)`. -/
theorem exists_efa_freeGroup2_prod_zmod2_gmc_log :
    ∃ (Q V : Type) (_ : Finite Q) (_ : Finite V)
      (A : EFA Q V (FreeGroup (Fin 2) × Multiplicative (ZMod 2))),
      ¬ A.language.IsRegular ∧ IsBigO A.gmc (Nat.log 2) := by
  let φ : Multiplicative ℤ →* FreeGroup (Fin 2) × Multiplicative (ZMod 2) :=
    (MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))).comp mulZToFreeGroup2
  have hφ : Function.Injective φ := fun _ _ h ↦ mulZToFreeGroup2_injective (congrArg Prod.fst h)
  refine ⟨Option (Fin 6 ⊕ BinMismatchState), Fin 3, inferInstance, inferInstance,
    binCountEFA.mapMonoid φ, ?_, ?_⟩
  · rw [binCountEFA.mapMonoid_language φ hφ, binCountEFA_language]
    exact not_isRegular_langBinCount
  · have hg : (binCountEFA.mapMonoid φ).gmc = binCountEFA.gmc :=
      funext (binCountEFA.mapMonoid_gmc φ hφ)
    rw [hg]; exact binCountEFA_gmc_bigO_log

/-- **Theorem `log` (`main.tex:483-485`)**: There exists a finite-state EFA `A` over the free
group `F₂` of rank 2 such that `L(A)` is not regular and `gmc_A(n) ∈ O(log n)`. -/
theorem exists_efa_freeGroup2_gmc_log :
    ∃ (Q V : Type) (_ : Finite Q) (_ : Finite V) (A : EFA Q V (FreeGroup (Fin 2))),
      ¬ A.language.IsRegular ∧ IsBigO A.gmc (Nat.log 2) := by
  refine ⟨Option (Fin 6 ⊕ BinMismatchState), Fin 3, inferInstance, inferInstance,
    binCountEFA.mapMonoid mulZToFreeGroup2, ?_, ?_⟩
  · rw [binCountEFA.mapMonoid_language mulZToFreeGroup2 mulZToFreeGroup2_injective,
      binCountEFA_language]
    exact not_isRegular_langBinCount
  · have hg : (binCountEFA.mapMonoid mulZToFreeGroup2).gmc = binCountEFA.gmc :=
      funext (binCountEFA.mapMonoid_gmc mulZToFreeGroup2 mulZToFreeGroup2_injective)
    rw [hg]; exact binCountEFA_gmc_bigO_log

end Papers.arxiv_2309_02749
