module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Abdul Hamid, "(Nearest) Neighbors
   You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq",
   arXiv:2311.10965, https://arxiv.org/abs/2311.10965. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Max Priority Queue ADT and Bounded Insert (`arXiv:2311.10965`, Section 3.4)

This module formalizes the VFA-style abstract max-priority queue signature (`MaxPQ`), its bounded
insertion operation (`insertBounded`), and a concrete verified unsorted-list implementation
(`listMaxPQ`) from Nadeem Abdul Hamid,
*(Nearest) Neighbors You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq*
(`arXiv:2311.10965`, Figure `fig:priqueue`, Section 3.4, and Footnote 4).

## Main definitions

- `MaxPQ`: abstract max-priority queue interface parameterized by an element type `A : Type u`
  and priority key function `key : A → ℕ`, equipped with representation invariant `priq` and
  list-abstraction relation `Abs`.
- `insertBounded`: `K`-bounded priority queue insertion discarding the maximum-key element when
  the size exceeds `K`.
- `listMaxPQ`: concrete, computable, verified `MaxPQ` instance backed by an unsorted list.

## Main results

- `insertBounded_priq`: `insertBounded` preserves the representation invariant `priq`.
- `insertBounded_size_of_le`, `insertBounded_size_ge`, `insertBounded_size_eq_of_ge`: size
  invariants of `insertBounded`.
- `insertBounded_relate`: list-permutation and ordering specification of `insertBounded`.
-/

public section

namespace Papers.arxiv_2311_10965

universe u

/-- Abstract VFA-style max-priority queue ADT (`MaxPQ`, Section 3.4 & Figure `fig:priqueue`),
generalized to arbitrary elements `A : Type u` with key function `key : A → ℕ`. -/
structure MaxPQ where
  /-- Carrier type of priority queues storing elements of `A` prioritized by `key`. -/
  Priqueue : (A : Type u) → (A → ℕ) → Type u
  /-- Empty priority queue (`empty`). -/
  empty : {A : Type u} → (key : A → ℕ) → Priqueue A key
  /-- Insert an element into the priority queue (`insert`). -/
  insert : {A : Type u} → {key : A → ℕ} → A → Priqueue A key → Priqueue A key
  /-- Delete and return an element of maximum key, or `none` if empty (`delete_max`). -/
  deleteMax : {A : Type u} → {key : A → ℕ} → Priqueue A key → Option (A × Priqueue A key)
  /-- Inspect an element of maximum key without removing it, or `none` if empty (`peek_max`). -/
  peekMax : {A : Type u} → {key : A → ℕ} → Priqueue A key → Option A
  /-- Number of elements stored in the priority queue (`size`). -/
  size : {A : Type u} → {key : A → ℕ} → Priqueue A key → ℕ
  /-- Extract all elements of the priority queue as a list (`pq_to_list`). -/
  toList : {A : Type u} → {key : A → ℕ} → Priqueue A key → List A
  /-- Representation invariant (`priq`). -/
  priq : {A : Type u} → {key : A → ℕ} → Priqueue A key → Prop
  /-- Abstraction relation linking a priority queue to a list of its elements (`Abs`). -/
  Abs : {A : Type u} → {key : A → ℕ} → Priqueue A key → List A → Prop
  /-- The empty queue satisfies `priq`. -/
  empty_priq : ∀ {A : Type u} (key : A → ℕ), priq (empty key)
  /-- The empty queue abstracts to `[]`. -/
  empty_relate : ∀ {A : Type u} (key : A → ℕ), Abs (empty key) []
  /-- `insert` preserves `priq`. -/
  insert_priq : ∀ {A : Type u} {key : A → ℕ} (e : A) (pq : Priqueue A key),
    priq pq → priq (insert e pq)
  /-- `insert e pq` abstracts to `e :: al` whenever `pq` abstracts to `al`. -/
  insert_relate : ∀ {A : Type u} {key : A → ℕ} (e : A) (pq : Priqueue A key) (al : List A),
    priq pq → Abs pq al → Abs (insert e pq) (e :: al)
  /-- `deleteMax` returns `none` iff the queue abstracts to `[]`. -/
  deleteMax_none_relate : ∀ {A : Type u} {key : A → ℕ} (pq : Priqueue A key),
    priq pq → (Abs pq [] ↔ deleteMax pq = none)
  /-- `deleteMax` preserves `priq`. -/
  deleteMax_some_priq : ∀ {A : Type u} {key : A → ℕ} (pq pq' : Priqueue A key) (m : A),
    priq pq → deleteMax pq = some (m, pq') → priq pq'
  /-- If `deleteMax pq = some (m, pq')`, then `al` is a permutation of `m :: bl` and `m` has
  maximum key among `bl`. -/
  deleteMax_some_relate : ∀ {A : Type u} {key : A → ℕ} (pq pq' : Priqueue A key) (m : A)
    (al bl : List A),
    priq pq → Abs pq al → deleteMax pq = some (m, pq') → Abs pq' bl →
    al.Perm (m :: bl) ∧ ∀ x ∈ bl, key x ≤ key m
  /-- `peekMax` returns `none` iff the queue abstracts to `[]`. -/
  peekMax_none_relate : ∀ {A : Type u} {key : A → ℕ} (pq : Priqueue A key),
    priq pq → (Abs pq [] ↔ peekMax pq = none)
  /-- If `peekMax pq = some m`, then `m` belongs to `al` and has maximum key among `al`. -/
  peekMax_some_relate : ∀ {A : Type u} {key : A → ℕ} (pq : Priqueue A key) (m : A) (al : List A),
    priq pq → Abs pq al → peekMax pq = some m → m ∈ al ∧ ∀ x ∈ al, key x ≤ key m
  /-- `size pq` equals the length of any list `al` abstracting `pq`. -/
  size_relate : ∀ {A : Type u} {key : A → ℕ} (pq : Priqueue A key) (al : List A),
    priq pq → Abs pq al → size pq = al.length
  /-- `toList pq` is a valid abstraction of `pq`. -/
  toList_relate : ∀ {A : Type u} {key : A → ℕ} (pq : Priqueue A key),
    priq pq → Abs pq (toList pq)
  /-- Any two lists abstracting the same valid priority queue are permutations of each other. -/
  abs_perm : ∀ {A : Type u} {key : A → ℕ} (pq : Priqueue A key) (al bl : List A),
    priq pq → Abs pq al → Abs pq bl → al.Perm bl

/-- Size of `PQ.insert e pq` increments `PQ.size pq` by `1`. -/
theorem MaxPQ.size_insert (PQ : MaxPQ.{u}) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (hp : PQ.priq pq) :
    PQ.size (PQ.insert e pq) = PQ.size pq + 1 := by
  have habs := PQ.toList_relate pq hp
  have hsz1 := PQ.size_relate pq (PQ.toList pq) hp habs
  have hp' := PQ.insert_priq e pq hp
  have habs' := PQ.insert_relate e pq (PQ.toList pq) hp habs
  have hsz2 := PQ.size_relate (PQ.insert e pq) (e :: PQ.toList pq) hp' habs'
  simp only [List.length_cons] at hsz2
  omega

/-- Size of `PQ.empty key` is `0`. -/
theorem MaxPQ.size_empty (PQ : MaxPQ.{u}) {A : Type u} (key : A → ℕ) :
    PQ.size (PQ.empty key) = 0 := by
  have h := PQ.size_relate (PQ.empty key) [] (PQ.empty_priq key) (PQ.empty_relate key)
  simpa using h

/-- Bounded priority queue insertion (`insert_bounded`, Figure `fig:priqueue`): inserts `e` into
`pq`, and if the resulting size strictly exceeds `K`, discards the maximum-key element. -/
@[expose] def insertBounded (PQ : MaxPQ.{u}) (K : ℕ) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) : PQ.Priqueue A key :=
  let updpq := PQ.insert e pq
  if K < PQ.size updpq then
    match PQ.deleteMax updpq with
    | none => updpq
    | some (_, updpq') => updpq'
  else
    updpq

/-- `insertBounded` preserves the priority queue representation invariant `priq`. -/
theorem insertBounded_priq (PQ : MaxPQ.{u}) (K : ℕ) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (hp : PQ.priq pq) :
    PQ.priq (insertBounded PQ K e pq) := by
  simp only [insertBounded]
  have hp' := PQ.insert_priq e pq hp
  split_ifs
  · cases hdel : PQ.deleteMax (PQ.insert e pq) with
    | none => exact hp'
    | some res => exact PQ.deleteMax_some_priq _ res.2 res.1 hp' hdel
  · exact hp'

private theorem deleteMax_insert_isSome (PQ : MaxPQ.{u}) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (hp : PQ.priq pq) :
    ∃ m updpq', PQ.deleteMax (PQ.insert e pq) = some (m, updpq') := by
  cases hdel : PQ.deleteMax (PQ.insert e pq) with
  | some res => exact ⟨res.1, res.2, rfl⟩
  | none =>
    have hp' := PQ.insert_priq e pq hp
    have habs_nil : PQ.Abs (PQ.insert e pq) [] := (PQ.deleteMax_none_relate _ hp').mpr hdel
    have habs_cons : PQ.Abs (PQ.insert e pq) (e :: PQ.toList pq) :=
      PQ.insert_relate e pq (PQ.toList pq) hp (PQ.toList_relate pq hp)
    have hperm := PQ.abs_perm _ _ _ hp' habs_cons habs_nil
    have hlen := hperm.length_eq
    simp at hlen

private theorem deleteMax_insert_size (PQ : MaxPQ.{u}) {A : Type u} {key : A → ℕ}
    (e : A) (pq updpq' : PQ.Priqueue A key) (m : A)
    (hp : PQ.priq pq) (hdel : PQ.deleteMax (PQ.insert e pq) = some (m, updpq')) :
    PQ.size updpq' = PQ.size pq := by
  have hp_ins := PQ.insert_priq e pq hp
  have hp_upd := PQ.deleteMax_some_priq _ updpq' m hp_ins hdel
  have habs_ins := PQ.insert_relate e pq (PQ.toList pq) hp (PQ.toList_relate pq hp)
  have habs_upd := PQ.toList_relate updpq' hp_upd
  have hperm := (PQ.deleteMax_some_relate _ updpq' m _ _ hp_ins habs_ins hdel habs_upd).1
  have hsz_pq := PQ.size_relate pq (PQ.toList pq) hp (PQ.toList_relate pq hp)
  have hsz_upd := PQ.size_relate updpq' (PQ.toList updpq') hp_upd habs_upd
  have hlen := hperm.length_eq
  simp only [List.length_cons] at hlen
  omega

/-- When `PQ.size pq ≤ K`, `insertBounded PQ K e pq` has size `min K (1 + PQ.size pq)`. -/
theorem insertBounded_size_of_le (PQ : MaxPQ.{u}) (K : ℕ) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (hp : PQ.priq pq) (hle : PQ.size pq ≤ K) :
    PQ.size (insertBounded PQ K e pq) = min K (1 + PQ.size pq) := by
  simp only [insertBounded]
  have hsz_ins := PQ.size_insert e pq hp
  split_ifs with hlt
  · rcases deleteMax_insert_isSome PQ e pq hp with ⟨m, updpq', hdel⟩
    rw [hdel]
    dsimp only
    have hsz := deleteMax_insert_size PQ e pq updpq' m hp hdel
    omega
  · omega

/-- `insertBounded` never decreases the size of a valid priority queue. -/
theorem insertBounded_size_ge (PQ : MaxPQ.{u}) (K : ℕ) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (hp : PQ.priq pq) :
    PQ.size pq ≤ PQ.size (insertBounded PQ K e pq) := by
  simp only [insertBounded]
  have hsz_ins := PQ.size_insert e pq hp
  split_ifs with hlt
  · rcases deleteMax_insert_isSome PQ e pq hp with ⟨m, updpq', hdel⟩
    rw [hdel]
    dsimp only
    have hsz := deleteMax_insert_size PQ e pq updpq' m hp hdel
    omega
  · omega

/-- When `K ≤ PQ.size pq`, `insertBounded` preserves the exact size of `pq`. -/
theorem insertBounded_size_eq_of_ge (PQ : MaxPQ.{u}) (K : ℕ) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (hp : PQ.priq pq) (hge : K ≤ PQ.size pq) :
    PQ.size (insertBounded PQ K e pq) = PQ.size pq := by
  simp only [insertBounded]
  have hsz_ins := PQ.size_insert e pq hp
  have hlt : K < PQ.size (PQ.insert e pq) := by omega
  simp only [hlt, ↓reduceIte]
  rcases deleteMax_insert_isSome PQ e pq hp with ⟨m, updpq', hdel⟩
  rw [hdel]
  dsimp only
  exact deleteMax_insert_size PQ e pq updpq' m hp hdel

/-- Relational specification of `insertBounded`: `e :: lst` splits into the resulting queue
elements `res` and a discarded list `disc` (either `[]` or `[m]`) such that every element in `res`
has key at most every element in `disc`, and `disc = []` whenever the resulting queue has size
strictly less than `K`. -/
theorem insertBounded_relate (PQ : MaxPQ.{u}) (K : ℕ) {A : Type u} {key : A → ℕ}
    (e : A) (pq : PQ.Priqueue A key) (lst res : List A)
    (hp : PQ.priq pq) (hlst : PQ.Abs pq lst)
    (hres : PQ.Abs (insertBounded PQ K e pq) res) :
    ∃ disc : List A,
      (e :: lst).Perm (res ++ disc) ∧
      (∀ x ∈ res, ∀ y ∈ disc, key x ≤ key y) ∧
      (PQ.size (insertBounded PQ K e pq) < K → disc = []) := by
  have hsz_ins := PQ.size_insert e pq hp
  have hp_ins := PQ.insert_priq e pq hp
  have habs_ins := PQ.insert_relate e pq lst hp hlst
  by_cases hlt : K < PQ.size (PQ.insert e pq)
  · rcases deleteMax_insert_isSome PQ e pq hp with ⟨m, updpq', hdel⟩
    have heq : insertBounded PQ K e pq = updpq' := by
      simp [insertBounded, hlt, hdel]
    rw [heq] at hres ⊢
    have hrel := PQ.deleteMax_some_relate _ updpq' m (e :: lst) res hp_ins habs_ins hdel hres
    refine ⟨[m], ?_, ?_, ?_⟩
    · exact hrel.1.trans (List.perm_append_singleton m res).symm
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact hrel.2 x hx
    · intro hsz_lt
      have hge : K ≤ PQ.size pq := by omega
      have hsz_eq := insertBounded_size_eq_of_ge PQ K e pq hp hge
      rw [heq] at hsz_eq
      omega
  · have heq : insertBounded PQ K e pq = PQ.insert e pq := by
      simp [insertBounded, hlt]
    rw [heq] at hres ⊢
    have hperm := PQ.abs_perm _ (e :: lst) res hp_ins habs_ins hres
    exact ⟨[], by simpa using hperm, by simp, fun _ ↦ rfl⟩

/-- Helper extracting a maximum-key element and remaining elements from a nonempty list. -/
@[expose] def listSelectMax {A : Type u} (key : A → ℕ) : A → List A → A × List A
  | cur, [] => (cur, [])
  | cur, x :: xs =>
    if key cur < key x then
      let (m, rest) := listSelectMax key x xs
      (m, cur :: rest)
    else
      let (m, rest) := listSelectMax key cur xs
      (m, x :: rest)

private theorem listSelectMax_perm {A : Type u} (key : A → ℕ) (cur : A) (xs : List A) :
    let (m, rest) := listSelectMax key cur xs
    (cur :: xs).Perm (m :: rest) := by
  induction xs generalizing cur with
  | nil => simp [listSelectMax]
  | cons x xs ih =>
    simp only [listSelectMax]
    split_ifs
    · have hih := ih x
      rcases hs : listSelectMax key x xs with ⟨m, rest⟩
      rw [hs] at hih
      exact (hih.cons cur).trans (List.Perm.swap m cur rest)
    · have hih := ih cur
      rcases hs : listSelectMax key cur xs with ⟨m, rest⟩
      rw [hs] at hih
      have h1 : (cur :: x :: xs).Perm (x :: cur :: xs) := List.Perm.swap x cur xs
      have h2 : (x :: cur :: xs).Perm (x :: m :: rest) := hih.cons x
      exact (h1.trans h2).trans (List.Perm.swap m x rest)

private theorem listSelectMax_max {A : Type u} (key : A → ℕ) (cur : A) (xs : List A) :
    let (m, _) := listSelectMax key cur xs
    ∀ y ∈ cur :: xs, key y ≤ key m := by
  induction xs generalizing cur with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact Nat.le_refl _
  | cons x xs ih =>
    simp only [listSelectMax]
    split_ifs with hlt
    · have hih := ih x
      rcases hs : listSelectMax key x xs with ⟨m, rest⟩
      rw [hs] at hih
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_trans (Nat.le_of_lt hlt) (hih x (by simp))
      · exact hih y hy'
    · have hih := ih cur
      rcases hs : listSelectMax key cur xs with ⟨m, rest⟩
      rw [hs] at hih
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hih y (by simp)
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact Nat.le_trans (Nat.le_of_not_lt hlt) (hih cur (by simp))
        · exact hih y (List.mem_cons_of_mem cur hy'')

/-- Concrete, computable, verified `MaxPQ` implementation backed by an unsorted list
(analogous to VFA's `List_Priqueue`, Section 3.4). -/
@[expose] def listMaxPQ : MaxPQ.{u} where
  Priqueue A _ := List A
  empty _ := []
  insert e l := e :: l
  deleteMax {A} {key} l :=
    match l with
    | [] => none
    | x :: xs => some (listSelectMax key x xs)
  peekMax {A} {key} l :=
    match l with
    | [] => none
    | x :: xs => some (listSelectMax key x xs).1
  size l := l.length
  toList l := l
  priq _ := True
  Abs l al := l.Perm al
  empty_priq _ := trivial
  empty_relate _ := .nil
  insert_priq _ _ _ := trivial
  insert_relate e _ _ _ h := h.cons e
  deleteMax_none_relate pq _ := by
    cases pq with
    | nil => simp [List.Perm.refl]
    | cons x xs =>
      constructor
      · intro h
        have hlen := h.length_eq
        simp at hlen
      · intro h; simp at h
  deleteMax_some_priq _ _ _ _ _ := trivial
  deleteMax_some_relate {A} {key} pq pq' m al bl _ hal hdel hbl := by
    cases pq with
    | nil => simp at hdel
    | cons x xs =>
      simp only [Option.some.injEq] at hdel
      have hperm := listSelectMax_perm key x xs
      have hmax := listSelectMax_max key x xs
      rw [hdel] at hperm hmax
      refine ⟨(hal.symm.trans hperm).trans (hbl.cons m), ?_⟩
      intro y hy
      have hy' : y ∈ pq' := hbl.mem_iff.mpr hy
      have hy_in : y ∈ x :: xs := hperm.mem_iff.mpr (List.mem_cons_of_mem m hy')
      exact hmax y hy_in
  peekMax_none_relate pq _ := by
    cases pq with
    | nil => simp [List.Perm.refl]
    | cons x xs =>
      constructor
      · intro h
        have hlen := h.length_eq
        simp at hlen
      · intro h; simp at h
  peekMax_some_relate {A} {key} pq m al _ hal hpeek := by
    cases pq with
    | nil => simp at hpeek
    | cons x xs =>
      simp only [Option.some.injEq] at hpeek
      have hperm := listSelectMax_perm key x xs
      have hmax := listSelectMax_max key x xs
      rcases hs : listSelectMax key x xs with ⟨m', rest⟩
      rw [hs] at hpeek hperm hmax
      dsimp only at hpeek
      subst hpeek
      refine ⟨hal.mem_iff.mp (hperm.mem_iff.mpr (by simp)), ?_⟩
      intro y hy
      exact hmax y (hal.mem_iff.mpr hy)
  size_relate _ _ _ hal := hal.length_eq
  toList_relate _ _ := .refl _
  abs_perm _ _ _ _ hal hbl := hal.symm.trans hbl

end Papers.arxiv_2311_10965

end
