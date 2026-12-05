module

/-
Source paper attribution (CC BY 4.0):
  Title: Variations on Keeler's Theorem
  Authors: Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Copyright (c) 2023 Alexandra Bartas, Danny Lara, Bruce Leavitt, Ben Vessely
  Source: https://arxiv.org/abs/2311.18080
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
    provided without warranties.
  Modifications: Adapted and formalized in Lean 4 for Formal Papers;
    no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2311_18080.Basic

/-!
# Section 5.1: Infinite Machine Primitives and Finite Disjoint Uses

This module formalizes the infinite-machine swap model (`keeler.tex` lines 1142–1185) and
Section 5.1 (`\label{finite disjoint uses}`, `keeler.tex` lines 1187–1293) of *Variations on
Keeler's Theorem* (`arXiv:2311.18080`).

## Main declarations

* `forgetfulSwap`, `retentiveSwap`, `ValidRetentiveAt`, `InfiniteMachineSwap`, `swapDomain`,
  `evalSwap`, `evalSwapList`, `ValidSwapList`, `prependSeats`: concrete model of forgetful and
  retentive swaps on an infinite machine.
* `general_shift_three_step_left_inv`: countable-subset shift inversion $\hat{f}$
  (`keeler.tex` lines 1279–1282).
* `nat_succ_three_step_left_inv`: Lemma 5.1 and Lemma 5.8 (`keeler.tex` lines 1187–1189 and
  1264–1277), inverting $f_0(n) = n + 1$ in three valid swaps with pairwise distinct domains.
* `disjoint_shifts_left_inv`: Corollary 5.9 (`keeler.tex` lines 1284–1292), inverting a
  composition of shifts on pairwise disjoint countably infinite subsets.
-/

public section

open scoped List

namespace Papers.arxiv_2311_18080

section SwapPrimitives

/-- Forgetful swap $(s_0\; s_1\; s_2\; \cdots)$ on a universe `U`: sends each seated body `s k`
to `s (k + 1)` and leaves every body outside `Set.range s` unchanged (`keeler.tex` lines
1145–1163). Body `s 0` receives no mind. -/
@[expose]
noncomputable def forgetfulSwap {U : Type*} (s : ℕ ↪ U) (u : U) : U := by
  classical
  exact if h : ∃ k : ℕ, s k = u then s (h.choose + 1) else u

/-- A forgetful swap advances seat `s k` to `s (k + 1)`. -/
@[simp]
theorem forgetfulSwap_seats {U : Type*} (s : ℕ ↪ U) (k : ℕ) :
    forgetfulSwap s (s k) = s (k + 1) := by
  unfold forgetfulSwap
  split_ifs with hex
  · exact congrArg (fun m => s (m + 1)) (s.injective hex.choose_spec)
  · exact (hex ⟨k, rfl⟩).elim

/-- A forgetful swap fixes every element outside `Set.range s`. -/
@[simp]
theorem forgetfulSwap_of_notMem {U : Type*} (s : ℕ ↪ U) {u : U} (hu : u ∉ Set.range s) :
    forgetfulSwap s u = u := by
  unfold forgetfulSwap
  split_ifs with hex
  · exact (hu hex).elim
  · rfl

/-- Every forgetful swap is injective on all of `U`. -/
theorem forgetfulSwap_injective {U : Type*} (s : ℕ ↪ U) :
    Function.Injective (forgetfulSwap s) := by
  intro x y hxy
  by_cases hx : x ∈ Set.range s
  · obtain ⟨kx, rfl⟩ := hx
    by_cases hy : y ∈ Set.range s
    · obtain ⟨ky, rfl⟩ := hy
      simp only [forgetfulSwap_seats] at hxy
      exact congrArg s (Nat.add_right_cancel (s.injective hxy))
    · rw [forgetfulSwap_seats, forgetfulSwap_of_notMem s hy] at hxy
      exact (hy ⟨kx + 1, hxy⟩).elim
  · by_cases hy : y ∈ Set.range s
    · obtain ⟨ky, rfl⟩ := hy
      rw [forgetfulSwap_of_notMem s hx, forgetfulSwap_seats] at hxy
      exact (hx ⟨ky + 1, hxy.symm⟩).elim
    · rwa [forgetfulSwap_of_notMem s hx, forgetfulSwap_of_notMem s hy] at hxy

/-- The initial seat `s 0` is left unoccupied (outside `Set.range (forgetfulSwap s)`). -/
theorem sink_notMem_range_forgetfulSwap {U : Type*} (s : ℕ ↪ U) :
    s 0 ∉ Set.range (forgetfulSwap s) := by
  rintro ⟨u, hu⟩
  by_cases hmem : u ∈ Set.range s
  · obtain ⟨k, rfl⟩ := hmem
    rw [forgetfulSwap_seats] at hu
    have hk := s.injective hu
    omega
  · rw [forgetfulSwap_of_notMem s hmem] at hu
    exact hmem ⟨0, hu.symm⟩

/-- Range of `forgetfulSwap s` on `Set.univ`: every body except `s 0` receives a mind. -/
theorem range_forgetfulSwap_eq {U : Type*} (s : ℕ ↪ U) :
    Set.range (forgetfulSwap s) = {s 0}ᶜ := by
  ext u
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩ h0
    exact sink_notMem_range_forgetfulSwap s ⟨x, h0⟩
  · intro hne
    by_cases hmem : u ∈ Set.range s
    · obtain ⟨k, rfl⟩ := hmem
      rcases k with _ | k
      · exact (hne rfl).elim
      · exact ⟨s k, forgetfulSwap_seats s k⟩
    · exact ⟨u, forgetfulSwap_of_notMem s hmem⟩

/-- Retentive swap $(\cdots\; s_2\; s_1\; s_0)$ on a universe `U`: sends each seated body
`s (k + 1)` to `s k`, maps the terminal sink `s 0` to `s 0`, and fixes every body outside
`Set.range s` (`keeler.tex` lines 1165–1176). -/
@[expose]
noncomputable def retentiveSwap {U : Type*} (s : ℕ ↪ U) (u : U) : U := by
  classical
  exact if h : ∃ k : ℕ, s k = u then s (h.choose - 1) else u

/-- A retentive swap shifts seat `s (k + 1)` down to `s k`. -/
@[simp]
theorem retentiveSwap_seats_succ {U : Type*} (s : ℕ ↪ U) (k : ℕ) :
    retentiveSwap s (s (k + 1)) = s k := by
  unfold retentiveSwap
  split_ifs with hex
  · have hm : hex.choose = k + 1 := s.injective hex.choose_spec
    exact congrArg s (by omega)
  · exact (hex ⟨k + 1, rfl⟩).elim

/-- At the terminal seat `s 0`, `retentiveSwap s` evaluates to `s 0`. -/
@[simp]
theorem retentiveSwap_seats_zero {U : Type*} (s : ℕ ↪ U) :
    retentiveSwap s (s 0) = s 0 := by
  unfold retentiveSwap
  split_ifs with hex
  · have hm : hex.choose = 0 := s.injective hex.choose_spec
    exact congrArg s (by omega)
  · exact (hex ⟨0, rfl⟩).elim

/-- A retentive swap fixes every element outside `Set.range s`. -/
@[simp]
theorem retentiveSwap_of_notMem {U : Type*} (s : ℕ ↪ U) {u : U} (hu : u ∉ Set.range s) :
    retentiveSwap s u = u := by
  unfold retentiveSwap
  split_ifs with hex
  · exact (hu hex).elim
  · rfl

/-- Physical validity rule for a retentive swap (`keeler.tex` line 1176): the terminal body `s 0`
must have no mind occupying it when `retentiveSwap s` runs, preventing two minds from colliding in
`s 0`. -/
@[expose]
def ValidRetentiveAt {U : Type*} (s : ℕ ↪ U) (occupied : Set U) : Prop :=
  s 0 ∉ occupied

/-- Unfolding characterization of `ValidRetentiveAt`. -/
theorem validRetentiveAt_iff {U : Type*} {s : ℕ ↪ U} {occupied : Set U} :
    ValidRetentiveAt s occupied ↔ s 0 ∉ occupied :=
  Iff.rfl

/-- When `ValidRetentiveAt s occupied` holds, `retentiveSwap s` is injective on `occupied`
(no two minds collide in the same body). -/
theorem retentiveSwap_injOn_of_valid {U : Type*} {s : ℕ ↪ U} {occupied : Set U}
    (hvalid : ValidRetentiveAt s occupied) :
    Set.InjOn (retentiveSwap s) occupied := by
  intro x hx y hy hxy
  by_cases hxs : x ∈ Set.range s
  · obtain ⟨kx, rfl⟩ := hxs
    rcases kx with _ | kx
    · exact (hvalid hx).elim
    · by_cases hys : y ∈ Set.range s
      · obtain ⟨ky, rfl⟩ := hys
        rcases ky with _ | ky
        · exact (hvalid hy).elim
        · simp only [retentiveSwap_seats_succ] at hxy
          exact congrArg s (congrArg (· + 1) (s.injective hxy))
      · rw [retentiveSwap_seats_succ, retentiveSwap_of_notMem s hys] at hxy
        exact (hys ⟨kx, hxy⟩).elim
  · by_cases hys : y ∈ Set.range s
    · obtain ⟨ky, rfl⟩ := hys
      rcases ky with _ | ky
      · exact (hvalid hy).elim
      · rw [retentiveSwap_of_notMem s hxs, retentiveSwap_seats_succ] at hxy
        exact (hxs ⟨ky, hxy.symm⟩).elim
    · rwa [retentiveSwap_of_notMem s hxs, retentiveSwap_of_notMem s hys] at hxy

/-- When `s 0` is the sole unoccupied body (`occupied = {s 0}ᶜ`), `retentiveSwap s` restores full
occupancy `Set.univ` ("no bodies remain mindless", `keeler.tex` line 1176). -/
theorem image_retentiveSwap_compl_sink {U : Type*} (s : ℕ ↪ U) :
    retentiveSwap s '' ({s 0}ᶜ : Set U) = Set.univ := by
  ext u
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  by_cases hmem : u ∈ Set.range s
  · obtain ⟨k, rfl⟩ := hmem
    refine ⟨s (k + 1), ?_, retentiveSwap_seats_succ s k⟩
    intro heq
    have hk := s.injective heq
    omega
  · refine ⟨u, ?_, retentiveSwap_of_notMem s hmem⟩
    rintro rfl
    exact hmem ⟨0, rfl⟩

/-- Structured representation of a single step on the infinite machine (`keeler.tex` lines
1178–1185): records whether the step is retentive (`true`) or forgetful (`false`) together with
the injective seating `seats : ℕ ↪ U`. -/
structure InfiniteMachineSwap (U : Type*) where
  /-- `true` for a retentive swap, `false` for a forgetful swap. -/
  isRetentive : Bool
  /-- Injective seating of a countably infinite collection of bodies. -/
  seats : ℕ ↪ U

/-- Set of people $\mathrm{dom}(f)$ seated in an `InfiniteMachineSwap`. -/
@[expose]
def swapDomain {U : Type*} (sw : InfiniteMachineSwap U) : Set U :=
  Set.range sw.seats

/-- Unfolding equation for `swapDomain`. -/
theorem swapDomain_def {U : Type*} (sw : InfiniteMachineSwap U) :
    swapDomain sw = Set.range sw.seats :=
  rfl

/-- Constructor equation for `swapDomain`. -/
theorem swapDomain_mk {U : Type*} (b : Bool) (s : ℕ ↪ U) :
    swapDomain { isRetentive := b, seats := s } = Set.range s :=
  rfl

/-- Underlying map `U → U` induced by an `InfiniteMachineSwap`. -/
@[expose]
noncomputable def evalSwap {U : Type*} (sw : InfiniteMachineSwap U) : U → U :=
  if sw.isRetentive then retentiveSwap sw.seats else forgetfulSwap sw.seats

/-- Evaluation of a retentive `InfiniteMachineSwap`. -/
theorem evalSwap_retentive {U : Type*} (s : ℕ ↪ U) :
    evalSwap { isRetentive := true, seats := s } = retentiveSwap s :=
  rfl

/-- Evaluation of a forgetful `InfiniteMachineSwap`. -/
theorem evalSwap_forgetful {U : Type*} (s : ℕ ↪ U) :
    evalSwap { isRetentive := false, seats := s } = forgetfulSwap s :=
  rfl

/-- Right-to-left composition `f_1 ∘ ⋯ ∘ f_r` of a list `[f_1, ..., f_r]` of infinite-machine
swaps (matching operator notation in `keeler.tex` lines 1281 and 1356). -/
@[expose]
noncomputable def evalSwapList {U : Type*} : List (InfiniteMachineSwap U) → U → U
  | [] => id
  | sw :: sws => evalSwap sw ∘ evalSwapList sws

@[simp]
theorem evalSwapList_nil {U : Type*} : evalSwapList ([] : List (InfiniteMachineSwap U)) = id :=
  rfl

@[simp]
theorem evalSwapList_cons {U : Type*} (sw : InfiniteMachineSwap U)
    (sws : List (InfiniteMachineSwap U)) :
    evalSwapList (sw :: sws) = evalSwap sw ∘ evalSwapList sws :=
  rfl

theorem evalSwapList_append {U : Type*} (L₁ L₂ : List (InfiniteMachineSwap U)) :
    evalSwapList (L₁ ++ L₂) = evalSwapList L₁ ∘ evalSwapList L₂ := by
  induction L₁ with
  | nil => rfl
  | cons sw Ls ih =>
    simp only [List.cons_append, evalSwapList_cons, ih]
    rfl

/-- Chronological sink-validity of a sequence of swaps starting from occupied set `occupied`:
every retentive step has its terminal sink `sw.seats 0` unoccupied when executed. -/
@[expose]
def ValidChronological {U : Type*} : Set U → List (InfiniteMachineSwap U) → Prop
  | _, [] => True
  | occupied, sw :: rest =>
      (sw.isRetentive = true → ValidRetentiveAt sw.seats occupied) ∧
        ValidChronological (evalSwap sw '' occupied) rest

/-- Empty-list characterization for `ValidChronological`. -/
theorem validChronological_nil_iff {U : Type*} (occupied : Set U) :
    ValidChronological occupied [] ↔ True :=
  Iff.rfl

/-- Cons characterization for `ValidChronological`. -/
theorem validChronological_cons_iff {U : Type*} (occupied : Set U)
    (sw : InfiniteMachineSwap U) (rest : List (InfiniteMachineSwap U)) :
    ValidChronological occupied (sw :: rest) ↔
      (sw.isRetentive = true → ValidRetentiveAt sw.seats occupied) ∧
        ValidChronological (evalSwap sw '' occupied) rest :=
  Iff.rfl

/-- Right-to-left validity of `sws` (executing `sws.reverse` chronologically from `occupied₀`). -/
@[expose]
def ValidSwapList {U : Type*} (occupied₀ : Set U) (sws : List (InfiniteMachineSwap U)) : Prop :=
  ValidChronological occupied₀ sws.reverse

/-- Unfolding characterization of `ValidSwapList`. -/
theorem validSwapList_iff {U : Type*} (occupied₀ : Set U) (sws : List (InfiniteMachineSwap U)) :
    ValidSwapList occupied₀ sws ↔ ValidChronological occupied₀ sws.reverse :=
  Iff.rfl

/-- Prepends a duplicate-free finite prefix `pref : List U` onto a disjoint infinite tail
`tail : ℕ ↪ U` to form a single injective seating `ℕ ↪ U`. -/
@[expose]
def prependSeats {U : Type*} (pref : List U) (tail : ℕ ↪ U)
    (hnd : pref.Nodup) (hdisj : ∀ k : ℕ, tail k ∉ pref) : ℕ ↪ U where
  toFun i :=
    if h : i < pref.length then pref[i]
    else tail (i - pref.length)
  inj' i j hij := by
    dsimp only at hij
    split_ifs at hij with hi hj hj
    · exact (List.Nodup.getElem_inj_iff hnd).mp hij
    · exact (hdisj (j - pref.length) (hij ▸ List.getElem_mem hi)).elim
    · exact (hdisj (i - pref.length) (hij.symm ▸ List.getElem_mem hj)).elim
    · have heq := tail.injective hij
      omega

@[simp]
theorem prependSeats_lt {U : Type*} (pref : List U) (tail : ℕ ↪ U)
    (hnd : pref.Nodup) (hdisj : ∀ k, tail k ∉ pref) {i : ℕ} (hi : i < pref.length) :
    prependSeats pref tail hnd hdisj i = pref[i] := by
  change (if h : i < pref.length then pref[i] else tail (i - pref.length)) = pref[i]
  simp [hi]

@[simp]
theorem prependSeats_add {U : Type*} (pref : List U) (tail : ℕ ↪ U)
    (hnd : pref.Nodup) (hdisj : ∀ k, tail k ∉ pref) (k : ℕ) :
    prependSeats pref tail hnd hdisj (pref.length + k) = tail k := by
  have hnot : ¬ pref.length + k < pref.length := by omega
  change (if h : pref.length + k < pref.length then pref[pref.length + k]
    else tail (pref.length + k - pref.length)) = tail k
  simp [hnot]

theorem mem_range_prependSeats_iff {U : Type*} (pref : List U) (tail : ℕ ↪ U)
    (hnd : pref.Nodup) (hdisj : ∀ k, tail k ∉ pref) {u : U} :
    u ∈ Set.range (prependSeats pref tail hnd hdisj) ↔ u ∈ pref ∨ u ∈ Set.range tail := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < pref.length
    · left
      rw [prependSeats_lt pref tail hnd hdisj hi]
      exact List.getElem_mem hi
    · right
      have heq : i = pref.length + (i - pref.length) := by omega
      rw [heq, prependSeats_add]
      exact ⟨i - pref.length, rfl⟩
  · rintro (hp | ⟨k, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨i, prependSeats_lt pref tail hnd hdisj hi⟩
    · exact ⟨pref.length + k, prependSeats_add pref tail hnd hdisj k⟩

end SwapPrimitives

section FiniteDisjointUses

/-- Lift of a countable shift `a : ℕ ↪ X` ($a_n \mapsto a_{n+1}$, fixing elements outside
`Set.range a`) to `Option X`, fixing the outsider `none` (`keeler.tex` lines 1279–1290). -/
@[expose]
noncomputable def subsetShift {X : Type*} (a : ℕ ↪ X) : Option X → Option X
  | none => none
  | some x => some (forgetfulSwap a x)

@[simp]
theorem subsetShift_none {X : Type*} (a : ℕ ↪ X) :
    subsetShift a none = none :=
  rfl

@[simp]
theorem subsetShift_some_apply {X : Type*} (a : ℕ ↪ X) (k : ℕ) :
    subsetShift a (some (a k)) = some (a (k + 1)) := by
  simp [subsetShift]

@[simp]
theorem subsetShift_some_of_notMem {X : Type*} (a : ℕ ↪ X) {x : X} (hx : x ∉ Set.range a) :
    subsetShift a (some x) = some x := by
  simp [subsetShift, hx]

theorem range_subsetShift {X : Type*} (a : ℕ ↪ X) :
    Set.range (subsetShift a) = ({some (a 0)}ᶜ : Set (Option X)) := by
  ext u
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  rcases u with _ | y
  · exact ⟨fun _ h => by simp at h, fun _ => ⟨none, rfl⟩⟩
  · simp only [Option.some.injEq]
    have hr := Set.ext_iff.mp (range_forgetfulSwap_eq a) y
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff] at hr
    rw [← hr]
    constructor
    · rintro ⟨(_ | x), hx⟩
      · simp [subsetShift] at hx
      · simp only [subsetShift, Option.some.injEq] at hx
        exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨some x, by simp [subsetShift, hx]⟩

/-- Tail `(a_2, a_3, a_4, ...)` inside `Option X` for a shift `a : ℕ ↪ X`. -/
@[expose]
def shiftTail {X : Type*} (a : ℕ ↪ X) : ℕ ↪ Option X where
  toFun k := some (a (k + 2))
  inj' k₁ k₂ h := by
    have ha := a.injective (Option.some.inj h)
    omega

@[simp]
theorem shiftTail_apply {X : Type*} (a : ℕ ↪ X) (k : ℕ) :
    shiftTail a k = some (a (k + 2)) :=
  rfl

/-- The three swaps $\hat{f} = [f_3, f_2, f_1]$ inverting `subsetShift a` using outsider `none`
(`keeler.tex` lines 1270–1274 and 1281). -/
@[expose]
def shiftHatSwaps {X : Type*} (a : ℕ ↪ X) : List (InfiniteMachineSwap (Option X)) :=
  have hnd₁ : ([some (a 0), some (a 1), none] : List (Option X)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq,
        or_false]
      exact fun h => by have := a.injective h; omega
    · simp
  have hdisj₁ : ∀ k, shiftTail a k ∉ ([some (a 0), some (a 1), none] : List (Option X)) := by
    intro k hm
    simp only [shiftTail_apply, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
      reduceCtorEq] at hm
    rcases hm with h0 | h1
    · have := a.injective h0; omega
    · have := a.injective h1; omega
  have hnd₂ : ([none, some (a 1)] : List (Option X)).Nodup := by simp
  have hdisj₂ : ∀ k, shiftTail a k ∉ ([none, some (a 1)] : List (Option X)) := by
    intro k hm
    simp only [shiftTail_apply, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
      reduceCtorEq, false_or] at hm
    have := a.injective hm
    omega
  have hnd₃ : ([none] : List (Option X)).Nodup := List.nodup_singleton _
  have hdisj₃ : ∀ k, shiftTail a k ∉ ([none] : List (Option X)) := by
    intro k hm
    simp at hm
  [ { isRetentive := true, seats := prependSeats [none] (shiftTail a) hnd₃ hdisj₃ },
    { isRetentive := false, seats := prependSeats [none, some (a 1)] (shiftTail a) hnd₂ hdisj₂ },
    { isRetentive := true,
      seats := prependSeats [some (a 0), some (a 1), none] (shiftTail a) hnd₁ hdisj₁ } ]

/-- Generalized shift lemma (`keeler.tex` lines 1279–1282): for any countably infinite subset
enumerated by `a : ℕ ↪ X`, the three swaps `shiftHatSwaps a = [f₃, f₂, f₁]` (`f₁, f₃` retentive,
`f₂` forgetful) have pairwise distinct domains, satisfy the unoccupied-sink rule at every
retentive step starting from `Set.range (subsetShift a)` (restoring full occupancy `Set.univ`),
fix every `some y` with `y ∉ Set.range a`, and satisfy `(f₃ ∘ f₂ ∘ f₁) (subsetShift a u) = u`
for all `u : Option X`. -/
theorem general_shift_three_step_left_inv {X : Type*} (a : ℕ ↪ X) :
    let sws := shiftHatSwaps a
    sws.map InfiniteMachineSwap.isRetentive = [true, false, true] ∧
      (sws.map swapDomain).Nodup ∧
      ValidSwapList (Set.range (subsetShift a)) sws ∧
      evalSwapList sws '' Set.range (subsetShift a) = Set.univ ∧
      (∀ u : Option X, evalSwapList sws (subsetShift a u) = u) ∧
      (∀ y : X, y ∉ Set.range a → ∀ sw ∈ sws, some y ∉ swapDomain sw) := by
  dsimp only [shiftHatSwaps]
  set s₁ := prependSeats [some (a 0), some (a 1), none] (shiftTail a) _ _
  set s₂ := prependSeats [none, some (a 1)] (shiftTail a) _ _
  set s₃ := prependSeats [none] (shiftTail a) _ _
  have hs₁_0 : s₁ 0 = some (a 0) := prependSeats_lt _ _ _ _ (by simp)
  have hs₁_1 : s₁ 1 = some (a 1) := prependSeats_lt _ _ _ _ (by simp)
  have hs₁_2 : s₁ 2 = none := prependSeats_lt _ _ _ _ (by simp)
  have hs₁_add : ∀ k, s₁ (3 + k) = some (a (k + 2)) := fun k => prependSeats_add _ _ _ _ k
  have hs₂_0 : s₂ 0 = none := prependSeats_lt _ _ _ _ (by simp)
  have hs₂_1 : s₂ 1 = some (a 1) := prependSeats_lt _ _ _ _ (by simp)
  have hs₂_add : ∀ k, s₂ (2 + k) = some (a (k + 2)) := fun k => prependSeats_add _ _ _ _ k
  have hs₃_0 : s₃ 0 = none := prependSeats_lt _ _ _ _ (by simp)
  have hs₃_add : ∀ k, s₃ (1 + k) = some (a (k + 2)) := fun k => prependSeats_add _ _ _ _ k
  have ha0_not_s₂ : some (a 0) ∉ Set.range s₂ := by
    rw [mem_range_prependSeats_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Option.some.injEq,
      Set.mem_range, shiftTail_apply, false_or, not_or, not_exists]
    exact ⟨fun h => by have := a.injective h; omega,
      fun k h => by have := a.injective h; omega⟩
  have ha0_not_s₃ : some (a 0) ∉ Set.range s₃ := by
    rw [mem_range_prependSeats_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Set.mem_range,
      shiftTail_apply, Option.some.injEq, false_or, not_exists]
    exact fun k h => by have := a.injective h; omega
  have ha1_not_s₃ : some (a 1) ∉ Set.range s₃ := by
    rw [mem_range_prependSeats_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Set.mem_range,
      shiftTail_apply, Option.some.injEq, false_or, not_exists]
    exact fun k h => by have := a.injective h; omega
  have hy_out : ∀ y : X, y ∉ Set.range a →
      some y ∉ Set.range s₁ ∧ some y ∉ Set.range s₂ ∧ some y ∉ Set.range s₃ := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      rw [mem_range_prependSeats_iff] at hm
      rcases hm with hp | ⟨k, hk⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
          reduceCtorEq] at hp
        rcases hp with rfl | rfl
        · exact hy ⟨0, rfl⟩
        · exact hy ⟨1, rfl⟩
      · rw [shiftTail_apply, Option.some.injEq] at hk
        exact hy ⟨k + 2, hk⟩
    · rw [mem_range_prependSeats_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Option.some.injEq,
        false_or, Set.mem_range, shiftTail_apply, not_or, not_exists]
      exact ⟨fun h => hy ⟨1, h.symm⟩, fun k h => hy ⟨k + 2, h⟩⟩
    · rw [mem_range_prependSeats_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Set.mem_range, shiftTail_apply, Option.some.injEq, not_exists]
      exact fun k h => hy ⟨k + 2, h⟩
  have hcomp : ∀ u : Option X,
      retentiveSwap s₃ (forgetfulSwap s₂ (retentiveSwap s₁ (subsetShift a u))) = u := by
    intro u
    rcases u with _ | y
    · have h1 : retentiveSwap s₁ none = some (a 1) := by
        rw [← hs₁_2, show (2 : ℕ) = 1 + 1 from rfl, retentiveSwap_seats_succ, hs₁_1]
      have h2 : forgetfulSwap s₂ (some (a 1)) = some (a 2) := by
        rw [← hs₂_1, forgetfulSwap_seats, hs₂_add 0]
      have h3 : retentiveSwap s₃ (some (a 2)) = none := by
        rw [show some (a 2) = s₃ (0 + 1) from (hs₃_add 0).symm,
          retentiveSwap_seats_succ, hs₃_0]
      rw [subsetShift_none, h1, h2, h3]
    · by_cases hy : y ∈ Set.range a
      · obtain ⟨k, rfl⟩ := hy
        rcases k with _ | _ | m
        · have h1 : retentiveSwap s₁ (some (a 1)) = some (a 0) := by
            rw [← hs₁_1, show (1 : ℕ) = 0 + 1 from rfl, retentiveSwap_seats_succ, hs₁_0]
          rw [subsetShift_some_apply, h1,
            forgetfulSwap_of_notMem s₂ ha0_not_s₂, retentiveSwap_of_notMem s₃ ha0_not_s₃]
        · have h1 : retentiveSwap s₁ (some (a 2)) = none := by
            rw [show some (a 2) = s₁ (2 + 1) from (hs₁_add 0).symm,
              retentiveSwap_seats_succ, hs₁_2]
          have h2 : forgetfulSwap s₂ none = some (a 1) := by
            rw [← hs₂_0, forgetfulSwap_seats, hs₂_1]
          rw [subsetShift_some_apply, h1, h2, retentiveSwap_of_notMem s₃ ha1_not_s₃]
        · have h1 : retentiveSwap s₁ (some (a (m + 3))) = some (a (m + 2)) := by
            have heq : some (a (m + 3)) = s₁ ((3 + m) + 1) := by
              have h := (hs₁_add (m + 1)).symm
              rwa [show 3 + (m + 1) = (3 + m) + 1 by omega] at h
            rw [heq, retentiveSwap_seats_succ, hs₁_add m]
          have h2 : forgetfulSwap s₂ (some (a (m + 2))) = some (a (m + 3)) := by
            rw [← hs₂_add m, forgetfulSwap_seats,
              show 2 + m + 1 = 2 + (m + 1) by omega, hs₂_add (m + 1)]
          have h3 : retentiveSwap s₃ (some (a (m + 3))) = some (a (m + 2)) := by
            have heq : some (a (m + 3)) = s₃ ((1 + m) + 1) := by
              have h := (hs₃_add (m + 1)).symm
              rwa [show 1 + (m + 1) = (1 + m) + 1 by omega] at h
            rw [heq, retentiveSwap_seats_succ, hs₃_add m]
          rw [subsetShift_some_apply, h1, h2, h3]
      · obtain ⟨hy1, hy2, hy3⟩ := hy_out y hy
        rw [subsetShift_some_of_notMem a hy, retentiveSwap_of_notMem s₁ hy1,
          forgetfulSwap_of_notMem s₂ hy2, retentiveSwap_of_notMem s₃ hy3]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map, swapDomain, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ⟨not_false, List.nodup_nil⟩⟩
    · intro h32
      exact ha1_not_s₃ (h32 ▸ ⟨1, hs₂_1⟩)
    · intro h31
      exact ha0_not_s₃ (h31 ▸ ⟨0, hs₁_0⟩)
    · intro h21
      exact ha0_not_s₂ (h21 ▸ ⟨0, hs₁_0⟩)
  · simp only [ValidSwapList, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, ValidChronological, evalSwap, ↓reduceIte, Bool.false_eq_true,
      IsEmpty.forall_iff, true_and, and_true, forall_const]
    rw [range_subsetShift, ← hs₁_0, image_retentiveSwap_compl_sink s₁,
      Set.image_univ, range_forgetfulSwap_eq s₂, hs₂_0, ← hs₃_0]
    exact ⟨fun h => h rfl, fun h => h rfl⟩
  · simp only [evalSwapList_cons, evalSwapList_nil, Function.comp_id, evalSwap, ↓reduceIte,
      Bool.false_eq_true]
    rw [range_subsetShift, ← hs₁_0]
    have hcomp_assoc : (retentiveSwap s₃ ∘ forgetfulSwap s₂ ∘ retentiveSwap s₁) '' {s₁ 0}ᶜ =
        retentiveSwap s₃ '' (forgetfulSwap s₂ '' (retentiveSwap s₁ '' {s₁ 0}ᶜ)) := by
      rw [Set.image_image, Set.image_image]
      rfl
    rw [hcomp_assoc, image_retentiveSwap_compl_sink s₁, Set.image_univ,
      range_forgetfulSwap_eq s₂, hs₂_0, ← hs₃_0, image_retentiveSwap_compl_sink s₃]
  · intro u
    simpa [evalSwapList, evalSwap] using hcomp u
  · intro y hy sw hsw
    obtain ⟨hy1, hy2, hy3⟩ := hy_out y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
    rcases hsw with rfl | rfl | rfl
    · exact hy3
    · exact hy2
    · exact hy1

/-- Lemma 5.1 and Lemma 5.8 (`keeler.tex` lines 1187–1189 and 1264–1277): let $f_0 : \mathbb{N} \to
\mathbb{N}$ be $f_0(n) = n + 1$ (lifted to `Option ℕ` with outsider `none`). Then there exist
retentive swaps $f_1, f_3$ and a forgetful swap $f_2$ on `Option ℕ` with pairwise distinct domains
(and all distinct from $\mathrm{dom}(f_0) = \mathbb{N}$), satisfying the unoccupied-sink
condition at both retentive steps, such that $(f_3 \circ f_2 \circ f_1)(f_0(u)) = u$ for all
$u \in \text{Option }\mathbb{N}$ (in particular $(f_3 \circ f_2 \circ f_1)(\text{some }(n + 1)) =
\text{some } n$). -/
theorem nat_succ_three_step_left_inv :
    let f₀ : Option ℕ → Option ℕ := subsetShift (Function.Embedding.refl ℕ)
    ∃ sw₁ sw₂ sw₃ : InfiniteMachineSwap (Option ℕ),
      sw₁.isRetentive = true ∧
        sw₂.isRetentive = false ∧
        sw₃.isRetentive = true ∧
        ([sw₃, sw₂, sw₁].map swapDomain).Nodup ∧
        (∀ sw ∈ [sw₃, sw₂, sw₁], swapDomain sw ≠ Set.range some) ∧
        ValidSwapList (Set.range f₀) [sw₃, sw₂, sw₁] ∧
        (∀ u : Option ℕ, evalSwap sw₃ (evalSwap sw₂ (evalSwap sw₁ (f₀ u))) = u) ∧
        (∀ n : ℕ, evalSwap sw₃ (evalSwap sw₂ (evalSwap sw₁ (some (n + 1)))) = some n) := by
  dsimp only
  have hnone_sws : ∀ sw ∈ shiftHatSwaps (Function.Embedding.refl ℕ),
      (none : Option ℕ) ∈ swapDomain sw := by
    intro sw hsw
    dsimp only [shiftHatSwaps] at hsw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
    rcases hsw with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  obtain ⟨hret, hnd, hval, _, hcomp, _⟩ :=
    general_shift_three_step_left_inv (Function.Embedding.refl ℕ)
  rcases hsws : shiftHatSwaps (Function.Embedding.refl ℕ) with
      _ | ⟨sw₃, _ | ⟨sw₂, _ | ⟨sw₁, _ | _⟩⟩⟩
  · simp [shiftHatSwaps] at hsws
  · simp [shiftHatSwaps] at hsws
  · simp [shiftHatSwaps] at hsws
  · rw [hsws] at hret hnd hval hcomp hnone_sws
    simp only [List.map, List.cons.injEq, and_true] at hret
    refine ⟨sw₁, sw₂, sw₃, hret.2.2, hret.2.1, hret.1, hnd, ?_, hval, ?_, ?_⟩
    · intro sw hsw hdom_eq
      have hnone_not : (none : Option ℕ) ∉ Set.range (some : ℕ → Option ℕ) := by simp
      exact hnone_not (hdom_eq ▸ hnone_sws sw hsw)
    · intro u
      simpa [evalSwapList] using hcomp u
    · intro n
      have hn : subsetShift (Function.Embedding.refl ℕ) (some n) = some (n + 1) :=
        subsetShift_some_apply (Function.Embedding.refl ℕ) n
      have hcn := hcomp (some n)
      rw [hn] at hcn
      simpa [evalSwapList] using hcn
  · simp [shiftHatSwaps] at hsws

/-- Composition $g_0 \circ \cdots \circ g_{m-1}$ of shifts on a family of subsets `a`
(`keeler.tex` line 1285). -/
@[expose]
noncomputable def composeSubsetShifts {X : Type*} :
    List (ℕ ↪ X) → Option X → Option X
  | [] => id
  | a :: rest => subsetShift a ∘ composeSubsetShifts rest

/-- Corollary 5.9 (`keeler.tex` lines 1284–1292): let $X_1, \dots, X_m$ be countably infinite,
pairwise disjoint subsets of $X$ enumerated by `as : Fin m → (ℕ ↪ X)`, and let
$f = g_1 \circ \cdots \circ g_m$ be the composition of their shifts on `Option X`. Then the
concatenated swap list $\hat{g}_m \circ \cdots \circ \hat{g}_1$ consists of $3m$ forgetful and
retentive swaps with pairwise distinct domains whose composition left-inverts $f$ on all of
`Option X`. -/
theorem disjoint_shifts_left_inv {X : Type*} {m : ℕ} (as : Fin m → (ℕ ↪ X))
    (hdisj : Pairwise fun i j => Disjoint (Set.range (as i)) (Set.range (as j))) :
    let list_a := List.ofFn as
    let f := composeSubsetShifts list_a
    let sws := list_a.reverse.flatMap shiftHatSwaps
    sws.length = 3 * m ∧
      (sws.map swapDomain).Nodup ∧
      (∀ u : Option X, evalSwapList sws (f u) = u) := by
  suffices ∀ (la : List (ℕ ↪ X)),
      la.Pairwise (fun (a b : ℕ ↪ X) => Disjoint (Set.range a) (Set.range b)) →
      let sws := la.reverse.flatMap shiftHatSwaps
      sws.length = 3 * la.length ∧
        (sws.map swapDomain).Nodup ∧
        (∀ u : Option X, evalSwapList sws (composeSubsetShifts la u) = u) ∧
        (∀ sw ∈ sws, ∃ a ∈ la,
          some (a 2) ∈ swapDomain sw ∧
          ∀ y : X, y ∉ Set.range a → some y ∉ swapDomain sw) by
    have hp : (List.ofFn as).Pairwise
        (fun (a b : ℕ ↪ X) => Disjoint (Set.range a) (Set.range b)) := by
      rw [List.pairwise_ofFn]
      exact fun i j hij => hdisj (Fin.ne_of_lt hij)
    obtain ⟨hlen, hnd, hinv, _⟩ := this (List.ofFn as) hp
    rw [List.length_ofFn] at hlen
    exact ⟨hlen, hnd, hinv⟩
  intro la
  induction la with
  | nil =>
    intro _
    exact ⟨rfl, List.nodup_nil, fun _ => rfl, by simp⟩
  | cons a rest ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    obtain ⟨hlen_r, hnd_r, hinv_r, hmem_r⟩ := ih hp.2
    obtain ⟨_, hnd_a, _, _, hinv_a, hout_a⟩ := general_shift_three_step_left_inv a
    have ha2_in : ∀ sw ∈ shiftHatSwaps a, some (a 2) ∈ swapDomain sw := by
      intro sw hsw
      dsimp only [shiftHatSwaps] at hsw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
      rcases hsw with rfl | rfl | rfl
      · rw [swapDomain, mem_range_prependSeats_iff]; exact Or.inr ⟨0, rfl⟩
      · rw [swapDomain, mem_range_prependSeats_iff]; exact Or.inr ⟨0, rfl⟩
      · rw [swapDomain, mem_range_prependSeats_iff]; exact Or.inr ⟨0, rfl⟩
    dsimp only
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h3 : (shiftHatSwaps a).length = 3 := rfl
      simp only [List.length_append, hlen_r, h3, List.length_cons]
      omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_r, hnd_a, ?_⟩
      intro D₁ hD₁ D₂ hD₂ heq
      subst heq
      obtain ⟨sw₁, hsw₁, rfl⟩ := List.mem_map.mp hD₁
      obtain ⟨sw₂, hsw₂, hEq⟩ := List.mem_map.mp hD₂
      obtain ⟨b, hb_mem, _, hb_out⟩ := hmem_r sw₁ hsw₁
      have ha2_not_b : a 2 ∉ Set.range b :=
        Set.disjoint_left.mp (hp.1 b hb_mem) ⟨2, rfl⟩
      have ha2_mem : some (a 2) ∈ swapDomain sw₁ := hEq ▸ ha2_in sw₂ hsw₂
      exact hb_out (a 2) ha2_not_b ha2_mem
    · intro u
      rw [evalSwapList_append, Function.comp_apply, composeSubsetShifts, Function.comp_apply,
        hinv_a]
      exact hinv_r u
    · intro sw hsw
      rcases List.mem_append.mp hsw with hr | ha
      · obtain ⟨b, hb, h1, h2⟩ := hmem_r sw hr
        exact ⟨b, List.mem_cons_of_mem _ hb, h1, h2⟩
      · exact ⟨a, List.mem_cons_self .., ha2_in sw ha, fun y hy => hout_a y hy sw ha⟩

end FiniteDisjointUses

end Papers.arxiv_2311_18080

end
