module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SelfClosingDoor.Basic
public import Papers.arxiv_2302_01225.PSPACEMembership
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Ring

/-!
# Semantic Correctness of the `SelfClosingDoor → BinaryCarefulSync` Reduction

This module defines the two-stage reduction `reduceSCD : SelfClosingDoor.Instance → BinaryPFA`
and proves `I ∈ SelfClosingDoor.Reachability ↔ reduceSCD I ∈ BinaryCarefulSync`:

1. **Stage 1 (`scdAlgPFA`)**: reduces a directed symmetric self-closing door instance `I` with `d`
   doors and `L` locations to careful synchronization of a PFA on `N = L + 2d + 1` states over
   alphabet size `M = 2d + 2` (`rst`, `acc`, and `move(i, b)`).
2. **Stage 2 (`binarizeProdPFA` / `binarizeRows`)**: reduces any `Fin M`-alphabet PFA on `N`
   states to a binary-alphabet (`Bool`) PFA on `N * (M + 1)` states via a saturating counter.

Polynomial-time computability of `reduceSCD` and the resulting `PSPACEComplete` theorem live in
`Papers/arxiv_2302_01225/PSPACE.lean`.

## Main definitions

* `Papers.arxiv_2302_01225.scdLocs`, `scdNumLetters`, `scdRows`, `binarizeRows`, `reduceSCD`:
  explicit table construction for the reduction.

## Main results

* `Papers.arxiv_2302_01225.reduceSCD_correct`: `I ∈ SelfClosingDoor.Reachability ↔
  reduceSCD I ∈ BinaryCarefulSync`.

## References

* V. Vorel, *Subset synchronization and careful synchronization of binary finite automata*,
  Int. J. Found. Comput. Sci. 27 (2016), 557–578.
* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 2, Theorem (`main.tex:146-148`).
-/

public section

namespace Papers.arxiv_2302_01225

open Cslib.Complexity.SelfClosingDoor

/-! ### State-Equivalence Transport and Stage 2 (Binary Alphabet Encoding) -/

private theorem isCarefullySynchronizing_of_equiv {Q₁ Q₂ α : Type*}
    {A₁ : PFA Q₁ α} {A₂ : PFA Q₂ α} (e : Q₁ ≃ Q₂)
    (he : ∀ q a, A₂.tr (e q) a = (A₁.tr q a).map e) :
    A₁.IsCarefullySynchronizing ↔ A₂.IsCarefullySynchronizing := by
  have heval : ∀ w q, A₂.evalFrom (e q) w = (A₁.evalFrom q w).map e := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons a w ih =>
      intro q
      simp only [PFA.evalFrom_cons, he]
      cases h : A₁.tr q a with
      | none => simp
      | some q' => simp [ih]
  constructor
  · rintro ⟨w, qbar, hw⟩
    refine ⟨w, e qbar, fun q₂ => ?_⟩
    have h := heval w (e.symm q₂)
    rw [Equiv.apply_symm_apply, hw (e.symm q₂), Option.map_some] at h
    exact h
  · rintro ⟨w, qbar₂, hw⟩
    refine ⟨w, e.symm qbar₂, fun q₁ => ?_⟩
    have h := heval w q₁
    rw [hw (e q₁)] at h
    cases h1 : A₁.evalFrom q₁ w with
    | none => simp [h1] at h
    | some r =>
      simp only [h1, Option.map_some, Option.some.injEq] at h
      rw [h, Equiv.symm_apply_apply]

/-- Saturating counter step `c ↦ min(c + 1, M)` on `Fin (M + 1)`. -/
private def counterInc {M : ℕ} (c : Fin (M + 1)) : Fin (M + 1) :=
  if h : c.val + 1 < M + 1 then ⟨c.val + 1, h⟩ else ⟨M, Nat.lt_succ_self M⟩

/-- Binary-alphabet PFA on `Q × Fin (M + 1)` simulating a `Fin M`-alphabet PFA `A`. -/
private def binarizeProdPFA {Q : Type*} {M : ℕ} (A : PFA Q (Fin M)) :
    PFA (Q × Fin (M + 1)) Bool where
  tr
    | (q, c), false => some (q, counterInc c)
    | (q, c), true =>
      if h : c.val < M then
        (A.tr q ⟨c.val, h⟩).map fun q' => (q', 0)
      else
        some (q, 0)

private theorem counterInc_iterate_val {M : ℕ} (k : ℕ) (x : Fin (M + 1)) :
    (counterInc^[k] x).val = min (x.val + k) M := by
  induction k generalizing x with
  | zero => simp [Nat.le_of_lt_succ x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold counterInc
    split_ifs with h <;> simp only <;> omega

private theorem counterInc_iterate_eq_last {M : ℕ} (c : Fin (M + 1)) :
    counterInc^[M] c = ⟨M, Nat.lt_succ_self M⟩ := by
  apply Fin.ext
  rw [counterInc_iterate_val]
  simp only
  omega

private theorem counterInc_iterate_zero {M : ℕ} {j : ℕ} (hj : j < M) :
    counterInc^[j] (0 : Fin (M + 1)) = ⟨j, Nat.lt_succ_of_lt hj⟩ := by
  apply Fin.ext
  rw [counterInc_iterate_val]
  simp only [Fin.val_zero]
  omega

private theorem evalFrom_binarizeProd_replicate_false {Q : Type*} {M : ℕ} (A : PFA Q (Fin M))
    (q : Q) (c : Fin (M + 1)) (k : ℕ) :
    (binarizeProdPFA A).evalFrom (q, c) (List.replicate k false) =
      some (q, counterInc^[k] c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, PFA.evalFrom_cons]
    change (binarizeProdPFA A).evalFrom (q, counterInc c) (List.replicate k false) = _
    rw [ih, Function.iterate_succ_apply]

private def extractWord {M : ℕ} : Fin (M + 1) → List Bool → List (Fin M)
  | _, [] => []
  | c, false :: u => extractWord (counterInc c) u
  | c, true :: u =>
    if h : c.val < M then ⟨c.val, h⟩ :: extractWord 0 u else extractWord 0 u

private theorem evalFrom_extractWord {Q : Type*} {M : ℕ} (A : PFA Q (Fin M))
    (u : List Bool) (q r : Q) (c c' : Fin (M + 1))
    (h : (binarizeProdPFA A).evalFrom (q, c) u = some (r, c')) :
    A.evalFrom q (extractWord c u) = some r := by
  induction u generalizing q c with
  | nil =>
    simp only [PFA.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    simp [extractWord, h.1]
  | cons b u ih =>
    cases b
    · simp only [PFA.evalFrom_cons, binarizeProdPFA, Option.bind_some] at h
      exact ih q (counterInc c) h
    · by_cases hc : c.val < M
      · simp only [PFA.evalFrom_cons, binarizeProdPFA, hc, ↓reduceDIte] at h
        simp only [extractWord, hc, ↓reduceDIte, PFA.evalFrom_cons]
        cases htr : A.tr q ⟨c.val, hc⟩ with
        | none => simp [htr] at h
        | some q' =>
          rw [htr, Option.map_some, Option.bind_some] at h
          rw [Option.bind_some]
          exact ih q' 0 h
      · simp only [PFA.evalFrom_cons, binarizeProdPFA, hc, ↓reduceDIte, Option.bind_some] at h
        simp only [extractWord, hc, ↓reduceDIte]
        exact ih q 0 h

private theorem isCarefullySynchronizing_binarizeProd_iff {Q : Type*} {M : ℕ}
    (A : PFA Q (Fin M)) :
    (binarizeProdPFA A).IsCarefullySynchronizing ↔ A.IsCarefullySynchronizing := by
  constructor
  · rintro ⟨u, ⟨qbar, cbar⟩, hu⟩
    refine ⟨extractWord 0 u, qbar, fun q => ?_⟩
    exact evalFrom_extractWord A u q qbar 0 cbar (hu (q, 0))
  · rintro ⟨w, qbar, hw⟩
    let encLetter : Fin M → List Bool := fun a => List.replicate a.val false ++ [true]
    let u : List Bool := List.replicate M false ++ [true] ++ w.flatMap encLetter
    refine ⟨u, (qbar, 0), fun ⟨q, c⟩ => ?_⟩
    have hinit : (binarizeProdPFA A).evalFrom (q, c) (List.replicate M false ++ [true]) =
        some (q, 0) := by
      rw [PFA.evalFrom_append, evalFrom_binarizeProd_replicate_false, Option.bind_some,
        counterInc_iterate_eq_last, PFA.evalFrom_singleton]
      simp [binarizeProdPFA]
    have hsim : ∀ (v : List (Fin M)) (s r : Q),
        A.evalFrom s v = some r →
        (binarizeProdPFA A).evalFrom (s, 0) (v.flatMap encLetter) = some (r, 0) := by
      intro v
      induction v with
      | nil =>
        intro s r h
        simp only [PFA.evalFrom_nil, Option.some.injEq] at h
        simp [h]
      | cons a v ih =>
        intro s r h
        rw [PFA.evalFrom_cons] at h
        cases htr : A.tr s a with
        | none => simp [htr] at h
        | some s' =>
          rw [htr, Option.bind_some] at h
          rw [List.flatMap_cons, PFA.evalFrom_append]
          have h1 : (binarizeProdPFA A).evalFrom (s, 0) (encLetter a) = some (s', 0) := by
            rw [PFA.evalFrom_append, evalFrom_binarizeProd_replicate_false, Option.bind_some,
              counterInc_iterate_zero a.isLt, PFA.evalFrom_singleton]
            simp [binarizeProdPFA, a.isLt, htr]
          rw [h1, Option.bind_some]
          exact ih s' r h
    rw [PFA.evalFrom_append, hinit, Option.bind_some]
    exact hsim w q qbar (hw q)

/-! ### Stage 1: Self-Closing Door Reachability to General-Alphabet PFA -/

/-- List of all location labels appearing in a self-closing door instance `I`. -/
@[expose]
def scdLocs (I : Instance) : List ℕ :=
  I.start :: I.target ::
    I.doors.flatMap fun d => [d.zero.source, d.zero.target, d.one.source, d.one.target]

theorem scdLocs_length (I : Instance) :
    (scdLocs I).length = 2 + 4 * I.doors.length := by
  unfold scdLocs
  have hflat : (I.doors.flatMap fun d =>
      [d.zero.source, d.zero.target, d.one.source, d.one.target]).length = 4 * I.doors.length := by
    induction I.doors with
    | nil => simp
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp only [List.length_cons, hflat]
  omega

private theorem start_mem_scdLocs (I : Instance) : I.start ∈ scdLocs I := by
  simp [scdLocs]

private theorem tunnel_target_mem_scdLocs (I : Instance) (i : Fin I.doors.length) (b : Bool) :
    (I.doors[i].tunnel b).target ∈ scdLocs I := by
  have hd : I.doors[i] ∈ I.doors := List.getElem_mem i.isLt
  simp only [scdLocs, List.mem_cons, List.mem_flatMap]
  right; right
  refine ⟨I.doors[i], hd, ?_⟩
  cases b <;> simp [Door.tunnel]

private theorem scdLocs_getElem_idxOf {I : Instance} {loc : ℕ} (h : loc ∈ scdLocs I) :
    (scdLocs I)[(scdLocs I).idxOf loc]'(List.idxOf_lt_length_of_mem h) = loc :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

/-- State count of the intermediate PFA: `L` locations, `2 * d` door-bit states, and `1` sink. -/
@[expose]
def scdNumStates (I : Instance) : ℕ :=
  (scdLocs I).length + 2 * I.doors.length + 1

/-- Alphabet size of the intermediate PFA: `rst` (`0`), `acc` (`1`), and `move(i, b)`. -/
@[expose]
def scdNumLetters (I : Instance) : ℕ :=
  2 * I.doors.length + 2

/-- Helper producing the transition row for door `j` in bit state `b'`. -/
@[expose]
def scdDoorRow (L d j : ℕ) (initBit b' : Bool) (doorsIdx : List (Door × ℕ)) :
    List (Option ℕ) :=
  some (L + 2 * j + initBit.toNat) :: some (L + 2 * d) ::
    doorsIdx.flatMap fun pi =>
      if b' then
        [ if j == pi.2 then none else some (L + 2 * j + 1),
          if j == pi.2 then some (L + 2 * j) else some (L + 2 * j + 1) ]
      else
        [ if j == pi.2 then some (L + 2 * j + 1) else some (L + 2 * j),
          if j == pi.2 then none else some (L + 2 * j) ]

/-- Transition table of the intermediate `Fin (scdNumLetters I)`-alphabet PFA built from `I`. -/
@[expose]
def scdRows (I : Instance) : List (List (Option ℕ)) :=
  let locs := scdLocs I
  let L := locs.length
  let d := I.doors.length
  let sink := L + 2 * d
  let doorsIdx := I.doors.zipIdx
  let locRows : List (List (Option ℕ)) := locs.map fun locVal =>
    some 0 ::
    (if locVal == I.target then some sink else none) ::
    doorsIdx.flatMap fun p =>
      [ if locVal == p.1.zero.source then some (locs.idxOf p.1.zero.target) else none,
        if locVal == p.1.one.source then some (locs.idxOf p.1.one.target) else none ]
  let doorRows : List (List (Option ℕ)) := doorsIdx.flatMap fun pj =>
    [ scdDoorRow L d pj.2 pj.1.initial false doorsIdx,
      scdDoorRow L d pj.2 pj.1.initial true doorsIdx ]
  let sinkRow : List (Option ℕ) := List.replicate (2 * d + 2) (some sink)
  locRows ++ doorRows ++ [sinkRow]

/-- Binarize an `N × M` transition table `rows` into a `BinaryPFA` on `N * (M + 1)` states. -/
@[expose]
def binarizeRows (M : ℕ) (rows : List (List (Option ℕ))) : BinaryPFA where
  table := rows.zipIdx.flatMap fun pq =>
    (pq.1.zipIdx.map fun pc =>
      (some (pq.2 * (M + 1) + (pc.2 + 1)), pc.1.map fun q' => q' * (M + 1))) ++
    [(some (pq.2 * (M + 1) + M), some (pq.2 * (M + 1)))]

/-- Complete reduction `SelfClosingDoor.Instance → BinaryPFA`. -/
@[expose]
def reduceSCD (I : Instance) : BinaryPFA :=
  binarizeRows (scdNumLetters I) (scdRows I)

/-- Explicit row expansion of `(reduceSCD I).table`. -/
theorem reduceSCD_table_eq (I : Instance) :
    (reduceSCD I).table =
      (scdRows I).zipIdx.flatMap fun pq =>
        (pq.1.zipIdx.map fun pc =>
          (some (pq.2 * (scdNumLetters I + 1) + (pc.2 + 1)),
           pc.1.map fun q' => q' * (scdNumLetters I + 1))) ++
        [(some (pq.2 * (scdNumLetters I + 1) + scdNumLetters I),
          some (pq.2 * (scdNumLetters I + 1)))] := rfl

private theorem length_flatMap_pair {α β : Type*} (l : List α) (f : α → β × β) :
    (l.flatMap fun x => [(f x).1, (f x).2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem getElem_flatMap_pair {α β : Type*} (l : List α) (f : α → β × β)
    (i : ℕ) (b : Bool) (hi : i < l.length) :
    (l.flatMap fun x => [(f x).1, (f x).2])[2 * i + b.toNat]'(by
      rw [length_flatMap_pair]; cases b <;> simp <;> omega) =
      if b then (f l[i]).2 else (f l[i]).1 := by
  induction l generalizing i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons x xs ih =>
    cases i with
    | zero => cases b <;> simp
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hidx : 2 * (i + 1) + b.toNat = (2 * i + b.toNat) + 1 + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih i hi'

private theorem scdDoorRow_length (L d j : ℕ) (initBit b' : Bool) (doorsIdx : List (Door × ℕ)) :
    (scdDoorRow L d j initBit b' doorsIdx).length = 2 * doorsIdx.length + 2 := by
  unfold scdDoorRow
  simp only [List.length_cons]
  cases b'
  · have hl := length_flatMap_pair doorsIdx (fun pi =>
      (if j == pi.2 then some (L + 2 * j + 1) else some (L + 2 * j),
       if j == pi.2 then none else some (L + 2 * j)))
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hl]
  · have hl := length_flatMap_pair doorsIdx (fun pi =>
      (if j == pi.2 then none else some (L + 2 * j + 1),
       if j == pi.2 then some (L + 2 * j) else some (L + 2 * j + 1)))
    simp only [↓reduceIte]
    rw [hl]

private theorem scdRows_length (I : Instance) :
    (scdRows I).length = scdNumStates I := by
  unfold scdRows scdNumStates
  have hd := length_flatMap_pair I.doors.zipIdx (fun pj =>
    (scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial false I.doors.zipIdx,
     scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial true I.doors.zipIdx))
  simp only [List.length_zipIdx] at hd
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [hd]

private theorem scdRows_row_length (I : Instance) {row : List (Option ℕ)}
    (h : row ∈ scdRows I) : row.length = scdNumLetters I := by
  unfold scdRows at h
  unfold scdNumLetters
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at h
  rcases h with (⟨locVal, _, rfl⟩ | ⟨pj, _, hp⟩) | rfl
  · simp only [List.length_cons]
    have hl := length_flatMap_pair I.doors.zipIdx (fun p =>
      (if locVal == p.1.zero.source then some ((scdLocs I).idxOf p.1.zero.target) else none,
       if locVal == p.1.one.source then some ((scdLocs I).idxOf p.1.one.target) else none))
    simp only [List.length_zipIdx] at hl
    rw [hl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rw [scdDoorRow_length] <;> simp
  · simp

private inductive ScdState (I : Instance) : Type
  | loc (k : Fin (scdLocs I).length)
  | door (i : Fin I.doors.length) (b : Bool)
  | sink
  deriving DecidableEq

private inductive ScdSym (I : Instance) : Type
  | rst
  | acc
  | move (i : Fin I.doors.length) (b : Bool)
  deriving DecidableEq

private def scdAlgPFA (I : Instance) : PFA (ScdState I) (ScdSym I) where
  tr
    | .loc _, .rst => some (.loc ⟨0, by rw [scdLocs_length]; omega⟩)
    | .door i _, .rst => some (.door i I.doors[i].initial)
    | .sink, .rst => some .sink
    | .loc k, .acc =>
      if (scdLocs I)[k.val] = I.target then some .sink else none
    | .door _ _, .acc => some .sink
    | .sink, .acc => some .sink
    | .loc k, .move i b =>
      let t := I.doors[i].tunnel b
      if (scdLocs I)[k.val] = t.source then
        some (.loc ⟨(scdLocs I).idxOf t.target,
          List.idxOf_lt_length_of_mem (tunnel_target_mem_scdLocs I i b)⟩)
      else none
    | .door j b', .move i b =>
      if j = i then
        if b' = b then some (.door j (!b)) else none
      else some (.door j b')
    | .sink, .move _ _ => some .sink

private def scdConfigSet (I : Instance) (s : State) (hs : s.location ∈ scdLocs I) :
    Set (ScdState I) :=
  {q | q = .loc ⟨(scdLocs I).idxOf s.location, List.idxOf_lt_length_of_mem hs⟩ ∨
       (∃ i : Fin I.doors.length, q = .door i (s.bits.getD i.val false)) ∨
       q = .sink}

private theorem scdAlgPFA_rst_univ (I : Instance) :
    (scdAlgPFA I).stepSet Set.univ .rst =
      some (scdConfigSet I I.initial (start_mem_scdLocs I)) := by
  rw [PFA.stepSet_eq_some_iff]
  refine ⟨fun q _ => by cases q <;> simp [scdAlgPFA], ?_⟩
  ext q
  simp only [scdConfigSet, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  have hidx0 : (scdLocs I).idxOf I.start = 0 := by simp [scdLocs]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | rfl)
    · refine ⟨.loc ⟨0, by rw [scdLocs_length]; omega⟩, ?_⟩
      simp [scdAlgPFA, Instance.initial, hidx0]
    · refine ⟨.door i false, ?_⟩
      simp [scdAlgPFA, Instance.initial, List.getD_eq_getElem?_getD, i.isLt]
    · exact ⟨.sink, rfl⟩
  · rintro ⟨p, hp⟩
    cases p with
    | loc k =>
      simp only [scdAlgPFA, Option.some.injEq] at hp
      exact Or.inl (by rw [← hp]; simp [Instance.initial, hidx0])
    | door i b =>
      simp only [scdAlgPFA, Option.some.injEq] at hp
      exact Or.inr (Or.inl ⟨i, by
        rw [← hp]
        simp [Instance.initial, List.getD_eq_getElem?_getD, i.isLt]⟩)
    | sink =>
      simp only [scdAlgPFA, Option.some.injEq] at hp
      exact Or.inr (Or.inr hp.symm)

private theorem scdAlgPFA_move_config (I : Instance) (s : State) (hv : s.Valid I.doors)
    (hs : s.location ∈ scdLocs I) (i : Fin I.doors.length) (b : Bool)
    (hloc : s.location = (I.doors[i].tunnel b).source)
    (hbit : s.bits.getD i.val false = b) :
    (scdAlgPFA I).stepSet (scdConfigSet I s hs) (.move i b) =
      some (scdConfigSet I ⟨(I.doors[i].tunnel b).target, s.bits.set i.val (!b)⟩
        (tunnel_target_mem_scdLocs I i b)) := by
  rw [PFA.stepSet_eq_some_iff]
  have hget : (scdLocs I)[(scdLocs I).idxOf s.location]'(List.idxOf_lt_length_of_mem hs) =
      (I.doors[i].tunnel b).source := by
    rw [scdLocs_getElem_idxOf hs, hloc]
  have hbit' : s.bits[i.val]?.getD false = b := by
    rwa [← List.getD_eq_getElem?_getD]
  have hilt : i.val < s.bits.length := hv.symm ▸ i.isLt
  have hbitElem : s.bits[i.val] = b := by
    simpa [hilt] using hbit'
  refine ⟨?_, ?_⟩
  · rintro q (rfl | ⟨j, rfl⟩ | rfl)
    · simp [scdAlgPFA, hget]
    · by_cases hji : j = i
      · subst hji; simp [scdAlgPFA, hbit']
      · simp [scdAlgPFA, hji]
    · rfl
  · ext q
    simp only [scdConfigSet, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨j, rfl⟩ | rfl)
      · refine ⟨.loc ⟨(scdLocs I).idxOf s.location, List.idxOf_lt_length_of_mem hs⟩,
          Or.inl rfl, ?_⟩
        simp [scdAlgPFA, hget]
      · refine ⟨.door j (s.bits.getD j.val false), Or.inr (Or.inl ⟨j, rfl⟩), ?_⟩
        by_cases hji : j = i
        · subst hji
          simp [scdAlgPFA, List.getD_eq_getElem?_getD, hilt, hbitElem]
        · have hjlt : j.val < s.bits.length := hv.symm ▸ j.isLt
          have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          simp [scdAlgPFA, hji, List.getD_eq_getElem?_getD, hjlt, List.getElem_set_ne hne.symm]
      · exact ⟨.sink, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨p, hp, htr⟩
      rcases hp with rfl | ⟨j, rfl⟩ | rfl
      · simp only [scdAlgPFA, hget, ↓reduceIte, Option.some.injEq] at htr
        exact Or.inl htr.symm
      · by_cases hji : j = i
        · subst hji
          simp only [scdAlgPFA, ↓reduceIte, hbit, Option.some.injEq] at htr
          exact Or.inr (Or.inl ⟨j, by
            rw [← htr]
            simp [List.getD_eq_getElem?_getD, hilt]⟩)
        · simp only [scdAlgPFA, hji, ↓reduceIte, Option.some.injEq] at htr
          have hjlt : j.val < s.bits.length := hv.symm ▸ j.isLt
          have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          exact Or.inr (Or.inl ⟨j, by
            rw [← htr]
            simp [List.getD_eq_getElem?_getD, hjlt, List.getElem_set_ne hne.symm]⟩)
      · simp only [scdAlgPFA, Option.some.injEq] at htr
        exact Or.inr (Or.inr htr.symm)

private theorem scdAlgPFA_acc_config (I : Instance) (s : State) (hs : s.location ∈ scdLocs I)
    (hgoal : s.location = I.target) :
    (scdAlgPFA I).stepSet (scdConfigSet I s hs) .acc = some {.sink} := by
  rw [PFA.stepSet_eq_some_iff]
  have hget : (scdLocs I)[(scdLocs I).idxOf s.location]'(List.idxOf_lt_length_of_mem hs) =
      I.target := by
    rw [scdLocs_getElem_idxOf hs, hgoal]
  refine ⟨?_, ?_⟩
  · rintro q (rfl | ⟨j, rfl⟩ | rfl)
    · simp [scdAlgPFA, hget]
    · rfl
    · rfl
  · ext q
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨.sink, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨p, hp, htr⟩
      rcases hp with rfl | ⟨j, rfl⟩ | rfl
      · simp only [scdAlgPFA, hget, ↓reduceIte, Option.some.injEq] at htr
        exact htr.symm
      · simp only [scdAlgPFA, Option.some.injEq] at htr
        exact htr.symm
      · simp only [scdAlgPFA, Option.some.injEq] at htr
        exact htr.symm

private theorem scdAlgPFA_sync_iff (I : Instance) :
    I ∈ Reachability ↔ (scdAlgPFA I).IsCarefullySynchronizing := by
  constructor
  · rintro ⟨s, hr, hgoal⟩
    have hreachWord : ∀ {t : State}, Reachable I.doors I.initial t →
        ∃ (ht : t.location ∈ scdLocs I) (u : List (ScdSym I)),
          (scdAlgPFA I).setAction (scdConfigSet I I.initial (start_mem_scdLocs I)) u =
            some (scdConfigSet I t ht) := by
      intro t ht
      induction ht with
      | refl => exact ⟨start_mem_scdLocs I, [], rfl⟩
      | @tail a b hab hstep ih =>
        obtain ⟨ha, u, hu⟩ := ih
        obtain ⟨havalid, i, hsrc, rfl⟩ := hstep
        refine ⟨tunnel_target_mem_scdLocs I i (a.bits.getD i.val false),
          u ++ [.move i (a.bits.getD i.val false)], ?_⟩
        rw [PFA.setAction_append, hu, Option.bind_some, PFA.setAction_singleton]
        exact scdAlgPFA_move_config I a havalid ha i (a.bits.getD i.val false) hsrc rfl
    obtain ⟨hs, u, hu⟩ := hreachWord hr
    rw [fact1_iff]
    refine ⟨.sink, .rst :: (u ++ [.acc]), ?_⟩
    change (scdAlgPFA I).setAction Set.univ (.rst :: (u ++ [.acc])) = some {.sink}
    rw [PFA.setAction_cons, scdAlgPFA_rst_univ, Option.bind_some, PFA.setAction_append, hu,
      Option.bind_some, PFA.setAction_singleton]
    exact scdAlgPFA_acc_config I s hs hgoal
  · intro hsync
    obtain ⟨qbar, w, hw⟩ := (fact1_iff (scdAlgPFA I)).mp hsync
    change (scdAlgPFA I).setAction Set.univ w = some {qbar} at hw
    have hnoAcc : ∀ (v : List (ScdSym I)), .acc ∉ v →
        ∀ (S : Set (ScdState I)), (scdAlgPFA I).setAction Set.univ v = some S →
          (∃ k, ScdState.loc k ∈ S) ∧
          (∀ i : Fin I.doors.length, ∃ b, ScdState.door i b ∈ S) ∧
          ScdState.sink ∈ S := by
      intro v hv
      induction v using List.reverseRecOn with
      | nil =>
        intro S hS
        simp only [PFA.setAction_nil, Option.some.injEq] at hS
        subst hS
        exact ⟨⟨⟨0, by rw [scdLocs_length]; omega⟩, trivial⟩,
          fun i => ⟨false, trivial⟩, trivial⟩
      | append_singleton v sym ih =>
        intro S hS
        have hv' : .acc ∉ v := fun h => hv (List.mem_append_left _ h)
        have hsym : sym ≠ .acc := fun h => hv (by simp [h])
        rw [PFA.setAction_append] at hS
        cases hmid : (scdAlgPFA I).setAction Set.univ v with
        | none => simp [hmid] at hS
        | some S' =>
          rw [hmid, Option.bind_some, PFA.setAction_singleton] at hS
          obtain ⟨⟨k, hk⟩, hdoors, hsink⟩ := ih hv' S' hmid
          obtain ⟨hdef, rfl⟩ := ((scdAlgPFA I).stepSet_eq_some_iff S' S sym).mp hS
          cases sym with
          | acc => exact (hsym rfl).elim
          | rst =>
            refine ⟨⟨⟨0, by rw [scdLocs_length]; omega⟩, .loc k, hk, rfl⟩,
              fun i => ?_, ⟨.sink, hsink, rfl⟩⟩
            obtain ⟨b, hb⟩ := hdoors i
            exact ⟨I.doors[i].initial, .door i b, hb, rfl⟩
          | move i b =>
            have hkl := hdef (.loc k) hk
            simp only [scdAlgPFA] at hkl
            split_ifs at hkl with hsrc
            · refine ⟨⟨⟨(scdLocs I).idxOf (I.doors[i].tunnel b).target,
                  List.idxOf_lt_length_of_mem (tunnel_target_mem_scdLocs I i b)⟩,
                  .loc k, hk, by simp [scdAlgPFA, hsrc]⟩, fun j => ?_, ⟨.sink, hsink, rfl⟩⟩
              obtain ⟨b', hb'⟩ := hdoors j
              by_cases hji : j = i
              · subst hji
                have hdl := hdef (.door j b') hb'
                simp only [scdAlgPFA, ↓reduceIte] at hdl
                split_ifs at hdl with hbb
                · exact ⟨!b, .door j b', hb', by simp [scdAlgPFA, hbb]⟩
                · simp at hdl
              · exact ⟨b', .door j b', hb', by simp [scdAlgPFA, hji]⟩
            · simp at hkl
    have hmemAcc : .acc ∈ w := by
      by_contra hnot
      obtain ⟨⟨k, hk⟩, _, hsink⟩ := hnoAcc w hnot {qbar} hw
      rw [Set.mem_singleton_iff] at hk hsink
      rw [← hk] at hsink
      cases hsink
    have hsplitAcc : ∀ (l : List (ScdSym I)), .acc ∈ l →
        ∃ u rest, l = u ++ (.acc :: rest) ∧ .acc ∉ u := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons a l ih =>
        intro h
        by_cases ha : a = .acc
        · subst ha; exact ⟨[], l, rfl, by simp⟩
        · have hl : .acc ∈ l := by
            rcases List.mem_cons.mp h with rfl | hl
            · exact (ha rfl).elim
            · exact hl
          obtain ⟨u, rest, rfl, hu⟩ := ih hl
          exact ⟨a :: u, rest, rfl, by simp [Ne.symm ha, hu]⟩
    obtain ⟨u, rest, rfl, huNoAcc⟩ := hsplitAcc w hmemAcc
    rw [PFA.setAction_append] at hw
    cases huAct : (scdAlgPFA I).setAction Set.univ u with
    | none => simp [huAct] at hw
    | some Su =>
      rw [huAct, Option.bind_some, PFA.setAction_cons] at hw
      cases haccAct : (scdAlgPFA I).stepSet Su .acc with
      | none => simp [haccAct] at hw
      | some _ =>
        obtain ⟨haccDef, _⟩ := ((scdAlgPFA I).stepSet_eq_some_iff Su _ .acc).mp haccAct
        by_cases hmemRst : .rst ∈ u
        · have hsplitRst : ∀ (l : List (ScdSym I)), .rst ∈ l →
              ∃ u₁ u₂, l = u₁ ++ (.rst :: u₂) ∧ .rst ∉ u₂ := by
            intro l
            induction l using List.reverseRecOn with
            | nil => intro h; simp at h
            | append_singleton l a ih =>
              intro h
              by_cases ha : a = .rst
              · subst ha; exact ⟨l, [], by simp, by simp⟩
              · have hl : .rst ∈ l := by
                  rcases List.mem_append.mp h with hl | ha'
                  · exact hl
                  · simp only [List.mem_singleton] at ha'
                    exact (ha ha'.symm).elim
                obtain ⟨u₁, u₂, rfl, hu₂⟩ := ih hl
                exact ⟨u₁, u₂ ++ [a], by simp [List.append_assoc], by simp [hu₂, Ne.symm ha]⟩
          obtain ⟨u₁, u₂, rfl, hu₂NoRst⟩ := hsplitRst u hmemRst
          have hu₁NoAcc : .acc ∉ u₁ := fun h => huNoAcc (by simp [h])
          have hu₂NoAcc : .acc ∉ u₂ := fun h => huNoAcc (by simp [h])
          rw [PFA.setAction_append] at huAct
          cases hu₁Act : (scdAlgPFA I).setAction Set.univ u₁ with
          | none => simp [hu₁Act] at huAct
          | some S₁ =>
            rw [hu₁Act, Option.bind_some, PFA.setAction_cons] at huAct
            obtain ⟨⟨k₁, hk₁⟩, hdoors₁, hsink₁⟩ := hnoAcc u₁ hu₁NoAcc S₁ hu₁Act
            have hrstEq : (scdAlgPFA I).stepSet S₁ .rst =
                some (scdConfigSet I I.initial (start_mem_scdLocs I)) := by
              rw [PFA.stepSet_eq_some_iff]
              refine ⟨fun q _ => by cases q <;> simp [scdAlgPFA], ?_⟩
              ext q
              simp only [scdConfigSet, Set.mem_ofPred_eq]
              have hidx0 : (scdLocs I).idxOf I.start = 0 := by simp [scdLocs]
              constructor
              · rintro (rfl | ⟨i, rfl⟩ | rfl)
                · exact ⟨.loc k₁, hk₁, by simp [scdAlgPFA, Instance.initial, hidx0]⟩
                · obtain ⟨b, hb⟩ := hdoors₁ i
                  exact ⟨.door i b, hb, by
                    simp [scdAlgPFA, Instance.initial, List.getD_eq_getElem?_getD, i.isLt]⟩
                · exact ⟨.sink, hsink₁, rfl⟩
              · rintro ⟨p, _, hp⟩
                cases p with
                | loc k =>
                  simp only [scdAlgPFA, Option.some.injEq] at hp
                  exact Or.inl (by rw [← hp]; simp [Instance.initial, hidx0])
                | door i b =>
                  simp only [scdAlgPFA, Option.some.injEq] at hp
                  exact Or.inr (Or.inl ⟨i, by
                    rw [← hp]
                    simp [Instance.initial, List.getD_eq_getElem?_getD, i.isLt]⟩)
                | sink =>
                  simp only [scdAlgPFA, Option.some.injEq] at hp
                  exact Or.inr (Or.inr hp.symm)
            rw [hrstEq, Option.bind_some] at huAct
            have htrace : ∀ (v : List (ScdSym I)) (s : State) (hs : s.location ∈ scdLocs I),
                s.Valid I.doors → Reachable I.doors I.initial s →
                .rst ∉ v → .acc ∉ v →
                ∀ T, (scdAlgPFA I).setAction (scdConfigSet I s hs) v = some T →
                  ∃ (t : State) (ht : t.location ∈ scdLocs I),
                    Reachable I.doors I.initial t ∧ T = scdConfigSet I t ht := by
              intro v
              induction v with
              | nil =>
                intro s hs _ hreach _ _ T hT
                simp only [PFA.setAction_nil, Option.some.injEq] at hT
                exact ⟨s, hs, hreach, hT.symm⟩
              | cons sym v ih =>
                intro s hs hval hreach hnr hna T hT
                have hsymR : sym ≠ .rst := fun h => hnr (by simp [h])
                have hsymA : sym ≠ .acc := fun h => hna (by simp [h])
                cases sym with
                | rst => exact (hsymR rfl).elim
                | acc => exact (hsymA rfl).elim
                | move i b =>
                  rw [PFA.setAction_cons] at hT
                  cases hst : (scdAlgPFA I).stepSet (scdConfigSet I s hs) (.move i b) with
                  | none => simp [hst] at hT
                  | some Snext =>
                    rw [hst, Option.bind_some] at hT
                    obtain ⟨hdefm, _⟩ :=
                      ((scdAlgPFA I).stepSet_eq_some_iff _ Snext (.move i b)).mp hst
                    have hlocDef := hdefm (.loc ⟨(scdLocs I).idxOf s.location,
                      List.idxOf_lt_length_of_mem hs⟩) (Or.inl rfl)
                    have hdoorDef := hdefm (.door i (s.bits.getD i.val false))
                      (Or.inr (Or.inl ⟨i, rfl⟩))
                    have hlocEq : s.location = (I.doors[i].tunnel b).source := by
                      simp only [scdAlgPFA, scdLocs_getElem_idxOf hs] at hlocDef
                      split_ifs at hlocDef with h
                      · exact h
                      · simp at hlocDef
                    have hbitEq : s.bits.getD i.val false = b := by
                      simp only [scdAlgPFA, ↓reduceIte] at hdoorDef
                      split_ifs at hdoorDef with h
                      · exact h
                      · simp at hdoorDef
                    have hstepEq := scdAlgPFA_move_config I s hval hs i b hlocEq hbitEq
                    rw [hstepEq] at hst
                    injection hst with hSeq
                    subst hSeq
                    let s' : State := ⟨(I.doors[i].tunnel b).target, s.bits.set i.val (!b)⟩
                    have hstep : Step I.doors s s' := by
                      refine ⟨hval, i, ?_, ?_⟩
                      · rw [hbitEq]; exact hlocEq
                      · dsimp only [s']; rw [hbitEq]
                    exact ih s' (tunnel_target_mem_scdLocs I i b) hstep.valid_target
                      (hreach.tail hstep)
                      (fun h => hnr (List.mem_cons_of_mem _ h))
                      (fun h => hna (List.mem_cons_of_mem _ h)) T hT
            obtain ⟨t, ht, hreach, rfl⟩ := htrace u₂ I.initial (start_mem_scdLocs I)
              (Instance.initial_valid I) .refl hu₂NoRst hu₂NoAcc Su huAct
            have haccLoc := haccDef (.loc ⟨(scdLocs I).idxOf t.location,
              List.idxOf_lt_length_of_mem ht⟩) (Or.inl rfl)
            simp only [scdAlgPFA, scdLocs_getElem_idxOf ht] at haccLoc
            split_ifs at haccLoc with hgoal
            · exact ⟨t, hreach, hgoal⟩
            · simp at haccLoc
        · cases u with
          | nil =>
            simp only [PFA.setAction_nil, Option.some.injEq] at huAct
            subst huAct
            have hloc0 := haccDef (.loc ⟨0, by rw [scdLocs_length]; omega⟩) trivial
            simp only [scdAlgPFA] at hloc0
            split_ifs at hloc0 with hgoal
            · have hstart : (scdLocs I)[0]'(by rw [scdLocs_length]; omega) = I.start := rfl
              rw [hstart] at hgoal
              exact ⟨I.initial, .refl, hgoal⟩
            · simp at hloc0
          | cons sym u' =>
            have hsymR : sym ≠ .rst := fun h => hmemRst (by simp [h])
            have hsymA : sym ≠ .acc := fun h => huNoAcc (by simp [h])
            cases sym with
            | rst => exact (hsymR rfl).elim
            | acc => exact (hsymA rfl).elim
            | move i b =>
              rw [PFA.setAction_cons] at huAct
              cases hst : (scdAlgPFA I).stepSet Set.univ (.move i b) with
              | none => simp [hst] at huAct
              | some S' =>
                obtain ⟨hdefm, _⟩ :=
                  ((scdAlgPFA I).stepSet_eq_some_iff Set.univ S' (.move i b)).mp hst
                have hbad := hdefm (.door i (!b)) trivial
                simp [scdAlgPFA] at hbad

/-! ### Explicit Table Equivalence (`scdAlgPFA` ↔ `reduceSCD`) -/

private theorem list_getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private theorem list_getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by
  subst h; rfl

private def scdStateEquiv (I : Instance) : ScdState I ≃ Fin (scdNumStates I) where
  toFun
    | .loc k => ⟨k.val, by unfold scdNumStates; omega⟩
    | .door i b => ⟨(scdLocs I).length + 2 * i.val + b.toNat, by
        unfold scdNumStates; cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
    | .sink => ⟨(scdLocs I).length + 2 * I.doors.length, by unfold scdNumStates; omega⟩
  invFun idx :=
    let L := (scdLocs I).length
    let d := I.doors.length
    if h1 : idx.val < L then
      .loc ⟨idx.val, h1⟩
    else if h2 : idx.val < L + 2 * d then
      .door ⟨(idx.val - L) / 2, by omega⟩ (decide ((idx.val - L) % 2 = 1))
    else
      .sink
  left_inv q := by
    cases q with
    | loc k => simp [k.isLt]
    | door i b =>
      have h1 : ¬ ((scdLocs I).length + 2 * i.val + b.toNat < (scdLocs I).length) := by omega
      have h2 : (scdLocs I).length + 2 * i.val + b.toNat <
          (scdLocs I).length + 2 * I.doors.length := by cases b <;> simp; omega
      simp only [h1, ↓reduceDIte, h2]
      cases b
      · simp only [Bool.toNat_false, Nat.add_zero, Nat.add_sub_cancel_left]
        congr 1
        · apply Fin.ext; dsimp; omega
        · simp [decide_eq_false]
      · simp only [Bool.toNat_true, Nat.add_assoc, Nat.add_sub_cancel_left]
        congr 1
        · apply Fin.ext; dsimp; omega
        · simp [show (2 * i.val + 1) % 2 = 1 by omega]
    | sink =>
      have h1 : ¬ ((scdLocs I).length + 2 * I.doors.length < (scdLocs I).length) := by omega
      have h2 : ¬ ((scdLocs I).length + 2 * I.doors.length <
          (scdLocs I).length + 2 * I.doors.length) := by omega
      simp [h1]
  right_inv idx := by
    apply Fin.ext
    dsimp only
    split_ifs with h1 h2
    · rfl
    · have hmod := Nat.div_add_mod (idx.val - (scdLocs I).length) 2
      have hlt2 : (idx.val - (scdLocs I).length) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hm : (idx.val - (scdLocs I).length) % 2 with
      | zero => simp; omega
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp; omega
    · have hlt : idx.val < (scdLocs I).length + 2 * I.doors.length + 1 := idx.isLt
      dsimp only
      omega

private def scdSymEquiv (I : Instance) : ScdSym I ≃ Fin (scdNumLetters I) where
  toFun
    | .rst => ⟨0, by unfold scdNumLetters; omega⟩
    | .acc => ⟨1, by unfold scdNumLetters; omega⟩
    | .move i b => ⟨2 + 2 * i.val + b.toNat, by unfold scdNumLetters; cases b <;> simp <;> omega⟩
  invFun a :=
    if h0 : a.val = 0 then .rst
    else if h1 : a.val = 1 then .acc
    else .move ⟨(a.val - 2) / 2, by have := a.isLt; unfold scdNumLetters at this; omega⟩
      (decide ((a.val - 2) % 2 = 1))
  left_inv sym := by
    cases sym with
    | rst => simp
    | acc => simp
    | move i b =>
      have h0 : 2 + 2 * i.val + b.toNat ≠ 0 := by omega
      have h1 : 2 + 2 * i.val + b.toNat ≠ 1 := by omega
      simp only [h0, ↓reduceDIte, h1]
      cases b
      · simp only [Bool.toNat_false, Nat.add_zero, Nat.add_sub_cancel_left]
        congr 1
        · apply Fin.ext; dsimp; omega
        · simp [decide_eq_false]
      · simp only [Bool.toNat_true, Nat.add_assoc, Nat.add_sub_cancel_left]
        congr 1
        · apply Fin.ext; dsimp; omega
        · simp [show (2 * i.val + 1) % 2 = 1 by omega]
  right_inv a := by
    apply Fin.ext
    dsimp only
    split_ifs with h0 h1
    · exact h0.symm
    · exact h1.symm
    · have hmod := Nat.div_add_mod (a.val - 2) 2
      have hlt2 : (a.val - 2) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hm : (a.val - 2) % 2 with
      | zero => simp; omega
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp; omega

private theorem scdRows_getElem_eq (I : Instance) (q : ScdState I) (sym : ScdSym I) :
    ((scdRows I)[(scdStateEquiv I q).val]'(by rw [scdRows_length]; exact (scdStateEquiv I q).isLt))[
        (scdSymEquiv I sym).val]'(by
          rw [scdRows_row_length I (List.getElem_mem _)]; exact (scdSymEquiv I sym).isLt) =
      ((scdAlgPFA I).tr q sym).map (fun q' => (scdStateEquiv I q').val) := by
  let L := (scdLocs I).length
  let d := I.doors.length
  let sink := L + 2 * d
  have hdlen : (I.doors.zipIdx.flatMap fun pj =>
      [scdDoorRow L d pj.2 pj.1.initial false I.doors.zipIdx,
       scdDoorRow L d pj.2 pj.1.initial true I.doors.zipIdx]).length = 2 * d := by
    have h := length_flatMap_pair I.doors.zipIdx (fun pj =>
      (scdDoorRow L d pj.2 pj.1.initial false I.doors.zipIdx,
       scdDoorRow L d pj.2 pj.1.initial true I.doors.zipIdx))
    simpa [List.length_zipIdx, d] using h
  have hlocRow : ∀ (k : Fin L),
      (scdRows I)[k.val]'(by rw [scdRows_length]; unfold scdNumStates; omega) =
        some 0 ::
        (if (scdLocs I)[k.val] == I.target then some sink else none) ::
        I.doors.zipIdx.flatMap fun p =>
          [ if (scdLocs I)[k.val] == p.1.zero.source then some ((scdLocs I).idxOf p.1.zero.target)
              else none,
            if (scdLocs I)[k.val] == p.1.one.source then some ((scdLocs I).idxOf p.1.one.target)
              else none ] := by
    intro k
    unfold scdRows
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega)]
    rw [List.getElem_append_left (by simp only [List.length_map]; exact k.isLt)]
    simp [L, d, sink]
  have hdoorRow : ∀ (j : Fin d) (b' : Bool),
      (scdRows I)[L + 2 * j.val + b'.toNat]'(by
        rw [scdRows_length]; unfold scdNumStates; cases b' <;> simp <;> omega) =
        scdDoorRow L d j.val I.doors[j.val].initial b' I.doors.zipIdx := by
    intro j b'
    unfold scdRows
    rw [List.getElem_append_left (by
      simp only [List.length_append, List.length_map]
      rw [show (I.doors.zipIdx.flatMap fun pj =>
        [scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial false I.doors.zipIdx,
         scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial true I.doors.zipIdx]).length
        = 2 * d from hdlen]
      cases b' <;> simp <;> omega)]
    rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
    have hidx : L + 2 * j.val + b'.toNat - (scdLocs I).length = 2 * j.val + b'.toNat := by
      dsimp only [L]; omega
    simp only [List.length_map, hidx]
    have hg := getElem_flatMap_pair I.doors.zipIdx (fun pj =>
      (scdDoorRow L d pj.2 pj.1.initial false I.doors.zipIdx,
       scdDoorRow L d pj.2 pj.1.initial true I.doors.zipIdx))
      j.val b' (by simp [d, j.isLt])
    rw [hg]
    have hzipj : I.doors.zipIdx[j.val]'(by rw [List.length_zipIdx]; exact j.isLt) =
        (I.doors[j.val], j.val) := by simp
    rw [hzipj]
    cases b' <;> rfl
  have hsinkRow :
      (scdRows I)[sink]'(by rw [scdRows_length]; unfold scdNumStates; omega) =
        List.replicate (2 * d + 2) (some sink) := by
    unfold scdRows
    rw [List.getElem_append_right (by
      simp only [List.length_append, List.length_map]
      rw [show (I.doors.zipIdx.flatMap fun pj =>
        [scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial false I.doors.zipIdx,
         scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial true I.doors.zipIdx]).length
        = 2 * d from hdlen])]
    simp [L, d, sink]
  cases q with
  | loc k =>
    simp only [scdStateEquiv, Equiv.coe_fn_mk]
    rw [list_getElem_congr_list (hlocRow k)]
    cases sym with
    | rst => simp [scdSymEquiv, scdAlgPFA]
    | acc =>
      simp only [scdSymEquiv, Equiv.coe_fn_mk, List.getElem_cons_succ, List.getElem_cons_zero,
        scdAlgPFA, beq_iff_eq]
      split_ifs <;> rfl
    | move i b =>
      simp only [scdSymEquiv, Equiv.coe_fn_mk, scdAlgPFA]
      have hidx : 2 + 2 * i.val + b.toNat = (2 * i.val + b.toNat) + 1 + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
      rw [getElem_flatMap_pair I.doors.zipIdx (fun p =>
        (if (scdLocs I)[k.val] == p.1.zero.source then some ((scdLocs I).idxOf p.1.zero.target)
          else none,
         if (scdLocs I)[k.val] == p.1.one.source then some ((scdLocs I).idxOf p.1.one.target)
          else none)) i.val b (by simp [i.isLt])]
      have hzipi : I.doors.zipIdx[i.val]'(by simp [i.isLt]) = (I.doors[i.val], i.val) := by simp
      rw [hzipi]
      cases b <;> simp [Door.tunnel]
  | door j b' =>
    simp only [scdStateEquiv, Equiv.coe_fn_mk]
    rw [list_getElem_congr_list (hdoorRow j b')]
    unfold scdDoorRow
    cases sym with
    | rst => simp [scdSymEquiv, scdAlgPFA, L]
    | acc => simp [scdSymEquiv, scdAlgPFA, L, d]
    | move i b =>
      simp only [scdSymEquiv, Equiv.coe_fn_mk, scdAlgPFA]
      have hidx : 2 + 2 * i.val + b.toNat = (2 * i.val + b.toNat) + 1 + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
      cases b' with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [getElem_flatMap_pair I.doors.zipIdx (fun pi =>
          (if j.val == pi.2 then some (L + 2 * j.val + 1) else some (L + 2 * j.val),
           if j.val == pi.2 then none else some (L + 2 * j.val))) i.val b (by simp [i.isLt])]
        have hzipi : I.doors.zipIdx[i.val]'(by simp [i.isLt]) = (I.doors[i.val], i.val) := by simp
        rw [hzipi]
        by_cases hji : j = i
        · subst hji; cases b <;> simp [L]
        · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          cases b <;> simp [hji, hne, L]
      | true =>
        simp only [↓reduceIte]
        rw [getElem_flatMap_pair I.doors.zipIdx (fun pi =>
          (if j.val == pi.2 then none else some (L + 2 * j.val + 1),
           if j.val == pi.2 then some (L + 2 * j.val) else some (L + 2 * j.val + 1)))
          i.val b (by simp [i.isLt])]
        have hzipi : I.doors.zipIdx[i.val]'(by simp [i.isLt]) = (I.doors[i.val], i.val) := by simp
        rw [hzipi]
        by_cases hji : j = i
        · subst hji; cases b <;> simp [L]
        · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          cases b <;> simp [hji, hne, L]
  | sink =>
    simp only [scdStateEquiv, Equiv.coe_fn_mk]
    rw [list_getElem_congr_list hsinkRow]
    rw [List.getElem_replicate]
    cases sym <;> simp [scdAlgPFA, sink, L, d]

private theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (hp : p ∈ l.zipIdx) :
    p.1 ∈ l := by
  rw [List.mem_zipIdx_iff_getElem?] at hp
  exact List.mem_of_getElem? hp

private theorem binarizeRows_length (M : ℕ) (rows : List (List (Option ℕ)))
    (hrows : ∀ row ∈ rows, row.length = M) :
    (binarizeRows M rows).table.length = rows.length * (M + 1) := by
  unfold binarizeRows
  have hgen : ∀ (l : List (List (Option ℕ) × ℕ)),
      (∀ p ∈ l, p.1.length = M) →
      (l.flatMap fun pq =>
        (pq.1.zipIdx.map fun pc =>
          (some (pq.2 * (M + 1) + (pc.2 + 1)), pc.1.map fun q' => q' * (M + 1))) ++
        [(some (pq.2 * (M + 1) + M), some (pq.2 * (M + 1)))]).length = l.length * (M + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons pq l ih =>
      intro hl
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_zipIdx,
        List.length_cons, List.length_nil]
      rw [hl pq (by simp), ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
      ring
  rw [hgen rows.zipIdx (fun p hp => hrows p.1 (mem_of_mem_zipIdx hp))]
  simp

private theorem binarizeRows_getElem (M : ℕ) (rows : List (List (Option ℕ)))
    (hrows : ∀ row ∈ rows, row.length = M)
    (q : ℕ) (hq : q < rows.length) (c : ℕ) (hc : c < M + 1) :
    (binarizeRows M rows).table[q * (M + 1) + c]'(by
      rw [binarizeRows_length M rows hrows]
      calc q * (M + 1) + c < q * (M + 1) + (M + 1) := Nat.add_lt_add_left hc _
        _ = (q + 1) * (M + 1) := by ring
        _ ≤ rows.length * (M + 1) := Nat.mul_le_mul_right _ hq) =
    if hcm : c < M then
      (some (q * (M + 1) + (c + 1)),
        (rows[q][c]'(by rw [hrows rows[q] (List.getElem_mem hq)]; exact hcm)).map
          fun q' => q' * (M + 1))
    else
      (some (q * (M + 1) + M), some (q * (M + 1))) := by
  unfold binarizeRows
  have hgen : ∀ (l : List (List (Option ℕ) × ℕ)) (i : ℕ) (hi : i < l.length)
      (hl : ∀ p ∈ l, p.1.length = M),
      (l.flatMap fun pq =>
        (pq.1.zipIdx.map fun pc =>
          (some (pq.2 * (M + 1) + (pc.2 + 1)), pc.1.map fun q' => q' * (M + 1))) ++
        [(some (pq.2 * (M + 1) + M), some (pq.2 * (M + 1)))])[i * (M + 1) + c]'(by
          have hlen : ∀ (k : List (List (Option ℕ) × ℕ)), (∀ p ∈ k, p.1.length = M) →
              (k.flatMap fun pq =>
                (pq.1.zipIdx.map fun pc =>
                  (some (pq.2 * (M + 1) + (pc.2 + 1)), pc.1.map fun q' => q' * (M + 1))) ++
                [(some (pq.2 * (M + 1) + M), some (pq.2 * (M + 1)))]).length =
                k.length * (M + 1) := by
            intro k
            induction k with
            | nil => intro _; simp
            | cons p k ihk =>
              intro hk
              simp only [List.flatMap_cons, List.length_append, List.length_map,
                List.length_zipIdx, List.length_cons, List.length_nil]
              rw [hk p (by simp), ihk (fun x hx => hk x (List.mem_cons_of_mem _ hx))]
              ring
          rw [hlen l hl]
          calc i * (M + 1) + c < i * (M + 1) + (M + 1) := Nat.add_lt_add_left hc _
            _ = (i + 1) * (M + 1) := by ring
            _ ≤ l.length * (M + 1) := Nat.mul_le_mul_right _ hi) =
      if hcm : c < M then
        (some (l[i].2 * (M + 1) + (c + 1)),
          (l[i].1[c]'(by rw [hl l[i] (List.getElem_mem hi)]; exact hcm)).map
            fun q' => q' * (M + 1))
      else
        (some (l[i].2 * (M + 1) + M), some (l[i].2 * (M + 1))) := by
    intro l
    induction l with
    | nil => intro i hi _; exact (Nat.not_lt_zero i hi).elim
    | cons pq l ih =>
      intro i hi hl
      have hpq : pq.1.length = M := hl pq (by simp)
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        by_cases hcm : c < M
        · rw [List.getElem_append_left (by simp [hpq]; omega)]
          rw [List.getElem_append_left (by simp [hpq, hcm])]
          simp [hcm]
        · rw [List.getElem_append_left (by simp [hpq]; omega)]
          rw [List.getElem_append_right (by simp [hpq]; omega)]
          have hcM : c = M := by omega
          simp [hpq, hcM]
      | succ i =>
        have hi' : i < l.length := by simpa using hi
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by
          simp only [List.length_append, List.length_map, List.length_zipIdx, List.length_cons,
            List.length_nil, hpq]
          ring_nf; omega)]
        have hsub : (i + 1) * (M + 1) + c -
            ((pq.1.zipIdx.map fun pc =>
              (some (pq.2 * (M + 1) + (pc.2 + 1)), pc.1.map fun q' => q' * (M + 1))) ++
              [(some (pq.2 * (M + 1) + M), some (pq.2 * (M + 1)))]).length =
            i * (M + 1) + c := by
          simp only [List.length_append, List.length_map, List.length_zipIdx, List.length_cons,
            List.length_nil, hpq]
          ring_nf
          omega
        simp only [hsub]
        exact ih i hi' (fun p hp => hl p (List.mem_cons_of_mem _ hp))
  have hres := hgen rows.zipIdx q (by simp [hq])
    (fun p hp => hrows p.1 (mem_of_mem_zipIdx hp))
  have hzipq : rows.zipIdx[q]'(by simp [hq]) = (rows[q], q) := by simp
  simpa only [hzipq] using hres

/-- Semantic correctness of `reduceSCD`: `I ∈ Reachability ↔ reduceSCD I ∈ BinaryCarefulSync`. -/
theorem reduceSCD_correct (I : Instance) :
    I ∈ Reachability ↔ reduceSCD I ∈ BinaryCarefulSync := by
  let N := scdNumStates I
  let M := scdNumLetters I
  have hlen : (reduceSCD I).table.length = N * (M + 1) := by
    rw [reduceSCD, binarizeRows_length M (scdRows I) (fun _ h => scdRows_row_length I h),
      scdRows_length]
  let A_fin : PFA (ScdState I) (Fin M) := ⟨fun q a => (scdAlgPFA I).tr q ((scdSymEquiv I).symm a)⟩
  have hsymSync : (scdAlgPFA I).IsCarefullySynchronizing ↔ A_fin.IsCarefullySynchronizing := by
    have heval : ∀ (w : List (ScdSym I)) (q : ScdState I),
        A_fin.evalFrom q (w.map (scdSymEquiv I)) = (scdAlgPFA I).evalFrom q w := by
      intro w
      induction w with
      | nil => intro q; rfl
      | cons s w ih =>
        intro q
        rw [List.map_cons, PFA.evalFrom_cons, PFA.evalFrom_cons]
        have hstep : A_fin.tr q (scdSymEquiv I s) = (scdAlgPFA I).tr q s := by
          simp [A_fin]
        rw [hstep]
        cases (scdAlgPFA I).tr q s with
        | none => rfl
        | some q' => exact ih q'
    have heval' : ∀ (w : List (Fin M)) (q : ScdState I),
        (scdAlgPFA I).evalFrom q (w.map (scdSymEquiv I).symm) = A_fin.evalFrom q w := by
      intro w
      induction w with
      | nil => intro q; rfl
      | cons a w ih =>
        intro q
        rw [List.map_cons, PFA.evalFrom_cons, PFA.evalFrom_cons]
        have hstep : (scdAlgPFA I).tr q ((scdSymEquiv I).symm a) = A_fin.tr q a := rfl
        rw [hstep]
        cases A_fin.tr q a with
        | none => rfl
        | some q' => exact ih q'
    constructor
    · rintro ⟨w, qbar, hw⟩
      exact ⟨w.map (scdSymEquiv I), qbar, fun q => (heval w q).trans (hw q)⟩
    · rintro ⟨w, qbar, hw⟩
      exact ⟨w.map (scdSymEquiv I).symm, qbar, fun q => (heval' w q).trans (hw q)⟩
  let eProd : ScdState I × Fin (M + 1) ≃ Fin (reduceSCD I).table.length :=
    ((scdStateEquiv I).prodCongr (Equiv.refl (Fin (M + 1)))).trans
      (finProdFinEquiv.trans (Fin.castOrderIso hlen.symm).toEquiv)
  have heProdVal : ∀ (q : ScdState I) (c : Fin (M + 1)),
      (eProd (q, c)).val = (scdStateEquiv I q).val * (M + 1) + c.val := by
    intro q c
    simp only [eProd, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, finProdFinEquiv,
      Equiv.coe_fn_mk]
    ring
  have htrEquiv : ∀ (p : ScdState I × Fin (M + 1)) (b : Bool),
      (reduceSCD I).toPFA.tr (eProd p) b = ((binarizeProdPFA A_fin).tr p b).map eProd := by
    rintro ⟨q, c⟩ b
    rw [BinaryPFA.toPFA_tr_eq]
    have hqlt : (scdStateEquiv I q).val < (scdRows I).length := by
      rw [scdRows_length]; exact (scdStateEquiv I q).isLt
    have hget := binarizeRows_getElem M (scdRows I) (fun _ h => scdRows_row_length I h)
      (scdStateEquiv I q).val hqlt c.val c.isLt
    have hidx : (eProd (q, c)).val = (scdStateEquiv I q).val * (M + 1) + c.val := heProdVal q c
    have htab : (reduceSCD I).table[(eProd (q, c)).val] =
        (binarizeRows M (scdRows I)).table[(scdStateEquiv I q).val * (M + 1) + c.val]'(by
          rw [← hidx]; exact (eProd (q, c)).isLt) := by
      change (binarizeRows M (scdRows I)).table[(eProd (q, c)).val] = _
      exact list_getElem_congr_idx hidx _
    rw [htab, hget]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, binarizeProdPFA, Option.map_some]
      by_cases hcm : c.val < M
      · have hinc : (counterInc c).val = c.val + 1 := by
          unfold counterInc; simp [show c.val + 1 < M + 1 by omega]
        have hlt : (scdStateEquiv I q).val * (M + 1) + (c.val + 1) <
            (reduceSCD I).table.length := by
          have := (eProd (q, counterInc c)).isLt
          rwa [heProdVal, hinc] at this
        simp only [hcm, ↓reduceDIte, hlt, Option.some.injEq]
        apply Fin.ext
        simp [heProdVal, hinc]
      · have hinc : (counterInc c).val = M := by
          unfold counterInc; simp [show ¬(c.val + 1 < M + 1) by omega]
        have hlt : (scdStateEquiv I q).val * (M + 1) + M < (reduceSCD I).table.length := by
          have := (eProd (q, counterInc c)).isLt
          rwa [heProdVal, hinc] at this
        simp only [hcm, ↓reduceDIte, hlt, Option.some.injEq]
        apply Fin.ext
        simp [heProdVal, hinc]
    | true =>
      simp only [↓reduceIte, binarizeProdPFA]
      by_cases hcm : c.val < M
      · simp only [hcm, ↓reduceDIte]
        have hsym : scdSymEquiv I ((scdSymEquiv I).symm ⟨c.val, hcm⟩) = ⟨c.val, hcm⟩ :=
          Equiv.apply_symm_apply _ _
        have hrow := scdRows_getElem_eq I q ((scdSymEquiv I).symm ⟨c.val, hcm⟩)
        simp only [hsym] at hrow
        have hclt : c.val < (scdRows I)[(scdStateEquiv I q).val].length := by
          rw [scdRows_row_length I (List.getElem_mem hqlt)]; exact hcm
        change (match ((scdRows I)[(scdStateEquiv I q).val][c.val]'hclt).map
            (fun q' => q' * (M + 1)) with
          | none => none
          | some j => if h : j < (reduceSCD I).table.length then some ⟨j, h⟩ else none) =
          (((scdAlgPFA I).tr q ((scdSymEquiv I).symm ⟨c.val, hcm⟩)).map
            fun q' => (q', (0 : Fin (M + 1)))).map eProd
        rw [hrow]
        cases htr : (scdAlgPFA I).tr q ((scdSymEquiv I).symm ⟨c.val, hcm⟩) with
        | none => rfl
        | some q' =>
          have hlt : (scdStateEquiv I q').val * (M + 1) < (reduceSCD I).table.length := by
            have := (eProd (q', 0)).isLt
            simpa [heProdVal] using this
          simp only [Option.map_some, hlt, ↓reduceDIte, Option.some.injEq]
          apply Fin.ext
          simp [heProdVal]
      · have hlt : (scdStateEquiv I q).val * (M + 1) < (reduceSCD I).table.length := by
          have := (eProd (q, 0)).isLt
          simpa [heProdVal] using this
        simp only [hcm, ↓reduceDIte, hlt, Option.map_some, Option.some.injEq]
        apply Fin.ext
        simp [heProdVal]
  rw [scdAlgPFA_sync_iff, hsymSync, ← isCarefullySynchronizing_binarizeProd_iff A_fin]
  exact isCarefullySynchronizing_of_equiv eProd htrEquiv

end Papers.arxiv_2302_01225
