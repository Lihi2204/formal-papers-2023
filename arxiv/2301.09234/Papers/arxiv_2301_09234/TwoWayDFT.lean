module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Way Deterministic Finite Transducers (2DFTs) and Regular Functions with Origins

This module defines total deterministic two-way finite transducers (2DFTs) with left and right
endmarkers and origin semantics (`TwoWayDFT`), together with `SimpleDFA`, `Prefix2DFT`, and
`Lookahead2DFT`, corresponding to Section 3 of Kiefer, Nguyễn, and Pradic (`arXiv:2301.09234`).

## Main definitions

* `Papers.arxiv_2301_09234.TwoWayDFT`: deterministic two-way finite transducer with endmarkers
  and origin-tracked outputs (mapping `[]` to `[]`).
* `Papers.arxiv_2301_09234.IsRegularOriginFun`, `Papers.arxiv_2301_09234.IsRegularFun`,
  `Papers.arxiv_2301_09234.IsRegularImage`: regular functions with origins, regular
  string-to-string functions, and regular images.
* `Papers.arxiv_2301_09234.SimpleDFA`, `Papers.arxiv_2301_09234.Prefix2DFT`,
  `Papers.arxiv_2301_09234.Lookahead2DFT`: regular lookahead transducers.

## Main results

* `Papers.arxiv_2301_09234.TwoWayDFT.evalOrigin_length_le`: linear growth bound for halting
  2DFTs.
* `Papers.arxiv_2301_09234.Lookahead2DFT.exists_twoWayDFT_of_reverse`: reversal symmetry of
  2DFTs preserving origins up to `Fin.rev`.
-/

public section

namespace Papers.arxiv_2301_09234

/-- Head movement directions of a two-way transducer. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Action of a two-way transducer on an endmarker (no output is emitted on endmarkers). -/
inductive StepEnd (Q : Type*) where
  | halt
  | step (next : Q) (dir : Move)
  deriving DecidableEq

/-- Action of a two-way transducer on an interior input letter. -/
inductive StepAction (Q Δ : Type*) where
  | halt
  | step (next : Q) (dir : Move) (out : List Δ)
  deriving DecidableEq

/-- A deterministic two-way finite transducer (2DFT) with left and right endmarkers.
Outputs are emitted only at interior input positions, so every output letter carries a canonical
origin in `Fin w.length` and the empty word `[]` always maps to `[]`. -/
structure TwoWayDFT (Q Γ Δ : Type*) where
  /-- Initial control state (head starts at the left endmarker, position `0`). -/
  start : Q
  /-- Transition on the left endmarker `⊢` (position `0`). -/
  deltaLeft : Q → StepEnd Q
  /-- Transition on an interior input symbol at position `i + 1`. -/
  deltaSym : Q → Γ → StepAction Q Δ
  /-- Transition on the right endmarker `⊣` (position `w.length + 1`). -/
  deltaRight : Q → StepEnd Q

/-- Move a tape position `p : Fin (n + 2)` in direction `m`, returning `none` if stepping off
the endmarkers. -/
@[expose] def movePos {n : ℕ} (p : Fin (n + 2)) (m : Move) : Option (Fin (n + 2)) :=
  match m with
  | .left => if h : 0 < p.1 then some ⟨p.1 - 1, by omega⟩ else none
  | .stay => some p
  | .right => if h : p.1 + 1 < n + 2 then some ⟨p.1 + 1, h⟩ else none

@[simp] theorem movePos_stay {n : ℕ} (p : Fin (n + 2)) : movePos p .stay = some p := rfl

theorem movePos_left_eq {n : ℕ} (p : Fin (n + 2)) :
    movePos p .left = if h : 0 < p.1 then some ⟨p.1 - 1, by omega⟩ else none := rfl

theorem movePos_right_eq {n : ℕ} (p : Fin (n + 2)) :
    movePos p .right = if h : p.1 + 1 < n + 2 then some ⟨p.1 + 1, h⟩ else none := rfl

theorem movePos_eq {n : ℕ} (p : Fin (n + 2)) (m : Move) :
    movePos p m = match m with
      | .left => if h : 0 < p.1 then some ⟨p.1 - 1, by omega⟩ else none
      | .stay => some p
      | .right => if h : p.1 + 1 < n + 2 then some ⟨p.1 + 1, h⟩ else none := rfl

theorem movePos_left_of_pos {n : ℕ} {p : Fin (n + 2)} (h : 0 < p.1) :
    movePos p .left = some ⟨p.1 - 1, by omega⟩ := by
  simp [movePos, h]

theorem movePos_left_zero {n : ℕ} : movePos (0 : Fin (n + 2)) .left = none := by
  simp [movePos]

theorem movePos_right_of_lt {n : ℕ} {p : Fin (n + 2)} (h : p.1 + 1 < n + 2) :
    movePos p .right = some ⟨p.1 + 1, h⟩ := by
  simp [movePos, h]

theorem movePos_right_last {n : ℕ} : movePos (Fin.last (n + 1)) .right = none := by
  simp [movePos]

theorem movePos_cast {n m : ℕ} (h : n + 2 = m + 2) (p : Fin (n + 2)) (d : Move) :
    movePos (p.cast h) d = (movePos p d).map (Fin.cast h) := by
  cases d with
  | stay => rfl
  | left =>
    by_cases hp : 0 < p.1
    · simp [movePos, hp]
    · simp [movePos, hp]
  | right =>
    by_cases hp : p.1 + 1 < n + 2
    · have hp' : p.1 + 1 < m + 2 := by omega
      simp [movePos, hp, hp']
    · have hp' : ¬(p.1 + 1 < m + 2) := by omega
      simp [movePos, hp, hp']

/-- Helper: `w.take (i + 1) = w.take i ++ [w[i]]` when `i < w.length`. -/
theorem list_take_succ_eq {α : Type*} (w : List α) {i : ℕ} (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
      congr 1
      exact ih (by simpa using hi)

namespace TwoWayDFT

variable {Q Γ Δ : Type*}

/-- One step of a `TwoWayDFT` on input word `w` from configuration `c = (q, p)`, returning
`none` if halting (or stepping off the tape) and `some (q', p', out)` otherwise. -/
@[expose] def stepCfg (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    Option (Q × Fin (w.length + 2) × List (Δ × Fin w.length)) :=
  if h0 : c.2.1 = 0 then
    match T.deltaLeft c.1 with
    | .halt => none
    | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])
  else if h1 : c.2.1 ≤ w.length then
    let i : Fin w.length := ⟨c.2.1 - 1, by omega⟩
    match T.deltaSym c.1 w[i] with
    | .halt => none
    | .step q' m out => (movePos c.2 m).map fun p' => (q', p', out.map (·, i))
  else
    match T.deltaRight c.1 with
    | .halt => none
    | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])

theorem stepCfg_left (T : TwoWayDFT Q Γ Δ) (w : List Γ) (q : Q) :
    T.stepCfg w (q, 0) =
      match T.deltaLeft q with
      | .halt => none
      | .step q' m => (movePos (0 : Fin (w.length + 2)) m).map fun p' => (q', p', []) := by
  simp [stepCfg]

theorem stepCfg_sym (T : TwoWayDFT Q Γ Δ) (w : List Γ) (q : Q) (i : Fin w.length) :
    T.stepCfg w (q, ⟨i.1 + 1, by omega⟩) =
      match T.deltaSym q w[i] with
      | .halt => none
      | .step q' m out =>
        (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m).map
          fun p' => (q', p', out.map (·, i)) := by
  simp [stepCfg, show i.1 + 1 ≤ w.length by omega]

theorem stepCfg_right (T : TwoWayDFT Q Γ Δ) (w : List Γ) (q : Q) :
    T.stepCfg w (q, Fin.last (w.length + 1)) =
      match T.deltaRight q with
      | .halt => none
      | .step q' m =>
        (movePos (Fin.last (w.length + 1)) m).map fun p' => (q', p', []) := by
  simp [stepCfg, show ¬(w.length + 1 ≤ w.length) by omega]

/-- Next configuration without outputs. -/
@[expose] def nextCfg (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    Option (Q × Fin (w.length + 2)) :=
  (T.stepCfg w c).map fun r => (r.1, r.2.1)

theorem nextCfg_eq (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.nextCfg w c = (T.stepCfg w c).map fun r => (r.1, r.2.1) := rfl

/-- Output emitted at a single configuration step (empty if halting). -/
@[expose] def stepOut (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    List (Δ × Fin w.length) :=
  match T.stepCfg w c with
  | none => []
  | some r => r.2.2

theorem stepOut_eq (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.stepOut w c = match T.stepCfg w c with | none => [] | some r => r.2.2 := rfl

/-- Fuel-bounded execution of `T` on `w` starting from configuration `c`. -/
@[expose] def runAux (T : TwoWayDFT Q Γ Δ) (w : List Γ) :
    ℕ → Q × Fin (w.length + 2) → Option (List (Δ × Fin w.length))
  | 0, _ => none
  | k + 1, c =>
    match T.stepCfg w c with
    | none => some []
    | some (q', p', out) => (T.runAux w k (q', p')).map (out ++ ·)

theorem runAux_zero (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.runAux w 0 c = none := rfl

theorem runAux_succ (T : TwoWayDFT Q Γ Δ) (w : List Γ) (k : ℕ) (c : Q × Fin (w.length + 2)) :
    T.runAux w (k + 1) c =
      match T.stepCfg w c with
      | none => some []
      | some (q', p', out) => (T.runAux w k (q', p')).map (out ++ ·) := rfl

/-- Trace of visited configurations up to fuel `k` (or halting). -/
@[expose] def traceCfg (T : TwoWayDFT Q Γ Δ) (w : List Γ) :
    ℕ → Q × Fin (w.length + 2) → List (Q × Fin (w.length + 2))
  | 0, _ => []
  | k + 1, c =>
    match T.nextCfg w c with
    | none => [c]
    | some c' => c :: T.traceCfg w k c'

theorem traceCfg_zero (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.traceCfg w 0 c = [] := rfl

theorem traceCfg_succ (T : TwoWayDFT Q Γ Δ) (w : List Γ) (k : ℕ) (c : Q × Fin (w.length + 2)) :
    T.traceCfg w (k + 1) c =
      match T.nextCfg w c with
      | none => [c]
      | some c' => c :: T.traceCfg w k c' := rfl

theorem runAux_mono (T : TwoWayDFT Q Γ Δ) (w : List Γ) {k m : ℕ} (hkm : k ≤ m)
    {c : Q × Fin (w.length + 2)} {res : List (Δ × Fin w.length)}
    (h : T.runAux w k c = some res) : T.runAux w m c = some res := by
  induction k generalizing m c res with
  | zero => simp [runAux] at h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [runAux] at h ⊢
      cases hst : T.stepCfg w c with
      | none => simpa [hst] using h
      | some r =>
        rcases r with ⟨q', p', out⟩
        simp only [hst, Option.map_eq_some_iff] at h ⊢
        rcases h with ⟨res', hres', rfl⟩
        exact ⟨res', ih (by omega) hres', rfl⟩

theorem runAux_unique (T : TwoWayDFT Q Γ Δ) (w : List Γ) {k m : ℕ}
    {c : Q × Fin (w.length + 2)} {r₁ r₂ : List (Δ × Fin w.length)}
    (h₁ : T.runAux w k c = some r₁) (h₂ : T.runAux w m c = some r₂) : r₁ = r₂ := by
  rcases le_total k m with h | h
  · have := T.runAux_mono w h h₁
    rw [this] at h₂
    exact Option.some.inj h₂
  · have := T.runAux_mono w h h₂
    rw [this] at h₁
    exact Option.some.inj h₁.symm

/-- Predicate stating that `T` halts from configuration `c` on input `w`. -/
@[expose] def HaltsFrom (T : TwoWayDFT Q Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) : Prop :=
  ∃ k, (T.runAux w k c).isSome

/-- Predicate stating that `T` halts on input `w` from its initial configuration `(T.start, 0)`. -/
@[expose] def HaltsOn (T : TwoWayDFT Q Γ Δ) (w : List Γ) : Prop :=
  T.HaltsFrom w (T.start, 0)

/-- Predicate stating that `T` halts on every input word. -/
@[expose] def IsTotal (T : TwoWayDFT Q Γ Δ) : Prop :=
  ∀ w, T.HaltsOn w

theorem haltsFrom_iff_exists_runAux {T : TwoWayDFT Q Γ Δ} {w : List Γ}
    {c : Q × Fin (w.length + 2)} :
    T.HaltsFrom w c ↔ ∃ k res, T.runAux w k c = some res := by
  simp [HaltsFrom, Option.isSome_iff_exists]

/-- Minimum number of steps to halt from `c` if `T` halts. -/
theorem exists_minimal_fuel (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {c : Q × Fin (w.length + 2)} (h : T.HaltsFrom w c) :
    ∃ k, (T.runAux w k c).isSome ∧ ∀ j < k, T.runAux w j c = none := by
  classical
  let k := Nat.find h
  refine ⟨k, Nat.find_spec h, fun j hj => ?_⟩
  have hnot := Nat.find_min h hj
  cases hr : T.runAux w j c with
  | none => rfl
  | some _ => simp [hr] at hnot

/-- Along a minimal-fuel halting run, no configuration is visited twice. -/
theorem traceCfg_nodup_of_minimal (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} {c : Q × Fin (w.length + 2)}
    (hk : (T.runAux w k c).isSome) (hmin : ∀ j < k, T.runAux w j c = none) :
    (T.traceCfg w k c).Nodup ∧ (T.traceCfg w k c).length = k := by
  induction k generalizing c with
  | zero => simp [runAux] at hk
  | succ k ih =>
    simp only [runAux] at hk
    cases hst : T.stepCfg w c with
    | none =>
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : 1 < k + 1 := by omega
        have := hmin 1 h1
        simp [runAux, hst] at this
      subst hk0
      simp [traceCfg, nextCfg, hst]
    | some r =>
      rcases r with ⟨q', p', out⟩
      have hnext : T.nextCfg w c = some (q', p') := by simp [nextCfg, hst]
      simp only [hst, Option.isSome_map] at hk
      have hmin' : ∀ j < k, T.runAux w j (q', p') = none := by
        intro j hj
        have h1 := hmin (j + 1) (by omega)
        simp only [runAux, hst, Option.map_eq_none_iff] at h1
        exact h1
      obtain ⟨hnodup, hlen⟩ := ih hk hmin'
      refine ⟨?_, ?_⟩
      · simp only [traceCfg, hnext, List.nodup_cons]
        refine ⟨?_, hnodup⟩
        intro hmem
        have hsub : ∀ {m : ℕ} {d : Q × Fin (w.length + 2)},
            (T.runAux w m d).isSome → c ∈ T.traceCfg w m d →
            (T.runAux w m c).isSome := by
          intro m
          induction m with
          | zero => intro d _ hm; simp [traceCfg] at hm
          | succ m ihm =>
            intro d hdm hm
            simp only [traceCfg] at hm
            cases hnd : T.nextCfg w d with
            | none =>
              simp only [hnd, List.mem_singleton] at hm
              subst hm
              exact hdm
            | some d' =>
              simp only [hnd, List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact hdm
              · have hd' : (T.runAux w m d').isSome := by
                  simp only [runAux] at hdm
                  cases hsd : T.stepCfg w d with
                  | none => simp [nextCfg, hsd] at hnd
                  | some r' =>
                    simp only [nextCfg, hsd, Option.map_some, Option.some.injEq] at hnd
                    subst hnd
                    simpa [hsd] using hdm
                have hc' := ihm hd' hm'
                rcases Option.isSome_iff_exists.1 hc' with ⟨res, hres⟩
                rw [T.runAux_mono w (Nat.le_succ m) hres]
                rfl
        have hc_lt := hsub hk hmem
        rw [hmin k (Nat.lt_succ_self k)] at hc_lt
        simp at hc_lt
      · simp [traceCfg, hnext, hlen]

/-- If `T` halts from `c`, it halts within `Fintype.card Q * (w.length + 2)` steps. -/
theorem runAux_card_isSome [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {c : Q × Fin (w.length + 2)} (h : T.HaltsFrom w c) :
    (T.runAux w (Fintype.card Q * (w.length + 2)) c).isSome := by
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w h
  obtain ⟨hnodup, hlen⟩ := T.traceCfg_nodup_of_minimal w hk hmin
  have hle : k ≤ Fintype.card Q * (w.length + 2) := by
    have hcard := hnodup.length_le_card
    rw [hlen, Fintype.card_prod, Fintype.card_fin] at hcard
    exact hcard
  rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
  rw [T.runAux_mono w hle hres]
  rfl

/-- Canonical fuel bound sufficient for every halting run of `T` on `w`. -/
@[expose] def fuelBound [Fintype Q] (_T : TwoWayDFT Q Γ Δ) (w : List Γ) : ℕ :=
  Fintype.card Q * (w.length + 2)

/-- Computable origin-tracked evaluation of a `TwoWayDFT` (exact whenever `T.HaltsOn w`). -/
def evalOrigin [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ) : List (Δ × Fin w.length) :=
  (T.runAux w (T.fuelBound w) (T.start, 0)).getD []

/-- String-to-string evaluation of a `TwoWayDFT`, obtained by erasing origins. -/
def eval [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ) : List Δ :=
  (T.evalOrigin w).map Prod.fst

theorem evalOrigin_eq_of_runAux [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ) {k : ℕ}
    {res : List (Δ × Fin w.length)} (h : T.runAux w k (T.start, 0) = some res) :
    T.evalOrigin w = res := by
  have hhalts : T.HaltsOn w := ⟨k, by simp [h]⟩
  have hcard := T.runAux_card_isSome w hhalts
  rcases Option.isSome_iff_exists.1 hcard with ⟨res', hres'⟩
  have heq := T.runAux_unique w hres' h
  simp [evalOrigin, fuelBound, hres', heq]

theorem eval_eq_map_fst [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ) :
    T.eval w = (T.evalOrigin w).map Prod.fst := by
  rfl

@[simp] theorem evalOrigin_nil [Fintype Q] (T : TwoWayDFT Q Γ Δ) :
    T.evalOrigin [] = [] := by
  cases h : T.evalOrigin [] with
  | nil => rfl
  | cons x _ => exact Fin.elim0 x.2

@[simp] theorem eval_nil [Fintype Q] (T : TwoWayDFT Q Γ Δ) :
    T.eval [] = [] := by
  simp [eval]

/-- Relationship between `runAux` output and summing `stepOut` along `traceCfg`. -/
theorem runAux_eq_flatMap_traceCfg (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} {c : Q × Fin (w.length + 2)} {res : List (Δ × Fin w.length)}
    (h : T.runAux w k c = some res) :
    res = (T.traceCfg w k c).flatMap (T.stepOut w) := by
  induction k generalizing c res with
  | zero => simp [runAux] at h
  | succ k ih =>
    simp only [runAux] at h
    cases hst : T.stepCfg w c with
    | none =>
      simp only [hst, Option.some.injEq] at h
      subst h
      simp [traceCfg, nextCfg, stepOut, hst]
    | some r =>
      rcases r with ⟨q', p', out⟩
      simp only [hst, Option.map_eq_some_iff] at h
      rcases h with ⟨res', hres', rfl⟩
      have hnext : T.nextCfg w c = some (q', p') := by simp [nextCfg, hst]
      have hout : T.stepOut w c = out := by simp [stepOut, hst]
      rw [traceCfg, hnext, List.flatMap_cons, hout, ih hres']

/-- Maximum output string length emitted in a single transition of `T`. -/
def maxOutLen [Fintype Q] [Fintype Γ] (T : TwoWayDFT Q Γ Δ) : ℕ :=
  Finset.univ.sup fun p : Q × Γ =>
    match T.deltaSym p.1 p.2 with
    | .halt => 0
    | .step _ _ out => out.length

theorem stepOut_length_le [Fintype Q] [Fintype Γ] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (c : Q × Fin (w.length + 2)) :
    (T.stepOut w c).length ≤
      if 1 ≤ c.2.1 ∧ c.2.1 ≤ w.length then T.maxOutLen else 0 := by
  unfold stepOut
  by_cases h0 : c.2.1 = 0
  · have hcond : ¬(1 ≤ c.2.1 ∧ c.2.1 ≤ w.length) := by omega
    have hc0 : c = (c.1, 0) := Prod.ext rfl (Fin.ext h0)
    rw [ite_eq_right_iff.2 (fun h => absurd h hcond), hc0, stepCfg_left]
    cases T.deltaLeft c.1 with
    | halt => simp
    | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> simp
  · by_cases h1 : c.2.1 ≤ w.length
    · have hcond : 1 ≤ c.2.1 ∧ c.2.1 ≤ w.length := ⟨by omega, h1⟩
      let i : Fin w.length := ⟨c.2.1 - 1, by omega⟩
      have hc_eq : c = (c.1, ⟨i.1 + 1, by omega⟩) := Prod.ext rfl (Fin.ext (by simp [i]; omega))
      rw [ite_eq_left_iff.2 (fun h => absurd hcond h), hc_eq, stepCfg_sym]
      cases hd : T.deltaSym c.1 w[i] with
      | halt => simp
      | step q' m out =>
        dsimp only
        cases hm : movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
        | none => simp
        | some p' =>
          simp only [Option.map_some, List.length_map]
          have hle := Finset.le_sup (f := fun p : Q × Γ =>
            match T.deltaSym p.1 p.2 with | .halt => 0 | .step _ _ o => o.length)
            (Finset.mem_univ (c.1, w[i]))
          rw [hd] at hle
          exact hle
    · have hcond : ¬(1 ≤ c.2.1 ∧ c.2.1 ≤ w.length) := by omega
      have hc_eq : c = (c.1, Fin.last (w.length + 1)) :=
        Prod.ext rfl (Fin.ext (by simp only [Fin.val_last]; omega))
      rw [ite_eq_right_iff.2 (fun h => absurd h hcond), hc_eq, stepCfg_right]
      cases T.deltaRight c.1 with
      | halt => simp
      | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> simp

/-- Every halting 2DFT has linear output length bounded by `|Q| * maxOutLen * |w|`. -/
theorem evalOrigin_length_le [Fintype Q] [Fintype Γ] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (h : T.HaltsOn w) :
    (T.evalOrigin w).length ≤ Fintype.card Q * T.maxOutLen * w.length := by
  classical
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w h
  rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
  obtain ⟨hnodup, -⟩ := T.traceCfg_nodup_of_minimal w hk hmin
  rw [T.evalOrigin_eq_of_runAux w hres, T.runAux_eq_flatMap_traceCfg w hres]
  rw [List.length_flatMap]
  have hsum : ((T.traceCfg w k (T.start, 0)).map (fun c => (T.stepOut w c).length)).sum ≤
      ((T.traceCfg w k (T.start, 0)).filter
        (fun c => decide (1 ≤ c.2.1 ∧ c.2.1 ≤ w.length))).length * T.maxOutLen := by
    induction (T.traceCfg w k (T.start, 0)) with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have h1 := T.stepOut_length_le w c
      by_cases hc : 1 ≤ c.2.1 ∧ c.2.1 ≤ w.length
      · rw [ite_eq_left_iff.2 (fun h => absurd hc h)] at h1
        rw [ite_eq_left_iff.2 (fun h => absurd (decide_eq_true hc) h), List.length_cons,
          Nat.add_mul, Nat.one_mul]
        omega
      · rw [ite_eq_right_iff.2 (fun h => absurd h hc)] at h1
        rw [ite_eq_right_iff.2 (fun h => absurd (of_decide_eq_true h) hc)]
        omega
  refine hsum.trans ?_
  have hfilt : ((T.traceCfg w k (T.start, 0)).filter
      (fun c => decide (1 ≤ c.2.1 ∧ c.2.1 ≤ w.length))).length ≤
      Fintype.card Q * w.length := by
    let l := (T.traceCfg w k (T.start, 0)).filter
      (fun c => decide (1 ≤ c.2.1 ∧ c.2.1 ≤ w.length))
    have hnd : l.Nodup := hnodup.filter _
    have hcard : l.toFinset.card ≤
        (Finset.univ.filter (fun c : Q × Fin (w.length + 2) =>
          1 ≤ c.2.1 ∧ c.2.1 ≤ w.length)).card := by
      refine Finset.card_le_card fun c hc => ?_
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, l] at hc
      simp [hc.2]
    rw [List.toFinset_card_of_nodup hnd] at hcard
    refine hcard.trans ?_
    have hbij : (Finset.univ.filter (fun c : Q × Fin (w.length + 2) =>
        1 ≤ c.2.1 ∧ c.2.1 ≤ w.length)).card =
        Fintype.card (Q × Fin w.length) := by
      refine Finset.card_bij (fun c hc => (c.1, ⟨c.2.1 - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
        exact Prod.ext hab.1 (Fin.ext (by omega))
      · intro ⟨q, i⟩ _
        exact ⟨(q, ⟨i.1 + 1, by omega⟩), by simp, by simp⟩
    rw [hbij, Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ (Fintype.card Q * w.length) * T.maxOutLen := Nat.mul_le_mul_right _ hfilt
    _ = Fintype.card Q * T.maxOutLen * w.length := by ring

theorem eval_length_le [Fintype Q] [Fintype Γ] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (h : T.HaltsOn w) :
    (T.eval w).length ≤ Fintype.card Q * T.maxOutLen * w.length := by
  simpa [eval] using T.evalOrigin_length_le w h

end TwoWayDFT

/-- A function `f : (w : List Γ) → List (Δ × Fin w.length)` is a *regular function with origins*
if it is computed by a total finite-state 2DFT. -/
@[expose] def IsRegularOriginFun {Γ Δ : Type*}
    (f : (w : List Γ) → List (Δ × Fin w.length)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (T : TwoWayDFT Q Γ Δ), T.IsTotal ∧ ∀ w, T.evalOrigin w = f w

/-- A string-to-string function `f : List Γ → List Δ` is *regular* if it is computed by a total
finite-state 2DFT (mapping `[]` to `[]`). -/
@[expose] def IsRegularFun {Γ Δ : Type*} (f : List Γ → List Δ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (T : TwoWayDFT Q Γ Δ), T.IsTotal ∧ ∀ w, T.eval w = f w

theorem isRegularFun_iff_exists_origin {Γ Δ : Type*} {f : List Γ → List Δ} :
    IsRegularFun f ↔ ∃ f₀ : (w : List Γ) → List (Δ × Fin w.length),
      IsRegularOriginFun f₀ ∧ ∀ w, (f₀ w).map Prod.fst = f w := by
  constructor
  · rintro ⟨Q, hQ, T, htot, heval⟩
    exact ⟨T.evalOrigin, ⟨Q, hQ, T, htot, fun _ => rfl⟩, heval⟩
  · rintro ⟨f₀, ⟨Q, hQ, T, htot, h0⟩, hfst⟩
    exact ⟨Q, hQ, T, htot, fun w => by rw [TwoWayDFT.eval, h0, hfst]⟩

theorem IsRegularOriginFun.linear_growth {Γ Δ : Type*} [Finite Γ]
    {f : (w : List Γ) → List (Δ × Fin w.length)} (hf : IsRegularOriginFun f) :
    ∃ C : ℕ, ∀ w, (f w).length ≤ C * w.length := by
  have := Fintype.ofFinite Γ
  rcases hf with ⟨Q, _, T, htot, heq⟩
  refine ⟨Fintype.card Q * T.maxOutLen, fun w => ?_⟩
  rw [← heq w]
  exact T.evalOrigin_length_le w (htot w)

theorem IsRegularFun.linear_growth {Γ Δ : Type*} [Finite Γ]
    {f : List Γ → List Δ} (hf : IsRegularFun f) :
    ∃ C : ℕ, ∀ w, (f w).length ≤ C * w.length := by
  have := Fintype.ofFinite Γ
  rcases hf with ⟨Q, _, T, htot, heq⟩
  refine ⟨Fintype.card Q * T.maxOutLen, fun w => ?_⟩
  rw [← heq w]
  exact T.eval_length_le w (htot w)

theorem IsRegularFun.map_nil {Γ Δ : Type*} {f : List Γ → List Δ} (hf : IsRegularFun f) :
    f [] = [] := by
  rcases hf with ⟨Q, _, T, _, heq⟩
  rw [← heq [], TwoWayDFT.eval_nil]

/-- A language `L ⊆ Δ*` is a *regular image* if `L = Set.range f` for some regular function
`f : List Γ → List Δ` over a finite alphabet `Γ` (`main.tex` Section 3.3). -/
@[expose] def IsRegularImage {Δ : Type*} (L : Set (List Δ)) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (f : List Γ → List Δ), IsRegularFun f ∧ Set.range f = L

/-! ## Deterministic one-way automata and regular lookahead structures -/

/-- A total deterministic one-way finite transition system (prefix DFA without accept set). -/
structure SimpleDFA (QL Γ : Type*) where
  /-- Initial state. -/
  start : QL
  /-- Transition function reading one letter from left to right. -/
  step : QL → Γ → QL

namespace SimpleDFA

variable {QL Γ : Type*}

/-- Run a `SimpleDFA` left-to-right over a word `w`. -/
@[expose] def run (D : SimpleDFA QL Γ) : List Γ → QL :=
  List.foldl D.step D.start

theorem run_eq_foldl (D : SimpleDFA QL Γ) (w : List Γ) :
    D.run w = List.foldl D.step D.start w := rfl

@[simp] theorem run_nil (D : SimpleDFA QL Γ) : D.run [] = D.start := rfl

@[simp] theorem run_append (D : SimpleDFA QL Γ) (u v : List Γ) :
    D.run (u ++ v) = List.foldl D.step (D.run u) v :=
  List.foldl_append

theorem run_append_singleton (D : SimpleDFA QL Γ) (u : List Γ) (a : Γ) :
    D.run (u ++ [a]) = D.step (D.run u) a := by
  simp [run]

/-- Prefix state at tape position `p : Fin (w.length + 2)`:
`p = 0` gives `D.start`; `p = i + 1` gives `D.run (w.take i)` (state before reading `w[i]`);
`p = w.length + 1` gives `D.run w`. -/
@[expose] def stateAt (D : SimpleDFA QL Γ) (w : List Γ) (p : Fin (w.length + 2)) : QL :=
  if p.1 = 0 then D.start else D.run (w.take (p.1 - 1))

theorem stateAt_eq_ite (D : SimpleDFA QL Γ) (w : List Γ) (p : Fin (w.length + 2)) :
    D.stateAt w p = if p.1 = 0 then D.start else D.run (w.take (p.1 - 1)) := rfl

@[simp] theorem stateAt_zero (D : SimpleDFA QL Γ) (w : List Γ) :
    D.stateAt w 0 = D.start := by
  simp [stateAt]

theorem stateAt_one (D : SimpleDFA QL Γ) (w : List Γ) :
    D.stateAt w ⟨1, by omega⟩ = D.start := by
  simp [stateAt]

theorem stateAt_succ_of_lt (D : SimpleDFA QL Γ) (w : List Γ) {i : ℕ} (hi : i < w.length) :
    D.stateAt w ⟨i + 2, by omega⟩ = D.step (D.stateAt w ⟨i + 1, by omega⟩) w[i] := by
  simp only [stateAt]
  have h1 : i + 2 ≠ 0 := by omega
  have h2 : i + 1 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte, show i + 2 - 1 = i + 1 by omega, show i + 1 - 1 = i by omega]
  rw [list_take_succ_eq w hi, run_append_singleton]

theorem stateAt_last (D : SimpleDFA QL Γ) (w : List Γ) :
    D.stateAt w (Fin.last (w.length + 1)) = D.run w := by
  simp [stateAt]

/-- Enrich each letter `w[i]` of `w` with the prefix state `D.run (w.take i)` just before `i`. -/
@[expose] def enrich (D : SimpleDFA QL Γ) (w : List Γ) : List (Γ × QL) :=
  List.ofFn fun i : Fin w.length => (w[i], D.run (w.take i.1))

@[simp] theorem length_enrich (D : SimpleDFA QL Γ) (w : List Γ) :
    (D.enrich w).length = w.length := by
  simp [enrich]

@[simp] theorem getElem_enrich (D : SimpleDFA QL Γ) (w : List Γ) {i : ℕ} (hi : i < w.length) :
    (D.enrich w)[i]'(by simpa using hi) = (w[i], D.run (w.take i)) := by
  simp [enrich]

/-- A `SimpleDFA` is *permutation-reset* if every input letter acts either as a bijection on `QL`
or as a constant function on `QL`. -/
@[expose] def IsPermReset (D : SimpleDFA QL Γ) : Prop :=
  ∀ c : Γ, Function.Bijective (fun q => D.step q c) ∨ ∃ r : QL, ∀ q, D.step q c = r

end SimpleDFA

/-- A 2DFT whose transitions on interior letters and the right endmarker may additionally inspect
the state of a prefix DFA `D` (`D.stateAt w p`). -/
structure Prefix2DFT (Q QL Γ Δ : Type*) where
  /-- Prefix lookahead automaton. -/
  look : SimpleDFA QL Γ
  /-- Initial state. -/
  start : Q
  /-- Transition on the left endmarker `⊢` (prefix state is always `look.start`). -/
  deltaLeft : Q → StepEnd Q
  /-- Transition on an interior letter `a` with prefix state `qL`. -/
  deltaSym : Q → Γ → QL → StepAction Q Δ
  /-- Transition on the right endmarker `⊣` with full-word prefix state `qL`. -/
  deltaRight : Q → QL → StepEnd Q

namespace Prefix2DFT

variable {Q QL Γ Δ : Type*}

/-- One step of a `Prefix2DFT`. -/
@[expose] def stepCfg (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    Option (Q × Fin (w.length + 2) × List (Δ × Fin w.length)) :=
  if h0 : c.2.1 = 0 then
    match T.deltaLeft c.1 with
    | .halt => none
    | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])
  else if h1 : c.2.1 ≤ w.length then
    let i : Fin w.length := ⟨c.2.1 - 1, by omega⟩
    match T.deltaSym c.1 w[i] (T.look.stateAt w c.2) with
    | .halt => none
    | .step q' m out => (movePos c.2 m).map fun p' => (q', p', out.map (·, i))
  else
    match T.deltaRight c.1 (T.look.stateAt w c.2) with
    | .halt => none
    | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])

theorem stepCfg_left (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) (q : Q) :
    T.stepCfg w (q, 0) =
      match T.deltaLeft q with
      | .halt => none
      | .step q' m => (movePos (0 : Fin (w.length + 2)) m).map fun p' => (q', p', []) := by
  simp [stepCfg]

theorem stepCfg_sym (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) (q : Q) (i : Fin w.length) :
    T.stepCfg w (q, ⟨i.1 + 1, by omega⟩) =
      match T.deltaSym q w[i] (T.look.stateAt w ⟨i.1 + 1, by omega⟩) with
      | .halt => none
      | .step q' m out =>
        (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m).map
          fun p' => (q', p', out.map (·, i)) := by
  simp [stepCfg, show i.1 + 1 ≤ w.length by omega]

theorem stepCfg_right (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) (q : Q) :
    T.stepCfg w (q, Fin.last (w.length + 1)) =
      match T.deltaRight q (T.look.stateAt w (Fin.last (w.length + 1))) with
      | .halt => none
      | .step q' m =>
        (movePos (Fin.last (w.length + 1)) m).map fun p' => (q', p', []) := by
  simp [stepCfg, show ¬(w.length + 1 ≤ w.length) by omega]

/-- Fuel-bounded execution of a `Prefix2DFT`. -/
@[expose] def runAux (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) :
    ℕ → Q × Fin (w.length + 2) → Option (List (Δ × Fin w.length))
  | 0, _ => none
  | k + 1, c =>
    match T.stepCfg w c with
    | none => some []
    | some (q', p', out) => (T.runAux w k (q', p')).map (out ++ ·)

theorem runAux_zero (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.runAux w 0 c = none := rfl

theorem runAux_succ (T : Prefix2DFT Q QL Γ Δ) (w : List Γ) (k : ℕ) (c : Q × Fin (w.length + 2)) :
    T.runAux w (k + 1) c =
      match T.stepCfg w c with
      | none => some []
      | some (q', p', out) => (T.runAux w k (q', p')).map (out ++ ·) := rfl

/-- `T` is total if it halts on every word `w`. -/
@[expose] def IsTotal (T : Prefix2DFT Q QL Γ Δ) : Prop :=
  ∀ w, ∃ k, (T.runAux w k (T.start, 0)).isSome

/-- Lift a `TwoWayDFT` running on `A.enrich w` (for a `SimpleDFA` `A`) to a `Prefix2DFT` with
lookahead `A` running on `w`. -/
@[expose] def ofEnrichedTwoWayDFT {Q' QA Γ Δ : Type*} (A : SimpleDFA QA Γ)
    (U : TwoWayDFT Q' (Γ × QA) Δ) : Prefix2DFT Q' QA Γ Δ where
  look := A
  start := U.start
  deltaLeft := U.deltaLeft
  deltaSym := fun q c a => U.deltaSym q (c, a)
  deltaRight := fun q _ => U.deltaRight q

theorem runAux_ofEnrichedTwoWayDFT {Q' QA Γ Δ : Type*} (A : SimpleDFA QA Γ)
    (U : TwoWayDFT Q' (Γ × QA) Δ) (w : List Γ) (k : ℕ) (q : Q') (p : Fin (w.length + 2)) :
    (ofEnrichedTwoWayDFT A U).runAux w k (q, p) =
      (U.runAux (A.enrich w) k (q, p.cast (by simp))).map
        (List.map fun x => (x.1, x.2.cast (by simp))) := by
  have hcast : w.length + 2 = (A.enrich w).length + 2 := by simp
  induction k generalizing q p with
  | zero => rfl
  | succ k ih =>
    unfold Prefix2DFT.runAux TwoWayDFT.runAux
    have hstep : (ofEnrichedTwoWayDFT A U).stepCfg w (q, p) =
        (U.stepCfg (A.enrich w) (q, p.cast hcast)).map
          (fun r => (r.1, r.2.1.cast hcast.symm,
            r.2.2.map fun x => (x.1, x.2.cast (by simp)))) := by
      unfold Prefix2DFT.stepCfg TwoWayDFT.stepCfg
      simp only [ofEnrichedTwoWayDFT, Fin.val_cast, SimpleDFA.length_enrich]
      by_cases h0 : p.1 = 0
      · simp only [h0, ↓reduceDIte]
        cases U.deltaLeft q with
        | halt => rfl
        | step q' m =>
          dsimp only
          rw [movePos_cast hcast p m]
          cases movePos p m <;> simp
      · by_cases h1 : p.1 ≤ w.length
        · have hlt : p.1 - 1 < w.length := by omega
          have henr : (A.enrich w)[p.1 - 1]'(by simpa using hlt) =
              (w[p.1 - 1], A.stateAt w p) := by
            rw [SimpleDFA.getElem_enrich A w hlt]
            simp [SimpleDFA.stateAt, h0]
          simp only [h0, h1, ↓reduceDIte, Fin.getElem_fin, henr]
          cases U.deltaSym q (w[p.1 - 1], A.stateAt w p) with
          | halt => rfl
          | step q' m out =>
            dsimp only
            rw [movePos_cast hcast p m]
            cases movePos p m with
            | none => rfl
            | some p' => simp [List.map_map, Function.comp_def]
        · simp only [h0, h1, ↓reduceDIte]
          cases U.deltaRight q with
          | halt => rfl
          | step q' m =>
            dsimp only
            rw [movePos_cast hcast p m]
            cases movePos p m <;> simp
    rw [hstep]
    cases hsu : U.stepCfg (A.enrich w) (q, p.cast hcast) with
    | none => rfl
    | some r =>
      rcases r with ⟨q', p', out⟩
      have hcc : (p'.cast hcast.symm).cast hcast = p' := Fin.ext rfl
      simp only [Option.map_some, ih q' (p'.cast hcast.symm), hcc]
      cases U.runAux (A.enrich w) k (q', p') with
      | none => rfl
      | some l => simp [List.map_append]

end Prefix2DFT

/-- A 2DFT equipped with both a prefix DFA `lookL` (running left-to-right on `w.take i`) and a
suffix DFA `lookR` (running right-to-left on `(w.drop (i + 1)).reverse`). -/
structure Lookahead2DFT (Q QL QR Γ Δ : Type*) where
  /-- Prefix lookahead DFA. -/
  lookL : SimpleDFA QL Γ
  /-- Suffix lookahead DFA (reads the suffix in reverse order). -/
  lookR : SimpleDFA QR Γ
  /-- Initial state. -/
  start : Q
  /-- Transition on the left endmarker `⊢` with suffix state `lookR.run w.reverse`. -/
  deltaLeft : Q → QR → StepEnd Q
  /-- Transition on an interior letter `a` with prefix state `qL` and suffix state `qR`. -/
  deltaSym : Q → Γ → QL → QR → StepAction Q Δ
  /-- Transition on the right endmarker `⊣` with prefix state `lookL.run w`. -/
  deltaRight : Q → QL → StepEnd Q

namespace Lookahead2DFT

variable {Q QL QR Γ Δ : Type*}

/-- Suffix lookahead state at tape position `p : Fin (w.length + 2)`:
`p = 0` gives `lookR.run w.reverse`; `p = i + 1` gives `lookR.run (w.drop (i + 1)).reverse`;
`p = w.length + 1` gives `lookR.start`. -/
@[expose] def rightStateAt (DR : SimpleDFA QR Γ) (w : List Γ) (p : Fin (w.length + 2)) : QR :=
  if p.1 = 0 then DR.run w.reverse
  else if p.1 ≤ w.length then DR.run (w.drop p.1).reverse
  else DR.start

theorem rightStateAt_eq_ite (DR : SimpleDFA QR Γ) (w : List Γ) (p : Fin (w.length + 2)) :
    rightStateAt DR w p =
      if p.1 = 0 then DR.run w.reverse
      else if p.1 ≤ w.length then DR.run (w.drop p.1).reverse
      else DR.start := rfl

/-- One step of a `Lookahead2DFT`. -/
@[expose] def stepCfg (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    Option (Q × Fin (w.length + 2) × List (Δ × Fin w.length)) :=
  if h0 : c.2.1 = 0 then
    match T.deltaLeft c.1 (rightStateAt T.lookR w c.2) with
    | .halt => none
    | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])
  else if h1 : c.2.1 ≤ w.length then
    let i : Fin w.length := ⟨c.2.1 - 1, by omega⟩
    match T.deltaSym c.1 w[i] (T.lookL.stateAt w c.2) (rightStateAt T.lookR w c.2) with
    | .halt => none
    | .step q' m out => (movePos c.2 m).map fun p' => (q', p', out.map (·, i))
  else
    match T.deltaRight c.1 (T.lookL.stateAt w c.2) with
    | .halt => none
    | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])

theorem stepCfg_eq (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.stepCfg w c =
      if h0 : c.2.1 = 0 then
        match T.deltaLeft c.1 (rightStateAt T.lookR w c.2) with
        | .halt => none
        | .step q' m => (movePos c.2 m).map fun p' => (q', p', [])
      else if h1 : c.2.1 ≤ w.length then
        let i : Fin w.length := ⟨c.2.1 - 1, by omega⟩
        match T.deltaSym c.1 w[i] (T.lookL.stateAt w c.2) (rightStateAt T.lookR w c.2) with
        | .halt => none
        | .step q' m out => (movePos c.2 m).map fun p' => (q', p', out.map (·, i))
      else
        match T.deltaRight c.1 (T.lookL.stateAt w c.2) with
        | .halt => none
        | .step q' m => (movePos c.2 m).map fun p' => (q', p', []) := rfl

theorem stepCfg_left (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (q : Q) :
    T.stepCfg w (q, 0) =
      match T.deltaLeft q (rightStateAt T.lookR w 0) with
      | .halt => none
      | .step q' m => (movePos (0 : Fin (w.length + 2)) m).map fun p' => (q', p', []) := by
  simp [stepCfg]

theorem stepCfg_sym (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (q : Q) (i : Fin w.length) :
    T.stepCfg w (q, ⟨i.1 + 1, by omega⟩) =
      match T.deltaSym q w[i] (T.lookL.stateAt w ⟨i.1 + 1, by omega⟩)
          (rightStateAt T.lookR w ⟨i.1 + 1, by omega⟩) with
      | .halt => none
      | .step q' m out =>
        (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m).map
          fun p' => (q', p', out.map (·, i)) := by
  simp [stepCfg, show i.1 + 1 ≤ w.length by omega]

theorem stepCfg_right (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (q : Q) :
    T.stepCfg w (q, Fin.last (w.length + 1)) =
      match T.deltaRight q (T.lookL.stateAt w (Fin.last (w.length + 1))) with
      | .halt => none
      | .step q' m =>
        (movePos (Fin.last (w.length + 1)) m).map fun p' => (q', p', []) := by
  simp [stepCfg, show ¬(w.length + 1 ≤ w.length) by omega]

/-- Fuel-bounded execution of a `Lookahead2DFT`. -/
@[expose] def runAux (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) :
    ℕ → Q × Fin (w.length + 2) → Option (List (Δ × Fin w.length))
  | 0, _ => none
  | k + 1, c =>
    match T.stepCfg w c with
    | none => some []
    | some (q', p', out) => (T.runAux w k (q', p')).map (out ++ ·)

theorem runAux_zero (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (c : Q × Fin (w.length + 2)) :
    T.runAux w 0 c = none := rfl

theorem runAux_succ (T : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) (k : ℕ)
    (c : Q × Fin (w.length + 2)) :
    T.runAux w (k + 1) c =
      match T.stepCfg w c with
      | none => some []
      | some (q', p', out) => (T.runAux w k (q', p')).map (out ++ ·) := rfl

/-- `T` is total if it halts on every word `w`. -/
@[expose] def IsTotal (T : Lookahead2DFT Q QL QR Γ Δ) : Prop :=
  ∀ w, ∃ k, (T.runAux w k (T.start, 0)).isSome

private def flipMove : Move → Move
  | .left => .right
  | .stay => .stay
  | .right => .left

private def revPos {n : ℕ} (p : Fin (n + 2)) : Fin (n + 2) :=
  ⟨n + 1 - p.1, by omega⟩

private theorem movePos_flipMove {n : ℕ} (p : Fin (n + 2)) (m : Move) :
    movePos (revPos p) (flipMove m) = (movePos p m).map revPos := by
  cases m with
  | stay => rfl
  | left =>
    by_cases h : 0 < p.1
    · have h' : n + 1 - p.1 + 1 < n + 2 := by omega
      simp only [flipMove, movePos, revPos, h, h', ↓reduceDIte, Option.map_some, Option.some.injEq,
        Fin.mk.injEq]
      omega
    · have h' : ¬(n + 1 - p.1 + 1 < n + 2) := by omega
      simp [flipMove, movePos, revPos, h, h']
  | right =>
    by_cases h : p.1 + 1 < n + 2
    · have h' : 0 < n + 1 - p.1 := by omega
      simp only [flipMove, movePos, revPos, h, h', ↓reduceDIte, Option.map_some, Option.some.injEq,
        Fin.mk.injEq]
      omega
    · have h' : ¬(0 < n + 1 - p.1) := by omega
      simp [flipMove, movePos, revPos, h, h']

/-- Any `TwoWayDFT` running on `w.reverse` can be converted to a `TwoWayDFT` running on `w`
with reflected origins (`Fin.rev`). -/
theorem exists_twoWayDFT_of_reverse [Fintype Q] (U : TwoWayDFT Q Γ Δ) (htot : U.IsTotal) :
    ∃ (Q' : Type) (_ : Fintype Q') (V : TwoWayDFT Q' Γ Δ),
      V.IsTotal ∧ ∀ w, V.evalOrigin w =
        (U.evalOrigin w.reverse).map (fun x => (x.1, x.2.rev.cast (by simp))) := by
  classical
  let e := Fintype.equivFin (Option Q)
  let goRight : Fin (Fintype.card (Option Q)) := e none
  let sim (q : Q) : Fin (Fintype.card (Option Q)) := e (some q)
  let V : TwoWayDFT (Fin (Fintype.card (Option Q))) Γ Δ :=
    { start := goRight
      deltaLeft := fun s =>
        match e.symm s with
        | none => .step goRight .right
        | some q =>
          match U.deltaRight q with
          | .halt => .halt
          | .step q' m => .step (sim q') (flipMove m)
      deltaSym := fun s c =>
        match e.symm s with
        | none => .step goRight .right []
        | some q =>
          match U.deltaSym q c with
          | .halt => .halt
          | .step q' m out => .step (sim q') (flipMove m) out
      deltaRight := fun s =>
        match e.symm s with
        | none => .step (sim U.start) .stay
        | some q =>
          match U.deltaLeft q with
          | .halt => .halt
          | .step q' m => .step (sim q') (flipMove m) }
  have hwalk : ∀ (w : List Γ) (i : ℕ) (hi : i ≤ w.length + 1) {k : ℕ}
      {res : List (Δ × Fin w.length)},
      V.runAux w k (sim U.start, Fin.last (w.length + 1)) = some res →
      ∃ k', V.runAux w k' (goRight, ⟨i, by omega⟩) = some res := by
    intro w i hi k res hsim0
    obtain ⟨d, hd⟩ : ∃ d, w.length + 1 - i = d := ⟨w.length + 1 - i, rfl⟩
    induction d generalizing i with
    | zero =>
      have hi_eq : i = w.length + 1 := by omega
      subst hi_eq
      refine ⟨k + 1, ?_⟩
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) :=
        Fin.ext rfl
      have hst : V.stepCfg w (goRight, Fin.last (w.length + 1)) =
          some (sim U.start, Fin.last (w.length + 1), []) := by
        rw [V.stepCfg_right]; simp [V, goRight]
      rw [hlast, TwoWayDFT.runAux, hst]; simp [hsim0]
    | succ d ihd =>
      obtain ⟨k', hk'⟩ := ihd (i + 1) (by omega) (by omega)
      refine ⟨k' + 1, ?_⟩
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 := rfl
        have hst : V.stepCfg w (goRight, 0) = some (goRight, ⟨1, by omega⟩, []) := by
          rw [V.stepCfg_left]
          have hdl : V.deltaLeft goRight = .step goRight .right := by simp [V, goRight]
          rw [hdl]; dsimp only
          rw [movePos_right_of_lt (p := (0 : Fin (w.length + 2))) (by simp)]
          rfl
        rw [h0, TwoWayDFT.runAux, hst]; simpa using hk'
      · let j : Fin w.length := ⟨i - 1, by omega⟩
        have hj : (⟨i, by omega⟩ : Fin (w.length + 2)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by simp [j]; omega)
        have hst : V.stepCfg w (goRight, ⟨j.1 + 1, by omega⟩) =
            some (goRight, ⟨i + 1, by omega⟩, []) := by
          rw [V.stepCfg_sym]
          have hds : V.deltaSym goRight w[j] = .step goRight .right [] := by simp [V, goRight]
          rw [hds]; dsimp only
          rw [movePos_right_of_lt (show j.1 + 1 + 1 < w.length + 2 by simp [j]; omega)]
          simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq, true_and,
            and_true]
          exact Fin.ext (by simp [j]; omega)
        rw [hj, TwoWayDFT.runAux, hst]; simp [hk']
  have hstep_sim : ∀ (w : List Γ) (q : Q) (p : Fin (w.reverse.length + 2)),
      V.stepCfg w (sim q, revPos (p.cast (by simp))) =
        (U.stepCfg w.reverse (q, p)).map fun r =>
          (sim r.1, revPos (r.2.1.cast (by simp)),
            r.2.2.map fun x => (x.1, x.2.rev.cast (by simp))) := by
    intro w q p
    have hcast : w.reverse.length + 2 = w.length + 2 := by simp
    by_cases hp0 : p.1 = 0
    · have hp_eq : p = 0 := Fin.ext hp0
      subst hp_eq
      have hrev0 : revPos ((0 : Fin (w.reverse.length + 2)).cast hcast) =
          Fin.last (w.length + 1) := Fin.ext (by simp [revPos])
      rw [hrev0, V.stepCfg_right, U.stepCfg_left]
      simp only [V, sim, Equiv.symm_apply_apply]
      cases U.deltaLeft q with
      | halt => rfl
      | step q' m =>
        dsimp only
        rw [← hrev0, movePos_flipMove, movePos_cast hcast]
        cases movePos (0 : Fin (w.reverse.length + 2)) m <;> simp
    · by_cases hp1 : p.1 ≤ w.reverse.length
      · let i : Fin w.reverse.length := ⟨p.1 - 1, by omega⟩
        let j : Fin w.length := i.rev.cast (by simp)
        have hp_eq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
        have hrev_eq : revPos (p.cast hcast) = ⟨j.1 + 1, by omega⟩ := by
          ext; simp [revPos, j, i, Fin.val_rev]; simp at hp1; omega
        have hget : w[j] = w.reverse[i] := by
          simp only [Fin.getElem_fin, List.getElem_reverse]
          congr 1; simp only [j, i, Fin.val_cast, Fin.val_rev, List.length_reverse]; omega
        have hUst : U.stepCfg w.reverse (q, p) =
            match U.deltaSym q w.reverse[i] with
            | .halt => none
            | .step q' m out =>
              (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.reverse.length + 2)) m).map
                fun p' => (q', p', out.map (·, i)) :=
          (congrArg (fun x => U.stepCfg w.reverse (q, x)) hp_eq).trans (U.stepCfg_sym w.reverse q i)
        rw [hrev_eq, V.stepCfg_sym, hUst]
        simp only [V, sim, Equiv.symm_apply_apply]
        rw [hget]
        cases U.deltaSym q w.reverse[i] with
        | halt => rfl
        | step q' m out =>
          dsimp only
          have hmf : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) (flipMove m) =
              (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.reverse.length + 2)) m).map
                (fun x => revPos (x.cast hcast)) := by
            rw [← hrev_eq, ← hp_eq, movePos_flipMove, movePos_cast hcast, Option.map_map]; rfl
          rw [hmf]
          cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.reverse.length + 2)) m with
          | none => rfl
          | some p' =>
            simp only [Option.map_some, List.map_map, Function.comp_def]
            rfl
      · have hp_last : p = Fin.last (w.reverse.length + 1) :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        subst hp_last
        have hrev_last : revPos ((Fin.last (w.reverse.length + 1)).cast hcast) = 0 :=
          Fin.ext (by simp [revPos])
        rw [hrev_last, V.stepCfg_left, U.stepCfg_right]
        simp only [V, sim, Equiv.symm_apply_apply]
        cases U.deltaRight q with
        | halt => rfl
        | step q' m =>
          dsimp only
          rw [← hrev_last, movePos_flipMove, movePos_cast hcast]
          cases movePos (Fin.last (w.reverse.length + 1)) m <;> simp
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.reverse.length + 2))
      (res : List (Δ × Fin w.reverse.length)),
      U.runAux w.reverse k (q, p) = some res →
      V.runAux w k (sim q, revPos (p.cast (by simp))) =
        some (res.map fun x => (x.1, x.2.rev.cast (by simp))) := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux] at h
    | succ k ihk =>
      intro q p res h
      rw [TwoWayDFT.runAux] at h ⊢
      rw [hstep_sim]
      cases hsu : U.stepCfg w.reverse (q, p) with
      | none =>
        rw [hsu] at h
        cases h; rfl
      | some r =>
        rcases r with ⟨q', p', out⟩
        rw [hsu] at h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨res', hres', rfl⟩
        simp [ihk q' p' res' hres', List.map_append]
  refine ⟨Fin (Fintype.card (Option Q)), inferInstance, V, ?_, ?_⟩
  · intro w
    have hc := U.runAux_card_isSome w.reverse (htot w.reverse)
    rcases Option.isSome_iff_exists.1 hc with ⟨res, hres⟩
    have hv := hsim w _ U.start 0 res hres
    have hrev0 : revPos ((0 : Fin (w.reverse.length + 2)).cast (by simp :
        w.reverse.length + 2 = w.length + 2)) = Fin.last (w.length + 1) := by
      ext; simp [revPos]
    rw [hrev0] at hv
    obtain ⟨k', hk'⟩ := hwalk w 0 (Nat.zero_le _) hv
    have hk0 : V.runAux w k' (V.start, 0) =
        some (res.map fun x => (x.1, x.2.rev.cast (by simp))) := hk'
    exact ⟨k', by rw [hk0]; rfl⟩
  · intro w
    have hc := U.runAux_card_isSome w.reverse (htot w.reverse)
    rcases Option.isSome_iff_exists.1 hc with ⟨res, hres⟩
    have hUeq := U.evalOrigin_eq_of_runAux w.reverse hres
    have hv := hsim w _ U.start 0 res hres
    have hrev0 : revPos ((0 : Fin (w.reverse.length + 2)).cast (by simp :
        w.reverse.length + 2 = w.length + 2)) = Fin.last (w.length + 1) := by
      ext; simp [revPos]
    rw [hrev0] at hv
    obtain ⟨k', hk'⟩ := hwalk w 0 (Nat.zero_le _) hv
    have hk0 : V.runAux w k' (V.start, 0) =
        some (res.map fun x => (x.1, x.2.rev.cast (by simp))) := hk'
    rw [V.evalOrigin_eq_of_runAux w hk0, hUeq]

end Lookahead2DFT

end Papers.arxiv_2301_09234
