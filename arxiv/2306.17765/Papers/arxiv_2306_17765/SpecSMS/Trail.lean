module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.ModDRUP
import Mathlib.Data.List.Dedup

/-!
# Synchronized Modular Trails and CDCL Measure for `specSMS`

This module defines the synchronized dual-solver trails, trail projections (`trailM`, `trailS`),
trail join (`joinTrails`), decision-level truncation (`truncate`), and the polynomial CDCL trail
weight (`cdclMeasure`) used to establish termination and soundness of `specSMS` (Section 3 and
Appendix A of *Speculative SAT Modulo SAT*, `arXiv:2306.17765`).

## Main definitions

* `SolverEntry`: per-solver trail entry (`.decision`, `.null` for `†`, `.localProp`, `.extProp`
  for `ext`/`⊥`).
* `JointEntry`, `JointTrail`: lock-step chronological trail recording decisions and propagations
  of both modules `S_m` and `S_s` with synchronized decision levels and immediate interface sharing.
* `trailM`, `trailS`, `litsM`, `litsS`, `varsM`, `varsS`, `joinTrails`: individual solver trail
  projections and the join assignment of `⟨S_s, S_m⟩`.
* `level`, `truncate`, `litLevelM`, `litLevelS`, `maxLevelM`, `maxLevelS`: decision levels and
  backjump truncation.
* `CDCLEntry`, `cdclMeasure`, `mainCDCLTrail`, `subCDCLTrailS`, `subCDCLTrailM`: standard CDCL
  trail measure (generalizing `Cslib.Algorithms.Lean.CDCL.Trail.measure` to arbitrary `V`) for
  lexicographic termination.
* `TrailWF`: well-formedness invariant for synchronized trails over databases `(dbS, dbM)`.

## Main results

* `TrailWF.joinTrails_sat_M`, `TrailWF.joinTrails_sat_S`: the join of synchronized trails agrees
  with every literal on both `S_m` and `S_s`.
* `TrailWF.truncate_wf`, `level_truncate`: decision-level truncation preserves well-formedness.
* `cdclMeasure_lt_cons`, `cdclMeasure_le`, `cdclMeasure_backjump_lt`: strict monotonicity of
  `cdclMeasure` under extension and backjumping.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section SynchronizedTrails

variable {V : Type*}

/-- A trail entry inside an individual `specSMS` solver module (`main.tex:303-321, 514-516, 1000`).
-/
inductive SolverEntry (V : Type*) where
  /-- A decision literal `l`. -/
  | decision (l : Literal V)
  /-- A dummy null marker `†` synchronizing decision levels when the other solver decides. -/
  | null
  /-- A literal `l` locally propagated using reason clause `reason`. -/
  | localProp (l : Literal V) (reason : Clause V)
  /-- An interface literal `l` propagated from the other solver (marked `ext` / `⊥`). -/
  | extProp (l : Literal V)
  deriving DecidableEq

/-- A synchronized event on the lock-step dual-solver trail (stored newest first). -/
inductive JointEntry (V : Type*) where
  /-- Main solver `S_m` decides `l`; if `shared = true`, `l` is also placed on `S_s` as `ext`. -/
  | decideM (l : Literal V) (shared : Bool)
  /-- Secondary solver `S_s` decides `l`; if `shared = true`, `l` is also placed on `S_m` as `ext`.
  -/
  | decideS (l : Literal V) (shared : Bool)
  /-- Main solver `S_m` propagates `l` from `reason`; shared to `S_s` if `shared = true`. -/
  | propM (l : Literal V) (reason : Clause V) (shared : Bool)
  /-- Secondary solver `S_s` propagates `l` from `reason`; shared to `S_m` if `shared = true`. -/
  | propS (l : Literal V) (reason : Clause V) (shared : Bool)
  deriving DecidableEq

/-- Synchronized dual-solver trail (newest entry at head). -/
abbrev JointTrail (V : Type*) := List (JointEntry V)

/-- Whether a joint trail entry increments the synchronized decision level. -/
@[expose] def JointEntry.isDecision : JointEntry V → Bool
  | .decideM _ _ | .decideS _ _ => true
  | .propM _ _ _ | .propS _ _ _ => false

/-- The literal assigned to `S_m` by a joint trail entry, if any. -/
@[expose] def JointEntry.litM : JointEntry V → Option (Literal V)
  | .decideM l _ => some l
  | .decideS l true => some l
  | .decideS _ false => none
  | .propM l _ _ => some l
  | .propS l _ true => some l
  | .propS _ _ false => none

/-- The literal assigned to `S_s` by a joint trail entry, if any. -/
@[expose] def JointEntry.litS : JointEntry V → Option (Literal V)
  | .decideS l _ => some l
  | .decideM l true => some l
  | .decideM _ false => none
  | .propS l _ _ => some l
  | .propM l _ true => some l
  | .propM _ _ false => none

/-- Project a joint trail to `S_m`'s individual solver trail (newest first). -/
@[expose] def trailM : JointTrail V → List (SolverEntry V)
  | [] => []
  | .decideM l _ :: rest => .decision l :: trailM rest
  | .decideS l true :: rest => .extProp l :: .null :: trailM rest
  | .decideS _ false :: rest => .null :: trailM rest
  | .propM l r _ :: rest => .localProp l r :: trailM rest
  | .propS l _ true :: rest => .extProp l :: trailM rest
  | .propS _ _ false :: rest => trailM rest

/-- Project a joint trail to `S_s`'s individual solver trail (newest first). -/
@[expose] def trailS : JointTrail V → List (SolverEntry V)
  | [] => []
  | .decideS l _ :: rest => .decision l :: trailS rest
  | .decideM l true :: rest => .extProp l :: .null :: trailS rest
  | .decideM _ false :: rest => .null :: trailS rest
  | .propS l r _ :: rest => .localProp l r :: trailS rest
  | .propM l _ true :: rest => .extProp l :: trailS rest
  | .propM _ _ false :: rest => trailS rest

/-- Literals assigned on an individual solver trail. -/
@[expose] def solverTrailLits : List (SolverEntry V) → List (Literal V)
  | [] => []
  | .decision l :: rest => l :: solverTrailLits rest
  | .null :: rest => solverTrailLits rest
  | .localProp l _ :: rest => l :: solverTrailLits rest
  | .extProp l :: rest => l :: solverTrailLits rest

/-- Literals assigned on `S_m`'s trail. -/
@[expose] def litsM (T : JointTrail V) : List (Literal V) := T.filterMap JointEntry.litM

/-- Literals assigned on `S_s`'s trail. -/
@[expose] def litsS (T : JointTrail V) : List (Literal V) := T.filterMap JointEntry.litS

/-- Variables assigned on `S_m`'s trail. -/
@[expose] def varsM (T : JointTrail V) : List V := (litsM T).map Prod.fst

/-- Variables assigned on `S_s`'s trail. -/
@[expose] def varsS (T : JointTrail V) : List V := (litsS T).map Prod.fst

theorem solverTrailLits_trailM (T : JointTrail V) :
    solverTrailLits (trailM T) = litsM T := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decideM l b => simp [trailM, solverTrailLits, litsM, JointEntry.litM, ih]
    | decideS l b =>
      cases b <;>
        simp [trailM, solverTrailLits, litsM, List.filterMap_cons, JointEntry.litM, ih]
    | propM l r b => simp [trailM, solverTrailLits, litsM, JointEntry.litM, ih]
    | propS l r b =>
      cases b <;>
        simp [trailM, solverTrailLits, litsM, List.filterMap_cons, JointEntry.litM, ih]

theorem solverTrailLits_trailS (T : JointTrail V) :
    solverTrailLits (trailS T) = litsS T := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decideM l b =>
      cases b <;>
        simp [trailS, solverTrailLits, litsS, List.filterMap_cons, JointEntry.litS, ih]
    | decideS l b => simp [trailS, solverTrailLits, litsS, JointEntry.litS, ih]
    | propM l r b =>
      cases b <;>
        simp [trailS, solverTrailLits, litsS, List.filterMap_cons, JointEntry.litS, ih]
    | propS l r b => simp [trailS, solverTrailLits, litsS, JointEntry.litS, ih]

/-- Join of the trails of `⟨S_s, S_m⟩` as a total Boolean assignment (`main.tex:580`): assigns
`v ↦ true` iff `(v, true)` appears on either `M_s` or `M_m`. -/
@[expose] def joinTrails [DecidableEq V] (Ms Mm : List (SolverEntry V)) (v : V) : Bool :=
  decide ((v, true) ∈ solverTrailLits Ms ∨ (v, true) ∈ solverTrailLits Mm)

/-- Synchronized decision level of a joint trail (number of decision entries). -/
@[expose] def level (T : JointTrail V) : ℕ := (T.filter JointEntry.isDecision).length

@[simp] theorem level_nil : level ([] : JointTrail V) = 0 := rfl

theorem level_cons (e : JointEntry V) (T : JointTrail V) :
    level (e :: T) = level T + if e.isDecision then 1 else 0 := by
  cases e <;> simp [level, List.filter_cons, JointEntry.isDecision]

theorem level_append (T₁ T₂ : JointTrail V) : level (T₁ ++ T₂) = level T₁ + level T₂ := by
  simp [level, List.filter_append]

/-- Truncate a synchronized trail back to decision level `k` (`M_s^k`, `M_m^k`). -/
@[expose] def truncate : JointTrail V → ℕ → JointTrail V
  | [], _ => []
  | e :: rest, k => if level (e :: rest) ≤ k then e :: rest else truncate rest k

theorem truncate_of_le {T : JointTrail V} {k : ℕ} (h : level T ≤ k) :
    truncate T k = T := by
  cases T with
  | nil => rfl
  | cons e rest => simp [truncate, h]

theorem level_truncate (T : JointTrail V) (k : ℕ) :
    level (truncate T k) = min (level T) k := by
  induction T with
  | nil => simp [truncate]
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ k
    · simp [truncate, hle]
    · simp only [truncate, hle, ↓reduceIte, ih]
      have hstep := level_cons e rest
      cases hdec : e.isDecision <;> simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        omega

/-- Every truncated trail is a suffix of the original trail. -/
theorem exists_append_truncate (T : JointTrail V) (k : ℕ) :
    ∃ pre : JointTrail V, T = pre ++ truncate T k ∧
      ∀ e ∈ pre, ¬ (level (truncate T k) < k) := by
  induction T with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h⟩
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ k
    · exact ⟨[], by simp [truncate, hle], fun _ h => by simp at h⟩
    · obtain ⟨pre, hpre, _⟩ := ih
      have htr : truncate (e :: rest) k = truncate rest k := by simp [truncate, hle]
      refine ⟨e :: pre, by rw [htr, List.cons_append, ← hpre], fun _ _ => ?_⟩
      rw [htr, level_truncate]
      have hstep := level_cons e rest
      cases hdec : e.isDecision <;> simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        omega

/-- Split `T` at decision level `k` into the prefix above level `k` and `truncate T k`. -/
@[expose] def aboveLevel : JointTrail V → ℕ → JointTrail V
  | [], _ => []
  | e :: rest, k => if level (e :: rest) ≤ k then [] else e :: aboveLevel rest k

theorem aboveLevel_append_truncate (T : JointTrail V) (k : ℕ) :
    aboveLevel T k ++ truncate T k = T := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ k
    · simp [aboveLevel, truncate, hle]
    · simp [aboveLevel, truncate, hle, ih]

theorem level_aboveLevel_of_le {T : JointTrail V} {k : ℕ} (h : k ≤ level T) :
    level (aboveLevel T k) = level T - k := by
  have h1 := congrArg level (aboveLevel_append_truncate T k)
  rw [level_append, level_truncate, Nat.min_eq_right h] at h1
  omega

/-- Decision level at which literal `l` appears on `S_m`'s trail (or `0` if absent). -/
@[expose] def litLevelM [DecidableEq V] : JointTrail V → Literal V → ℕ
  | [], _ => 0
  | e :: rest, l =>
    if e.litM = some l then level (e :: rest) else litLevelM rest l

/-- Decision level at which literal `l` appears on `S_s`'s trail (or `0` if absent). -/
@[expose] def litLevelS [DecidableEq V] : JointTrail V → Literal V → ℕ
  | [], _ => 0
  | e :: rest, l =>
    if e.litS = some l then level (e :: rest) else litLevelS rest l

/-- Maximum decision level among the negations of literals in clause `c` on `S_m`. -/
@[expose] def maxLevelM [DecidableEq V] (T : JointTrail V) (c : Clause V) : ℕ :=
  c.foldl (fun acc l => max acc (litLevelM T l.negate)) 0

/-- Maximum decision level among the negations of literals in clause `c` on `S_s`. -/
@[expose] def maxLevelS [DecidableEq V] (T : JointTrail V) (c : Clause V) : ℕ :=
  c.foldl (fun acc l => max acc (litLevelS T l.negate)) 0

private theorem foldl_max_le_iff {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init b : ℕ),
      l.foldl (fun acc x => max acc (f x)) init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, f x ≤ b
  | [], init, b => by simp
  | x :: xs, init, b => by
    simp only [List.foldl_cons, foldl_max_le_iff f xs, Nat.max_le, List.mem_cons,
      forall_eq_or_imp]
    tauto

theorem litLevelM_le_maxLevelM [DecidableEq V] {T : JointTrail V} {c : Clause V} {l : Literal V}
    (hl : l ∈ c) : litLevelM T l.negate ≤ maxLevelM T c :=
  ((foldl_max_le_iff (fun x : Literal V => litLevelM T x.negate) c 0 (maxLevelM T c)).1
    (Nat.le_refl _)).2 l hl

theorem maxLevelM_le_iff [DecidableEq V] {T : JointTrail V} {c : Clause V} {b : ℕ} :
    maxLevelM T c ≤ b ↔ ∀ l ∈ c, litLevelM T l.negate ≤ b := by
  simpa [maxLevelM] using
    foldl_max_le_iff (fun x : Literal V => litLevelM T x.negate) c 0 b

theorem exists_mem_litLevelM_eq_maxLevelM [DecidableEq V] {T : JointTrail V} {c : Clause V}
    (hpos : 0 < maxLevelM T c) :
    ∃ l ∈ c, litLevelM T l.negate = maxLevelM T c := by
  by_contra hnone
  push Not at hnone
  have hle : maxLevelM T c ≤ maxLevelM T c - 1 := by
    rw [maxLevelM_le_iff]
    intro l hl
    have hlt := litLevelM_le_maxLevelM (T := T) hl
    have hne := hnone l hl
    omega
  omega

theorem litLevelS_le_maxLevelS [DecidableEq V] {T : JointTrail V} {c : Clause V} {l : Literal V}
    (hl : l ∈ c) : litLevelS T l.negate ≤ maxLevelS T c :=
  ((foldl_max_le_iff (fun x : Literal V => litLevelS T x.negate) c 0 (maxLevelS T c)).1
    (Nat.le_refl _)).2 l hl

theorem maxLevelS_le_iff [DecidableEq V] {T : JointTrail V} {c : Clause V} {b : ℕ} :
    maxLevelS T c ≤ b ↔ ∀ l ∈ c, litLevelS T l.negate ≤ b := by
  simpa [maxLevelS] using
    foldl_max_le_iff (fun x : Literal V => litLevelS T x.negate) c 0 b

theorem exists_mem_litLevelS_eq_maxLevelS [DecidableEq V] {T : JointTrail V} {c : Clause V}
    (hpos : 0 < maxLevelS T c) :
    ∃ l ∈ c, litLevelS T l.negate = maxLevelS T c := by
  by_contra hnone
  push Not at hnone
  have hle : maxLevelS T c ≤ maxLevelS T c - 1 := by
    rw [maxLevelS_le_iff]
    intro l hl
    have hlt := litLevelS_le_maxLevelS (T := T) hl
    have hne := hnone l hl
    omega
  omega

theorem mem_litsM_truncate_of_litLevelM_le [DecidableEq V] {T : JointTrail V} {l : Literal V}
    {k : ℕ} (hl : l ∈ litsM T) (hlev : litLevelM T l ≤ k) :
    l ∈ litsM (truncate T k) := by
  induction T with
  | nil => simp [litsM] at hl
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ k
    · rwa [truncate_of_le hle]
    · simp only [truncate, hle, ↓reduceIte]
      have hne : e.litM ≠ some l := by
        intro hEq
        simp only [litLevelM, hEq, ↓reduceIte] at hlev
        omega
      simp only [litLevelM, hne, ↓reduceIte] at hlev
      have hl' : l ∈ litsM rest := by
        simp only [litsM, List.filterMap_cons] at hl
        cases hopt : e.litM with
        | none => rw [hopt] at hl; exact hl
        | some u =>
          rw [hopt] at hl hne
          simp only [List.mem_cons] at hl
          rcases hl with rfl | htail
          · exact absurd rfl hne
          · exact htail
      exact ih hl' hlev

theorem mem_litsS_truncate_of_litLevelS_le [DecidableEq V] {T : JointTrail V} {l : Literal V}
    {k : ℕ} (hl : l ∈ litsS T) (hlev : litLevelS T l ≤ k) :
    l ∈ litsS (truncate T k) := by
  induction T with
  | nil => simp [litsS] at hl
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ k
    · rwa [truncate_of_le hle]
    · simp only [truncate, hle, ↓reduceIte]
      have hne : e.litS ≠ some l := by
        intro hEq
        simp only [litLevelS, hEq, ↓reduceIte] at hlev
        omega
      simp only [litLevelS, hne, ↓reduceIte] at hlev
      have hl' : l ∈ litsS rest := by
        simp only [litsS, List.filterMap_cons] at hl
        cases hopt : e.litS with
        | none => rw [hopt] at hl; exact hl
        | some u =>
          rw [hopt] at hl hne
          simp only [List.mem_cons] at hl
          rcases hl with rfl | htail
          · exact absurd rfl hne
          · exact htail
      exact ih hl' hlev

theorem litLevelM_le_level [DecidableEq V] (T : JointTrail V) (l : Literal V) :
    litLevelM T l ≤ level T := by
  induction T with
  | nil => simp [litLevelM]
  | cons e rest ih =>
    unfold litLevelM
    split
    · exact Nat.le_refl _
    · have hstep := level_cons e rest
      cases hdec : e.isDecision <;> simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        omega

theorem litLevelS_le_level [DecidableEq V] (T : JointTrail V) (l : Literal V) :
    litLevelS T l ≤ level T := by
  induction T with
  | nil => simp [litLevelS]
  | cons e rest ih =>
    unfold litLevelS
    split
    · exact Nat.le_refl _
    · have hstep := level_cons e rest
      cases hdec : e.isDecision <;> simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        omega

theorem litLevelM_eq_of_append [DecidableEq V] {pre suf : JointTrail V} {l : Literal V}
    (hnot : l ∉ litsM pre) : litLevelM (pre ++ suf) l = litLevelM suf l := by
  induction pre with
  | nil => rfl
  | cons e rest ih =>
    have hne : e.litM ≠ some l := by
      intro hEq
      apply hnot
      simp [litsM, hEq]
    have hnot' : l ∉ litsM rest := by
      intro hl
      apply hnot
      simp only [litsM, List.filterMap_cons]
      cases hopt : e.litM with
      | none => exact hl
      | some u => exact List.mem_cons_of_mem u hl
    simp only [List.cons_append, litLevelM, hne, ↓reduceIte]
    exact ih hnot'

theorem litLevelS_eq_of_append [DecidableEq V] {pre suf : JointTrail V} {l : Literal V}
    (hnot : l ∉ litsS pre) : litLevelS (pre ++ suf) l = litLevelS suf l := by
  induction pre with
  | nil => rfl
  | cons e rest ih =>
    have hne : e.litS ≠ some l := by
      intro hEq
      apply hnot
      simp [litsS, hEq]
    have hnot' : l ∉ litsS rest := by
      intro hl
      apply hnot
      simp only [litsS, List.filterMap_cons]
      cases hopt : e.litS with
      | none => exact hl
      | some u => exact List.mem_cons_of_mem u hl
    simp only [List.cons_append, litLevelS, hne, ↓reduceIte]
    exact ih hnot'

/-- A trail falsifies a clause `c` in `S_m` iff every literal of `c` has its negation in `litsM T`.
-/
@[expose] def FalsifiesM (T : JointTrail V) (c : Clause V) : Prop :=
  ∀ l ∈ c, l.negate ∈ litsM T

/-- A trail falsifies a clause `c` in `S_s` iff every literal of `c` has its negation in `litsS T`.
-/
@[expose] def FalsifiesS (T : JointTrail V) (c : Clause V) : Prop :=
  ∀ l ∈ c, l.negate ∈ litsS T

/-- No clause in `db` is falsified or unit under `litsM T` (the `SPECM_m` quiescence precondition
of Table 4, `main.tex:1070`). -/
@[expose] def NoConflictOrUnitM (db : CNF V) (T : JointTrail V) : Prop :=
  (∀ c ∈ db, ¬ FalsifiesM T c) ∧
  (∀ c ∈ db, ∀ l ∈ c, l.1 ∉ varsM T → ∃ l' ∈ c, l' ≠ l ∧ l'.negate ∉ litsM T)

/-- Well-formedness invariant for a synchronized trail `T` over databases `(dbS, dbM)`, interface
`I`, and finite variable universe `V_all`. -/
structure TrailWF (I : V → Bool) (V_all : List V) (dbS dbM : CNF V) (T : JointTrail V) : Prop where
  /-- Every variable appears at most once on `S_m`'s trail. -/
  nodupM : (varsM T).Nodup
  /-- Every variable appears at most once on `S_s`'s trail. -/
  nodupS : (varsS T).Nodup
  /-- All variables on `S_m`'s trail lie in `V_all`. -/
  varsM_sub : ∀ x ∈ varsM T, x ∈ V_all
  /-- All variables on `S_s`'s trail lie in `V_all`. -/
  varsS_sub : ∀ x ∈ varsS T, x ∈ V_all
  /-- Every entry's `shared` flag matches `I l.1`. -/
  shared_ok : ∀ e ∈ T, match e with
    | .decideM l b | .decideS l b | .propM l _ b | .propS l _ b => b = I l.1
  /-- Non-interface variables never appear on both trails. -/
  disjoint_local : ∀ x, I x = false → x ∈ varsM T → x ∉ varsS T
  /-- Every propagation entry has its reason clause in the solver's database, with all other
  literals falsified strictly earlier on that solver's trail. -/
  reasons : ∀ pre e suf, T = pre ++ e :: suf →
    (∀ l r b, e = .propM l r b → r ∈ dbM ∧ l ∈ r ∧ ∀ l' ∈ r, l' ≠ l → l'.negate ∈ litsM suf) ∧
    (∀ l r b, e = .propS l r b → r ∈ dbS ∧ l ∈ r ∧ ∀ l' ∈ r, l' ≠ l → l'.negate ∈ litsS suf)

theorem TrailWF.nil (I : V → Bool) (V_all : List V) (dbS dbM : CNF V) :
    TrailWF I V_all dbS dbM [] where
  nodupM := List.nodup_nil
  nodupS := List.nodup_nil
  varsM_sub _ h := by simp [varsM, litsM] at h
  varsS_sub _ h := by simp [varsS, litsS] at h
  shared_ok _ h := by simp at h
  disjoint_local _ _ h := by simp [varsM, litsM] at h
  reasons pre e suf h := by cases pre <;> simp at h

theorem TrailWF.mono_db {I : V → Bool} {V_all : List V} {dbS dbM dbS' dbM' : CNF V}
    {T : JointTrail V} (h : TrailWF I V_all dbS dbM T)
    (hS : ∀ c ∈ dbS, c ∈ dbS') (hM : ∀ c ∈ dbM, c ∈ dbM') :
    TrailWF I V_all dbS' dbM' T where
  nodupM := h.nodupM
  nodupS := h.nodupS
  varsM_sub := h.varsM_sub
  varsS_sub := h.varsS_sub
  shared_ok := h.shared_ok
  disjoint_local := h.disjoint_local
  reasons pre e suf hT := by
    obtain ⟨h1, h2⟩ := h.reasons pre e suf hT
    exact ⟨fun l r b he => let ⟨hr, hl, hf⟩ := h1 l r b he; ⟨hM r hr, hl, hf⟩,
           fun l r b he => let ⟨hr, hl, hf⟩ := h2 l r b he; ⟨hS r hr, hl, hf⟩⟩

theorem TrailWF.of_append_right {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {pre suf : JointTrail V} (h : TrailWF I V_all dbS dbM (pre ++ suf)) :
    TrailWF I V_all dbS dbM suf where
  nodupM := by
    have hnd := h.nodupM
    simp only [varsM, litsM, List.filterMap_append, List.map_append] at hnd
    exact (List.nodup_append.1 hnd).2.1
  nodupS := by
    have hnd := h.nodupS
    simp only [varsS, litsS, List.filterMap_append, List.map_append] at hnd
    exact (List.nodup_append.1 hnd).2.1
  varsM_sub x hx := h.varsM_sub x (by
    simp only [varsM, litsM, List.filterMap_append, List.map_append, List.mem_append]
    exact Or.inr hx)
  varsS_sub x hx := h.varsS_sub x (by
    simp only [varsS, litsS, List.filterMap_append, List.map_append, List.mem_append]
    exact Or.inr hx)
  shared_ok e he := h.shared_ok e (List.mem_append_right _ he)
  disjoint_local x hIx hxM hxS :=
    h.disjoint_local x hIx
      (by simp only [varsM, litsM, List.filterMap_append, List.map_append, List.mem_append]
          exact Or.inr hxM)
      (by simp only [varsS, litsS, List.filterMap_append, List.map_append, List.mem_append]
          exact Or.inr hxS)
  reasons p e s hs := h.reasons (pre ++ p) e s (by rw [hs, List.append_assoc])

theorem TrailWF.truncate_wf {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (h : TrailWF I V_all dbS dbM T) (k : ℕ) :
    TrailWF I V_all dbS dbM (truncate T k) := by
  have hsplit := aboveLevel_append_truncate T k
  rw [← hsplit] at h
  exact h.of_append_right

/-- Under `TrailWF`, interface literals are synchronized identically on `S_m` and `S_s`. -/
theorem TrailWF.mem_litsM_iff_mem_litsS_of_shared {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T)
    {l : Literal V} (hl : I l.1 = true) : l ∈ litsM T ↔ l ∈ litsS T := by
  simp only [litsM, litsS, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hM⟩
    refine ⟨e, he, ?_⟩
    have hsh := h.shared_ok e he
    cases e with
    | decideM l' b =>
      simp only [JointEntry.litM, Option.some.injEq] at hM
      subst hM; subst hsh; simp [JointEntry.litS, hl]
    | decideS l' b =>
      cases b
      · simp [JointEntry.litM] at hM
      · simp only [JointEntry.litM, Option.some.injEq] at hM
        subst hM; rfl
    | propM l' r b =>
      simp only [JointEntry.litM, Option.some.injEq] at hM
      subst hM; subst hsh; simp [JointEntry.litS, hl]
    | propS l' r b =>
      cases b
      · simp [JointEntry.litM] at hM
      · simp only [JointEntry.litM, Option.some.injEq] at hM
        subst hM; rfl
  · rintro ⟨e, he, hS⟩
    refine ⟨e, he, ?_⟩
    have hsh := h.shared_ok e he
    cases e with
    | decideS l' b =>
      simp only [JointEntry.litS, Option.some.injEq] at hS
      subst hS; subst hsh; simp [JointEntry.litM, hl]
    | decideM l' b =>
      cases b
      · simp [JointEntry.litS] at hS
      · simp only [JointEntry.litS, Option.some.injEq] at hS
        subst hS; rfl
    | propS l' r b =>
      simp only [JointEntry.litS, Option.some.injEq] at hS
      subst hS; subst hsh; simp [JointEntry.litM, hl]
    | propM l' r b =>
      cases b
      · simp [JointEntry.litS] at hS
      · simp only [JointEntry.litS, Option.some.injEq] at hS
        subst hS; rfl

theorem mem_varsM_of_mem_litsM {T : JointTrail V} {l : Literal V} (h : l ∈ litsM T) :
    l.1 ∈ varsM T := List.mem_map.2 ⟨l, h, rfl⟩

theorem mem_varsS_of_mem_litsS {T : JointTrail V} {l : Literal V} (h : l ∈ litsS T) :
    l.1 ∈ varsS T := List.mem_map.2 ⟨l, h, rfl⟩

private theorem nodup_map_fst_ne {l : List (Literal V)} (hnd : (l.map Prod.fst).Nodup)
    {v : V} {b₁ b₂ : Bool} (h1 : (v, b₁) ∈ l) (h2 : (v, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => simp at h1
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with h2eq | h2'
    · cases h2eq; rfl
    · exfalso; exact hnd.1 (List.mem_map.2 ⟨(v, b₂), h2', rfl⟩)
    · exfalso; subst h2eq; exact hnd.1 (List.mem_map.2 ⟨(v, b₁), h1', rfl⟩)
    · exact ih hnd.2 h1' h2'

theorem TrailWF.negate_not_mem_litsM {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (h : TrailWF I V_all dbS dbM T) {l : Literal V} (hl : l ∈ litsM T) :
    l.negate ∉ litsM T := by
  intro hneg
  rcases l with ⟨v, b⟩
  have hEq := nodup_map_fst_ne h.nodupM hl (by simpa [Std.Sat.Literal.negate] using hneg)
  cases b <;> cases hEq

theorem TrailWF.negate_not_mem_litsS {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (h : TrailWF I V_all dbS dbM T) {l : Literal V} (hl : l ∈ litsS T) :
    l.negate ∉ litsS T := by
  intro hneg
  rcases l with ⟨v, b⟩
  have hEq := nodup_map_fst_ne h.nodupS hl (by simpa [Std.Sat.Literal.negate] using hneg)
  cases b <;> cases hEq

/-- The join of `trailS T` and `trailM T` satisfies every literal on `S_m`'s trail. -/
theorem TrailWF.joinTrails_sat_M [DecidableEq V] {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T)
    {l : Literal V} (hl : l ∈ litsM T) :
    Literal.eval (joinTrails (trailS T) (trailM T)) l = true := by
  rcases l with ⟨v, b⟩
  rw [Literal.eval_eq_true_iff]
  simp only [joinTrails, solverTrailLits_trailS, solverTrailLits_trailM]
  cases b with
  | true => exact decide_eq_true (Or.inr hl)
  | false =>
    rw [decide_eq_false_iff_not]
    rintro (hS | hM)
    · cases hIv : I v with
      | false =>
        exact h.disjoint_local v hIv (mem_varsM_of_mem_litsM hl) (mem_varsS_of_mem_litsS hS)
      | true =>
        have hM' := (h.mem_litsM_iff_mem_litsS_of_shared hIv).2 hS
        exact h.negate_not_mem_litsM hl (by simpa [Std.Sat.Literal.negate] using hM')
    · exact h.negate_not_mem_litsM hl (by simpa [Std.Sat.Literal.negate] using hM)

/-- The join of `trailS T` and `trailM T` satisfies every literal on `S_s`'s trail. -/
theorem TrailWF.joinTrails_sat_S [DecidableEq V] {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T)
    {l : Literal V} (hl : l ∈ litsS T) :
    Literal.eval (joinTrails (trailS T) (trailM T)) l = true := by
  rcases l with ⟨v, b⟩
  rw [Literal.eval_eq_true_iff]
  simp only [joinTrails, solverTrailLits_trailS, solverTrailLits_trailM]
  cases b with
  | true => exact decide_eq_true (Or.inl hl)
  | false =>
    rw [decide_eq_false_iff_not]
    rintro (hS | hM)
    · exact h.negate_not_mem_litsS hl (by simpa [Std.Sat.Literal.negate] using hS)
    · cases hIv : I v with
      | false =>
        exact h.disjoint_local v hIv (mem_varsM_of_mem_litsM hM) (mem_varsS_of_mem_litsS hl)
      | true =>
        have hS' := (h.mem_litsM_iff_mem_litsS_of_shared hIv).1 hM
        exact h.negate_not_mem_litsS hl (by simpa [Std.Sat.Literal.negate] using hS')

/-- If `T` has no falsified clause in `φ` and assigns every variable of `φ` on `S_m`, then
`joinTrails` evaluates `φ` to `true`. -/
theorem TrailWF.eval_joinTrails_of_complete_M [DecidableEq V] {I : V → Bool} {V_all : List V}
    {dbS dbM φ : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T)
    (hnoconf : ∀ c ∈ φ, ¬ FalsifiesM T c) (htotal : ∀ v ∈ φ.vars, v ∈ varsM T) :
    φ.eval (joinTrails (trailS T) (trailM T)) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  by_contra hfalse
  apply hnoconf c hc
  intro l hl
  have hv : l.1 ∈ varsM T := htotal l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
  obtain ⟨u, hu, hufst⟩ := List.mem_map.1 hv
  rcases l with ⟨v, b⟩
  rcases u with ⟨v', b'⟩
  simp only at hufst
  subst hufst
  by_cases hb : b' = b
  · subst hb
    have hsat := h.joinTrails_sat_M hu
    have hctrue : c.eval (joinTrails (trailS T) (trailM T)) = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨(v', b'), hl, (Literal.eval_eq_true_iff _ _).1 hsat⟩
    exact absurd hctrue hfalse
  · have hneg : Std.Sat.Literal.negate (v', b) = (v', b') := by
      cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
    rwa [hneg]

/-- If `T` has no falsified clause in `φ` and assigns every variable of `φ` on `S_s`, then
`joinTrails` evaluates `φ` to `true`. -/
theorem TrailWF.eval_joinTrails_of_complete_S [DecidableEq V] {I : V → Bool} {V_all : List V}
    {dbS dbM φ : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T)
    (hnoconf : ∀ c ∈ φ, ¬ FalsifiesS T c) (htotal : ∀ v ∈ φ.vars, v ∈ varsS T) :
    φ.eval (joinTrails (trailS T) (trailM T)) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  by_contra hfalse
  apply hnoconf c hc
  intro l hl
  have hv : l.1 ∈ varsS T := htotal l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
  obtain ⟨u, hu, hufst⟩ := List.mem_map.1 hv
  rcases l with ⟨v, b⟩
  rcases u with ⟨v', b'⟩
  simp only at hufst
  subst hufst
  by_cases hb : b' = b
  · subst hb
    have hsat := h.joinTrails_sat_S hu
    have hctrue : c.eval (joinTrails (trailS T) (trailM T)) = true :=
      (Clause.eval_eq_true_iff _ _).2 ⟨(v', b'), hl, (Literal.eval_eq_true_iff _ _).1 hsat⟩
    exact absurd hctrue hfalse
  · have hneg : Std.Sat.Literal.negate (v', b) = (v', b') := by
      cases b <;> cases b' <;> simp_all [Std.Sat.Literal.negate]
    rwa [hneg]

private theorem nodup_length_le_dedup {α : Type*} [DecidableEq α] {l V_all : List α}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ V_all) : l.length ≤ V_all.dedup.length := by
  have haux : ∀ {a b : List α}, a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd' hsub'
      rw [List.nodup_cons] at hnd'
      have hx : x ∈ b := hsub' x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∈ b.erase x := by
        intro y hy
        have hne : y ≠ x := fun hEq => hnd'.1 (hEq ▸ hy)
        exact (List.mem_erase_of_ne hne).2 (hsub' y (List.mem_cons_of_mem _ hy))
      have hih := ih hnd'.2 hxs
      have her := List.length_erase_of_mem hx
      have hpos : 0 < b.length := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega
  exact haux hnd (fun x hx => List.mem_dedup.2 (hsub x hx))

theorem TrailWF.length_litsM_le [DecidableEq V] {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T) :
    (litsM T).length ≤ V_all.dedup.length := by
  have := nodup_length_le_dedup h.nodupM h.varsM_sub
  simpa [varsM] using this

theorem TrailWF.length_litsS_le [DecidableEq V] {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (h : TrailWF I V_all dbS dbM T) :
    (litsS T).length ≤ V_all.dedup.length := by
  have := nodup_length_le_dedup h.nodupS h.varsS_sub
  simpa [varsS] using this

end SynchronizedTrails

section CDCLMeasure

variable {V : Type*}

/-- A pure single-solver CDCL trail entry (literal + decision flag), polymorphic in `V`
(mirroring `Cslib.Algorithms.Lean.CDCL.Entry`). -/
structure CDCLEntry (V : Type*) where
  /-- The assigned literal. -/
  lit : Literal V
  /-- Whether the literal was decided (`true`) or implied (`false`). -/
  decision : Bool
  deriving DecidableEq

/-- Decision level of a pure CDCL trail. -/
@[expose] def cdclLevel (M : List (CDCLEntry V)) : ℕ :=
  (M.filter CDCLEntry.decision).length

/-- Polynomial trail weight (mirroring `Cslib.Algorithms.Lean.CDCL.Trail.measure`): each entry at
decision level `k` has weight `(n + 1)^(n - k)`. -/
@[expose] def cdclMeasure (n : ℕ) : List (CDCLEntry V) → ℕ
  | [] => 0
  | e :: M => cdclMeasure n M + (n + 1) ^ (n - cdclLevel (e :: M))

@[simp] theorem cdclLevel_nil : cdclLevel ([] : List (CDCLEntry V)) = 0 := rfl

theorem cdclLevel_cons (e : CDCLEntry V) (M : List (CDCLEntry V)) :
    cdclLevel (e :: M) = cdclLevel M + if e.decision then 1 else 0 := by
  cases h : e.decision <;> simp [cdclLevel, h]

theorem cdclLevel_le_length (M : List (CDCLEntry V)) : cdclLevel M ≤ M.length :=
  List.length_filter_le _ _

theorem cdclLevel_le_append (N M : List (CDCLEntry V)) : cdclLevel M ≤ cdclLevel (N ++ M) := by
  simp [cdclLevel, List.filter_append]

theorem cdclMeasure_lt_cons (n : ℕ) (e : CDCLEntry V) (M : List (CDCLEntry V)) :
    cdclMeasure n M < cdclMeasure n (e :: M) := by
  simp only [cdclMeasure]
  have hpos : 0 < (n + 1) ^ (n - cdclLevel (e :: M)) := Nat.pow_pos (Nat.succ_pos n)
  omega

theorem cdclMeasure_append_le (n : ℕ) (N M : List (CDCLEntry V)) :
    cdclMeasure n (N ++ M) ≤ cdclMeasure n M + N.length * (n + 1) ^ (n - cdclLevel M) := by
  induction N with
  | nil => simp
  | cons e rest ih =>
    simp only [List.cons_append, cdclMeasure, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hlev : cdclLevel M ≤ cdclLevel (e :: (rest ++ M)) := by
      have h1 := cdclLevel_le_append rest M
      have h2 := cdclLevel_cons e (rest ++ M)
      omega
    have hpow : (n + 1) ^ (n - cdclLevel (e :: (rest ++ M))) ≤ (n + 1) ^ (n - cdclLevel M) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.sub_le_sub_left hlev n)
    omega

theorem cdclMeasure_le (n : ℕ) (M : List (CDCLEntry V)) :
    cdclMeasure n M ≤ M.length * (n + 1) ^ n := by
  have h := cdclMeasure_append_le n M []
  simpa [cdclMeasure] using h

/-- Fundamental CDCL backjump strict-increase lemma: replacing a suffix `N ++ ⟨d, true⟩` above
`M₀` with a single implied literal `⟨l, false⟩` strictly increases `cdclMeasure n` whenever
`(N ++ ⟨d, true⟩ :: M₀).length ≤ n`. -/
theorem cdclMeasure_backjump_lt {n : ℕ} {N M₀ : List (CDCLEntry V)} {d l : Literal V}
    (hlen : (N ++ ⟨d, true⟩ :: M₀).length ≤ n) :
    cdclMeasure n (N ++ ⟨d, true⟩ :: M₀) < cdclMeasure n (⟨l, false⟩ :: M₀) := by
  have h1 := cdclMeasure_append_le n N (⟨d, true⟩ :: M₀)
  have hstep : cdclMeasure n (⟨d, true⟩ :: M₀) =
      cdclMeasure n M₀ + (n + 1) ^ (n - (cdclLevel M₀ + 1)) := by
    simp [cdclMeasure, cdclLevel_cons]
  have hlev_d : cdclLevel (⟨d, true⟩ :: M₀) = cdclLevel M₀ + 1 := by
    simp [cdclLevel_cons]
  have hlev_lt : cdclLevel M₀ + 1 ≤ n := by
    have h2 : cdclLevel (⟨d, true⟩ :: M₀) ≤ (N ++ ⟨d, true⟩ :: M₀).length :=
      Nat.le_trans (cdclLevel_le_append N _) (cdclLevel_le_length _)
    omega
  have hNlen : N.length + 1 ≤ n := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hnew : cdclMeasure n (⟨l, false⟩ :: M₀) =
      cdclMeasure n M₀ + (n + 1) ^ (n - cdclLevel M₀) := by
    simp [cdclMeasure, cdclLevel_cons]
  have hexp : n - cdclLevel M₀ = (n - (cdclLevel M₀ + 1)) + 1 := by omega
  have hpow_eq : (n + 1) ^ (n - cdclLevel M₀) =
      (n + 1) * (n + 1) ^ (n - (cdclLevel M₀ + 1)) := by
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have hpow_pos : 0 < (n + 1) ^ (n - (cdclLevel M₀ + 1)) := Nat.pow_pos (Nat.succ_pos n)
  rw [hlev_d, hstep] at h1
  rw [hnew, hpow_eq]
  have hmul : (N.length + 1) * (n + 1) ^ (n - (cdclLevel M₀ + 1)) <
      (n + 1) * (n + 1) ^ (n - (cdclLevel M₀ + 1)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
  have hsum : cdclMeasure n M₀ + (n + 1) ^ (n - (cdclLevel M₀ + 1)) +
      N.length * (n + 1) ^ (n - (cdclLevel M₀ + 1)) =
      cdclMeasure n M₀ + (N.length + 1) * (n + 1) ^ (n - (cdclLevel M₀ + 1)) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Extract `S_m`'s pure CDCL trail from a joint trail (treating `decideM` as decisions, `propM`
and shared `propS` as implied; used on trails with no `decideS` entries). -/
@[expose] def mainCDCLTrail : JointTrail V → List (CDCLEntry V)
  | [] => []
  | .decideM l _ :: rest => ⟨l, true⟩ :: mainCDCLTrail rest
  | .decideS l true :: rest => ⟨l, false⟩ :: mainCDCLTrail rest
  | .decideS _ false :: rest => mainCDCLTrail rest
  | .propM l _ _ :: rest => ⟨l, false⟩ :: mainCDCLTrail rest
  | .propS l _ true :: rest => ⟨l, false⟩ :: mainCDCLTrail rest
  | .propS _ _ false :: rest => mainCDCLTrail rest

/-- Extract `S_s`'s pure CDCL trail from a joint trail (treating `decideS` as decisions, `propS`
and shared `propM` as implied; used on suffixes above `specLevel` with no `decideM` entries). -/
@[expose] def secCDCLTrail : JointTrail V → List (CDCLEntry V)
  | [] => []
  | .decideS l _ :: rest => ⟨l, true⟩ :: secCDCLTrail rest
  | .decideM l true :: rest => ⟨l, false⟩ :: secCDCLTrail rest
  | .decideM _ false :: rest => secCDCLTrail rest
  | .propS l _ _ :: rest => ⟨l, false⟩ :: secCDCLTrail rest
  | .propM l _ true :: rest => ⟨l, false⟩ :: secCDCLTrail rest
  | .propM _ _ false :: rest => secCDCLTrail rest

theorem mainCDCLTrail_append (T₁ T₂ : JointTrail V) :
    mainCDCLTrail (T₁ ++ T₂) = mainCDCLTrail T₁ ++ mainCDCLTrail T₂ := by
  induction T₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decideM l b => simp [mainCDCLTrail, ih]
    | decideS l b => cases b <;> simp [mainCDCLTrail, ih]
    | propM l r b => simp [mainCDCLTrail, ih]
    | propS l r b => cases b <;> simp [mainCDCLTrail, ih]

theorem secCDCLTrail_append (T₁ T₂ : JointTrail V) :
    secCDCLTrail (T₁ ++ T₂) = secCDCLTrail T₁ ++ secCDCLTrail T₂ := by
  induction T₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decideM l b => cases b <;> simp [secCDCLTrail, ih]
    | decideS l b => simp [secCDCLTrail, ih]
    | propM l r b => cases b <;> simp [secCDCLTrail, ih]
    | propS l r b => simp [secCDCLTrail, ih]

theorem length_mainCDCLTrail (T : JointTrail V) :
    (mainCDCLTrail T).length = (litsM T).length := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decideM l b => simp [mainCDCLTrail, litsM, JointEntry.litM, ih]
    | decideS l b =>
      cases b <;> simp [mainCDCLTrail, litsM, List.filterMap_cons, JointEntry.litM, ih]
    | propM l r b => simp [mainCDCLTrail, litsM, JointEntry.litM, ih]
    | propS l r b =>
      cases b <;> simp [mainCDCLTrail, litsM, List.filterMap_cons, JointEntry.litM, ih]

theorem length_secCDCLTrail (T : JointTrail V) :
    (secCDCLTrail T).length = (litsS T).length := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decideM l b =>
      cases b <;> simp [secCDCLTrail, litsS, List.filterMap_cons, JointEntry.litS, ih]
    | decideS l b => simp [secCDCLTrail, litsS, JointEntry.litS, ih]
    | propM l r b =>
      cases b <;> simp [secCDCLTrail, litsS, List.filterMap_cons, JointEntry.litS, ih]
    | propS l r b => simp [secCDCLTrail, litsS, JointEntry.litS, ih]

/-- If `T` has no `decideS` entries and `k < level T`, then `mainCDCLTrail T` splits as
`N ++ ⟨d, true⟩ :: mainCDCLTrail (truncate T k)`. -/
theorem mainCDCLTrail_split_of_lt {T : JointTrail V} {k : ℕ}
    (hnoS : ∀ e ∈ T, ∀ l b, e ≠ .decideS l b) (hlt : k < level T) :
    ∃ N d, mainCDCLTrail T = N ++ ⟨d, true⟩ :: mainCDCLTrail (truncate T k) := by
  induction T with
  | nil => simp at hlt
  | cons e rest ih =>
    have hnotle : ¬ level (e :: rest) ≤ k := by omega
    simp only [truncate, hnotle, ↓reduceIte]
    have hnoS_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideS l b :=
      fun e' he' => hnoS e' (List.mem_cons_of_mem _ he')
    cases hEq : e with
    | decideS l b => exact absurd hEq (hnoS e List.mem_cons_self l b)
    | decideM l b =>
      have hstep : level (JointEntry.decideM l b :: rest) = level rest + 1 := by
        simp [level_cons, JointEntry.isDecision]
      by_cases hkr : k < level rest
      · obtain ⟨N, d, hsplit⟩ := ih hnoS_rest hkr
        exact ⟨⟨l, true⟩ :: N, d, by simp [mainCDCLTrail, hsplit]⟩
      · have hlev_eq : level rest = k := by rw [hEq] at hlt; omega
        rw [truncate_of_le (Nat.le_of_eq hlev_eq)]
        exact ⟨[], l, by simp [mainCDCLTrail]⟩
    | propM l r b =>
      have hstep : level (JointEntry.propM l r b :: rest) = level rest := by
        simp [level_cons, JointEntry.isDecision]
      have hkr : k < level rest := by rw [hEq] at hlt; omega
      obtain ⟨N, d, hsplit⟩ := ih hnoS_rest hkr
      exact ⟨⟨l, false⟩ :: N, d, by simp [mainCDCLTrail, hsplit]⟩
    | propS l r b =>
      have hstep : level (JointEntry.propS l r b :: rest) = level rest := by
        simp [level_cons, JointEntry.isDecision]
      have hkr : k < level rest := by rw [hEq] at hlt; omega
      obtain ⟨N, d, hsplit⟩ := ih hnoS_rest hkr
      cases b with
      | true => exact ⟨⟨l, false⟩ :: N, d, by simp [mainCDCLTrail, hsplit]⟩
      | false => exact ⟨N, d, by simp [mainCDCLTrail, hsplit]⟩

/-- Symmetric split lemma for `secCDCLTrail` on a trail `T` whose entries above `base` have no
`decideM` entries. -/
theorem secCDCLTrail_aboveLevel_split_of_lt {T : JointTrail V} {base k : ℕ}
    (hbase : base ≤ k) (hlt : k < level T)
    (hnoM : ∀ e ∈ aboveLevel T base, ∀ l b, e ≠ .decideM l b) :
    ∃ N d, secCDCLTrail (aboveLevel T base) =
      N ++ ⟨d, true⟩ :: secCDCLTrail (aboveLevel (truncate T k) base) := by
  induction T with
  | nil => simp at hlt
  | cons e rest ih =>
    have hnotle_k : ¬ level (e :: rest) ≤ k := by omega
    have hnotle_b : ¬ level (e :: rest) ≤ base := by omega
    simp only [truncate, hnotle_k, ↓reduceIte]
    have hab : aboveLevel (e :: rest) base = e :: aboveLevel rest base := by
      simp [aboveLevel, hnotle_b]
    rw [hab]
    have hnoM_head : ∀ l b, e ≠ .decideM l b := hnoM e (by rw [hab]; exact List.mem_cons_self)
    have hnoM_rest : ∀ e' ∈ aboveLevel rest base, ∀ l b, e' ≠ .decideM l b :=
      fun e' he' => hnoM e' (by rw [hab]; exact List.mem_cons_of_mem _ he')
    cases hEq : e with
    | decideM l b => exact absurd hEq (hnoM_head l b)
    | decideS l b =>
      have hstep : level (JointEntry.decideS l b :: rest) = level rest + 1 := by
        simp [level_cons, JointEntry.isDecision]
      by_cases hkr : k < level rest
      · obtain ⟨N, d, hsplit⟩ := ih hkr hnoM_rest
        exact ⟨⟨l, true⟩ :: N, d, by simp [secCDCLTrail, hsplit]⟩
      · have hlev_eq : level rest = k := by rw [hEq] at hlt; omega
        rw [truncate_of_le (Nat.le_of_eq hlev_eq)]
        exact ⟨[], l, by simp [secCDCLTrail]⟩
    | propS l r b =>
      have hstep : level (JointEntry.propS l r b :: rest) = level rest := by
        simp [level_cons, JointEntry.isDecision]
      have hkr : k < level rest := by rw [hEq] at hlt; omega
      obtain ⟨N, d, hsplit⟩ := ih hkr hnoM_rest
      exact ⟨⟨l, false⟩ :: N, d, by simp [secCDCLTrail, hsplit]⟩
    | propM l r b =>
      have hstep : level (JointEntry.propM l r b :: rest) = level rest := by
        simp [level_cons, JointEntry.isDecision]
      have hkr : k < level rest := by rw [hEq] at hlt; omega
      obtain ⟨N, d, hsplit⟩ := ih hkr hnoM_rest
      cases b with
      | true => exact ⟨⟨l, false⟩ :: N, d, by simp [secCDCLTrail, hsplit]⟩
      | false => exact ⟨N, d, by simp [secCDCLTrail, hsplit]⟩

/-- Symmetric split lemma for `mainCDCLTrail` on a trail `T` whose entries above `base` have no
`decideS` entries (used in validation mode `⟨F, D^{i,M}⟩`). -/
theorem mainCDCLTrail_aboveLevel_split_of_lt {T : JointTrail V} {base k : ℕ}
    (hbase : base ≤ k) (hlt : k < level T)
    (hnoS : ∀ e ∈ aboveLevel T base, ∀ l b, e ≠ .decideS l b) :
    ∃ N d, mainCDCLTrail (aboveLevel T base) =
      N ++ ⟨d, true⟩ :: mainCDCLTrail (aboveLevel (truncate T k) base) := by
  induction T with
  | nil => simp at hlt
  | cons e rest ih =>
    have hnotle_k : ¬ level (e :: rest) ≤ k := by omega
    have hnotle_b : ¬ level (e :: rest) ≤ base := by omega
    simp only [truncate, hnotle_k, ↓reduceIte]
    have hab : aboveLevel (e :: rest) base = e :: aboveLevel rest base := by
      simp [aboveLevel, hnotle_b]
    rw [hab]
    have hnoS_head : ∀ l b, e ≠ .decideS l b := hnoS e (by rw [hab]; exact List.mem_cons_self)
    have hnoS_rest : ∀ e' ∈ aboveLevel rest base, ∀ l b, e' ≠ .decideS l b :=
      fun e' he' => hnoS e' (by rw [hab]; exact List.mem_cons_of_mem _ he')
    cases hEq : e with
    | decideS l b => exact absurd hEq (hnoS_head l b)
    | decideM l b =>
      have hstep : level (JointEntry.decideM l b :: rest) = level rest + 1 := by
        simp [level_cons, JointEntry.isDecision]
      by_cases hkr : k < level rest
      · obtain ⟨N, d, hsplit⟩ := ih hkr hnoS_rest
        exact ⟨⟨l, true⟩ :: N, d, by simp [mainCDCLTrail, hsplit]⟩
      · have hlev_eq : level rest = k := by rw [hEq] at hlt; omega
        rw [truncate_of_le (Nat.le_of_eq hlev_eq)]
        exact ⟨[], l, by simp [mainCDCLTrail]⟩
    | propM l r b =>
      have hstep : level (JointEntry.propM l r b :: rest) = level rest := by
        simp [level_cons, JointEntry.isDecision]
      have hkr : k < level rest := by rw [hEq] at hlt; omega
      obtain ⟨N, d, hsplit⟩ := ih hkr hnoS_rest
      exact ⟨⟨l, false⟩ :: N, d, by simp [mainCDCLTrail, hsplit]⟩
    | propS l r b =>
      have hstep : level (JointEntry.propS l r b :: rest) = level rest := by
        simp [level_cons, JointEntry.isDecision]
      have hkr : k < level rest := by rw [hEq] at hlt; omega
      obtain ⟨N, d, hsplit⟩ := ih hkr hnoS_rest
      cases b with
      | true => exact ⟨⟨l, false⟩ :: N, d, by simp [mainCDCLTrail, hsplit]⟩
      | false => exact ⟨N, d, by simp [mainCDCLTrail, hsplit]⟩

end CDCLMeasure

section SemanticAPI

variable {V : Type*}

@[simp] theorem JointEntry.isDecision_decideM (l : Literal V) (b : Bool) :
    (JointEntry.decideM l b).isDecision = true := rfl

@[simp] theorem JointEntry.isDecision_decideS (l : Literal V) (b : Bool) :
    (JointEntry.decideS l b).isDecision = true := rfl

@[simp] theorem JointEntry.isDecision_propM (l : Literal V) (r : Clause V) (b : Bool) :
    (JointEntry.propM l r b).isDecision = false := rfl

@[simp] theorem JointEntry.isDecision_propS (l : Literal V) (r : Clause V) (b : Bool) :
    (JointEntry.propS l r b).isDecision = false := rfl

@[simp] theorem JointEntry.litM_decideM (l : Literal V) (b : Bool) :
    (JointEntry.decideM l b).litM = some l := rfl

@[simp] theorem JointEntry.litM_decideS_true (l : Literal V) :
    (JointEntry.decideS l true).litM = some l := rfl

@[simp] theorem JointEntry.litM_decideS_false (l : Literal V) :
    (JointEntry.decideS l false).litM = none := rfl

@[simp] theorem JointEntry.litM_propM (l : Literal V) (r : Clause V) (b : Bool) :
    (JointEntry.propM l r b).litM = some l := rfl

@[simp] theorem JointEntry.litM_propS_true (l : Literal V) (r : Clause V) :
    (JointEntry.propS l r true).litM = some l := rfl

@[simp] theorem JointEntry.litM_propS_false (l : Literal V) (r : Clause V) :
    (JointEntry.propS l r false).litM = none := rfl

@[simp] theorem JointEntry.litS_decideS (l : Literal V) (b : Bool) :
    (JointEntry.decideS l b).litS = some l := rfl

@[simp] theorem JointEntry.litS_decideM_true (l : Literal V) :
    (JointEntry.decideM l true).litS = some l := rfl

@[simp] theorem JointEntry.litS_decideM_false (l : Literal V) :
    (JointEntry.decideM l false).litS = none := rfl

@[simp] theorem JointEntry.litS_propS (l : Literal V) (r : Clause V) (b : Bool) :
    (JointEntry.propS l r b).litS = some l := rfl

@[simp] theorem JointEntry.litS_propM_true (l : Literal V) (r : Clause V) :
    (JointEntry.propM l r true).litS = some l := rfl

@[simp] theorem JointEntry.litS_propM_false (l : Literal V) (r : Clause V) :
    (JointEntry.propM l r false).litS = none := rfl

@[simp] theorem litsM_nil : litsM ([] : JointTrail V) = [] := rfl
@[simp] theorem litsS_nil : litsS ([] : JointTrail V) = [] := rfl
@[simp] theorem varsM_nil : varsM ([] : JointTrail V) = [] := rfl
@[simp] theorem varsS_nil : varsS ([] : JointTrail V) = [] := rfl

theorem litsM_cons (e : JointEntry V) (T : JointTrail V) :
    litsM (e :: T) = match e.litM with | none => litsM T | some l => l :: litsM T := by
  simp only [litsM, List.filterMap_cons]
  cases e.litM <;> rfl

theorem litsS_cons (e : JointEntry V) (T : JointTrail V) :
    litsS (e :: T) = match e.litS with | none => litsS T | some l => l :: litsS T := by
  simp only [litsS, List.filterMap_cons]
  cases e.litS <;> rfl

theorem varsM_cons (e : JointEntry V) (T : JointTrail V) :
    varsM (e :: T) = match e.litM with | none => varsM T | some l => l.1 :: varsM T := by
  simp only [varsM, litsM_cons]
  cases e.litM <;> rfl

theorem varsS_cons (e : JointEntry V) (T : JointTrail V) :
    varsS (e :: T) = match e.litS with | none => varsS T | some l => l.1 :: varsS T := by
  simp only [varsS, litsS_cons]
  cases e.litS <;> rfl

@[simp] theorem litsM_cons_decideM (l : Literal V) (b : Bool) (T : JointTrail V) :
    litsM (.decideM l b :: T) = l :: litsM T := rfl

@[simp] theorem litsM_cons_decideS_true (l : Literal V) (T : JointTrail V) :
    litsM (.decideS l true :: T) = l :: litsM T := rfl

@[simp] theorem litsM_cons_decideS_false (l : Literal V) (T : JointTrail V) :
    litsM (.decideS l false :: T) = litsM T := rfl

@[simp] theorem litsM_cons_propM (l : Literal V) (r : Clause V) (b : Bool) (T : JointTrail V) :
    litsM (.propM l r b :: T) = l :: litsM T := rfl

@[simp] theorem litsM_cons_propS_true (l : Literal V) (r : Clause V) (T : JointTrail V) :
    litsM (.propS l r true :: T) = l :: litsM T := rfl

@[simp] theorem litsM_cons_propS_false (l : Literal V) (r : Clause V) (T : JointTrail V) :
    litsM (.propS l r false :: T) = litsM T := rfl

@[simp] theorem litsS_cons_decideS (l : Literal V) (b : Bool) (T : JointTrail V) :
    litsS (.decideS l b :: T) = l :: litsS T := rfl

@[simp] theorem litsS_cons_decideM_true (l : Literal V) (T : JointTrail V) :
    litsS (.decideM l true :: T) = l :: litsS T := rfl

@[simp] theorem litsS_cons_decideM_false (l : Literal V) (T : JointTrail V) :
    litsS (.decideM l false :: T) = litsS T := rfl

@[simp] theorem litsS_cons_propS (l : Literal V) (r : Clause V) (b : Bool) (T : JointTrail V) :
    litsS (.propS l r b :: T) = l :: litsS T := rfl

@[simp] theorem litsS_cons_propM_true (l : Literal V) (r : Clause V) (T : JointTrail V) :
    litsS (.propM l r true :: T) = l :: litsS T := rfl

@[simp] theorem litsS_cons_propM_false (l : Literal V) (r : Clause V) (T : JointTrail V) :
    litsS (.propM l r false :: T) = litsS T := rfl

@[simp] theorem varsM_cons_decideM (l : Literal V) (b : Bool) (T : JointTrail V) :
    varsM (.decideM l b :: T) = l.1 :: varsM T := rfl

@[simp] theorem varsM_cons_decideS_true (l : Literal V) (T : JointTrail V) :
    varsM (.decideS l true :: T) = l.1 :: varsM T := rfl

@[simp] theorem varsM_cons_decideS_false (l : Literal V) (T : JointTrail V) :
    varsM (.decideS l false :: T) = varsM T := rfl

@[simp] theorem varsM_cons_propM (l : Literal V) (r : Clause V) (b : Bool) (T : JointTrail V) :
    varsM (.propM l r b :: T) = l.1 :: varsM T := rfl

@[simp] theorem varsM_cons_propS_true (l : Literal V) (r : Clause V) (T : JointTrail V) :
    varsM (.propS l r true :: T) = l.1 :: varsM T := rfl

@[simp] theorem varsM_cons_propS_false (l : Literal V) (r : Clause V) (T : JointTrail V) :
    varsM (.propS l r false :: T) = varsM T := rfl

@[simp] theorem varsS_cons_decideS (l : Literal V) (b : Bool) (T : JointTrail V) :
    varsS (.decideS l b :: T) = l.1 :: varsS T := rfl

@[simp] theorem varsS_cons_decideM_true (l : Literal V) (T : JointTrail V) :
    varsS (.decideM l true :: T) = l.1 :: varsS T := rfl

@[simp] theorem varsS_cons_decideM_false (l : Literal V) (T : JointTrail V) :
    varsS (.decideM l false :: T) = varsS T := rfl

@[simp] theorem varsS_cons_propS (l : Literal V) (r : Clause V) (b : Bool) (T : JointTrail V) :
    varsS (.propS l r b :: T) = l.1 :: varsS T := rfl

@[simp] theorem varsS_cons_propM_true (l : Literal V) (r : Clause V) (T : JointTrail V) :
    varsS (.propM l r true :: T) = l.1 :: varsS T := rfl

@[simp] theorem varsS_cons_propM_false (l : Literal V) (r : Clause V) (T : JointTrail V) :
    varsS (.propM l r false :: T) = varsS T := rfl

@[simp] theorem litsM_append (T₁ T₂ : JointTrail V) :
    litsM (T₁ ++ T₂) = litsM T₁ ++ litsM T₂ := by
  simp [litsM, List.filterMap_append]

@[simp] theorem litsS_append (T₁ T₂ : JointTrail V) :
    litsS (T₁ ++ T₂) = litsS T₁ ++ litsS T₂ := by
  simp [litsS, List.filterMap_append]

@[simp] theorem varsM_append (T₁ T₂ : JointTrail V) :
    varsM (T₁ ++ T₂) = varsM T₁ ++ varsM T₂ := by
  simp [varsM, litsM_append, List.map_append]

@[simp] theorem varsS_append (T₁ T₂ : JointTrail V) :
    varsS (T₁ ++ T₂) = varsS T₁ ++ varsS T₂ := by
  simp [varsS, litsS_append, List.map_append]

theorem mem_litsM_iff {T : JointTrail V} {l : Literal V} :
    l ∈ litsM T ↔ ∃ e ∈ T, e.litM = some l :=
  List.mem_filterMap

theorem mem_litsS_iff {T : JointTrail V} {l : Literal V} :
    l ∈ litsS T ↔ ∃ e ∈ T, e.litS = some l :=
  List.mem_filterMap

theorem mem_varsM_iff {T : JointTrail V} {v : V} :
    v ∈ varsM T ↔ ∃ l ∈ litsM T, l.1 = v :=
  List.mem_map

theorem mem_varsS_iff {T : JointTrail V} {v : V} :
    v ∈ varsS T ↔ ∃ l ∈ litsS T, l.1 = v :=
  List.mem_map

@[simp] theorem mainCDCLTrail_nil : mainCDCLTrail ([] : JointTrail V) = [] := rfl

@[simp] theorem mainCDCLTrail_cons_decideM (l : Literal V) (b : Bool) (T : JointTrail V) :
    mainCDCLTrail (.decideM l b :: T) = ⟨l, true⟩ :: mainCDCLTrail T := rfl

@[simp] theorem mainCDCLTrail_cons_decideS_true (l : Literal V) (T : JointTrail V) :
    mainCDCLTrail (.decideS l true :: T) = ⟨l, false⟩ :: mainCDCLTrail T := rfl

@[simp] theorem mainCDCLTrail_cons_decideS_false (l : Literal V) (T : JointTrail V) :
    mainCDCLTrail (.decideS l false :: T) = mainCDCLTrail T := rfl

@[simp] theorem mainCDCLTrail_cons_propM (l : Literal V) (r : Clause V) (b : Bool)
    (T : JointTrail V) :
    mainCDCLTrail (.propM l r b :: T) = ⟨l, false⟩ :: mainCDCLTrail T := rfl

@[simp] theorem mainCDCLTrail_cons_propS_true (l : Literal V) (r : Clause V) (T : JointTrail V) :
    mainCDCLTrail (.propS l r true :: T) = ⟨l, false⟩ :: mainCDCLTrail T := rfl

@[simp] theorem mainCDCLTrail_cons_propS_false (l : Literal V) (r : Clause V) (T : JointTrail V) :
    mainCDCLTrail (.propS l r false :: T) = mainCDCLTrail T := rfl

@[simp] theorem secCDCLTrail_nil : secCDCLTrail ([] : JointTrail V) = [] := rfl

@[simp] theorem secCDCLTrail_cons_decideS (l : Literal V) (b : Bool) (T : JointTrail V) :
    secCDCLTrail (.decideS l b :: T) = ⟨l, true⟩ :: secCDCLTrail T := rfl

@[simp] theorem secCDCLTrail_cons_decideM_true (l : Literal V) (T : JointTrail V) :
    secCDCLTrail (.decideM l true :: T) = ⟨l, false⟩ :: secCDCLTrail T := rfl

@[simp] theorem secCDCLTrail_cons_decideM_false (l : Literal V) (T : JointTrail V) :
    secCDCLTrail (.decideM l false :: T) = secCDCLTrail T := rfl

@[simp] theorem secCDCLTrail_cons_propS (l : Literal V) (r : Clause V) (b : Bool)
    (T : JointTrail V) :
    secCDCLTrail (.propS l r b :: T) = ⟨l, false⟩ :: secCDCLTrail T := rfl

@[simp] theorem secCDCLTrail_cons_propM_true (l : Literal V) (r : Clause V) (T : JointTrail V) :
    secCDCLTrail (.propM l r true :: T) = ⟨l, false⟩ :: secCDCLTrail T := rfl

@[simp] theorem secCDCLTrail_cons_propM_false (l : Literal V) (r : Clause V) (T : JointTrail V) :
    secCDCLTrail (.propM l r false :: T) = secCDCLTrail T := rfl

theorem truncate_cons_of_not_le {e : JointEntry V} {rest : JointTrail V} {k : ℕ}
    (h : ¬ level (e :: rest) ≤ k) : truncate (e :: rest) k = truncate rest k := by
  simp [truncate, h]

@[simp] theorem aboveLevel_nil (k : ℕ) : aboveLevel ([] : JointTrail V) k = [] := rfl

theorem aboveLevel_cons_of_le {e : JointEntry V} {rest : JointTrail V} {k : ℕ}
    (h : level (e :: rest) ≤ k) : aboveLevel (e :: rest) k = [] := by
  simp [aboveLevel, h]

theorem aboveLevel_cons_of_not_le {e : JointEntry V} {rest : JointTrail V} {k : ℕ}
    (h : ¬ level (e :: rest) ≤ k) : aboveLevel (e :: rest) k = e :: aboveLevel rest k := by
  simp [aboveLevel, h]

theorem litLevelM_cons [DecidableEq V] (e : JointEntry V) (rest : JointTrail V) (l : Literal V) :
    litLevelM (e :: rest) l = if e.litM = some l then level (e :: rest) else litLevelM rest l := rfl

theorem litLevelS_cons [DecidableEq V] (e : JointEntry V) (rest : JointTrail V) (l : Literal V) :
    litLevelS (e :: rest) l = if e.litS = some l then level (e :: rest) else litLevelS rest l := rfl

theorem falsifiesM_iff {T : JointTrail V} {c : Clause V} :
    FalsifiesM T c ↔ ∀ l ∈ c, l.negate ∈ litsM T := Iff.rfl

theorem falsifiesS_iff {T : JointTrail V} {c : Clause V} :
    FalsifiesS T c ↔ ∀ l ∈ c, l.negate ∈ litsS T := Iff.rfl

end SemanticAPI

end Papers.arxiv_2306_17765
