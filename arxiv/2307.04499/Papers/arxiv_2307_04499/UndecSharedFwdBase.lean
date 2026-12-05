module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky
public import Papers.arxiv_2307_04499.UndecCommon
public import Papers.arxiv_2307_04499.UndecSharedDef
public import Papers.arxiv_2307_04499.UndecSharedProf
public import Papers.arxiv_2307_04499.UndecSharedMono
public import Papers.arxiv_2307_04499.UndecSharedFwdInv

/-!
# Forward Schedule State and System-Soundness for `SharedSynth(FO^2[~])`

Defines `SharedRunSchedule` and proves `SharedRunSchedule.isHonest_not_sErr` for the forward
direction of Theorem 5.
-/

public section

namespace Papers.arxiv_2307_04499

/-- Bundled valid halting run schedule for a Minsky machine `M`. -/
structure SharedRunSchedule (M : MinskyMachine) where
  /-- Validity of `M`. -/
  hM : M.Valid
  /-- Halting transition trace. -/
  ts : List MinskyTrans
  /-- Counter-process assignment for each transition in `ts`. -/
  assign : Fin ts.length → Fin (ts.length + 1)
  /-- Process schedule validity. -/
  hsched : ValidProcessSchedule ts assign
  /-- Sequence of visited control states. -/
  qs : Fin (ts.length + 1) → ℕ
  /-- Machine transition index for each step in `ts`. -/
  tidx : Fin ts.length → Fin M.trans.length
  /-- Initial state matches `M.initState`. -/
  hq0 : qs ⟨0, Nat.succ_pos _⟩ = M.initState
  /-- Final state matches `M.haltState`. -/
  hqlast : qs ⟨ts.length, Nat.lt_succ_self _⟩ = M.haltState
  /-- Every state in `qs` is `< M.numStates`. -/
  hqlt : ∀ i : Fin (ts.length + 1), qs i < M.numStates
  /-- Each step matches `M.trans`, source state, and target state. -/
  htstep : ∀ i : Fin ts.length,
    M.trans[(tidx i).val] = ts[i.val] ∧
    ts[i.val].src = qs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∧
    ts[i.val].dst = qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Positivity of `3 * (S.ts.length + 1)`. -/
theorem SharedRunSchedule.hnSE {M : MinskyMachine} (S : SharedRunSchedule M) :
    0 < 3 * (S.ts.length + 1) := by
  omega

/-- Control process `j`. -/
@[expose] def SharedRunSchedule.ctrlP {M : MinskyMachine} (S : SharedRunSchedule M)
    (j : Fin (S.ts.length + 1)) : Fin (3 * (S.ts.length + 1)) :=
  ⟨j.val, by omega⟩

/-- Counter process `(c, u)`. -/
@[expose] def SharedRunSchedule.cntP {M : MinskyMachine} (S : SharedRunSchedule M)
    (c : Bool) (u : Fin (S.ts.length + 1)) : Fin (3 * (S.ts.length + 1)) :=
  if c then ⟨2 * (S.ts.length + 1) + u.val, by omega⟩ else ⟨(S.ts.length + 1) + u.val, by omega⟩

/-- Baseline counter tuple after `r` completed steps. -/
@[expose] def SharedRunSchedule.baseCnt {M : MinskyMachine}
    (S : SharedRunSchedule M) (r : ℕ) (c : Bool) (u : Fin (S.ts.length + 1)) :
    Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  if ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .dec c ∧ S.assign j = u then
      (2, 2, 2, 2)
    else if ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .inc c ∧ S.assign j = u then
      (1, 1, 1, 1)
    else (0, 0, 0, 0)

/-- Validity of phase `(r, ph)`. -/
@[expose] def SharedRunSchedule.PhaseValid {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) : Prop :=
  match ph with
  | .init => r = 0
  | .c1 | .c2 => r ≤ S.ts.length
  | .c3_0 | .c4 | .c5_1 | .c6 | .c7_0 | .ho1 | .ho2 => r < S.ts.length
  | .c3_1 | .c5_2 | .c5_3 | .c7_3 => ∃ hr : r < S.ts.length, opIsIncDec S.ts[r].op

/-- Expected control stage for control process `j` at `(r, ph)`. -/
@[expose] def SharedRunSchedule.ctrlStage {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) (j : Fin (S.ts.length + 1)) : CtrlStage :=
  if _hjr : j.val < r then
    if hjl : j.val < S.ts.length then .c8 (S.qs j) (S.tidx ⟨j.val, hjl⟩).val else .unused
  else if _hjeq : j.val = r then
    match ph with
    | .init => .unused
    | .c1 => .c1 (S.qs j)
    | .c2 => .c2 (S.qs j)
    | .c3_0 | .c3_1 =>
        if hrl : r < S.ts.length then .c3 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
    | .c4 =>
        if hrl : r < S.ts.length then .c4 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
    | .c5_1 | .c5_2 | .c5_3 =>
        if hrl : r < S.ts.length then .c5 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
    | .c6 =>
        if hrl : r < S.ts.length then .c6 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
    | .c7_3 | .c7_0 | .ho1 | .ho2 =>
        if hrl : r < S.ts.length then .c7 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
  else if _hjnext : j.val = r + 1 then
    match ph with
    | .ho1 => .c1 (S.qs j)
    | .ho2 => .c2 (S.qs j)
    | _ => .unused
  else .unused

/-- Expected counter tuple for counter process `(c, u)` at `(r, ph)`. -/
@[expose] def SharedRunSchedule.cntTuple {M : MinskyMachine}
    (S : SharedRunSchedule M) (r : ℕ) (ph : HPhase) (c : Bool) (u : Fin (S.ts.length + 1)) :
    Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  if hrl : r < S.ts.length then
    if S.ts[r].op = .inc c ∧ u = S.assign ⟨r, hrl⟩ then
      match ph with
      | .init | .c1 | .c2 | .c3_0 => (0, 0, 0, 0)
      | .c3_1 | .c4 | .c5_1 => (1, 0, 0, 0)
      | .c5_2 => (1, 1, 0, 0)
      | .c5_3 | .c6 | .c7_3 => (1, 1, 1, 0)
      | .c7_0 | .ho1 | .ho2 => (1, 1, 1, 1)
    else if S.ts[r].op = .dec c ∧ u = S.assign ⟨r, hrl⟩ then
      match ph with
      | .init | .c1 | .c2 | .c3_0 => (1, 1, 1, 1)
      | .c3_1 | .c4 | .c5_1 => (2, 1, 1, 1)
      | .c5_2 => (2, 2, 1, 1)
      | .c5_3 | .c6 | .c7_3 => (2, 2, 2, 1)
      | .c7_0 | .ho1 | .ho2 => (2, 2, 2, 2)
    else S.baseCnt r c u
  else S.baseCnt r c u

/-- Honest profile predicate at phase `(r, ph)`. -/
@[expose] def SharedRunSchedule.IsHonest {M : MinskyMachine} (S : SharedRunSchedule M)
    (P : SharedProfile M (3 * (S.ts.length + 1))) (r : ℕ) (ph : HPhase) : Prop :=
  S.PhaseValid r ph ∧
  (∀ j : Fin (S.ts.length + 1), AtCtrlStage P (S.ctrlP j) (S.ctrlStage r ph j)) ∧
  (∀ c (u : Fin (S.ts.length + 1)), AtCntStage P c (S.cntP c u) (S.cntTuple r ph c u))

/-- Next System move prescribed by the honest protocol at phase `(r, ph)`. -/
@[expose] def SharedRunSchedule.honestMove {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) : Option (SysEvent (shAS M) 0 (3 * (S.ts.length + 1))) :=
  match ph with
  | .init =>
      some (⟨S.qs ⟨0, Nat.succ_pos _⟩,
          by have := S.hqlt ⟨0, Nat.succ_pos _⟩; dsimp only [shAS_eq]; omega⟩,
        .inr (S.ctrlP ⟨0, Nat.succ_pos _⟩))
  | .c2 =>
      if hrl : r < S.ts.length then
        some (⟨M.numStates + (S.tidx ⟨r, hrl⟩).val, by dsimp [shAS_eq]; omega⟩,
          .inr (S.ctrlP ⟨r, by omega⟩))
      else none
  | .c3_0 =>
      if hrl : r < S.ts.length then
        match S.ts[r].op with
        | .inc c => some (⟨shA1 M c, by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega⟩,
            .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
        | .dec c => some (⟨shA1 M c, by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega⟩,
            .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
        | .zero _ => none
      else none
  | .c4 =>
      if hrl : r < S.ts.length then
        some (⟨shSAck M, by dsimp [shAS_eq, shSAck_eq]; omega⟩, .inr (S.ctrlP ⟨r, by omega⟩))
      else none
  | .c5_2 =>
      if hrl : r < S.ts.length then
        match S.ts[r].op with
        | .inc c => some (⟨shA2 M c, by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega⟩,
            .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
        | .dec c => some (⟨shA2 M c, by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega⟩,
            .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
        | .zero _ => none
      else none
  | .c6 =>
      if hrl : r < S.ts.length then
        some (⟨shSFin M, by dsimp [shAS_eq, shSFin_eq]; omega⟩, .inr (S.ctrlP ⟨r, by omega⟩))
      else none
  | .c7_0 =>
      if hrl : r < S.ts.length then
        some (⟨S.qs ⟨r + 1, by omega⟩, by have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shAS_eq]; omega⟩,
          .inr (S.ctrlP ⟨r + 1, by omega⟩))
      else none
  | _ => none

theorem SharedRunSchedule.baseCnt_eq {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (c : Bool) (u : Fin (S.ts.length + 1)) :
    S.baseCnt r c u =
      if ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .dec c ∧ S.assign j = u then
        (2, 2, 2, 2)
      else if ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .inc c ∧ S.assign j = u then
        (1, 1, 1, 1)
      else (0, 0, 0, 0) := rfl

theorem SharedRunSchedule.phaseValid_iff {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) :
    S.PhaseValid r ph ↔
      match ph with
      | .init => r = 0
      | .c1 | .c2 => r ≤ S.ts.length
      | .c3_0 | .c4 | .c5_1 | .c6 | .c7_0 | .ho1 | .ho2 => r < S.ts.length
      | .c3_1 | .c5_2 | .c5_3 | .c7_3 => ∃ hr : r < S.ts.length, opIsIncDec S.ts[r].op :=
  Iff.rfl

theorem SharedRunSchedule.ctrlStage_eq {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) (j : Fin (S.ts.length + 1)) :
    S.ctrlStage r ph j =
      if _hjr : j.val < r then
        if hjl : j.val < S.ts.length then .c8 (S.qs j) (S.tidx ⟨j.val, hjl⟩).val else .unused
      else if _hjeq : j.val = r then
        match ph with
        | .init => .unused
        | .c1 => .c1 (S.qs j)
        | .c2 => .c2 (S.qs j)
        | .c3_0 | .c3_1 =>
            if hrl : r < S.ts.length then .c3 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
        | .c4 =>
            if hrl : r < S.ts.length then .c4 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
        | .c5_1 | .c5_2 | .c5_3 =>
            if hrl : r < S.ts.length then .c5 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
        | .c6 =>
            if hrl : r < S.ts.length then .c6 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
        | .c7_3 | .c7_0 | .ho1 | .ho2 =>
            if hrl : r < S.ts.length then .c7 (S.qs j) (S.tidx ⟨r, hrl⟩).val else .unused
      else if _hjnext : j.val = r + 1 then
        match ph with
        | .ho1 => .c1 (S.qs j)
        | .ho2 => .c2 (S.qs j)
        | _ => .unused
      else .unused := rfl

theorem SharedRunSchedule.cntTuple_eq {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) (c : Bool) (u : Fin (S.ts.length + 1)) :
    S.cntTuple r ph c u =
      if hrl : r < S.ts.length then
        if S.ts[r].op = .inc c ∧ u = S.assign ⟨r, hrl⟩ then
          match ph with
          | .init | .c1 | .c2 | .c3_0 => (0, 0, 0, 0)
          | .c3_1 | .c4 | .c5_1 => (1, 0, 0, 0)
          | .c5_2 => (1, 1, 0, 0)
          | .c5_3 | .c6 | .c7_3 => (1, 1, 1, 0)
          | .c7_0 | .ho1 | .ho2 => (1, 1, 1, 1)
        else if S.ts[r].op = .dec c ∧ u = S.assign ⟨r, hrl⟩ then
          match ph with
          | .init | .c1 | .c2 | .c3_0 => (1, 1, 1, 1)
          | .c3_1 | .c4 | .c5_1 => (2, 1, 1, 1)
          | .c5_2 => (2, 2, 1, 1)
          | .c5_3 | .c6 | .c7_3 => (2, 2, 2, 1)
          | .c7_0 | .ho1 | .ho2 => (2, 2, 2, 2)
        else S.baseCnt r c u
      else S.baseCnt r c u := rfl

theorem SharedRunSchedule.honestMove_eq {M : MinskyMachine} (S : SharedRunSchedule M)
    (r : ℕ) (ph : HPhase) :
    S.honestMove r ph =
      match ph with
      | .init =>
          some (⟨S.qs ⟨0, Nat.succ_pos _⟩,
              by have := S.hqlt ⟨0, Nat.succ_pos _⟩; dsimp only [shAS_eq]; omega⟩,
            .inr (S.ctrlP ⟨0, Nat.succ_pos _⟩))
      | .c2 =>
          if hrl : r < S.ts.length then
            some (⟨M.numStates + (S.tidx ⟨r, hrl⟩).val, by dsimp [shAS_eq]; omega⟩,
              .inr (S.ctrlP ⟨r, by omega⟩))
          else none
      | .c3_0 =>
          if hrl : r < S.ts.length then
            match S.ts[r].op with
            | .inc c => some (⟨shA1 M c, by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega⟩,
                .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
            | .dec c => some (⟨shA1 M c, by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega⟩,
                .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
            | .zero _ => none
          else none
      | .c4 =>
          if hrl : r < S.ts.length then
            some (⟨shSAck M, by dsimp [shAS_eq, shSAck_eq]; omega⟩, .inr (S.ctrlP ⟨r, by omega⟩))
          else none
      | .c5_2 =>
          if hrl : r < S.ts.length then
            match S.ts[r].op with
            | .inc c => some (⟨shA2 M c, by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega⟩,
                .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
            | .dec c => some (⟨shA2 M c, by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega⟩,
                .inr (S.cntP c (S.assign ⟨r, hrl⟩)))
            | .zero _ => none
          else none
      | .c6 =>
          if hrl : r < S.ts.length then
            some (⟨shSFin M, by dsimp [shAS_eq, shSFin_eq]; omega⟩, .inr (S.ctrlP ⟨r, by omega⟩))
          else none
      | .c7_0 =>
          if hrl : r < S.ts.length then
            some (⟨S.qs ⟨r + 1, by omega⟩,
                by have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shAS_eq]; omega⟩,
              .inr (S.ctrlP ⟨r + 1, by omega⟩))
          else none
      | _ => none := rfl

/-- Process partition into control and counter slots. -/
theorem SharedRunSchedule.proc_cases {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ p : Fin (3 * (S.ts.length + 1)),
    (∃ j : Fin (S.ts.length + 1), p = S.ctrlP j) ∨
    (∃ u : Fin (S.ts.length + 1), p = S.cntP false u) ∨
    (∃ u : Fin (S.ts.length + 1), p = S.cntP true u) := fun p => by
  by_cases h1 : p.val < (S.ts.length + 1)
  · left; exact ⟨⟨p.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : p.val < 2 * (S.ts.length + 1)
    · right; left
      exact ⟨⟨p.val - (S.ts.length + 1), by omega⟩,
        Fin.ext (by dsimp [SharedRunSchedule.cntP]; omega)⟩
    · right; right
      exact ⟨⟨p.val - 2 * (S.ts.length + 1), by omega⟩,
        Fin.ext (by dsimp [SharedRunSchedule.cntP]; omega)⟩

/-- Injectivity of control process indexing. -/
theorem SharedRunSchedule.ctrl_inj {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ j1 j2 : Fin (S.ts.length + 1), S.ctrlP j1 = S.ctrlP j2 → j1 = j2 :=
  fun _ _ h => Fin.ext (by simpa [SharedRunSchedule.ctrlP] using congrArg Fin.val h)

/-- Injectivity of counter process indexing. -/
theorem SharedRunSchedule.cnt_inj {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ c u1 u2, S.cntP c u1 = S.cntP c u2 → u1 = u2 := fun c u1 u2 h => by
  have hv := congrArg Fin.val h
  cases c <;> dsimp [SharedRunSchedule.cntP] at hv <;> exact Fin.ext (by omega)

/-- Control and counter processes are disjoint. -/
theorem SharedRunSchedule.ctrl_ne_cnt {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ j c u, S.ctrlP j ≠ S.cntP c u := fun j c u h => by
  have hv := congrArg Fin.val h
  cases c <;> dsimp [SharedRunSchedule.ctrlP, SharedRunSchedule.cntP] at hv <;> omega

/-- Counter-0 and counter-1 processes are disjoint. -/
theorem SharedRunSchedule.cnt_ne_cnt {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ u1 u2, S.cntP false u1 ≠ S.cntP true u2 := fun u1 u2 h => by
  have hv := congrArg Fin.val h; dsimp [SharedRunSchedule.cntP] at hv; omega

/-- A fresh increment target starts at `(0,0,0,0)`. -/
theorem SharedRunSchedule.base_inc_zero {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ (r : ℕ) (hr : r < S.ts.length) (c : Bool),
    S.ts[r].op = .inc c → S.baseCnt r c (S.assign ⟨r, hr⟩) = (0, 0, 0, 0) := by
  intro r hr c hop
  have hno_inc : ¬ ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .inc c ∧
      S.assign j = S.assign ⟨r, hr⟩ := by
    rintro ⟨j, hlt, hjop, hja⟩
    have heq := S.hsched.1 c j ⟨r, hr⟩ hjop hop hja
    have := congrArg Fin.val heq; dsimp only at this; omega
  have hno_dec : ¬ ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .dec c ∧
      S.assign j = S.assign ⟨r, hr⟩ := by
    rintro ⟨j, hlt, hjop, hja⟩
    obtain ⟨j', hj'lt, hj'op, hj'a⟩ := S.hsched.2.2.1 c j hjop
    exact hno_inc ⟨j', by omega, hj'op, hj'a.trans hja⟩
  simp [SharedRunSchedule.baseCnt, hno_dec, hno_inc]

/-- A decrement target starts at `(1,1,1,1)`. -/
theorem SharedRunSchedule.base_dec_one {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ (r : ℕ) (hr : r < S.ts.length) (c : Bool),
    S.ts[r].op = .dec c → S.baseCnt r c (S.assign ⟨r, hr⟩) = (1, 1, 1, 1) := by
  intro r hr c hop
  have hno_dec : ¬ ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .dec c ∧
      S.assign j = S.assign ⟨r, hr⟩ := by
    rintro ⟨j, hlt, hjop, hja⟩
    have heq := S.hsched.2.1 c j ⟨r, hr⟩ hjop hop hja
    have := congrArg Fin.val heq; dsimp only at this; omega
  have hex_inc : ∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .inc c ∧
      S.assign j = S.assign ⟨r, hr⟩ :=
    S.hsched.2.2.1 c ⟨r, hr⟩ hop
  simp [SharedRunSchedule.baseCnt, hno_dec, hex_inc]

/-- Zero-test steps have no counter process in `(1,1,1,1)`. -/
theorem SharedRunSchedule.base_zero_no_one {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ (r : ℕ) (hr : r < S.ts.length) (c : Bool) (u : Fin (S.ts.length + 1)),
    S.ts[r].op = .zero c → S.baseCnt r c u ≠ (1, 1, 1, 1) := by
  intro r hr c u hop
  dsimp only [SharedRunSchedule.baseCnt]
  split_ifs with hd hi
  · decide
  · obtain ⟨j, hlt, hjop, rfl⟩ := hi
    obtain ⟨k, hkr, hkop, hka⟩ := S.hsched.2.2.2 c ⟨r, hr⟩ hop j hlt hjop
    exact False.elim (hd ⟨k, hkr, hkop, hka⟩)
  · decide

/-- One-step update of `baseCnt`. -/
theorem SharedRunSchedule.base_succ {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ (r : ℕ) (hr : r < S.ts.length) (c : Bool) (u : Fin (S.ts.length + 1)),
    S.baseCnt (r + 1) c u =
      if S.ts[r].op = .inc c ∧ u = S.assign ⟨r, hr⟩ then (1, 1, 1, 1)
      else if S.ts[r].op = .dec c ∧ u = S.assign ⟨r, hr⟩ then (2, 2, 2, 2)
      else S.baseCnt r c u := by
  intro r hr c u
  by_cases hinc : S.ts[r].op = .inc c ∧ u = S.assign ⟨r, hr⟩
  · rw [ite_eq_left hinc]; obtain ⟨hop, rfl⟩ := hinc
    have hno_dec : ¬ ∃ j : Fin S.ts.length, j.val < r + 1 ∧ S.ts[j.val].op = .dec c ∧
        S.assign j = S.assign ⟨r, hr⟩ := by
      rintro ⟨j, hlt, hjop, hja⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · obtain ⟨j', hj'lt, hj'op, hj'a⟩ := S.hsched.2.2.1 c j hjop
        have := congrArg Fin.val (S.hsched.1 c j' ⟨r, hr⟩ hj'op hop (hj'a.trans hja))
        dsimp only at this; omega
      · simp only [heq, hop] at hjop; cases hjop
    have hex_inc : ∃ j : Fin S.ts.length, j.val < r + 1 ∧ S.ts[j.val].op = .inc c ∧
        S.assign j = S.assign ⟨r, hr⟩ := ⟨⟨r, hr⟩, Nat.lt_succ_self r, hop, rfl⟩
    simp [SharedRunSchedule.baseCnt, hno_dec, hex_inc]
  · rw [ite_eq_right hinc]
    by_cases hdec : S.ts[r].op = .dec c ∧ u = S.assign ⟨r, hr⟩
    · rw [ite_eq_left hdec]; obtain ⟨hop, rfl⟩ := hdec
      have hex_dec : ∃ j : Fin S.ts.length, j.val < r + 1 ∧ S.ts[j.val].op = .dec c ∧
          S.assign j = S.assign ⟨r, hr⟩ := ⟨⟨r, hr⟩, Nat.lt_succ_self r, hop, rfl⟩
      simp [SharedRunSchedule.baseCnt, hex_dec]
    · rw [ite_eq_right hdec]
      have hdec_iff :
          (∃ j : Fin S.ts.length, j.val < r + 1 ∧ S.ts[j.val].op = .dec c ∧ S.assign j = u) ↔
          (∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .dec c ∧ S.assign j = u) := by
        constructor
        · rintro ⟨j, hlt, hjop, hja⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨j, hlt', hjop, hja⟩
          · have hjr : j = ⟨r, hr⟩ := Fin.ext heq; subst hjr
            exact False.elim (hdec ⟨hjop, hja.symm⟩)
        · rintro ⟨j, hlt, hjop, hja⟩; exact ⟨j, by omega, hjop, hja⟩
      have hinc_iff :
          (∃ j : Fin S.ts.length, j.val < r + 1 ∧ S.ts[j.val].op = .inc c ∧ S.assign j = u) ↔
          (∃ j : Fin S.ts.length, j.val < r ∧ S.ts[j.val].op = .inc c ∧ S.assign j = u) := by
        constructor
        · rintro ⟨j, hlt, hjop, hja⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨j, hlt', hjop, hja⟩
          · have hjr : j = ⟨r, hr⟩ := Fin.ext heq; subst hjr
            exact False.elim (hinc ⟨hjop, hja.symm⟩)
        · rintro ⟨j, hlt, hjop, hja⟩; exact ⟨j, by omega, hjop, hja⟩
      simp only [SharedRunSchedule.baseCnt, hdec_iff, hinc_iff]

/-- Every `ctrlStage` is valid. -/
theorem SharedRunSchedule.ctrlValid {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ r ph j, CtrlStageValid M (S.ctrlStage r ph j) := by
  intro r ph j
  dsimp only [SharedRunSchedule.ctrlStage]
  by_cases hjr : j.val < r
  · simp only [hjr, ↓reduceDIte]
    by_cases hjl : j.val < S.ts.length
    · simp only [hjl, ↓reduceDIte]
      refine ⟨S.hqlt j, (S.tidx ⟨j.val, hjl⟩).isLt, ?_⟩
      obtain ⟨ht, hsrc, _⟩ := S.htstep ⟨j.val, hjl⟩
      rw [ht, hsrc]
    · simp only [hjl, ↓reduceDIte]; trivial
  · simp only [hjr, ↓reduceDIte]
    by_cases hjeq : j.val = r
    · simp only [hjeq, ↓reduceDIte]
      cases ph with
      | init => trivial
      | c1 | c2 => exact S.hqlt j
      | c3_0 | c3_1 | c4 | c5_1 | c5_2 | c5_3 | c6 | c7_3 | c7_0 | ho1 | ho2 =>
        by_cases hrl : r < S.ts.length
        · simp only [hrl, ↓reduceDIte]
          refine ⟨S.hqlt j, (S.tidx ⟨r, hrl⟩).isLt, ?_⟩
          obtain ⟨ht, hsrc, _⟩ := S.htstep ⟨r, hrl⟩
          rw [ht, hsrc]; congr 1; exact Fin.ext hjeq.symm
        · simp only [hrl, ↓reduceDIte]; trivial
    · simp only [hjeq, ↓reduceDIte]
      by_cases hjnext : j.val = r + 1
      · simp only [hjnext, ↓reduceDIte]
        cases ph <;> first | trivial | exact S.hqlt j
      · simp only [hjnext, ↓reduceDIte]; trivial

/-- Every `cntTuple` is valid. -/
theorem SharedRunSchedule.cntValid {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ r ph c u, CntTupleValid (S.cntTuple r ph c u) := by
  intro r ph c u
  rw [cntTupleValid_iff]
  dsimp only [SharedRunSchedule.cntTuple, SharedRunSchedule.baseCnt]
  split_ifs <;> (cases ph <;> simp)

/-- Characterization of `ProfMidAny` on an honest profile. -/
theorem SharedRunSchedule.mid_only {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph p}, S.IsHonest P r ph → ProfMidAny P p →
    ∃ (hrl : r < S.ts.length) (c : Bool),
      (S.ts[r].op = .inc c ∨ S.ts[r].op = .dec c) ∧ p = S.cntP c (S.assign ⟨r, hrl⟩) ∧
      (ph = .c3_1 ∨ ph = .c4 ∨ ph = .c5_1 ∨ ph = .c5_2 ∨ ph = .c5_3 ∨ ph = .c6 ∨ ph = .c7_3) := by
  intro P r ph p ⟨hpv, hctrl, hcnt⟩ hmid
  rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact False.elim ((atCtrlStage_no_cnt (S.ctrlValid r ph j) (hctrl j)).2.2.1 hmid)
  · have hch := hcnt false u
    have hne : S.cntTuple r ph false u ≠ (0, 0, 0, 0) ∧ S.cntTuple r ph false u ≠ (1, 1, 1, 1) ∧
        S.cntTuple r ph false u ≠ (2, 2, 2, 2) := by
      have hm := atCntStage_mid_iff (c' := false) hch
      have hm' := atCntStage_mid_iff (c' := true) hch
      rcases hmid with ((h | h | h) | (h | h | h)) | ((h | h | h) | (h | h | h))
      all_goals
        first
        | (have := hm.1.mp h; rw [this.2]; decide)
        | (have := hm.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.2.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.2.2.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.2.2.2.2.mp h; rw [this.2]; decide)
        | (have := hm'.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.2.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.2.2.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.2.2.2.2.mp h; exact absurd this.1 (by decide))
    dsimp only [SharedRunSchedule.cntTuple, SharedRunSchedule.baseCnt] at hne
    split_ifs at hne with hrl hinc hdec
    · refine ⟨hrl, false, Or.inl hinc.1, congrArg (S.cntP false) hinc.2, ?_⟩
      cases ph <;> simp_all
    · refine ⟨hrl, false, Or.inr hdec.1, congrArg (S.cntP false) hdec.2, ?_⟩
      cases ph <;> simp_all
    all_goals simp at hne
  · have hch := hcnt true u
    have hne : S.cntTuple r ph true u ≠ (0, 0, 0, 0) ∧ S.cntTuple r ph true u ≠ (1, 1, 1, 1) ∧
        S.cntTuple r ph true u ≠ (2, 2, 2, 2) := by
      have hm := atCntStage_mid_iff (c' := true) hch
      have hm' := atCntStage_mid_iff (c' := false) hch
      rcases hmid with ((h | h | h) | (h | h | h)) | ((h | h | h) | (h | h | h))
      all_goals
        first
        | (have := hm.1.mp h; rw [this.2]; decide)
        | (have := hm.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.2.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.2.2.2.1.mp h; rw [this.2]; decide)
        | (have := hm.2.2.2.2.2.2.mp h; rw [this.2]; decide)
        | (have := hm'.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.2.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.2.2.2.1.mp h; exact absurd this.1 (by decide))
        | (have := hm'.2.2.2.2.2.2.mp h; exact absurd this.1 (by decide))
    dsimp only [SharedRunSchedule.cntTuple, SharedRunSchedule.baseCnt] at hne
    split_ifs at hne with hrl hinc hdec
    · refine ⟨hrl, true, Or.inl hinc.1, congrArg (S.cntP true) hinc.2, ?_⟩
      cases ph <;> simp_all
    · refine ⟨hrl, true, Or.inr hdec.1, congrArg (S.cntP true) hdec.2, ?_⟩
      cases ph <;> simp_all
    all_goals simp at hne

/-- Characterization of `ProfC8` on control processes. -/
theorem SharedRunSchedule.ctrl_c8_iff {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph j}, S.IsHonest P r ph → (ProfC8 P (S.ctrlP j) ↔ j.val < r) := by
  intro P r ph j ⟨hpv, hctrl, _⟩
  have hc := hctrl j
  have hrle : r ≤ S.ts.length := by
    cases ph <;> simp only [SharedRunSchedule.PhaseValid] at hpv <;>
      first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
  dsimp only [SharedRunSchedule.ctrlStage] at hc
  by_cases hjr : j.val < r
  · have hjl : j.val < S.ts.length := by omega
    simp only [hjr, hjl, ↓reduceDIte] at hc
    exact ⟨fun _ => hjr, fun _ => hc.2.2.2.2.2⟩
  · simp only [hjr, ↓reduceDIte] at hc
    refine ⟨fun h8 => ?_, fun hlt => absurd hlt hjr⟩
    simp only [profC8_iff] at h8
    by_cases hjeq : j.val = r
    · simp only [hjeq, ↓reduceDIte] at hc
      cases ph <;> simp only [atCtrlStage_iff] at hc
      · have := hc.2.2 shEFin (by decide); rw [this] at h8; simp at h8
      · have := hc.2.2 shEFin (by decide); rw [this] at h8; simp at h8
      · rw [hc.2.2.2.2.2] at h8; simp at h8
      all_goals
        by_cases hrl : r < S.ts.length
        · simp only [hrl, ↓reduceDIte] at hc; rw [hc.2.2.2.2.2] at h8; simp at h8
        · simp only [hrl, ↓reduceDIte] at hc
          have := hc.2.2 shEFin (by decide); rw [this] at h8; simp at h8
    · simp only [hjeq, ↓reduceDIte] at hc
      by_cases hjnext : j.val = r + 1
      · simp only [hjnext, ↓reduceDIte] at hc
        cases ph <;> simp only [atCtrlStage_iff] at hc
        all_goals
          first
          | (have := hc.2.2 shEFin (by decide); rw [this] at h8; simp at h8)
          | (rw [hc.2.2.2.2.2] at h8; simp at h8)
      · simp only [hjnext, ↓reduceDIte] at hc
        have := hc.2.2 shEFin (by decide); rw [this] at h8; simp at h8

/-- Characterization of `ProfC7` on honest profiles. -/
theorem SharedRunSchedule.ctrl_c7_only {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph p}, S.IsHonest P r ph → ProfC7 P p →
    ∃ hrl : r < S.ts.length, p = S.ctrlP ⟨r, by omega⟩ ∧
      (ph = .c7_3 ∨ ph = .c7_0 ∨ ph = .ho1 ∨ ph = .ho2) := by
  intro P r ph p ⟨hpv, hctrl, hcnt⟩ h7
  rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hc := hctrl j
    have hrle : r ≤ S.ts.length := by
      cases ph <;> simp only [SharedRunSchedule.PhaseValid] at hpv <;>
        first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
    dsimp only [SharedRunSchedule.ctrlStage] at hc
    by_cases hjr : j.val < r
    · have hjl : j.val < S.ts.length := by omega
      simp only [hjr, hjl, ↓reduceDIte] at hc
      exact False.elim (h7.2 hc.2.2.2.2.2)
    · simp only [hjr, ↓reduceDIte] at hc
      have hsf := h7.1
      by_cases hjeq : j.val = r
      · simp only [hjeq, ↓reduceDIte] at hc
        cases ph with
        | init => rw [hc.2.1] at hsf; simp at hsf
        | c1 | c2 =>
          rw [hc.2.1, ite_eq_right (by have := S.hqlt j; dsimp [shSFin_eq]; omega)] at hsf
          simp at hsf
        | c3_0 | c3_1 | c4 =>
          by_cases hrl : r < S.ts.length
          · simp only [hrl, ↓reduceDIte] at hc
            rw [hc.2.1, ite_eq_right (by
              have := S.hqlt j; have := (S.tidx ⟨r, hrl⟩).isLt; dsimp [shSFin_eq]; omega)] at hsf
            simp at hsf
          · simp only [hrl, ↓reduceDIte] at hc; rw [hc.2.1] at hsf; simp at hsf
        | c5_1 | c5_2 | c5_3 | c6 =>
          by_cases hrl : r < S.ts.length
          · simp only [hrl, ↓reduceDIte] at hc
            rw [hc.2.1, ite_eq_right (by
              have := S.hqlt j; have := (S.tidx ⟨r, hrl⟩).isLt
              dsimp [shSAck_eq, shSFin_eq]; omega)] at hsf
            simp at hsf
          · simp only [hrl, ↓reduceDIte] at hc; rw [hc.2.1] at hsf; simp at hsf
        | c7_3 => exact ⟨hpv.1, congrArg S.ctrlP (Fin.ext hjeq), Or.inl rfl⟩
        | c7_0 => exact ⟨hpv, congrArg S.ctrlP (Fin.ext hjeq), Or.inr (Or.inl rfl)⟩
        | ho1 => exact ⟨hpv, congrArg S.ctrlP (Fin.ext hjeq), Or.inr (Or.inr (Or.inl rfl))⟩
        | ho2 => exact ⟨hpv, congrArg S.ctrlP (Fin.ext hjeq), Or.inr (Or.inr (Or.inr rfl))⟩
      · simp only [hjeq, ↓reduceDIte] at hc
        by_cases hjnext : j.val = r + 1
        · simp only [hjnext, ↓reduceDIte] at hc
          cases ph <;> simp only [atCtrlStage_iff] at hc <;>
            first
            | (rw [hc.2.1] at hsf; simp at hsf)
            | (rw [hc.2.1, ite_eq_right (by have := S.hqlt j; dsimp [shSFin_eq]; omega)] at hsf
               simp at hsf)
        · simp only [hjnext, ↓reduceDIte] at hc; rw [hc.2.1] at hsf; simp at hsf
  · exact False.elim ((atCntStage_no_ctrl (hcnt false u)).2.2.2.2.2.2.2.2.2.2.2.2.1 h7)
  · exact False.elim ((atCntStage_no_ctrl (hcnt true u)).2.2.2.2.2.2.2.2.2.2.2.2.1 h7)

/-- Characterization of `ProfActiveNonC7` on honest profiles. -/
theorem SharedRunSchedule.ctrl_anc7_only {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph p} (hhon : S.IsHonest P r ph), ProfActiveNonC7 P p →
    (p = S.ctrlP ⟨r, by
      have hpv := hhon.1
      cases ph <;> simp only [SharedRunSchedule.PhaseValid] at hpv <;>
        first | omega | (obtain ⟨hr, _⟩ := hpv; omega)⟩ ∧
      (ph = .c1 ∨ ph = .c2 ∨ ph = .c3_0 ∨ ph = .c3_1 ∨ ph = .c4 ∨ ph = .c5_1 ∨
        ph = .c5_2 ∨ ph = .c5_3 ∨ ph = .c6)) ∨
    (∃ hrl : r < S.ts.length, p = S.ctrlP ⟨r + 1, by omega⟩ ∧ (ph = .ho1 ∨ ph = .ho2)) := by
  intro P r ph p ⟨hpv, hctrl, hcnt⟩ hanc
  have hrle : r ≤ S.ts.length := by
    cases ph <;> simp only [SharedRunSchedule.PhaseValid] at hpv <;>
      first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
  rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hc := hctrl j
    have hunused : ∀ {st}, st = .unused → AtCtrlStage P (S.ctrlP j) st → False := by
      rintro _ rfl hu
      rcases hanc.1 with (⟨q, _, h1⟩ | ⟨k, _, h1⟩) | (h1 | h1) <;>
        (rw [hu.2.1] at h1; simp at h1)
    dsimp only [SharedRunSchedule.ctrlStage] at hc
    by_cases hjr : j.val < r
    · have hjl : j.val < S.ts.length := by omega
      simp only [hjr, hjl, ↓reduceDIte] at hc
      exact False.elim (hanc.2 (by simp only [hc.2.1, or_true, ↓reduceIte]; decide))
    · simp only [hjr, ↓reduceDIte] at hc
      by_cases hjeq : j.val = r
      · simp only [hjeq, ↓reduceDIte] at hc
        cases ph with
        | init => exact False.elim (hunused rfl hc)
        | c1 | c2 | c3_0 | c3_1 | c4 | c5_1 | c5_2 | c5_3 | c6 =>
          left; refine ⟨congrArg S.ctrlP (Fin.ext hjeq), by simp⟩
        | c7_3 =>
          have hrl : r < S.ts.length := hpv.1
          simp only [↓reduceDIte, hrl] at hc
          exact False.elim (hanc.2 (by simp only [hc.2.1, or_true, ↓reduceIte]; decide))
        | c7_0 | ho1 | ho2 =>
          have hrl : r < S.ts.length := hpv
          simp only [↓reduceDIte, hrl] at hc
          exact False.elim (hanc.2 (by simp only [hc.2.1, or_true, ↓reduceIte]; decide))
      · simp only [hjeq, ↓reduceDIte] at hc
        by_cases hjnext : j.val = r + 1
        · simp only [hjnext, ↓reduceDIte] at hc
          cases ph with
          | ho1 => right; exact ⟨hpv, congrArg S.ctrlP (Fin.ext hjnext), Or.inl rfl⟩
          | ho2 => right; exact ⟨hpv, congrArg S.ctrlP (Fin.ext hjnext), Or.inr rfl⟩
          | _ => exact False.elim (hunused rfl hc)
        · simp only [hjnext, ↓reduceDIte] at hc
          exact False.elim (hunused rfl hc)
  · exact False.elim ((atCntStage_no_ctrl (hcnt false u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hanc)
  · exact False.elim ((atCntStage_no_ctrl (hcnt true u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hanc)

/-- Characterization of `ProfC12` on honest profiles. -/
theorem SharedRunSchedule.ctrl_c12_only {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph p}, S.IsHonest P r ph → ProfC12 P p →
    (∃ hrN : r < (S.ts.length + 1), p = S.ctrlP ⟨r, hrN⟩ ∧ (ph = .c1 ∨ ph = .c2)) ∨
    (∃ hrl : r < S.ts.length, p = S.ctrlP ⟨r + 1, by omega⟩ ∧ (ph = .ho1 ∨ ph = .ho2)) := by
  intro P r ph p hhon ⟨hst, hnotr⟩
  have hanc : ProfActiveNonC7 P p := by
    refine ⟨Or.inl (Or.inl hst), fun hsf => ?_⟩
    -- If `p` had `s_fin`, it would also have `tr`, contradicting `hnotr`.
    rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have hnoL := (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).1
      have hsack : 1 ≤ (P.getS (S.ctrlP j) (shSAck M)).val := by
        by_contra hna
        exact hnoL (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl hna⟩))))))
      exact hnoL (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsack, Or.inl hnotr⟩))))))
    · exact (atCntStage_no_ctrl (hhon.2.2 false u)).1 hst
    · exact (atCntStage_no_ctrl (hhon.2.2 true u)).1 hst
  rcases S.ctrl_anc7_only hhon hanc with ⟨rfl, hph⟩ | ⟨hrl, rfl, hph⟩
  · have hrN : r < S.ts.length + 1 := by
      have hpv := hhon.1
      cases ph <;> simp only [SharedRunSchedule.PhaseValid] at hpv <;>
        first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
    rcases hph with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hrN, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨hrN, rfl, Or.inr rfl⟩
    all_goals
      have hrl : r < S.ts.length := by first | exact hhon.1 | exact hhon.1.1
      have hc := hhon.2.1 ⟨r, hrN⟩
      simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte, hrl] at hc
      exfalso; apply hnotr
      exact ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
        by simp only [hc.2.1, or_true, true_or, ↓reduceIte]; decide⟩
  · exact Or.inr ⟨hrl, rfl, hph⟩

/-- Characterization of `ProfC37` on honest profiles. -/
theorem SharedRunSchedule.ctrl_c37_only {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph p}, S.IsHonest P r ph → ProfC37 P p →
    ∃ hrl : r < S.ts.length, p = S.ctrlP ⟨r, by omega⟩ ∧
      ph ≠ .init ∧ ph ≠ .c1 ∧ ph ≠ .c2 := by
  intro P r ph p hhon ⟨htr, hno8⟩
  by_cases hsf : 1 ≤ (P.getS p (shSFin M)).val
  · obtain ⟨hrl, rfl, hph⟩ := S.ctrl_c7_only hhon ⟨hsf, hno8⟩
    refine ⟨hrl, rfl, ?_, ?_, ?_⟩ <;> (rcases hph with rfl | rfl | rfl | rfl <;> decide)
  · have hanc : ProfActiveNonC7 P p := ⟨Or.inl (Or.inr htr), hsf⟩
    rcases S.ctrl_anc7_only hhon hanc with ⟨rfl, hph⟩ | ⟨hrl, rfl, hph⟩
    · rcases hph with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hrle : r ≤ S.ts.length := hhon.1
        have hc := hhon.2.1 ⟨r, by omega⟩
        simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte] at hc
        obtain ⟨k, hk, h1⟩ := htr
        rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r, by omega⟩; omega)] at h1; simp at h1
      · have hrle : r ≤ S.ts.length := hhon.1
        have hc := hhon.2.1 ⟨r, by omega⟩
        simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte] at hc
        obtain ⟨k, hk, h1⟩ := htr
        rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r, by omega⟩; omega)] at h1; simp at h1
      all_goals
        have hrl : r < S.ts.length := by first | exact hhon.1 | exact hhon.1.1
        exact ⟨hrl, rfl, by decide, by decide, by decide⟩
    · have hc := hhon.2.1 ⟨r + 1, by omega⟩
      simp only [SharedRunSchedule.ctrlStage, show ¬ r + 1 < r by omega,
        show ¬ r + 1 = r by omega, ↓reduceDIte] at hc
      obtain ⟨k, hk, h1⟩ := htr
      rcases hph with rfl | rfl <;>
        (rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r + 1, by omega⟩; omega)] at h1; simp at h1)

/-- Every honest profile has `¬ ProfSError P`. -/
theorem SharedRunSchedule.isHonest_not_sErr {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph}, S.IsHonest P r ph → ¬ ProfSError P := by
  intro P r ph hhon hS
  rcases hS with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · obtain ⟨p, hp⟩ := h1
    rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).1 hp
    · exact (atCntStage_no_localErr (S.cntValid r ph false u) (hhon.2.2 false u)).1 hp
    · exact (atCntStage_no_localErr (S.cntValid r ph true u) (hhon.2.2 true u)).1 hp
  · apply h2; intro p1 p2 ha hb
    rcases S.ctrl_anc7_only hhon ha with ⟨rfl, hph1⟩ | ⟨_, rfl, hph1⟩ <;>
    rcases S.ctrl_anc7_only hhon hb with ⟨rfl, hph2⟩ | ⟨_, rfl, hph2⟩
    · rfl
    · rcases hph1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hph2 with h | h <;> cases h
    · rcases hph1 with rfl | rfl <;>
        rcases hph2 with h | h | h | h | h | h | h | h | h <;> cases h
    · rfl
  · apply h3; intro p1 p2 ha hb
    obtain ⟨_, rfl, _⟩ := S.ctrl_c7_only hhon ha
    obtain ⟨_, rfl, _⟩ := S.ctrl_c7_only hhon hb
    rfl
  · obtain ⟨⟨p1, hp1⟩, ⟨p2, htr2, hns2⟩⟩ := h4
    obtain ⟨_, _, hph7⟩ := S.ctrl_c7_only hhon hp1
    rcases S.ctrl_anc7_only hhon ⟨Or.inl (Or.inr htr2), hns2⟩ with ⟨_, hph⟩ | ⟨hrl, rfl, hph⟩
    · rcases hph7 with rfl | rfl | rfl | rfl <;>
        rcases hph with h | h | h | h | h | h | h | h | h <;> cases h
    · have hc := hhon.2.1 ⟨r + 1, by omega⟩
      simp only [SharedRunSchedule.ctrlStage, show ¬ r + 1 < r by omega,
        show ¬ r + 1 = r by omega, ↓reduceDIte] at hc
      obtain ⟨k, _, h1⟩ := htr2
      rcases hph with rfl | rfl <;>
        (rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r + 1, by omega⟩; omega)] at h1; simp at h1)
  · obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, ⟨p3, hp3⟩⟩ := h5
    obtain ⟨_, _, hph7⟩ := S.ctrl_c7_only hhon hp1
    obtain ⟨_, _, _, _, hphm⟩ := S.mid_only hhon hp3
    rcases S.ctrl_c12_only hhon hp2 with ⟨_, _, hph12⟩ | ⟨_, _, hph12⟩
    · rcases hph7 with rfl | rfl | rfl | rfl <;> rcases hph12 with h | h <;> cases h
    · rcases hph12 with rfl | rfl <;>
        rcases hphm with h | h | h | h | h | h | h <;> cases h
  · obtain ⟨k, hk, ⟨p1, hp1, hk1⟩, ⟨p2, hp2, hnd2⟩⟩ := h6
    obtain ⟨hrl, rfl, hph7⟩ := S.ctrl_c7_only hhon hp1
    rcases S.ctrl_c12_only hhon hp2 with ⟨_, _, hph12⟩ | ⟨_, rfl, hph12⟩
    · rcases hph7 with rfl | rfl | rfl | rfl <;> rcases hph12 with h | h <;> cases h
    · have hc1 := hhon.2.1 ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte, hrl] at hc1
      have hkeq : k = (S.tidx ⟨r, hrl⟩).val := by
        rcases hph7 with rfl | rfl | rfl | rfl <;>
          (rw [hc1.2.1] at hk1; split_ifs at hk1 <;>
            [(have := S.hqlt ⟨r, by omega⟩; dsimp [shSAck_eq, shSFin_eq] at *; omega);
             exact absurd hk1 (by decide)])
      have hdst : M.trans[k].dst = S.qs ⟨r + 1, by omega⟩ := by
        subst hkeq; obtain ⟨ht, _, hd⟩ := S.htstep ⟨r, hrl⟩; rw [ht, hd]
      have hc2 := hhon.2.1 ⟨r + 1, by omega⟩
      simp only [SharedRunSchedule.ctrlStage, show ¬ r + 1 < r by omega,
        show ¬ r + 1 = r by omega, ↓reduceDIte] at hc2
      apply hnd2; rcases hph12 with rfl | rfl <;> (rw [hc2.2.1, ite_eq_left hdst]; decide)
  · obtain ⟨⟨hno8, hno7⟩, ⟨p, hp, hni⟩⟩ := h7
    have hr0 : r = 0 := by
      by_contra hne
      exact hno8 ⟨S.ctrlP ⟨0, by omega⟩, (S.ctrl_c8_iff hhon).mpr (by dsimp only; omega)⟩
    rcases S.ctrl_c12_only hhon hp with ⟨hrN, rfl, hph12⟩ | ⟨hrl, _, hph12⟩
    · have hc := hhon.2.1 ⟨r, hrN⟩
      simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte] at hc
      apply hni
      have hqeq : S.qs ⟨r, hrN⟩ = M.initState := by rw [← S.hq0]; congr 1; exact Fin.ext hr0
      rcases hph12 with rfl | rfl <;> (rw [hc.2.1, ite_eq_left hqeq.symm]; decide)
    · apply hno7; refine ⟨S.ctrlP ⟨r, by omega⟩, ?_⟩
      have hc := hhon.2.1 ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte, hrl] at hc
      rcases hph12 with rfl | rfl <;>
        exact ⟨by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]; decide,
          by rw [hc.2.2.2.2.2]; decide⟩
  · apply h8; intro p1 p2 hm1 hm2
    obtain ⟨hrl, c1, hop1, rfl, _⟩ := S.mid_only hhon hm1
    obtain ⟨_, c2, hop2, rfl, _⟩ := S.mid_only hhon hm2
    have hceq : c1 = c2 := by
      rcases hop1 with h1 | h1 <;> rcases hop2 with h2 | h2 <;> (rw [h1] at h2; cases h2) <;> rfl
    subst hceq; rfl
  · obtain ⟨⟨⟨pm, hpm⟩, hno37⟩, _⟩ := h9
    obtain ⟨hrl, _, _, _, hphm⟩ := S.mid_only hhon hpm
    apply hno37; refine ⟨S.ctrlP ⟨r, by omega⟩, ?_⟩
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte, hrl] at hc
    rcases hphm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
        by simp only [hc.2.1, or_true, true_or, ↓reduceIte]; decide⟩,
        by rw [hc.2.2.2.2.2]; decide⟩
  · -- Clause 10 (`BadMidOp`)
    have htr_op_eq : ∀ p op, ProfC37 P p → ProfHasTrOp P op p →
        ∃ hrl : r < S.ts.length, S.ts[r].op = op := by
      intro p op h37 ⟨k, hk, hop, hk1⟩
      obtain ⟨hrl, rfl, hni, hn1, hn2⟩ := S.ctrl_c37_only hhon h37
      have hc := hhon.2.1 ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage, lt_irrefl, ↓reduceDIte, hrl] at hc
      have hkeq : k = (S.tidx ⟨r, hrl⟩).val := by
        cases ph with
        | init => exact False.elim (hni rfl)
        | c1 => exact False.elim (hn1 rfl)
        | c2 => exact False.elim (hn2 rfl)
        | c3_0 | c3_1 | c4 | c5_1 | c5_2 | c5_3 | c6 | c7_3 | c7_0 | ho1 | ho2 =>
          rw [hc.2.1] at hk1; split_ifs at hk1 <;>
            [(have := S.hqlt ⟨r, by omega⟩; dsimp [shSAck_eq, shSFin_eq] at *; omega);
             exact absurd hk1 (by decide)]
      subst hkeq; obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
      exact ⟨hrl, by rw [← ht, hop]⟩
    have hzero_ok : ∀ c,
        ((∃ p, ProfC37 P p ∧ ProfHasTrOp P (.zero c) p) ∧
          ((∃ p, ProfMidAny P p) ∨ ∃ p, ProfONE P c p)) → False := by
      rintro c ⟨⟨p1, h37, hop⟩, ⟨p2, hmid⟩ | ⟨p2, hone⟩⟩
      · obtain ⟨hrl, hts⟩ := htr_op_eq p1 (.zero c) h37 hop
        obtain ⟨_, c', hop', _, _⟩ := S.mid_only hhon hmid
        rcases hop' with h' | h' <;> (rw [hts] at h'; cases h')
      · obtain ⟨hrl, hts⟩ := htr_op_eq p1 (.zero c) h37 hop
        rcases S.proc_cases p2 with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact (atCtrlStage_no_cnt (S.ctrlValid r ph j) (hhon.2.1 j)).2.1 c |>.2.2 hone
        · have hm := (atCntStage_mid_iff (c' := c) (hhon.2.2 false u)).2.2.2.1.mp hone
          obtain ⟨rfl, htu⟩ := hm
          simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, reduceCtorEq,
            false_and, ↓reduceIte] at htu
          exact S.base_zero_no_one r hrl false u hts htu
        · have hm := (atCntStage_mid_iff (c' := c) (hhon.2.2 true u)).2.2.2.1.mp hone
          obtain ⟨rfl, htu⟩ := hm
          simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, reduceCtorEq,
            false_and, ↓reduceIte] at htu
          exact S.base_zero_no_one r hrl true u hts htu
    have hmid_op_ok : ∀ c1 c2 p, ProfMidInc P c2 p →
        (∃ hrl : r < S.ts.length, S.ts[r].op = .inc c1) → c1 = c2 := by
      intro c1 c2 p hm ⟨hrl, hts⟩
      have hma : ProfMidAny P p := by
        cases c2 <;> [exact Or.inl (Or.inl hm); exact Or.inl (Or.inr hm)]
      obtain ⟨_, c', _, rfl, _⟩ := S.mid_only hhon hma
      have hch := hhon.2.2 c' (S.assign ⟨r, hrl⟩)
      have hiff := atCntStage_mid_iff (c' := c2) hch
      have hc2eq : c2 = c' := by
        rcases hm with h | h | h
        · exact (hiff.1.mp h).1
        · exact (hiff.2.1.mp h).1
        · exact (hiff.2.2.1.mp h).1
      subst hc2eq
      have htu : S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (0, 0, 0, 0) ∧
          S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (1, 1, 1, 1) ∧
          S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (2, 2, 2, 2) := by
        rcases hm with h | h | h
        · rw [(hiff.1.mp h).2]; decide
        · rw [(hiff.2.1.mp h).2]; decide
        · rw [(hiff.2.2.1.mp h).2]; decide
      by_contra hne
      simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, MinskyOp.inc.injEq, hne,
        false_and, reduceCtorEq, ↓reduceIte, SharedRunSchedule.baseCnt] at htu
      split_ifs at htu <;> simp at htu
    have hmid_dec_ok : ∀ c1 c2 p, ProfMidDec P c2 p →
        (∃ hrl : r < S.ts.length, S.ts[r].op = .dec c1) → c1 = c2 := by
      intro c1 c2 p hm ⟨hrl, hts⟩
      have hma : ProfMidAny P p := by
        cases c2 <;> [exact Or.inr (Or.inl hm); exact Or.inr (Or.inr hm)]
      obtain ⟨_, c', _, rfl, _⟩ := S.mid_only hhon hma
      have hch := hhon.2.2 c' (S.assign ⟨r, hrl⟩)
      have hiff := atCntStage_mid_iff (c' := c2) hch
      have hc2eq : c2 = c' := by
        rcases hm with h | h | h
        · exact (hiff.2.2.2.2.1.mp h).1
        · exact (hiff.2.2.2.2.2.1.mp h).1
        · exact (hiff.2.2.2.2.2.2.mp h).1
      subst hc2eq
      have htu : S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (0, 0, 0, 0) ∧
          S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (1, 1, 1, 1) ∧
          S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (2, 2, 2, 2) := by
        rcases hm with h | h | h
        · rw [(hiff.2.2.2.2.1.mp h).2]; decide
        · rw [(hiff.2.2.2.2.2.1.mp h).2]; decide
        · rw [(hiff.2.2.2.2.2.2.mp h).2]; decide
      by_contra hne
      simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, MinskyOp.dec.injEq, hne,
        false_and, reduceCtorEq, ↓reduceIte, SharedRunSchedule.baseCnt] at htu
      split_ifs at htu <;> simp at htu
    have hmid_no_dec : ∀ c1 c2 p, ProfMidDec P c2 p →
        (∃ hrl : r < S.ts.length, S.ts[r].op = .inc c1) → False := by
      intro c1 c2 p hm ⟨hrl, hts⟩
      have hma : ProfMidAny P p := by
        cases c2 <;> [exact Or.inr (Or.inl hm); exact Or.inr (Or.inr hm)]
      obtain ⟨_, c', _, rfl, _⟩ := S.mid_only hhon hma
      have hch := hhon.2.2 c' (S.assign ⟨r, hrl⟩)
      have hiff := atCntStage_mid_iff (c' := c2) hch
      have ⟨hc2eq, htu⟩ : c2 = c' ∧ (S.cntTuple r ph c' (S.assign ⟨r, hrl⟩)).1 = 2 := by
        rcases hm with h | h | h
        · have := hiff.2.2.2.2.1.mp h; exact ⟨this.1, by rw [this.2]⟩
        · have := hiff.2.2.2.2.2.1.mp h; exact ⟨this.1, by rw [this.2]⟩
        · have := hiff.2.2.2.2.2.2.mp h; exact ⟨this.1, by rw [this.2]⟩
      subst hc2eq
      by_cases hceq : c1 = c2
      · subst hceq
        simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, and_self, ↓reduceIte] at htu
        cases ph <;> simp at htu
      · simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, MinskyOp.inc.injEq, hceq,
          false_and, reduceCtorEq, ↓reduceIte, SharedRunSchedule.baseCnt] at htu
        have hma2 : S.cntTuple r ph c2 (S.assign ⟨r, hrl⟩) ≠ (2, 2, 2, 2) := by
          rcases hm with h | h | h
          · rw [(hiff.2.2.2.2.1.mp h).2]; decide
          · rw [(hiff.2.2.2.2.2.1.mp h).2]; decide
          · rw [(hiff.2.2.2.2.2.2.mp h).2]; decide
        simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, MinskyOp.inc.injEq, hceq,
          false_and, reduceCtorEq, ↓reduceIte, SharedRunSchedule.baseCnt] at hma2
        split_ifs at htu hma2 <;> simp at htu hma2
    have hmid_no_inc : ∀ c1 c2 p, ProfMidInc P c2 p →
        (∃ hrl : r < S.ts.length, S.ts[r].op = .dec c1) → False := by
      intro c1 c2 p hm ⟨hrl, hts⟩
      have hma : ProfMidAny P p := by
        cases c2 <;> [exact Or.inl (Or.inl hm); exact Or.inl (Or.inr hm)]
      obtain ⟨_, c', _, rfl, _⟩ := S.mid_only hhon hma
      have hch := hhon.2.2 c' (S.assign ⟨r, hrl⟩)
      have hiff := atCntStage_mid_iff (c' := c2) hch
      have ⟨hc2eq, htu⟩ : c2 = c' ∧ (S.cntTuple r ph c' (S.assign ⟨r, hrl⟩)).1 = 1 ∧
          S.cntTuple r ph c' (S.assign ⟨r, hrl⟩) ≠ (1, 1, 1, 1) := by
        rcases hm with h | h | h
        · have := hiff.1.mp h; exact ⟨this.1, by rw [this.2], by rw [this.2]; decide⟩
        · have := hiff.2.1.mp h; exact ⟨this.1, by rw [this.2], by rw [this.2]; decide⟩
        · have := hiff.2.2.1.mp h; exact ⟨this.1, by rw [this.2], by rw [this.2]; decide⟩
      subst hc2eq
      by_cases hceq : c1 = c2
      · subst hceq
        simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, reduceCtorEq, false_and,
          and_self, ↓reduceIte] at htu
        cases ph <;> simp at htu
      · simp only [SharedRunSchedule.cntTuple, hrl, ↓reduceDIte, hts, MinskyOp.dec.injEq, hceq,
          false_and, reduceCtorEq, ↓reduceIte, SharedRunSchedule.baseCnt] at htu
        split_ifs at htu <;> simp at htu
    rcases h10 with h0 | h1 | h2 | h3 | h4 | h5
    · exact hzero_ok false h0
    · exact hzero_ok true h1
    · obtain ⟨⟨p1, h37, hop⟩, ⟨p2, hm | hm | hm⟩⟩ := h2
      · exact absurd (hmid_op_ok false true p2 hm (htr_op_eq p1 _ h37 hop)) (by decide)
      · exact hmid_no_dec false false p2 hm (htr_op_eq p1 _ h37 hop)
      · exact hmid_no_dec false true p2 hm (htr_op_eq p1 _ h37 hop)
    · obtain ⟨⟨p1, h37, hop⟩, ⟨p2, hm | hm | hm⟩⟩ := h3
      · exact absurd (hmid_op_ok true false p2 hm (htr_op_eq p1 _ h37 hop)) (by decide)
      · exact hmid_no_dec true false p2 hm (htr_op_eq p1 _ h37 hop)
      · exact hmid_no_dec true true p2 hm (htr_op_eq p1 _ h37 hop)
    · obtain ⟨⟨p1, h37, hop⟩, ⟨p2, hm | hm | hm⟩⟩ := h4
      · exact absurd (hmid_dec_ok false true p2 hm (htr_op_eq p1 _ h37 hop)) (by decide)
      · exact hmid_no_inc false false p2 hm (htr_op_eq p1 _ h37 hop)
      · exact hmid_no_inc false true p2 hm (htr_op_eq p1 _ h37 hop)
    · obtain ⟨⟨p1, h37, hop⟩, ⟨p2, hm | hm | hm⟩⟩ := h5
      · exact absurd (hmid_dec_ok true false p2 hm (htr_op_eq p1 _ h37 hop)) (by decide)
      · exact hmid_no_inc true false p2 hm (htr_op_eq p1 _ h37 hop)
      · exact hmid_no_inc true true p2 hm (htr_op_eq p1 _ h37 hop)
  · -- Clause 11: `C7 ∧ (Is1 ∨ Is2)`
    obtain ⟨⟨p1, hp1⟩, ⟨p2, his12⟩⟩ := h11
    obtain ⟨hrl, _, hph7⟩ := S.ctrl_c7_only hhon hp1
    have hma : ProfMidAny P p2 := by
      rcases his12 with ((h | h) | (h | h)) | ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨_, c, _, rfl, hphm⟩ := S.mid_only hhon hma
    have hph_eq : ph = .c7_3 := by
      rcases hph7 with rfl | rfl | rfl | rfl <;>
        rcases hphm with h | h | h | h | h | h | h <;> first | exact h | cases h
    subst hph_eq
    have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
    have hiff := atCntStage_mid_iff (c' := c) hch
    have hiff' := atCntStage_mid_iff (c' := !c) hch
    have htu : S.cntTuple r .c7_3 c (S.assign ⟨r, hrl⟩) = (1, 1, 1, 0) ∨
        S.cntTuple r .c7_3 c (S.assign ⟨r, hrl⟩) = (2, 2, 2, 1) := by
      have hop := hhon.1.2
      cases htop : S.ts[r].op with
      | zero _ => rw [htop] at hop; exact False.elim hop
      | inc c' =>
        by_cases heq : c' = c
        · subst heq; left; simp [SharedRunSchedule.cntTuple, hrl, htop]
        · obtain ⟨_, c2, h2, hpeq, _⟩ := S.mid_only hhon hma
          have : c = c2 := by
            cases c <;> cases c2
            · rfl
            · exact False.elim (S.cnt_ne_cnt _ _ hpeq)
            · exact False.elim (S.cnt_ne_cnt _ _ hpeq.symm)
            · rfl
          subst this; rcases h2 with h2 | h2 <;> rw [htop] at h2 <;> cases h2
          exact False.elim (heq rfl)
      | dec c' =>
        by_cases heq : c' = c
        · subst heq; right; simp [SharedRunSchedule.cntTuple, hrl, htop]
        · obtain ⟨_, c2, h2, hpeq, _⟩ := S.mid_only hhon hma
          have : c = c2 := by
            cases c <;> cases c2
            · rfl
            · exact False.elim (S.cnt_ne_cnt _ _ hpeq)
            · exact False.elim (S.cnt_ne_cnt _ _ hpeq.symm)
            · rfl
          subst this; rcases h2 with h2 | h2 <;> rw [htop] at h2 <;> cases h2
          exact False.elim (heq rfl)
    have hbad : S.cntTuple r .c7_3 c (S.assign ⟨r, hrl⟩) = (1, 0, 0, 0) ∨
        S.cntTuple r .c7_3 c (S.assign ⟨r, hrl⟩) = (1, 1, 0, 0) ∨
        S.cntTuple r .c7_3 c (S.assign ⟨r, hrl⟩) = (2, 1, 1, 1) ∨
        S.cntTuple r .c7_3 c (S.assign ⟨r, hrl⟩) = (2, 2, 1, 1) := by
      cases c <;>
      · rcases his12 with ((h | h) | (h | h)) | ((h | h) | (h | h))
        all_goals
          first
          | (exact Or.inl (hiff.1.mp h).2)
          | (exact Or.inr (Or.inl (hiff.2.1.mp h).2))
          | (exact Or.inr (Or.inr (Or.inl (hiff.2.2.2.2.1.mp h).2)))
          | (exact Or.inr (Or.inr (Or.inr (hiff.2.2.2.2.2.1.mp h).2)))
          | (exact absurd (hiff'.1.mp h).1 (by decide))
          | (exact absurd (hiff'.2.1.mp h).1 (by decide))
          | (exact absurd (hiff'.2.2.2.2.1.mp h).1 (by decide))
          | (exact absurd (hiff'.2.2.2.2.2.1.mp h).1 (by decide))
    rcases htu with h | h <;> rw [h] at hbad <;> simp at hbad

end Papers.arxiv_2307_04499
