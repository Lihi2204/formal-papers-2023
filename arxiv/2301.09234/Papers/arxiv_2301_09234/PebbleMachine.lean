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

public import Papers.arxiv_2301_09234.Pebble
import Mathlib.Data.Fintype.Prod

/-!
# Concrete Stack-Based `k`-Pebble Transducers

This module defines the concrete stack-based `k`-pebble string-to-string transducer model
(`sec:innsq`, `sec:pebble-def`) of Kiefer–Nguyên–Pradic (`arXiv:2301.09234`), proves basic
execution properties (monotonicity, uniqueness, `ε ↦ ε`), and establishes the depth-reduction
subcall simulation lemmas used to prove `Pebble k = IsPebbleTransducerFun k` in
`PebbleMachineEquiv.lean`.

## Main definitions

* `Papers.arxiv_2301_09234.PebbleEndAction`, `Papers.arxiv_2301_09234.PebbleSymAction`:
  transition actions (halt, move, push pebble at left endmarker, pop top pebble).
* `Papers.arxiv_2301_09234.PebbleTransducer`: deterministic stack-based `k`-pebble
  string-to-string transducer over input alphabet `Γ` and output alphabet `Δ`.
* `Papers.arxiv_2301_09234.IsPebbleTransducerFun`: functions computed by total `k`-pebble
  transducers.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Concrete stack-based `k`-pebble transducer model -/

/-- Transition actions of a `k`-pebble transducer on an endmarker (`⊢` or `⊣`), producing no
output (so `ε ↦ ε` automatically). -/
inductive PebbleEndAction (Q : Type*) : Type _ where
  | halt
  | move (next : Q) (dir : Move)
  | push (callee : Q)
  | pop (ret : Q)
  deriving DecidableEq

/-- Transition actions of a `k`-pebble transducer on an interior input letter. -/
inductive PebbleSymAction (Q Δ : Type*) : Type _ where
  | halt
  | move (next : Q) (dir : Move) (out : List Δ)
  | push (callee : Q)
  | pop (ret : Q)
  deriving DecidableEq

/-- A deterministic stack-based `k`-pebble string-to-string transducer (`k ≥ 1`).
At depth `d : Fin k` (meaning `d.1` frozen pebbles below the active top head, i.e., `d.1 + 1`
pebbles on the tape), transitions depend on `d`, the control state `q`, the symbol under the top
head, and the coincidence bitmask `Fin k → Bool` indicating which lower pebbles (indexed from
the bottom of the stack) sit at the same tape position as the top head. -/
structure PebbleTransducer (Q Γ Δ : Type*) (k : ℕ) where
  /-- Initial control state. -/
  start : Q
  /-- Transition function at the left endmarker `⊢`. -/
  deltaLeft : Fin k → Q → (Fin k → Bool) → PebbleEndAction Q
  /-- Transition function at an interior input symbol `c : Γ`. -/
  deltaSym : Fin k → Q → Γ → (Fin k → Bool) → PebbleSymAction Q Δ
  /-- Transition function at the right endmarker `⊣`. -/
  deltaRight : Fin k → Q → (Fin k → Bool) → PebbleEndAction Q

/-- Configuration of a pebble transducer on an input of length `n`: control state `state`,
stack `stk` of frozen lower pebble positions stored top-first (most recently pushed pebble at the
head, bottom pebble at the end), and active top head position `pos : Fin (n + 2)`. -/
@[ext] structure PebbleCfg (Q : Type*) (n : ℕ) where
  /-- Current control state. -/
  state : Q
  /-- Stack of frozen lower pebble tape positions, stored top-first. -/
  stk : List (Fin (n + 2))
  /-- Active top pebble head position on the endmarker-padded tape `Fin (n + 2)`. -/
  pos : Fin (n + 2)
  deriving DecidableEq

/-- Coincidence mask `Fin k → Bool` recording, for each stack index `r` counted from the bottom
of the stack, whether a frozen pebble exists at level `r` and coincides with `pos`. -/
@[expose] def coincMask (k : ℕ) {n : ℕ} (stk : List (Fin (n + 2))) (pos : Fin (n + 2)) :
    Fin k → Bool :=
  fun r =>
    match stk.reverse[r.1]? with
    | none => false
    | some p => decide (p = pos)

theorem coincMask_eq (k : ℕ) {n : ℕ} (stk : List (Fin (n + 2))) (pos : Fin (n + 2)) (r : Fin k) :
    coincMask k stk pos r =
      match stk.reverse[r.1]? with
      | none => false
      | some p => decide (p = pos) := rfl

theorem coincMask_append_singleton {k n : ℕ} (stk : List (Fin (n + 2)))
    (p0 pos : Fin (n + 2)) :
    coincMask (k + 1) (stk ++ [p0]) pos =
      Fin.cons (decide (p0 = pos)) (coincMask k stk pos) := by
  funext r
  refine Fin.cases ?_ ?_ r
  · simp [coincMask]
  · intro j
    simp [coincMask]

namespace PebbleTransducer

variable {Q Γ Δ : Type*} {k : ℕ}

/-- Single-step execution of a `k`-pebble transducer. Pushing when `k` pebbles are already on the
tape, popping when only `1` pebble is on the tape, or moving off an endmarker halts (`none`). -/
@[expose] def step (M : PebbleTransducer Q Γ Δ k) (w : List Γ) (c : PebbleCfg Q w.length) :
    Option (PebbleCfg Q w.length × List Δ) :=
  if hdepth : c.stk.length < k then
    let d : Fin k := ⟨c.stk.length, hdepth⟩
    let mask := coincMask k c.stk c.pos
    if h0 : c.pos.1 = 0 then
      match M.deltaLeft d c.state mask with
      | .halt => none
      | .move q' dir =>
        (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, [])
      | .push callee =>
        if c.stk.length + 1 < k then
          some (⟨callee, c.pos :: c.stk, 0⟩, [])
        else none
      | .pop ret =>
        match c.stk with
        | [] => none
        | p_top :: rest => some (⟨ret, rest, p_top⟩, [])
    else if h1 : c.pos.1 ≤ w.length then
      let j : Fin w.length := ⟨c.pos.1 - 1, by omega⟩
      match M.deltaSym d c.state w[j] mask with
      | .halt => none
      | .move q' dir out =>
        (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, out)
      | .push callee =>
        if c.stk.length + 1 < k then
          some (⟨callee, c.pos :: c.stk, 0⟩, [])
        else none
      | .pop ret =>
        match c.stk with
        | [] => none
        | p_top :: rest => some (⟨ret, rest, p_top⟩, [])
    else
      match M.deltaRight d c.state mask with
      | .halt => none
      | .move q' dir =>
        (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, [])
      | .push callee =>
        if c.stk.length + 1 < k then
          some (⟨callee, c.pos :: c.stk, 0⟩, [])
        else none
      | .pop ret =>
        match c.stk with
        | [] => none
        | p_top :: rest => some (⟨ret, rest, p_top⟩, [])
  else none

theorem step_eq (M : PebbleTransducer Q Γ Δ k) (w : List Γ) (c : PebbleCfg Q w.length) :
    M.step w c =
      if hdepth : c.stk.length < k then
        let d : Fin k := ⟨c.stk.length, hdepth⟩
        let mask := coincMask k c.stk c.pos
        if h0 : c.pos.1 = 0 then
          match M.deltaLeft d c.state mask with
          | .halt => none
          | .move q' dir =>
            (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, [])
          | .push callee =>
            if c.stk.length + 1 < k then some (⟨callee, c.pos :: c.stk, 0⟩, []) else none
          | .pop ret =>
            match c.stk with | [] => none | p_top :: rest => some (⟨ret, rest, p_top⟩, [])
        else if h1 : c.pos.1 ≤ w.length then
          let j : Fin w.length := ⟨c.pos.1 - 1, by omega⟩
          match M.deltaSym d c.state w[j] mask with
          | .halt => none
          | .move q' dir out =>
            (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, out)
          | .push callee =>
            if c.stk.length + 1 < k then some (⟨callee, c.pos :: c.stk, 0⟩, []) else none
          | .pop ret =>
            match c.stk with | [] => none | p_top :: rest => some (⟨ret, rest, p_top⟩, [])
        else
          match M.deltaRight d c.state mask with
          | .halt => none
          | .move q' dir =>
            (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, [])
          | .push callee =>
            if c.stk.length + 1 < k then some (⟨callee, c.pos :: c.stk, 0⟩, []) else none
          | .pop ret =>
            match c.stk with | [] => none | p_top :: rest => some (⟨ret, rest, p_top⟩, [])
      else none := rfl

/-- Fuel-bounded run of `M` from configuration `c`, returning `(finalState, output)`. -/
@[expose] def runAux (M : PebbleTransducer Q Γ Δ k) (w : List Γ) :
    ℕ → PebbleCfg Q w.length → Option (Q × List Δ)
  | 0, _ => none
  | n + 1, c =>
    match M.step w c with
    | none => some (c.state, [])
    | some (c', out) => (M.runAux w n c').map fun r => (r.1, out ++ r.2)

theorem runAux_zero (M : PebbleTransducer Q Γ Δ k) (w : List Γ) (c : PebbleCfg Q w.length) :
    M.runAux w 0 c = none := rfl

theorem runAux_succ (M : PebbleTransducer Q Γ Δ k) (w : List Γ) (n : ℕ)
    (c : PebbleCfg Q w.length) :
    M.runAux w (n + 1) c =
      match M.step w c with
      | none => some (c.state, [])
      | some (c', out) => (M.runAux w n c').map fun r => (r.1, out ++ r.2) := rfl

theorem runAux_mono (M : PebbleTransducer Q Γ Δ k) (w : List Γ) {n m : ℕ} (hnm : n ≤ m)
    {c : PebbleCfg Q w.length} {r : Q × List Δ} (h : M.runAux w n c = some r) :
    M.runAux w m c = some r := by
  induction n generalizing m c r with
  | zero => simp [runAux] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [runAux] at h ⊢
      cases hs : M.step w c with
      | none => rw [hs] at h; exact h
      | some p =>
        rcases p with ⟨c', out⟩
        rw [hs] at h
        simp only [Option.map_eq_some_iff] at h ⊢
        rcases h with ⟨r', hr', rfl⟩
        exact ⟨r', ih (Nat.le_of_succ_le_succ hnm) hr', rfl⟩

theorem runAux_unique (M : PebbleTransducer Q Γ Δ k) (w : List Γ) {n₁ n₂ : ℕ}
    {c : PebbleCfg Q w.length} {r₁ r₂ : Q × List Δ}
    (h₁ : M.runAux w n₁ c = some r₁) (h₂ : M.runAux w n₂ c = some r₂) : r₁ = r₂ := by
  rcases le_total n₁ n₂ with h | h
  · rw [M.runAux_mono w h h₁] at h₂; exact Option.some.inj h₂
  · rw [M.runAux_mono w h h₂] at h₁; exact (Option.some.inj h₁).symm

private theorem step_nil_out_eq_nil (M : PebbleTransducer Q Γ Δ k) {c c' : PebbleCfg Q 0}
    {out0 : List Δ} (hs : M.step [] c = some (c', out0)) : out0 = [] := by
  unfold step at hs
  by_cases hd : c.stk.length < k
  · rw [dite_eq_left_of_eq_true (eq_true hd)] at hs
    by_cases h0 : c.pos.1 = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)] at hs
      cases hdl : M.deltaLeft ⟨c.stk.length, hd⟩ c.state (coincMask k c.stk c.pos) with
      | halt => rw [hdl] at hs; cases hs
      | move _ dir =>
        rw [hdl] at hs; dsimp only at hs
        cases hm : movePos c.pos dir with
        | none => rw [hm] at hs; cases hs
        | some p' => rw [hm] at hs; exact (Prod.mk.inj (Option.some.inj hs)).2.symm
      | push _ =>
        rw [hdl] at hs; dsimp only at hs
        by_cases hp : c.stk.length + 1 < k
        · simp only [hp, ↓reduceIte] at hs
          exact (Prod.mk.inj (Option.some.inj hs)).2.symm
        · simp only [hp, ↓reduceIte] at hs; cases hs
      | pop _ =>
        rw [hdl] at hs; dsimp only at hs
        cases hst : c.stk with
        | nil => rw [hst] at hs; cases hs
        | cons _ _ => rw [hst] at hs; exact (Prod.mk.inj (Option.some.inj hs)).2.symm
    · rw [dite_eq_right_of_eq_false (eq_false h0)] at hs
      have h1 : ¬(c.pos.1 ≤ ([] : List Γ).length) := by simp; omega
      rw [dite_eq_right_of_eq_false (eq_false h1)] at hs
      cases hdr : M.deltaRight ⟨c.stk.length, hd⟩ c.state (coincMask k c.stk c.pos) with
      | halt => rw [hdr] at hs; cases hs
      | move _ dir =>
        rw [hdr] at hs; dsimp only at hs
        cases hm : movePos c.pos dir with
        | none => rw [hm] at hs; cases hs
        | some p' => rw [hm] at hs; exact (Prod.mk.inj (Option.some.inj hs)).2.symm
      | push _ =>
        rw [hdr] at hs; dsimp only at hs
        by_cases hp : c.stk.length + 1 < k
        · simp only [hp, ↓reduceIte] at hs
          exact (Prod.mk.inj (Option.some.inj hs)).2.symm
        · simp only [hp, ↓reduceIte] at hs; cases hs
      | pop _ =>
        rw [hdr] at hs; dsimp only at hs
        cases hst : c.stk with
        | nil => rw [hst] at hs; cases hs
        | cons _ _ => rw [hst] at hs; exact (Prod.mk.inj (Option.some.inj hs)).2.symm
  · rw [dite_eq_right_of_eq_false (eq_false hd)] at hs; cases hs

theorem runAux_nil_out (M : PebbleTransducer Q Γ Δ k) {n : ℕ} {c : PebbleCfg Q 0}
    {q_f : Q} {out : List Δ} (h : M.runAux [] n c = some (q_f, out)) : out = [] := by
  induction n generalizing c q_f out with
  | zero => simp [runAux] at h
  | succ n ih =>
    rw [runAux] at h
    cases hs : M.step [] c with
    | none => rw [hs] at h; exact (Prod.mk.inj (Option.some.inj h)).2.symm
    | some p =>
      rcases p with ⟨c', out0⟩
      rw [hs] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨q', out'⟩, hr', heq⟩
      have hout0 : out0 = [] := M.step_nil_out_eq_nil hs
      have hout' : out' = [] := ih hr'
      have hpair := Prod.mk.inj heq
      rw [← hpair.2, hout0, hout']; rfl

/-- Initial configuration of a `k`-pebble transducer starting at state `q₀` on the left endmarker
with a single active pebble (empty stack of frozen pebbles). -/
@[expose] def initCfg (q₀ : Q) (n : ℕ) : PebbleCfg Q n :=
  ⟨q₀, [], 0⟩

/-- Predicate stating that `M` halts from state `q₀` on word `w`. -/
@[expose] def HaltsFrom (M : PebbleTransducer Q Γ Δ k) (q₀ : Q) (w : List Γ) : Prop :=
  ∃ n, (M.runAux w n (initCfg q₀ w.length)).isSome

/-- Predicate stating that `M` halts from state `q₀` on word `w` in final state `q_f`. -/
@[expose] def HaltsInFrom (M : PebbleTransducer Q Γ Δ k) (q₀ : Q) (w : List Γ) (q_f : Q) : Prop :=
  ∃ n out, M.runAux w n (initCfg q₀ w.length) = some (q_f, out)

/-- Totality of a `k`-pebble transducer from its start state `M.start`. -/
@[expose] def IsTotal (M : PebbleTransducer Q Γ Δ k) : Prop :=
  ∀ w, M.HaltsFrom M.start w

/-- Output produced by `M` on `w` when starting from `M.start` (defaulting to `[]` if `M` does
not halt). -/
noncomputable def eval (M : PebbleTransducer Q Γ Δ k) (w : List Γ) : List Δ := by
  classical
  exact if h : M.HaltsFrom M.start w then
    match M.runAux w (Nat.find h) (initCfg M.start w.length) with
    | some r => r.2
    | none => []
  else []

theorem eval_eq_of_runAux (M : PebbleTransducer Q Γ Δ k) (w : List Γ) {n : ℕ} {q_f : Q}
    {out : List Δ} (h : M.runAux w n (initCfg M.start w.length) = some (q_f, out)) :
    M.eval w = out := by
  classical
  have hhalts : M.HaltsFrom M.start w := ⟨n, by simp [h]⟩
  unfold eval
  rw [dite_eq_left_of_eq_true (eq_true hhalts)]
  rcases Option.isSome_iff_exists.1 (Nat.find_spec hhalts) with ⟨r, hr⟩
  rw [hr]
  exact (Prod.mk.inj (M.runAux_unique w hr h)).2

theorem eval_nil (M : PebbleTransducer Q Γ Δ k) : M.eval [] = [] := by
  classical
  unfold eval
  by_cases h : M.HaltsFrom M.start []
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rcases Option.isSome_iff_exists.1 (Nat.find_spec h) with ⟨⟨q_f, out⟩, hr⟩
    rw [hr]
    exact M.runAux_nil_out hr
  · rw [dite_eq_right_of_eq_false (eq_false h)]

end PebbleTransducer

/-- Predicate stating that `f : List Γ → List Δ` is computed by a total `k`-pebble transducer. -/
@[expose] def IsPebbleTransducerFun {Γ Δ : Type*} (k : ℕ) (_hk : 1 ≤ k)
    (f : List Γ → List Δ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : PebbleTransducer Q Γ Δ k),
    M.IsTotal ∧ ∀ w, M.eval w = f w

/-! ## Regular functions belong to `Pebble 1` without requiring `[Finite Δ]` -/

/-- Every regular function over a finite input alphabet belongs to `Pebble 1` (without requiring
the output alphabet `Δ` to be finite). -/
theorem isRegularFun_mem_pebble_one {Γ Δ : Type*} [Finite Γ] {f : List Γ → List Δ}
    (hf : IsRegularFun f) : f ∈ Pebble 1 := by
  classical
  obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin Γ
  rcases hf with ⟨Q, _, T, htot, hT⟩
  let outOf (p : Q × Fin nΓ) : List Δ :=
    match T.deltaSym p.1 (eΓ.symm p.2) with
    | .halt => []
    | .step _ _ out => out
  let Ttag : TwoWayDFT Q Γ (Q × Fin nΓ) :=
    { start := T.start
      deltaLeft := T.deltaLeft
      deltaSym := fun q a =>
        match T.deltaSym q a with
        | .halt => .halt
        | .step q' dir _ => .step q' dir [(q, eΓ a)]
      deltaRight := T.deltaRight }
  have hsim : ∀ (w : List Γ) (n : ℕ) (q : Q) (p : Fin (w.length + 2))
      (res : List (Δ × Fin w.length)),
      T.runAux w n (q, p) = some res →
      ∃ resTag : List ((Q × Fin nΓ) × Fin w.length),
        Ttag.runAux w n (q, p) = some resTag ∧
        resTag.flatMap (fun x => outOf x.1) = res.map Prod.fst := by
    intro w n
    induction n with
    | zero => intro _ _ _ h; simp [TwoWayDFT.runAux_zero] at h
    | succ n ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h
      by_cases hp0 : p.1 = 0
      · have h0 : p = 0 := Fin.ext hp0; subst h0
        rw [T.stepCfg_left] at h
        rw [TwoWayDFT.runAux_succ, Ttag.stepCfg_left]
        dsimp only [Ttag]
        cases hdl : T.deltaLeft q with
        | halt => rw [hdl] at h; cases h; exact ⟨[], rfl, rfl⟩
        | step q' dir =>
          rw [hdl] at h; dsimp only at h ⊢
          cases hm : movePos (0 : Fin (w.length + 2)) dir with
          | none => rw [hm] at h; cases h; exact ⟨[], rfl, rfl⟩
          | some p' =>
            rw [hm] at h
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨rt, hrt, heq⟩ := ih q' p' res' hres'
            exact ⟨rt, by rw [Option.map_some]; dsimp only; rw [hrt]; rfl, heq⟩
      · by_cases hp1 : p.1 ≤ w.length
        · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
          have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hpeq] at h ⊢
          rw [T.stepCfg_sym] at h
          rw [TwoWayDFT.runAux_succ, Ttag.stepCfg_sym]
          dsimp only [Ttag]
          cases hds : T.deltaSym q w[j] with
          | halt => rw [hds] at h; cases h; exact ⟨[], rfl, rfl⟩
          | step q' dir out =>
            rw [hds] at h; dsimp only at h ⊢
            cases hm : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir with
            | none => rw [hm] at h; cases h; exact ⟨[], rfl, rfl⟩
            | some p' =>
              rw [hm] at h
              simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨rt, hrt, heq⟩ := ih q' p' res' hres'
              refine ⟨((q, eΓ w[j]), j) :: rt, ?_, ?_⟩
              · rw [Option.map_some]; dsimp only; rw [hrt]; rfl
              · simp only [List.flatMap_cons, outOf, Equiv.symm_apply_apply, hds, List.map_append,
                  List.map_map, Function.comp_def, heq, List.map_id']
        · have hlast : p = Fin.last (w.length + 1) :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          subst hlast
          rw [T.stepCfg_right] at h
          rw [TwoWayDFT.runAux_succ, Ttag.stepCfg_right]
          dsimp only [Ttag]
          cases hdr : T.deltaRight q with
          | halt => rw [hdr] at h; cases h; exact ⟨[], rfl, rfl⟩
          | step q' dir =>
            rw [hdr] at h; dsimp only at h ⊢
            cases hm : movePos (Fin.last (w.length + 1)) dir with
            | none => rw [hm] at h; cases h; exact ⟨[], rfl, rfl⟩
            | some p' =>
              rw [hm] at h
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨rt, hrt, heq⟩ := ih q' p' res' hres'
              exact ⟨rt, by rw [Option.map_some]; dsimp only; rw [hrt]; rfl, heq⟩
  have hTtag_tot : Ttag.IsTotal := fun w => by
    rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
    obtain ⟨rt, hrt, _⟩ := hsim w _ T.start 0 res hres
    exact ⟨_, by rw [show Ttag.start = T.start from rfl, hrt]; rfl⟩
  refine ⟨Q × Fin nΓ, inferInstance, Ttag.evalOrigin,
    fun p u => if u = [] then [] else outOf p,
    ⟨Q, inferInstance, Ttag, hTtag_tot, fun _ => rfl⟩,
    fun p => ⟨IsRegularFun.const_of_ne_nil (outOf p), ?_⟩, ?_⟩
  · refine ((Set.finite_singleton ([] : List Δ)).union
      (Set.finite_singleton (outOf p))).subset ?_
    rintro y ⟨u, rfl⟩
    by_cases hu : u = [] <;> simp [hu]
  · funext w
    rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
    obtain ⟨rt, hrt, heq⟩ := hsim w _ T.start 0 res hres
    rw [← hT w, T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres, pebble_eq_flatMap,
      Ttag.evalOrigin_eq_of_runAux w hrt, ← heq]
    exact (List.flatMap_congr fun x _ => by simp [markAt_ne_nil]).symm

/-! ## Depth-reduction subcall transducer and simulation lemmas -/

/-- State space of a `(k + 1)`-pebble sub-transducer simulating depth `≥ 1` of a `(k + 2)`-pebble
transducer: `.inl q` runs normally, `.inr (.inl q_ret)` halts after popping to depth `0` in
`q_ret`, and `.inr (.inr q_halt)` halts after a global halt in `q_halt`. -/
abbrev PebbleSubQ (Q : Type*) := Q ⊕ Q ⊕ Q

/-- Sub-transducer simulating depth `≥ 1` of `M : PebbleTransducer Q Γ Δ (k + 2)` with a fixed
bottom pebble encoded by `(extract, isLeft, isRight)`. -/
def PebbleTransducer.mkSub {Q Γ Γ' Δ : Type*} {k : ℕ}
    (M : PebbleTransducer Q Γ Δ (k + 2))
    (extract : Γ' → Γ × Bool) (isLeft isRight : Bool) :
    PebbleTransducer (PebbleSubQ Q) Γ' Δ (k + 1) where
  start := .inl M.start
  deltaLeft d s mask :=
    match s with
    | .inr _ => .halt
    | .inl q =>
      match M.deltaLeft d.succ q (Fin.cons isLeft mask) with
      | .halt => .move (.inr (.inr q)) .stay
      | .move _ .left => .move (.inr (.inr q)) .stay
      | .move q' dir => .move (.inl q') dir
      | .push callee =>
        if d.1 + 1 < k + 1 then .push (.inl callee) else .move (.inr (.inr q)) .stay
      | .pop ret =>
        if d.1 = 0 then .move (.inr (.inl ret)) .stay else .pop (.inl ret)
  deltaSym d s a' mask :=
    match s with
    | .inr _ => .halt
    | .inl q =>
      let ab := extract a'
      match M.deltaSym d.succ q ab.1 (Fin.cons ab.2 mask) with
      | .halt => .move (.inr (.inr q)) .stay []
      | .move q' dir out => .move (.inl q') dir out
      | .push callee =>
        if d.1 + 1 < k + 1 then .push (.inl callee) else .move (.inr (.inr q)) .stay []
      | .pop ret =>
        if d.1 = 0 then .move (.inr (.inl ret)) .stay [] else .pop (.inl ret)
  deltaRight d s mask :=
    match s with
    | .inr _ => .halt
    | .inl q =>
      match M.deltaRight d.succ q (Fin.cons isRight mask) with
      | .halt => .move (.inr (.inr q)) .stay
      | .move _ .right => .move (.inr (.inr q)) .stay
      | .move q' dir => .move (.inl q') dir
      | .push callee =>
        if d.1 + 1 < k + 1 then .push (.inl callee) else .move (.inr (.inr q)) .stay
      | .pop ret =>
        if d.1 = 0 then .move (.inr (.inl ret)) .stay else .pop (.inl ret)

private theorem mkSub_inr_step {Q Γ Γ' Δ : Type*} {k : ℕ}
    (M : PebbleTransducer Q Γ Δ (k + 2))
    (extract : Γ' → Γ × Bool) (isLeft isRight : Bool)
    (u : List Γ') (r : Q ⊕ Q) (stk : List (Fin (u.length + 2))) (pos : Fin (u.length + 2)) :
    (M.mkSub extract isLeft isRight).step u ⟨.inr r, stk, pos⟩ = none := by
  unfold PebbleTransducer.step
  split_ifs <;> rfl

private theorem mkSub_inr_runAux {Q Γ Γ' Δ : Type*} {k : ℕ}
    (M : PebbleTransducer Q Γ Δ (k + 2))
    (extract : Γ' → Γ × Bool) (isLeft isRight : Bool)
    (u : List Γ') (r : Q ⊕ Q) (stk : List (Fin (u.length + 2))) (pos : Fin (u.length + 2)) :
    (M.mkSub extract isLeft isRight).runAux u 1 ⟨.inr r, stk, pos⟩ = some (.inr r, []) := by
  simp [PebbleTransducer.runAux, mkSub_inr_step]

private theorem cast_movePos {n m : ℕ} (h : n = m) (p : Fin (n + 2)) (dir : Move) :
    movePos (Fin.cast (by rw [h]) p) dir = (movePos p dir).map (Fin.cast (by rw [h])) := by
  subst h; simp

private theorem mkSub_step_corresp {Q Γ Γ' Δ : Type*} {k : ℕ}
    (M : PebbleTransducer Q Γ Δ (k + 2))
    (extract : Γ' → Γ × Bool) (isLeft isRight : Bool)
    (w : List Γ) (p0 : Fin (w.length + 2)) (u : List Γ') (hu : u.length = w.length)
    (hleft : isLeft = decide (p0.1 = 0))
    (hright : isRight = decide (p0.1 = w.length + 1))
    (hsym : ∀ (j : Fin w.length),
      extract (u[j.1]'(by rw [hu]; exact j.2)) = (w[j], decide (p0.1 = j.1 + 1)))
    (q : Q) (stk' : List (Fin (u.length + 2))) (hstk : stk'.length < k + 1)
    (pos' : Fin (u.length + 2)) :
    let castP : Fin (u.length + 2) → Fin (w.length + 2) := Fin.cast (by rw [hu])
    let c : PebbleCfg Q w.length := ⟨q, stk'.map castP ++ [p0], castP pos'⟩
    let c' : PebbleCfg (PebbleSubQ Q) u.length := ⟨.inl q, stk', pos'⟩
    let Msub := M.mkSub extract isLeft isRight
    match M.step w c with
    | none =>
      Msub.step u c' = some (⟨.inr (.inr q), stk', pos'⟩, [])
    | some (c_next, out) =>
      if c_next.stk = [] then
        c_next.pos = p0 ∧ out = [] ∧
          Msub.step u c' = some (⟨.inr (.inl c_next.state), stk', pos'⟩, [])
      else
        ∃ stk'_next pos'_next,
          stk'_next.length < k + 1 ∧
          c_next = ⟨c_next.state, stk'_next.map castP ++ [p0], castP pos'_next⟩ ∧
          Msub.step u c' = some (⟨.inl c_next.state, stk'_next, pos'_next⟩, out) := by
  intro castP c c' Msub
  let d' : Fin (k + 1) := ⟨stk'.length, hstk⟩
  have hlen : (stk'.map castP ++ [p0]).length = stk'.length + 1 := by simp
  have hdepthM : c.stk.length < k + 2 := by dsimp only [c]; rw [hlen]; omega
  have hd_eq : (⟨c.stk.length, hdepthM⟩ : Fin (k + 2)) = d'.succ :=
    Fin.ext (by dsimp only [c, d']; rw [hlen]; rfl)
  have hmask_eq : coincMask (k + 2) c.stk c.pos =
      Fin.cons (decide (p0 = castP pos')) (coincMask (k + 1) stk' pos') := by
    dsimp only [c]
    rw [coincMask_append_singleton]
    congr 1
    funext r
    simp only [coincMask, ← List.map_reverse, List.getElem?_map]
    cases stk'.reverse[r.1]? with
    | none => rfl
    | some p =>
      simp only [Option.map_some, decide_eq_decide]
      exact ⟨fun h => Fin.ext (by simpa [castP] using congrArg Fin.val h),
        fun h => congrArg castP h⟩
  have hcast_move : ∀ dir : Move, movePos (castP pos') dir = (movePos pos' dir).map castP :=
    fun dir => cast_movePos hu pos' dir
  have hiff_push : (stk'.length + 1 + 1 < k + 2) ↔ (stk'.length + 1 < k + 1) := by omega
  have hne : stk'.map castP ++ [p0] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  by_cases h0 : pos'.1 = 0
  · have h0c : c.pos.1 = 0 := h0
    have hdec : decide (p0 = castP pos') = isLeft := by
      rw [hleft, decide_eq_decide, Fin.ext_iff]; simp [castP, h0]
    have hMs : M.step w c =
        match M.deltaLeft d'.succ q (Fin.cons isLeft (coincMask (k + 1) stk' pos')) with
        | .halt => none
        | .move q' dir =>
          (movePos pos' dir).map fun p' => (⟨q', stk'.map castP ++ [p0], castP p'⟩, [])
        | .push callee =>
          if stk'.length + 1 < k + 1 then
            some (⟨callee, castP pos' :: (stk'.map castP ++ [p0]), 0⟩, [])
          else none
        | .pop ret =>
          match stk'.map castP ++ [p0] with
          | [] => none
          | p_top :: rest => some (⟨ret, rest, p_top⟩, []) := by
      unfold PebbleTransducer.step
      rw [dite_eq_left_of_eq_true (eq_true hdepthM), hd_eq, hmask_eq,
        dite_eq_left_of_eq_true (eq_true h0c), hdec]
      cases M.deltaLeft d'.succ q (Fin.cons isLeft (coincMask (k + 1) stk' pos')) with
      | halt => rfl
      | move q' dir =>
        dsimp only [c]; rw [hcast_move dir]; cases movePos pos' dir <;> rfl
      | push callee =>
        dsimp only [c]; rw [hlen]; simp only [hiff_push]
      | pop ret => rfl
    have hSub : Msub.step u c' =
        match M.deltaLeft d'.succ q (Fin.cons isLeft (coincMask (k + 1) stk' pos')) with
        | .halt => some (⟨.inr (.inr q), stk', pos'⟩, [])
        | .move _ .left => some (⟨.inr (.inr q), stk', pos'⟩, [])
        | .move q' dir => (movePos pos' dir).map fun p' => (⟨.inl q', stk', p'⟩, [])
        | .push callee =>
          if stk'.length + 1 < k + 1 then some (⟨.inl callee, pos' :: stk', 0⟩, [])
          else some (⟨.inr (.inr q), stk', pos'⟩, [])
        | .pop ret =>
          if stk'.length = 0 then some (⟨.inr (.inl ret), stk', pos'⟩, [])
          else match stk' with
            | [] => none
            | p_top :: rest => some (⟨.inl ret, rest, p_top⟩, []) := by
      unfold PebbleTransducer.step
      rw [dite_eq_left_of_eq_true (eq_true hstk), dite_eq_left_of_eq_true (eq_true h0)]
      dsimp only [Msub, PebbleTransducer.mkSub, c', d']
      cases M.deltaLeft d'.succ q (Fin.cons isLeft (coincMask (k + 1) stk' pos')) with
      | halt => simp [movePos_stay]
      | move q' dir => cases dir <;> simp [movePos_stay]
      | push callee => by_cases hp : stk'.length + 1 < k + 1 <;> simp [hp, movePos_stay]
      | pop ret =>
        by_cases hz : stk'.length = 0
        · simp [hz, movePos_stay]
        · simp only [hz, ↓reduceIte]; cases stk' <;> rfl
    rw [hMs, hSub]
    cases M.deltaLeft d'.succ q (Fin.cons isLeft (coincMask (k + 1) stk' pos')) with
    | halt => rfl
    | move q' dir =>
      cases dir with
      | left =>
        have hmn : movePos pos' .left = none := by simp [movePos_eq, h0]
        simp [hmn]
      | stay =>
        simp only [movePos_stay, Option.map_some, hne, ↓reduceIte]
        exact ⟨stk', pos', hstk, rfl, rfl⟩
      | right =>
        have hlt : pos'.1 + 1 < u.length + 2 := by omega
        simp only [movePos_right_of_lt hlt, Option.map_some, hne, ↓reduceIte]
        exact ⟨stk', ⟨pos'.1 + 1, hlt⟩, hstk, rfl, rfl⟩
    | push callee =>
      by_cases hp : stk'.length + 1 < k + 1
      · simp only [hp, ↓reduceIte, List.cons_ne_nil]
        exact ⟨pos' :: stk', 0, by simp [hp], rfl, rfl⟩
      · simp [hp]
    | pop ret =>
      cases stk' with
      | nil => simp
      | cons p_top rest =>
        have hne' : rest.map castP ++ [p0] ≠ [] :=
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        simp only [List.map_cons, List.cons_append, List.length_cons, Nat.add_one_ne_zero,
          ↓reduceIte, hne']
        exact ⟨rest, p_top, by simp at hstk; omega, rfl, rfl⟩
  · have h0c : c.pos.1 ≠ 0 := h0
    by_cases h1 : pos'.1 ≤ u.length
    · have h1c : c.pos.1 ≤ w.length := by simp only [c, castP, Fin.val_cast]; omega
      let j : Fin w.length := ⟨pos'.1 - 1, by omega⟩
      have hdec : decide (p0 = castP pos') = decide (p0.1 = j.1 + 1) := by
        rw [decide_eq_decide, Fin.ext_iff]; simp only [castP, Fin.val_cast, j]; omega
      have hMs : M.step w c =
          match M.deltaSym d'.succ q w[j]
              (Fin.cons (decide (p0.1 = j.1 + 1)) (coincMask (k + 1) stk' pos')) with
          | .halt => none
          | .move q' dir out =>
            (movePos pos' dir).map fun p' => (⟨q', stk'.map castP ++ [p0], castP p'⟩, out)
          | .push callee =>
            if stk'.length + 1 < k + 1 then
              some (⟨callee, castP pos' :: (stk'.map castP ++ [p0]), 0⟩, [])
            else none
          | .pop ret =>
            match stk'.map castP ++ [p0] with
            | [] => none
            | p_top :: rest => some (⟨ret, rest, p_top⟩, []) := by
        unfold PebbleTransducer.step
        rw [dite_eq_left_of_eq_true (eq_true hdepthM), hd_eq, hmask_eq,
          dite_eq_right_of_eq_false (eq_false h0c), dite_eq_left_of_eq_true (eq_true h1c), hdec]
        dsimp only
        have hwj : w[(⟨c.pos.1 - 1, by omega⟩ : Fin w.length)] = w[j] :=
          congrArg (fun x : Fin w.length => w[x]) (Fin.ext (by simp [c, castP, j]))
        rw [hwj]
        cases M.deltaSym d'.succ q w[j] _ with
        | halt => rfl
        | move q' dir out =>
          dsimp only [c]; rw [hcast_move dir]; cases movePos pos' dir <;> rfl
        | push callee =>
          dsimp only [c]; rw [hlen]; simp only [hiff_push]
        | pop ret => rfl
      have hSub : Msub.step u c' =
          match M.deltaSym d'.succ q w[j]
              (Fin.cons (decide (p0.1 = j.1 + 1)) (coincMask (k + 1) stk' pos')) with
          | .halt => some (⟨.inr (.inr q), stk', pos'⟩, [])
          | .move q' dir out => (movePos pos' dir).map fun p' => (⟨.inl q', stk', p'⟩, out)
          | .push callee =>
            if stk'.length + 1 < k + 1 then some (⟨.inl callee, pos' :: stk', 0⟩, [])
            else some (⟨.inr (.inr q), stk', pos'⟩, [])
          | .pop ret =>
            if stk'.length = 0 then some (⟨.inr (.inl ret), stk', pos'⟩, [])
            else match stk' with
              | [] => none
              | p_top :: rest => some (⟨.inl ret, rest, p_top⟩, []) := by
        unfold PebbleTransducer.step
        rw [dite_eq_left_of_eq_true (eq_true hstk), dite_eq_right_of_eq_false (eq_false h0),
          dite_eq_left_of_eq_true (eq_true h1)]
        dsimp only [Msub, PebbleTransducer.mkSub, c', d']
        have hjsym := hsym j
        simp only [j] at hjsym
        simp only [Fin.getElem_fin]
        rw [hjsym]
        cases M.deltaSym d'.succ q w[j] _ with
        | halt => simp [movePos_stay]
        | move q' dir out => rfl
        | push callee => by_cases hp : stk'.length + 1 < k + 1 <;> simp [hp, movePos_stay]
        | pop ret =>
          by_cases hz : stk'.length = 0
          · simp [hz, movePos_stay]
          · simp only [hz, ↓reduceIte]
      rw [hMs, hSub]
      cases M.deltaSym d'.succ q w[j] _ with
      | halt => rfl
      | move q' dir out =>
        have hms : ∃ p', movePos pos' dir = some p' := by
          cases dir with
          | left =>
            exact ⟨⟨pos'.1 - 1, by omega⟩, by
              simp [movePos_eq, Nat.pos_of_ne_zero h0]⟩
          | stay => exact ⟨pos', movePos_stay pos'⟩
          | right => exact ⟨⟨pos'.1 + 1, by omega⟩, movePos_right_of_lt (by omega)⟩
        rcases hms with ⟨p', hp'⟩
        simp only [hp', Option.map_some, hne, ↓reduceIte]
        exact ⟨stk', p', hstk, rfl, rfl⟩
      | push callee =>
        by_cases hp : stk'.length + 1 < k + 1
        · simp only [hp, ↓reduceIte, List.cons_ne_nil]
          exact ⟨pos' :: stk', 0, by simp [hp], rfl, rfl⟩
        · simp [hp]
      | pop ret =>
        cases stk' with
        | nil => simp
        | cons p_top rest =>
          have hne' : rest.map castP ++ [p0] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          simp only [List.map_cons, List.cons_append, List.length_cons, Nat.add_one_ne_zero,
            ↓reduceIte, hne']
          exact ⟨rest, p_top, by simp at hstk; omega, rfl, rfl⟩
    · have h1c : ¬(c.pos.1 ≤ w.length) := by simp only [c, castP, Fin.val_cast]; omega
      have hpos_last : pos'.1 = u.length + 1 := by have := pos'.2; omega
      have hdec : decide (p0 = castP pos') = isRight := by
        rw [hright, decide_eq_decide, Fin.ext_iff]; simp only [castP, Fin.val_cast]; omega
      have hMs : M.step w c =
          match M.deltaRight d'.succ q (Fin.cons isRight (coincMask (k + 1) stk' pos')) with
          | .halt => none
          | .move q' dir =>
            (movePos pos' dir).map fun p' => (⟨q', stk'.map castP ++ [p0], castP p'⟩, [])
          | .push callee =>
            if stk'.length + 1 < k + 1 then
              some (⟨callee, castP pos' :: (stk'.map castP ++ [p0]), 0⟩, [])
            else none
          | .pop ret =>
            match stk'.map castP ++ [p0] with
            | [] => none
            | p_top :: rest => some (⟨ret, rest, p_top⟩, []) := by
        unfold PebbleTransducer.step
        rw [dite_eq_left_of_eq_true (eq_true hdepthM), hd_eq, hmask_eq,
          dite_eq_right_of_eq_false (eq_false h0c), dite_eq_right_of_eq_false (eq_false h1c), hdec]
        cases M.deltaRight d'.succ q _ with
        | halt => rfl
        | move q' dir => dsimp only [c]; rw [hcast_move dir]; cases movePos pos' dir <;> rfl
        | push callee => dsimp only [c]; rw [hlen]; simp only [hiff_push]
        | pop ret => rfl
      have hSub : Msub.step u c' =
          match M.deltaRight d'.succ q (Fin.cons isRight (coincMask (k + 1) stk' pos')) with
          | .halt => some (⟨.inr (.inr q), stk', pos'⟩, [])
          | .move _ .right => some (⟨.inr (.inr q), stk', pos'⟩, [])
          | .move q' dir => (movePos pos' dir).map fun p' => (⟨.inl q', stk', p'⟩, [])
          | .push callee =>
            if stk'.length + 1 < k + 1 then some (⟨.inl callee, pos' :: stk', 0⟩, [])
            else some (⟨.inr (.inr q), stk', pos'⟩, [])
          | .pop ret =>
            if stk'.length = 0 then some (⟨.inr (.inl ret), stk', pos'⟩, [])
            else match stk' with
              | [] => none
              | p_top :: rest => some (⟨.inl ret, rest, p_top⟩, []) := by
        unfold PebbleTransducer.step
        rw [dite_eq_left_of_eq_true (eq_true hstk), dite_eq_right_of_eq_false (eq_false h0),
          dite_eq_right_of_eq_false (eq_false h1)]
        dsimp only [Msub, PebbleTransducer.mkSub, c', d']
        cases M.deltaRight d'.succ q _ with
        | halt => simp [movePos_stay]
        | move q' dir => cases dir <;> simp [movePos_stay]
        | push callee => by_cases hp : stk'.length + 1 < k + 1 <;> simp [hp, movePos_stay]
        | pop ret =>
          by_cases hz : stk'.length = 0
          · simp [hz, movePos_stay]
          · simp only [hz, ↓reduceIte]; cases stk' <;> rfl
      rw [hMs, hSub]
      cases M.deltaRight d'.succ q _ with
      | halt => rfl
      | move q' dir =>
        cases dir with
        | left =>
          have hm : movePos pos' .left = some ⟨pos'.1 - 1, by omega⟩ := by
            simp [movePos_eq, Nat.pos_of_ne_zero h0]
          simp only [hm, Option.map_some, hne, ↓reduceIte]
          exact ⟨stk', ⟨pos'.1 - 1, by omega⟩, hstk, rfl, rfl⟩
        | stay =>
          simp only [movePos_stay, Option.map_some, hne, ↓reduceIte]
          exact ⟨stk', pos', hstk, rfl, rfl⟩
        | right =>
          have hmn : movePos pos' .right = none := by
            rw [movePos_eq]; simp only [show ¬(pos'.1 + 1 < u.length + 2) by omega, ↓reduceDIte]
          simp [hmn]
      | push callee =>
        by_cases hp : stk'.length + 1 < k + 1
        · simp only [hp, ↓reduceIte, List.cons_ne_nil]
          exact ⟨pos' :: stk', 0, by simp [hp], rfl, rfl⟩
        · simp [hp]
      | pop ret =>
        cases stk' with
        | nil => simp
        | cons p_top rest =>
          have hne' : rest.map castP ++ [p0] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          simp only [List.map_cons, List.cons_append, List.length_cons, Nat.add_one_ne_zero,
            ↓reduceIte, hne']
          exact ⟨rest, p_top, by simp at hstk; omega, rfl, rfl⟩

/-- Forward simulation of a subcall: if `M` halts from a depth `≥ 1` configuration in `n` steps,
then either `M.mkSub` halts in `.inr (.inr q_f)` with the full output, or `M.mkSub` halts in
`.inr (.inl q_ret)` with prefix `out₁` and `M` finishes from `⟨q_ret, [], p0⟩` in `< n` steps
with suffix `out₂`. -/
theorem PebbleTransducer.mkSub_sim_forward {Q Γ Γ' Δ : Type*} {k : ℕ}
    (M : PebbleTransducer Q Γ Δ (k + 2))
    (extract : Γ' → Γ × Bool) (isLeft isRight : Bool)
    (w : List Γ) (p0 : Fin (w.length + 2)) (u : List Γ') (hu : u.length = w.length)
    (hleft : isLeft = decide (p0.1 = 0))
    (hright : isRight = decide (p0.1 = w.length + 1))
    (hsym : ∀ (j : Fin w.length),
      extract (u[j.1]'(by rw [hu]; exact j.2)) = (w[j], decide (p0.1 = j.1 + 1)))
    {n : ℕ} {q q_f : Q} {stk' : List (Fin (u.length + 2))} (hstk : stk'.length < k + 1)
    {pos' : Fin (u.length + 2)} {out : List Δ}
    (hrun : M.runAux w n ⟨q, stk'.map (Fin.cast (by rw [hu])) ++ [p0],
      Fin.cast (by rw [hu]) pos'⟩ = some (q_f, out)) :
    let Msub := M.mkSub extract isLeft isRight
    (∃ m, Msub.runAux u m ⟨.inl q, stk', pos'⟩ = some (.inr (.inr q_f), out)) ∨
    (∃ m q_ret out₁ n₂ out₂, n₂ < n ∧ out = out₁ ++ out₂ ∧
      Msub.runAux u m ⟨.inl q, stk', pos'⟩ = some (.inr (.inl q_ret), out₁) ∧
      M.runAux w n₂ ⟨q_ret, [], p0⟩ = some (q_f, out₂)) := by
  intro Msub
  induction n generalizing q stk' pos' out with
  | zero => simp [PebbleTransducer.runAux] at hrun
  | succ n ih =>
    rw [PebbleTransducer.runAux] at hrun
    have hcor := mkSub_step_corresp M extract isLeft isRight w p0 u hu hleft hright hsym
      q stk' hstk pos'
    dsimp only at hcor
    cases hs : M.step w ⟨q, stk'.map (Fin.cast (by rw [hu])) ++ [p0],
        Fin.cast (by rw [hu]) pos'⟩ with
    | none =>
      rw [hs] at hrun hcor; dsimp only at hcor
      rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
      left
      refine ⟨2, ?_⟩
      rw [PebbleTransducer.runAux, hcor]; dsimp only; rw [mkSub_inr_runAux]; rfl
    | some p =>
      rcases p with ⟨c_next, out0⟩
      rw [hs] at hrun hcor; dsimp only at hcor
      simp only [Option.map_eq_some_iff] at hrun
      rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      by_cases hnil : c_next.stk = []
      · simp only [hnil, ↓reduceIte] at hcor
        rcases hcor with ⟨hpos_eq, hout0, hstep_sub⟩
        right
        refine ⟨2, c_next.state, [], n, out', Nat.lt_succ_self n, by simp [hout0], ?_, ?_⟩
        · rw [PebbleTransducer.runAux, hstep_sub]; dsimp only; rw [mkSub_inr_runAux]; rfl
        · have hc_eq : c_next = ⟨c_next.state, [], p0⟩ := by
            cases c_next; simp only at hnil hpos_eq; subst hnil hpos_eq; rfl
          rwa [← hc_eq]
      · simp only [hnil, ↓reduceIte] at hcor
        rcases hcor with ⟨stk'_n, pos'_n, hstk_n, hc_eq, hstep_sub⟩
        rw [hc_eq] at hr'
        rcases ih hstk_n hr' with ⟨m, hm⟩ | ⟨m, q_ret, out₁, n₂, out₂, hn₂, hout', hm, hM2⟩
        · left
          refine ⟨m + 1, ?_⟩
          rw [PebbleTransducer.runAux, hstep_sub]; dsimp only; rw [hm]; rfl
        · right
          refine ⟨m + 1, q_ret, out0 ++ out₁, n₂, out₂, Nat.lt_succ_of_lt hn₂,
            by rw [hout', List.append_assoc], ?_, hM2⟩
          rw [PebbleTransducer.runAux, hstep_sub]; dsimp only; rw [hm]; rfl

/-- Backward simulation of a subcall: halting of `M.mkSub` translates directly into halting or
depth-0 return of `M`. -/
theorem PebbleTransducer.mkSub_sim_backward {Q Γ Γ' Δ : Type*} {k : ℕ}
    (M : PebbleTransducer Q Γ Δ (k + 2))
    (extract : Γ' → Γ × Bool) (isLeft isRight : Bool)
    (w : List Γ) (p0 : Fin (w.length + 2)) (u : List Γ') (hu : u.length = w.length)
    (hleft : isLeft = decide (p0.1 = 0))
    (hright : isRight = decide (p0.1 = w.length + 1))
    (hsym : ∀ (j : Fin w.length),
      extract (u[j.1]'(by rw [hu]; exact j.2)) = (w[j], decide (p0.1 = j.1 + 1)))
    {m : ℕ} {q : Q} {stk' : List (Fin (u.length + 2))} (hstk : stk'.length < k + 1)
    {pos' : Fin (u.length + 2)} {r_f : PebbleSubQ Q} {out₁ : List Δ}
    (hsub : (M.mkSub extract isLeft isRight).runAux u m ⟨.inl q, stk', pos'⟩ =
      some (r_f, out₁)) :
    match r_f with
    | .inl _ => False
    | .inr (.inr q_halt) =>
      ∃ n, M.runAux w n ⟨q, stk'.map (Fin.cast (by rw [hu])) ++ [p0],
        Fin.cast (by rw [hu]) pos'⟩ = some (q_halt, out₁)
    | .inr (.inl q_ret) =>
      ∀ n₂ q_f out₂, M.runAux w n₂ ⟨q_ret, [], p0⟩ = some (q_f, out₂) →
        ∃ n, M.runAux w n ⟨q, stk'.map (Fin.cast (by rw [hu])) ++ [p0],
          Fin.cast (by rw [hu]) pos'⟩ = some (q_f, out₁ ++ out₂) := by
  induction m generalizing q stk' pos' r_f out₁ with
  | zero => simp [PebbleTransducer.runAux] at hsub
  | succ m ih =>
    rw [PebbleTransducer.runAux] at hsub
    have hcor := mkSub_step_corresp M extract isLeft isRight w p0 u hu hleft hright hsym
      q stk' hstk pos'
    dsimp only at hcor
    cases hs : M.step w ⟨q, stk'.map (Fin.cast (by rw [hu])) ++ [p0],
        Fin.cast (by rw [hu]) pos'⟩ with
    | none =>
      rw [hs] at hcor; dsimp only at hcor
      rw [hcor] at hsub
      simp only [Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨⟨r_f', out'⟩, hr', heq⟩
      cases m with
      | zero => simp [PebbleTransducer.runAux] at hr'
      | succ m' =>
        rw [PebbleTransducer.runAux, mkSub_inr_step] at hr'
        rcases Prod.mk.inj (Option.some.inj hr') with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨1, by simp [PebbleTransducer.runAux, hs]⟩
    | some p =>
      rcases p with ⟨c_next, out0⟩
      rw [hs] at hcor; dsimp only at hcor
      by_cases hnil : c_next.stk = []
      · simp only [hnil, ↓reduceIte] at hcor
        rcases hcor with ⟨hpos_eq, hout0, hstep_sub⟩
        rw [hstep_sub] at hsub
        simp only [Option.map_eq_some_iff] at hsub
        rcases hsub with ⟨⟨r_f', out'⟩, hr', heq⟩
        cases m with
        | zero => simp [PebbleTransducer.runAux] at hr'
        | succ m' =>
          rw [PebbleTransducer.runAux, mkSub_inr_step] at hr'
          rcases Prod.mk.inj (Option.some.inj hr') with ⟨rfl, rfl⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          intro n₂ q_f out₂ hM2
          have hc_eq : c_next = ⟨c_next.state, [], p0⟩ := by
            cases c_next; simp only at hnil hpos_eq; subst hnil hpos_eq; rfl
          refine ⟨n₂ + 1, ?_⟩
          rw [PebbleTransducer.runAux, hs, hc_eq]; dsimp only; rw [hM2, hout0]; rfl
      · simp only [hnil, ↓reduceIte] at hcor
        rcases hcor with ⟨stk'_n, pos'_n, hstk_n, hc_eq, hstep_sub⟩
        rw [hstep_sub] at hsub
        simp only [Option.map_eq_some_iff] at hsub
        rcases hsub with ⟨⟨r_f', out'⟩, hr', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hrec := ih hstk_n hr'
        cases r_f' with
        | inl _ => exact hrec
        | inr r2 =>
          cases r2 with
          | inr q_halt =>
            rcases hrec with ⟨n, hn⟩
            refine ⟨n + 1, ?_⟩
            rw [PebbleTransducer.runAux, hs, hc_eq]; dsimp only; rw [hn]; rfl
          | inl q_ret =>
            intro n₂ q_f out₂ hM2
            rcases hrec n₂ q_f out₂ hM2 with ⟨n, hn⟩
            refine ⟨n + 1, ?_⟩
            rw [PebbleTransducer.runAux, hs, hc_eq]; dsimp only; rw [hn]
            simp [List.append_assoc]

end Papers.arxiv_2301_09234
