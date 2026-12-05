module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.GameSimPrimrec

/-!
# Unified Interruptible Staircase Simulation Engine

This module defines the unified primitive-recursive multi-game simulation engine driving
Theorems 2, 3, 5, and 4 in Section 3 of Nikolay Vereshchagin's *"On information content in certain
objects"* (`arXiv:2307.04530v1`).

For any regime `reg : SimRegime` (`.nn`, `.hh`, `.hn`, `.nh`), optimal base Kleene code `cW`, and
optimal total reference code `cT`, `runSim reg cW cT t` runs countably many independent
staircase-avoidance games on sparse parameter pairs `(n_k, c_k)` in parallel using a 1-step-per-turn
interruptible staircase controller `oneStepBobMove`, producing prefix-monotone program enumerators
`simEmitU` and `simEmitV`.

## Main declarations

* `SimRegime`: enumeration of the four lower-bound regimes (`N|N`, `H|H`, `H|N`, `N|H`).
* `SimGameData`, `SimState`, `oneStepBobMove`, `freshWord`, `redInputs`, `redCellOf`,
  `collectReds`, `addYWord`, `addXWord`, `stepBobMove`, `stepCScanner`, `stepGameAtom`, `stepSim`,
  `runSim`, `simEmitU`, `simEmitV`.
* `length_wordsOfLength`, `runSim_step`, `length_games_runSim`, `simEmitU_prefix`,
  `simEmitV_prefix`, `length_redInputs`: structural and prefix-monotonicity properties.

## Source correspondence

* Section 3 (`main-eng.tex`, lines 340–430, 545–617, 685–695): parallel graph-enumeration
  constructions reducing Theorems 2, 3, 5, and 4 to staircase avoidance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

/-! ## Simulation Regimes and Parameter Accessors -/

/-- The four non-reducibility regimes established in Section 3:
`.nn` (Theorem 2, `N^U_n | N^V_{n+c}`), `.hh` (Theorem 3, `H^U_n | H^V_{n+c}`),
`.hn` (Theorem 5, `H^U_n | N^U_{n+c}`), and `.nh` (Theorem 4, `N^U_n | H^U_{n+c}`). -/
inductive SimRegime : Type
  | nn | hh | hn | nh
  deriving DecidableEq, Repr

namespace SimRegime

/-- Prefix-zero length `e` reserving optimal simulation of `cW`. -/
def e : SimRegime → ℕ
  | .nn | .hh => 6
  | .hn | .nh => 7

/-- Separation parameter `d` in `sparseFirst d mod3`. -/
def d (_ : SimRegime) : ℕ := 7

/-- Residue class modulo `3` of `n_k = sparseFirst d mod3 k`. -/
def mod3 : SimRegime → ℕ
  | .nn | .hh => 2
  | .hn | .nh => 1

/-- Whether both objects in the pair depend on the same machine `U`. -/
def sameMachine : SimRegime → Bool
  | .nn | .hh => false
  | .hn | .nh => true

/-- Whether the conditioning object (`n + c`) is `H` (`true`) or `N` (`false`). -/
def condIsH : SimRegime → Bool
  | .hh | .nh => true
  | .nn | .hn => false

/-- Whether the target object (`n`) is `H` (`true`) or `N` (`false`). -/
def targetIsH : SimRegime → Bool
  | .hh | .hn => true
  | .nn | .nh => false

/-- Whether the board transposes target `N^U_n` to `x` and condition `H^U_n` to `y`
(occurring only in `.nh` at `c = 0`). -/
def isTransp (reg : SimRegime) (c : ℕ) : Bool :=
  match reg with
  | .nh => decide (c = 0)
  | _ => false

/-- Whether Bob uses diagonal `(1, 1)` moves instead of vertical `(0, 1)` moves. -/
def useDiag (reg : SimRegime) (c : ℕ) : Bool :=
  match reg with
  | .hn => true
  | .nh => decide (c = 0)
  | _ => false

/-- Whether the board `x`-coordinate tracks an `H`-object. -/
def xIsH (reg : SimRegime) (c : ℕ) : Bool :=
  match reg with
  | .hh => true
  | .nh => decide (0 < c)
  | _ => false

/-- Whether the board `y`-coordinate tracks an `H`-object. -/
def yIsH (reg : SimRegime) (c : ℕ) : Bool :=
  match reg with
  | .hh | .hn => true
  | .nh => decide (c = 0)
  | .nn => false

/-- Target complexity lower bound `s(n)` for regime `reg`. -/
def sOf (reg : SimRegime) (n : ℕ) : ℕ :=
  match reg with
  | .nn | .hh => (n - 5) / 3
  | .hn | .nh => (n - 7) / 3

/-- Staircase step length `f(c)` for regime `reg`. -/
def fOf (reg : SimRegime) (c : ℕ) : ℕ :=
  match reg with
  | .nn | .hh => 2 ^ c
  | .hn => 2 ^ (c + 1)
  | .nh => if c = 0 then 2 else 2 ^ c

/-- First coordinate `n_k` of game `k`. -/
def nAt (reg : SimRegime) (k : ℕ) : ℕ :=
  sparseFirst reg.d reg.mod3 k

/-- Offset `c_k` of game `k` (`sparseOffset k + 1` in `.hn` where `c ≥ 1`). -/
def cAt (reg : SimRegime) (k : ℕ) : ℕ :=
  match reg with
  | .hn => sparseOffset k + 1
  | _ => sparseOffset k

theorem e_def (reg : SimRegime) :
    reg.e = match reg with | .nn | .hh => 6 | .hn | .nh => 7 := by rfl

theorem d_def (reg : SimRegime) : reg.d = 7 := by rfl

theorem mod3_def (reg : SimRegime) :
    reg.mod3 = match reg with | .nn | .hh => 2 | .hn | .nh => 1 := by rfl

theorem sameMachine_def (reg : SimRegime) :
    reg.sameMachine = match reg with | .nn | .hh => false | .hn | .nh => true := by rfl

theorem condIsH_def (reg : SimRegime) :
    reg.condIsH = match reg with | .hh | .nh => true | .nn | .hn => false := by rfl

theorem targetIsH_def (reg : SimRegime) :
    reg.targetIsH = match reg with | .hh | .hn => true | .nn | .nh => false := by rfl

theorem isTransp_def (reg : SimRegime) (c : ℕ) :
    reg.isTransp c = match reg with | .nh => decide (c = 0) | _ => false := by rfl

theorem useDiag_def (reg : SimRegime) (c : ℕ) :
    reg.useDiag c = match reg with | .hn => true | .nh => decide (c = 0) | _ => false := by rfl

theorem xIsH_def (reg : SimRegime) (c : ℕ) :
    reg.xIsH c = match reg with | .hh => true | .nh => decide (0 < c) | _ => false := by rfl

theorem yIsH_def (reg : SimRegime) (c : ℕ) :
    reg.yIsH c =
      match reg with | .hh | .hn => true | .nh => decide (c = 0) | .nn => false := by rfl

theorem sOf_def (reg : SimRegime) (n : ℕ) :
    reg.sOf n = match reg with | .nn | .hh => (n - 5) / 3 | .hn | .nh => (n - 7) / 3 := by rfl

theorem fOf_def (reg : SimRegime) (c : ℕ) :
    reg.fOf c =
      match reg with
      | .nn | .hh => 2 ^ c
      | .hn => 2 ^ (c + 1)
      | .nh => if c = 0 then 2 else 2 ^ c := by rfl

theorem nAt_def (reg : SimRegime) (k : ℕ) :
    reg.nAt k = sparseFirst reg.d reg.mod3 k := by rfl

theorem cAt_def (reg : SimRegime) (k : ℕ) :
    reg.cAt k = match reg with | .hn => sparseOffset k + 1 | _ => sparseOffset k := by rfl

end SimRegime

/-! ## Simulation Data Structures and Primcodable Instances -/

/-- Tuple encoding of `SimGameData` for primitive-recursive state manipulation. -/
abbrev SimGameDataTuple :=
  (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (List (List Bool) × List (List Bool)) × (ℕ × ℕ × ℕ × ℕ) ×
    (List (List Bool) × List (ℕ × ℕ)) × (Option (ℕ × ℕ) × ℕ × ℕ × ℕ)

/-- Per-game state for game `k` in the parallel simulation engine. -/
structure SimGameData where
  /-- Parameter `n_k`. -/
  n : ℕ
  /-- Offset `c_k`. -/
  c : ℕ
  /-- Complexity threshold `s_k`. -/
  s : ℕ
  /-- Current horizontal board coordinate. -/
  xPos : ℕ
  /-- Current vertical board coordinate. -/
  yPos : ℕ
  /-- Tracked simple words for the `x`-coordinate axis. -/
  xWords : List (List Bool)
  /-- Tracked simple words for the `y`-coordinate axis. -/
  yWords : List (List Bool)
  /-- Round-robin index into `cW` programs for the `x`-axis. -/
  xCWIdx : ℕ
  /-- Round-robin index into `cW` programs for the `y`-axis. -/
  yCWIdx : ℕ
  /-- Cursor into filtered earlier-game emissions for the `x`-axis. -/
  xEmitIdx : ℕ
  /-- Cursor into filtered earlier-game emissions for the `y`-axis. -/
  yEmitIdx : ℕ
  /-- Short `cT` programs already converted into red declarations. -/
  redProgs : List (List Bool)
  /-- Accumulated red cells for this game. -/
  redCells : List (ℕ × ℕ)
  /-- Current staircase anchor `(ax, ay)`, or `none` prior to first declaration. -/
  anchor : Option (ℕ × ℕ)
  /-- Active staircase index `j < Δ`. -/
  curJ : ℕ
  /-- Number of free programs consumed on the `x`-axis. -/
  usedX : ℕ
  /-- Number of free programs consumed on the `y`-axis. -/
  usedY : ℕ
  deriving DecidableEq

/-- Equivalence between `SimGameData` and `SimGameDataTuple`. -/
def simGameDataEquiv : SimGameData ≃ SimGameDataTuple where
  toFun g :=
    ((g.n, g.c, g.s), (g.xPos, g.yPos), (g.xWords, g.yWords),
      (g.xCWIdx, g.yCWIdx, g.xEmitIdx, g.yEmitIdx), (g.redProgs, g.redCells),
      (g.anchor, g.curJ, g.usedX, g.usedY))
  invFun t :=
    { n := t.1.1, c := t.1.2.1, s := t.1.2.2
      xPos := t.2.1.1, yPos := t.2.1.2
      xWords := t.2.2.1.1, yWords := t.2.2.1.2
      xCWIdx := t.2.2.2.1.1, yCWIdx := t.2.2.2.1.2.1
      xEmitIdx := t.2.2.2.1.2.2.1, yEmitIdx := t.2.2.2.1.2.2.2
      redProgs := t.2.2.2.2.1.1, redCells := t.2.2.2.2.1.2
      anchor := t.2.2.2.2.2.1, curJ := t.2.2.2.2.2.2.1
      usedX := t.2.2.2.2.2.2.2.1, usedY := t.2.2.2.2.2.2.2.2 }
  left_inv g := by cases g; rfl
  right_inv _ := rfl

instance : Primcodable SimGameData :=
  Primcodable.ofEquiv SimGameDataTuple simGameDataEquiv

@[simp]
theorem simGameDataEquiv_apply (g : SimGameData) :
    simGameDataEquiv g =
      ((g.n, g.c, g.s), (g.xPos, g.yPos), (g.xWords, g.yWords),
        (g.xCWIdx, g.yCWIdx, g.xEmitIdx, g.yEmitIdx), (g.redProgs, g.redCells),
        (g.anchor, g.curJ, g.usedX, g.usedY)) := by rfl

@[simp]
theorem simGameDataEquiv_symm_apply (t : SimGameDataTuple) :
    simGameDataEquiv.symm t =
      { n := t.1.1, c := t.1.2.1, s := t.1.2.2
        xPos := t.2.1.1, yPos := t.2.1.2
        xWords := t.2.2.1.1, yWords := t.2.2.1.2
        xCWIdx := t.2.2.2.1.1, yCWIdx := t.2.2.2.1.2.1
        xEmitIdx := t.2.2.2.1.2.2.1, yEmitIdx := t.2.2.2.1.2.2.2
        redProgs := t.2.2.2.2.1.1, redCells := t.2.2.2.2.1.2
        anchor := t.2.2.2.2.2.1, curJ := t.2.2.2.2.2.2.1
        usedX := t.2.2.2.2.2.2.2.1, usedY := t.2.2.2.2.2.2.2.2 } := by rfl

/-- Initial state of game `k` in regime `reg`. -/
def initSimGameData (reg : SimRegime) (k : ℕ) : SimGameData :=
  let n := reg.nAt k
  let c := reg.cAt k
  { n := n, c := c, s := reg.sOf n
    xPos := 0, yPos := 0
    xWords := [], yWords := []
    xCWIdx := 0, yCWIdx := 0, xEmitIdx := 0, yEmitIdx := 0
    redProgs := [], redCells := []
    anchor := none, curJ := 0, usedX := 0, usedY := 0 }

theorem initSimGameData_def (reg : SimRegime) (k : ℕ) :
    initSimGameData reg k =
      let n := reg.nAt k
      let c := reg.cAt k
      { n := n, c := c, s := reg.sOf n
        xPos := 0, yPos := 0
        xWords := [], yWords := []
        xCWIdx := 0, yCWIdx := 0, xEmitIdx := 0, yEmitIdx := 0
        redProgs := [], redCells := []
        anchor := none, curJ := 0, usedX := 0, usedY := 0 } := by rfl

/-- Tuple encoding of global simulation state `SimState`. -/
abbrev SimStateTuple :=
  ℕ × List SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool)

/-- Global simulation state combining step clock, active game array, and both output streams. -/
structure SimState where
  /-- Current simulation clock `t`. -/
  step : ℕ
  /-- Array of initialized game states `0 .. t - 1`. -/
  games : List SimGameData
  /-- Accumulated graph pairs `(p, w)` emitted for machine `U`. -/
  emitU : List (List Bool × List Bool)
  /-- Accumulated graph pairs `(p, w)` emitted for machine `V`. -/
  emitV : List (List Bool × List Bool)
  deriving DecidableEq

/-- Equivalence between `SimState` and `SimStateTuple`. -/
def simStateEquiv : SimState ≃ SimStateTuple where
  toFun st := (st.step, st.games, st.emitU, st.emitV)
  invFun t := { step := t.1, games := t.2.1, emitU := t.2.2.1, emitV := t.2.2.2 }
  left_inv st := by cases st; rfl
  right_inv _ := rfl

instance : Primcodable SimState :=
  Primcodable.ofEquiv SimStateTuple simStateEquiv

@[simp]
theorem simStateEquiv_apply (st : SimState) :
    simStateEquiv st = (st.step, st.games, st.emitU, st.emitV) := by rfl

@[simp]
theorem simStateEquiv_symm_apply (t : SimStateTuple) :
    simStateEquiv.symm t =
      { step := t.1, games := t.2.1, emitU := t.2.2.1, emitV := t.2.2.2 } := by rfl

/-- Initial global state at clock `0`. -/
def initSimState : SimState where
  step := 0
  games := []
  emitU := []
  emitV := []

theorem initSimState_def :
    initSimState = { step := 0, games := [], emitU := [], emitV := [] } := by rfl

/-! ## Atomic Step Helpers and Simulation Step -/

/-- Stateless 1-step interruptible staircase controller for Bob: returns `some true` to move
vertically/diagonally toward `yTarget`, `some false` to step right onto a white staircase cell, or
`none` when currently resting on a white cell of the chosen staircase (or before the first
declaration). -/
def oneStepBobMove (reds : List (ℕ × ℕ)) (anchor : Option (ℕ × ℕ))
    (f curJ x y : ℕ) : Option Bool :=
  match anchor with
  | none => none
  | some (ax, ay) =>
    let yTarget := ay + (x - ax) / f + curJ
    if y < yTarget then some true
    else if yTarget < y then some false
    else if (x, y) ∈ reds then some false
    else none

theorem oneStepBobMove_def (reds : List (ℕ × ℕ)) (anchor : Option (ℕ × ℕ))
    (f curJ x y : ℕ) :
    oneStepBobMove reds anchor f curJ x y =
      match anchor with
      | none => none
      | some (ax, ay) =>
        let yTarget := ay + (x - ax) / f + curJ
        if y < yTarget then some true
        else if yTarget < y then some false
        else if (x, y) ∈ reds then some false
        else none := by rfl

/-- Choose the first binary word of length `len` absent from `used`. -/
def freshWord (len : ℕ) (used : List (List Bool)) : List Bool :=
  ((wordsOfLength len).find? fun w ↦ !decide (w ∈ used)).getD (natAsString len)

theorem freshWord_def (len : ℕ) (used : List (List Bool)) :
    freshWord len used =
      ((wordsOfLength len).find? fun w ↦ !decide (w ∈ used)).getD (natAsString len) := by rfl

/-- Canonical list of encoded conditioning inputs `(Y, n + c)` at level `n + c`. -/
def redInputs (reg : SimRegime) (n c : ℕ) : List (List Bool) :=
  if reg.condIsH then
    (wordsOfLength (n + c)).map fun w ↦ encodeObj w (n + c)
  else
    (List.range (2 ^ (n + c))).map fun i ↦ encodeObj i (n + c)

theorem redInputs_def (reg : SimRegime) (n c : ℕ) :
    redInputs reg n c =
      if reg.condIsH then
        (wordsOfLength (n + c)).map fun w ↦ encodeObj w (n + c)
      else
        (List.range (2 ^ (n + c))).map fun i ↦ encodeObj i (n + c) := by rfl

/-- Decode an output string `out` from `cT` on conditioning index `condIdx` into a board cell
`(x, y)`, respecting transposition in `.nh` at `c = 0`. -/
def redCellOf (reg : SimRegime) (n c condIdx : ℕ) (out : List Bool) : Option (ℕ × ℕ) :=
  let targetIdx? : Option ℕ :=
    if reg.targetIsH then
      match decodeObj (List Bool) out with
      | none => none
      | some (w, m) =>
        if decide (m = n) && decide (w ∈ wordsOfLength n) then
          some ((wordsOfLength n).idxOf w)
        else none
    else
      match decodeObj ℕ out with
      | none => none
      | some (v, m) => if decide (m = n) then some v else none
  targetIdx?.map fun targetIdx ↦
    if reg.isTransp c then (targetIdx, condIdx) else (condIdx, targetIdx)

theorem redCellOf_def (reg : SimRegime) (n c condIdx : ℕ) (out : List Bool) :
    redCellOf reg n c condIdx out =
      let targetIdx? : Option ℕ :=
        if reg.targetIsH then
          match decodeObj (List Bool) out with
          | none => none
          | some (w, m) =>
            if decide (m = n) && decide (w ∈ wordsOfLength n) then
              some ((wordsOfLength n).idxOf w)
            else none
        else
          match decodeObj ℕ out with
          | none => none
          | some (v, m) => if decide (m = n) then some v else none
      targetIdx?.map fun targetIdx ↦
        if reg.isTransp c then (targetIdx, condIdx) else (condIdx, targetIdx) := by rfl

/-- Collect all board red cells defined by program `q` halting on `redInputs reg n c` within
step budget `t`. -/
def collectReds (reg : SimRegime) (cT : Nat.Partrec.Code)
    (n c t : ℕ) (q : List Bool) : List (ℕ × ℕ) :=
  let inps := redInputs reg n c
  (List.range inps.length).filterMap fun idx ↦
    let inp := inps.getD idx []
    (evalPlainStep cT q inp t).bind fun out ↦ redCellOf reg n c idx out

theorem collectReds_def (reg : SimRegime) (cT : Nat.Partrec.Code)
    (n c t : ℕ) (q : List Bool) :
    collectReds reg cT n c t q =
      let inps := redInputs reg n c
      (List.range inps.length).filterMap fun idx ↦
        let inp := inps.getD idx []
        (evalPlainStep cT q inp t).bind fun out ↦ redCellOf reg n c idx out := by rfl

/-- Insert a newly discovered `< n`-simple word `w` into the `y`-axis tracking state. -/
def addYWord (reg : SimRegime) (g : SimGameData) (w : List Bool) : SimGameData :=
  if reg.isTransp g.c then
    if w ∈ g.xWords then g
    else
      let yw := if w.length = g.n ∧ w ∉ g.yWords then w :: g.yWords else g.yWords
      { g with xPos := g.xPos + 1, xWords := w :: g.xWords, yWords := yw }
  else if reg.yIsH g.c then
    if w.length = g.n ∧ w ∉ g.yWords then { g with yWords := w :: g.yWords } else g
  else
    if w ∉ g.yWords then { g with yPos := g.yPos + 1, yWords := w :: g.yWords } else g

theorem addYWord_def (reg : SimRegime) (g : SimGameData) (w : List Bool) :
    addYWord reg g w =
      if reg.isTransp g.c then
        if w ∈ g.xWords then g
        else
          let yw := if w.length = g.n ∧ w ∉ g.yWords then w :: g.yWords else g.yWords
          { g with xPos := g.xPos + 1, xWords := w :: g.xWords, yWords := yw }
      else if reg.yIsH g.c then
        if w.length = g.n ∧ w ∉ g.yWords then { g with yWords := w :: g.yWords } else g
      else
        if w ∉ g.yWords then { g with yPos := g.yPos + 1, yWords := w :: g.yWords } else g := by
  rfl

/-- Insert a newly discovered `< (n + c)`-simple word `w` into the `x`-axis tracking state. -/
def addXWord (reg : SimRegime) (g : SimGameData) (w : List Bool) : SimGameData :=
  if reg.xIsH g.c then
    if w.length = g.n + g.c ∧ w ∉ g.xWords then { g with xWords := w :: g.xWords } else g
  else
    if w ∉ g.xWords then { g with xPos := g.xPos + 1, xWords := w :: g.xWords } else g

theorem addXWord_def (reg : SimRegime) (g : SimGameData) (w : List Bool) :
    addXWord reg g w =
      if reg.xIsH g.c then
        if w.length = g.n + g.c ∧ w ∉ g.xWords then { g with xWords := w :: g.xWords } else g
      else
        if w ∉ g.xWords then { g with xPos := g.xPos + 1, xWords := w :: g.xWords } else g := by
  rfl

/-- Execute one Bob move (`true` = vertical/diagonal, `false` = horizontal right) together with
the corresponding graph emissions. -/
def stepBobMove (reg : SimRegime) (g : SimGameData) (b : Bool) :
    SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool) :=
  let transp := reg.isTransp g.c
  if b then
    let pYIdx := if transp then g.usedX + g.usedY else g.usedY
    let pY := (freeProgs reg.e (g.n - 1)).getD pYIdx []
    let yCurr := (wordsOfLength g.n).getD g.yPos []
    if reg.yIsH g.c then
      if reg.useDiag g.c then
        if !transp && decide (yCurr ∈ g.xWords) then
          let pX := (freeProgs reg.e (g.n + g.c - 1)).getD g.usedX []
          let xFresh := freshWord (g.n + g.c + 1) g.xWords
          ({ g with
              xPos := g.xPos + 1, yPos := g.yPos + 1
              xWords := xFresh :: g.xWords, yWords := yCurr :: g.yWords
              usedX := g.usedX + 1, usedY := g.usedY + 1 },
            [(pY, yCurr), (pX, xFresh)], [])
        else
          let xw := if decide (yCurr ∈ g.xWords) then g.xWords else yCurr :: g.xWords
          ({ g with
              xPos := g.xPos + 1, yPos := g.yPos + 1
              xWords := xw, yWords := yCurr :: g.yWords
              usedY := g.usedY + 1 },
            [(pY, yCurr)], [])
      else
        ({ g with
            yPos := g.yPos + 1, yWords := yCurr :: g.yWords, usedY := g.usedY + 1 },
          [(pY, yCurr)], [])
    else
      let yFresh := freshWord (g.n + g.c + 1) g.yWords
      ({ g with
          yPos := g.yPos + 1, yWords := yFresh :: g.yWords, usedY := g.usedY + 1 },
        [(pY, yFresh)], [])
  else
    let pXIdx := if transp then g.usedX + g.usedY else g.usedX
    let pX := (freeProgs reg.e (g.n + g.c - 1)).getD pXIdx []
    let wX :=
      if reg.xIsH g.c then (wordsOfLength (g.n + g.c)).getD g.xPos []
      else freshWord (g.n + g.c + 1) g.xWords
    let g' := { g with xPos := g.xPos + 1, xWords := wX :: g.xWords, usedX := g.usedX + 1 }
    if reg.sameMachine then (g', [(pX, wX)], []) else (g', [], [(pX, wX)])

theorem stepBobMove_def (reg : SimRegime) (g : SimGameData) (b : Bool) :
    stepBobMove reg g b =
      let transp := reg.isTransp g.c
      if b then
        let pYIdx := if transp then g.usedX + g.usedY else g.usedY
        let pY := (freeProgs reg.e (g.n - 1)).getD pYIdx []
        let yCurr := (wordsOfLength g.n).getD g.yPos []
        if reg.yIsH g.c then
          if reg.useDiag g.c then
            if !transp && decide (yCurr ∈ g.xWords) then
              let pX := (freeProgs reg.e (g.n + g.c - 1)).getD g.usedX []
              let xFresh := freshWord (g.n + g.c + 1) g.xWords
              ({ g with
                  xPos := g.xPos + 1, yPos := g.yPos + 1
                  xWords := xFresh :: g.xWords, yWords := yCurr :: g.yWords
                  usedX := g.usedX + 1, usedY := g.usedY + 1 },
                [(pY, yCurr), (pX, xFresh)], [])
            else
              let xw := if decide (yCurr ∈ g.xWords) then g.xWords else yCurr :: g.xWords
              ({ g with
                  xPos := g.xPos + 1, yPos := g.yPos + 1
                  xWords := xw, yWords := yCurr :: g.yWords
                  usedY := g.usedY + 1 },
                [(pY, yCurr)], [])
          else
            ({ g with
                yPos := g.yPos + 1, yWords := yCurr :: g.yWords, usedY := g.usedY + 1 },
              [(pY, yCurr)], [])
        else
          let yFresh := freshWord (g.n + g.c + 1) g.yWords
          ({ g with
              yPos := g.yPos + 1, yWords := yFresh :: g.yWords, usedY := g.usedY + 1 },
            [(pY, yFresh)], [])
      else
        let pXIdx := if transp then g.usedX + g.usedY else g.usedX
        let pX := (freeProgs reg.e (g.n + g.c - 1)).getD pXIdx []
        let wX :=
          if reg.xIsH g.c then (wordsOfLength (g.n + g.c)).getD g.xPos []
          else freshWord (g.n + g.c + 1) g.xWords
        let g' := { g with xPos := g.xPos + 1, xWords := wX :: g.xWords, usedX := g.usedX + 1 }
        if reg.sameMachine then (g', [(pX, wX)], []) else (g', [], [(pX, wX)]) := by rfl

/-- Alice scanner substep `sub = 0`: advance `yCWIdx` and test one short `cW` program on `U`. -/
def stepCScannerYCW (reg : SimRegime) (cW : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) : SimGameData :=
  let progs := progsLengthLt (g.n - reg.e)
  if progs.length = 0 then g
  else
    let q := progs.getD (g.yCWIdx % progs.length) []
    let g1 := { g with yCWIdx := g.yCWIdx + 1 }
    match evalPlainStep cW q [] t with
    | none => g1
    | some w => addYWord reg g1 w

theorem stepCScannerYCW_def (reg : SimRegime) (cW : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) :
    stepCScannerYCW reg cW t g =
      let progs := progsLengthLt (g.n - reg.e)
      if progs.length = 0 then g
      else
        let q := progs.getD (g.yCWIdx % progs.length) []
        let g1 := { g with yCWIdx := g.yCWIdx + 1 }
        match evalPlainStep cW q [] t with
        | none => g1
        | some w => addYWord reg g1 w := by rfl

/-- Alice scanner substep `sub = 1`: advance `xCWIdx` and test one short `cW` program for `x`. -/
def stepCScannerXCW (reg : SimRegime) (cW : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) : SimGameData :=
  if reg.isTransp g.c then g
  else
    let progs := progsLengthLt (g.n + g.c - reg.e)
    if progs.length = 0 then g
    else
      let q := progs.getD (g.xCWIdx % progs.length) []
      let g1 := { g with xCWIdx := g.xCWIdx + 1 }
      match evalPlainStep cW q [] t with
      | none => g1
      | some w => addXWord reg g1 w

theorem stepCScannerXCW_def (reg : SimRegime) (cW : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) :
    stepCScannerXCW reg cW t g =
      if reg.isTransp g.c then g
      else
        let progs := progsLengthLt (g.n + g.c - reg.e)
        if progs.length = 0 then g
        else
          let q := progs.getD (g.xCWIdx % progs.length) []
          let g1 := { g with xCWIdx := g.xCWIdx + 1 }
          match evalPlainStep cW q [] t with
          | none => g1
          | some w => addXWord reg g1 w := by rfl

/-- Alice scanner substep `sub = 2`: advance `yEmitIdx` through filtered `emitU` pairs. -/
def stepCScannerYEmit (reg : SimRegime) (g : SimGameData)
    (emitU : List (List Bool × List Bool)) : SimGameData :=
  let rel := emitU.filter (fun px ↦ decide (px.1.length < g.n - 7))
  if g.yEmitIdx < rel.length then
    let w := (rel.getD g.yEmitIdx ([], [])).2
    addYWord reg { g with yEmitIdx := g.yEmitIdx + 1 } w
  else g

theorem stepCScannerYEmit_def (reg : SimRegime) (g : SimGameData)
    (emitU : List (List Bool × List Bool)) :
    stepCScannerYEmit reg g emitU =
      let rel := emitU.filter (fun px ↦ decide (px.1.length < g.n - 7))
      if g.yEmitIdx < rel.length then
        let w := (rel.getD g.yEmitIdx ([], [])).2
        addYWord reg { g with yEmitIdx := g.yEmitIdx + 1 } w
      else g := by rfl

/-- Alice scanner substep `sub = 3`: advance `xEmitIdx` through filtered `emitU`/`emitV` pairs. -/
def stepCScannerXEmit (reg : SimRegime) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) : SimGameData :=
  if reg.isTransp g.c then g
  else
    let srcEmit := if reg.sameMachine then emitU else emitV
    let rel := srcEmit.filter (fun px ↦ decide (px.1.length < g.n - 7))
    if g.xEmitIdx < rel.length then
      let w := (rel.getD g.xEmitIdx ([], [])).2
      addXWord reg { g with xEmitIdx := g.xEmitIdx + 1 } w
    else g

theorem stepCScannerXEmit_def (reg : SimRegime) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) :
    stepCScannerXEmit reg g emitU emitV =
      if reg.isTransp g.c then g
      else
        let srcEmit := if reg.sameMachine then emitU else emitV
        let rel := srcEmit.filter (fun px ↦ decide (px.1.length < g.n - 7))
        if g.xEmitIdx < rel.length then
          let w := (rel.getD g.xEmitIdx ([], [])).2
          addXWord reg { g with xEmitIdx := g.xEmitIdx + 1 } w
        else g := by rfl

/-- Alice scanner substep `sub = 4`: detect a new halting short `cT` program and update Bob's
active staircase anchor and optimal index `curJ`. -/
def stepCScannerRed (reg : SimRegime) (cT : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) : SimGameData :=
  let cands := progsLengthLt g.s
  let inps := redInputs reg g.n g.c
  let readyQ := cands.find? fun q ↦
    !decide (q ∈ g.redProgs) && inps.all fun inp ↦ (evalPlainStep cT q inp t).isSome
  match readyQ with
  | none => g
  | some q =>
    let newReds := collectReds reg cT g.n g.c t q
    let reds' := dedupCells (newReds ++ g.redCells)
    let f := reg.fOf g.c
    let Δ := Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / f) + 1
    let j' := bestStaircase reds' g.xPos g.yPos f Δ
    { g with
      redProgs := q :: g.redProgs
      redCells := reds'
      anchor := some (g.xPos, g.yPos)
      curJ := j' }

theorem stepCScannerRed_def (reg : SimRegime) (cT : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) :
    stepCScannerRed reg cT t g =
      let cands := progsLengthLt g.s
      let inps := redInputs reg g.n g.c
      let readyQ := cands.find? fun q ↦
        !decide (q ∈ g.redProgs) && inps.all fun inp ↦ (evalPlainStep cT q inp t).isSome
      match readyQ with
      | none => g
      | some q =>
        let newReds := collectReds reg cT g.n g.c t q
        let reds' := dedupCells (newReds ++ g.redCells)
        let f := reg.fOf g.c
        let Δ := Nat.sqrt ((2 ^ (g.n + g.c)) * (2 ^ g.s) / f) + 1
        let j' := bestStaircase reds' g.xPos g.yPos f Δ
        { g with
          redProgs := q :: g.redProgs
          redCells := reds'
          anchor := some (g.xPos, g.yPos)
          curJ := j' } := by rfl

/-- Run one Alice scanner substep (`sub = t.unpair.2 % 5`) when Bob is idle on a white cell. -/
def stepCScanner (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) : SimGameData :=
  let sub := t.unpair.2 % 5
  if sub = 0 then stepCScannerYCW reg cW t g
  else if sub = 1 then stepCScannerXCW reg cW t g
  else if sub = 2 then stepCScannerYEmit reg g emitU
  else if sub = 3 then stepCScannerXEmit reg g emitU emitV
  else stepCScannerRed reg cT t g

theorem stepCScanner_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) :
    stepCScanner reg cW cT t g emitU emitV =
      let sub := t.unpair.2 % 5
      if sub = 0 then stepCScannerYCW reg cW t g
      else if sub = 1 then stepCScannerXCW reg cW t g
      else if sub = 2 then stepCScannerYEmit reg g emitU
      else if sub = 3 then stepCScannerXEmit reg g emitU emitV
      else stepCScannerRed reg cT t g := by rfl

/-- One prioritized atomic step for game `g` at global clock `t`:
Case A (`H` catch-up on `x`), else Case B (`H` catch-up on `y`), else Case C0 (`oneStepBobMove`),
else Case C1 (`stepCScanner`). -/
def stepGameAtom (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) :
    SimGameData × List (List Bool × List Bool) × List (List Bool × List Bool) :=
  let xCurr := (wordsOfLength (g.n + g.c)).getD g.xPos []
  let yCurr := (wordsOfLength g.n).getD g.yPos []
  if reg.xIsH g.c && decide (xCurr ∈ g.xWords) then
    ({ g with xPos := g.xPos + 1 }, [], [])
  else if reg.yIsH g.c && decide (yCurr ∈ g.yWords) then
    ({ g with yPos := g.yPos + 1 }, [], [])
  else
    match oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos with
    | some b => stepBobMove reg g b
    | none => (stepCScanner reg cW cT t g emitU emitV, [], [])

theorem stepGameAtom_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) :
    stepGameAtom reg cW cT t g emitU emitV =
      let xCurr := (wordsOfLength (g.n + g.c)).getD g.xPos []
      let yCurr := (wordsOfLength g.n).getD g.yPos []
      if reg.xIsH g.c && decide (xCurr ∈ g.xWords) then
        ({ g with xPos := g.xPos + 1 }, [], [])
      else if reg.yIsH g.c && decide (yCurr ∈ g.yWords) then
        ({ g with yPos := g.yPos + 1 }, [], [])
      else
        match oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos with
        | some b => stepBobMove reg g b
        | none => (stepCScanner reg cW cT t g emitU emitV, [], []) := by rfl

/-- Advance global simulation state `st` by one step. -/
def stepSim (reg : SimRegime) (cW cT : Nat.Partrec.Code) (st : SimState) : SimState :=
  let t := st.step
  let k := t.unpair.1
  let games1 := st.games ++ [initSimGameData reg st.games.length]
  let g := games1.getD k (initSimGameData reg k)
  let res := stepGameAtom reg cW cT t g st.emitU st.emitV
  let games2 := games1.take k ++ res.1 :: games1.drop (k + 1)
  { step := t + 1
    games := games2
    emitU := st.emitU ++ res.2.1
    emitV := st.emitV ++ res.2.2 }

theorem stepSim_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (st : SimState) :
    stepSim reg cW cT st =
      let t := st.step
      let k := t.unpair.1
      let games1 := st.games ++ [initSimGameData reg st.games.length]
      let g := games1.getD k (initSimGameData reg k)
      let res := stepGameAtom reg cW cT t g st.emitU st.emitV
      let games2 := games1.take k ++ res.1 :: games1.drop (k + 1)
      { step := t + 1
        games := games2
        emitU := st.emitU ++ res.2.1
        emitV := st.emitV ++ res.2.2 } := by rfl

/-- Execute `t` steps of the parallel game simulation engine. -/
def runSim (reg : SimRegime) (cW cT : Nat.Partrec.Code) : ℕ → SimState
  | 0 => initSimState
  | t + 1 => stepSim reg cW cT (runSim reg cW cT t)

@[simp, grind =]
theorem runSim_zero (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    runSim reg cW cT 0 = initSimState := by rfl

@[simp, grind =]
theorem runSim_succ (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    runSim reg cW cT (t + 1) = stepSim reg cW cT (runSim reg cW cT t) := by rfl

/-- Prefix-monotone program enumerator emitted for machine `U` at stage `t`. -/
def simEmitU (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    List (List Bool × List Bool) :=
  (runSim reg cW cT t).emitU

theorem simEmitU_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simEmitU reg cW cT t = (runSim reg cW cT t).emitU := by rfl

/-- Prefix-monotone program enumerator emitted for machine `V` at stage `t`. -/
def simEmitV (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    List (List Bool × List Bool) :=
  (runSim reg cW cT t).emitV

theorem simEmitV_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simEmitV reg cW cT t = (runSim reg cW cT t).emitV := by rfl

/-! ## Basic Structural Properties -/

/-- The canonical word list `wordsOfLength n` has length `2 ^ n`. -/
theorem length_wordsOfLength (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  rw [← List.toFinset_card_of_nodup (nodup_wordsOfLength n), toFinset_wordsOfLength,
    card_stringsOfLength]

theorem runSim_step (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    (runSim reg cW cT t).step = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSim_succ, stepSim_def, ih]

theorem length_games_runSim (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    (runSim reg cW cT t).games.length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runSim_succ, stepSim_def, runSim_step]
    dsimp only
    have hlen1 : ((runSim reg cW cT t).games ++
        [initSimGameData reg (runSim reg cW cT t).games.length]).length = t + 1 := by
      simp [ih]
    have hk : t.unpair.1 < t + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le t)
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop, hlen1]
    omega

theorem simEmitU_prefix (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simEmitU reg cW cT t <+: simEmitU reg cW cT (t + 1) := by
  rw [simEmitU_def, simEmitU_def, runSim_succ, stepSim_def]
  exact ⟨_, rfl⟩

theorem simEmitV_prefix (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    simEmitV reg cW cT t <+: simEmitV reg cW cT (t + 1) := by
  rw [simEmitV_def, simEmitV_def, runSim_succ, stepSim_def]
  exact ⟨_, rfl⟩

theorem length_redInputs (reg : SimRegime) (n c : ℕ) :
    (redInputs reg n c).length = 2 ^ (n + c) := by
  rw [redInputs_def]
  cases reg.condIsH <;> simp [length_wordsOfLength]

end Papers.arxiv_2307_04530
