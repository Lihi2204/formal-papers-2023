module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rabiul Islam Khan, Shadman Shahriar,
   Shaikh Farhan Rafid, "A Linear Time Quantum Algorithm for Pairwise Sequence Alignment",
   arXiv:2307.04479, https://arxiv.org/abs/2307.04479. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Pairwise Sequence Alignment in the Edit Graph

This module defines the discrete mathematical carriers from Sections 2 and 3 of
Khan, Shahriar, and Rafid, *A Linear Time Quantum Algorithm for Pairwise Sequence Alignment*
(`arXiv:2307.04479`):

* DNA nucleotide alphabet (`Nucleotide`, Section 3.5, Table 2) and its two-qubit binary encoding
  `nucleotideEquiv : Nucleotide ≃ (Fin 2 → Bool)`.
* The `(m + 1) × (n + 1)` 2D edit-graph vertex grid (`EditGridNode`, Section 2.1, Figure 1).
* Valid edit-graph transitions (`GridMove`: horizontal, vertical, diagonal; Section 2.2, Figure 2)
  and their two-qubit encoding (`qubitTransitionEquiv : (Fin 2 → Bool) ≃ Option GridMove`,
  Section 3.2, Table 1), including the no-transition state `|00⟩`.
* Valid edit-graph paths from `(0, 0)` to `(m, n)` (`EditPath`, Section 2.2), their step-profit
  and total path-profit functionals (`stepProfit`, `pathProfit`, Section 3.1, Figure 4), and their
  direct correspondence with `Cslib.Algorithms.Lean.EditDistance.EditScript`.
* The Delannoy numbers (`delannoy m n`), which count the exact number of valid edit-graph paths
  from `(0, 0)` to `(m, n)`.

## Source correspondence (`arXiv:2307.04479`, `main.tex`)

* Section 2.1 (`main.tex:85-118`, Figure 1): `EditGridNode`, `card_editGridNode`, `exampleSeq1`,
  `exampleSeq2`.
* Section 2.2 (`main.tex:119-183`, Figures 2–3): `GridMove`, `EditPath`, `toEditScript`,
  `ofEditScript`.
* Section 3.1 (`main.tex:186-220`, Figure 4): `stepProfit`, `movesProfit`, `pathProfit`.
* Section 3.2 (`main.tex:221-241`, Table 1): `qubitTransitionEquiv`, `qubitStepProfit`.
* Section 3.5 (`main.tex:260-280`, Table 2): `Nucleotide`, `nucleotideEquiv`.
-/

public section

namespace Papers.arxiv_2307_04479

open Cslib.Algorithms.Lean.EditDistance

/-! ### DNA nucleotide alphabet and two-qubit encoding (Section 3.5, Table 2) -/

/-- The four DNA nucleotide bases (`main.tex:261`, Table 2). -/
inductive Nucleotide : Type where
  /-- Adenine (`A`), encoded as `|00⟩`. -/
  | A
  /-- Cytosine (`C`), encoded as `|01⟩`. -/
  | C
  /-- Guanine (`G`), encoded as `|10⟩`. -/
  | G
  /-- Thymine (`T`), encoded as `|11⟩`. -/
  | T
  deriving DecidableEq, Repr

/-- Explicit enumeration of `Nucleotide` establishing finiteness with cardinality `4`. -/
instance instFintypeNucleotide : Fintype Nucleotide where
  elems := {.A, .C, .G, .T}
  complete x := by cases x <;> simp

@[simp] theorem card_nucleotide : Fintype.card Nucleotide = 4 := by rfl

/-- Construct a 2-bit word `Fin 2 → Bool` from its first and second bits. -/
@[expose] def twoBits (b₀ b₁ : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁

@[simp] theorem twoBits_zero (b₀ b₁ : Bool) : twoBits b₀ b₁ 0 = b₀ := rfl

@[simp] theorem twoBits_one (b₀ b₁ : Bool) : twoBits b₀ b₁ 1 = b₁ := rfl

theorem twoBits_eta (w : Fin 2 → Bool) : twoBits (w 0) (w 1) = w := by
  funext i
  fin_cases i <;> rfl

/-- Two-qubit encoding of nucleotide bases (Section 3.5, Table 2, `main.tex:263-280`):
`A ↔ |00⟩`, `C ↔ |01⟩`, `G ↔ |10⟩`, `T ↔ |11⟩`. -/
def nucleotideEquiv : Nucleotide ≃ (Fin 2 → Bool) where
  toFun
    | .A => twoBits false false
    | .C => twoBits false true
    | .G => twoBits true false
    | .T => twoBits true true
  invFun w :=
    match w 0, w 1 with
    | false, false => .A
    | false, true => .C
    | true, false => .G
    | true, true => .T
  left_inv x := by cases x <;> rfl
  right_inv w := by
    rw [← twoBits_eta w]
    cases w 0 <;> cases w 1 <;> rfl

@[simp] theorem nucleotideEquiv_A : nucleotideEquiv .A = twoBits false false := by rfl
@[simp] theorem nucleotideEquiv_C : nucleotideEquiv .C = twoBits false true := by rfl
@[simp] theorem nucleotideEquiv_G : nucleotideEquiv .G = twoBits true false := by rfl
@[simp] theorem nucleotideEquiv_T : nucleotideEquiv .T = twoBits true true := by rfl

/-- The first worked-example DNA sequence `A T G G T C A G C` of length 9
(Section 2.1, `main.tex:89`). -/
@[expose] def exampleSeq1 : List Nucleotide :=
  [.A, .T, .G, .G, .T, .C, .A, .G, .C]

/-- The second worked-example DNA sequence `A C G G T C` of length 6
(Section 2.1, `main.tex:90`). -/
@[expose] def exampleSeq2 : List Nucleotide :=
  [.A, .C, .G, .G, .T, .C]

@[simp] theorem exampleSeq1_length : exampleSeq1.length = 9 := rfl

@[simp] theorem exampleSeq2_length : exampleSeq2.length = 6 := rfl

theorem exampleSeq1_eq_list :
    exampleSeq1 = [.A, .T, .G, .G, .T, .C, .A, .G, .C] := rfl

theorem exampleSeq2_eq_list :
    exampleSeq2 = [.A, .C, .G, .G, .T, .C] := rfl

/-! ### 2D Edit Graph and Transitions (Sections 2.1, 2.2, 3.2) -/

/-- A node `(i, j)` in the `(m + 1) × (n + 1)` 2D edit graph for two sequences of lengths `m`
and `n` (Section 2.1, `main.tex:92`, Figure 1). -/
abbrev EditGridNode (m n : ℕ) : Type := Fin (m + 1) × Fin (n + 1)

/-- The edit graph for sequences of lengths `m` and `n` has `(m + 1) * (n + 1)` nodes
(Section 2.1, `main.tex:92`). -/
theorem card_editGridNode (m n : ℕ) :
    Fintype.card (EditGridNode m n) = (m + 1) * (n + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- The three non-trivial transitions from a node in the edit graph
(Section 2.2, `main.tex:122`, Figure 2). -/
inductive GridMove : Type where
  /-- Horizontal transition `(i, j) ↦ (i + 1, j)` (consumes one horizontal character). -/
  | horz
  /-- Vertical transition `(i, j) ↦ (i, j + 1)` (consumes one vertical character). -/
  | vert
  /-- Diagonal transition `(i, j) ↦ (i + 1, j + 1)` (aligns one horizontal and one vertical
  character). -/
  | diag
  deriving DecidableEq, Repr

/-- Explicit enumeration of `GridMove`. -/
instance instFintypeGridMove : Fintype GridMove where
  elems := {.horz, .vert, .diag}
  complete x := by cases x <;> simp

@[simp] theorem card_gridMove : Fintype.card GridMove = 3 := by rfl

/-- Two-qubit encoding of transitions (Section 3.2, Table 1, `main.tex:228-240`):
`|00⟩` = no transition (`none`), `|01⟩` = vertical, `|10⟩` = horizontal, `|11⟩` = diagonal.
The first qubit encodes horizontal displacement and the second encodes vertical displacement. -/
def qubitTransitionEquiv : (Fin 2 → Bool) ≃ Option GridMove where
  toFun w :=
    match w 0, w 1 with
    | false, false => none
    | false, true => some .vert
    | true, false => some .horz
    | true, true => some .diag
  invFun
    | none => twoBits false false
    | some .vert => twoBits false true
    | some .horz => twoBits true false
    | some .diag => twoBits true true
  left_inv w := by
    rw [← twoBits_eta w]
    cases w 0 <;> cases w 1 <;> rfl
  right_inv m := by
    cases m with
    | none => rfl
    | some g => cases g <;> rfl

@[simp] theorem qubitTransitionEquiv_zero_zero :
    qubitTransitionEquiv (twoBits false false) = none := by rfl

@[simp] theorem qubitTransitionEquiv_zero_one :
    qubitTransitionEquiv (twoBits false true) = some .vert := by rfl

@[simp] theorem qubitTransitionEquiv_one_zero :
    qubitTransitionEquiv (twoBits true false) = some .horz := by rfl

@[simp] theorem qubitTransitionEquiv_one_one :
    qubitTransitionEquiv (twoBits true true) = some .diag := by rfl

/-- Horizontal displacement contributed by a single move (`1` for `horz` and `diag`, `0` for
`vert`). -/
@[expose] def GridMove.dx : GridMove → ℕ
  | .horz => 1
  | .vert => 0
  | .diag => 1

/-- Vertical displacement contributed by a single move (`1` for `vert` and `diag`, `0` for
`horz`). -/
@[expose] def GridMove.dy : GridMove → ℕ
  | .horz => 0
  | .vert => 1
  | .diag => 1

@[simp] theorem GridMove.dx_horz : GridMove.horz.dx = 1 := rfl
@[simp] theorem GridMove.dx_vert : GridMove.vert.dx = 0 := rfl
@[simp] theorem GridMove.dx_diag : GridMove.diag.dx = 1 := rfl
@[simp] theorem GridMove.dy_horz : GridMove.horz.dy = 0 := rfl
@[simp] theorem GridMove.dy_vert : GridMove.vert.dy = 1 := rfl
@[simp] theorem GridMove.dy_diag : GridMove.diag.dy = 1 := rfl

/-- Total horizontal displacement along a list of grid moves. -/
def horzSteps (moves : List GridMove) : ℕ :=
  (moves.map GridMove.dx).sum

/-- Total vertical displacement along a list of grid moves. -/
def vertSteps (moves : List GridMove) : ℕ :=
  (moves.map GridMove.dy).sum

@[simp] theorem horzSteps_nil : horzSteps [] = 0 := by rfl
@[simp] theorem vertSteps_nil : vertSteps [] = 0 := by rfl

@[simp] theorem horzSteps_cons (g : GridMove) (ms : List GridMove) :
    horzSteps (g :: ms) = g.dx + horzSteps ms := by rfl

@[simp] theorem vertSteps_cons (g : GridMove) (ms : List GridMove) :
    vertSteps (g :: ms) = g.dy + vertSteps ms := by rfl

theorem horzSteps_append (ms ns : List GridMove) :
    horzSteps (ms ++ ns) = horzSteps ms + horzSteps ns := by
  simp only [horzSteps, List.map_append, List.sum_append]

theorem vertSteps_append (ms ns : List GridMove) :
    vertSteps (ms ++ ns) = vertSteps ms + vertSteps ns := by
  simp only [vertSteps, List.map_append, List.sum_append]

/-- Number of diagonal moves in a list of grid moves. -/
def diagSteps (moves : List GridMove) : ℕ :=
  moves.count .diag

@[simp] theorem diagSteps_nil : diagSteps [] = 0 := by rfl

@[simp] theorem diagSteps_cons_horz (ms : List GridMove) :
    diagSteps (.horz :: ms) = diagSteps ms := by
  simp [diagSteps]

@[simp] theorem diagSteps_cons_vert (ms : List GridMove) :
    diagSteps (.vert :: ms) = diagSteps ms := by
  simp [diagSteps]

@[simp] theorem diagSteps_cons_diag (ms : List GridMove) :
    diagSteps (.diag :: ms) = diagSteps ms + 1 := by
  simp [diagSteps]

/-- Every list of grid moves satisfies `moves.length + diagSteps moves = horzSteps + vertSteps`. -/
theorem length_add_diagSteps (moves : List GridMove) :
    moves.length + diagSteps moves = horzSteps moves + vertSteps moves := by
  induction moves with
  | nil => simp
  | cons g ms ih =>
    cases g <;> simp <;> omega

/-- A valid path through the `(m + 1) × (n + 1)` edit graph from `(0, 0)` to `(m, n)` using
horizontal, vertical, and diagonal transitions (Section 2.2, `main.tex:119-133`). -/
@[ext] structure EditPath (m n : ℕ) : Type where
  /-- The sequence of edit-graph transitions taken from `(0, 0)` to `(m, n)`. -/
  moves : List GridMove
  /-- The horizontal displacements sum to `m`. -/
  horz_eq : horzSteps moves = m
  /-- The vertical displacements sum to `n`. -/
  vert_eq : vertSteps moves = n
  deriving DecidableEq, Repr

/-! ### Correspondence with `Cslib.Algorithms.Lean.EditDistance.EditScript` -/

/-- Convert a list of grid moves consumed along prefixes of `u` and `v` into an `EditScript`.
Horizontal moves delete from `u`, vertical moves insert from `v`, and diagonal moves substitute
the head of `u` by the head of `v`. -/
def movesToEditScript {α : Type*} : List GridMove → List α → List α → EditScript α
  | [], _, _ => []
  | .horz :: ms, a :: u, v => .del a :: movesToEditScript ms u v
  | .vert :: ms, u, b :: v => .ins b :: movesToEditScript ms u v
  | .diag :: ms, a :: u, b :: v => .sub a b :: movesToEditScript ms u v
  | _ :: _, _, _ => []

/-- Extract the underlying sequence of grid moves from an `EditScript`. -/
def editScriptMoves {α : Type*} : EditScript α → List GridMove
  | [] => []
  | .del _ :: s => .horz :: editScriptMoves s
  | .ins _ :: s => .vert :: editScriptMoves s
  | .sub _ _ :: s => .diag :: editScriptMoves s

@[simp] theorem editScriptMoves_nil {α : Type*} :
    editScriptMoves ([] : EditScript α) = [] := by rfl

@[simp] theorem editScriptMoves_del {α : Type*} (a : α) (s : EditScript α) :
    editScriptMoves (.del a :: s) = .horz :: editScriptMoves s := by rfl

@[simp] theorem editScriptMoves_ins {α : Type*} (b : α) (s : EditScript α) :
    editScriptMoves (.ins b :: s) = .vert :: editScriptMoves s := by rfl

@[simp] theorem editScriptMoves_sub {α : Type*} (a b : α) (s : EditScript α) :
    editScriptMoves (.sub a b :: s) = .diag :: editScriptMoves s := by rfl

theorem horzSteps_editScriptMoves {α : Type*} (s : EditScript α) :
    horzSteps (editScriptMoves s) = s.src.length := by
  induction s with
  | nil => simp
  | cons o s ih =>
    cases o <;> simp [EditOp.src, ih] <;> omega

theorem vertSteps_editScriptMoves {α : Type*} (s : EditScript α) :
    vertSteps (editScriptMoves s) = s.tgt.length := by
  induction s with
  | nil => simp
  | cons o s ih =>
    cases o <;> simp [EditOp.tgt, ih] <;> omega

/-- Convert an `EditPath u.length v.length` to the corresponding `EditScript` aligning `u` and
`v`. -/
def EditPath.toEditScript {α : Type*} (u v : List α)
    (p : EditPath u.length v.length) : EditScript α :=
  movesToEditScript p.moves u v

theorem EditPath.toEditScript_eq {α : Type*} (u v : List α)
    (p : EditPath u.length v.length) :
    p.toEditScript u v = movesToEditScript p.moves u v := by rfl

@[simp] theorem movesToEditScript_nil {α : Type*} (u v : List α) :
    movesToEditScript [] u v = [] := by rfl

@[simp] theorem movesToEditScript_horz {α : Type*} (ms : List GridMove) (a : α) (u v : List α) :
    movesToEditScript (.horz :: ms) (a :: u) v = .del a :: movesToEditScript ms u v := by rfl

@[simp] theorem movesToEditScript_vert {α : Type*} (ms : List GridMove) (u : List α) (b : α)
    (v : List α) :
    movesToEditScript (.vert :: ms) u (b :: v) = .ins b :: movesToEditScript ms u v := by rfl

@[simp] theorem movesToEditScript_diag {α : Type*} (ms : List GridMove) (a b : α)
    (u v : List α) :
    movesToEditScript (.diag :: ms) (a :: u) (b :: v) =
      .sub a b :: movesToEditScript ms u v := by rfl

/-- Convert an `EditScript` into the corresponding `EditPath s.src.length s.tgt.length`. -/
def ofEditScript {α : Type*} (s : EditScript α) : EditPath s.src.length s.tgt.length where
  moves := editScriptMoves s
  horz_eq := horzSteps_editScriptMoves s
  vert_eq := vertSteps_editScriptMoves s

@[simp] theorem ofEditScript_moves {α : Type*} (s : EditScript α) :
    (ofEditScript s).moves = editScriptMoves s := by rfl

/-! ### Path Profit Functional (Sections 3.1 and 3.2, Figure 4, Table 1) -/

/-- Single-transition profit for an optional move (`none` = no transition `|00⟩`) given parameters
`x, y, z : ℕ` and a boolean `matched` indicating whether the two aligned characters agree
(Section 3.1, `main.tex:215-219`; Section 3.2, Table 1, `main.tex:228-236`). -/
@[expose] def stepProfit (x y z : ℕ) (matched : Bool) : Option GridMove → ℕ
  | none => 0
  | some .vert => x
  | some .horz => x
  | some .diag => if matched then x + z else x + y

/-- Two-qubit transition profit directly indexed by `Fin 2 → Bool` (Table 1, `main.tex:228-236`). -/
def qubitStepProfit (x y z : ℕ) (matched : Bool) (w : Fin 2 → Bool) : ℕ :=
  stepProfit x y z matched (qubitTransitionEquiv w)

@[simp] theorem qubitStepProfit_zero_zero (x y z : ℕ) (matched : Bool) :
    qubitStepProfit x y z matched (twoBits false false) = 0 := by rfl

@[simp] theorem qubitStepProfit_zero_one (x y z : ℕ) (matched : Bool) :
    qubitStepProfit x y z matched (twoBits false true) = x := by rfl

@[simp] theorem qubitStepProfit_one_zero (x y z : ℕ) (matched : Bool) :
    qubitStepProfit x y z matched (twoBits true false) = x := by rfl

@[simp] theorem qubitStepProfit_one_one (x y z : ℕ) (matched : Bool) :
    qubitStepProfit x y z matched (twoBits true true) =
      if matched then x + z else x + y := by rfl

/-- Total profit accumulated by a list of grid moves along sequences `u` and `v` under parameters
`(x, y, z)` (Section 3.1, `main.tex:215-220`). -/
def movesProfit {α : Type*} [DecidableEq α] (x y z : ℕ) :
    List GridMove → List α → List α → ℕ
  | [], _, _ => 0
  | .horz :: ms, _ :: u, v => x + movesProfit x y z ms u v
  | .vert :: ms, u, _ :: v => x + movesProfit x y z ms u v
  | .diag :: ms, a :: u, b :: v =>
      (if a = b then x + z else x + y) + movesProfit x y z ms u v
  | _ :: _, _, _ => 0

@[simp] theorem movesProfit_nil {α : Type*} [DecidableEq α] (x y z : ℕ) (u v : List α) :
    movesProfit x y z [] u v = 0 := by rfl

@[simp] theorem movesProfit_horz {α : Type*} [DecidableEq α] (x y z : ℕ) (ms : List GridMove)
    (a : α) (u v : List α) :
    movesProfit x y z (.horz :: ms) (a :: u) v = x + movesProfit x y z ms u v := by rfl

@[simp] theorem movesProfit_vert {α : Type*} [DecidableEq α] (x y z : ℕ) (ms : List GridMove)
    (u : List α) (b : α) (v : List α) :
    movesProfit x y z (.vert :: ms) u (b :: v) = x + movesProfit x y z ms u v := by rfl

@[simp] theorem movesProfit_diag {α : Type*} [DecidableEq α] (x y z : ℕ) (ms : List GridMove)
    (a b : α) (u v : List α) :
    movesProfit x y z (.diag :: ms) (a :: u) (b :: v) =
      (if a = b then x + z else x + y) + movesProfit x y z ms u v := by rfl

/-- Total path profit of an `EditPath u.length v.length` under parameters `(x, y, z)`
(Section 3.1, `main.tex:215-220`). -/
def pathProfit {α : Type*} [DecidableEq α] (x y z : ℕ) (u v : List α)
    (p : EditPath u.length v.length) : ℕ :=
  movesProfit x y z p.moves u v

theorem pathProfit_eq {α : Type*} [DecidableEq α] (x y z : ℕ) (u v : List α)
    (p : EditPath u.length v.length) :
    pathProfit x y z u v p = movesProfit x y z p.moves u v := by rfl

/-- Number of matching diagonal transitions along a list of grid moves for sequences `u, v`. -/
def movesDiagMatches {α : Type*} [DecidableEq α] :
    List GridMove → List α → List α → ℕ
  | [], _, _ => 0
  | .horz :: ms, _ :: u, v => movesDiagMatches ms u v
  | .vert :: ms, u, _ :: v => movesDiagMatches ms u v
  | .diag :: ms, a :: u, b :: v =>
      (if a = b then 1 else 0) + movesDiagMatches ms u v
  | _ :: _, _, _ => 0

@[simp] theorem movesDiagMatches_nil {α : Type*} [DecidableEq α] (u v : List α) :
    movesDiagMatches [] u v = 0 := by rfl

@[simp] theorem movesDiagMatches_horz {α : Type*} [DecidableEq α] (ms : List GridMove)
    (a : α) (u v : List α) :
    movesDiagMatches (.horz :: ms) (a :: u) v = movesDiagMatches ms u v := by rfl

@[simp] theorem movesDiagMatches_vert {α : Type*} [DecidableEq α] (ms : List GridMove)
    (u : List α) (b : α) (v : List α) :
    movesDiagMatches (.vert :: ms) u (b :: v) = movesDiagMatches ms u v := by rfl

@[simp] theorem movesDiagMatches_diag {α : Type*} [DecidableEq α] (ms : List GridMove)
    (a b : α) (u v : List α) :
    movesDiagMatches (.diag :: ms) (a :: u) (b :: v) =
      (if a = b then 1 else 0) + movesDiagMatches ms u v := by rfl

/-- Number of mismatching diagonal transitions along a list of grid moves for sequences `u, v`. -/
def movesDiagMismatches {α : Type*} [DecidableEq α] :
    List GridMove → List α → List α → ℕ
  | [], _, _ => 0
  | .horz :: ms, _ :: u, v => movesDiagMismatches ms u v
  | .vert :: ms, u, _ :: v => movesDiagMismatches ms u v
  | .diag :: ms, a :: u, b :: v =>
      (if a = b then 0 else 1) + movesDiagMismatches ms u v
  | _ :: _, _, _ => 0

@[simp] theorem movesDiagMismatches_nil {α : Type*} [DecidableEq α] (u v : List α) :
    movesDiagMismatches [] u v = 0 := by rfl

@[simp] theorem movesDiagMismatches_horz {α : Type*} [DecidableEq α] (ms : List GridMove)
    (a : α) (u v : List α) :
    movesDiagMismatches (.horz :: ms) (a :: u) v = movesDiagMismatches ms u v := by rfl

@[simp] theorem movesDiagMismatches_vert {α : Type*} [DecidableEq α] (ms : List GridMove)
    (u : List α) (b : α) (v : List α) :
    movesDiagMismatches (.vert :: ms) u (b :: v) = movesDiagMismatches ms u v := by rfl

@[simp] theorem movesDiagMismatches_diag {α : Type*} [DecidableEq α] (ms : List GridMove)
    (a b : α) (u v : List α) :
    movesDiagMismatches (.diag :: ms) (a :: u) (b :: v) =
      (if a = b then 0 else 1) + movesDiagMismatches ms u v := by rfl

/-- Number of matching diagonal steps of a valid edit path `p`. -/
def EditPath.diagMatches {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) : ℕ :=
  movesDiagMatches p.moves u v

theorem EditPath.diagMatches_eq {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    p.diagMatches u v = movesDiagMatches p.moves u v := by rfl

/-- Number of mismatching diagonal steps of a valid edit path `p`. -/
def EditPath.diagMismatches {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) : ℕ :=
  movesDiagMismatches p.moves u v

theorem EditPath.diagMismatches_eq {α : Type*} [DecidableEq α] (u v : List α)
    (p : EditPath u.length v.length) :
    p.diagMismatches u v = movesDiagMismatches p.moves u v := by rfl

/-! ### Delannoy Numbers (Exact Count of Edit-Graph Paths) -/

/-- The Delannoy number `D(m, n)`: number of valid edit-graph paths from `(0, 0)` to `(m, n)`
using horizontal, vertical, and diagonal steps. -/
def delannoy : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, n + 1 => delannoy m (n + 1) + delannoy (m + 1) n + delannoy m n

@[simp] theorem delannoy_zero_left (n : ℕ) : delannoy 0 n = 1 := by
  simp [delannoy]

@[simp] theorem delannoy_zero_right (m : ℕ) : delannoy m 0 = 1 := by
  cases m <;> simp [delannoy]

theorem delannoy_succ_succ (m n : ℕ) :
    delannoy (m + 1) (n + 1) = delannoy m (n + 1) + delannoy (m + 1) n + delannoy m n := by
  simp [delannoy]

end Papers.arxiv_2307_04479
