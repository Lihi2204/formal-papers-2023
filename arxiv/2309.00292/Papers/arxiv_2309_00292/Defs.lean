module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sapunov, "Directional movement of a
   collective of compassless automata on square lattice of width 2", arXiv:2309.00292,
   https://arxiv.org/abs/2309.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compassless Automata Collectives on the Square Lattice of Width 2

Core definitions for the formalization of Sergey Sapunov's preprint
*Directional movement of a collective of compassless automata on square lattice of width 2*
(`arXiv:2309.00292`, Section 2, `main.tex:76-167`).

## Main definitions

- `Lattice2`: the square lattice of width `2`, `E = ℤ × Fin 2` (`main.tex:106`).
- `IsNeighbor`, `neighbors`: adjacency and 3-element neighborhoods on `Lattice2` (`main.tex:82-83`).
- `Input`, `Output`, `observe`: compassless local input and output alphabets (`main.tex:112-113`).
- `Automaton`, `Collective`: compassless finite automata and type `(1, m)` collectives of one
  active automaton and `m` single-state pebbles (`main.tex:103, 110-124`).
- `ValidMove`, `StrictValidMove`, `ValidStep`, `Execution`: nondeterministic collective dynamics
  (`main.tex:101, 126-138`).
- `coord`, `diameter`: collective centroid `v_A(t)` and `ℓ∞` diameter `d_A(t)` (`main.tex:140-142`).
- `IsDirectedExec`, `IsDirectedCollective`, `IsUniformDirectedExec`: directed and uniform
  directed movement (`main.tex:85-87, 143-146, 372-388`).
- `IsIsolatedSubcollective`: isolated sub-collectives (`main.tex:164-166`).
- `IsDirectedExecLiteralPos`, `IsDirectedExecLiteralNonzero`: literal variants of `main.tex:143`
  used for the compiling counterexamples in `FormalizationNotes.lean`.

## Main results

- `not_isDirectedExec_of_isBoundedExec`: any execution with bounded horizontal coordinates is not
  directed.
- `exists_bounded_exec_of_inv`: general invariant/escape splicing principle for constructing
  bounded adversary executions.
- `isIsolatedSubcollective_compl`: isolation of a sub-collective implies isolation of its
  complement (`main.tex:166`).
-/

public section

namespace Papers.arxiv_2309_00292

universe u

/-! ### Square Lattice of Width 2 -/

/-- The infinite square lattice of width `2`, `E = ℤ × ℤ₂` (`main.tex:106`). -/
abbrev Lattice2 : Type := ℤ × Fin 2

/-- The second coordinate of a vertex in `Lattice2` viewed as an integer in `{0, 1}`. -/
@[expose] def yInt (v : Lattice2) : ℤ := (v.2 : ℕ)

/-- Two vertices of `Lattice2` are neighbors iff they differ by `1` in exactly one coordinate
(`main.tex:82`). -/
@[expose] def IsNeighbor (u v : Lattice2) : Prop :=
  (u.1 - v.1).natAbs + (yInt u - yInt v).natAbs = 1

instance : DecidableRel IsNeighbor := fun u v ↦
  inferInstanceAs (Decidable ((u.1 - v.1).natAbs + (yInt u - yInt v).natAbs = 1))

/-- The three-element neighborhood of a vertex `u ∈ Lattice2` (`main.tex:83`). -/
@[expose] def neighbors (u : Lattice2) : Finset Lattice2 :=
  {(u.1 - 1, u.2), (u.1 + 1, u.2), (u.1, u.2 + 1)}

/-- The `ℓ₁` (Manhattan) distance between two vertices of `Lattice2`. -/
@[expose] def manhattanDist (u v : Lattice2) : ℕ :=
  (u.1 - v.1).natAbs + (yInt u - yInt v).natAbs

theorem yInt_eq_zero_or_one (v : Lattice2) : yInt v = 0 ∨ yInt v = 1 := by
  rcases v with ⟨vx, vy⟩
  fin_cases vy <;> simp [yInt]

theorem yInt_mk_zero (x : ℤ) : yInt (x, 0) = 0 := rfl

theorem yInt_mk_one (x : ℤ) : yInt (x, 1) = 1 := rfl

theorem yInt_fst_indep (x₁ x₂ : ℤ) (y : Fin 2) : yInt (x₁, y) = yInt (x₂, y) := rfl

theorem yInt_add_one (y : Fin 2) : (yInt (0, y) - yInt (0, y + 1)).natAbs = 1 := by
  fin_cases y <;> decide

theorem yInt_sub_add_one (x₁ x₂ : ℤ) (y : Fin 2) :
    (yInt (x₁, y) - yInt (x₂, y + 1)).natAbs = 1 :=
  yInt_add_one y

theorem isNeighbor_iff {u v : Lattice2} :
    IsNeighbor u v ↔ (u.1 - v.1).natAbs + (yInt u - yInt v).natAbs = 1 := Iff.rfl

theorem mem_neighbors_cases {u w : Lattice2} :
    w ∈ neighbors u ↔ w = (u.1 - 1, u.2) ∨ w = (u.1 + 1, u.2) ∨ w = (u.1, u.2 + 1) := by
  simp [neighbors]

theorem fin2_add_one_ne (y : Fin 2) : y + 1 ≠ y := by
  fin_cases y <;> decide

theorem fin2_add_one_add_one (y : Fin 2) : y + 1 + 1 = y := by
  fin_cases y <;> decide

theorem fin2_eq_or_eq_add_one (y z : Fin 2) : z = y ∨ z = y + 1 := by
  fin_cases y <;> fin_cases z <;> decide

/-- Explicit characterization of membership in `neighbors u`. -/
theorem mem_neighbors_iff {u v : Lattice2} : v ∈ neighbors u ↔ IsNeighbor u v := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, IsNeighbor, yInt, Prod.mk.injEq]
  fin_cases uy <;> fin_cases vy <;> simp <;> omega

/-- Symmetry of the neighbor relation on `Lattice2`. -/
theorem isNeighbor_symm {u v : Lattice2} (h : IsNeighbor u v) : IsNeighbor v u := by
  simp only [IsNeighbor] at h ⊢
  omega

/-- Irreflexivity of the neighbor relation on `Lattice2`. -/
theorem isNeighbor_irrefl (u : Lattice2) : ¬ IsNeighbor u u := by
  simp [IsNeighbor]

/-- Every vertex of `Lattice2` has exactly `3` neighbors. -/
theorem card_neighbors (u : Lattice2) : (neighbors u).card = 3 := by
  rcases u with ⟨ux, uy⟩
  have h1 : (ux - 1, uy) ≠ (ux + 1, uy) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have h2 : (ux - 1, uy) ≠ (ux, uy + 1) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have h3 : (ux + 1, uy) ≠ (ux, uy + 1) := by
    intro h
    have := congrArg Prod.fst h
    omega
  simp [neighbors, h1, h2, h3]

/-- Adjacent vertices differ in their horizontal coordinate by at most `1`. -/
theorem x_diff_le_one_of_isNeighbor {u v : Lattice2} (h : IsNeighbor u v) :
    (u.1 - v.1).natAbs ≤ 1 := by
  simp only [IsNeighbor] at h
  omega

/-- Left horizontal neighbor belongs to `neighbors u`. -/
theorem left_mem_neighbors (u : Lattice2) : (u.1 - 1, u.2) ∈ neighbors u := by
  simp [neighbors]

/-- Right horizontal neighbor belongs to `neighbors u`. -/
theorem right_mem_neighbors (u : Lattice2) : (u.1 + 1, u.2) ∈ neighbors u := by
  simp [neighbors]

/-- Vertical neighbor belongs to `neighbors u`. -/
theorem flip_mem_neighbors (u : Lattice2) : (u.1, u.2 + 1) ∈ neighbors u := by
  simp [neighbors]

/-- Stepping horizontally by `±1` produces a neighbor. -/
theorem step_x_mem_neighbors (u : Lattice2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (u.1 + s, u.2) ∈ neighbors u := by
  rcases hs with rfl | rfl
  · exact right_mem_neighbors u
  · simpa [sub_eq_add_neg] using left_mem_neighbors u

/-! ### Compassless Input, Output, Automata, and Type `(1, m)` Collectives -/

/-- The compassless input alphabet `X_i` for a collective of type `(1, m)` (`main.tex:112`):
the subset `here` of collective members at the current vertex, together with the unordered set
`nbrs` of member subsets at the three neighboring vertices. -/
@[ext] structure Input (m : ℕ) where
  /-- Members present at the current vertex (`α ⊆ M`). -/
  here : Finset (Fin (m + 1))
  /-- Unordered set of member subsets at the neighboring vertices (`{β, γ, δ}`). -/
  nbrs : Finset (Finset (Fin (m + 1)))

instance {m : ℕ} : DecidableEq (Input m) := fun a b ↦
  match a, b with
  | ⟨h1, n1⟩, ⟨h2, n2⟩ =>
      if hh : h1 = h2 then
        if hn : n1 = n2 then isTrue (by rw [hh, hn])
        else isFalse (fun h ↦ hn (congrArg Input.nbrs h))
      else isFalse (fun h ↦ hh (congrArg Input.here h))

/-- The output alphabet `Y_i = P(M) ∪ {stay}` for a collective of type `(1, m)`
(`main.tex:113`). -/
inductive Output (m : ℕ) where
  /-- Remain at the current vertex (`stay`). -/
  | stay
  /-- Move to a neighboring vertex whose occupant set equals `target` (`∅` selects any free
  neighbor; nonempty `target` selects the unique neighbor occupied by `target`). -/
  | move (target : Finset (Fin (m + 1)))

instance {m : ℕ} : DecidableEq (Output m) := fun a b ↦
  match a, b with
  | .stay, .stay => isTrue rfl
  | .stay, .move _ => isFalse (fun h ↦ by cases h)
  | .move _, .stay => isFalse (fun h ↦ by cases h)
  | .move s, .move t =>
      if h : s = t then isTrue (by rw [h])
      else isFalse (fun heq ↦ h (Output.move.inj heq))

/-- A configuration assigns each member of the collective (index `0` for active automaton `A₁`,
indices `k.succ` for pebbles `A₂, …, A_{m+1}`) a vertex in `Lattice2`. -/
abbrev Config (m : ℕ) : Type := Fin (m + 1) → Lattice2

/-- The set of collective members located at vertex `v` in configuration `pos`. -/
@[expose] def occupants {m : ℕ} (pos : Config m) (v : Lattice2) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i ↦ pos i = v)

/-- The compassless local observation at vertex `v` in configuration `pos` (`main.tex:112`). -/
@[expose] def observe {m : ℕ} (pos : Config m) (v : Lattice2) : Input m :=
  ⟨occupants pos v, (neighbors v).image (occupants pos)⟩

/-- A vertex is free if it contains no pebbles (`main.tex:148`). -/
@[expose] def IsFreeVertex {m : ℕ} (pos : Config m) (v : Lattice2) : Prop :=
  ∀ k : Fin m, pos k.succ ≠ v

theorem not_isFreeVertex_iff {m : ℕ} {pos : Config m} {v : Lattice2} :
    ¬ IsFreeVertex pos v ↔ ∃ k : Fin m, pos k.succ = v := by
  unfold IsFreeVertex
  push Not
  rfl

/-- Horizontal translation of a vertex in `Lattice2`. -/
@[expose] def translateVertex (dx : ℤ) (v : Lattice2) : Lattice2 := (v.1 + dx, v.2)

/-- Horizontal translation of a configuration in `Lattice2`. -/
@[expose] def translatePos {m : ℕ} (dx : ℤ) (pos : Config m) : Config m :=
  fun i ↦ translateVertex dx (pos i)

theorem translatePos_zero {m : ℕ} (pos : Config m) : translatePos 0 pos = pos := by
  funext i
  simp [translatePos, translateVertex]

theorem translatePos_add {m : ℕ} (a b : ℤ) (pos : Config m) :
    translatePos a (translatePos b pos) = translatePos (a + b) pos := by
  funext i
  simp only [translatePos, translateVertex]
  exact Prod.ext (by omega) rfl

theorem mem_occupants_iff {m : ℕ} {pos : Config m} {v : Lattice2} {i : Fin (m + 1)} :
    i ∈ occupants pos v ↔ pos i = v := by
  simp [occupants]

theorem occupants_eq_empty_iff {m : ℕ} {pos : Config m} {v : Lattice2} :
    occupants pos v = ∅ ↔ ∀ i : Fin (m + 1), pos i ≠ v := by
  simp [occupants, Finset.filter_eq_empty_iff]

theorem occupants_eq_empty_of_isFreeVertex_of_ne {m : ℕ} {pos : Config m} {v : Lattice2}
    (hfree : IsFreeVertex pos v) (h0 : pos 0 ≠ v) : occupants pos v = ∅ := by
  rw [occupants_eq_empty_iff]
  intro i
  refine Fin.cases h0 ?_ i
  intro k
  exact hfree k

theorem occupants_eq_empty_of_neighbor_isFreeVertex {m : ℕ} {pos : Config m} {w : Lattice2}
    (hw : w ∈ neighbors (pos 0)) (hfree : IsFreeVertex pos w) : occupants pos w = ∅ := by
  refine occupants_eq_empty_of_isFreeVertex_of_ne hfree ?_
  intro heq
  rw [heq] at hw
  exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)

theorem neighbors_translateVertex (dx : ℤ) (v : Lattice2) :
    neighbors (translateVertex dx v) = (neighbors v).image (translateVertex dx) := by
  rcases v with ⟨vx, vy⟩
  ext ⟨wx, wy⟩
  simp only [neighbors, translateVertex, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(vx - 1, vy), Or.inl rfl, by omega, h2.symm⟩
    · exact ⟨(vx + 1, vy), Or.inr (Or.inl rfl), by omega, h2.symm⟩
    · exact ⟨(vx, vy + 1), Or.inr (Or.inr rfl), by omega, h2.symm⟩
  · rintro ⟨⟨ax, ay⟩, (h | h | h), h1, h2⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inl ⟨by omega, h2.symm⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨by omega, h2.symm⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨by omega, h2.symm⟩)

theorem occupants_translatePos {m : ℕ} (dx : ℤ) (pos : Config m) (v : Lattice2) :
    occupants (translatePos dx pos) (translateVertex dx v) = occupants pos v := by
  ext i
  simp only [mem_occupants_iff, translatePos, translateVertex, Prod.ext_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem observe_translatePos {m : ℕ} (dx : ℤ) (pos : Config m) (v : Lattice2) :
    observe (translatePos dx pos) (translateVertex dx v) = observe pos v := by
  ext
  · simp [observe, occupants_translatePos]
  · simp [observe, neighbors_translateVertex, Finset.image_image, Function.comp_def,
      occupants_translatePos]

/-- A compassless finite automaton `A_i = (Q_i, X_i, Y_i, q_i^0, φ_i, ψ_i)` in a collective of
type `(1, m)` (`main.tex:110-116`). -/
structure Automaton (m : ℕ) where
  /-- Finite set of internal states `Q_i`. -/
  State : Type u
  /-- Finiteness of the internal state set. -/
  finiteState : Finite State
  /-- Initial internal state `q_i^0`. -/
  init : State
  /-- State transition function `φ_i : Q_i × X_i → Q_i`. -/
  transition : State → Input m → State
  /-- Output function `ψ_i : Q_i × X_i → Y_i`. -/
  output : State → Input m → Output m

/-- A collective `𝒜 = (A₁, A₂, …, A_{m+1})` of type `(1, m)` consisting of one active compassless
automaton `A₁` and `m` pebbles `A₂, …, A_{m+1}` (`main.tex:103, 118-124`). -/
structure Collective (m : ℕ) where
  /-- The active automaton `A₁`. -/
  active : Automaton.{u} m
  /-- The `m` pebbles `A₂, …, A_{m+1}`. -/
  pebble : Fin m → Automaton.{u} m
  /-- Condition 1 (`main.tex:120`): every pebble has a single internal state. -/
  pebble_subsingleton : ∀ k : Fin m, Subsingleton (pebble k).State
  /-- Condition 2 (`main.tex:122`): a pebble may produce a non-`stay` output `y` only when `A₁`
  is on the same vertex and some state of `A₁` produces `y` on the same input. -/
  pebble_move_cond : ∀ (k : Fin m) (x : Input m),
    (pebble k).output (pebble k).init x = .stay ∨
    ((0 : Fin (m + 1)) ∈ x.here ∧
      ∃ q : active.State, active.output q x = (pebble k).output (pebble k).init x)

/-- Strict matching move for output `y` from vertex `u`: either `stay` at `u`, or a neighbor `w`
whose occupant set equals `target` (`main.tex:113`). -/
@[expose] def StrictValidMove {m : ℕ} (pos : Config m) (u : Lattice2) (y : Output m)
    (w : Lattice2) : Prop :=
  match y with
  | .stay => w = u
  | .move s => w ∈ neighbors u ∧ occupants pos w = s

/-- Totalized valid move for output `y` from vertex `u`: follows `StrictValidMove` whenever a
matching neighbor exists, and remains at `u` if no neighbor matches `target`. -/
@[expose] def ValidMove {m : ℕ} (pos : Config m) (u : Lattice2) (y : Output m)
    (w : Lattice2) : Prop :=
  match y with
  | .stay => w = u
  | .move s =>
      if ∃ w' ∈ neighbors u, occupants pos w' = s then
        w ∈ neighbors u ∧ occupants pos w = s
      else
        w = u

theorem validMove_stay_iff {m : ℕ} {pos : Config m} {u w : Lattice2} :
    ValidMove pos u .stay w ↔ w = u := Iff.rfl

theorem validMove_move_of_exists {m : ℕ} {pos : Config m} {u w : Lattice2}
    {s : Finset (Fin (m + 1))} (hex : ∃ w' ∈ neighbors u, occupants pos w' = s) :
    ValidMove pos u (.move s) w ↔ w ∈ neighbors u ∧ occupants pos w = s := by
  simp only [ValidMove, hex, ↓reduceIte]

theorem validMove_move_of_not_exists {m : ℕ} {pos : Config m} {u w : Lattice2}
    {s : Finset (Fin (m + 1))} (hnot : ¬ ∃ w' ∈ neighbors u, occupants pos w' = s) :
    ValidMove pos u (.move s) w ↔ w = u := by
  simp only [ValidMove, hnot, ↓reduceIte]

theorem validMove_of_strictValidMove {m : ℕ} {pos : Config m} {u w : Lattice2} {y : Output m}
    (h : StrictValidMove pos u y w) : ValidMove pos u y w := by
  cases y with
  | stay => exact h
  | move s =>
    simp only [StrictValidMove] at h
    have hex : ∃ w' ∈ neighbors u, occupants pos w' = s := ⟨w, h.1, h.2⟩
    simp only [ValidMove, hex, ↓reduceIte]
    exact h

theorem exists_validMove {m : ℕ} (pos : Config m) (u : Lattice2) (y : Output m) :
    ∃ w : Lattice2, ValidMove pos u y w := by
  classical
  cases y with
  | stay => exact ⟨u, rfl⟩
  | move s =>
    by_cases h : ∃ w' ∈ neighbors u, occupants pos w' = s
    · rcases h with ⟨w', hw', hocc⟩
      have hex : ∃ w'' ∈ neighbors u, occupants pos w'' = s := ⟨w', hw', hocc⟩
      exact ⟨w', by simp only [ValidMove, hex, ↓reduceIte]; exact ⟨hw', hocc⟩⟩
    · exact ⟨u, by simp only [ValidMove, h, ↓reduceIte]⟩

theorem x_diff_le_one_of_validMove {m : ℕ} {pos : Config m} {u w : Lattice2} {y : Output m}
    (h : ValidMove pos u y w) : (u.1 - w.1).natAbs ≤ 1 := by
  cases y with
  | stay =>
    simp only [ValidMove] at h
    subst h
    simp
  | move s =>
    simp only [ValidMove] at h
    split_ifs at h with hex
    · exact x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp h.1)
    · subst h
      simp

/-- Next state of the active automaton after observing `pos` in state `q`. -/
@[expose] def nextState {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) : A.active.State :=
  A.active.transition q (observe pos (pos 0))

/-- Output of the active automaton on `pos` in state `q`. -/
@[expose] def activeOutput {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) : Output m :=
  A.active.output q (observe pos (pos 0))

/-- Output of pebble `k` on `pos`. -/
@[expose] def pebbleOutput {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (k : Fin m) : Output m :=
  (A.pebble k).output (A.pebble k).init (observe pos (pos k.succ))

/-- Whether pebble `k` moves together with `A₁` at configuration `pos` and state `q`
(`main.tex:101, 122`). -/
@[expose] def pebbleMoves {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) (k : Fin m) : Prop :=
  pos k.succ = pos 0 ∧ pebbleOutput A pos k = activeOutput A pos q ∧
    activeOutput A pos q ≠ .stay

/-- Deterministic update of all member positions once the active automaton's next vertex `v₀'` is
selected from the valid moves. -/
@[expose] noncomputable def stepPos {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) (v₀' : Lattice2) : Config m := by
  classical
  exact fun i ↦ Fin.cases v₀' (fun k ↦ if pebbleMoves A pos q k then v₀' else pos k.succ) i

/-- The active automaton's position after `stepPos` equals `w`. -/
theorem stepPos_zero {m : ℕ} (A : Collective.{u} m) (pos : Config m) (q : A.active.State)
    (w : Lattice2) : stepPos A pos q w 0 = w := rfl

/-- Every pebble after `stepPos` either moves to `w` or remains at its previous vertex. -/
theorem stepPos_succ_eq_or {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) (w : Lattice2) (k : Fin m) :
    stepPos A pos q w k.succ = w ∨ stepPos A pos q w k.succ = pos k.succ := by
  by_cases hm : pebbleMoves A pos q k
  · exact Or.inl (by simp [stepPos, hm])
  · exact Or.inr (by simp [stepPos, hm])

/-- A pebble not co-located with `A₁` cannot move during `stepPos`. -/
theorem stepPos_succ_of_ne {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) (w : Lattice2) {k : Fin m} (hne : pos k.succ ≠ pos 0) :
    stepPos A pos q w k.succ = pos k.succ := by
  have hnot : ¬ pebbleMoves A pos q k := fun hm ↦ hne hm.1
  simp [stepPos, hnot]

/-- One-step nondeterministic transition relation of collective `A` (`main.tex:101, 126-138`). -/
@[expose] def ValidStep {m : ℕ} (A : Collective.{u} m) (pos : Config m) (q : A.active.State)
    (pos' : Config m) : Prop :=
  ValidMove pos (pos 0) (activeOutput A pos q) (pos' 0) ∧
  ∀ k : Fin m,
    (pebbleMoves A pos q k → pos' k.succ = pos' 0) ∧
    (¬ pebbleMoves A pos q k → pos' k.succ = pos k.succ)

theorem validStep_stepPos {m : ℕ} (A : Collective.{u} m) (pos : Config m) (q : A.active.State)
    {v₀' : Lattice2} (hv : ValidMove pos (pos 0) (activeOutput A pos q) v₀') :
    ValidStep A pos q (stepPos A pos q v₀') := by
  refine ⟨?_, fun k ↦ ⟨?_, ?_⟩⟩
  · simpa [stepPos] using hv
  · intro hm
    simp [stepPos, hm]
  · intro hm
    simp [stepPos, hm]

theorem validStep_pos_zero_stay {m : ℕ} {A : Collective.{u} m} {pos pos' : Config m}
    {q : A.active.State} (h : ValidStep A pos q pos') (h0 : pos' 0 = pos 0) :
    pos' = pos := by
  funext i
  refine Fin.cases h0 ?_ i
  intro k
  by_cases hm : pebbleMoves A pos q k
  · rw [(h.2 k).1 hm, h0, hm.1]
  · exact (h.2 k).2 hm

theorem exists_validStep {m : ℕ} (A : Collective.{u} m) (pos : Config m) (q : A.active.State) :
    ∃ pos' : Config m, ValidStep A pos q pos' := by
  rcases exists_validMove pos (pos 0) (activeOutput A pos q) with ⟨v₀', hv₀'⟩
  exact ⟨stepPos A pos q v₀', validStep_stepPos A pos q hv₀'⟩

theorem validMove_translatePos {m : ℕ} (dx : ℤ) (pos : Config m) (u w : Lattice2) (y : Output m) :
    ValidMove (translatePos dx pos) (translateVertex dx u) y (translateVertex dx w) ↔
      ValidMove pos u y w := by
  cases y with
  | stay =>
    simp only [ValidMove, translateVertex, Prod.ext_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  | move s =>
    have hex : (∃ w' ∈ neighbors (translateVertex dx u),
        occupants (translatePos dx pos) w' = s) ↔
        (∃ w' ∈ neighbors u, occupants pos w' = s) := by
      rw [neighbors_translateVertex]
      constructor
      · rintro ⟨_, hw', hocc⟩
        rcases Finset.mem_image.mp hw' with ⟨w', hw'u, rfl⟩
        rw [occupants_translatePos] at hocc
        exact ⟨w', hw'u, hocc⟩
      · rintro ⟨w', hw'u, hocc⟩
        exact ⟨translateVertex dx w', Finset.mem_image_of_mem _ hw'u,
          by rw [occupants_translatePos]; exact hocc⟩
    simp only [ValidMove]
    split_ifs with h1 h2 h3
    · rw [neighbors_translateVertex, occupants_translatePos]
      constructor
      · rintro ⟨hw', hocc⟩
        rcases Finset.mem_image.mp hw' with ⟨w', hw'u, heq⟩
        have hww' : w' = w := by
          rcases w with ⟨wx, wy⟩
          rcases w' with ⟨w'x, w'y⟩
          simp only [translateVertex, Prod.mk.injEq] at heq
          exact Prod.ext (by omega) heq.2
        subst hww'
        exact ⟨hw'u, hocc⟩
      · rintro ⟨hwu, hocc⟩
        exact ⟨Finset.mem_image_of_mem _ hwu, hocc⟩
    · exact absurd (hex.mp h1) h2
    · exact absurd (hex.mpr h3) h1
    · simp only [translateVertex, Prod.ext_iff]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by omega, hb⟩

theorem validStep_translatePos {m : ℕ} (A : Collective.{u} m) (dx : ℤ) (pos pos' : Config m)
    (q : A.active.State) :
    ValidStep A (translatePos dx pos) q (translatePos dx pos') ↔ ValidStep A pos q pos' := by
  have hact : activeOutput A (translatePos dx pos) q = activeOutput A pos q := by
    simp [activeOutput, translatePos, observe_translatePos]
  have hpeb : ∀ k, pebbleOutput A (translatePos dx pos) k = pebbleOutput A pos k := by
    intro k
    simp [pebbleOutput, translatePos, observe_translatePos]
  have hpm : ∀ k, pebbleMoves A (translatePos dx pos) q k ↔ pebbleMoves A pos q k := by
    intro k
    simp only [pebbleMoves, hact, hpeb, translatePos, translateVertex, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨Prod.ext (by omega) h2, h3, h4⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [h1]; exact ⟨rfl, rfl⟩, h2, h3⟩
  simp only [ValidStep, hact, hpm]
  constructor
  · rintro ⟨hmv, hp⟩
    refine ⟨(validMove_translatePos dx pos (pos 0) (pos' 0) (activeOutput A pos q)).mp hmv, ?_⟩
    intro k
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := (hp k).1 h
      simp only [translatePos, translateVertex, Prod.mk.injEq] at this
      exact Prod.ext (by omega) this.2
    · have := (hp k).2 h
      simp only [translatePos, translateVertex, Prod.mk.injEq] at this
      exact Prod.ext (by omega) this.2
  · rintro ⟨hmv, hp⟩
    refine ⟨(validMove_translatePos dx pos (pos 0) (pos' 0) (activeOutput A pos q)).mpr hmv, ?_⟩
    intro k
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp [translatePos, (hp k).1 h]
    · simp [translatePos, (hp k).2 h]

/-- An implementation (execution) `π(𝒜, E)` of the nondeterministic behavior of collective `A`
starting from configuration `initPos` and active state `initState` (`main.tex:126-138`). -/
structure Execution {m : ℕ} (A : Collective.{u} m) (initPos : Config m)
    (initState : A.active.State := A.active.init) where
  /-- Member positions at each discrete time step `t ∈ ℕ`. -/
  pos : ℕ → Config m
  /-- Active automaton internal state at each time step `t ∈ ℕ`. -/
  state : ℕ → A.active.State
  /-- Initial configuration condition. -/
  pos_zero : pos 0 = initPos
  /-- Initial state condition. -/
  state_zero : state 0 = initState
  /-- State transition recurrence (`main.tex:137`). -/
  state_succ : ∀ t : ℕ, state (t + 1) = nextState A (pos t) (state t)
  /-- Valid one-step movement at every time step (`main.tex:101, 113, 122`). -/
  step_valid : ∀ t : ℕ, ValidStep A (pos t) (state t) (pos (t + 1))

/-! ### Coordinate, Diameter, Directed Movement, and Isolated Sub-Collectives -/

/-- The coordinate (centroid) `v_𝒜(t) = (v₁(t) + … + v_{m+1}(t)) / (m + 1)` of collective `𝒜`
at configuration `pos` (`main.tex:141`). -/
@[expose] def coord {m : ℕ} (pos : Config m) : ℚ × ℚ :=
  ((∑ i : Fin (m + 1), ((pos i).1 : ℚ)) / (m + 1 : ℚ),
   (∑ i : Fin (m + 1), (yInt (pos i) : ℚ)) / (m + 1 : ℚ))

theorem coord_eq_pair {m : ℕ} (pos : Config m) :
    coord pos =
      ((∑ i : Fin (m + 1), ((pos i).1 : ℚ)) / (m + 1 : ℚ),
       (∑ i : Fin (m + 1), (yInt (pos i) : ℚ)) / (m + 1 : ℚ)) := rfl

theorem coord_snd_eq {m : ℕ} (pos : Config m) :
    (coord pos).2 = (∑ i : Fin (m + 1), (yInt (pos i) : ℚ)) / (m + 1 : ℚ) := rfl

/-- The `ℓ∞` diameter `d_𝒜 = max { |a_{k,i} - a_{l,i}| }` of configuration `pos`
(`main.tex:142`). -/
@[expose] def diameter {m : ℕ} (pos : Config m) : ℕ :=
  (Finset.univ.product Finset.univ).sup fun p : Fin (m + 1) × Fin (m + 1) ↦
    max ((pos p.1).1 - (pos p.2).1).natAbs (yInt (pos p.1) - yInt (pos p.2)).natAbs

theorem diameter_le_iff {m : ℕ} {pos : Config m} {c : ℕ} :
    diameter pos ≤ c ↔
      ∀ i j : Fin (m + 1),
        ((pos i).1 - (pos j).1).natAbs ≤ c ∧ (yInt (pos i) - yInt (pos j)).natAbs ≤ c := by
  simp only [diameter, Finset.sup_le_iff, max_le_iff]
  constructor
  · intro h i j
    exact h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · intro h p _
    exact h p.1 p.2

theorem diameter_translatePos {m : ℕ} (dx : ℤ) (pos : Config m) :
    diameter (translatePos dx pos) = diameter pos := by
  unfold diameter
  congr 1
  funext p
  simp only [translatePos, translateVertex, yInt]
  have hsub : (pos p.1).1 + dx - ((pos p.2).1 + dx) = (pos p.1).1 - (pos p.2).1 := by ring
  rw [hsub]

theorem coord_translatePos {m : ℕ} (dx : ℤ) (pos : Config m) :
    coord (translatePos dx pos) = ((coord pos).1 + dx, (coord pos).2) := by
  simp only [coord, translatePos, translateVertex, yInt, Int.cast_add, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
  ext
  · simp [add_div, mul_div_cancel_left₀ _ hne]
  · rfl

/-- An execution is bounded if all member horizontal coordinates stay within some finite bound
`[-B, B]` for all time `t ∈ ℕ` (vertical coordinates already lie in `{0, 1}`). -/
@[expose] def IsBoundedExec {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} (e : Execution A initPos q₀) : Prop :=
  ∃ B : ℕ, ∀ (t : ℕ) (i : Fin (m + 1)), (e.pos t i).1.natAbs ≤ B

/-- Directed movement of an execution (`main.tex:85-87, 143, 372-388`): bounded diameter at all
times together with an infinite sequence of bounded-gap checkpoint times `0 = T 0 < T 1 < …`
exhibiting a constant nonzero displacement `w ∈ ℚ × ℚ \ {(0, 0)}` per checkpoint step.

Note: `FormalizationNotes.lean` proves compiling counterexamples showing why omitting the
nonzero fixed-direction condition or quantifying over arbitrary intermediate moments `t` in
`main.tex:143` breaks Theorems 1 and 2 literally. -/
@[expose] def IsDirectedExec {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} (e : Execution A initPos q₀) : Prop :=
  ∃ (c₁ c₂ : ℕ) (w : ℚ × ℚ), w ≠ (0, 0) ∧
    (∀ t : ℕ, diameter (e.pos t) ≤ c₁) ∧
    ∃ T : ℕ → ℕ, T 0 = 0 ∧
      (∀ k : ℕ, 0 < T (k + 1) - T k ∧ T (k + 1) - T k ≤ c₂) ∧
      (∀ k : ℕ, coord (e.pos (T (k + 1))) - coord (e.pos (T k)) = w)

/-- Uniform directed movement of an execution (`main.tex:144`): directed movement with constant
step period `T (k + 1) - T k = c₂`. -/
@[expose] def IsUniformDirectedExec {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} (e : Execution A initPos q₀) : Prop :=
  ∃ (c₁ c₂ : ℕ) (w : ℚ × ℚ), 0 < c₂ ∧ w ≠ (0, 0) ∧
    (∀ t : ℕ, diameter (e.pos t) ≤ c₁) ∧
    ∃ T : ℕ → ℕ, T 0 = 0 ∧
      (∀ k : ℕ, T (k + 1) - T k = c₂) ∧
      (∀ k : ℕ, coord (e.pos (T (k + 1))) - coord (e.pos (T k)) = w)

/-- A collective `A` starting from `initPos` performs directed movement iff every implementation
of its behavior is directed (`main.tex:145-146`). -/
@[expose] def IsDirectedCollective {m : ℕ} (A : Collective.{u} m) (initPos : Config m) : Prop :=
  ∀ e : Execution A initPos, IsDirectedExec e

/-- Literal `main.tex:143` condition with positive step durations `0 < t', t'' ≤ c₂` (used in
`FormalizationNotes.lean`). -/
@[expose] def IsDirectedExecLiteralPos {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} (e : Execution A initPos q₀) : Prop :=
  ∃ c₁ c₂ : ℕ, (∀ t : ℕ, diameter (e.pos t) ≤ c₁) ∧
    ∀ t : ℕ, ∃ t' t'' : ℕ, 0 < t' ∧ t' ≤ c₂ ∧ 0 < t'' ∧ t'' ≤ c₂ ∧
      coord (e.pos (t + t')) - coord (e.pos t) =
        coord (e.pos (t + t' + t'')) - coord (e.pos (t + t'))

/-- Literal `main.tex:143` condition with positive step durations and nonzero (possibly varying)
displacements (used in `FormalizationNotes.lean`). -/
@[expose] def IsDirectedExecLiteralNonzero {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} (e : Execution A initPos q₀) : Prop :=
  ∃ c₁ c₂ : ℕ, (∀ t : ℕ, diameter (e.pos t) ≤ c₁) ∧
    ∀ t : ℕ, ∃ t' t'' : ℕ, 0 < t' ∧ t' ≤ c₂ ∧ 0 < t'' ∧ t'' ≤ c₂ ∧
      coord (e.pos (t + t')) - coord (e.pos t) ≠ (0, 0) ∧
      coord (e.pos (t + t')) - coord (e.pos t) =
        coord (e.pos (t + t' + t'')) - coord (e.pos (t + t'))

/-- A sub-collective `S ⊆ Fin (m + 1)` is isolated in `A` from `initPos` if there exists an
execution in which no member of `S` ever shares a vertex or adjacent vertex with any member
outside `S` (`main.tex:164-165`). -/
@[expose] def IsIsolatedSubcollective {m : ℕ} (A : Collective.{u} m) (initPos : Config m)
    (S : Finset (Fin (m + 1))) : Prop :=
  ∃ e : Execution A initPos, ∀ (t : ℕ) (i j : Fin (m + 1)), i ∈ S → j ∉ S →
    e.pos t i ≠ e.pos t j ∧ ¬ IsNeighbor (e.pos t i) (e.pos t j)

/-- Isolation of a sub-collective implies isolation of its complement (`main.tex:166`). -/
theorem isIsolatedSubcollective_compl {m : ℕ} (A : Collective.{u} m) (initPos : Config m)
    (S : Finset (Fin (m + 1))) (h : IsIsolatedSubcollective A initPos S) :
    IsIsolatedSubcollective A initPos Sᶜ := by
  rcases h with ⟨e, he⟩
  refine ⟨e, fun t i j hi hj ↦ ?_⟩
  have hi' : i ∉ S := Finset.mem_compl.mp hi
  have hj' : j ∈ S := by
    by_contra hnot
    exact hj (Finset.mem_compl.mpr hnot)
  rcases he t j i hj' hi' with ⟨hne, hnbr⟩
  exact ⟨Ne.symm hne, fun hji ↦ hnbr (isNeighbor_symm hji)⟩

/-! ### Bounded Executions Cannot Be Directed -/

theorem coord_fst_abs_le {m : ℕ} {pos : Config m} {B : ℕ}
    (hB : ∀ i : Fin (m + 1), (pos i).1.natAbs ≤ B) :
    |(coord pos).1| ≤ (B : ℚ) := by
  have hm : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  simp only [coord]
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc |∑ i : Fin (m + 1), ((pos i).1 : ℚ)|
      ≤ ∑ i : Fin (m + 1), |((pos i).1 : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (m + 1), (B : ℚ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (|(pos i).1| : ℤ) ≤ (B : ℤ) := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hB i
        have h2 : |((pos i).1 : ℚ)| ≤ (B : ℚ) := by
          exact_mod_cast h1
        exact h2
    _ = (B : ℚ) * (m + 1 : ℚ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem coord_snd_nonneg {m : ℕ} (pos : Config m) : 0 ≤ (coord pos).2 := by
  simp only [coord]
  refine div_nonneg ?_ (by positivity)
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases yInt_eq_zero_or_one (pos i) with h | h <;> simp [h]

theorem coord_snd_le_one {m : ℕ} (pos : Config m) : (coord pos).2 ≤ 1 := by
  have hm : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  simp only [coord]
  rw [div_le_iff₀ hm]
  calc ∑ i : Fin (m + 1), (yInt (pos i) : ℚ)
      ≤ ∑ _i : Fin (m + 1), (1 : ℚ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases yInt_eq_zero_or_one (pos i) with h | h <;> simp [h]
    _ = 1 * (m + 1 : ℚ) := by
        simp [Finset.sum_const]

theorem coord_checkpoint_eq {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} (e : Execution A initPos q₀)
    {T : ℕ → ℕ} {w : ℚ × ℚ}
    (hstep : ∀ k : ℕ, coord (e.pos (T (k + 1))) - coord (e.pos (T k)) = w) :
    ∀ k : ℕ,
      (coord (e.pos (T k))).1 = (coord (e.pos (T 0))).1 + k * w.1 ∧
      (coord (e.pos (T k))).2 = (coord (e.pos (T 0))).2 + k * w.2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := hstep k
    have hk1 : (coord (e.pos (T (k + 1)))).1 - (coord (e.pos (T k))).1 = w.1 :=
      congrArg Prod.fst hk
    have hk2 : (coord (e.pos (T (k + 1)))).2 - (coord (e.pos (T k))).2 = w.2 :=
      congrArg Prod.snd hk
    constructor
    · push_cast
      linarith [ih.1]
    · push_cast
      linarith [ih.2]

/-- Any execution whose member horizontal coordinates remain bounded is not directed. -/
theorem not_isDirectedExec_of_isBoundedExec {m : ℕ} {A : Collective.{u} m} {initPos : Config m}
    {q₀ : A.active.State} {e : Execution A initPos q₀} (hb : IsBoundedExec e) :
    ¬ IsDirectedExec e := by
  rintro ⟨_, _, w, hw, _, T, _, _, hstep⟩
  rcases hb with ⟨B, hB⟩
  have hcp := coord_checkpoint_eq e hstep
  have hw2 : w.2 = 0 := by
    by_contra hne
    have hpos : (0 : ℚ) < |w.2| := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / |w.2|)
    have h1 := (hcp k).2
    have hlo0 := coord_snd_nonneg (e.pos (T 0))
    have hhi0 := coord_snd_le_one (e.pos (T 0))
    have hlok := coord_snd_nonneg (e.pos (T k))
    have hhik := coord_snd_le_one (e.pos (T k))
    have hdiff : |(k : ℚ) * w.2| ≤ 1 := by
      have : (k : ℚ) * w.2 = (coord (e.pos (T k))).2 - (coord (e.pos (T 0))).2 := by linarith
      rw [this, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hdiff
    have hgt : 2 < (k : ℚ) * |w.2| := (div_lt_iff₀ hpos).mp hk
    linarith
  have hw1 : w.1 ≠ 0 := by
    intro h0
    apply hw
    exact Prod.ext h0 hw2
  have hpos : (0 : ℚ) < |w.1| := abs_pos.mpr hw1
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (B : ℚ) + 1) / |w.1|)
  have h1 := (hcp k).1
  have hb0 := coord_fst_abs_le (hB (T 0))
  have hbk := coord_fst_abs_le (hB (T k))
  have hdiff : |(k : ℚ) * w.1| ≤ 2 * (B : ℚ) := by
    have heq : (k : ℚ) * w.1 = (coord (e.pos (T k))).1 - (coord (e.pos (T 0))).1 := by linarith
    rw [heq]
    calc |(coord (e.pos (T k))).1 - (coord (e.pos (T 0))).1|
        ≤ |(coord (e.pos (T k))).1| + |(coord (e.pos (T 0))).1| := abs_sub _ _
      _ ≤ (B : ℚ) + (B : ℚ) := add_le_add hbk hb0
      _ = 2 * (B : ℚ) := by ring
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hdiff
  have hgt : 2 * (B : ℚ) + 1 < (k : ℚ) * |w.1| := (div_lt_iff₀ hpos).mp hk
  linarith

/-! ### General Invariant-and-Escape Splicing Principle -/

/-- Splice an initial execution `e₁` up to time `t₀` with a continuation execution `e₂` starting
at `(e₁.pos t₀, e₁.state t₀)`. -/
def spliceExecution {m : ℕ} {A : Collective.{u} m} {pos₀ : Config m} {q₀ : A.active.State}
    (e₁ : Execution A pos₀ q₀) (t₀ : ℕ)
    (e₂ : Execution A (e₁.pos t₀) (e₁.state t₀)) : Execution A pos₀ q₀ where
  pos t := if t ≤ t₀ then e₁.pos t else e₂.pos (t - t₀)
  state t := if t ≤ t₀ then e₁.state t else e₂.state (t - t₀)
  pos_zero := by simp [e₁.pos_zero]
  state_zero := by simp [e₁.state_zero]
  state_succ t := by
    by_cases h1 : t < t₀
    · have hle : t ≤ t₀ := Nat.le_of_lt h1
      have hsucc : t + 1 ≤ t₀ := h1
      simp [hle, hsucc, e₁.state_succ t]
    · by_cases h2 : t = t₀
      · subst h2
        have hnot : ¬ (t + 1 ≤ t) := by omega
        have hsub : t + 1 - t = 1 := by omega
        simp only [le_refl, ↓reduceIte, hnot, hsub]
        rw [e₂.state_succ 0, e₂.pos_zero, e₂.state_zero]
      · have hgt : t₀ < t := by omega
        have hnot1 : ¬ (t ≤ t₀) := by omega
        have hnot2 : ¬ (t + 1 ≤ t₀) := by omega
        have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
        simp only [hnot1, hnot2, ↓reduceIte, hsub]
        exact e₂.state_succ (t - t₀)
  step_valid t := by
    by_cases h1 : t < t₀
    · have hle : t ≤ t₀ := Nat.le_of_lt h1
      have hsucc : t + 1 ≤ t₀ := h1
      simp [hle, hsucc, e₁.step_valid t]
    · by_cases h2 : t = t₀
      · subst h2
        have hnot : ¬ (t + 1 ≤ t) := by omega
        have hsub : t + 1 - t = 1 := by omega
        simp only [le_refl, ↓reduceIte, hnot, hsub]
        simpa [e₂.pos_zero, e₂.state_zero] using e₂.step_valid 0
      · have hgt : t₀ < t := by omega
        have hnot1 : ¬ (t ≤ t₀) := by omega
        have hnot2 : ¬ (t + 1 ≤ t₀) := by omega
        have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
        simp only [hnot1, hnot2, ↓reduceIte, hsub]
        exact e₂.step_valid (t - t₀)

/-- If every state satisfying `Inv` is bounded by `B` and admits a valid step staying in `Inv`
or entering an `Escape` state that admits a bounded execution, then every state in `Inv` admits
a bounded execution. -/
theorem exists_bounded_exec_of_inv {m : ℕ} {A : Collective.{u} m}
    (Inv Escape : Config m → A.active.State → Prop) (B : ℕ)
    (hB : ∀ pos q, Inv pos q → ∀ i : Fin (m + 1), (pos i).1.natAbs ≤ B)
    (hstep : ∀ pos q, Inv pos q →
      ∃ pos' : Config m, ValidStep A pos q pos' ∧
        (Inv pos' (nextState A pos q) ∨ Escape pos' (nextState A pos q)))
    (hesc : ∀ pos q, Escape pos q → ∃ e : Execution A pos q, IsBoundedExec e)
    {pos₀ : Config m} {q₀ : A.active.State} (h₀ : Inv pos₀ q₀) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  classical
  let stepChoice : Config m → A.active.State → Config m := fun pos q ↦
    if h : Inv pos q then (hstep pos q h).choose else (exists_validStep A pos q).choose
  have hchoice_valid : ∀ pos q, ValidStep A pos q (stepChoice pos q) := by
    intro pos q
    by_cases h : Inv pos q
    · simpa [stepChoice, h] using (hstep pos q h).choose_spec.1
    · simpa [stepChoice, h] using (exists_validStep A pos q).choose_spec
  have hchoice_inv : ∀ pos q, Inv pos q →
      Inv (stepChoice pos q) (nextState A pos q) ∨
        Escape (stepChoice pos q) (nextState A pos q) := by
    intro pos q h
    simpa [stepChoice, h] using (hstep pos q h).choose_spec.2
  let pairSeq : ℕ → Config m × A.active.State := fun t ↦
    Nat.rec (pos₀, q₀) (fun _ p ↦ (stepChoice p.1 p.2, nextState A p.1 p.2)) t
  let eRaw : Execution A pos₀ q₀ :=
    { pos := fun t ↦ (pairSeq t).1
      state := fun t ↦ (pairSeq t).2
      pos_zero := rfl
      state_zero := rfl
      state_succ := fun _ ↦ rfl
      step_valid := fun t ↦ hchoice_valid (pairSeq t).1 (pairSeq t).2 }
  by_cases hall : ∀ t : ℕ, Inv (eRaw.pos t) (eRaw.state t)
  · exact ⟨eRaw, B, fun t i ↦ hB (eRaw.pos t) (eRaw.state t) (hall t) i⟩
  · have hex : ∃ t : ℕ, ¬ Inv (eRaw.pos t) (eRaw.state t) := not_forall.mp hall
    let t₀ : ℕ := Nat.find hex
    have ht₀_not : ¬ Inv (eRaw.pos t₀) (eRaw.state t₀) := Nat.find_spec hex
    have ht₀_pos : 0 < t₀ := by
      by_contra hzero
      have hz : t₀ = 0 := by omega
      rw [hz] at ht₀_not
      exact ht₀_not h₀
    have hprev : Inv (eRaw.pos (t₀ - 1)) (eRaw.state (t₀ - 1)) :=
      Classical.byContradiction fun hn ↦ Nat.find_min hex (by omega) hn
    have hsucc_eq : (t₀ - 1) + 1 = t₀ := by omega
    have hdisj := hchoice_inv (eRaw.pos (t₀ - 1)) (eRaw.state (t₀ - 1)) hprev
    have hpos_eq : stepChoice (eRaw.pos (t₀ - 1)) (eRaw.state (t₀ - 1)) = eRaw.pos t₀ := by
      have : eRaw.pos ((t₀ - 1) + 1) = stepChoice (eRaw.pos (t₀ - 1)) (eRaw.state (t₀ - 1)) := rfl
      rw [hsucc_eq] at this
      exact this.symm
    have hst_eq : nextState A (eRaw.pos (t₀ - 1)) (eRaw.state (t₀ - 1)) = eRaw.state t₀ := by
      have : eRaw.state ((t₀ - 1) + 1) = nextState A (eRaw.pos (t₀ - 1)) (eRaw.state (t₀ - 1)) :=
        rfl
      rw [hsucc_eq] at this
      exact this.symm
    rw [hpos_eq, hst_eq] at hdisj
    have hesc₀ : Escape (eRaw.pos t₀) (eRaw.state t₀) := hdisj.resolve_left ht₀_not
    rcases hesc (eRaw.pos t₀) (eRaw.state t₀) hesc₀ with ⟨eTail, Btail, hBtail⟩
    refine ⟨spliceExecution eRaw t₀ eTail, max B Btail, fun t i ↦ ?_⟩
    simp only [spliceExecution]
    by_cases hle : t ≤ t₀
    · simp only [hle, ↓reduceIte]
      by_cases hlt : t < t₀
      · have hinvt : Inv (eRaw.pos t) (eRaw.state t) :=
          Classical.byContradiction fun hn ↦ Nat.find_min hex hlt hn
        exact le_trans (hB _ _ hinvt i) (le_max_left B Btail)
      · have heq : t = t₀ := by omega
        subst heq
        have h0 := hBtail 0 i
        rw [eTail.pos_zero] at h0
        exact le_trans h0 (le_max_right B Btail)
    · simp only [hle, ↓reduceIte]
      exact le_trans (hBtail (t - t₀) i) (le_max_right B Btail)

end Papers.arxiv_2309_00292
