module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame and Sajin Koroth, "On
   Disperser／Lifting Properties of the Index and Inner－Product Functions", lipics-itcs-2023-14,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.14. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Row-Reduced Linear Systems over `𝔽₂`

This module formalizes Definition 2.5 (`IsRowReduced`) and the row-reduced linear equation systems
over `𝔽₂` (`Bool`) used in Section 4 of `lipics-itcs-2023-14` for lifting `(∗, ⊕)`-protocols
(Theorem 4.1), `(⊕, ⊕)`-protocols (Theorem 4.3), and parity decision trees (Theorem 4.4).

## Main definitions

* `Matrix.IsRowReduced`: Definition 2.5 — every row of a Boolean matrix has a unique pivot column
  whose entry is `true` in that row and `false` in all other rows.
* `LinEq`: an `𝔽₂`-linear equation `⟨xCoef, x⟩ ⊕ ⟨yCoef, y⟩ = rhs`.
* `RowReducedSystem`: a row-reduced system of `LinEq α β` equations pivoted on `pivots : Finset β`.
* `RowReducedSystem.reduce`, `RowReducedSystem.insertEq`: Gaussian elimination step and pivot
  insertion maintaining row-reduced form.
* `RowReducedSystem.extend`: unique extension of an arbitrary assignment outside `pivots` to a
  solution of the row-reduced system.

## Main results

* `RowReducedSystem.not_mem_yCoef_reduce`: reduction eliminates all existing pivot variables.
* `RowReducedSystem.satisfies_insertEq_iff`: inserting a non-redundant equation conjoins it to the
  solution set while increasing `pivots.card` by `1`.
* `RowReducedSystem.satisfies_extend`, `RowReducedSystem.eq_extend_of_satisfies`: every assignment
  outside `pivots` extends uniquely to a solution of `E`.
* `RowReducedSystem.card_solutionSet`: for fixed `x`, the solution set in `β → Bool` has exact
  cardinality `2 ^ (Fintype.card β - E.pivots.card)`.
* `RowReducedSystem.isRowReduced_matrix`: the `β`-coefficient matrix of a `RowReducedSystem` is
  row-reduced in the sense of Definition 2.5.
-/

open Finset

namespace Papers.lipics_itcs_2023_14

public section

/-! ### Definition 2.5: Row-reduced matrices over `𝔽₂` -/

/-- **Definition 2.5** (`lipics-itcs-2023-14`, Definition 2.5):
A matrix `M` over `𝔽₂` (`Bool`) is *row-reduced* if each row `i` has a designated pivot column
`j` where `M i j = true` and every other row `i' ≠ i` has `M i' j = false`. -/
def IsRowReduced {ι κ : Type*} (M : Matrix ι κ Bool) : Prop :=
  ∀ i : ι, ∃ j : κ, M i j = true ∧ ∀ i' : ι, i' ≠ i → M i' j = false

/-! ### Linear equations over `𝔽₂` (`Bool`) -/

/-- A linear equation over `𝔽₂` (`Bool`) in variables `x : α → Bool` and `y : β → Bool`:
`parityOn xCoef x ^^ parityOn yCoef y = rhs`. -/
structure LinEq (α β : Type*) where
  /-- Support of the `x`-variables. -/
  xCoef : Finset α
  /-- Support of the `y`-variables. -/
  yCoef : Finset β
  /-- Right-hand side bit. -/
  rhs : Bool
  deriving DecidableEq

namespace LinEq

variable {α β : Type*}

/-- Evaluate the linear form `parityOn e.xCoef x ^^ parityOn e.yCoef y`. -/
def eval (e : LinEq α β) (x : α → Bool) (y : β → Bool) : Bool :=
  Cslib.parityOn e.xCoef x ^^ Cslib.parityOn e.yCoef y

@[simp] theorem eval_def (e : LinEq α β) (x : α → Bool) (y : β → Bool) :
    e.eval x y = (Cslib.parityOn e.xCoef x ^^ Cslib.parityOn e.yCoef y) := by
  rfl

/-- An input pair `(x, y)` satisfies `e` when `e.eval x y = e.rhs`. -/
def Satisfies (e : LinEq α β) (x : α → Bool) (y : β → Bool) : Prop :=
  e.eval x y = e.rhs

@[simp] theorem satisfies_iff (e : LinEq α β) (x : α → Bool) (y : β → Bool) :
    e.Satisfies x y ↔ e.eval x y = e.rhs := by
  rfl

instance (e : LinEq α β) (x : α → Bool) (y : β → Bool) : Decidable (e.Satisfies x y) :=
  inferInstanceAs (Decidable (e.eval x y = e.rhs))

/-- Flip the right-hand side of a linear equation. -/
def neg (e : LinEq α β) : LinEq α β :=
  ⟨e.xCoef, e.yCoef, !e.rhs⟩

theorem eval_neg (e : LinEq α β) (x : α → Bool) (y : β → Bool) :
    e.neg.eval x y = e.eval x y := by
  rfl

@[simp] theorem rhs_neg (e : LinEq α β) : e.neg.rhs = !e.rhs := by
  rfl

theorem satisfies_neg_iff (e : LinEq α β) (x : α → Bool) (y : β → Bool) :
    e.neg.Satisfies x y ↔ ¬e.Satisfies x y := by
  simp only [Satisfies, neg, eval]
  cases Cslib.parityOn e.xCoef x ^^ Cslib.parityOn e.yCoef y <;> cases e.rhs <;> decide

/-- Add (XOR) two linear equations over `𝔽₂`. -/
def xor [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β) : LinEq α β :=
  ⟨symmDiff e₁.xCoef e₂.xCoef, symmDiff e₁.yCoef e₂.yCoef, e₁.rhs ^^ e₂.rhs⟩

@[simp] theorem xCoef_xor [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β) :
    (e₁.xor e₂).xCoef = symmDiff e₁.xCoef e₂.xCoef := by
  rfl

@[simp] theorem yCoef_xor [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β) :
    (e₁.xor e₂).yCoef = symmDiff e₁.yCoef e₂.yCoef := by
  rfl

@[simp] theorem rhs_xor [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β) :
    (e₁.xor e₂).rhs = (e₁.rhs ^^ e₂.rhs) := by
  rfl

theorem xor_assoc [DecidableEq α] [DecidableEq β] (e₁ e₂ e₃ : LinEq α β) :
    (e₁.xor e₂).xor e₃ = e₁.xor (e₂.xor e₃) := by
  cases e₁; cases e₂; cases e₃
  simp only [xor, mk.injEq]
  exact ⟨symmDiff_assoc _ _ _, symmDiff_assoc _ _ _, Bool.xor_assoc _ _ _⟩

theorem xor_comm [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β) :
    e₁.xor e₂ = e₂.xor e₁ := by
  cases e₁; cases e₂
  simp only [xor, mk.injEq]
  exact ⟨symmDiff_comm _ _, symmDiff_comm _ _, Bool.xor_comm _ _⟩

instance [DecidableEq α] [DecidableEq β] : Std.Associative (LinEq.xor (α := α) (β := β)) :=
  ⟨LinEq.xor_assoc⟩

instance [DecidableEq α] [DecidableEq β] : Std.Commutative (LinEq.xor (α := α) (β := β)) :=
  ⟨LinEq.xor_comm⟩

theorem eval_xor [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β)
    (x : α → Bool) (y : β → Bool) :
    (e₁.xor e₂).eval x y = (e₁.eval x y ^^ e₂.eval x y) := by
  simp only [eval, xor, Cslib.parityOn_symmDiff]
  cases Cslib.parityOn e₁.xCoef x <;> cases Cslib.parityOn e₂.xCoef x <;>
    cases Cslib.parityOn e₁.yCoef y <;> cases Cslib.parityOn e₂.yCoef y <;> rfl

theorem eval_xor_rhs_eq [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β)
    (x : α → Bool) (y : β → Bool) (h₂ : e₂.Satisfies x y) :
    ((e₁.xor e₂).eval x y ^^ (e₁.xor e₂).rhs) = (e₁.eval x y ^^ e₁.rhs) := by
  rw [eval_xor, rhs_xor, h₂]
  cases e₁.eval x y <;> cases e₁.rhs <;> cases e₂.rhs <;> rfl

theorem satisfies_xor_iff [DecidableEq α] [DecidableEq β] (e₁ e₂ : LinEq α β)
    (x : α → Bool) (y : β → Bool) (h₂ : e₂.Satisfies x y) :
    (e₁.xor e₂).Satisfies x y ↔ e₁.Satisfies x y := by
  rw [Satisfies] at h₂
  simp only [Satisfies, eval_xor, rhs_xor, h₂]
  cases e₁.eval x y <;> cases e₁.rhs <;> cases e₂.rhs <;> decide

/-- A single-variable `y`-equation `y b = c`. -/
def singleY (b : β) (c : Bool) : LinEq α β :=
  ⟨∅, {b}, c⟩

@[simp] theorem xCoef_singleY (b : β) (c : Bool) :
    (singleY (α := α) b c).xCoef = ∅ := by rfl

@[simp] theorem yCoef_singleY (b : β) (c : Bool) :
    (singleY (α := α) b c).yCoef = {b} := by rfl

@[simp] theorem rhs_singleY (b : β) (c : Bool) :
    (singleY (α := α) b c).rhs = c := by rfl

theorem satisfies_singleY (b : β) (c : Bool) (x : α → Bool) (y : β → Bool) :
    (singleY (α := α) b c).Satisfies x y ↔ y b = c := by
  simp [Satisfies, eval, singleY]

/-- A pure `y`-parity equation `parityOn S y = c`. -/
def pureY (S : Finset β) (c : Bool) : LinEq α β :=
  ⟨∅, S, c⟩

@[simp] theorem xCoef_pureY (S : Finset β) (c : Bool) :
    (pureY (α := α) S c).xCoef = ∅ := by rfl

@[simp] theorem yCoef_pureY (S : Finset β) (c : Bool) :
    (pureY (α := α) S c).yCoef = S := by rfl

@[simp] theorem rhs_pureY (S : Finset β) (c : Bool) :
    (pureY (α := α) S c).rhs = c := by rfl

theorem satisfies_pureY (S : Finset β) (c : Bool) (x : α → Bool) (y : β → Bool) :
    (pureY (α := α) S c).Satisfies x y ↔ Cslib.parityOn S y = c := by
  simp [Satisfies, eval, pureY]

end LinEq

/-! ### Row-reduced systems of linear equations over `𝔽₂` -/

/-- A row-reduced system of `𝔽₂`-linear equations `LinEq α β` pivoted on `pivots : Finset β`:
each pivot `p ∈ pivots` appears in `(row p).yCoef` and in no other `(row q).yCoef`
(`q ∈ pivots`). -/
structure RowReducedSystem (α β : Type*) [DecidableEq α] [DecidableEq β] where
  /-- Set of pivot `y`-variables. -/
  pivots : Finset β
  /-- The row associated to each pivot variable. -/
  row : β → LinEq α β
  /-- Each pivot appears in its own row. -/
  pivot_mem : ∀ p ∈ pivots, p ∈ (row p).yCoef
  /-- Each pivot appears in no other active row. -/
  pivot_unique : ∀ p ∈ pivots, ∀ q ∈ pivots, q ∈ (row p).yCoef → q = p

namespace RowReducedSystem

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The empty row-reduced system (no equations, no pivots). -/
def empty : RowReducedSystem α β where
  pivots := ∅
  row := fun _ => ⟨∅, ∅, false⟩
  pivot_mem := fun _ h => absurd h (Finset.notMem_empty _)
  pivot_unique := fun _ h => absurd h (Finset.notMem_empty _)

@[simp] theorem pivots_empty : (empty (α := α) (β := β)).pivots = ∅ := by rfl

/-- Input `(x, y)` satisfies `E` if it satisfies every pivot row of `E`. -/
def Satisfies (E : RowReducedSystem α β) (x : α → Bool) (y : β → Bool) : Prop :=
  ∀ p ∈ E.pivots, (E.row p).Satisfies x y

instance (E : RowReducedSystem α β) (x : α → Bool) (y : β → Bool) :
    Decidable (E.Satisfies x y) :=
  inferInstanceAs (Decidable (∀ p ∈ E.pivots, (E.row p).Satisfies x y))

@[simp] theorem satisfies_empty (x : α → Bool) (y : β → Bool) :
    (empty (α := α) (β := β)).Satisfies x y :=
  fun _ h => absurd h (Finset.notMem_empty _)

/-- The `y`-coefficient matrix of a `RowReducedSystem` is row-reduced (Definition 2.5). -/
theorem isRowReduced_matrix (E : RowReducedSystem α β) :
    IsRowReduced (fun (p : E.pivots) (b : β) => decide (b ∈ (E.row p.1).yCoef)) := by
  intro p
  refine ⟨p.1, by simp [E.pivot_mem p.1 p.2], fun q hqp => ?_⟩
  rw [decide_eq_false_iff_not]
  intro hmem
  exact hqp (Subtype.ext (E.pivot_unique q.1 q.2 p.1 p.2 hmem).symm)

/-! #### Gaussian reduction against a row-reduced system -/

/-- Auxiliary fold: XOR `e` with `E.row p` for all `p ∈ s`. -/
private def foldXor (E : RowReducedSystem α β) (s : Finset β) (e : LinEq α β) : LinEq α β :=
  s.fold LinEq.xor e E.row

private theorem foldXor_empty (E : RowReducedSystem α β) (e : LinEq α β) :
    foldXor E ∅ e = e := by
  simp [foldXor]

/-- Membership of an existing pivot `q ∈ E.pivots` in `(foldXor E s e).yCoef`. -/
private theorem mem_yCoef_foldXor (E : RowReducedSystem α β) {s : Finset β}
    (hs : s ⊆ E.pivots) (e : LinEq α β) {q : β} (hq : q ∈ E.pivots) :
    q ∈ (foldXor E s e).yCoef ↔ ((q ∈ s) ≠ (q ∈ e.yCoef)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [foldXor]
  | @insert p s hp ih =>
    have hpE : p ∈ E.pivots := hs (Finset.mem_insert_self p s)
    have hsE : s ⊆ E.pivots := fun r hr => hs (Finset.mem_insert_of_mem hr)
    have hfold : foldXor E (insert p s) e = (E.row p).xor (foldXor E s e) := by
      simp [foldXor, Finset.fold_insert hp]
    rw [hfold, LinEq.yCoef_xor, Finset.mem_symmDiff]
    have hqp : q ∈ (E.row p).yCoef ↔ q = p :=
      ⟨E.pivot_unique p hpE q hq, fun h => h ▸ E.pivot_mem p hpE⟩
    have ih' := ih hsE
    by_cases hqp' : q = p
    · subst hqp'
      simp [hqp, hp, ih']
    · simp [hqp, hqp', Finset.mem_insert, ih']

private theorem eval_foldXor_of_satisfies (E : RowReducedSystem α β) {s : Finset β}
    (hs : s ⊆ E.pivots) (e : LinEq α β) {x : α → Bool} {y : β → Bool}
    (hE : E.Satisfies x y) :
    ((foldXor E s e).eval x y ^^ (foldXor E s e).rhs) = (e.eval x y ^^ e.rhs) := by
  induction s using Finset.induction_on with
  | empty => simp [foldXor]
  | @insert p s hp ih =>
    have hpE : p ∈ E.pivots := hs (Finset.mem_insert_self p s)
    have hsE : s ⊆ E.pivots := fun r hr => hs (Finset.mem_insert_of_mem hr)
    have hfold : foldXor E (insert p s) e = (foldXor E s e).xor (E.row p) := by
      simp [foldXor, Finset.fold_insert hp, LinEq.xor_comm]
    rw [hfold, LinEq.eval_xor_rhs_eq _ _ x y (hE p hpE), ih hsE]

private theorem yCoef_foldXor_neg (E : RowReducedSystem α β) (s : Finset β) (e : LinEq α β) :
    (foldXor E s e.neg).yCoef = (foldXor E s e).yCoef := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert p s hp ih =>
    have h1 : foldXor E (insert p s) e.neg = (E.row p).xor (foldXor E s e.neg) := by
      simp [foldXor, Finset.fold_insert hp]
    have h2 : foldXor E (insert p s) e = (E.row p).xor (foldXor E s e) := by
      simp [foldXor, Finset.fold_insert hp]
    rw [h1, h2, LinEq.yCoef_xor, LinEq.yCoef_xor, ih]

/-- Reduce a linear equation `e` against `E` by XORing out every pivot row of `E` whose pivot
appears in `e.yCoef`. -/
def reduce (E : RowReducedSystem α β) (e : LinEq α β) : LinEq α β :=
  foldXor E (E.pivots.filter (· ∈ e.yCoef)) e

/-- After reducing `e` against `E`, no pivot of `E` appears in `(E.reduce e).yCoef`. -/
theorem not_mem_yCoef_reduce (E : RowReducedSystem α β) (e : LinEq α β) {q : β}
    (hq : q ∈ E.pivots) : q ∉ (E.reduce e).yCoef := by
  rw [reduce, mem_yCoef_foldXor E (Finset.filter_subset _ _) e hq]
  simp [hq]

/-- Reduction does not depend on `e.rhs` for the `y`-coefficients. -/
@[simp] theorem yCoef_reduce_neg (E : RowReducedSystem α β) (e : LinEq α β) :
    (E.reduce e.neg).yCoef = (E.reduce e).yCoef := by
  simp only [reduce, LinEq.neg]
  exact yCoef_foldXor_neg E _ e

/-- On any solution of `E`, reducing `e` preserves the residual `eval ^^ rhs`. -/
theorem eval_reduce_xor_rhs (E : RowReducedSystem α β) (e : LinEq α β)
    {x : α → Bool} {y : β → Bool} (hE : E.Satisfies x y) :
    ((E.reduce e).eval x y ^^ (E.reduce e).rhs) = (e.eval x y ^^ e.rhs) :=
  eval_foldXor_of_satisfies E (Finset.filter_subset _ _) e hE

/-- On any solution of `E`, `E.reduce e` is satisfied iff `e` is satisfied. -/
theorem satisfies_reduce_iff (E : RowReducedSystem α β) (e : LinEq α β)
    {x : α → Bool} {y : β → Bool} (hE : E.Satisfies x y) :
    (E.reduce e).Satisfies x y ↔ e.Satisfies x y := by
  have h := eval_reduce_xor_rhs E e hE
  simp only [LinEq.Satisfies]
  revert h
  cases (E.reduce e).eval x y <;> cases (E.reduce e).rhs <;>
    cases e.eval x y <;> cases e.rhs <;> decide

/-- If `(E.reduce e).yCoef = ∅`, then on every solution `(x, y)` of `E`, `e.eval x y` depends only
on `x` (explicitly, `e.eval x y = parityOn (E.reduce e).xCoef x ^^ (E.reduce e).rhs ^^ e.rhs`). -/
theorem eval_eq_of_yCoef_reduce_eq_empty (E : RowReducedSystem α β) (e : LinEq α β)
    (hempty : (E.reduce e).yCoef = ∅) {x : α → Bool} {y : β → Bool} (hE : E.Satisfies x y) :
    e.eval x y = (Cslib.parityOn (E.reduce e).xCoef x ^^ (E.reduce e).rhs ^^ e.rhs) := by
  have h := eval_reduce_xor_rhs E e hE
  rw [LinEq.eval, hempty, Cslib.parityOn_empty, Bool.xor_false] at h
  revert h
  cases Cslib.parityOn (E.reduce e).xCoef x <;> cases (E.reduce e).rhs <;>
    cases e.eval x y <;> cases e.rhs <;> decide

/-- Reducing a single-variable equation `y b = c` for a non-pivot `b ∉ E.pivots` leaves it
unchanged. -/
theorem reduce_singleY_of_not_mem (E : RowReducedSystem α β) {b : β} (hb : b ∉ E.pivots)
    (c : Bool) : E.reduce (LinEq.singleY b c) = LinEq.singleY b c := by
  have hfilt : E.pivots.filter (· ∈ (LinEq.singleY (α := α) b c).yCoef) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hmem
    simp only [LinEq.singleY, Finset.mem_singleton] at hmem
    exact hb (hmem ▸ hp)
  rw [reduce, hfilt, foldXor_empty]

/-! #### Pivot insertion preserving row-reduced form -/

/-- Insert a non-redundant equation `e` into `E` using any pivot `p ∈ (E.reduce e).yCoef`,
eliminating `p` from all existing rows of `E`. -/
def insertEq (E : RowReducedSystem α β) (e : LinEq α β) (p : β)
    (hp : p ∈ (E.reduce e).yCoef) : RowReducedSystem α β where
  pivots := insert p E.pivots
  row q :=
    if q = p then E.reduce e
    else if p ∈ (E.row q).yCoef then (E.row q).xor (E.reduce e)
    else E.row q
  pivot_mem q hq := by
    rcases Finset.mem_insert.1 hq with rfl | hqE
    · simpa using hp
    · have hqp : q ≠ p := fun h => E.not_mem_yCoef_reduce e hqE (h ▸ hp)
      have hq_not_red : q ∉ (E.reduce e).yCoef := E.not_mem_yCoef_reduce e hqE
      have hq_row : q ∈ (E.row q).yCoef := E.pivot_mem q hqE
      simp only [hqp, ↓reduceIte]
      split_ifs
      · rw [LinEq.yCoef_xor, Finset.mem_symmDiff]
        exact Or.inl ⟨hq_row, hq_not_red⟩
      · exact hq_row
  pivot_unique q hq r hr hmem := by
    rcases Finset.mem_insert.1 hq with rfl | hqE
    · simp only [↓reduceIte] at hmem
      rcases Finset.mem_insert.1 hr with rfl | hrE
      · rfl
      · exact absurd hmem (E.not_mem_yCoef_reduce e hrE)
    · have hqp : q ≠ p := fun h => E.not_mem_yCoef_reduce e hqE (h ▸ hp)
      simp only [hqp, ↓reduceIte] at hmem
      rcases Finset.mem_insert.1 hr with rfl | hrE
      · split_ifs at hmem with hpq
        · rw [LinEq.yCoef_xor, Finset.mem_symmDiff] at hmem
          rcases hmem with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact absurd hp hnot
          · exact absurd hpq hnot
        · exact absurd hmem hpq
      · have hr_not_red : r ∉ (E.reduce e).yCoef := E.not_mem_yCoef_reduce e hrE
        have hr_row : r ∈ (E.row q).yCoef := by
          split_ifs at hmem
          · rw [LinEq.yCoef_xor, Finset.mem_symmDiff] at hmem
            rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exact absurd h1 hr_not_red
          · exact hmem
        exact E.pivot_unique q hqE r hrE hr_row

/-- The new pivot `p ∈ (E.reduce e).yCoef` is fresh (`p ∉ E.pivots`). -/
theorem not_mem_pivots_of_mem_yCoef_reduce (E : RowReducedSystem α β) (e : LinEq α β) {p : β}
    (hp : p ∈ (E.reduce e).yCoef) : p ∉ E.pivots :=
  fun h => E.not_mem_yCoef_reduce e h hp

/-- The pivots of `E.insertEq e p hp` are `insert p E.pivots`. -/
@[simp] theorem pivots_insertEq (E : RowReducedSystem α β) (e : LinEq α β) (p : β)
    (hp : p ∈ (E.reduce e).yCoef) :
    (E.insertEq e p hp).pivots = insert p E.pivots := by
  rfl

/-- `insertEq` increases the number of pivots by exactly `1`. -/
theorem card_pivots_insertEq (E : RowReducedSystem α β) (e : LinEq α β) (p : β)
    (hp : p ∈ (E.reduce e).yCoef) :
    (E.insertEq e p hp).pivots.card = E.pivots.card + 1 :=
  Finset.card_insert_of_notMem (E.not_mem_pivots_of_mem_yCoef_reduce e hp)

/-- `E.pivots` is a subset of `(E.insertEq e p hp).pivots`. -/
theorem pivots_subset_insertEq (E : RowReducedSystem α β) (e : LinEq α β) (p : β)
    (hp : p ∈ (E.reduce e).yCoef) :
    E.pivots ⊆ (E.insertEq e p hp).pivots :=
  Finset.subset_insert p E.pivots

/-- Inserting `e` conjoins `e.Satisfies x y` to `E.Satisfies x y`. -/
theorem satisfies_insertEq_iff (E : RowReducedSystem α β) (e : LinEq α β) (p : β)
    (hp : p ∈ (E.reduce e).yCoef) (x : α → Bool) (y : β → Bool) :
    (E.insertEq e p hp).Satisfies x y ↔ E.Satisfies x y ∧ e.Satisfies x y := by
  constructor
  · intro h
    have hred : (E.reduce e).Satisfies x y := by
      have hp' := h p (Finset.mem_insert_self p E.pivots)
      simpa [insertEq] using hp'
    have hE : E.Satisfies x y := by
      intro q hq
      have hqp : q ≠ p := fun hEq => E.not_mem_pivots_of_mem_yCoef_reduce e hp (hEq ▸ hq)
      have hq' := h q (Finset.mem_insert_of_mem hq)
      simp only [insertEq, hqp, ↓reduceIte] at hq'
      split_ifs at hq'
      · exact (LinEq.satisfies_xor_iff (E.row q) (E.reduce e) x y hred).1 hq'
      · exact hq'
    exact ⟨hE, (E.satisfies_reduce_iff e hE).1 hred⟩
  · rintro ⟨hE, he⟩
    have hred : (E.reduce e).Satisfies x y := (E.satisfies_reduce_iff e hE).2 he
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hqE
    · simpa [insertEq] using hred
    · have hqp : q ≠ p := fun hEq => E.not_mem_pivots_of_mem_yCoef_reduce e hp (hEq ▸ hqE)
      simp only [insertEq, hqp, ↓reduceIte]
      split_ifs
      · exact (LinEq.satisfies_xor_iff (E.row q) (E.reduce e) x y hred).2 (hE q hqE)
      · exact hE q hqE

/-! #### Unique extension and exact solution counting -/

/-- Given `x : α → Bool` and an assignment `y_free : β → Bool` on the non-pivot coordinates,
uniquely solve for the pivot coordinates so that `E` is satisfied. -/
def extend (E : RowReducedSystem α β) (x : α → Bool) (y_free : β → Bool) : β → Bool :=
  fun b =>
    if b ∈ E.pivots then
      Cslib.parityOn (E.row b).xCoef x ^^
        Cslib.parityOn ((E.row b).yCoef.erase b) y_free ^^ (E.row b).rhs
    else
      y_free b

/-- `E.extend` preserves every non-pivot coordinate. -/
theorem extend_eq_of_not_mem (E : RowReducedSystem α β) (x : α → Bool) (y_free : β → Bool)
    {b : β} (hb : b ∉ E.pivots) : E.extend x y_free b = y_free b := by
  simp [extend, hb]

/-- `E.extend x y_free` always satisfies `E` at `x`. -/
theorem satisfies_extend (E : RowReducedSystem α β) (x : α → Bool) (y_free : β → Bool) :
    E.Satisfies x (E.extend x y_free) := by
  intro p hp
  rw [LinEq.Satisfies, LinEq.eval, Cslib.parityOn_eq_xor_erase (E.pivot_mem p hp)]
  have hcongr : Cslib.parityOn ((E.row p).yCoef.erase p) (E.extend x y_free) =
      Cslib.parityOn ((E.row p).yCoef.erase p) y_free := by
    refine Cslib.parityOn_congr fun q hq => ?_
    have hq_not_piv : q ∉ E.pivots := fun hqP =>
      (Finset.mem_erase.1 hq).1 (E.pivot_unique p hp q hqP (Finset.mem_erase.1 hq).2)
    exact E.extend_eq_of_not_mem x y_free hq_not_piv
  rw [hcongr]
  simp only [extend, hp, ↓reduceIte]
  cases Cslib.parityOn (E.row p).xCoef x <;>
    cases Cslib.parityOn ((E.row p).yCoef.erase p) y_free <;>
    cases (E.row p).rhs <;> rfl

/-- Any solution `y` of `E` at `x` equals `E.extend x y`. -/
theorem eq_extend_of_satisfies (E : RowReducedSystem α β) {x : α → Bool} {y : β → Bool}
    (hE : E.Satisfies x y) : y = E.extend x y := by
  funext b
  by_cases hb : b ∈ E.pivots
  · have hsat := hE b hb
    rw [LinEq.Satisfies, LinEq.eval, Cslib.parityOn_eq_xor_erase (E.pivot_mem b hb)] at hsat
    simp only [extend, hb, ↓reduceIte]
    revert hsat
    cases Cslib.parityOn (E.row b).xCoef x <;>
      cases y b <;>
      cases Cslib.parityOn ((E.row b).yCoef.erase b) y <;>
      cases (E.row b).rhs <;> decide
  · simp [extend, hb]

/-- `E.extend x y₁` and `E.extend x y₂` agree whenever `y₁` and `y₂` agree outside `E.pivots`. -/
theorem extend_congr (E : RowReducedSystem α β) (x : α → Bool) {y₁ y₂ : β → Bool}
    (h : ∀ b ∉ E.pivots, y₁ b = y₂ b) : E.extend x y₁ = E.extend x y₂ := by
  funext b
  by_cases hb : b ∈ E.pivots
  · simp only [extend, hb, ↓reduceIte]
    have hpar : Cslib.parityOn ((E.row b).yCoef.erase b) y₁ =
        Cslib.parityOn ((E.row b).yCoef.erase b) y₂ := by
      refine Cslib.parityOn_congr fun q hq => h q fun hqP =>
        (Finset.mem_erase.1 hq).1 (E.pivot_unique b hb q hqP (Finset.mem_erase.1 hq).2)
    rw [hpar]
  · simp [extend, hb, h b hb]

/-- **Unique extension property**: for every `x : α → Bool` and every assignment `y_free` on
`E.pivotsᶜ`, there exists a unique `y : β → Bool` satisfying `E` at `x` and agreeing with `y_free`
outside `E.pivots`. -/
theorem existsUnique_satisfies_of_free (E : RowReducedSystem α β) (x : α → Bool)
    (y_free : β → Bool) :
    ∃! y : β → Bool, E.Satisfies x y ∧ ∀ b ∉ E.pivots, y b = y_free b := by
  refine ⟨E.extend x y_free, ⟨E.satisfies_extend x y_free, fun b hb =>
    E.extend_eq_of_not_mem x y_free hb⟩, ?_⟩
  rintro y ⟨hE, hagree⟩
  rw [E.eq_extend_of_satisfies hE]
  exact E.extend_congr x hagree

/-- For any fixed `x : α → Bool`, the set of solutions `y : β → Bool` to `E` has exact cardinality
`2 ^ (Fintype.card β - E.pivots.card)`. -/
theorem card_solutionSet [Fintype β] (E : RowReducedSystem α β) (x : α → Bool) :
    (Finset.univ.filter fun y : β → Bool => E.Satisfies x y).card =
      2 ^ (Fintype.card β - E.pivots.card) := by
  let e : {y : β → Bool // E.Satisfies x y} ≃ ({b : β // b ∉ E.pivots} → Bool) :=
    { toFun := fun ⟨y, _⟩ ⟨b, _⟩ => y b
      invFun := fun f =>
        ⟨E.extend x (fun b => if h : b ∈ E.pivots then false else f ⟨b, h⟩),
          E.satisfies_extend x _⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        dsimp only
        exact (E.extend_congr x fun b hb => by simp [hb]).trans
          (E.eq_extend_of_satisfies hy).symm
      right_inv := fun f => by
        funext ⟨b, hb⟩
        simp [E.extend_eq_of_not_mem x _ hb, hb] }
  have hfree : Fintype.card {b : β // b ∉ E.pivots} = Fintype.card β - E.pivots.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hfree]

/-- Adding a list of consistent equations to `E` (all satisfied by some common `y₀` satisfying `E`)
produces a row-reduced system `E'` whose solution set at `x` is the exact intersection with the
list, and whose pivot set extends `E.pivots`. -/
theorem insertConsistentList (E : RowReducedSystem α β) (x : α → Bool)
    (L : List (LinEq α β)) {y₀ : β → Bool}
    (hE₀ : E.Satisfies x y₀) (hL₀ : ∀ e ∈ L, e.Satisfies x y₀) :
    ∃ E' : RowReducedSystem α β,
      E.pivots ⊆ E'.pivots ∧
      ∀ y : β → Bool, E'.Satisfies x y ↔ E.Satisfies x y ∧ ∀ e ∈ L, e.Satisfies x y := by
  induction L generalizing E with
  | nil =>
    exact ⟨E, Finset.Subset.refl _, fun y => by simp⟩
  | cons e L ih =>
    have he₀ : e.Satisfies x y₀ := hL₀ e (List.mem_cons_self ..)
    have hL₀' : ∀ e' ∈ L, e'.Satisfies x y₀ := fun e' he' => hL₀ e' (List.mem_cons_of_mem _ he')
    by_cases hne : (E.reduce e).yCoef.Nonempty
    · obtain ⟨p, hp⟩ := hne
      let E₁ := E.insertEq e p hp
      have hE₁₀ : E₁.Satisfies x y₀ := (E.satisfies_insertEq_iff e p hp x y₀).2 ⟨hE₀, he₀⟩
      obtain ⟨E', hsub, hiff⟩ := ih E₁ hE₁₀ hL₀'
      refine ⟨E', (E.pivots_subset_insertEq e p hp).trans hsub, fun y => ?_⟩
      rw [hiff, E.satisfies_insertEq_iff]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have himp : ∀ y : β → Bool, E.Satisfies x y → e.Satisfies x y := by
        intro y hEy
        have h1 := E.eval_eq_of_yCoef_reduce_eq_empty e hne hE₀
        have h2 := E.eval_eq_of_yCoef_reduce_eq_empty e hne hEy
        rw [LinEq.Satisfies] at he₀ ⊢
        rw [h2, ← h1, he₀]
      obtain ⟨E', hsub, hiff⟩ := ih E hE₀ hL₀'
      refine ⟨E', hsub, fun y => ?_⟩
      rw [hiff]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨hEy, hLy⟩ => ⟨hEy, himp y hEy, hLy⟩, fun ⟨hEy, _, hLy⟩ => ⟨hEy, hLy⟩⟩

end RowReducedSystem

end

end Papers.lipics_itcs_2023_14
