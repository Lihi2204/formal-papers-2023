module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca,
   Florian Fontan, Yan Gerard, Aldo Gonzalez-Lorenzo, Pascal Lafourcade, Luc Libralesso,
   Benjamin Momège, Jack Spalding-Jamieson, Brandon Zhang, Da Wei Zheng, "Conflict Optimization
   for Binary CSP Applied to Minimum Partition into Plane Subgraphs and Graph Coloring",
   arXiv:2303.09632, https://arxiv.org/abs/2303.09632. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Binary Constraint Satisfaction Problems and Conflict Optimization

Formalizes the general binary constraint satisfaction problem (Binary CSP) framework, valid
partial evaluations, conflict sets $K(i, x)$, weighted conflict minimization, stateful conflict
optimization traces with unassignment counters $q(j)$, and the graph coloring and coordinated
motion planning instantiations from `arXiv:2303.09632` (Section 1, lines 136–155).

## Main definitions

* `Papers.arxiv_2303_09632.BinaryCSP`: a binary CSP $(X, \mathcal{D}, \mathcal{R})$ with
  variable index type `ι`, per-variable domains `D : ι → Type*`, and symmetric binary
  compatibility constraints `allows`.
* `Papers.arxiv_2303_09632.BinaryCSP.IsValidTotal` and
  `Papers.arxiv_2303_09632.BinaryCSP.IsValidPartial`: validity of total and partial
  evaluations (constraints involving non-evaluated variables hold by default).
* `Papers.arxiv_2303_09632.BinaryCSP.conflictSet`, `conflictFinset`, and `conflictWeight`:
  the set $K(i, x)$ of currently evaluated variables conflicting with $x_i = x$ and its weighted
  sum $\sum_{j \in K(i, x)} w(j)$.
* `Papers.arxiv_2303_09632.BinaryCSP.assignAndUnassign` and
  `Papers.arxiv_2303_09632.CSPOptimizerState`: one step and multi-step execution of the
  conflict optimizer maintaining both validity and unassignment counts $q(j)$.
* `Papers.arxiv_2303_09632.coloringCSP` and `Papers.arxiv_2303_09632.motionPlanningCSP`:
  Binary CSP encodings of graph coloring and low-makespan coordinated motion planning.

## Main results

* `Papers.arxiv_2303_09632.BinaryCSP.isValidPartial_assignAndUnassign`: assigning $x_i = x$
  and unassigning $K(i, x)$ preserves partial-evaluation validity.
* `Papers.arxiv_2303_09632.BinaryCSP.card_unevaluatedFinset_assignAndUnassign_of_conflictEmpty`:
  assigning a conflict-free value strictly decreases $|S|$ by `1`.
* `Papers.arxiv_2303_09632.BinaryCSP.conflictFinset_eq_empty_of_isMinConflictValue`: under
  strictly positive weights, minimizing conflict weight selects a conflict-free value whenever
  one exists.
* `Papers.arxiv_2303_09632.CSPOptimizerState.isValidTotal_run_of_unevaluatedEmpty`: any conflict
  optimizer run terminating with $S = \emptyset$ yields a valid total CSP solution.
* `Papers.arxiv_2303_09632.coloringCSPValidTotalEquiv`: valid total evaluations of
  `coloringCSP G α` correspond bijectively to `G.Coloring α`.
-/

public section

namespace Papers.arxiv_2303_09632

universe u v

/-- A binary constraint satisfaction problem (Binary CSP) (`main.tex:136-142`): variables indexed
by `ι`, per-variable domains `D : ι → Type v`, and symmetric binary constraints `allows i j x y`
specifying whether assigning `x_i = x` and `x_j = y` simultaneously satisfies the constraint
between distinct variables `i` and `j`. -/
@[ext]
structure BinaryCSP (ι : Type u) (D : ι → Type v) where
  /-- Binary compatibility relation between values of variables `i` and `j`. -/
  allows : ∀ i j : ι, D i → D j → Prop
  /-- Binary constraints are symmetric in the pair of assignments. -/
  allows_symm : ∀ ⦃i j : ι⦄ ⦃x : D i⦄ ⦃y : D j⦄, allows i j x y → allows j i y x

section Evaluations

variable {ι : Type u} {D : ι → Type v}

/-- The set $S$ of non-evaluated variables of a partial evaluation `a` (`main.tex:142,144`). -/
def unevaluatedSet (a : ∀ i : ι, Option (D i)) : Set ι :=
  {i | a i = none}

/-- Membership in `unevaluatedSet`. -/
@[simp]
theorem mem_unevaluatedSet (a : ∀ i : ι, Option (D i)) (i : ι) :
    i ∈ unevaluatedSet a ↔ a i = none :=
  Iff.rfl

/-- The finset $S$ of non-evaluated variables of a partial evaluation on a finite variable set. -/
def unevaluatedFinset [Fintype ι] (a : ∀ i : ι, Option (D i)) : Finset ι :=
  Finset.univ.filter fun i ↦ (a i).isNone

/-- Membership in `unevaluatedFinset`. -/
@[simp]
theorem mem_unevaluatedFinset [Fintype ι] (a : ∀ i : ι, Option (D i)) (i : ι) :
    i ∈ unevaluatedFinset a ↔ a i = none := by
  simp [unevaluatedFinset, Option.isNone_iff_eq_none]

/-- Coercion of `unevaluatedFinset` to `Set ι` equals `unevaluatedSet`. -/
@[simp]
theorem coe_unevaluatedFinset [Fintype ι] (a : ∀ i : ι, Option (D i)) :
    (unevaluatedFinset a : Set ι) = unevaluatedSet a := by
  ext i
  simp

/-- A total evaluation `a : ∀ i, D i` satisfies a binary CSP `P` iff every pair of distinct
variables satisfies `P.allows` (`main.tex:142`). -/
def BinaryCSP.IsValidTotal (P : BinaryCSP ι D) (a : ∀ i : ι, D i) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → P.allows i j (a i) (a j)

/-- A partial evaluation `a : ∀ i, Option (D i)` satisfies a binary CSP `P` iff every pair of
distinct evaluated variables satisfies `P.allows`; constraints involving non-evaluated variables
are satisfied by default (`main.tex:142`). -/
def BinaryCSP.IsValidPartial (P : BinaryCSP ι D) (a : ∀ i : ι, Option (D i)) : Prop :=
  ∀ ⦃i j : ι⦄ ⦃x : D i⦄ ⦃y : D j⦄, i ≠ j → a i = some x → a j = some y → P.allows i j x y

/-- Characterization of `BinaryCSP.IsValidPartial`. -/
theorem BinaryCSP.isValidPartial_iff (P : BinaryCSP ι D) (a : ∀ i : ι, Option (D i)) :
    P.IsValidPartial a ↔
      ∀ ⦃i j : ι⦄ ⦃x : D i⦄ ⦃y : D j⦄, i ≠ j → a i = some x → a j = some y → P.allows i j x y :=
  Iff.rfl

/-- The empty partial evaluation (all variables non-evaluated) is always valid. -/
theorem BinaryCSP.isValidPartial_empty (P : BinaryCSP ι D) :
    P.IsValidPartial (fun _ ↦ none) :=
  fun _ _ _ _ _ h _ ↦ nomatch h

/-- Viewing a valid total evaluation as a partial evaluation yields a valid partial evaluation
with empty non-evaluated set. -/
theorem BinaryCSP.isValidPartial_some {P : BinaryCSP ι D} {a : ∀ i : ι, D i}
    (h : P.IsValidTotal a) :
    P.IsValidPartial (fun i ↦ some (a i)) := by
  intro i j x y hne hx hy
  have hx' : a i = x := Option.some.inj hx
  have hy' : a j = y := Option.some.inj hy
  rw [← hx', ← hy']
  exact h hne

/-- Lifting a partial evaluation whose non-evaluated set `S` is empty to a total evaluation
(`main.tex:144`). -/
def toTotalOfUnevaluatedEmpty (a : ∀ i : ι, Option (D i)) (hempty : unevaluatedSet a = ∅) :
    ∀ i : ι, D i :=
  fun i ↦ (a i).get (by
    rw [Option.isSome_iff_ne_none]
    intro hnone
    have hmem : i ∈ unevaluatedSet a := hnone
    rw [hempty] at hmem
    exact hmem)

/-- Wrapping `toTotalOfUnevaluatedEmpty` back in `some` recovers the partial evaluation `a`. -/
@[simp]
theorem some_toTotalOfUnevaluatedEmpty (a : ∀ i : ι, Option (D i))
    (hempty : unevaluatedSet a = ∅) (i : ι) :
    some (toTotalOfUnevaluatedEmpty a hempty i) = a i := by
  simp [toTotalOfUnevaluatedEmpty]

/-- **Termination soundness of partial evaluations** (`main.tex:144`): a valid partial evaluation
with empty non-evaluated set `S = ∅` induces a valid total solution of the binary CSP. -/
theorem BinaryCSP.isValidTotal_toTotalOfUnevaluatedEmpty {P : BinaryCSP ι D}
    {a : ∀ i : ι, Option (D i)} (hval : P.IsValidPartial a) (hempty : unevaluatedSet a = ∅) :
    P.IsValidTotal (toTotalOfUnevaluatedEmpty a hempty) := by
  intro i j hne
  exact hval hne (some_toTotalOfUnevaluatedEmpty a hempty i).symm
    (some_toTotalOfUnevaluatedEmpty a hempty j).symm

end Evaluations

section ConflictStep

variable {ι : Type u} {D : ι → Type v}

/-- The conflict set $K(i, x)$ of currently evaluated variables (other than $x_i$) that violate
a binary constraint with the assignment $x_i = x$ (`main.tex:144`). -/
def BinaryCSP.conflictSet (P : BinaryCSP ι D) (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) :
    Set ι :=
  {j | j ≠ i ∧ ∃ y : D j, a j = some y ∧ ¬ P.allows i j x y}

/-- Membership characterization for `BinaryCSP.conflictSet`. -/
theorem BinaryCSP.mem_conflictSet_iff (P : BinaryCSP ι D) (a : ∀ j : ι, Option (D j))
    (i : ι) (x : D i) (j : ι) :
    j ∈ P.conflictSet a i x ↔ j ≠ i ∧ ∃ y : D j, a j = some y ∧ ¬ P.allows i j x y :=
  Iff.rfl

/-- Variable `i` itself never belongs to `K(i, x)`. -/
theorem BinaryCSP.not_mem_conflictSet_self (P : BinaryCSP ι D) (a : ∀ j : ι, Option (D j))
    (i : ι) (x : D i) :
    i ∉ P.conflictSet a i x :=
  fun h ↦ h.1 rfl

/-- Variables in `K(i, x)` are currently evaluated (disjoint from `S`). -/
theorem BinaryCSP.disjoint_conflictSet_unevaluatedSet (P : BinaryCSP ι D)
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) :
    Disjoint (P.conflictSet a i x) (unevaluatedSet a) := by
  rw [Set.disjoint_left]
  rintro j ⟨_, y, hsome, _⟩ hnone
  rw [mem_unevaluatedSet] at hnone
  rw [hnone] at hsome
  cases hsome

/-- Decidable finite conflict set $K(i, x)$ as a `Finset ι`. -/
def BinaryCSP.conflictFinset [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) : Finset ι :=
  Finset.univ.filter fun j ↦
    if j = i then false
    else match a j with
      | none => false
      | some y => decide (¬ P.allows i j x y)

/-- Membership in `BinaryCSP.conflictFinset`. -/
theorem BinaryCSP.mem_conflictFinset_iff [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) (j : ι) :
    j ∈ P.conflictFinset a i x ↔ j ∈ P.conflictSet a i x := by
  simp only [conflictFinset, Finset.mem_filter, Finset.mem_univ, true_and, conflictSet,
    Set.mem_ofPred_eq]
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases haj : a j with
    | none => simp
    | some y => simp

/-- Coercion of `conflictFinset` to `Set ι` equals `conflictSet`. -/
@[simp]
theorem BinaryCSP.coe_conflictFinset [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) :
    (P.conflictFinset a i x : Set ι) = P.conflictSet a i x := by
  ext j
  exact P.mem_conflictFinset_iff a i x j

/-- The conflict weight $\sum_{x_j \in K(i, x)} w(j)$ minimized by the binary CSP conflict
optimizer (`main.tex:145`). -/
def BinaryCSP.conflictWeight [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (w : ι → ℝ) (i : ι) (x : D i) : ℝ :=
  ∑ j ∈ P.conflictFinset a i x, w j

/-- Sum expansion of `BinaryCSP.conflictWeight`. -/
theorem BinaryCSP.conflictWeight_eq_sum [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (w : ι → ℝ) (i : ι) (x : D i) :
    P.conflictWeight a w i x = ∑ j ∈ P.conflictFinset a i x, w j := by
  dsimp [conflictWeight]

/-- Under nonnegative weights, `conflictWeight` is nonnegative. -/
theorem BinaryCSP.conflictWeight_nonneg [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (i : ι) (x : D i) :
    0 ≤ P.conflictWeight a w i x :=
  Finset.sum_nonneg fun j _ ↦ hw j

/-- Under strictly positive weights, `conflictWeight = 0` iff the conflict set $K(i, x)$ is
empty. -/
theorem BinaryCSP.conflictWeight_eq_zero_iff [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) {w : ι → ℝ} (hw : ∀ j, 0 < w j) (i : ι) (x : D i) :
    P.conflictWeight a w i x = 0 ↔ P.conflictFinset a i x = ∅ := by
  rw [conflictWeight, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hw j).le)]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact (hw j).ne' (h j hj)
  · intro hempty j hj
    rw [hempty] at hj
    exact (Finset.notMem_empty j hj).elim

/-- A value `x : D i` is a minimum-conflict choice for variable `i` under weights `w`
(`main.tex:144-146`). -/
def BinaryCSP.IsMinConflictValue [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (w : ι → ℝ) (i : ι) (x : D i) : Prop :=
  ∀ x' : D i, P.conflictWeight a w i x ≤ P.conflictWeight a w i x'

/-- Under strictly positive weights, whenever a conflict-free value $x_0 \in D_i$ exists, any
minimum-conflict choice $x \in D_i$ is itself conflict-free (`main.tex:144-146`). -/
theorem BinaryCSP.conflictFinset_eq_empty_of_isMinConflictValue [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) {w : ι → ℝ} (hw : ∀ j, 0 < w j) (i : ι) {x : D i}
    (hmin : P.IsMinConflictValue a w i x) (hex : ∃ x₀ : D i, P.conflictFinset a i x₀ = ∅) :
    P.conflictFinset a i x = ∅ := by
  rcases hex with ⟨x₀, hx₀⟩
  have hle : P.conflictWeight a w i x ≤ 0 := by
    calc P.conflictWeight a w i x ≤ P.conflictWeight a w i x₀ := hmin x₀
      _ = 0 := (P.conflictWeight_eq_zero_iff a hw i x₀).mpr hx₀
  have hge : 0 ≤ P.conflictWeight a w i x := P.conflictWeight_nonneg a (fun j ↦ (hw j).le) i x
  exact (P.conflictWeight_eq_zero_iff a hw i x).mp (le_antisymm hle hge)

/-- One conflict-optimization update (`main.tex:144-146`): assign $x_i = x$ and unassign every
variable $x_j \in K(i, x)$ whose current assignment conflicts with $x_i = x$. -/
def BinaryCSP.assignAndUnassign [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) : ∀ j : ι, Option (D j) :=
  fun j ↦
    if h : j = i then
      some (h ▸ x)
    else
      match a j with
      | none => none
      | some y => if P.allows i j x y then some y else none

/-- Assigning `x` to `i` sets the `i`-th entry to `some x`. -/
@[simp]
theorem BinaryCSP.assignAndUnassign_self [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) :
    P.assignAndUnassign a i x i = some x := by
  simp [assignAndUnassign]

/-- Value of `assignAndUnassign` at a variable `j ≠ i`. -/
theorem BinaryCSP.assignAndUnassign_of_ne [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) {i j : ι} (hji : j ≠ i) (x : D i) :
    P.assignAndUnassign a i x j =
      match a j with
      | none => none
      | some y => if P.allows i j x y then some y else none := by
  dsimp [assignAndUnassign]
  split_ifs with h
  · exact (hji h).elim
  · rfl

/-- **Validity invariant of the Binary CSP Conflict Optimizer** (`main.tex:142-146`): starting
from any valid partial evaluation `a`, assigning $x_i = x$ and unassigning all variables in
$K(i, x)$ produces a valid partial evaluation. -/
theorem BinaryCSP.isValidPartial_assignAndUnassign [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    {a : ∀ j : ι, Option (D j)} (hval : P.IsValidPartial a) (i : ι) (x : D i) :
    P.IsValidPartial (P.assignAndUnassign a i x) := by
  intro j₁ j₂ y₁ y₂ hne hy₁ hy₂
  by_cases hj₁ : j₁ = i
  · subst hj₁
    rw [assignAndUnassign_self] at hy₁
    have hx : x = y₁ := Option.some.inj hy₁
    subst hx
    rw [assignAndUnassign_of_ne P a hne.symm] at hy₂
    cases haj₂ : a j₂ with
    | none => rw [haj₂] at hy₂; cases hy₂
    | some z₂ =>
      rw [haj₂] at hy₂
      dsimp only at hy₂
      split_ifs at hy₂ with hall
      · have hz : z₂ = y₂ := Option.some.inj hy₂
        rwa [← hz]
  · by_cases hj₂ : j₂ = i
    · subst hj₂
      rw [assignAndUnassign_self] at hy₂
      have hx : x = y₂ := Option.some.inj hy₂
      subst hx
      rw [assignAndUnassign_of_ne P a hj₁] at hy₁
      cases haj₁ : a j₁ with
      | none => rw [haj₁] at hy₁; cases hy₁
      | some z₁ =>
        rw [haj₁] at hy₁
        dsimp only at hy₁
        split_ifs at hy₁ with hall
        · have hz : z₁ = y₁ := Option.some.inj hy₁
          rw [← hz]
          exact P.allows_symm hall
    · rw [assignAndUnassign_of_ne P a hj₁] at hy₁
      rw [assignAndUnassign_of_ne P a hj₂] at hy₂
      cases haj₁ : a j₁ with
      | none => rw [haj₁] at hy₁; cases hy₁
      | some z₁ =>
        cases haj₂ : a j₂ with
        | none => rw [haj₂] at hy₂; cases hy₂
        | some z₂ =>
          rw [haj₁] at hy₁
          rw [haj₂] at hy₂
          dsimp only at hy₁ hy₂
          split_ifs at hy₁ with h₁
          split_ifs at hy₂ with h₂
          have hz₁ : z₁ = y₁ := Option.some.inj hy₁
          have hz₂ : z₂ = y₂ := Option.some.inj hy₂
          rw [← hz₁, ← hz₂]
          exact hval hne haj₁ haj₂

/-- Exact evolution of the non-evaluated set $S$ under one conflict-optimizer step
(`main.tex:144-146`): $i$ is removed from $S$ and $K(i, x)$ is added to $S$. -/
theorem BinaryCSP.unevaluatedSet_assignAndUnassign [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) :
    unevaluatedSet (P.assignAndUnassign a i x) =
      (unevaluatedSet a \ {i}) ∪ P.conflictSet a i x := by
  ext j
  simp only [mem_unevaluatedSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    mem_conflictSet_iff]
  by_cases hji : j = i
  · subst hji
    simp
  · rw [assignAndUnassign_of_ne P a hji]
    cases haj : a j with
    | none => simp [hji]
    | some y =>
      by_cases hall : P.allows i j x y <;> simp [hji, hall]

/-- Finset version of `unevaluatedSet_assignAndUnassign`. -/
theorem BinaryCSP.unevaluatedFinset_assignAndUnassign [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) (i : ι) (x : D i) :
    unevaluatedFinset (P.assignAndUnassign a i x) =
      (unevaluatedFinset a).erase i ∪ P.conflictFinset a i x := by
  ext j
  have h := Set.ext_iff.mp (P.unevaluatedSet_assignAndUnassign a i x) j
  simpa [Finset.mem_erase, BinaryCSP.mem_conflictFinset_iff, and_comm] using h

/-- **Conflict-free progress**: when $i \in S$ and $K(i, x) = \emptyset$, assigning $x_i = x$
strictly decreases the cardinality of the non-evaluated set $S$ by `1` (`main.tex:144`). -/
theorem BinaryCSP.card_unevaluatedFinset_assignAndUnassign_of_conflictEmpty
    [Fintype ι] [DecidableEq ι]
    (P : BinaryCSP ι D) [∀ i j x y, Decidable (P.allows i j x y)]
    (a : ∀ j : ι, Option (D j)) {i : ι} (hi : a i = none) {x : D i}
    (hfree : P.conflictFinset a i x = ∅) :
    (unevaluatedFinset (P.assignAndUnassign a i x)).card + 1 = (unevaluatedFinset a).card := by
  rw [P.unevaluatedFinset_assignAndUnassign a i x, hfree, Finset.union_empty]
  have hmem : i ∈ unevaluatedFinset a := (mem_unevaluatedFinset a i).mpr hi
  exact Finset.card_erase_add_one hmem

/-- State of the Binary CSP conflict optimizer (`main.tex:144-149`), bundling a valid partial
evaluation together with the unassignment counter $q(j)$ recording how many times each variable
$x_j$ became non-evaluated. -/
@[ext]
structure CSPOptimizerState (P : BinaryCSP ι D) where
  /-- Current partial evaluation of the variables. -/
  eval : ∀ i : ι, Option (D i)
  /-- Proof that `eval` satisfies all constraints among evaluated variables. -/
  valid : P.IsValidPartial eval
  /-- Counter `q(j)` recording how many times variable `j` became non-evaluated. -/
  unassignCount : ι → ℕ

/-- Initial conflict-optimizer state with all variables non-evaluated and zero counters. -/
def CSPOptimizerState.empty (P : BinaryCSP ι D) : CSPOptimizerState P where
  eval := fun _ ↦ none
  valid := P.isValidPartial_empty
  unassignCount := fun _ ↦ 0

/-- One transition of the conflict optimizer: assign `x_i = x`, unassign `K(i, x)`, and increment
`q(j)` for every variable `j ∈ K(i, x)` moved back into `S` (`main.tex:144-148`). -/
def CSPOptimizerState.step [Fintype ι] [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    (s : CSPOptimizerState P) (i : ι) (x : D i) : CSPOptimizerState P where
  eval := P.assignAndUnassign s.eval i x
  valid := P.isValidPartial_assignAndUnassign s.valid i x
  unassignCount := fun j ↦
    if j ∈ P.conflictFinset s.eval i x then s.unassignCount j + 1 else s.unassignCount j

/-- The unassignment counter `q(j)` is non-decreasing at every conflict-optimizer step
(`main.tex:148`). -/
theorem CSPOptimizerState.unassignCount_le_step [Fintype ι] [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    (s : CSPOptimizerState P) (i : ι) (x : D i) (j : ι) :
    s.unassignCount j ≤ (s.step i x).unassignCount j := by
  dsimp [CSPOptimizerState.step]
  split_ifs <;> omega

/-- Every variable `j ∈ K(i, x)` moved back to `S` has its unassignment counter `q(j)` strictly
incremented by `1` (`main.tex:148`). -/
theorem CSPOptimizerState.unassignCount_step_of_mem_conflict [Fintype ι] [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    (s : CSPOptimizerState P) (i : ι) (x : D i) {j : ι}
    (hj : j ∈ P.conflictFinset s.eval i x) :
    (s.step i x).unassignCount j = s.unassignCount j + 1 := by
  simp [CSPOptimizerState.step, hj]

/-- Multi-step execution of the conflict optimizer along a sequence of variable-value choices. -/
def CSPOptimizerState.run [Fintype ι] [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    (s : CSPOptimizerState P) : List ((i : ι) × D i) → CSPOptimizerState P
  | [] => s
  | ⟨i, x⟩ :: rest => (s.step i x).run rest

/-- `CSPOptimizerState.run` preserves monotonicity of unassignment counts `q(j)`. -/
theorem CSPOptimizerState.unassignCount_le_run [Fintype ι] [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    (s : CSPOptimizerState P) (moves : List ((i : ι) × D i)) (j : ι) :
    s.unassignCount j ≤ (s.run moves).unassignCount j := by
  induction moves generalizing s with
  | nil => exact le_rfl
  | cons mv rest ih =>
    exact (s.unassignCount_le_step mv.1 mv.2 j).trans (ih (s.step mv.1 mv.2))

/-- **End-to-end soundness of the Binary CSP Conflict Optimizer** (`main.tex:144-146`): whenever
a conflict-optimizer run terminates with empty non-evaluated set `S = ∅`, the resulting state
yields a valid total solution of the Binary CSP `P`. -/
theorem CSPOptimizerState.isValidTotal_run_of_unevaluatedEmpty [Fintype ι] [DecidableEq ι]
    {P : BinaryCSP ι D} [∀ i j x y, Decidable (P.allows i j x y)]
    (s : CSPOptimizerState P) (moves : List ((i : ι) × D i))
    (hempty : unevaluatedSet (s.run moves).eval = ∅) :
    P.IsValidTotal (toTotalOfUnevaluatedEmpty (s.run moves).eval hempty) :=
  P.isValidTotal_toTotalOfUnevaluatedEmpty (s.run moves).valid hempty

end ConflictStep

section Applications

/-- **Graph coloring as a Binary CSP** (`main.tex:153`): variables are vertices `V`, all domains
are the color type `α`, and binary constraints forbid adjacent vertices from receiving the same
color. -/
def coloringCSP {V : Type u} (G : SimpleGraph V) (α : Type v) : BinaryCSP V (fun _ ↦ α) where
  allows u v c₁ c₂ := G.Adj u v → c₁ ≠ c₂
  allows_symm _ _ _ _ h hadj heq := h hadj.symm heq.symm

/-- Adjacency-compatibility characterization of `coloringCSP`. -/
@[simp]
theorem coloringCSP_allows {V : Type u} (G : SimpleGraph V) (α : Type v)
    (u v : V) (c₁ c₂ : α) :
    (coloringCSP G α).allows u v c₁ c₂ ↔ (G.Adj u v → c₁ ≠ c₂) :=
  Iff.rfl

/-- Decidability of binary constraints in `coloringCSP`. -/
instance instDecidableColoringCSPAllows {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type v} [DecidableEq α] (u v : V) (c₁ c₂ : α) :
    Decidable ((coloringCSP G α).allows u v c₁ c₂) :=
  decidable_of_iff (G.Adj u v → c₁ ≠ c₂) (coloringCSP_allows G α u v c₁ c₂).symm

/-- Bijection between valid total evaluations of `coloringCSP G α` and valid graph colorings
`G.Coloring α` (`main.tex:153`). -/
def coloringCSPValidTotalEquiv {V : Type u} (G : SimpleGraph V) (α : Type v) :
    {a : V → α // (coloringCSP G α).IsValidTotal a} ≃ G.Coloring α where
  toFun a := SimpleGraph.Coloring.mk a.1 fun {u v} hadj ↦ a.2 (G.ne_of_adj hadj) hadj
  invFun C := ⟨C, fun _ _ _ hadj ↦ C.valid hadj⟩
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

/-- In `coloringCSP G α`, the conflict set $K(v, c)$ consists precisely of the neighbors of $v$
currently colored $c$ (`main.tex:153,213`). -/
theorem coloringCSP_conflictSet_eq {V : Type u} (G : SimpleGraph V) {α : Type v}
    (a : V → Option α) (v : V) (c : α) :
    (coloringCSP G α).conflictSet a v c = {u | G.Adj u v ∧ a u = some c} := by
  ext u
  simp only [BinaryCSP.mem_conflictSet_iff, coloringCSP_allows, Set.mem_ofPred_eq, not_forall,
    not_ne_iff]
  constructor
  · rintro ⟨_, y, hau, hadj, rfl⟩
    exact ⟨hadj.symm, hau⟩
  · rintro ⟨hadj, hau⟩
    exact ⟨G.ne_of_adj hadj, c, hau, hadj.symm, rfl⟩

/-- A discrete robot path of makespan at most `k` on a movement graph `M`: at each time step
`t < k`, the robot either stays in place or traverses an edge of `M` (`main.tex:152`). -/
@[ext]
structure BoundedRobotPath {Pos : Type u} (M : SimpleGraph Pos) (k : ℕ) where
  /-- Position of the robot at each time step `0, ..., k`. -/
  pos : Fin (k + 1) → Pos
  /-- Consecutive positions are equal (wait) or adjacent in `M`. -/
  validStep : ∀ t : Fin k, pos t.castSucc = pos t.succ ∨ M.Adj (pos t.castSucc) (pos t.succ)

/-- **Coordinated motion planning as a Binary CSP** (`main.tex:152`): variables are robots `R`,
domains are robot paths of length at most `k` on `M`, and binary constraints forbid vertex
collisions at any time step `t` as well as head-on edge swaps between consecutive time steps. -/
def motionPlanningCSP {R : Type u} {Pos : Type v} (M : SimpleGraph Pos) (k : ℕ) :
    BinaryCSP R (fun _ ↦ BoundedRobotPath M k) where
  allows _ _ p₁ p₂ :=
    (∀ t : Fin (k + 1), p₁.pos t ≠ p₂.pos t) ∧
    (∀ t : Fin k, ¬ (p₁.pos t.castSucc = p₂.pos t.succ ∧ p₂.pos t.castSucc = p₁.pos t.succ))
  allows_symm _ _ _ _ h :=
    ⟨fun t heq ↦ h.1 t heq.symm, fun t ⟨h1, h2⟩ ↦ h.2 t ⟨h2, h1⟩⟩

/-- Two valid paths in `motionPlanningCSP` never occupy the same vertex at the same time. -/
theorem motionPlanningCSP_pos_ne {R : Type u} {Pos : Type v} {M : SimpleGraph Pos} {k : ℕ}
    {a : R → BoundedRobotPath M k} (h : (motionPlanningCSP (R := R) M k).IsValidTotal a)
    {r₁ r₂ : R} (hne : r₁ ≠ r₂) (t : Fin (k + 1)) :
    (a r₁).pos t ≠ (a r₂).pos t :=
  (h hne).1 t

end Applications

section ConcreteWitness

/-- **Concrete Binary CSP conflict-optimization witness**: on the 3-vertex path graph `P₃`
(vertices `0 - 1 - 2`) with `2` colors (`Fin 2`), starting with vertex `0` colored `0` and
vertex `2` colored `1`, assigning color `1` to vertex `1` triggers a real conflict on vertex `2`
(unassigning `2` and incrementing `q(2)` from `0` to `1`), after which assigning color `0` to
vertex `2` empties `S` and produces a valid total `2`-coloring. -/
theorem binaryCSP_conflict_optimization_witness :
    let P := coloringCSP (SimpleGraph.pathGraph 3) (Fin 2)
    let s₀ : CSPOptimizerState P := CSPOptimizerState.empty P
    let moves : List ((_ : Fin 3) × Fin 2) := [⟨0, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩]
    let sFinal := s₀.run moves
    sFinal.unassignCount 2 = 1 ∧
    unevaluatedSet sFinal.eval = ∅ ∧
    ∃ C : (SimpleGraph.pathGraph 3).Coloring (Fin 2), ∀ v : Fin 3, sFinal.eval v = some (C v) := by
  dsimp only
  let P := coloringCSP (SimpleGraph.pathGraph 3) (Fin 2)
  let s₀ : CSPOptimizerState P := CSPOptimizerState.empty P
  let moves : List ((_ : Fin 3) × Fin 2) := [⟨0, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩]
  let sFinal := s₀.run moves
  have hq : sFinal.unassignCount 2 = 1 := by decide
  have hempty : unevaluatedSet sFinal.eval = ∅ := by
    ext v
    simp only [mem_unevaluatedSet, Set.mem_empty_iff_false, iff_false]
    fin_cases v <;> decide
  refine ⟨hq, hempty, ?_⟩
  have htot := CSPOptimizerState.isValidTotal_run_of_unevaluatedEmpty s₀ moves hempty
  let C : (SimpleGraph.pathGraph 3).Coloring (Fin 2) :=
    coloringCSPValidTotalEquiv (SimpleGraph.pathGraph 3) (Fin 2)
      ⟨toTotalOfUnevaluatedEmpty sFinal.eval hempty, htot⟩
  refine ⟨C, fun v ↦ ?_⟩
  exact (some_toTotalOfUnevaluatedEmpty sFinal.eval hempty v).symm

end ConcreteWitness

end Papers.arxiv_2303_09632
