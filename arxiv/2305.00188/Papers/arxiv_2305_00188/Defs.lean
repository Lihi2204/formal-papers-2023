module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Lin, Shaowei Cai, Mengchuan Zou, and Jinkun Lin, "New Characterizations and Efficient Local
Search for General Integer Linear Programming", arXiv:2305.00188v4,
https://arxiv.org/abs/2305.00188. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.BoundedProgram

import Mathlib.Tactic.Linarith

/-!
# Integer Linear Programming Instances, Boundary Solutions, and Search State

This module recalls the canonical general-form and bounded-form integer linear programming (ILP)
formulations from `PaperLib.Optimization.IntegerProgramming.BoundedProgram` inside
`namespace Papers.arxiv_2305_00188`, and defines the paper's core concepts for
Lin, Cai, Zou, and Lin, *New Characterizations and Efficient Local Search for General Integer
Linear Programming* (`arXiv:2305.00188v4`):

- **ILP formulations** (`ILPInstance`, `BoundedILPInstance`, `BoundedILPInstance.toFullILP`):
  1:1 recall of Formula (2) (Section 8.1) and Formula (1) (Section 2.1).
- **Boundary solutions** (`IsUnitDirection`, `unitDirections`, `ILPInstance.IsBoundary`,
  `BoundedILPInstance.IsBoundary`, `ILPInstance.boundarySet`, `BoundedILPInstance.boundarySet`):
  integer feasible points admitting at least one signed unit-step neighbor $x \pm e_j$ outside the
  feasible region (Section 8.1, Definition 6).
- **Coordinatewise feasibility and objective interpolation** (Section 2.3, Facts 1–2):
  1:1 recall of `isFeasible_add_smul_single_of_between` and `obj_between_of_obj_le`.
- **Three-mode framework and initialization** (`SearchMode`, `selectSearchMode`,
  `BoundedILPInstance.initSolution`): Search, Improve, and Restore mode selection (Section 3,
  Algorithm 1) and the Local-ILP starting assignment (Section 6).
- **Non-degenerate intended-domain instances** (`sampleTwoVarInstance`, `binaryUnitCubeInstance`):
  concrete 2D and binary ILP witnesses separating interior feasible points from boundary optimal
  solutions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_00188

open Optimization.IntegerProgramming

/-! ### 1:1 Recall of General and Bounded ILP Formulations (Formulas 1 & 2, Facts 1 & 2) -/

/-- Formula (2) (Section 8.1): general inequality-form ILP instance. -/
public abbrev ILPInstance (m n : Type*) [Fintype n] : Type _ :=
  Optimization.IntegerProgramming.ILPInstance m n

/-- Formula (1) (Section 2.1): generalized bounded-variable ILP instance. -/
public abbrev BoundedILPInstance (m n : Type*) [Fintype n] : Type _ :=
  Optimization.IntegerProgramming.BoundedILPInstance m n

/-- Section 2.3, Fact 1: coordinatewise convexity of integer feasibility. -/
public theorem fact1_isFeasible_between {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (h₁ : Q.IsFeasible x₁) (h₂ : Q.IsFeasible x₂) (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.IsFeasible (x₁ + t • Pi.single j 1) :=
  Q.isFeasible_add_smul_single_of_between hk hx₂ h₁ h₂ ht0 htk

/-- Section 2.3, Fact 2: coordinatewise monotonicity of the objective. -/
public theorem fact2_obj_between {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (hobj : Q.obj x₁ ≤ Q.obj x₂) (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.obj x₁ ≤ Q.obj (x₁ + t • Pi.single j 1) ∧
      Q.obj (x₁ + t • Pi.single j 1) ≤ Q.obj x₂ :=
  Q.obj_between_of_obj_le hk hx₂ hobj ht0 htk

/-- Section 2.3, Fact 1: coordinatewise convexity of integer feasibility
(general-form ILP). -/
public theorem fact1_isFeasible_between_ilp {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : ILPInstance m n) {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (h₁ : Q.IsFeasible x₁) (h₂ : Q.IsFeasible x₂) (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.IsFeasible (x₁ + t • Pi.single j 1) :=
  Q.isFeasible_add_smul_single_of_between hk hx₂ h₁ h₂ ht0 htk

/-- Section 2.3, Fact 2: coordinatewise monotonicity of the objective
(general-form ILP). -/
public theorem fact2_obj_between_ilp {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : ILPInstance m n) {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (hobj : Q.obj x₁ ≤ Q.obj x₂) (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.obj x₁ ≤ Q.obj (x₁ + t • Pi.single j 1) ∧
      Q.obj (x₁ + t • Pi.single j 1) ≤ Q.obj x₂ :=
  Q.obj_between_of_obj_le hk hx₂ hobj ht0 htk

/-! ### Coordinatewise unit directions and boundary solutions (Section 8.1, Definition 6) -/

/-- A vector `d : n → ℤ` is a signed coordinate unit vector $\pm e_j$ if there exists a coordinate
`j` where `d j` is `1` or `-1` and all other coordinates vanish. -/
def IsUnitDirection {n : Type*} (d : n → ℤ) : Prop :=
  ∃ j : n, (d j = 1 ∨ d j = -1) ∧ ∀ k : n, k ≠ j → d k = 0

/-- Definitional equality for `IsUnitDirection`. -/
lemma isUnitDirection_def {n : Type*} (d : n → ℤ) :
    IsUnitDirection d ↔ ∃ j : n, (d j = 1 ∨ d j = -1) ∧ ∀ k : n, k ≠ j → d k = 0 :=
  Iff.rfl

/-- The set $U = \bigcup_{j} \{e_j, -e_j\}$ of signed unit coordinate directions in `n → ℤ`. -/
def unitDirections {n : Type*} : Set (n → ℤ) :=
  {d : n → ℤ | IsUnitDirection d}

/-- Definitional equality for `unitDirections`. -/
lemma unitDirections_def {n : Type*} :
    (unitDirections : Set (n → ℤ)) = {d : n → ℤ | IsUnitDirection d} := by
  simp [unitDirections]

/-- Membership in `unitDirections` holds if and only if `IsUnitDirection d`. -/
@[simp, grind =]
lemma mem_unitDirections_iff {n : Type*} {d : n → ℤ} :
    d ∈ (unitDirections : Set (n → ℤ)) ↔ IsUnitDirection d :=
  Iff.rfl

/-- Characterization of `IsUnitDirection` in terms of `Pi.single j 1` and `-Pi.single j 1`. -/
lemma isUnitDirection_iff_exists_single {n : Type*} [DecidableEq n] {d : n → ℤ} :
    IsUnitDirection d ↔ ∃ j : n, d = Pi.single j 1 ∨ d = -Pi.single j 1 := by
  constructor
  · rintro ⟨j, hj, hzero⟩
    refine ⟨j, ?_⟩
    rcases hj with h1 | hm1
    · left
      ext k
      by_cases hk : k = j
      · subst hk; simp [h1]
      · simp [Pi.single_eq_of_ne hk, hzero k hk]
    · right
      ext k
      by_cases hk : k = j
      · subst hk; simp [hm1]
      · simp [Pi.single_eq_of_ne hk, hzero k hk]
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨j, Or.inl (by simp), fun k hk ↦ by simp [Pi.single_eq_of_ne hk]⟩
    · exact ⟨j, Or.inr (by simp), fun k hk ↦ by simp [Pi.single_eq_of_ne hk]⟩

/-- Every positive coordinate unit vector `Pi.single j 1` satisfies `IsUnitDirection`. -/
@[simp]
lemma isUnitDirection_single_one {n : Type*} [DecidableEq n] (j : n) :
    IsUnitDirection (Pi.single j (1 : ℤ) : n → ℤ) :=
  isUnitDirection_iff_exists_single.mpr ⟨j, Or.inl rfl⟩

/-- Every negative coordinate unit vector `-Pi.single j 1` satisfies `IsUnitDirection`. -/
@[simp]
lemma isUnitDirection_neg_single_one {n : Type*} [DecidableEq n] (j : n) :
    IsUnitDirection (-Pi.single j (1 : ℤ) : n → ℤ) :=
  isUnitDirection_iff_exists_single.mpr ⟨j, Or.inr rfl⟩

/-- Every positive coordinate unit vector `Pi.single j 1` belongs to `unitDirections`. -/
lemma single_one_mem_unitDirections {n : Type*} [DecidableEq n] (j : n) :
    (Pi.single j (1 : ℤ) : n → ℤ) ∈ (unitDirections : Set (n → ℤ)) :=
  isUnitDirection_single_one j

/-- Every negative coordinate unit vector `-Pi.single j 1` belongs to `unitDirections`. -/
lemma neg_single_one_mem_unitDirections {n : Type*} [DecidableEq n] (j : n) :
    (-Pi.single j (1 : ℤ) : n → ℤ) ∈ (unitDirections : Set (n → ℤ)) :=
  isUnitDirection_neg_single_one j

/-- An integer assignment `x` is a boundary solution of `Q` if it is feasible and some signed
unit-coordinate neighbor `x + d` (`d ∈ unitDirections`) is infeasible. -/
def isBoundaryILP {m n : Type*} [Fintype n] (Q : ILPInstance m n) (x : n → ℤ) : Prop :=
  Q.IsFeasible x ∧ ∃ d ∈ (unitDirections : Set (n → ℤ)), ¬ Q.IsFeasible (x + d)

/-- Definitional equality for `isBoundaryILP`. -/
lemma isBoundaryILP_def {m n : Type*} [Fintype n] (Q : ILPInstance m n) (x : n → ℤ) :
    isBoundaryILP Q x ↔
      Q.IsFeasible x ∧ ∃ d ∈ (unitDirections : Set (n → ℤ)), ¬ Q.IsFeasible (x + d) :=
  Iff.rfl

/-- Polyhedron characterization of boundary solutions for `ILPInstance`. -/
lemma isBoundaryILP_iff_mem_polyhedron {m n : Type*} [Fintype n]
    (Q : ILPInstance m n) (x : n → ℤ) :
    isBoundaryILP Q x ↔
      Pi.intCastAddMonoidHom n x ∈ Q.polyhedron ∧
        ∃ d ∈ (unitDirections : Set (n → ℤ)),
          Pi.intCastAddMonoidHom n (x + d) ∉ Q.polyhedron :=
  Iff.rfl

/-- Coordinatewise characterization of boundary solutions for `ILPInstance`. -/
lemma isBoundaryILP_iff_exists_single {m n : Type*} [Fintype n] [DecidableEq n]
    (Q : ILPInstance m n) {x : n → ℤ} :
    isBoundaryILP Q x ↔
      Q.IsFeasible x ∧ ∃ j : n, ¬ Q.IsFeasible (x + Pi.single j 1) ∨
        ¬ Q.IsFeasible (x - Pi.single j 1) := by
  constructor
  · rintro ⟨hx, d, hd, hnf⟩
    rcases isUnitDirection_iff_exists_single.mp hd with ⟨j, rfl | rfl⟩
    · exact ⟨hx, j, Or.inl hnf⟩
    · exact ⟨hx, j, Or.inr (by simpa [sub_eq_add_neg] using hnf)⟩
  · rintro ⟨hx, j, hpos | hneg⟩
    · exact ⟨hx, Pi.single j 1, single_one_mem_unitDirections j, hpos⟩
    · exact ⟨hx, -Pi.single j 1, neg_single_one_mem_unitDirections j,
        by simpa [sub_eq_add_neg] using hneg⟩

/-- The set $\delta(P)$ of boundary solutions of a general-form ILP instance `Q`. -/
def boundarySetILP {m n : Type*} [Fintype n] (Q : ILPInstance m n) : Set (n → ℤ) :=
  {x | isBoundaryILP Q x}

/-- Membership in `boundarySetILP Q` is equivalent to `isBoundaryILP Q`. -/
@[simp, grind =]
lemma mem_boundarySetILP_iff {m n : Type*} [Fintype n]
    (Q : ILPInstance m n) {x : n → ℤ} :
    x ∈ boundarySetILP Q ↔ isBoundaryILP Q x :=
  Iff.rfl

/-- An integer assignment `x` is a boundary solution of a bounded ILP instance `Q` if it is
feasible and some signed unit-coordinate neighbor `x + d` is infeasible. -/
def isBoundaryBounded {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (x : n → ℤ) : Prop :=
  Q.IsFeasible x ∧ ∃ d ∈ (unitDirections : Set (n → ℤ)), ¬ Q.IsFeasible (x + d)

/-- Definitional equality for `isBoundaryBounded`. -/
lemma isBoundaryBounded_def {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (x : n → ℤ) :
    isBoundaryBounded Q x ↔
      Q.IsFeasible x ∧ ∃ d ∈ (unitDirections : Set (n → ℤ)), ¬ Q.IsFeasible (x + d) :=
  Iff.rfl

/-- Boundary solutions of `Q.toFullILP` coincide with boundary solutions of `Q`. -/
@[simp]
theorem toFullILP_isBoundary_iff {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (x : n → ℤ) :
    isBoundaryILP Q.toFullILP x ↔ isBoundaryBounded Q x := by
  simp [isBoundaryILP, isBoundaryBounded]

/-- Coordinatewise characterization of boundary solutions of a bounded ILP instance. -/
lemma isBoundaryBounded_iff_exists_single {m n : Type*} [Fintype n] [DecidableEq n]
    (Q : BoundedILPInstance m n) {x : n → ℤ} :
    isBoundaryBounded Q x ↔
      Q.IsFeasible x ∧ ∃ j : n, ¬ Q.IsFeasible (x + Pi.single j 1) ∨
        ¬ Q.IsFeasible (x - Pi.single j 1) := by
  rw [← toFullILP_isBoundary_iff, isBoundaryILP_iff_exists_single]
  simp

/-- The set $\delta(P)$ of boundary solutions of a bounded ILP instance `Q`. -/
def boundarySetBounded {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) : Set (n → ℤ) :=
  {x | isBoundaryBounded Q x}

/-- Membership in `boundarySetBounded Q` is equivalent to `isBoundaryBounded Q`. -/
@[simp, grind =]
lemma mem_boundarySetBounded_iff {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) {x : n → ℤ} :
    x ∈ boundarySetBounded Q ↔ isBoundaryBounded Q x :=
  Iff.rfl

/-! ### Three-mode framework and initialization (Section 3, Algorithm 1; Section 6) -/

/-- The three search modes of the Local-ILP framework (Section 3, Algorithm 1):
- `search`: no feasible solution has been found yet ($\alpha^* = \emptyset$).
- `improve`: a feasible solution has been found and the current solution $\alpha$ is feasible.
- `restore`: a feasible solution has been found and the current solution $\alpha$ is infeasible. -/
inductive SearchMode : Type
  | search : SearchMode
  | improve : SearchMode
  | restore : SearchMode
  deriving DecidableEq, Repr

/-- Mode-selection rule in Algorithm 1 (lines 4–6): given whether a best feasible incumbent exists
(`hasIncumbent : Bool`) and whether the current assignment `x` is feasible, select the mode. -/
def selectSearchMode {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (hasIncumbent : Bool) (x : n → ℤ) [Decidable (Q.IsFeasible x)] : SearchMode :=
  if !hasIncumbent then SearchMode.search
  else if Q.IsFeasible x then SearchMode.improve
  else SearchMode.restore

/-- Definitional equality for `selectSearchMode`. -/
lemma selectSearchMode_def {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (hasIncumbent : Bool) (x : n → ℤ) [Decidable (Q.IsFeasible x)] :
    selectSearchMode Q hasIncumbent x =
      if !hasIncumbent then SearchMode.search
      else if Q.IsFeasible x then SearchMode.improve
      else SearchMode.restore := by
  simp [selectSearchMode]

/-- When no incumbent exists (`hasIncumbent = false`), `selectSearchMode` returns `search`. -/
@[simp]
lemma selectSearchMode_search {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (x : n → ℤ) [Decidable (Q.IsFeasible x)] :
    selectSearchMode Q false x = SearchMode.search := by
  simp [selectSearchMode_def]

/-- When an incumbent exists and `x` is feasible, `selectSearchMode` returns `improve`. -/
@[simp]
lemma selectSearchMode_improve {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (x : n → ℤ) [Decidable (Q.IsFeasible x)] (hx : Q.IsFeasible x) :
    selectSearchMode Q true x = SearchMode.improve := by
  rw [selectSearchMode_def]
  simp [hx]

/-- When an incumbent exists and `x` is infeasible, `selectSearchMode` returns `restore`. -/
@[simp]
lemma selectSearchMode_restore {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (x : n → ℤ) [Decidable (Q.IsFeasible x)] (hx : ¬ Q.IsFeasible x) :
    selectSearchMode Q true x = SearchMode.restore := by
  rw [selectSearchMode_def]
  simp [hx]

/-- Local-ILP initialization rule (Section 6, line 603): for each variable `j`, if `lb j > 0`
assign `lb j`; else if `ub j < 0` assign `ub j`; otherwise assign `0`. -/
def initSolution {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n) : n → ℤ :=
  fun j ↦
    match Q.lb j with
    | (l : ℤ) =>
      if 0 < l then l
      else
        match Q.ub j with
        | (u : ℤ) => if u < 0 then u else 0
        | ⊤ => 0
    | ⊥ =>
      match Q.ub j with
      | (u : ℤ) => if u < 0 then u else 0
      | ⊤ => 0

/-- Definitional equality for `initSolution`. -/
lemma initSolution_def {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n) (j : n) :
    initSolution Q j =
      match Q.lb j with
      | (l : ℤ) =>
        if 0 < l then l
        else
          match Q.ub j with
          | (u : ℤ) => if u < 0 then u else 0
          | ⊤ => 0
      | ⊥ =>
        match Q.ub j with
        | (u : ℤ) => if u < 0 then u else 0
        | ⊤ => 0 := by
  simp only [initSolution]
  cases Q.lb j <;> cases Q.ub j <;> rfl

/-- Whenever every variable admits at least one integer within its bounds `[lb j, ub j]`,
`initSolution Q` satisfies all global variable bounds. -/
theorem satisfiesBounds_initSolution {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (hcons : ∀ j : n, ∃ v : ℤ, Q.SatisfiesVarBounds j v) :
    Q.SatisfiesBounds (initSolution Q) := by
  intro j
  rcases hcons j with ⟨v, hv⟩
  rw [Q.satisfiesVarBounds_iff] at hv ⊢
  rcases hv with ⟨hvl, hvu⟩
  rw [initSolution_def]
  cases hlb : Q.lb j with
  | bot =>
    cases hub : Q.ub j with
    | top =>
      refine ⟨fun l hl ↦ False.elim (WithBot.bot_ne_coe hl),
        fun u hu ↦ False.elim (WithTop.top_ne_coe hu)⟩
    | coe u =>
      by_cases hu0 : u < 0
      · simp only [hu0, ↓reduceIte]
        refine ⟨fun l hl ↦ False.elim (WithBot.bot_ne_coe hl), fun u' hu' ↦ ?_⟩
        have heq : u = u' := WithTop.coe_inj.mp hu'
        omega
      · simp only [hu0, ↓reduceIte]
        refine ⟨fun l hl ↦ False.elim (WithBot.bot_ne_coe hl), fun u' hu' ↦ ?_⟩
        have heq : u = u' := WithTop.coe_inj.mp hu'
        omega
  | coe l =>
    have hlv : l ≤ v := hvl l hlb
    by_cases hl0 : 0 < l
    · simp only [hl0, ↓reduceIte]
      refine ⟨fun l' hl' ↦ ?_, fun u hu ↦ ?_⟩
      · have heq : l = l' := WithBot.coe_inj.mp hl'
        omega
      · have hvu' : v ≤ u := hvu u hu
        omega
    · simp only [hl0, ↓reduceIte]
      cases hub : Q.ub j with
      | top =>
        refine ⟨fun l' hl' ↦ ?_, fun u hu ↦ False.elim (WithTop.top_ne_coe hu)⟩
        have heq : l = l' := WithBot.coe_inj.mp hl'
        change l' ≤ 0
        omega
      | coe u =>
        have hvu' : v ≤ u := hvu u hub
        by_cases hu0 : u < 0
        · simp only [hu0, ↓reduceIte]
          refine ⟨fun l' hl' ↦ ?_, fun u' hu' ↦ ?_⟩
          · have heq : l = l' := WithBot.coe_inj.mp hl'
            omega
          · have heq : u = u' := WithTop.coe_inj.mp hu'
            omega
        · simp only [hu0, ↓reduceIte]
          refine ⟨fun l' hl' ↦ ?_, fun u' hu' ↦ ?_⟩
          · have heq : l = l' := WithBot.coe_inj.mp hl'
            omega
          · have heq : u = u' := WithTop.coe_inj.mp hu'
            omega

/-! ### Non-degenerate intended-domain sanity witnesses -/

/-- A concrete non-degenerate 2-variable bounded ILP instance:
$\min (-2 x_0 - x_1)$ subject to $x_0 + x_1 \le 4$, $x_0 + 2 x_1 \le 6$, and
$0 \le x_0, x_1 \le 3$. -/
@[expose] def sampleTwoVarInstance : BoundedILPInstance (Fin 2) (Fin 2) where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 2
  b := ![4, 6]
  c := ![-2, -1]
  lb := fun _ ↦ (0 : ℤ)
  ub := fun _ ↦ (3 : ℤ)

/-- First objective coefficient of `sampleTwoVarInstance`. -/
@[simp]
lemma sampleTwoVarInstance_c_zero : sampleTwoVarInstance.c 0 = -2 := rfl

/-- Second objective coefficient of `sampleTwoVarInstance`. -/
@[simp]
lemma sampleTwoVarInstance_c_one : sampleTwoVarInstance.c 1 = -1 := rfl

/-- Exact arithmetic feasibility characterization for `sampleTwoVarInstance`. -/
lemma sampleTwoVarInstance_isFeasible_iff (x : Fin 2 → ℤ) :
    sampleTwoVarInstance.IsFeasible x ↔
      x 0 + x 1 ≤ 4 ∧ x 0 + 2 * x 1 ≤ 6 ∧ 0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 := by
  simp only [BoundedILPInstance.isFeasible_def,
    Optimization.IntegerProgramming.ILPInstance.isFeasible_iff_forall_satisfiesConstraint,
    Optimization.IntegerProgramming.ILPInstance.satisfiesConstraint_def,
    BoundedILPInstance.toILP_A, BoundedILPInstance.toILP_b, sampleTwoVarInstance,
    BoundedILPInstance.satisfiesBounds_def, BoundedILPInstance.satisfiesVarBounds_iff,
    Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Pi.intCastAddMonoidHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithBot.coe_inj, WithTop.coe_inj]
  constructor
  · intro ⟨⟨h0, h1⟩, ⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩
    refine ⟨?_, ?_, hl0 0 rfl, hu0 3 rfl, hl1 0 rfl, hu1 3 rfl⟩
    · exact Int.cast_le (R := ℝ).mp (by push_cast; linarith)
    · exact Int.cast_le (R := ℝ).mp (by push_cast; linarith)
  · intro ⟨h0, h1, hl0, hu0, hl1, hu1⟩
    have h0R : ((x 0 + x 1 : ℤ) : ℝ) ≤ (4 : ℤ) := Int.cast_le.mpr h0
    have h1R : ((x 0 + 2 * x 1 : ℤ) : ℝ) ≤ (6 : ℤ) := Int.cast_le.mpr h1
    push_cast at h0R h1R
    refine ⟨⟨by linarith, by linarith⟩,
      ⟨fun l hl ↦ by subst hl; exact hl0, fun u hu ↦ by subst hu; exact hu0⟩,
      ⟨fun l hl ↦ by subst hl; exact hl1, fun u hu ↦ by subst hu; exact hu1⟩⟩

/-- The point `(1, 1)` is feasible for `sampleTwoVarInstance` and strictly interior. -/
theorem sampleTwoVarInstance_interior_witness :
    sampleTwoVarInstance.IsFeasible ![1, 1] ∧ ¬ isBoundaryBounded sampleTwoVarInstance ![1, 1] := by
  refine ⟨(sampleTwoVarInstance_isFeasible_iff ![1, 1]).mpr (by decide), ?_⟩
  rw [isBoundaryBounded_iff_exists_single]
  rintro ⟨_, j, hj⟩
  fin_cases j <;> rcases hj with h | h <;>
    exact h ((sampleTwoVarInstance_isFeasible_iff _).mpr (by decide))

/-- The point `(3, 1)` is both optimal and a boundary solution for `sampleTwoVarInstance`. -/
theorem sampleTwoVarInstance_optimal_boundary_witness :
    sampleTwoVarInstance.IsOptimal ![3, 1] ∧ isBoundaryBounded sampleTwoVarInstance ![3, 1] := by
  have h31 : sampleTwoVarInstance.IsFeasible ![3, 1] :=
    (sampleTwoVarInstance_isFeasible_iff ![3, 1]).mpr (by decide)
  refine ⟨⟨h31, fun y hy ↦ ?_⟩, ?_⟩
  · have hy' := (sampleTwoVarInstance_isFeasible_iff y).mp hy
    simp only [BoundedILPInstance.obj_def, Optimization.IntegerProgramming.ILPInstance.obj_def,
      BoundedILPInstance.toILP_c, sampleTwoVarInstance, dotProduct, Fin.sum_univ_two,
      Pi.intCastAddMonoidHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum : ((y 0 + y 1 : ℤ) : ℝ) ≤ (4 : ℤ) := Int.cast_le.mpr hy'.1
    have hy0 : (y 0 : ℝ) ≤ (3 : ℤ) := Int.cast_le.mpr hy'.2.2.2.1
    push_cast at hsum hy0 ⊢
    linarith
  · rw [isBoundaryBounded_iff_exists_single]
    refine ⟨h31, 0, Or.inl ?_⟩
    intro hbad
    have hbad' := (sampleTwoVarInstance_isFeasible_iff _).mp hbad
    simp at hbad'

/-- A concrete non-degenerate 2-variable binary (0-1) ILP instance $\min (-x_0 - 2 x_1)$
subject to $x_0 + x_1 \le 1$, $x_0, x_1 \in \{0, 1\}$, witnessing `BoundedILPInstance.IsBinary`. -/
@[expose] def binaryUnitCubeInstance : BoundedILPInstance (Fin 1) (Fin 2) :=
  BoundedILPInstance.ofBinary
    (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![-1, -2]

/-- `binaryUnitCubeInstance` satisfies `BoundedILPInstance.IsBinary`. -/
theorem isBinary_binaryUnitCubeInstance : binaryUnitCubeInstance.IsBinary :=
  BoundedILPInstance.isBinary_ofBinary _ _ _

end Papers.arxiv_2305_00188
