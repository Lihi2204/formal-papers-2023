module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Ballou, Elena Sherman, "Minimally
   Comparing Relational Abstract Domains", arXiv:2305.16212, https://arxiv.org/abs/2305.16212,
   DOI: https://doi.org/10.1007/978-3-031-45332-8_8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.Finset.SDiff

/-!
# Core Definitions for Minimally Comparing Relational Abstract Domains

This module defines the semantic framework and operational specification for Kenny Ballou and
Elena Sherman, *"Minimally Comparing Relational Abstract Domains"* (`arXiv:2305.16212`).

## Main definitions

- `RelationalDomain`: a relational abstract domain over variables `Var` and values `Val`, equipped
  with logical model concretization (`models`), variable projection `V` (`vars`), and invariant
  minimization function `Δ` (`delta`), following Sections 2 and 3.1 (`main.tex:270–316, 439–463`).
- `PrecisionLE`, `PrecisionEquiv`, `PrecisionLT`, `PrecisionGT`, `PrecisionIncomp`, and
  `PrecisionOutcome`: semantic entailment-based precision comparison relations (`⪯`, `≡`, `≺`, `≻`,
  `≺≻`) matching Sections 1, 2.2, and 5 (`main.tex:196–202, 702–709, 800–835`).
- `DependsOn`: semantic variable-support condition for a model set.
- `IsCommonVarFixedPoint` and `IsMinimalCommonVarFixedPoint`: Equation (1) (`\label{probDef}`,
  `main.tex:456–458`) and its minimal solution above `S₀ = dv₁ ∪ dv₂`.
- `BoundedBy`, `WeaklyExtensiveOn`, `ExtensiveOn`, `AdditiveOn`, `IdempotentOn`, and
  `MonotoneOnSubsets`: algebraic properties of variable-minimization operators `X ↦ V(Δ(I, X))`.
- `CommonVarState`, `initState`, `step`, `runFuel`, `Terminates`, `commonVarSetState`, and
  `commonVarSet`: exact line-by-line operational semantics and instrumented cost counters for
  Algorithm 1 (`CommonVarSet`, `main.tex:466–496`).
- `fullSetStep`, `fullSetRunFuel`, and `fullSetCommonVarSet`: full-set fixed-point iteration
  variant for general non-additive closure operators.
-/

public section

namespace Papers.arxiv_2305_16212

/-! ### Relational abstract domains and precision comparison -/

/-- A relational abstract domain over program variables `Var` and semantic values `Val`, equipped
with concretization (`models`), variable projection `V` (`vars`), and invariant minimization `Δ`
(`delta`) as in Section 3.1 (`main.tex:441–449`). -/
@[ext]
structure RelationalDomain (Var Val : Type*) where
  /-- Type of abstract invariants (relational formulas) in the domain. -/
  State : Type*
  /-- Concretization `γ(I)`: set of variable valuations satisfying invariant `I`. -/
  models : State → Set (Var → Val)
  /-- Variable projection `V(I)`: finite set of program variables appearing in `I`. -/
  vars : State → Finset Var
  /-- Invariant minimization `Δ(I, dv)`: portion of `I` affected by updated variables `dv`. -/
  delta : State → Finset Var → State

/-- The variable-projection operator `X ↦ V(Δ(I, X))` induced by a relational domain invariant
`I` (`main.tex:448–458`). -/
def RelationalDomain.varDelta {Var Val : Type*} (D : RelationalDomain Var Val) (I : D.State)
    (X : Finset Var) : Finset Var :=
  D.vars (D.delta I X)

/-- Precision preorder `I₁ ⪯ I₂`: `I₂` is at least as precise as `I₁`, meaning every valuation
satisfying `I₂` also satisfies `I₁` (`I₂ ⊨ I₁`, i.e., `γ(I₂) ⊆ γ(I₁)`), matching the paper's
convention in Sections 4.4 and 5 (`main.tex:703–709, 741, 755, 802`). -/
def PrecisionLE {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) : Prop :=
  M₂ ⊆ M₁

/-- Precision equivalence `I₁ ≡ I₂`: the two invariants have identical model sets
(`main.tex:741, 802`). -/
def PrecisionEquiv {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) : Prop :=
  M₁ = M₂

/-- Strict precision gain `I₁ ≺ I₂`: `I₂` is strictly more precise than `I₁`
(`γ(I₂) ⊂ γ(I₁)`, `main.tex:741, 755, 802, 816–817`). -/
def PrecisionLT {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) : Prop :=
  M₂ ⊂ M₁

/-- Reverse strict precision `I₁ ≻ I₂`: `I₁` is strictly more precise than `I₂`
(`γ(I₁) ⊂ γ(I₂)`, `main.tex:802, 821–822`). -/
def PrecisionGT {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) : Prop :=
  M₁ ⊂ M₂

/-- Incomparable precision `I₁ ≺≻ I₂`: neither invariant entails the other
(`main.tex:802, 818–819`). -/
def PrecisionIncomp {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) : Prop :=
  ¬ M₂ ⊆ M₁ ∧ ¬ M₁ ⊆ M₂

/-- The four decidable precision comparison categories from Tables 1–3 (`main.tex:741, 802`). -/
inductive PrecisionOutcome : Type
  /-- Equivalent invariants (`≡`). -/
  | equiv
  /-- Right invariant strictly more precise (`≺`). -/
  | lt
  /-- Left invariant strictly more precise (`≻`). -/
  | gt
  /-- Incomparable invariants (`≺≻`). -/
  | incomp
  deriving DecidableEq, Repr

/-- Semantic relation associated with each `PrecisionOutcome`. -/
def PrecisionOutcome.Holds {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) :
    PrecisionOutcome → Prop
  | .equiv => PrecisionEquiv M₁ M₂
  | .lt => PrecisionLT M₁ M₂
  | .gt => PrecisionGT M₁ M₂
  | .incomp => PrecisionIncomp M₁ M₂

/-- A model set `M` depends only on variables in `S` if membership in `M` is invariant under
changing values of variables outside `S`. -/
def DependsOn {Var Val : Type*} (M : Set (Var → Val)) (S : Set Var) : Prop :=
  ∀ ρ₁ ρ₂ : Var → Val, (∀ v ∈ S, ρ₁ v = ρ₂ v) → (ρ₁ ∈ M ↔ ρ₂ ∈ M)

/-- Characterization of `PrecisionLE` via reverse inclusion of model sets. -/
theorem precisionLE_iff {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} :
    PrecisionLE M₁ M₂ ↔ M₂ ⊆ M₁ :=
  Iff.rfl

/-- Characterization of `PrecisionEquiv` as equality of model sets. -/
theorem precisionEquiv_iff {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} :
    PrecisionEquiv M₁ M₂ ↔ M₁ = M₂ :=
  Iff.rfl

/-- Characterization of `PrecisionLT` via strict inclusion of model sets. -/
theorem precisionLT_iff {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} :
    PrecisionLT M₁ M₂ ↔ M₂ ⊂ M₁ :=
  Iff.rfl

/-- Characterization of `PrecisionGT` via reverse strict inclusion of model sets. -/
theorem precisionGT_iff {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} :
    PrecisionGT M₁ M₂ ↔ M₁ ⊂ M₂ :=
  Iff.rfl

/-- Characterization of `PrecisionIncomp` as mutual non-inclusion of model sets. -/
theorem precisionIncomp_iff {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} :
    PrecisionIncomp M₁ M₂ ↔ ¬ M₂ ⊆ M₁ ∧ ¬ M₁ ⊆ M₂ :=
  Iff.rfl

/-- Characterization of `DependsOn` via agreement on the support variable set. -/
theorem dependsOn_iff {Var Val : Type*} {M : Set (Var → Val)} {S : Set Var} :
    DependsOn M S ↔ ∀ ρ₁ ρ₂ : Var → Val, (∀ v ∈ S, ρ₁ v = ρ₂ v) → (ρ₁ ∈ M ↔ ρ₂ ∈ M) :=
  Iff.rfl

/-- Applying `DependsOn` to two valuations that agree on the support `S`. -/
theorem DependsOn.mem_iff {Var Val : Type*} {M : Set (Var → Val)} {S : Set Var}
    (h : DependsOn M S) {ρ₁ ρ₂ : Var → Val} (heq : ∀ v ∈ S, ρ₁ v = ρ₂ v) :
    ρ₁ ∈ M ↔ ρ₂ ∈ M :=
  h ρ₁ ρ₂ heq

/-- Reflexivity of the precision preorder `PrecisionLE`. -/
theorem precisionLE_refl {Var Val : Type*} (M : Set (Var → Val)) : PrecisionLE M M :=
  Set.Subset.rfl

/-- Transitivity of the precision preorder `PrecisionLE`. -/
theorem precisionLE_trans {Var Val : Type*} {M₁ M₂ M₃ : Set (Var → Val)}
    (h₁₂ : PrecisionLE M₁ M₂) (h₂₃ : PrecisionLE M₂ M₃) : PrecisionLE M₁ M₃ :=
  Set.Subset.trans h₂₃ h₁₂

/-- Equivalence holds iff both precision inequalities hold. -/
theorem precisionEquiv_iff_le_and_le {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} :
    PrecisionEquiv M₁ M₂ ↔ PrecisionLE M₁ M₂ ∧ PrecisionLE M₂ M₁ :=
  ⟨fun h ↦ h ▸ ⟨Set.Subset.rfl, Set.Subset.rfl⟩, fun ⟨h₁, h₂⟩ ↦ Set.Subset.antisymm h₂ h₁⟩

/-- Monotonicity of variable support `DependsOn` under set inclusion. -/
theorem dependsOn_mono {Var Val : Type*} {M : Set (Var → Val)} {S T : Set Var}
    (h : DependsOn M S) (hST : S ⊆ T) : DependsOn M T :=
  fun ρ₁ ρ₂ heq ↦ h ρ₁ ρ₂ fun v hv ↦ heq v (hST hv)

/-- Variable support of an intersection (conjunction) of two model sets. -/
theorem dependsOn_inter {Var Val : Type*} {M₁ M₂ : Set (Var → Val)} {S₁ S₂ : Set Var}
    (h₁ : DependsOn M₁ S₁) (h₂ : DependsOn M₂ S₂) : DependsOn (M₁ ∩ M₂) (S₁ ∪ S₂) := by
  intro ρ₁ ρ₂ heq
  have e₁ : ρ₁ ∈ M₁ ↔ ρ₂ ∈ M₁ := h₁ ρ₁ ρ₂ fun v hv ↦ heq v (Or.inl hv)
  have e₂ : ρ₁ ∈ M₂ ↔ ρ₂ ∈ M₂ := h₂ ρ₁ ρ₂ fun v hv ↦ heq v (Or.inr hv)
  exact and_congr e₁ e₂

/-! ### Equation (1) and variable-operator properties -/

/-- Equation (1) (`\label{probDef}`, `main.tex:456–458`): `S` is a common fixed point of the
variable-minimization operators `f₁` and `f₂`, i.e., `S = f₁ S = f₂ S`. -/
def IsCommonVarFixedPoint {Var : Type*} (f₁ f₂ : Finset Var → Finset Var) (S : Finset Var) :
    Prop :=
  S = f₁ S ∧ S = f₂ S

/-- Minimality specification for Equation (1) (`main.tex:453–462`): `S` is the least common fixed
point of `f₁` and `f₂` containing the initial updated-variable set `S₀`. -/
def IsMinimalCommonVarFixedPoint {Var : Type*} (f₁ f₂ : Finset Var → Finset Var)
    (S₀ S : Finset Var) : Prop :=
  S₀ ⊆ S ∧ IsCommonVarFixedPoint f₁ f₂ S ∧
    ∀ T, S₀ ⊆ T → IsCommonVarFixedPoint f₁ f₂ T → S ⊆ T

/-- Boundedness condition (`main.tex:449, 470, 576`): `V(Δ(I, X)) ⊆ U` for every input set `X`. -/
def BoundedBy {Var : Type*} (U : Finset Var) (f : Finset Var → Finset Var) : Prop :=
  ∀ X, f X ⊆ U

/-- Weak extensivity (progress) on subsets of `U`: for every nonempty `X ⊆ U`, `f X` retains at
least one variable from `X`. This is the sharp hypothesis needed for Algorithm 1 termination. -/
def WeaklyExtensiveOn {Var : Type*} (U : Finset Var) (f : Finset Var → Finset Var) : Prop :=
  ∀ X ⊆ U, X.Nonempty → ∃ v ∈ f X, v ∈ X

/-- Full extensivity on subsets of `U`: every queried variable in `X ⊆ U` appears in `f X`
(used implicitly in `main.tex:551`). -/
def ExtensiveOn {Var : Type*} (U : Finset Var) (f : Finset Var → Finset Var) : Prop :=
  ∀ X ⊆ U, X ⊆ f X

/-- Finite additivity (join-preservation) on subsets of `U`: `f (X ∪ Y) = f X ∪ f Y`. -/
def AdditiveOn {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f : Finset Var → Finset Var) : Prop :=
  ∀ X ⊆ U, ∀ Y ⊆ U, f (X ∪ Y) = f X ∪ f Y

/-- Idempotence on subsets of `U`: `f (f X) = f X`. -/
def IdempotentOn {Var : Type*} (U : Finset Var) (f : Finset Var → Finset Var) : Prop :=
  ∀ X ⊆ U, f (f X) = f X

/-- Monotonicity on subsets of `U`: `X ⊆ Y → f X ⊆ f Y`. -/
def MonotoneOnSubsets {Var : Type*} (U : Finset Var) (f : Finset Var → Finset Var) : Prop :=
  ∀ X ⊆ U, ∀ Y ⊆ U, X ⊆ Y → f X ⊆ f Y

/-- Characterization of `IsCommonVarFixedPoint`. -/
theorem isCommonVarFixedPoint_iff {Var : Type*} {f₁ f₂ : Finset Var → Finset Var}
    {S : Finset Var} :
    IsCommonVarFixedPoint f₁ f₂ S ↔ S = f₁ S ∧ S = f₂ S :=
  Iff.rfl

/-- Characterization of `IsMinimalCommonVarFixedPoint`. -/
theorem isMinimalCommonVarFixedPoint_iff {Var : Type*} {f₁ f₂ : Finset Var → Finset Var}
    {S₀ S : Finset Var} :
    IsMinimalCommonVarFixedPoint f₁ f₂ S₀ S ↔
      S₀ ⊆ S ∧ IsCommonVarFixedPoint f₁ f₂ S ∧
        ∀ T, S₀ ⊆ T → IsCommonVarFixedPoint f₁ f₂ T → S ⊆ T :=
  Iff.rfl

/-- Characterization of `BoundedBy`. -/
theorem boundedBy_iff {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var} :
    BoundedBy U f ↔ ∀ X, f X ⊆ U :=
  Iff.rfl

/-- Applying `BoundedBy` to an arbitrary subset `X`. -/
theorem BoundedBy.subset {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var}
    (h : BoundedBy U f) (X : Finset Var) : f X ⊆ U :=
  h X

/-- Characterization of `WeaklyExtensiveOn`. -/
theorem weaklyExtensiveOn_iff {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var} :
    WeaklyExtensiveOn U f ↔ ∀ X ⊆ U, X.Nonempty → ∃ v ∈ f X, v ∈ X :=
  Iff.rfl

/-- Applying `WeaklyExtensiveOn` to a nonempty subset of `U`. -/
theorem WeaklyExtensiveOn.exists_mem {Var : Type*} {U : Finset Var}
    {f : Finset Var → Finset Var} (h : WeaklyExtensiveOn U f) {X : Finset Var}
    (hXU : X ⊆ U) (hne : X.Nonempty) : ∃ v ∈ f X, v ∈ X :=
  h X hXU hne

/-- Characterization of `ExtensiveOn`. -/
theorem extensiveOn_iff {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var} :
    ExtensiveOn U f ↔ ∀ X ⊆ U, X ⊆ f X :=
  Iff.rfl

/-- Applying `ExtensiveOn` to a subset of `U`. -/
theorem ExtensiveOn.subset {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var}
    (h : ExtensiveOn U f) {X : Finset Var} (hXU : X ⊆ U) : X ⊆ f X :=
  h X hXU

/-- Characterization of `AdditiveOn`. -/
theorem additiveOn_iff {Var : Type*} [DecidableEq Var] {U : Finset Var}
    {f : Finset Var → Finset Var} :
    AdditiveOn U f ↔ ∀ X ⊆ U, ∀ Y ⊆ U, f (X ∪ Y) = f X ∪ f Y :=
  Iff.rfl

/-- Applying `AdditiveOn` to two subsets of `U`. -/
theorem AdditiveOn.union {Var : Type*} [DecidableEq Var] {U : Finset Var}
    {f : Finset Var → Finset Var} (h : AdditiveOn U f) {X Y : Finset Var}
    (hXU : X ⊆ U) (hYU : Y ⊆ U) : f (X ∪ Y) = f X ∪ f Y :=
  h X hXU Y hYU

/-- Characterization of `IdempotentOn`. -/
theorem idempotentOn_iff {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var} :
    IdempotentOn U f ↔ ∀ X ⊆ U, f (f X) = f X :=
  Iff.rfl

/-- Applying `IdempotentOn` to a subset of `U`. -/
theorem IdempotentOn.apply {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var}
    (h : IdempotentOn U f) {X : Finset Var} (hXU : X ⊆ U) : f (f X) = f X :=
  h X hXU

/-- Characterization of `MonotoneOnSubsets`. -/
theorem monotoneOnSubsets_iff {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var} :
    MonotoneOnSubsets U f ↔ ∀ X ⊆ U, ∀ Y ⊆ U, X ⊆ Y → f X ⊆ f Y :=
  Iff.rfl

/-- Applying `MonotoneOnSubsets` to an inclusion `X ⊆ Y ⊆ U`. -/
theorem MonotoneOnSubsets.apply {Var : Type*} {U : Finset Var} {f : Finset Var → Finset Var}
    (h : MonotoneOnSubsets U f) {X Y : Finset Var} (hXU : X ⊆ U) (hYU : Y ⊆ U)
    (hXY : X ⊆ Y) : f X ⊆ f Y :=
  h X hXU Y hYU hXY

/-- Full extensivity implies weak extensivity. -/
theorem ExtensiveOn.weaklyExtensiveOn {Var : Type*} {U : Finset Var}
    {f : Finset Var → Finset Var} (h : ExtensiveOn U f) : WeaklyExtensiveOn U f := by
  intro X hXU ⟨x, hx⟩
  exact ⟨x, h X hXU hx, hx⟩

/-- Finite additivity implies monotonicity on subsets of `U`. -/
theorem AdditiveOn.monotoneOnSubsets {Var : Type*} [DecidableEq Var] {U : Finset Var}
    {f : Finset Var → Finset Var} (h : AdditiveOn U f) : MonotoneOnSubsets U f := by
  intro X hXU Y hYU hXY
  have hU : X ∪ Y = Y := Finset.union_eq_right.mpr hXY
  have := h X hXU Y hYU
  rw [hU] at this
  rw [this]
  exact Finset.subset_union_left

/-! ### Exact operational semantics of Algorithm 1 (`CommonVarSet`) -/

/-- Execution state of Algorithm 1 (`CommonVarSet`,
`main.tex:466–496`), tracking the two candidate variable sets `S₁`, `S₂`, the loop iteration
depth (`iterations`, Section 5.3), and the number of invocations of `Δ₁` and `Δ₂`
(`calls1`, `calls2`, Section 3.2 complexity analysis). -/
@[ext]
structure CommonVarState (Var : Type*) where
  /-- Current changed variable set `S₁` for invariant `I₁`. -/
  s1 : Finset Var
  /-- Current changed variable set `S₂` for invariant `I₂`. -/
  s2 : Finset Var
  /-- Number of completed `while`-loop iterations. -/
  iterations : ℕ
  /-- Total number of calls to `V(Δ(I₁, ·))`. -/
  calls1 : ℕ
  /-- Total number of calls to `V(Δ(I₂, ·))`. -/
  calls2 : ℕ

/-- Initial state after lines 1–2 of Algorithm 1 (`main.tex:473–474`):
`S₁ ← V(Δ(I₁, dv₁))`, `S₂ ← V(Δ(I₂, dv₂))`. -/
def initState {Var : Type*} (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) : CommonVarState Var where
  s1 := f₁ dv₁
  s2 := f₂ dv₂
  iterations := 0
  calls1 := 1
  calls2 := 1

@[simp]
theorem initState_s1 {Var : Type*} (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) :
    (initState f₁ f₂ dv₁ dv₂).s1 = f₁ dv₁ := by
  rfl

@[simp]
theorem initState_s2 {Var : Type*} (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) :
    (initState f₁ f₂ dv₁ dv₂).s2 = f₂ dv₂ := by
  rfl

@[simp]
theorem initState_iterations {Var : Type*} (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) :
    (initState f₁ f₂ dv₁ dv₂).iterations = 0 := by
  rfl

@[simp]
theorem initState_calls1 {Var : Type*} (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) :
    (initState f₁ f₂ dv₁ dv₂).calls1 = 1 := by
  rfl

@[simp]
theorem initState_calls2 {Var : Type*} (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) :
    (initState f₁ f₂ dv₁ dv₂).calls2 = 1 := by
  rfl

/-- Single iteration of the `while S₁ ≠ S₂` loop of Algorithm 1 (`main.tex:475–488`).
When `S₁ = S₂`, the loop has terminated and `step` leaves the state (and all counters) fixed. -/
def step {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (st : CommonVarState Var) : CommonVarState Var :=
  if st.s1 = st.s2 then
    st
  else if st.s2 ⊂ st.s1 then
    { s1 := st.s1
      s2 := st.s2 ∪ f₂ (st.s1 \ st.s2)
      iterations := st.iterations + 1
      calls1 := st.calls1
      calls2 := st.calls2 + 1 }
  else if st.s1 ⊂ st.s2 then
    { s1 := st.s1 ∪ f₁ (st.s2 \ st.s1)
      s2 := st.s2
      iterations := st.iterations + 1
      calls1 := st.calls1 + 1
      calls2 := st.calls2 }
  else
    { s1 := st.s1 ∪ f₁ (st.s2 \ st.s1)
      s2 := st.s2 ∪ f₂ (st.s1 \ st.s2)
      iterations := st.iterations + 1
      calls1 := st.calls1 + 1
      calls2 := st.calls2 + 1 }

/-- State of Algorithm 1 after `k` steps of the `while` loop. -/
def runFuel {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) (k : ℕ) : CommonVarState Var :=
  (step f₁ f₂)^[k] (initState f₁ f₂ dv₁ dv₂)

/-- Termination predicate for Algorithm 1: the `while` loop reaches a state with `S₁ = S₂`
in finitely many iterations. -/
def Terminates {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) : Prop :=
  ∃ k, (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s2

/-- Characterization of `Terminates` as existence of a finite step reaching `S₁ = S₂`. -/
theorem terminates_iff {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {dv₁ dv₂ : Finset Var} :
    Terminates f₁ f₂ dv₁ dv₂ ↔ ∃ k, (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s2 :=
  Iff.rfl

/-- Terminal state of Algorithm 1 executed for `2 * U.card` steps (proven exact under weak
extensivity on `U`). -/
def commonVarSetState {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) : CommonVarState Var :=
  runFuel f₁ f₂ dv₁ dv₂ (2 * U.card)

/-- Output variable set `S₁` returned at line 17 of Algorithm 1 (`main.tex:489`). -/
def commonVarSet {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) : Finset Var :=
  (commonVarSetState U f₁ f₂ dv₁ dv₂).s1

/-- Domain-level wrapper executing Algorithm 1 (`CommonVarSet(dv₁, dv₂, I₁, I₂)`) on two relational
abstract domain invariants `I₁`, `I₂`. -/
def domainCommonVarSetState {Var Val₁ Val₂ : Type*} [DecidableEq Var]
    (D₁ : RelationalDomain Var Val₁) (D₂ : RelationalDomain Var Val₂)
    (I₁ : D₁.State) (I₂ : D₂.State) (dv₁ dv₂ : Finset Var) : CommonVarState Var :=
  commonVarSetState (D₁.vars I₁) (D₁.varDelta I₁) (D₂.varDelta I₂) dv₁ dv₂

/-- Output variable set of Algorithm 1 on two relational abstract domain invariants `I₁`, `I₂`. -/
def domainCommonVarSet {Var Val₁ Val₂ : Type*} [DecidableEq Var]
    (D₁ : RelationalDomain Var Val₁) (D₂ : RelationalDomain Var Val₂)
    (I₁ : D₁.State) (I₂ : D₂.State) (dv₁ dv₂ : Finset Var) : Finset Var :=
  (domainCommonVarSetState D₁ D₂ I₁ I₂ dv₁ dv₂).s1

/-- Total `Δ`-evaluation cost `calls₁ · C_{Δ₁} + calls₂ · C_{Δ₂}` corresponding to the cost model
in Section 3.2 (`main.tex:591–598`). -/
def totalDeltaCost {Var : Type*} (c₁ c₂ : ℕ) (st : CommonVarState Var) : ℕ :=
  st.calls1 * c₁ + st.calls2 * c₂

/-! ### Basic step and fuel API lemmas -/

/-- When `S₁ = S₂`, a step of Algorithm 1 leaves the state unchanged. -/
theorem step_of_eq {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {st : CommonVarState Var} (h : st.s1 = st.s2) : step f₁ f₂ st = st := by
  simp [step, h]

/-- First branch of Algorithm 1 (`main.tex:476–478`): `S₁ ⊃ S₂` augments only `S₂`. -/
theorem step_of_ssubset_left {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {st : CommonVarState Var} (h : st.s2 ⊂ st.s1) :
    step f₁ f₂ st =
      { s1 := st.s1
        s2 := st.s2 ∪ f₂ (st.s1 \ st.s2)
        iterations := st.iterations + 1
        calls1 := st.calls1
        calls2 := st.calls2 + 1 } := by
  have hne : st.s1 ≠ st.s2 := fun heq ↦ (heq ▸ h).false
  simp [step, hne, h]

/-- Second branch of Algorithm 1 (`main.tex:479–481`): `S₂ ⊃ S₁` augments only `S₁`. -/
theorem step_of_ssubset_right {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {st : CommonVarState Var} (h : st.s1 ⊂ st.s2) :
    step f₁ f₂ st =
      { s1 := st.s1 ∪ f₁ (st.s2 \ st.s1)
        s2 := st.s2
        iterations := st.iterations + 1
        calls1 := st.calls1 + 1
        calls2 := st.calls2 } := by
  have hne : st.s1 ≠ st.s2 := fun heq ↦ (heq ▸ h).false
  have hnot : ¬ st.s2 ⊂ st.s1 := fun h' ↦ (h.trans h').false
  simp [step, hne, hnot, h]

/-- Default (`else`) branch of Algorithm 1 (`main.tex:482–486`): incomparable `S₁, S₂` augment both
sets simultaneously. -/
theorem step_of_incomp {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {st : CommonVarState Var} (hne : st.s1 ≠ st.s2) (h₁ : ¬ st.s2 ⊂ st.s1)
    (h₂ : ¬ st.s1 ⊂ st.s2) :
    step f₁ f₂ st =
      { s1 := st.s1 ∪ f₁ (st.s2 \ st.s1)
        s2 := st.s2 ∪ f₂ (st.s1 \ st.s2)
        iterations := st.iterations + 1
        calls1 := st.calls1 + 1
        calls2 := st.calls2 + 1 } := by
  simp [step, hne, h₁, h₂]

@[simp]
theorem runFuel_zero {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) :
    runFuel f₁ f₂ dv₁ dv₂ 0 = initState f₁ f₂ dv₁ dv₂ := by
  rfl

@[simp]
theorem runFuel_succ {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) (k : ℕ) :
    runFuel f₁ f₂ dv₁ dv₂ (k + 1) = step f₁ f₂ (runFuel f₁ f₂ dv₁ dv₂ k) :=
  Function.iterate_succ_apply' (step f₁ f₂) k (initState f₁ f₂ dv₁ dv₂)

/-- Expresses `commonVarSetState` in terms of `runFuel` at `2 * U.card`. -/
theorem commonVarSetState_eq_runFuel {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) :
    commonVarSetState U f₁ f₂ dv₁ dv₂ = runFuel f₁ f₂ dv₁ dv₂ (2 * U.card) := by
  rfl

/-- Expresses `commonVarSet` as the `s1` component of `commonVarSetState`. -/
theorem commonVarSet_eq_s1 {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) :
    commonVarSet U f₁ f₂ dv₁ dv₂ = (commonVarSetState U f₁ f₂ dv₁ dv₂).s1 := by
  rfl

/-- Expresses `domainCommonVarSetState` via `commonVarSetState` on `D₁.varDelta I₁`,
`D₂.varDelta I₂`. -/
theorem domainCommonVarSetState_eq {Var Val₁ Val₂ : Type*} [DecidableEq Var]
    (D₁ : RelationalDomain Var Val₁) (D₂ : RelationalDomain Var Val₂)
    (I₁ : D₁.State) (I₂ : D₂.State) (dv₁ dv₂ : Finset Var) :
    domainCommonVarSetState D₁ D₂ I₁ I₂ dv₁ dv₂ =
      commonVarSetState (D₁.vars I₁) (D₁.varDelta I₁) (D₂.varDelta I₂) dv₁ dv₂ := by
  rfl

/-- Expresses `domainCommonVarSet` via `commonVarSet` on `D₁.varDelta I₁`, `D₂.varDelta I₂`. -/
theorem domainCommonVarSet_eq {Var Val₁ Val₂ : Type*} [DecidableEq Var]
    (D₁ : RelationalDomain Var Val₁) (D₂ : RelationalDomain Var Val₂)
    (I₁ : D₁.State) (I₂ : D₂.State) (dv₁ dv₂ : Finset Var) :
    domainCommonVarSet D₁ D₂ I₁ I₂ dv₁ dv₂ =
      commonVarSet (D₁.vars I₁) (D₁.varDelta I₁) (D₂.varDelta I₂) dv₁ dv₂ := by
  rfl

/-- Evaluates `totalDeltaCost` in terms of `calls1` and `calls2`. -/
theorem totalDeltaCost_eq {Var : Type*} (c₁ c₂ : ℕ) (st : CommonVarState Var) :
    totalDeltaCost c₁ c₂ st = st.calls1 * c₁ + st.calls2 * c₂ := by
  rfl

/-- Evaluates `RelationalDomain.varDelta` as `V(Δ(I, X))`. -/
theorem varDelta_eq {Var Val : Type*} (D : RelationalDomain Var Val) (I : D.State)
    (X : Finset Var) : D.varDelta I X = D.vars (D.delta I X) := by
  rfl

@[simp]
theorem PrecisionOutcome.holds_equiv {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) :
    PrecisionOutcome.equiv.Holds M₁ M₂ ↔ PrecisionEquiv M₁ M₂ := by
  rfl

@[simp]
theorem PrecisionOutcome.holds_lt {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) :
    PrecisionOutcome.lt.Holds M₁ M₂ ↔ PrecisionLT M₁ M₂ := by
  rfl

@[simp]
theorem PrecisionOutcome.holds_gt {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) :
    PrecisionOutcome.gt.Holds M₁ M₂ ↔ PrecisionGT M₁ M₂ := by
  rfl

@[simp]
theorem PrecisionOutcome.holds_incomp {Var Val : Type*} (M₁ M₂ : Set (Var → Val)) :
    PrecisionOutcome.incomp.Holds M₁ M₂ ↔ PrecisionIncomp M₁ M₂ := by
  rfl

/-- Each step of Algorithm 1 is non-decreasing in `s1`. -/
theorem step_s1_subset {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (st : CommonVarState Var) : st.s1 ⊆ (step f₁ f₂ st).s1 := by
  by_cases h0 : st.s1 = st.s2
  · simp [step_of_eq h0]
  · by_cases h1 : st.s2 ⊂ st.s1
    · simp [step_of_ssubset_left h1]
    · by_cases h2 : st.s1 ⊂ st.s2
      · simp [step_of_ssubset_right h2]
      · simp [step_of_incomp h0 h1 h2]

/-- Each step of Algorithm 1 is non-decreasing in `s2`. -/
theorem step_s2_subset {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (st : CommonVarState Var) : st.s2 ⊆ (step f₁ f₂ st).s2 := by
  by_cases h0 : st.s1 = st.s2
  · simp [step_of_eq h0]
  · by_cases h1 : st.s2 ⊂ st.s1
    · simp [step_of_ssubset_left h1]
    · by_cases h2 : st.s1 ⊂ st.s2
      · simp [step_of_ssubset_right h2]
      · simp [step_of_incomp h0 h1 h2]

/-- Once Algorithm 1 reaches `S₁ = S₂` at step `m`, all further fuel steps `k ≥ m` leave the
entire state (including `iterations`, `calls1`, `calls2`) unchanged. -/
theorem runFuel_eq_of_eq {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {dv₁ dv₂ : Finset Var} {m k : ℕ}
    (hm : (runFuel f₁ f₂ dv₁ dv₂ m).s1 = (runFuel f₁ f₂ dv₁ dv₂ m).s2) (hmk : m ≤ k) :
    runFuel f₁ f₂ dv₁ dv₂ k = runFuel f₁ f₂ dv₁ dv₂ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, runFuel_succ, ih, step_of_eq hm]

/-! ### Full-set fixed-point variant for general (non-additive) closure operators -/

/-- Single step of the full-set variant of Algorithm 1, which passes `S₁ ∪ S₂` rather than the
set difference `S_{3-i} \ S_i` to `f₁` and `f₂`. This variant solves Equation (1) for arbitrary
(not necessarily additive) closure operators. -/
def fullSetStep {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (st : CommonVarState Var) : CommonVarState Var :=
  if st.s1 = st.s2 then
    st
  else
    { s1 := f₁ (st.s1 ∪ st.s2)
      s2 := f₂ (st.s1 ∪ st.s2)
      iterations := st.iterations + 1
      calls1 := st.calls1 + 1
      calls2 := st.calls2 + 1 }

/-- State of the full-set variant after `k` steps starting from `initState`. -/
def fullSetRunFuel {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) (k : ℕ) : CommonVarState Var :=
  (fullSetStep f₁ f₂)^[k] (initState f₁ f₂ dv₁ dv₂)

/-- Output variable set of the full-set variant after `U.card` iterations. -/
def fullSetCommonVarSet {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) : Finset Var :=
  (fullSetRunFuel f₁ f₂ dv₁ dv₂ U.card).s1

/-- When `S₁ = S₂`, `fullSetStep` leaves the state fixed. -/
theorem fullSetStep_of_eq {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {st : CommonVarState Var} (h : st.s1 = st.s2) : fullSetStep f₁ f₂ st = st := by
  simp [fullSetStep, h]

/-- When `S₁ ≠ S₂`, `fullSetStep` applies `f₁` and `f₂` to `S₁ ∪ S₂`. -/
theorem fullSetStep_of_ne {Var : Type*} [DecidableEq Var] {f₁ f₂ : Finset Var → Finset Var}
    {st : CommonVarState Var} (h : st.s1 ≠ st.s2) :
    fullSetStep f₁ f₂ st =
      { s1 := f₁ (st.s1 ∪ st.s2)
        s2 := f₂ (st.s1 ∪ st.s2)
        iterations := st.iterations + 1
        calls1 := st.calls1 + 1
        calls2 := st.calls2 + 1 } := by
  simp [fullSetStep, h]

@[simp]
theorem fullSetRunFuel_zero {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) :
    fullSetRunFuel f₁ f₂ dv₁ dv₂ 0 = initState f₁ f₂ dv₁ dv₂ := by
  rfl

@[simp]
theorem fullSetRunFuel_succ {Var : Type*} [DecidableEq Var] (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) (k : ℕ) :
    fullSetRunFuel f₁ f₂ dv₁ dv₂ (k + 1) = fullSetStep f₁ f₂ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k) :=
  Function.iterate_succ_apply' (fullSetStep f₁ f₂) k (initState f₁ f₂ dv₁ dv₂)

/-- Expresses `fullSetCommonVarSet` as the `s1` component of `fullSetRunFuel` at `U.card`. -/
theorem fullSetCommonVarSet_eq {Var : Type*} [DecidableEq Var] (U : Finset Var)
    (f₁ f₂ : Finset Var → Finset Var) (dv₁ dv₂ : Finset Var) :
    fullSetCommonVarSet U f₁ f₂ dv₁ dv₂ = (fullSetRunFuel f₁ f₂ dv₁ dv₂ U.card).s1 := by
  rfl

end Papers.arxiv_2305_16212
