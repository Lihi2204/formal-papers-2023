module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Dubois, Jonathan Dumas, Paolo
   Thiran, Gauthier Limpens, Damien Ernst, "Multi-objective near-optimal necessary conditions
   for multi-sectoral planning", arXiv:2302.12654, https://arxiv.org/abs/2302.12654. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Objective Near-Optimality and Non-Implied Necessary Conditions

Formalization under standard Lean axioms of the single-objective near-optimal space framework,
boolean condition spaces, implication preorders, non-implied necessary conditions, one-dimensional
threshold families, and constrained linear-sum minimization algorithms of Dubois, Dumas, Thiran,
Limpens, and Ernst (`arXiv:2302.12654`).

The condition-space and linear-sum infrastructure is formulated over arbitrary target subsets so
that both the single-objective specialization developed here and the multi-objective Pareto
extensions reuse the same API without duplication.

## Main declarations

- `Optimization.argminOn`, `Papers.arxiv_2302_12654.epsOptimalSpace`: canonical global minimizer
  set and single-objective $\epsilon$-optimal space, together with feasibility, monotonicity in
  $\epsilon$, collapse to `Optimization.argminOn` at $\epsilon = 0$ and when $f(x^\star) = 0$, and
  invariance across optimal reference solutions.
- `Papers.arxiv_2302_12654.Condition`, `Papers.arxiv_2302_12654.truthSpace`,
  `Papers.arxiv_2302_12654.IsNecessaryOn`, `Papers.arxiv_2302_12654.necessaryConditionsOn`:
  boolean conditions on a feasible space, truth spaces $\mathcal{I}_\phi$, and necessary
  conditions characterized both pointwise and via $\mathcal{X}^\epsilon \subseteq \mathcal{I}_\phi$.
- `Papers.arxiv_2302_12654.implicationFn`,
  `Papers.arxiv_2302_12654.IsNonImpliedNecessaryOn`,
  `Papers.arxiv_2302_12654.nonImpliedNecessaryConditionsOn`: boolean implication indicator
  $\psi(\phi_1 \mid \phi_2)$, equivalence between pointwise and truth-space formulations, partial
  order laws, two-condition Venn-diagram classification, and singleton characterization whenever a
  least truth space exists among necessary conditions.
- `Papers.arxiv_2302_12654.IsSingleNecessary`,
  `Papers.arxiv_2302_12654.singleNecessaryConditions`,
  `Papers.arxiv_2302_12654.IsSingleNonImpliedNecessary`,
  `Papers.arxiv_2302_12654.singleNonImpliedNecessaryConditions`: single-objective
  specializations on $\mathcal{X}^\epsilon$.
- `Papers.arxiv_2302_12654.thresholdCond`, `Papers.arxiv_2302_12654.thresholdCondSet`:
  worked one-dimensional threshold family $\phi_c(x) = (x \ge c)$ on $\mathbb{R}$, proving that
  the necessary conditions on $[0, 1]$ form the infinite set $\{\phi_c \mid c \le 0\}$ while the
  unique non-implied necessary condition is $\phi_0$.
- `Optimization.IsBinaryVec`, `Papers.arxiv_2302_12654.indicatorVec`,
  `Papers.arxiv_2302_12654.linearSumCond`, `Papers.arxiv_2302_12654.linearSumCondSet`,
  `Papers.arxiv_2302_12654.nonnegLinearSumCondSet`,
  `Papers.arxiv_2302_12654.singleObjOptimalThreshold`,
  `Papers.arxiv_2302_12654.alg1Threshold`: constrained variable-sum conditions
  $\mathbf{d}^\top \mathbf{x} \ge c$ (over both $c \in \mathbb{R}$ and $c \in \mathbb{R}_+$), exact
  infimum threshold $c^\star$, uniqueness of the non-implied necessary condition
  $\phi_{\mathbf{d}}^{c^\star}$, compact-continuous and nonnegative-orthant existence corollaries,
  and concrete one- and two-dimensional benchmarks.

## Source correspondence

Anchored to `main.tex`, Section 2.1
(, lines 274–496) and the one-dimensional example of Appendix A
(, lines 1662–1681):

- , ,
   (lines 276–320): `Optimization.argminOn`,
  `epsOptimalSpace`, `epsOptimalSpace_zero`, `epsOptimalSpace_eq_argminOn_of_apply_eq_zero`, and
  Appendix A quadratic verification `appendix_oneDim_epsOptimalSpace`.
- ,  (lines 323–455): `Condition`, `truthSpace`,
  `IsNecessaryOn`, `necessaryConditionsOn`, `implicationFn`, `IsNonImpliedNecessaryOn`,
  `nonImpliedNecessaryConditionsOn`, worked `[0, 1]` threshold theorems, and two-condition
  Venn-diagram theorem `nonImpliedNecessaryConditionsOn_pair_of_ssubset`.
- ,  (lines 458–495) and
   (lines 1231–1235): `Optimization.IsBinaryVec`, `indicatorVec`,
  `linearSumCond`, `linearSumCondSet`, `nonnegLinearSumCondSet`, `singleObjOptimalThreshold`,
  `alg1Threshold`, and uniqueness theorems
  `nonImpliedNecessaryConditionsOn_linearSumCondSet_eq_singleton`,
  `nonImpliedNecessaryConditionsOn_nonnegLinearSumCondSet_eq_singleton`, and
  `singleNonImpliedNecessaryConditions_linearSumCondSet_eq_singleton`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12654

namespace Optimization

/-- The set of global minimizers of `f` on `X`. -/
def argminOn {α β : Type*} [Preorder β] (X : Set α) (f : α → β) : Set α :=
  {x ∈ X | IsMinOn f X x}

/-- Membership characterization for `argminOn`. -/
theorem mem_argminOn_iff {α β : Type*} [Preorder β] {X : Set α} {f : α → β} {x : α} :
    x ∈ argminOn X f ↔ x ∈ X ∧ ∀ y ∈ X, f x ≤ f y :=
  ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun _ hy ↦ hmin hy⟩, fun ⟨hx, hmin⟩ ↦ ⟨hx, fun _ hy ↦ hmin _ hy⟩⟩

end Optimization

/-! ### Single-objective minimizers and near-optimal spaces -/

section EpsOptimalSpace

variable {α : Type*}

private lemma apply_eq_of_mem_argminOn {X : Set α} {f : α → ℝ} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ Optimization.argminOn X f) (hx₂ : x₂ ∈ Optimization.argminOn X f) : f x₁ = f x₂ :=
  le_antisymm (hx₁.2 hx₂.1) (hx₂.2 hx₁.1)

/-- Single-objective $\epsilon$-optimal space
$\mathcal{X}^\epsilon = \{x \in \mathcal{X} \mid f(x) \le (1 + \epsilon) f(x^\star)\}$ relative
to a reference solution `xStar` and suboptimality coefficient `ε`. -/
def epsOptimalSpace (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ) : Set α :=
  {x ∈ X | f x ≤ (1 + ε) * f xStar}

theorem epsOptimalSpace_def (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ) :
    epsOptimalSpace X f xStar ε = {x ∈ X | f x ≤ (1 + ε) * f xStar} :=
  rfl

@[simp, grind =]
theorem mem_epsOptimalSpace_iff {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ} {x : α} :
    x ∈ epsOptimalSpace X f xStar ε ↔ x ∈ X ∧ f x ≤ (1 + ε) * f xStar :=
  Iff.rfl

/-- The $\epsilon$-optimal space is always contained in the feasible set `X`. -/
theorem epsOptimalSpace_subset (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ) :
    epsOptimalSpace X f xStar ε ⊆ X :=
  fun _ hx ↦ hx.1

/-- A feasible reference solution `xStar ∈ X` with nonnegative objective value belongs to
`epsOptimalSpace X f xStar ε` for every nonnegative suboptimality coefficient `0 ≤ ε`. -/
theorem self_mem_epsOptimalSpace {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    (hxStar : xStar ∈ X) (hf : 0 ≤ f xStar) (hε : 0 ≤ ε) :
    xStar ∈ epsOptimalSpace X f xStar ε := by
  refine ⟨hxStar, ?_⟩
  nlinarith

/-- Nonemptiness of `epsOptimalSpace X f xStar ε` whenever `xStar ∈ X`, `0 ≤ f xStar`, and
`0 ≤ ε`. -/
theorem epsOptimalSpace_nonempty {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    (hxStar : xStar ∈ X) (hf : 0 ≤ f xStar) (hε : 0 ≤ ε) :
    (epsOptimalSpace X f xStar ε).Nonempty :=
  ⟨xStar, self_mem_epsOptimalSpace hxStar hf hε⟩

/-- Every global minimizer in `Optimization.argminOn X f` belongs to `epsOptimalSpace X f xStar ε`
when `xStar ∈ Optimization.argminOn X f`, `0 ≤ f xStar`, and `0 ≤ ε`. -/
theorem argminOn_subset_epsOptimalSpace {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    (hxStar : xStar ∈ Optimization.argminOn X f) (hf : 0 ≤ f xStar) (hε : 0 ≤ ε) :
    Optimization.argminOn X f ⊆ epsOptimalSpace X f xStar ε := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hfx : f x = f xStar := apply_eq_of_mem_argminOn hx hxStar
  nlinarith

/-- Monotonicity of the $\epsilon$-optimal space with respect to the suboptimality coefficient
when `0 ≤ f xStar`. -/
theorem epsOptimalSpace_mono {X : Set α} {f : α → ℝ} {xStar : α} {ε₁ ε₂ : ℝ}
    (hf : 0 ≤ f xStar) (hε : ε₁ ≤ ε₂) :
    epsOptimalSpace X f xStar ε₁ ⊆ epsOptimalSpace X f xStar ε₂ := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (by nlinarith)⟩

/-- At zero suboptimality (`ε = 0`), the $\epsilon$-optimal space relative to a global minimizer
`xStar ∈ Optimization.argminOn X f` coincides with `Optimization.argminOn X f`. -/
theorem epsOptimalSpace_zero {X : Set α} {f : α → ℝ} {xStar : α}
    (hxStar : xStar ∈ Optimization.argminOn X f) :
    epsOptimalSpace X f xStar 0 = Optimization.argminOn X f := by
  ext x
  simp only [mem_epsOptimalSpace_iff, Optimization.mem_argminOn_iff, add_zero, one_mul]
  constructor
  · rintro ⟨hx, hle⟩
    exact ⟨hx, fun y hy ↦ hle.trans (hxStar.2 hy)⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, hmin xStar hxStar.1⟩

/-- The $\epsilon$-optimal space is independent of the choice of optimal reference point in
`Optimization.argminOn X f`. -/
theorem epsOptimalSpace_congr_argminOn {X : Set α} {f : α → ℝ} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ Optimization.argminOn X f) (hx₂ : x₂ ∈ Optimization.argminOn X f) (ε : ℝ) :
    epsOptimalSpace X f x₁ ε = epsOptimalSpace X f x₂ ε := by
  rw [epsOptimalSpace_def, epsOptimalSpace_def, apply_eq_of_mem_argminOn hx₁ hx₂]

/-- Degenerate zero-optimum collapse: when a global minimizer `xStar ∈ Optimization.argminOn X f`
satisfies `f xStar = 0`, `epsOptimalSpace X f xStar ε` equals `Optimization.argminOn X f` for every
`ε : ℝ`. -/
theorem epsOptimalSpace_eq_argminOn_of_apply_eq_zero {X : Set α} {f : α → ℝ} {xStar : α}
    (hxStar : xStar ∈ Optimization.argminOn X f) (hf0 : f xStar = 0) (ε : ℝ) :
    epsOptimalSpace X f xStar ε = Optimization.argminOn X f := by
  ext x
  simp only [mem_epsOptimalSpace_iff, Optimization.mem_argminOn_iff, hf0, mul_zero]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ f y := hf0 ▸ hxStar.2 hy
    linarith
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, hf0 ▸ hmin xStar hxStar.1⟩

end EpsOptimalSpace

section TopologicalArgMin

variable {α : Type*} [TopologicalSpace α]

private lemma argminOn_nonempty_of_isCompact {X : Set α} {f : α → ℝ}
    (hXne : X.Nonempty) (hXcomp : IsCompact X) (hf : ContinuousOn f X) :
    (Optimization.argminOn X f).Nonempty := by
  obtain ⟨xStar, hxStar, hmin⟩ := hXcomp.exists_isMinOn hXne hf
  exact ⟨xStar, hxStar, hmin⟩

/-- In a Hausdorff space, the $\epsilon$-optimal space of a continuous objective on a compact
feasible set `X` is itself compact. -/
theorem isCompact_epsOptimalSpace [T2Space α] {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    (hXcomp : IsCompact X) (hf : ContinuousOn f X) :
    IsCompact (epsOptimalSpace X f xStar ε) := by
  have hXclosed : IsClosed X := hXcomp.isClosed
  have hclosed : IsClosed (X ∩ f ⁻¹' Set.Iic ((1 + ε) * f xStar)) :=
    hf.preimage_isClosed_of_isClosed hXclosed isClosed_Iic
  have heq : epsOptimalSpace X f xStar ε = X ∩ f ⁻¹' Set.Iic ((1 + ε) * f xStar) := rfl
  rw [heq]
  exact hXcomp.of_isClosed_subset hclosed Set.inter_subset_left

end TopologicalArgMin

/-! ### Boolean conditions, truth spaces, implication, and non-implied necessity -/

section Conditions

/-- A boolean condition on a feasible space `X`, taking values in `Bool` (`false` / `true`). -/
abbrev Condition (X : Type*) : Type _ := X → Bool

variable {X : Type*}

/-- Truth space $\mathcal{I}_\phi = \{x \in \mathcal{X} \mid \phi(x) = 1\}$ of a boolean
condition `φ : X → Bool`. -/
def truthSpace (φ : X → Bool) : Set X :=
  {x : X | φ x = true}

theorem truthSpace_def (φ : X → Bool) :
    truthSpace φ = {x : X | φ x = true} :=
  rfl

@[simp, grind =]
theorem mem_truthSpace_iff {φ : X → Bool} {x : X} :
    x ∈ truthSpace φ ↔ φ x = true :=
  Iff.rfl

/-- Two boolean conditions on `X` are equal if and only if their truth spaces coincide. -/
theorem truthSpace_injective : Function.Injective (truthSpace (X := X)) := by
  intro φ₁ φ₂ h
  funext x
  exact Bool.eq_iff_iff.mpr (by simpa using Set.ext_iff.mp h x)

@[simp]
theorem truthSpace_inj {φ₁ φ₂ : X → Bool} :
    truthSpace φ₁ = truthSpace φ₂ ↔ φ₁ = φ₂ :=
  truthSpace_injective.eq_iff

@[simp]
theorem truthSpace_const_true : truthSpace (fun _ : X ↦ true) = Set.univ := by
  ext x
  simp

@[simp]
theorem truthSpace_const_false : truthSpace (fun _ : X ↦ false) = ∅ := by
  ext x
  simp

/-- A condition `φ : X → Bool` is necessary on a target subset `S : Set X` if `φ x = true` holds
for every `x ∈ S`. -/
def IsNecessaryOn (S : Set X) (φ : X → Bool) : Prop :=
  ∀ x ∈ S, φ x = true

theorem isNecessaryOn_def (S : Set X) (φ : X → Bool) :
    IsNecessaryOn S φ = (∀ x ∈ S, φ x = true) :=
  rfl

@[simp, grind =]
theorem isNecessaryOn_iff {S : Set X} {φ : X → Bool} :
    IsNecessaryOn S φ ↔ ∀ x ∈ S, φ x = true :=
  Iff.rfl

/-- Truth-space characterization of necessity: `φ` is necessary on `S` if and only if `S` is
contained in `truthSpace φ`. -/
theorem isNecessaryOn_iff_subset_truthSpace {S : Set X} {φ : X → Bool} :
    IsNecessaryOn S φ ↔ S ⊆ truthSpace φ :=
  Iff.rfl

/-- Every condition is vacuously necessary on the empty set. -/
theorem isNecessaryOn_empty (φ : X → Bool) : IsNecessaryOn (∅ : Set X) φ := by
  simp

/-- Necessity on a singleton `{x}` reduces to `φ x = true`. -/
theorem isNecessaryOn_singleton_iff {x : X} {φ : X → Bool} :
    IsNecessaryOn ({x} : Set X) φ ↔ φ x = true := by
  simp

/-- Anti-monotonicity of necessity in the target set: if `S₁ ⊆ S₂` and `φ` is necessary on `S₂`,
then `φ` is necessary on `S₁`. -/
theorem IsNecessaryOn.mono {S₁ S₂ : Set X} {φ : X → Bool}
    (hsub : S₁ ⊆ S₂) (h : IsNecessaryOn S₂ φ) : IsNecessaryOn S₁ φ :=
  fun x hx ↦ h x (hsub hx)

/-- Necessity on a binary union is equivalent to necessity on both components. -/
theorem isNecessaryOn_union_iff {S₁ S₂ : Set X} {φ : X → Bool} :
    IsNecessaryOn (S₁ ∪ S₂) φ ↔ IsNecessaryOn S₁ φ ∧ IsNecessaryOn S₂ φ := by
  simp only [isNecessaryOn_iff_subset_truthSpace, Set.union_subset_iff]

/-- Necessity on an indexed union is equivalent to necessity on every component. -/
theorem isNecessaryOn_iUnion_iff {ι : Sort*} {S : ι → Set X} {φ : X → Bool} :
    IsNecessaryOn (⋃ i, S i) φ ↔ ∀ i, IsNecessaryOn (S i) φ := by
  simp only [isNecessaryOn_iff_subset_truthSpace, Set.iUnion_subset_iff]

/-- Necessity on a bounded indexed union is equivalent to necessity on every indexed member. -/
theorem isNecessaryOn_biUnion_iff {ι : Type*} {P : Set ι} {S : ι → Set X} {φ : X → Bool} :
    IsNecessaryOn (⋃ i ∈ P, S i) φ ↔ ∀ i ∈ P, IsNecessaryOn (S i) φ := by
  simp only [isNecessaryOn_iff_subset_truthSpace, Set.iUnion₂_subset_iff]

/-- Subset $\Phi^S = \{\phi \in \Phi \mid \forall x \in S,\; \phi(x) = 1\}$ of candidate
conditions in `Φ` that are necessary on `S`. -/
def necessaryConditionsOn (S : Set X) (Φ : Set (X → Bool)) : Set (X → Bool) :=
  {φ ∈ Φ | IsNecessaryOn S φ}

theorem necessaryConditionsOn_def (S : Set X) (Φ : Set (X → Bool)) :
    necessaryConditionsOn S Φ = {φ ∈ Φ | IsNecessaryOn S φ} :=
  rfl

@[simp, grind =]
theorem mem_necessaryConditionsOn_iff {S : Set X} {Φ : Set (X → Bool)} {φ : X → Bool} :
    φ ∈ necessaryConditionsOn S Φ ↔ φ ∈ Φ ∧ IsNecessaryOn S φ :=
  Iff.rfl

/-- Every necessary condition drawn from `Φ` belongs to `Φ`. -/
theorem necessaryConditionsOn_subset (S : Set X) (Φ : Set (X → Bool)) :
    necessaryConditionsOn S Φ ⊆ Φ :=
  fun _ h ↦ h.1

/-- Enlarging the target subset `S` shrinks the set of necessary conditions in `Φ`. -/
theorem necessaryConditionsOn_antitone {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂) (Φ : Set (X → Bool)) :
    necessaryConditionsOn S₂ Φ ⊆ necessaryConditionsOn S₁ Φ :=
  fun _ h ↦ ⟨h.1, h.2.mono hsub⟩

/-- Monotonicity of `necessaryConditionsOn S Φ` in the candidate family `Φ`. -/
theorem necessaryConditionsOn_mono_condSet (S : Set X) {Φ₁ Φ₂ : Set (X → Bool)}
    (hΦ : Φ₁ ⊆ Φ₂) :
    necessaryConditionsOn S Φ₁ ⊆ necessaryConditionsOn S Φ₂ :=
  fun _ h ↦ ⟨hΦ h.1, h.2⟩

@[simp]
theorem necessaryConditionsOn_empty (Φ : Set (X → Bool)) :
    necessaryConditionsOn (∅ : Set X) Φ = Φ := by
  ext φ
  simp

/-- Boolean implication indicator $\psi(\phi_1 \mid \phi_2) \in \{0, 1\}$, evaluating to `true`
precisely when `truthSpace φ₂ ⊆ truthSpace φ₁` (`φ₂` implies `φ₁` across `X`). -/
noncomputable def implicationFn (φ₁ φ₂ : X → Bool) : Bool :=
  @decide (truthSpace φ₂ ⊆ truthSpace φ₁) (Classical.propDecidable _)

theorem implicationFn_def (φ₁ φ₂ : X → Bool) :
    implicationFn φ₁ φ₂ = @decide (truthSpace φ₂ ⊆ truthSpace φ₁) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
theorem implicationFn_eq_true_iff {φ₁ φ₂ : X → Bool} :
    implicationFn φ₁ φ₂ = true ↔ truthSpace φ₂ ⊆ truthSpace φ₁ := by
  rw [implicationFn_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =]
theorem implicationFn_eq_false_iff {φ₁ φ₂ : X → Bool} :
    implicationFn φ₁ φ₂ = false ↔ ¬ truthSpace φ₂ ⊆ truthSpace φ₁ := by
  rw [implicationFn_def]
  exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- Pointwise characterization of `implicationFn φ₁ φ₂ = true`: every `x : X` satisfying `φ₂`
also satisfies `φ₁`. -/
theorem implicationFn_eq_true_iff_forall {φ₁ φ₂ : X → Bool} :
    implicationFn φ₁ φ₂ = true ↔ ∀ x : X, φ₂ x = true → φ₁ x = true := by
  rw [implicationFn_eq_true_iff]
  rfl

/-- Pointwise witness characterization of `implicationFn φ₁ φ₂ = false`: there exists `x : X`
where `φ₂ x = true` while `φ₁ x = false`. -/
theorem implicationFn_eq_false_iff_exists {φ₁ φ₂ : X → Bool} :
    implicationFn φ₁ φ₂ = false ↔ ∃ x : X, φ₂ x = true ∧ φ₁ x = false := by
  rw [implicationFn_eq_false_iff, Set.not_subset]
  simp only [mem_truthSpace_iff, Bool.not_eq_true]

@[simp]
theorem implicationFn_self (φ : X → Bool) : implicationFn φ φ = true := by
  simp

/-- Transitivity of boolean implication across `X`. -/
theorem implicationFn_trans {φ₁ φ₂ φ₃ : X → Bool}
    (h₁₂ : implicationFn φ₁ φ₂ = true) (h₂₃ : implicationFn φ₂ φ₃ = true) :
    implicationFn φ₁ φ₃ = true := by
  rw [implicationFn_eq_true_iff] at h₁₂ h₂₃ ⊢
  exact h₂₃.trans h₁₂

/-- Antisymmetry of boolean implication on the feasible space `X`: mutually implying conditions
have identical truth spaces and are therefore equal. -/
theorem eq_of_implicationFn_eq_true {φ₁ φ₂ : X → Bool}
    (h₁₂ : implicationFn φ₁ φ₂ = true) (h₂₁ : implicationFn φ₂ φ₁ = true) :
    φ₁ = φ₂ := by
  rw [implicationFn_eq_true_iff] at h₁₂ h₂₁
  exact truthSpace_inj.mp (Set.Subset.antisymm h₂₁ h₁₂)

/-- Implication preserves necessity: if `φ₂` is necessary on `S` and `φ₂` implies `φ₁`, then
`φ₁` is necessary on `S`. -/
theorem IsNecessaryOn.of_implicationFn {S : Set X} {φ₁ φ₂ : X → Bool}
    (hnec : IsNecessaryOn S φ₂) (himp : implicationFn φ₁ φ₂ = true) :
    IsNecessaryOn S φ₁ := by
  rw [isNecessaryOn_iff_subset_truthSpace] at hnec ⊢
  exact hnec.trans (implicationFn_eq_true_iff.mp himp)

/-- A condition `φ` is a non-implied necessary condition on `S` within `Φ` if `φ` is necessary on
`S`, belongs to `Φ`, and no other necessary condition `φ' ∈ Φ^S \ {φ}` implies `φ`. -/
def IsNonImpliedNecessaryOn (S : Set X) (Φ : Set (X → Bool)) (φ : X → Bool) : Prop :=
  φ ∈ necessaryConditionsOn S Φ ∧
    ∀ φ' ∈ necessaryConditionsOn S Φ \ {φ}, implicationFn φ φ' = false

theorem isNonImpliedNecessaryOn_def (S : Set X) (Φ : Set (X → Bool)) (φ : X → Bool) :
    IsNonImpliedNecessaryOn S Φ φ =
      (φ ∈ necessaryConditionsOn S Φ ∧
        ∀ φ' ∈ necessaryConditionsOn S Φ \ {φ}, implicationFn φ φ' = false) :=
  rfl

@[simp, grind =]
theorem isNonImpliedNecessaryOn_iff {S : Set X} {Φ : Set (X → Bool)} {φ : X → Bool} :
    IsNonImpliedNecessaryOn S Φ φ ↔
      φ ∈ necessaryConditionsOn S Φ ∧
        ∀ φ' ∈ necessaryConditionsOn S Φ \ {φ}, implicationFn φ φ' = false :=
  Iff.rfl

/-- Set $\overline{\Phi}^S$ of non-implied necessary conditions on `S` within `Φ`. -/
def nonImpliedNecessaryConditionsOn (S : Set X) (Φ : Set (X → Bool)) : Set (X → Bool) :=
  {φ | IsNonImpliedNecessaryOn S Φ φ}

theorem nonImpliedNecessaryConditionsOn_def (S : Set X) (Φ : Set (X → Bool)) :
    nonImpliedNecessaryConditionsOn S Φ = {φ | IsNonImpliedNecessaryOn S Φ φ} :=
  rfl

@[simp, grind =]
theorem mem_nonImpliedNecessaryConditionsOn_iff
    {S : Set X} {Φ : Set (X → Bool)} {φ : X → Bool} :
    φ ∈ nonImpliedNecessaryConditionsOn S Φ ↔ IsNonImpliedNecessaryOn S Φ φ :=
  Iff.rfl

/-- Every non-implied necessary condition is a necessary condition in `Φ`. -/
theorem nonImpliedNecessaryConditionsOn_subset_necessaryConditionsOn
    (S : Set X) (Φ : Set (X → Bool)) :
    nonImpliedNecessaryConditionsOn S Φ ⊆ necessaryConditionsOn S Φ :=
  fun _ h ↦ h.1

/-- Every non-implied necessary condition belongs to the candidate family `Φ`. -/
theorem nonImpliedNecessaryConditionsOn_subset (S : Set X) (Φ : Set (X → Bool)) :
    nonImpliedNecessaryConditionsOn S Φ ⊆ Φ :=
  fun _ h ↦ h.1.1

/-- Truth-space characterization of non-implied necessary conditions: `φ ∈ Φ^S` is non-implied if
and only if its truth space contains the truth space of no other `φ' ∈ Φ^S \ {φ}`. -/
theorem isNonImpliedNecessaryOn_iff_truthSpace {S : Set X} {Φ : Set (X → Bool)} {φ : X → Bool} :
    IsNonImpliedNecessaryOn S Φ φ ↔
      φ ∈ necessaryConditionsOn S Φ ∧
        ∀ φ' ∈ necessaryConditionsOn S Φ \ {φ}, ¬ truthSpace φ' ⊆ truthSpace φ := by
  simp only [isNonImpliedNecessaryOn_iff, implicationFn_eq_false_iff]

/-- Minimal-truth-space characterization of non-implied necessary conditions: `φ` is non-implied
if and only if `φ ∈ necessaryConditionsOn S Φ` has minimal truth space under inclusion. -/
theorem isNonImpliedNecessaryOn_iff_eq_of_truthSpace_subset
    {S : Set X} {Φ : Set (X → Bool)} {φ : X → Bool} :
    IsNonImpliedNecessaryOn S Φ φ ↔
      φ ∈ necessaryConditionsOn S Φ ∧
        ∀ φ' ∈ necessaryConditionsOn S Φ, truthSpace φ' ⊆ truthSpace φ → φ' = φ := by
  rw [isNonImpliedNecessaryOn_iff_truthSpace]
  refine and_congr_right fun _ ↦ ⟨fun h φ' hφ' hsub ↦ ?_, fun h φ' hφ' hsub ↦ ?_⟩
  · by_contra hne
    exact h φ' ⟨hφ', hne⟩ hsub
  · exact hφ'.2 (h φ' hφ'.1 hsub)

/-- Whenever `necessaryConditionsOn S Φ` admits a condition `φ₀` whose truth space is contained
in that of every necessary condition in `Φ`, `φ₀` is the unique non-implied necessary condition
in `Φ`. -/
theorem nonImpliedNecessaryConditionsOn_eq_singleton_of_least_truthSpace
    {S : Set X} {Φ : Set (X → Bool)} {φ₀ : X → Bool}
    (hφ₀ : φ₀ ∈ necessaryConditionsOn S Φ)
    (hleast : ∀ φ' ∈ necessaryConditionsOn S Φ, truthSpace φ₀ ⊆ truthSpace φ') :
    nonImpliedNecessaryConditionsOn S Φ = {φ₀} := by
  ext φ
  rw [mem_nonImpliedNecessaryConditionsOn_iff,
    isNonImpliedNecessaryOn_iff_eq_of_truthSpace_subset, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hφ, hmin⟩
    exact (hmin φ₀ hφ₀ (hleast φ hφ)).symm
  · rintro rfl
    refine ⟨hφ₀, fun φ' hφ' hsub ↦ ?_⟩
    exact truthSpace_inj.mp (Set.Subset.antisymm hsub (hleast φ' hφ'))

/-- Two-condition Venn-diagram classification: if `S ⊆ truthSpace φ₂` and
`truthSpace φ₂ ⊂ truthSpace φ₁`, then within `{φ₁, φ₂}` both conditions are necessary on `S`,
`φ₂` strictly implies `φ₁`, and `φ₂` is the unique non-implied necessary condition. -/
theorem nonImpliedNecessaryConditionsOn_pair_of_ssubset
    {S : Set X} {φ₁ φ₂ : X → Bool}
    (hS : S ⊆ truthSpace φ₂) (hssub : truthSpace φ₂ ⊂ truthSpace φ₁) :
    φ₁ ∈ necessaryConditionsOn S {φ₁, φ₂} ∧
      φ₂ ∈ necessaryConditionsOn S {φ₁, φ₂} ∧
      implicationFn φ₁ φ₂ = true ∧
      implicationFn φ₂ φ₁ = false ∧
      nonImpliedNecessaryConditionsOn S {φ₁, φ₂} = {φ₂} ∧
      φ₁ ∉ nonImpliedNecessaryConditionsOn S {φ₁, φ₂} := by
  have hnec₂ : IsNecessaryOn S φ₂ := isNecessaryOn_iff_subset_truthSpace.mpr hS
  have hnec₁ : IsNecessaryOn S φ₁ :=
    isNecessaryOn_iff_subset_truthSpace.mpr (hS.trans hssub.subset)
  have hmem₁ : φ₁ ∈ necessaryConditionsOn S {φ₁, φ₂} := ⟨by simp, hnec₁⟩
  have hmem₂ : φ₂ ∈ necessaryConditionsOn S {φ₁, φ₂} := ⟨by simp, hnec₂⟩
  have himp₁₂ : implicationFn φ₁ φ₂ = true := implicationFn_eq_true_iff.mpr hssub.subset
  have himp₂₁ : implicationFn φ₂ φ₁ = false := implicationFn_eq_false_iff.mpr hssub.not_subset
  have hnonimp : nonImpliedNecessaryConditionsOn S {φ₁, φ₂} = {φ₂} := by
    apply nonImpliedNecessaryConditionsOn_eq_singleton_of_least_truthSpace hmem₂
    intro φ' hφ'
    rcases hφ'.1 with rfl | rfl
    · exact hssub.subset
    · exact Set.Subset.rfl
  have hne₁₂ : φ₁ ≠ φ₂ := by
    intro heq
    subst heq
    exact hssub.ne rfl
  refine ⟨hmem₁, hmem₂, himp₁₂, himp₂₁, hnonimp, ?_⟩
  rw [hnonimp, Set.mem_singleton_iff]
  exact hne₁₂

end Conditions

/-! ### Single-objective specializations of necessity and non-implied necessity -/

section SingleNecessary

variable {α : Type*}

/-- Single-objective necessity predicate: a condition `φ : ↥X → Bool` on the feasible set `X` is
necessary for $\epsilon$-optimality if it evaluates to `true` on every feasible solution in
`epsOptimalSpace X f xStar ε`. -/
def IsSingleNecessary (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ) (φ : ↥X → Bool) : Prop :=
  IsNecessaryOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) φ

theorem isSingleNecessary_def (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ) (φ : ↥X → Bool) :
    IsSingleNecessary X f xStar ε φ =
      IsNecessaryOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) φ :=
  rfl

@[simp, grind =]
theorem isSingleNecessary_iff {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ} {φ : ↥X → Bool} :
    IsSingleNecessary X f xStar ε φ ↔
      ∀ x : ↥X, f x.1 ≤ (1 + ε) * f xStar → φ x = true := by
  simp [isSingleNecessary_def, IsNecessaryOn, epsOptimalSpace]

/-- Truth-space inclusion characterization $\mathcal{X}^\epsilon \subseteq \mathcal{I}_\phi$ of
single-objective necessity. -/
theorem isSingleNecessary_iff_subset_truthSpace
    {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ} {φ : ↥X → Bool} :
    IsSingleNecessary X f xStar ε φ ↔
      Subtype.val ⁻¹' epsOptimalSpace X f xStar ε ⊆ truthSpace φ :=
  Iff.rfl

/-- Set $\Phi^{\mathcal{X}^\epsilon}$ of single-objective necessary conditions in `Φ`. -/
def singleNecessaryConditions (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ)
    (Φ : Set (↥X → Bool)) : Set (↥X → Bool) :=
  necessaryConditionsOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) Φ

theorem singleNecessaryConditions_def (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ)
    (Φ : Set (↥X → Bool)) :
    singleNecessaryConditions X f xStar ε Φ =
      necessaryConditionsOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) Φ :=
  rfl

@[simp, grind =]
theorem mem_singleNecessaryConditions_iff {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    φ ∈ singleNecessaryConditions X f xStar ε Φ ↔
      φ ∈ Φ ∧ IsSingleNecessary X f xStar ε φ :=
  Iff.rfl

/-- Anti-monotonicity of single-objective necessary conditions in the suboptimality tolerance
`ε` when `0 ≤ f xStar`. -/
theorem singleNecessaryConditions_antitone {X : Set α} {f : α → ℝ} {xStar : α} {ε₁ ε₂ : ℝ}
    (hf : 0 ≤ f xStar) (hε : ε₁ ≤ ε₂) (Φ : Set (↥X → Bool)) :
    singleNecessaryConditions X f xStar ε₂ Φ ⊆ singleNecessaryConditions X f xStar ε₁ Φ :=
  necessaryConditionsOn_antitone (Set.preimage_mono (epsOptimalSpace_mono hf hε)) Φ

/-- Single-objective non-implied necessity predicate on `epsOptimalSpace X f xStar ε`. -/
def IsSingleNonImpliedNecessary (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ)
    (Φ : Set (↥X → Bool)) (φ : ↥X → Bool) : Prop :=
  IsNonImpliedNecessaryOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) Φ φ

theorem isSingleNonImpliedNecessary_def (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ)
    (Φ : Set (↥X → Bool)) (φ : ↥X → Bool) :
    IsSingleNonImpliedNecessary X f xStar ε Φ φ =
      IsNonImpliedNecessaryOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) Φ φ :=
  rfl

@[simp, grind =]
theorem isSingleNonImpliedNecessary_iff {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    IsSingleNonImpliedNecessary X f xStar ε Φ φ ↔
      φ ∈ singleNecessaryConditions X f xStar ε Φ ∧
        ∀ φ' ∈ singleNecessaryConditions X f xStar ε Φ \ {φ}, implicationFn φ φ' = false :=
  Iff.rfl

/-- Set $\overline{\Phi}^{\mathcal{X}^\epsilon}$ of single-objective non-implied necessary
conditions in `Φ`. -/
def singleNonImpliedNecessaryConditions (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ)
    (Φ : Set (↥X → Bool)) : Set (↥X → Bool) :=
  nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) Φ

theorem singleNonImpliedNecessaryConditions_def (X : Set α) (f : α → ℝ) (xStar : α) (ε : ℝ)
    (Φ : Set (↥X → Bool)) :
    singleNonImpliedNecessaryConditions X f xStar ε Φ =
      nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' epsOptimalSpace X f xStar ε) Φ :=
  rfl

@[simp, grind =]
theorem mem_singleNonImpliedNecessaryConditions_iff {X : Set α} {f : α → ℝ} {xStar : α} {ε : ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    φ ∈ singleNonImpliedNecessaryConditions X f xStar ε Φ ↔
      IsSingleNonImpliedNecessary X f xStar ε Φ φ :=
  Iff.rfl

end SingleNecessary

/-! ### Worked one-dimensional threshold family on $\mathbb{R}$ -/

section ThresholdExample

/-- One-dimensional threshold condition $\phi_c(x) = (x \ge c)$ on $\mathbb{R}$. -/
noncomputable def thresholdCond (c : ℝ) : ℝ → Bool :=
  fun x ↦ @decide (c ≤ x) (Classical.propDecidable _)

theorem thresholdCond_def (c : ℝ) :
    thresholdCond c = fun x ↦ @decide (c ≤ x) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
theorem thresholdCond_eq_true_iff {c x : ℝ} :
    thresholdCond c x = true ↔ c ≤ x := by
  rw [thresholdCond_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =]
theorem thresholdCond_eq_false_iff {c x : ℝ} :
    thresholdCond c x = false ↔ x < c := by
  rw [thresholdCond_def]
  exact (@decide_eq_false_iff_not (c ≤ x) (Classical.propDecidable _)).trans not_le

@[simp, grind =]
theorem truthSpace_thresholdCond (c : ℝ) :
    truthSpace (thresholdCond c) = Set.Ici c := by
  ext x
  simp

/-- Distinct real thresholds determine distinct boolean threshold conditions on $\mathbb{R}$. -/
theorem thresholdCond_injective : Function.Injective thresholdCond := by
  intro c₁ c₂ h
  have h₁ : c₂ ≤ c₁ := by
    have ht : thresholdCond c₁ c₁ = true := thresholdCond_eq_true_iff.mpr le_rfl
    exact thresholdCond_eq_true_iff.mp (h ▸ ht)
  have h₂ : c₁ ≤ c₂ := by
    have ht : thresholdCond c₂ c₂ = true := thresholdCond_eq_true_iff.mpr le_rfl
    exact thresholdCond_eq_true_iff.mp (h.symm ▸ ht)
  exact le_antisymm h₂ h₁

@[simp]
theorem thresholdCond_inj {c₁ c₂ : ℝ} :
    thresholdCond c₁ = thresholdCond c₂ ↔ c₁ = c₂ :=
  thresholdCond_injective.eq_iff

/-- Threshold condition `thresholdCond c₂` implies `thresholdCond c₁` if and only if `c₁ ≤ c₂`. -/
theorem implicationFn_thresholdCond_eq_true_iff {c₁ c₂ : ℝ} :
    implicationFn (thresholdCond c₁) (thresholdCond c₂) = true ↔ c₁ ≤ c₂ := by
  simp [Set.Ici_subset_Ici]

/-- Threshold condition `thresholdCond c₂` fails to imply `thresholdCond c₁` if and only if
`c₂ < c₁`. -/
theorem implicationFn_thresholdCond_eq_false_iff {c₁ c₂ : ℝ} :
    implicationFn (thresholdCond c₁) (thresholdCond c₂) = false ↔ c₂ < c₁ := by
  simp [Set.Ici_subset_Ici]

/-- Full family $\Phi = \{\phi_c \mid c \in \mathbb{R}\}$ of real lower-threshold conditions. -/
noncomputable def thresholdCondSet : Set (ℝ → Bool) :=
  Set.range thresholdCond

theorem thresholdCondSet_def : thresholdCondSet = Set.range thresholdCond :=
  rfl

@[simp, grind =]
theorem mem_thresholdCondSet_iff {φ : ℝ → Bool} :
    φ ∈ thresholdCondSet ↔ ∃ c : ℝ, thresholdCond c = φ :=
  Iff.rfl

/-- On a nonempty closed interval `[a, b]`, `thresholdCond c` is necessary if and only if
`c ≤ a`. -/
theorem isNecessaryOn_Icc_thresholdCond_iff {a b c : ℝ} (hab : a ≤ b) :
    IsNecessaryOn (Set.Icc a b) (thresholdCond c) ↔ c ≤ a := by
  constructor
  · intro h
    exact thresholdCond_eq_true_iff.mp (h a ⟨le_rfl, hab⟩)
  · intro hca x hx
    exact thresholdCond_eq_true_iff.mpr (hca.trans hx.1)

/-- On the target interval $[0, 1] \subseteq \mathbb{R}$, the necessary conditions in
`thresholdCondSet` are precisely $\{\phi_c \mid c \le 0\}$. -/
theorem necessaryConditionsOn_Icc_zero_one_thresholdCondSet :
    necessaryConditionsOn (Set.Icc (0 : ℝ) 1) thresholdCondSet =
      {φ | ∃ c ≤ 0, φ = thresholdCond c} := by
  ext φ
  simp only [mem_necessaryConditionsOn_iff, mem_thresholdCondSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c, rfl⟩, hnec⟩
    exact ⟨c, (isNecessaryOn_Icc_thresholdCond_iff (by norm_num)).mp hnec, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, rfl⟩, (isNecessaryOn_Icc_thresholdCond_iff (by norm_num)).mpr hc⟩

/-- The set of necessary threshold conditions on $[0, 1]$ is infinite. -/
theorem infinite_necessaryConditionsOn_Icc_zero_one_thresholdCondSet :
    (necessaryConditionsOn (Set.Icc (0 : ℝ) 1) thresholdCondSet).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ thresholdCond (-(n : ℝ))) ?_ ?_
  · intro m n hmn
    have hcast : (-(m : ℝ)) = -(n : ℝ) := thresholdCond_injective hmn
    exact Nat.cast_injective (neg_inj.mp hcast)
  · intro n
    rw [necessaryConditionsOn_Icc_zero_one_thresholdCondSet]
    exact ⟨-(n : ℝ), neg_nonpos.mpr (Nat.cast_nonneg n), rfl⟩

/-- On the target interval $[0, 1] \subseteq \mathbb{R}$, `thresholdCond 0` ($x \ge 0$) is the
unique non-implied necessary condition in `thresholdCondSet`. -/
theorem nonImpliedNecessaryConditionsOn_Icc_zero_one_thresholdCondSet :
    nonImpliedNecessaryConditionsOn (Set.Icc (0 : ℝ) 1) thresholdCondSet = {thresholdCond 0} := by
  apply nonImpliedNecessaryConditionsOn_eq_singleton_of_least_truthSpace
  · rw [necessaryConditionsOn_Icc_zero_one_thresholdCondSet]
    exact ⟨0, le_rfl, rfl⟩
  · intro φ' hφ'
    rw [necessaryConditionsOn_Icc_zero_one_thresholdCondSet] at hφ'
    rcases hφ' with ⟨c, hc, rfl⟩
    simpa [Set.Ici_subset_Ici] using hc

end ThresholdExample

/-! ### Constrained variable sums $\Phi_{\mathbf{d}}$ and optimal threshold computation -/

section LinearSumConditions

section BinaryAndIndicator

variable {ι : Type*}

/-- Binary indicator vector of a finite index subset `R : Finset ι`, mapping `i ∈ R` to `1` and
`i ∉ R` to `0`. -/
noncomputable def indicatorVec (R : Finset ι) : ι → ℝ :=
  fun i ↦ @ite ℝ (i ∈ R) (Classical.propDecidable _) 1 0

theorem indicatorVec_def (R : Finset ι) :
    indicatorVec R = fun i ↦ @ite ℝ (i ∈ R) (Classical.propDecidable _) 1 0 :=
  rfl

@[simp, grind =]
theorem indicatorVec_of_mem {R : Finset ι} {i : ι} (hi : i ∈ R) :
    indicatorVec R i = 1 := by
  rw [indicatorVec_def]
  dsimp only
  split_ifs
  rfl

@[simp, grind =]
theorem indicatorVec_of_notMem {R : Finset ι} {i : ι} (hi : i ∉ R) :
    indicatorVec R i = 0 := by
  rw [indicatorVec_def]
  dsimp only
  split_ifs
  rfl

/-- Bridge identifying `indicatorVec R` with `(R : Set ι).indicator 1`. -/
theorem indicatorVec_eq_setIndicator (R : Finset ι) :
    indicatorVec R = (R : Set ι).indicator (1 : ι → ℝ) := by
  ext i
  by_cases hi : i ∈ R
  · simp [hi]
  · simp [hi]

/-- Evaluation of `indicatorVec R` via `if i ∈ R then 1 else 0` when `[DecidableEq ι]` is
available. -/
theorem indicatorVec_apply [DecidableEq ι] (R : Finset ι) (i : ι) :
    indicatorVec R i = if i ∈ R then 1 else 0 := by
  by_cases hi : i ∈ R
  · simp [hi]
  · simp [hi]

/-- Every finite-subset indicator vector is a binary `{0, 1}` vector (`Optimization.IsBinaryVec`).
-/
theorem isBinaryVec_indicatorVec (R : Finset ι) : Optimization.IsBinaryVec (indicatorVec R) := by
  rw [Optimization.isBinaryVec_iff]
  intro i
  rw [Optimization.isBinary_iff]
  classical
  by_cases hi : i ∈ R
  · exact Or.inr (indicatorVec_of_mem hi)
  · exact Or.inl (indicatorVec_of_notMem hi)

/-- Taking the inner product with `indicatorVec R` sums the coordinates of `x` indexed by `R`. -/
@[simp, grind =]
theorem dotProduct_indicatorVec [Fintype ι] (R : Finset ι) (x : ι → ℝ) :
    dotProduct (indicatorVec R) x = ∑ i ∈ R, x i := by
  classical
  change ∑ i : ι, indicatorVec R i * x i = ∑ i ∈ R, x i
  have hterm : ∀ i : ι, indicatorVec R i * x i = if i ∈ R then x i else 0 := by
    intro i
    by_cases hi : i ∈ R
    · simp [hi]
    · simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

end BinaryAndIndicator

section FintypeLinearSum

variable {ι : Type*} [Fintype ι]

/-- Constrained linear-sum condition $\phi_{\mathbf{d}}^c(\mathbf{x}) = (\mathbf{d}^\top\mathbf{x}
\ge c)$ restricted to a feasible subset `X : Set (ι → ℝ)`. -/
noncomputable def linearSumCond (X : Set (ι → ℝ)) (d : ι → ℝ) (c : ℝ) : ↥X → Bool :=
  fun x ↦ @decide (c ≤ dotProduct d x.1) (Classical.propDecidable _)

theorem linearSumCond_def (X : Set (ι → ℝ)) (d : ι → ℝ) (c : ℝ) :
    linearSumCond X d c = fun x ↦ @decide (c ≤ dotProduct d x.1) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
theorem linearSumCond_eq_true_iff {X : Set (ι → ℝ)} {d : ι → ℝ} {c : ℝ} {x : ↥X} :
    linearSumCond X d c x = true ↔ c ≤ dotProduct d x.1 := by
  rw [linearSumCond_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =]
theorem linearSumCond_eq_false_iff {X : Set (ι → ℝ)} {d : ι → ℝ} {c : ℝ} {x : ↥X} :
    linearSumCond X d c x = false ↔ dotProduct d x.1 < c := by
  rw [linearSumCond_def]
  exact (@decide_eq_false_iff_not (c ≤ dotProduct d x.1) (Classical.propDecidable _)).trans not_le

@[simp, grind =]
theorem truthSpace_linearSumCond (X : Set (ι → ℝ)) (d : ι → ℝ) (c : ℝ) :
    truthSpace (linearSumCond X d c) = {x : ↥X | c ≤ dotProduct d x.1} := by
  ext x
  simp

/-- Larger lower-bound thresholds define smaller truth spaces for `linearSumCond X d`. -/
theorem truthSpace_linearSumCond_antitone (X : Set (ι → ℝ)) (d : ι → ℝ) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    truthSpace (linearSumCond X d c₂) ⊆ truthSpace (linearSumCond X d c₁) := by
  intro x hx
  rw [truthSpace_linearSumCond] at hx ⊢
  exact hc.trans hx

/-- Whenever `c₁ ≤ c₂`, `linearSumCond X d c₂` implies `linearSumCond X d c₁` across `X`. -/
theorem implicationFn_linearSumCond_of_le (X : Set (ι → ℝ)) (d : ι → ℝ) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    implicationFn (linearSumCond X d c₁) (linearSumCond X d c₂) = true :=
  implicationFn_eq_true_iff.mpr (truthSpace_linearSumCond_antitone X d hc)

/-- Family $\Phi_{\mathbf{d}} = \{\phi_{\mathbf{d}}^c \mid c \in \mathbb{R}\}$ of linear-sum
threshold conditions on a feasible space `X`. -/
noncomputable def linearSumCondSet (X : Set (ι → ℝ)) (d : ι → ℝ) : Set (↥X → Bool) :=
  Set.range (linearSumCond X d)

theorem linearSumCondSet_def (X : Set (ι → ℝ)) (d : ι → ℝ) :
    linearSumCondSet X d = Set.range (linearSumCond X d) :=
  rfl

@[simp, grind =]
theorem mem_linearSumCondSet_iff {X : Set (ι → ℝ)} {d : ι → ℝ} {φ : ↥X → Bool} :
    φ ∈ linearSumCondSet X d ↔ ∃ c : ℝ, linearSumCond X d c = φ :=
  Iff.rfl

/-- Every `linearSumCond X d c` belongs to `linearSumCondSet X d`. -/
theorem linearSumCond_mem_linearSumCondSet (X : Set (ι → ℝ)) (d : ι → ℝ) (c : ℝ) :
    linearSumCond X d c ∈ linearSumCondSet X d :=
  ⟨c, rfl⟩

/-- Nonnegative-threshold family $\{\phi_{\mathbf{d}}^c \mid c \in \mathbb{R}_+\}$ of linear-sum
conditions restricted to `0 ≤ c`. -/
noncomputable def nonnegLinearSumCondSet (X : Set (ι → ℝ)) (d : ι → ℝ) : Set (↥X → Bool) :=
  linearSumCond X d '' Set.Ici 0

theorem nonnegLinearSumCondSet_def (X : Set (ι → ℝ)) (d : ι → ℝ) :
    nonnegLinearSumCondSet X d = linearSumCond X d '' Set.Ici 0 :=
  rfl

@[simp, grind =]
theorem mem_nonnegLinearSumCondSet_iff {X : Set (ι → ℝ)} {d : ι → ℝ} {φ : ↥X → Bool} :
    φ ∈ nonnegLinearSumCondSet X d ↔ ∃ c ≥ (0 : ℝ), linearSumCond X d c = φ := by
  simp [nonnegLinearSumCondSet_def]

/-- Necessity of `linearSumCond X d c` on a subset `S ⊆ X` is equivalent to `c` bounding
`dotProduct d x` from below for all `x ∈ S`. -/
theorem isNecessaryOn_linearSumCond_iff_of_subset {X S : Set (ι → ℝ)} (hSX : S ⊆ X)
    {d : ι → ℝ} {c : ℝ} :
    IsNecessaryOn (Subtype.val ⁻¹' S) (linearSumCond X d c) ↔
      ∀ x ∈ S, c ≤ dotProduct d x := by
  constructor
  · intro h x hx
    exact linearSumCond_eq_true_iff.mp (h ⟨x, hSX hx⟩ hx)
  · intro h x hx
    exact linearSumCond_eq_true_iff.mpr (h x.1 hx)

/-- Membership of `linearSumCond X d c` in `necessaryConditionsOn (Subtype.val ⁻¹' S)
(linearSumCondSet X d)` for `S ⊆ X`. -/
theorem linearSumCond_mem_necessaryConditionsOn_iff_of_subset {X S : Set (ι → ℝ)}
    (hSX : S ⊆ X) {d : ι → ℝ} {c : ℝ} :
    linearSumCond X d c ∈ necessaryConditionsOn (Subtype.val ⁻¹' S) (linearSumCondSet X d) ↔
      ∀ x ∈ S, c ≤ dotProduct d x := by
  rw [mem_necessaryConditionsOn_iff, isNecessaryOn_linearSumCond_iff_of_subset hSX]
  exact and_iff_right (linearSumCond_mem_linearSumCondSet X d c)

/-- Infimum threshold $c^\star = \inf_{\mathbf{x} \in S} \mathbf{d}^\top \mathbf{x}$ of a linear
functional `dotProduct d` over a subset `S : Set (ι → ℝ)`. -/
noncomputable def singleObjOptimalThreshold (S : Set (ι → ℝ)) (d : ι → ℝ) : ℝ :=
  sInf ((dotProduct d) '' S)

theorem singleObjOptimalThreshold_def (S : Set (ι → ℝ)) (d : ι → ℝ) :
    singleObjOptimalThreshold S d = sInf ((dotProduct d) '' S) :=
  rfl

/-- For every `x ∈ S`, `singleObjOptimalThreshold S d ≤ dotProduct d x` whenever `(dotProduct d) ''
S` is bounded below. -/
theorem singleObjOptimalThreshold_le {S : Set (ι → ℝ)} {d : ι → ℝ} {x : ι → ℝ}
    (hbdd : BddBelow ((dotProduct d) '' S)) (hx : x ∈ S) :
    singleObjOptimalThreshold S d ≤ dotProduct d x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Greatest-lower-bound property of `singleObjOptimalThreshold S d` on a nonempty subset `S`. -/
theorem le_singleObjOptimalThreshold {S : Set (ι → ℝ)} {d : ι → ℝ} {c : ℝ}
    (hS : S.Nonempty) (hc : ∀ x ∈ S, c ≤ dotProduct d x) :
    c ≤ singleObjOptimalThreshold S d := by
  refine le_csInf (hS.image (dotProduct d)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

/-- Anti-monotonicity of `singleObjOptimalThreshold` with respect to set inclusion: minimizing over
a smaller nonempty subset `S₁ ⊆ S₂` yields a threshold at least as large as over `S₂`. -/
theorem singleObjOptimalThreshold_antitone {S₁ S₂ : Set (ι → ℝ)} {d : ι → ℝ}
    (hsub : S₁ ⊆ S₂) (hS₁ : S₁.Nonempty) (hbdd₂ : BddBelow ((dotProduct d) '' S₂)) :
    singleObjOptimalThreshold S₂ d ≤ singleObjOptimalThreshold S₁ d :=
  le_singleObjOptimalThreshold hS₁ fun _ hx ↦ singleObjOptimalThreshold_le hbdd₂ (hsub hx)

/-- When `dotProduct d` attains its minimum over `S` at `x₀ ∈ S`, `singleObjOptimalThreshold S d`
equals `dotProduct d x₀`. -/
theorem singleObjOptimalThreshold_eq_of_isMinOn {S : Set (ι → ℝ)} {d : ι → ℝ} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ S) (hmin : IsMinOn (dotProduct d) S x₀) :
    singleObjOptimalThreshold S d = dotProduct d x₀ := by
  have hbdd : BddBelow ((dotProduct d) '' S) := by
    refine ⟨dotProduct d x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  exact le_antisymm (singleObjOptimalThreshold_le hbdd hx₀)
    (le_singleObjOptimalThreshold ⟨x₀, hx₀⟩ fun x hx ↦ hmin hx)

/-- Decomposition of `singleObjOptimalThreshold` across a nonempty finite indexed union of
nonempty bounded-below pieces. -/
theorem singleObjOptimalThreshold_biUnion_finset {κ : Type*} {P : Finset κ}
    {S : κ → Set (ι → ℝ)} {d : ι → ℝ}
    (hP : P.Nonempty) (hSne : ∀ k ∈ P, (S k).Nonempty)
    (hbdd : ∀ k ∈ P, BddBelow ((dotProduct d) '' S k)) :
    singleObjOptimalThreshold (⋃ k ∈ P, S k) d =
      P.inf' hP (fun k ↦ singleObjOptimalThreshold (S k) d) := by
  have hbddU : BddBelow ((dotProduct d) '' (⋃ k ∈ P, S k)) := by
    refine ⟨P.inf' hP (fun k ↦ singleObjOptimalThreshold (S k) d), ?_⟩
    rintro _ ⟨x, hxU, rfl⟩
    rcases Set.mem_iUnion₂.mp hxU with ⟨k, hkP, hxk⟩
    exact (Finset.inf'_le _ hkP).trans (singleObjOptimalThreshold_le (hbdd k hkP) hxk)
  apply le_antisymm
  · obtain ⟨k, hkP, hkeq⟩ := Finset.exists_mem_eq_inf' hP
      (fun k ↦ singleObjOptimalThreshold (S k) d)
    rw [hkeq]
    exact singleObjOptimalThreshold_antitone (Set.subset_biUnion_of_mem hkP) (hSne k hkP) hbddU
  · obtain ⟨k₀, hk₀P⟩ := hP
    obtain ⟨x₀, hx₀⟩ := hSne k₀ hk₀P
    have hUne : (⋃ k ∈ P, S k).Nonempty := ⟨x₀, Set.mem_biUnion hk₀P hx₀⟩
    refine le_singleObjOptimalThreshold hUne fun x hxU ↦ ?_
    rcases Set.mem_iUnion₂.mp hxU with ⟨k, hkP, hxk⟩
    exact (Finset.inf'_le _ hkP).trans (singleObjOptimalThreshold_le (hbdd k hkP) hxk)

/-- Uniqueness of the non-implied necessary linear-sum condition on any nonempty subset `S ⊆ X`
on which `dotProduct d` is bounded below: `linearSumCond X d (singleObjOptimalThreshold S d)` is
the unique non-implied necessary condition in `linearSumCondSet X d`. -/
theorem nonImpliedNecessaryConditionsOn_linearSumCondSet_eq_singleton
    {X S : Set (ι → ℝ)} {d : ι → ℝ}
    (hSX : S ⊆ X) (hS : S.Nonempty) (hbdd : BddBelow ((dotProduct d) '' S)) :
    nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' S) (linearSumCondSet X d) =
      {linearSumCond X d (singleObjOptimalThreshold S d)} := by
  apply nonImpliedNecessaryConditionsOn_eq_singleton_of_least_truthSpace
  · rw [linearSumCond_mem_necessaryConditionsOn_iff_of_subset hSX]
    exact fun x hx ↦ singleObjOptimalThreshold_le hbdd hx
  · intro φ' hφ'
    rcases hφ' with ⟨⟨c, rfl⟩, hnec⟩
    have hc : c ≤ singleObjOptimalThreshold S d :=
      le_singleObjOptimalThreshold hS
        ((isNecessaryOn_linearSumCond_iff_of_subset hSX).mp hnec)
    exact truthSpace_linearSumCond_antitone X d hc

/-- Uniqueness of the non-implied necessary condition in the nonnegative-threshold family
`nonnegLinearSumCondSet X d`: whenever `dotProduct d` is nonnegative across `S ⊆ X` (`hS :
S.Nonempty`), `0 ≤ singleObjOptimalThreshold S d` holds and
`linearSumCond X d (singleObjOptimalThreshold S d)` is the unique non-implied necessary condition
in `nonnegLinearSumCondSet X d`. -/
theorem nonImpliedNecessaryConditionsOn_nonnegLinearSumCondSet_eq_singleton
    {X S : Set (ι → ℝ)} {d : ι → ℝ}
    (hSX : S ⊆ X) (hS : S.Nonempty) (hnonneg : ∀ x ∈ S, 0 ≤ dotProduct d x) :
    nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' S) (nonnegLinearSumCondSet X d) =
      {linearSumCond X d (singleObjOptimalThreshold S d)} := by
  have hbdd : BddBelow ((dotProduct d) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnonneg x hx
  have hc0 : 0 ≤ singleObjOptimalThreshold S d := le_singleObjOptimalThreshold hS hnonneg
  apply nonImpliedNecessaryConditionsOn_eq_singleton_of_least_truthSpace
  · rw [mem_necessaryConditionsOn_iff, mem_nonnegLinearSumCondSet_iff,
      isNecessaryOn_linearSumCond_iff_of_subset hSX]
    exact ⟨⟨singleObjOptimalThreshold S d, hc0, rfl⟩,
      fun x hx ↦ singleObjOptimalThreshold_le hbdd hx⟩
  · intro φ' hφ'
    rw [mem_necessaryConditionsOn_iff, mem_nonnegLinearSumCondSet_iff] at hφ'
    rcases hφ' with ⟨⟨c, _, rfl⟩, hnec⟩
    exact truthSpace_linearSumCond_antitone X d
      (le_singleObjOptimalThreshold hS ((isNecessaryOn_linearSumCond_iff_of_subset hSX).mp hnec))

/-- Attainment form of non-implied necessary condition uniqueness for `linearSumCondSet X d`
whenever `dotProduct d` attains its minimum over `S ⊆ X` at `x₀ ∈ S`. -/
theorem nonImpliedNecessaryConditionsOn_linearSumCondSet_of_isMinOn
    {X S : Set (ι → ℝ)} {d : ι → ℝ} {x₀ : ι → ℝ}
    (hSX : S ⊆ X) (hx₀ : x₀ ∈ S) (hmin : IsMinOn (dotProduct d) S x₀) :
    nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' S) (linearSumCondSet X d) =
      {linearSumCond X d (dotProduct d x₀)} := by
  have hbdd : BddBelow ((dotProduct d) '' S) := by
    refine ⟨dotProduct d x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  rw [nonImpliedNecessaryConditionsOn_linearSumCondSet_eq_singleton hSX ⟨x₀, hx₀⟩ hbdd,
    singleObjOptimalThreshold_eq_of_isMinOn hx₀ hmin]

/-- Single-objective optimal linear-sum threshold
$c^\star = \inf_{\mathbf{x} \in \mathcal{X}^\epsilon} \mathbf{d}^\top \mathbf{x}$ computed over
`epsOptimalSpace X f xStar ε`. -/
noncomputable def alg1Threshold (X : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (xStar : ι → ℝ) (ε : ℝ)
    (d : ι → ℝ) : ℝ :=
  singleObjOptimalThreshold (epsOptimalSpace X f xStar ε) d

theorem alg1Threshold_def (X : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (xStar : ι → ℝ) (ε : ℝ)
    (d : ι → ℝ) :
    alg1Threshold X f xStar ε d = singleObjOptimalThreshold (epsOptimalSpace X f xStar ε) d :=
  rfl

/-- When `dotProduct d` attains its minimum on `epsOptimalSpace X f xStar ε` at `xMin`,
`alg1Threshold X f xStar ε d` equals `dotProduct d xMin`. -/
theorem alg1Threshold_eq_of_isMinOn {X : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {xStar : ι → ℝ}
    {ε : ℝ} {d : ι → ℝ} {xMin : ι → ℝ}
    (hxMin : xMin ∈ epsOptimalSpace X f xStar ε)
    (hmin : IsMinOn (dotProduct d) (epsOptimalSpace X f xStar ε) xMin) :
    alg1Threshold X f xStar ε d = dotProduct d xMin :=
  singleObjOptimalThreshold_eq_of_isMinOn hxMin hmin

/-- Anti-monotonicity of `alg1Threshold` in the suboptimality tolerance `ε`: allowing larger cost
deviations `ε₁ ≤ ε₂` can only decrease or preserve the minimum required sum `c*`. -/
theorem alg1Threshold_antitone {X : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {xStar : ι → ℝ}
    {ε₁ ε₂ : ℝ} {d : ι → ℝ}
    (hxStar : xStar ∈ X) (hf : 0 ≤ f xStar) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂)
    (hbdd₂ : BddBelow ((dotProduct d) '' epsOptimalSpace X f xStar ε₂)) :
    alg1Threshold X f xStar ε₂ d ≤ alg1Threshold X f xStar ε₁ d :=
  singleObjOptimalThreshold_antitone (epsOptimalSpace_mono hf hε)
    (epsOptimalSpace_nonempty hxStar hf hε₁) hbdd₂

/-- Single-objective uniqueness theorem: when `xStar ∈ X`, `0 ≤ f xStar`, `0 ≤ ε`, and
`dotProduct d` is bounded below on `epsOptimalSpace X f xStar ε`, the condition
`linearSumCond X d (alg1Threshold X f xStar ε d)` is the unique non-implied necessary condition in
`linearSumCondSet X d`. -/
theorem singleNonImpliedNecessaryConditions_linearSumCondSet_eq_singleton
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {xStar : ι → ℝ} {ε : ℝ} {d : ι → ℝ}
    (hxStar : xStar ∈ X) (hf : 0 ≤ f xStar) (hε : 0 ≤ ε)
    (hbdd : BddBelow ((dotProduct d) '' epsOptimalSpace X f xStar ε)) :
    singleNonImpliedNecessaryConditions X f xStar ε (linearSumCondSet X d) =
      {linearSumCond X d (alg1Threshold X f xStar ε d)} :=
  nonImpliedNecessaryConditionsOn_linearSumCondSet_eq_singleton
    (epsOptimalSpace_subset X f xStar ε)
    (epsOptimalSpace_nonempty hxStar hf hε) hbdd

/-- Single-objective attainment theorem: when `dotProduct d` attains its minimum over
`epsOptimalSpace X f xStar ε` at `xMin`, `alg1Threshold` equals `dotProduct d xMin` and yields the
unique non-implied necessary condition in `linearSumCondSet X d`. -/
theorem singleNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {xStar : ι → ℝ} {ε : ℝ} {d : ι → ℝ} {xMin : ι → ℝ}
    (hxMin : xMin ∈ epsOptimalSpace X f xStar ε)
    (hmin : IsMinOn (dotProduct d) (epsOptimalSpace X f xStar ε) xMin) :
    alg1Threshold X f xStar ε d = dotProduct d xMin ∧
      singleNonImpliedNecessaryConditions X f xStar ε (linearSumCondSet X d) =
        {linearSumCond X d (alg1Threshold X f xStar ε d)} := by
  have heq : alg1Threshold X f xStar ε d = dotProduct d xMin :=
    alg1Threshold_eq_of_isMinOn hxMin hmin
  refine ⟨heq, ?_⟩
  rw [singleNonImpliedNecessaryConditions_def, heq]
  exact nonImpliedNecessaryConditionsOn_linearSumCondSet_of_isMinOn
    (epsOptimalSpace_subset X f xStar ε) hxMin hmin

private lemma continuous_dotProduct_left (d : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ dotProduct d x) := by
  classical
  change Continuous (fun x : ι → ℝ ↦ ∑ i ∈ Finset.univ, d i * x i)
  refine Finset.induction_on Finset.univ ?_ ?_
  · simpa using (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ))
  · intro i s hi ih
    simp_rw [Finset.sum_insert hi]
    exact Continuous.add (Continuous.mul continuous_const (continuous_apply i)) ih

/-- End-to-end existence and uniqueness on compact feasible sets: for a continuous nonnegative
objective `f` on a nonempty compact `X : Set (ι → ℝ)` and `0 ≤ ε`, a global minimizer `xStar ∈
Optimization.argminOn X f` exists, `dotProduct d` attains its minimum
`alg1Threshold X f xStar ε d` on `epsOptimalSpace X f xStar ε`, and
`linearSumCond X d (alg1Threshold X f xStar ε d)` is the unique non-implied necessary condition in
`linearSumCondSet X d`. -/
theorem exists_argMin_and_alg1Threshold_of_isCompact
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {ε : ℝ} (d : ι → ℝ)
    (hXne : X.Nonempty) (hXcomp : IsCompact X) (hfcont : ContinuousOn f X)
    (hfnonneg : ∀ x ∈ X, 0 ≤ f x) (hε : 0 ≤ ε) :
    ∃ xStar ∈ Optimization.argminOn X f,
      (∃ xMin ∈ epsOptimalSpace X f xStar ε,
        IsMinOn (dotProduct d) (epsOptimalSpace X f xStar ε) xMin ∧
          alg1Threshold X f xStar ε d = dotProduct d xMin) ∧
        singleNonImpliedNecessaryConditions X f xStar ε (linearSumCondSet X d) =
          {linearSumCond X d (alg1Threshold X f xStar ε d)} := by
  obtain ⟨xStar, hxStar⟩ := argminOn_nonempty_of_isCompact hXne hXcomp hfcont
  have hcompEps : IsCompact (epsOptimalSpace X f xStar ε) :=
    isCompact_epsOptimalSpace hXcomp hfcont
  have hneEps : (epsOptimalSpace X f xStar ε).Nonempty :=
    epsOptimalSpace_nonempty hxStar.1 (hfnonneg xStar hxStar.1) hε
  obtain ⟨xMin, hxMin, hmin⟩ :=
    hcompEps.exists_isMinOn hneEps (continuous_dotProduct_left d).continuousOn
  obtain ⟨heq, huniq⟩ :=
    singleNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn hxMin hmin
  exact ⟨xStar, hxStar, ⟨xMin, hxMin, hmin, heq⟩, huniq⟩

/-- Nonnegative-orthant specialization for binary weight vectors `Optimization.IsBinaryVec d`: on
any feasible set `X` with nonnegative decision coordinates (such as non-compact polyhedral resource
models), `dotProduct d` is automatically bounded below by `0`, so `alg1Threshold X f xStar ε d ∈
[0, dotProduct d xStar]` yields the unique non-implied necessary condition in both
`linearSumCondSet X d` and `nonnegLinearSumCondSet X d` without compactness. -/
theorem alg1Threshold_bounds_and_uniqueness_of_isBinaryVec
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {xStar : ι → ℝ} {ε : ℝ} {d : ι → ℝ}
    (hxStar : xStar ∈ X) (hf : 0 ≤ f xStar) (hε : 0 ≤ ε)
    (hd : Optimization.IsBinaryVec d) (hXnonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    0 ≤ alg1Threshold X f xStar ε d ∧
      alg1Threshold X f xStar ε d ≤ dotProduct d xStar ∧
      singleNonImpliedNecessaryConditions X f xStar ε (linearSumCondSet X d) =
        {linearSumCond X d (alg1Threshold X f xStar ε d)} ∧
      singleNonImpliedNecessaryConditions X f xStar ε (nonnegLinearSumCondSet X d) =
        {linearSumCond X d (alg1Threshold X f xStar ε d)} := by
  have hnonneg : ∀ x ∈ epsOptimalSpace X f xStar ε, 0 ≤ dotProduct d x := by
    intro x hx
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).nonneg (hXnonneg x hx.1 i)
  have hbdd : BddBelow ((dotProduct d) '' epsOptimalSpace X f xStar ε) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnonneg x hx
  have hxStarEps : xStar ∈ epsOptimalSpace X f xStar ε :=
    self_mem_epsOptimalSpace hxStar hf hε
  refine ⟨le_singleObjOptimalThreshold ⟨xStar, hxStarEps⟩ hnonneg,
    singleObjOptimalThreshold_le hbdd hxStarEps,
    singleNonImpliedNecessaryConditions_linearSumCondSet_eq_singleton hxStar hf hε hbdd, ?_⟩
  rw [singleNonImpliedNecessaryConditions_def, alg1Threshold_def]
  exact nonImpliedNecessaryConditionsOn_nonnegLinearSumCondSet_eq_singleton
    (epsOptimalSpace_subset X f xStar ε) ⟨xStar, hxStarEps⟩ hnonneg

end FintypeLinearSum

end LinearSumConditions

/-! ### Concrete benchmarks and hypothesis-sharpness counterexamples -/

section BenchmarksAndSharpness

/-- Exact closed-form verification of the one-dimensional quadratic benchmark
$f_1(x) = 10(2x - 0.75)^2 + 2$ on $\mathcal{X} = \mathbb{R}_+$ with $x_1^\star = 3/8$ and
$\epsilon_1 = 1/4$: the global minimizer set is $\{3/8\}$ with optimal value $2$, and the
$\epsilon_1$-optimal space is $[3/8 - \sqrt{5}/20,\; 3/8 + \sqrt{5}/20] \approx [0.263, 0.487]$. -/
theorem appendix_oneDim_epsOptimalSpace :
    let f₁ : ℝ → ℝ := fun x ↦ 10 * (2 * x - 3 / 4) ^ 2 + 2
    Optimization.argminOn (Set.Ici (0 : ℝ)) f₁ = {3 / 8} ∧
      (1 + (1 / 4 : ℝ)) * f₁ (3 / 8) = 5 / 2 ∧
      epsOptimalSpace (Set.Ici (0 : ℝ)) f₁ (3 / 8) (1 / 4) =
        Set.Icc (3 / 8 - Real.sqrt 5 / 20) (3 / 8 + Real.sqrt 5 / 20) := by
  refine ⟨?_, by norm_num, ?_⟩
  · ext x
    simp only [Optimization.mem_argminOn_iff, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hmin⟩
      have h38 : 10 * (2 * x - 3 / 4) ^ 2 + 2 ≤ 10 * (2 * (3 / 8 : ℝ) - 3 / 4) ^ 2 + 2 :=
        hmin (3 / 8) (by norm_num)
      have hsq : (2 * x - 3 / 4) ^ 2 ≤ 0 := by linarith
      have hzero : 2 * x - 3 / 4 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
    · rintro rfl
      refine ⟨by norm_num, fun y _ ↦ ?_⟩
      have hsq : 0 ≤ (2 * y - 3 / 4) ^ 2 := sq_nonneg _
      linarith
  · ext x
    simp only [mem_epsOptimalSpace_iff, Set.mem_Ici, Set.mem_Icc]
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt 5 / 20 := by positivity
    have hsqrt_lt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsq5 : (Real.sqrt 5 / 20) ^ 2 = 1 / 80 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    constructor
    · rintro ⟨_, hle⟩
      have hsq : (x - 3 / 8) ^ 2 ≤ (Real.sqrt 5 / 20) ^ 2 := by
        rw [hsq5]
        nlinarith
      have habs : |x - 3 / 8| ≤ Real.sqrt 5 / 20 := by
        simpa [abs_of_nonneg hsqrt_nonneg] using sq_le_sq.mp hsq
      rcases abs_le.mp habs with ⟨hl, hr⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hr⟩
      have hx0 : 0 ≤ x := by linarith
      have habs : |x - 3 / 8| ≤ Real.sqrt 5 / 20 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (x - 3 / 8) ^ 2 ≤ 1 / 80 := by
        rw [← hsq5]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hsqrt_nonneg] using habs)
      refine ⟨hx0, ?_⟩
      nlinarith

/-- Concrete two-resource planning benchmark on `Fin 2 → ℝ`: meeting demand `x 0 + x 1 = 10` with
nonnegative domestic (`x 0`, unit cost `2`) and imported (`x 1`, unit cost `1`) resources yields
optimal solution `xStar = (0, 10)` of cost `10`, and at tolerance `ε = 1 / 5` (`20%` cost budget)
the exact optimal thresholds are `0` for domestic resource `{0}` and `8` for imported resource
`{1}`, each generating the unique non-implied necessary condition in its `linearSumCondSet`. -/
theorem twoResource_benchmark_alg1Threshold :
    let X : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 10}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ 2 * x 0 + x 1
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 10
    xStar ∈ Optimization.argminOn X f ∧
      alg1Threshold X f xStar (1 / 5) (indicatorVec ({0} : Finset (Fin 2))) = 0 ∧
      singleNonImpliedNecessaryConditions X f xStar (1 / 5)
        (linearSumCondSet X (indicatorVec ({0} : Finset (Fin 2)))) =
          {linearSumCond X (indicatorVec ({0} : Finset (Fin 2))) 0} ∧
      alg1Threshold X f xStar (1 / 5) (indicatorVec ({1} : Finset (Fin 2))) = 8 ∧
      singleNonImpliedNecessaryConditions X f xStar (1 / 5)
        (linearSumCondSet X (indicatorVec ({1} : Finset (Fin 2)))) =
          {linearSumCond X (indicatorVec ({1} : Finset (Fin 2))) 8} := by
  intro X f xStar
  have hxStar0 : xStar 0 = 0 := by simp [xStar]
  have hxStar1 : xStar 1 = 10 := by simp [xStar]
  have hxStarX : xStar ∈ X := ⟨by linarith, by linarith, by linarith⟩
  have hfxStar : f xStar = 10 := by
    change 2 * xStar 0 + xStar 1 = 10
    linarith
  have hxStarMin : xStar ∈ Optimization.argminOn X f := by
    rw [Optimization.mem_argminOn_iff]
    refine ⟨hxStarX, fun y hy ↦ ?_⟩
    rcases hy with ⟨hy0, _, hsum⟩
    change 2 * xStar 0 + xStar 1 ≤ 2 * y 0 + y 1
    linarith
  have hxStarEps : xStar ∈ epsOptimalSpace X f xStar (1 / 5) :=
    self_mem_epsOptimalSpace hxStarX (by linarith) (by norm_num)
  have hmin0 : IsMinOn (dotProduct (indicatorVec ({0} : Finset (Fin 2))))
      (epsOptimalSpace X f xStar (1 / 5)) xStar := by
    rw [isMinOn_iff]
    intro y hy
    simp only [dotProduct_indicatorVec, Finset.sum_singleton]
    linarith [hy.1.1, hxStar0]
  obtain ⟨hthresh0, huniq0⟩ :=
    singleNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn hxStarEps hmin0
  rw [dotProduct_indicatorVec, Finset.sum_singleton, hxStar0] at hthresh0
  rw [hthresh0] at huniq0
  let xEdge : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 8
  have hxEdge0 : xEdge 0 = 2 := by simp [xEdge]
  have hxEdge1 : xEdge 1 = 8 := by simp [xEdge]
  have hxEdgeEps : xEdge ∈ epsOptimalSpace X f xStar (1 / 5) := by
    refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
    rw [hfxStar]
    change 2 * xEdge 0 + xEdge 1 ≤ (1 + 1 / 5) * 10
    linarith
  have hmin1 : IsMinOn (dotProduct (indicatorVec ({1} : Finset (Fin 2))))
      (epsOptimalSpace X f xStar (1 / 5)) xEdge := by
    rw [isMinOn_iff]
    intro y hy
    simp only [dotProduct_indicatorVec, Finset.sum_singleton]
    rcases hy with ⟨⟨_, _, hsum⟩, hcost⟩
    rw [hfxStar] at hcost
    change 2 * y 0 + y 1 ≤ (1 + 1 / 5) * 10 at hcost
    linarith
  obtain ⟨hthresh1, huniq1⟩ :=
    singleNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn hxEdgeEps hmin1
  rw [dotProduct_indicatorVec, Finset.sum_singleton, hxEdge1] at hthresh1
  rw [hthresh1] at huniq1
  exact ⟨hxStarMin, hthresh0, huniq0, hthresh1, huniq1⟩

/-- Sharpness of `S.Nonempty`: when the target subset is empty on `Set.univ : Set (Fin 2 → ℝ)` for
`d = indicatorVec {0}`, every condition in `linearSumCondSet` is vacuously necessary and strictly
implied by a tighter threshold `c + 1`, so `nonImpliedNecessaryConditionsOn` is empty rather than
a singleton. -/
theorem nonImpliedNecessaryConditionsOn_empty_linearSumCondSet_eq_empty :
    nonImpliedNecessaryConditionsOn
      (Subtype.val ⁻¹' (∅ : Set (Fin 2 → ℝ)))
      (linearSumCondSet Set.univ (indicatorVec ({0} : Finset (Fin 2)))) = ∅ := by
  let d : Fin 2 → ℝ := indicatorVec ({0} : Finset (Fin 2))
  ext φ
  simp only [mem_nonImpliedNecessaryConditionsOn_iff, isNonImpliedNecessaryOn_iff,
    Set.preimage_empty, necessaryConditionsOn_empty, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨c, rfl⟩ hforall
  let φ' : ↥(Set.univ : Set (Fin 2 → ℝ)) → Bool := linearSumCond Set.univ d (c + 1)
  have hne : φ' ≠ linearSumCond Set.univ d c := by
    intro heq
    let xw : ↥(Set.univ : Set (Fin 2 → ℝ)) := ⟨fun i ↦ if i = 0 then c else 0, trivial⟩
    have htrue : linearSumCond Set.univ d c xw = true := by
      simp [xw, d]
    have hfalse : φ' xw = false := by
      simp [φ', xw, d]
    rw [heq] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  have himp : implicationFn (linearSumCond Set.univ d c) φ' = true :=
    implicationFn_linearSumCond_of_le Set.univ d (by linarith)
  have hfalse : implicationFn (linearSumCond Set.univ d c) φ' = false :=
    hforall φ' ⟨⟨c + 1, rfl⟩, hne⟩
  exact Bool.false_ne_true (hfalse.symm.trans himp)

/-- Sharpness of `BddBelow`: when `S = Set.univ` on `Set.univ : Set (Fin 2 → ℝ)` and
`d = indicatorVec {0}` is unbounded below on `S`, no threshold condition in `linearSumCondSet` is
necessary, so `nonImpliedNecessaryConditionsOn` is empty. -/
theorem nonImpliedNecessaryConditionsOn_univ_linearSumCondSet_eq_empty :
    nonImpliedNecessaryConditionsOn
      (Subtype.val ⁻¹' (Set.univ : Set (Fin 2 → ℝ)))
      (linearSumCondSet Set.univ (indicatorVec ({0} : Finset (Fin 2)))) = ∅ := by
  let d : Fin 2 → ℝ := indicatorVec ({0} : Finset (Fin 2))
  ext φ
  simp only [mem_nonImpliedNecessaryConditionsOn_iff, isNonImpliedNecessaryOn_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨⟨c, rfl⟩, hnec⟩ _
  let xw : ↥(Set.univ : Set (Fin 2 → ℝ)) := ⟨fun i ↦ if i = 0 then c - 1 else 0, trivial⟩
  have htrue : linearSumCond Set.univ d c xw = true := hnec xw trivial
  have hfalse : linearSumCond Set.univ d c xw = false := by
    simp [xw, d]
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

end BenchmarksAndSharpness

end Papers.arxiv_2302_12654
