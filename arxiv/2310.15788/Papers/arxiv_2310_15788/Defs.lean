module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic

/-!
# Constrained Multiobjective Formulation and Pareto Optimality

This module formalizes the constrained multiobjective problem and maximization Pareto optimality
notions from Sections 1 and 2.4 of Renganathan and Carlson, *qPOTS: Efficient Batch Multiobjective
Bayesian Optimization via Pareto Optimal Thompson Sampling* (`arXiv:2310.15788`):

- **Constrained multiobjective maximization (`eqn:main_problem`)**: `feasibleSet` defined by
  equality constraints `cE i x = 0` (`i : ιE`) and inequality constraints `0 ≤ cI j x` (`j : ιI`),
  together with the joint feasibility indicator `feasibilityIndicator` and masked objective
  `constrainedObj` (`eqn:moo_gp_cons`).
- **Pareto dominance, Pareto set, and Pareto frontier (Section 1)**: maximization-oriented Pareto
  dominance `ParetoDominates` ($\mathbf{f}(\mathbf{x}) \succ \mathbf{f}(\mathbf{x}')$),
  `paretoSet`, `paretoFrontier`, and the equivalence bridge to `Multiobjective.IsEfficient` via
  sign negation (`paretoSet_iff_isEfficient`).
- **Indicator masking equivalence**: for positively normalized objectives on a nonempty feasible
  region (or after an arbitrary positive shift `fun x k ↦ f x k + c`), Pareto optimization of
  `constrainedObj` over `X` coincides with Pareto optimization over `feasibleSet X cE cI`.

## Main declarations

- `Papers.arxiv_2310_15788.feasibleSet`, `Papers.arxiv_2310_15788.feasibilityIndicator`,
  `Papers.arxiv_2310_15788.constrainedObj`
- `Papers.arxiv_2310_15788.ParetoDominates`, `Papers.arxiv_2310_15788.paretoSet`,
  `Papers.arxiv_2310_15788.paretoFrontier`, `Papers.arxiv_2310_15788.paretoSet_iff_isEfficient`,
  `Papers.arxiv_2310_15788.mem_paretoSet_iff_mem_paretoFrontier`
- `Papers.arxiv_2310_15788.paretoSet_constrainedObj_eq_paretoSet_feasibleSet`,
  `Papers.arxiv_2310_15788.paretoSet_constrainedObj_add_const`

## Source correspondence

All references are to `preprint.tex`:
- Section 1 (`\label{eqn:main_problem}`, lines 126–136): `feasibleSet`, `ParetoDominates`,
  `paretoSet`, `paretoFrontier`, `paretoSet_iff_isEfficient`,
  `mem_paretoSet_iff_mem_paretoFrontier`.
- Section 2.4 (`\label{eqn:moo_gp_cons}`, lines 354–376): `feasibilityIndicator`,
  `constrainedObj`, `paretoSet_constrainedObj_eq_paretoSet_feasibleSet`,
  `paretoSet_constrainedObj_add_const`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2310_15788

/-! ### Constrained Feasible Region and Feasibility Indicators -/

section Constraints

variable {α ιE ιI : Type*}

/-- Feasible region of the constrained multiobjective problem: points in `X` satisfying all
equality constraints `cE i x = 0` and inequality constraints `0 ≤ cI j x`. -/
def feasibleSet (X : Set α) (cE : ιE → α → ℝ) (cI : ιI → α → ℝ) : Set α :=
  {x ∈ X | (∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x)}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (X : Set α) (cE : ιE → α → ℝ) (cI : ιI → α → ℝ) :
    feasibleSet X cE cI = {x ∈ X | (∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x)} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {X : Set α} {cE : ιE → α → ℝ} {cI : ιI → α → ℝ} {x : α} :
    x ∈ feasibleSet X cE cI ↔ x ∈ X ∧ (∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x) := Iff.rfl

/-- The feasible region is a subset of the ambient domain `X`. -/
theorem feasibleSet_subset (X : Set α) (cE : ιE → α → ℝ) (cI : ιI → α → ℝ) :
    feasibleSet X cE cI ⊆ X := fun _ hx ↦ hx.1

/-- Joint feasibility indicator function taking value `1` when all equality and inequality
constraints hold and `0` otherwise. -/
noncomputable def feasibilityIndicator (cE : ιE → α → ℝ) (cI : ιI → α → ℝ) (x : α) : ℝ :=
  let _ := Classical.propDecidable ((∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x))
  if (∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x) then 1 else 0

/-- Definitional unfolding of `feasibilityIndicator`. -/
theorem feasibilityIndicator_def (cE : ιE → α → ℝ) (cI : ιI → α → ℝ) (x : α) :
    feasibilityIndicator cE cI x =
      @ite ℝ ((∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x))
        (Classical.propDecidable _) 1 0 := rfl

/-- The feasibility indicator equals `1` when all constraints are satisfied. -/
@[simp, grind =]
theorem feasibilityIndicator_of_feasible {cE : ιE → α → ℝ} {cI : ιI → α → ℝ} {x : α}
    (hE : ∀ i, cE i x = 0) (hI : ∀ j, 0 ≤ cI j x) :
    feasibilityIndicator cE cI x = 1 := by
  simp [feasibilityIndicator_def, hE, hI]

/-- The feasibility indicator equals `0` when some constraint fails. -/
theorem feasibilityIndicator_of_not_feasible {cE : ιE → α → ℝ} {cI : ιI → α → ℝ} {x : α}
    (h : ¬ ((∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x))) :
    feasibilityIndicator cE cI x = 0 := by
  simp [feasibilityIndicator_def, h]

/-- Indicator-masked constrained objective vector `f(x) · 𝟙_{feasible}(x)`. -/
noncomputable def constrainedObj {κ : Type*} (f : α → κ → ℝ) (cE : ιE → α → ℝ) (cI : ιI → α → ℝ)
    (x : α) (k : κ) : ℝ :=
  f x k * feasibilityIndicator cE cI x

/-- Definitional unfolding of `constrainedObj`. -/
theorem constrainedObj_def {κ : Type*} (f : α → κ → ℝ) (cE : ιE → α → ℝ) (cI : ιI → α → ℝ)
    (x : α) (k : κ) :
    constrainedObj f cE cI x k = f x k * feasibilityIndicator cE cI x := rfl

/-- On feasible points, the indicator-masked objective agrees with the raw objective. -/
@[simp, grind =]
theorem constrainedObj_of_feasible {κ : Type*} {f : α → κ → ℝ} {cE : ιE → α → ℝ} {cI : ιI → α → ℝ}
    {x : α} (hE : ∀ i, cE i x = 0) (hI : ∀ j, 0 ≤ cI j x) (k : κ) :
    constrainedObj f cE cI x k = f x k := by
  simp [constrainedObj_def, feasibilityIndicator_of_feasible hE hI]

/-- On infeasible points, the indicator-masked objective vanishes identically. -/
theorem constrainedObj_of_not_feasible {κ : Type*} {f : α → κ → ℝ} {cE : ιE → α → ℝ}
    {cI : ιI → α → ℝ} {x : α} (h : ¬ ((∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x))) (k : κ) :
    constrainedObj f cE cI x k = 0 := by
  simp [constrainedObj_def, feasibilityIndicator_of_not_feasible h]

end Constraints

/-! ### Maximization Pareto Dominance, Pareto Set, and Pareto Frontier -/

section Pareto

variable {α ι β : Type*} [Preorder β]

/-- Maximization Pareto dominance `y ≻ z`: every coordinate satisfies `z k ≤ y k` and at least one
coordinate satisfies `z k < y k`. -/
def ParetoDominates (y z : ι → β) : Prop :=
  (∀ k, z k ≤ y k) ∧ ∃ k, z k < y k

/-- Definitional unfolding of `ParetoDominates`. -/
theorem paretoDominates_def (y z : ι → β) :
    ParetoDominates y z = ((∀ k, z k ≤ y k) ∧ ∃ k, z k < y k) := rfl

/-- Coordinatewise characterization of `ParetoDominates`. -/
@[simp, grind =]
theorem paretoDominates_iff {y z : ι → β} :
    ParetoDominates y z ↔ (∀ k, z k ≤ y k) ∧ ∃ k, z k < y k := Iff.rfl

/-- `ParetoDominates y z` is equivalent to `z < y` in the product preorder on `ι → β`. -/
theorem paretoDominates_iff_lt {y z : ι → β} :
    ParetoDominates y z ↔ z < y := by
  rw [paretoDominates_iff, Pi.lt_def, Pi.le_def]

/-- `ParetoDominates` is irreflexive. -/
theorem ParetoDominates.irrefl (y : ι → β) : ¬ ParetoDominates y y := by
  rw [paretoDominates_iff_lt]
  exact lt_irrefl y

/-- `ParetoDominates` is transitive. -/
theorem ParetoDominates.trans {x y z : ι → β} (hxy : ParetoDominates x y)
    (hyz : ParetoDominates y z) : ParetoDominates x z := by
  rw [paretoDominates_iff_lt] at hxy hyz ⊢
  exact hyz.trans hxy

/-- `ParetoDominates` is asymmetric. -/
theorem ParetoDominates.asymm {x y : ι → β} (hxy : ParetoDominates x y) :
    ¬ ParetoDominates y x := by
  rw [paretoDominates_iff_lt] at hxy ⊢
  exact lt_asymm hxy

/-- The Pareto optimal set `X*` for maximizing `f : α → ι → β` over `X : Set α`: feasible points
not Pareto dominated by any other point in `X`. -/
def paretoSet (X : Set α) (f : α → ι → β) : Set α :=
  {x ∈ X | ∀ x' ∈ X, ¬ ParetoDominates (f x') (f x)}

/-- Definitional unfolding of `paretoSet`. -/
theorem paretoSet_def (X : Set α) (f : α → ι → β) :
    paretoSet X f = {x ∈ X | ∀ x' ∈ X, ¬ ParetoDominates (f x') (f x)} := rfl

/-- Membership characterization for `paretoSet`. -/
@[simp, grind =]
theorem mem_paretoSet_iff {X : Set α} {f : α → ι → β} {x : α} :
    x ∈ paretoSet X f ↔ x ∈ X ∧ ∀ x' ∈ X, ¬ ParetoDominates (f x') (f x) := Iff.rfl

/-- The Pareto set is a subset of the feasible domain `X`. -/
theorem paretoSet_subset (X : Set α) (f : α → ι → β) : paretoSet X f ⊆ X :=
  fun _ hx ↦ hx.1

/-- The Pareto frontier `Y* = f '' paretoSet X f`: objective images of Pareto optimal decisions. -/
def paretoFrontier (X : Set α) (f : α → ι → β) : Set (ι → β) :=
  f '' paretoSet X f

/-- Definitional unfolding of `paretoFrontier`. -/
theorem paretoFrontier_def (X : Set α) (f : α → ι → β) :
    paretoFrontier X f = f '' paretoSet X f := rfl

/-- Membership characterization for `paretoFrontier`. -/
@[simp, grind =]
theorem mem_paretoFrontier_iff {X : Set α} {f : α → ι → β} {y : ι → β} :
    y ∈ paretoFrontier X f ↔ ∃ x ∈ X, (∀ x' ∈ X, ¬ ParetoDominates (f x') (f x)) ∧ f x = y := by
  simp only [paretoFrontier_def, Set.mem_image, mem_paretoSet_iff, and_assoc]

/-- Points on the Pareto frontier are mutually non-dominating. -/
theorem not_paretoDominates_of_mem_paretoFrontier {X : Set α} {f : α → ι → β}
    {y y' : ι → β} (hy : y ∈ paretoFrontier X f) (hy' : y' ∈ paretoFrontier X f) :
    ¬ ParetoDominates y' y := by
  rcases mem_paretoFrontier_iff.mp hy with ⟨x, _, hnd, rfl⟩
  rcases mem_paretoFrontier_iff.mp hy' with ⟨x', hx', _, rfl⟩
  exact hnd x' hx'

/-- Bridge to `PaperLib.Optimization.Multiobjective.IsEfficient`: maximization Pareto optimality
for real-valued objectives `f` is equivalent to minimization Pareto efficiency for `-f`. -/
theorem paretoSet_iff_isEfficient {X : Set α} {f : α → ι → ℝ} {x : α} :
    x ∈ paretoSet X f ↔ Multiobjective.IsEfficient X (fun u k ↦ -f u k) x := by
  simp only [mem_paretoSet_iff, Multiobjective.isEfficient_iff, paretoDominates_iff_lt,
    Pi.lt_def, Pi.le_def, neg_le_neg_iff, neg_lt_neg_iff]

/-- In a single-objective real problem (`Subsingleton ι`), Pareto optimality reduces to global
maximization on `X`. -/
theorem mem_paretoSet_iff_isMaxOn_of_subsingleton [Subsingleton ι] (i₀ : ι)
    {X : Set α} {f : α → ι → ℝ} {x : α} :
    x ∈ paretoSet X f ↔ x ∈ X ∧ IsMaxOn (fun u ↦ f u i₀) X x := by
  rw [paretoSet_iff_isEfficient, Multiobjective.isEfficient_iff_mem_and_isMinOn_of_subsingleton i₀]
  simp only [isMinOn_iff, isMaxOn_iff, neg_le_neg_iff]

/-- Characterization of the Pareto set via membership in the Pareto frontier:
`x ∈ paretoSet X f ↔ x ∈ X ∧ f x ∈ paretoFrontier X f`. -/
theorem mem_paretoSet_iff_mem_paretoFrontier {X : Set α} {f : α → ι → β} {x : α} :
    x ∈ paretoSet X f ↔ x ∈ X ∧ f x ∈ paretoFrontier X f := by
  constructor
  · intro hx
    exact ⟨hx.1, x, hx, rfl⟩
  · rintro ⟨hx, u, hu, hfu⟩
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    rw [← hfu]
    exact hu.2 x' hx'

end Pareto

/-- Adding a constant shift `c : ℝ` to every objective coordinate leaves `paretoSet` invariant. -/
theorem paretoSet_add_const {α κ : Type*} (X : Set α) (f : α → κ → ℝ) (c : ℝ) :
    paretoSet X (fun x k ↦ f x k + c) = paretoSet X f := by
  ext x
  simp only [mem_paretoSet_iff, paretoDominates_iff, add_le_add_iff_right, add_lt_add_iff_right]

/-- Under nonemptiness of the feasible region and strict positivity of the objectives on feasible
points, Pareto optimization of the indicator-masked objective `constrainedObj f cE cI` over the
ambient domain `X` coincides with Pareto optimization of `f` over `feasibleSet X cE cI`. -/
theorem paretoSet_constrainedObj_eq_paretoSet_feasibleSet
    {α ιE ιI κ : Type*} [Nonempty κ] {X : Set α} {f : α → κ → ℝ}
    {cE : ιE → α → ℝ} {cI : ιI → α → ℝ}
    (hne : (feasibleSet X cE cI).Nonempty)
    (hpos : ∀ x ∈ feasibleSet X cE cI, ∀ k : κ, 0 < f x k) :
    paretoSet X (constrainedObj f cE cI) = paretoSet (feasibleSet X cE cI) f := by
  classical
  ext x
  simp only [mem_paretoSet_iff]
  constructor
  · rintro ⟨hxX, hnd⟩
    have hxF : x ∈ feasibleSet X cE cI := by
      by_contra hxn
      have hfail : ¬ ((∀ i, cE i x = 0) ∧ (∀ j, 0 ≤ cI j x)) :=
        fun h ↦ hxn (mem_feasibleSet_iff.mpr ⟨hxX, h⟩)
      rcases hne with ⟨x₀, hx₀F⟩
      rcases mem_feasibleSet_iff.mp hx₀F with ⟨hx₀X, hx₀E, hx₀I⟩
      have hdom : ParetoDominates (constrainedObj f cE cI x₀) (constrainedObj f cE cI x) := by
        rw [paretoDominates_iff]
        refine ⟨fun k ↦ ?_, Classical.arbitrary κ, ?_⟩
        · rw [constrainedObj_of_not_feasible hfail, constrainedObj_of_feasible hx₀E hx₀I]
          exact (hpos x₀ hx₀F k).le
        · rw [constrainedObj_of_not_feasible hfail, constrainedObj_of_feasible hx₀E hx₀I]
          exact hpos x₀ hx₀F (Classical.arbitrary κ)
      exact hnd x₀ hx₀X hdom
    rcases mem_feasibleSet_iff.mp hxF with ⟨_, hxE, hxI⟩
    refine ⟨hxF, fun x' hx'F hdom ↦ hnd x' (mem_feasibleSet_iff.mp hx'F).1 ?_⟩
    rcases mem_feasibleSet_iff.mp hx'F with ⟨_, hx'E, hx'I⟩
    have hfx : constrainedObj f cE cI x = f x :=
      funext fun k ↦ constrainedObj_of_feasible hxE hxI k
    have hfx' : constrainedObj f cE cI x' = f x' :=
      funext fun k ↦ constrainedObj_of_feasible hx'E hx'I k
    rwa [hfx, hfx']
  · rintro ⟨hxF, hnd⟩
    rcases mem_feasibleSet_iff.mp hxF with ⟨hxX, hxE, hxI⟩
    refine ⟨hxX, fun x' hx'X hdom ↦ ?_⟩
    by_cases hc : (∀ i, cE i x' = 0) ∧ (∀ j, 0 ≤ cI j x')
    · have hx'F : x' ∈ feasibleSet X cE cI := mem_feasibleSet_iff.mpr ⟨hx'X, hc⟩
      have hfx : constrainedObj f cE cI x = f x :=
        funext fun k ↦ constrainedObj_of_feasible hxE hxI k
      have hfx' : constrainedObj f cE cI x' = f x' :=
        funext fun k ↦ constrainedObj_of_feasible hc.1 hc.2 k
      rw [hfx, hfx'] at hdom
      exact hnd x' hx'F hdom
    · have hk₀ := Classical.arbitrary κ
      have hle : constrainedObj f cE cI x hk₀ ≤ constrainedObj f cE cI x' hk₀ :=
        (paretoDominates_iff.mp hdom).1 hk₀
      rw [constrainedObj_of_feasible hxE hxI, constrainedObj_of_not_feasible hc] at hle
      exact not_lt_of_ge hle (hpos x hxF hk₀)

/-- Indicator masking of any objective bounded below on the nonempty feasible set by `-c` (`f + c
> 0`) recovers `paretoSet (feasibleSet X cE cI) f` exactly. -/
theorem paretoSet_constrainedObj_add_const
    {α ιE ιI κ : Type*} [Nonempty κ] {X : Set α} {f : α → κ → ℝ}
    {cE : ιE → α → ℝ} {cI : ιI → α → ℝ}
    (hne : (feasibleSet X cE cI).Nonempty)
    {c : ℝ} (hpos : ∀ x ∈ feasibleSet X cE cI, ∀ k : κ, 0 < f x k + c) :
    paretoSet X (constrainedObj (fun x k ↦ f x k + c) cE cI) =
      paretoSet (feasibleSet X cE cI) f := by
  rw [paretoSet_constrainedObj_eq_paretoSet_feasibleSet hne hpos, paretoSet_add_const]

end Papers.arxiv_2310_15788
