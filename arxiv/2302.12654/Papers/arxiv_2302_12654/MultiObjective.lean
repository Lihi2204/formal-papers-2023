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

public import PaperLib.Optimization.Multiobjective.EpsilonConstraint
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2302_12654.SingleObjective

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Epsilon-Optimality and Necessary Conditions for Multi-Objective Optimization

This module formalizes the multi-objective near-optimality framework, Pareto-front approximations,
scalarization methods, multi-criteria epsilon-optimal spaces, finite-sample threshold computation,
and multi-objective boolean necessary conditions from `arXiv:2302.12654` under standard Lean axioms.

Given a feasible decision set `X : Set α`, a criterion index type `κ`, and a real-valued objective
map `f : α → κ → ℝ`, we develop:

- **Multi-objective setup and objective image**: nonnegativity predicate `IsNonnegObjectives X f`
  and objective-space image `objectiveImage X f = f '' X`, together with componentwise
  nonnegativity in objective space.
- **Efficient solutions and Pareto fronts**: exact equivalence between `Multiobjective.IsEfficient`
  and the coordinatewise non-dominance formulation, the objective-space Pareto front operator
  `paretoFrontObj`, and the identity
  `paretoFrontObj (objectiveImage X f) = Multiobjective.paretoFront X f`.
- **Approximate Pareto fronts and scalarization methods**: finite `m`-point Pareto subsets
  `IsApproxParetoFront X f m Pm` and their objective-space images `approxParetoFrontObj f Pm`,
  unconditional Pareto-set membership of strictly positive weighted-sum minimizers via
  `Multiobjective.weightedObj`, and objective-unique Pareto-set membership for the
  epsilon-constraint feasible set `Multiobjective.epsilonConstraintSet X f j εBound`.
- **Multi-criteria epsilon-optimal spaces and finite-sample approximations**: pointwise near-optimal
  fibers `pointEpsOptimalSpace X f ε xHat`, full decision-space and objective-space
  epsilon-optimal sets `multiEpsOptimalSpace X f ε` and `multiEpsOptimalSpaceObj X f ε`, finite
  approximations `approxMultiEpsOptimalSpace X f Pm ε` and
  `approxMultiEpsOptimalSpaceObj X f Pm ε`, indexed-union representations, collapse to the Pareto
  set at `ε = 0`, single-objective specialization to `epsOptimalSpace` on `[Unique κ]`, and
  monotonicity in both `Pm` and `ε`.
- **Finite-sample threshold computation and sharpness**: true linear threshold
  `multiOptimalThreshold`, fiber threshold `pointOptimalThreshold`, approximate threshold
  `approxOptimalThreshold`, and the finite minimum-of-minima output `alg2Threshold`, proving the
  min-of-minima identity `alg2Threshold = approxOptimalThreshold`, the upper-bound inequality
  `multiOptimalThreshold ≤ alg2Threshold`, monotone tightening as more Pareto points are added,
  exactness when the approximate and full near-optimal spaces coincide, and an explicit genuine
  bi-objective (`κ = Fin 2`) witness on `Fin 2 → ℝ` demonstrating that
  `alg2Threshold ≤ dotProduct d x` can fail on `multiEpsOptimalSpace \ approxMultiEpsOptimalSpace`.
- **Multi-objective boolean necessary conditions**: multi-objective necessity `IsMultiNecessary` and
  `multiNecessaryConditions`, non-implied necessity `IsMultiNonImpliedNecessary` and
  `multiNonImpliedNecessaryConditions`, singleton uniqueness for linear-sum condition families on
  both `multiEpsOptimalSpace` and `approxMultiEpsOptimalSpace`, and the boolean-condition sharpness
  theorem `exists_alg2_nonImpliedOn_approx_not_isMultiNecessary`.

## Main declarations

- `Papers.arxiv_2302_12654.IsNonnegObjectives`,
  `Papers.arxiv_2302_12654.objectiveImage`,
  `Papers.arxiv_2302_12654.paretoFrontObj`,
  `Papers.arxiv_2302_12654.paretoFrontObj_objectiveImage_eq_paretoFront`.
- `Papers.arxiv_2302_12654.IsApproxParetoFront`,
  `Papers.arxiv_2302_12654.approxParetoFrontObj`,
  `Papers.arxiv_2302_12654.mem_paretoSet_of_isMinOn_weightedObj`,
  `Papers.arxiv_2302_12654.mem_paretoSet_of_obj_unique_isMinOn_epsilonConstraintSet`.
- `Papers.arxiv_2302_12654.pointEpsOptimalSpace`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpace`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpace_eq_biUnion`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpaceObj`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpaceObj_eq_sep`,
  `Papers.arxiv_2302_12654.approxMultiEpsOptimalSpace`,
  `Papers.arxiv_2302_12654.approxMultiEpsOptimalSpace_eq_biUnion`,
  `Papers.arxiv_2302_12654.approxMultiEpsOptimalSpaceObj`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpace_zero`,
  `Papers.arxiv_2302_12654.multiEpsOptimalSpace_unique_eq`.
- `Papers.arxiv_2302_12654.multiOptimalThreshold`,
  `Papers.arxiv_2302_12654.pointOptimalThreshold`,
  `Papers.arxiv_2302_12654.approxOptimalThreshold`,
  `Papers.arxiv_2302_12654.alg2Threshold`,
  `Papers.arxiv_2302_12654.alg2Threshold_eq_approxOptimalThreshold`,
  `Papers.arxiv_2302_12654.multiOptimalThreshold_le_alg2Threshold`,
  `Papers.arxiv_2302_12654.alg2Threshold_anti_paretoSubset`,
  `Papers.arxiv_2302_12654.alg2Threshold_eq_multiOptimalThreshold_of_space_eq`,
  `Papers.arxiv_2302_12654.exists_mem_multiEpsOptimalSpace_sdiff_lt_alg2Threshold`.
- `Papers.arxiv_2302_12654.IsMultiNecessary`,
  `Papers.arxiv_2302_12654.multiNecessaryConditions`,
  `Papers.arxiv_2302_12654.IsMultiNonImpliedNecessary`,
  `Papers.arxiv_2302_12654.multiNonImpliedNecessaryConditions`,
  `multiNonImpliedNecessaryConditions_linearSumCondSet_eq_singleton`,
  `nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_eq_singleton`,
  `exists_alg2_nonImpliedOn_approx_not_isMultiNecessary`.

## Source correspondence

Anchored to `main.tex` (,
lines 499–780):

- Multi-objective formulation and objective image `\mathcal{Y} = \mathbf{f}(\mathcal{X})`
  (, lines 503–520): `IsNonnegObjectives`,
  `objectiveImage`, `nonneg_of_mem_objectiveImage`.
- Efficient solutions and Pareto fronts `\mathcal{P}_{\mathcal{X}}`, `\mathcal{P}_{\mathcal{Y}}`
  (, lines 552–579): `isEfficient_paper_iff`, `mem_paretoSet_paper_iff`,
  `paretoSet_eq_sep_paper`, `paretoFrontObj`, `paretoFrontObj_objectiveImage_eq_paretoFront`.
- Approximate Pareto fronts and scalarizations (,
  , , lines 582–618):
  `IsApproxParetoFront`, `approxParetoFrontObj`, `approxParetoFrontObj_subset_paretoFront`,
  `Multiobjective.weightedObj`, `mem_paretoSet_of_isMinOn_weightedObj`,
  `Multiobjective.epsilonConstraintSet`,
  `mem_paretoSet_of_obj_unique_isMinOn_epsilonConstraintSet`.
- Multi-criteria `\boldsymbol{\epsilon}`-optimal spaces and approximations
  (, ,
  ,
  ,
  ,
  , lines 621–709):
  `pointEpsOptimalSpace`, `multiEpsOptimalSpace`, `multiEpsOptimalSpace_eq_biUnion`,
  `multiEpsOptimalSpaceObj`, `multiEpsOptimalSpaceObj_eq_sep`, `approxMultiEpsOptimalSpace`,
  `approxMultiEpsOptimalSpace_eq_biUnion`, `approxMultiEpsOptimalSpaceObj`,
  `paretoSet_subset_multiEpsOptimalSpace`, `multiEpsOptimalSpace_zero`,
  `multiEpsOptimalSpace_unique_eq`, `approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace`,
  `approxMultiEpsOptimalSpace_mono_finset`, `multiEpsOptimalSpace_mono_eps`,
  `approxMultiEpsOptimalSpace_mono_eps`.
- Multi-objective necessary conditions and computation of linear thresholds via finite Pareto
  subsets (Section 2.2.4–2.2.5, , lines 713–778):
  `IsMultiNecessary`, `multiNecessaryConditions`, `IsMultiNonImpliedNecessary`,
  `multiNonImpliedNecessaryConditions`, `multiOptimalThreshold`, `pointOptimalThreshold`,
  `approxOptimalThreshold`, `alg2Threshold`, `alg2Threshold_eq_approxOptimalThreshold`,
  `multiOptimalThreshold_le_alg2Threshold`, `alg2Threshold_anti_paretoSubset`,
  `alg2Threshold_eq_multiOptimalThreshold_of_space_eq`,
  `multiNonImpliedNecessaryConditions_linearSumCondSet_eq_singleton`,
  `nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_eq_singleton`,
  `exists_mem_multiEpsOptimalSpace_sdiff_lt_alg2Threshold`,
  `exists_alg2_nonImpliedOn_approx_not_isMultiNecessary`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.Optimization

namespace Papers.arxiv_2302_12654

/-! ### 1. Multi-objective setup and objective image -/

section ObjectiveImage

variable {α κ : Type*}

/-- Componentwise nonnegativity of the objective vector `f : α → κ → ℝ` on the feasible set `X`,
expressing `∀ k, f_k : X → ℝ_+`. -/
def IsNonnegObjectives (X : Set α) (f : α → κ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ k, 0 ≤ f x k

/-- Definitional equality for `IsNonnegObjectives`. -/
theorem isNonnegObjectives_def (X : Set α) (f : α → κ → ℝ) :
    IsNonnegObjectives X f = (∀ x ∈ X, ∀ k, 0 ≤ f x k) := rfl

/-- Logical characterization of `IsNonnegObjectives`. -/
@[simp, grind =]
theorem isNonnegObjectives_iff {X : Set α} {f : α → κ → ℝ} :
    IsNonnegObjectives X f ↔ ∀ x ∈ X, ∀ k, 0 ≤ f x k := Iff.rfl

/-- Evaluation of `IsNonnegObjectives` at a feasible point `x ∈ X` and criterion `k : κ`. -/
theorem IsNonnegObjectives.apply_nonneg {X : Set α} {f : α → κ → ℝ}
    (hf : IsNonnegObjectives X f) {x : α} (hx : x ∈ X) (k : κ) : 0 ≤ f x k :=
  hf x hx k

/-- Monotonicity of `IsNonnegObjectives` under restriction to a feasible subset `X₁ ⊆ X₂`. -/
theorem IsNonnegObjectives.mono {X₁ X₂ : Set α} {f : α → κ → ℝ}
    (hf : IsNonnegObjectives X₂ f) (hX : X₁ ⊆ X₂) : IsNonnegObjectives X₁ f :=
  fun x hx k ↦ hf x (hX hx) k

/-- The objective-space image `f '' X` of the feasible set `X` under `f : α → κ → ℝ`. -/
def objectiveImage (X : Set α) (f : α → κ → ℝ) : Set (κ → ℝ) := f '' X

/-- Definitional equality for `objectiveImage`. -/
theorem objectiveImage_def (X : Set α) (f : α → κ → ℝ) :
    objectiveImage X f = f '' X := rfl

/-- Membership characterization for `objectiveImage`. -/
@[simp, grind =]
theorem mem_objectiveImage_iff {X : Set α} {f : α → κ → ℝ} {y : κ → ℝ} :
    y ∈ objectiveImage X f ↔ ∃ x ∈ X, f x = y := Iff.rfl

/-- Forward map membership `f x ∈ objectiveImage X f` for `x ∈ X`. -/
theorem apply_mem_objectiveImage {X : Set α} {f : α → κ → ℝ} {x : α} (hx : x ∈ X) :
    f x ∈ objectiveImage X f := ⟨x, hx, rfl⟩

/-- Monotonicity of `objectiveImage` in the feasible set `X`. -/
theorem objectiveImage_mono {X₁ X₂ : Set α} (f : α → κ → ℝ) (hX : X₁ ⊆ X₂) :
    objectiveImage X₁ f ⊆ objectiveImage X₂ f := Set.image_mono hX

/-- Nonemptiness equivalence for `objectiveImage X f`. -/
@[simp, grind =]
theorem objectiveImage_nonempty_iff {X : Set α} {f : α → κ → ℝ} :
    (objectiveImage X f).Nonempty ↔ X.Nonempty := Set.image_nonempty

/-- When `IsNonnegObjectives X f` holds, every vector `y ∈ objectiveImage X f` belongs to the
nonnegative orthant `∀ k, 0 ≤ y k`. -/
theorem nonneg_of_mem_objectiveImage {X : Set α} {f : α → κ → ℝ}
    (hf : IsNonnegObjectives X f) {y : κ → ℝ} (hy : y ∈ objectiveImage X f) (k : κ) :
    0 ≤ y k := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact hf x hx k

/-- Subset form of objective-image nonnegativity: `objectiveImage X f ⊆ {y | ∀ k, 0 ≤ y k}`. -/
theorem objectiveImage_subset_nonneg {X : Set α} {f : α → κ → ℝ}
    (hf : IsNonnegObjectives X f) :
    objectiveImage X f ⊆ {y : κ → ℝ | ∀ k, 0 ≤ y k} :=
  fun _ hy k ↦ nonneg_of_mem_objectiveImage hf hy k

end ObjectiveImage

/-! ### 2. Efficient solutions and Pareto fronts in decision and objective spaces -/

section ParetoFronts

variable {α κ : Type*}

/-- Equivalence between `Multiobjective.IsEfficient X f x` and the coordinatewise non-dominance
formulation `x ∈ X ∧ ¬ ∃ xHat ∈ X, (∀ k, f xHat k ≤ f x k) ∧ ∃ i, f xHat i < f x i`. -/
theorem isEfficient_paper_iff {X : Set α} {f : α → κ → ℝ} {x : α} :
    Multiobjective.IsEfficient X f x ↔
      x ∈ X ∧ ¬ ∃ xHat ∈ X, (∀ k, f xHat k ≤ f x k) ∧ ∃ i, f xHat i < f x i := by
  rw [Multiobjective.isEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h ⟨xHat, hxHat, hle, i, hlt⟩
    exact h xHat hxHat (Pi.lt_def.mpr ⟨hle, i, hlt⟩)
  · intro h xHat hxHat hlt
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
    exact h ⟨xHat, hxHat, hle, i, hi⟩

/-- Membership characterization of `Multiobjective.paretoSet X f` via coordinatewise
non-dominance. -/
theorem mem_paretoSet_paper_iff {X : Set α} {f : α → κ → ℝ} {x : α} :
    x ∈ Multiobjective.paretoSet X f ↔
      x ∈ X ∧ ¬ ∃ xHat ∈ X, (∀ k, f xHat k ≤ f x k) ∧ ∃ i, f xHat i < f x i := by
  rw [Multiobjective.mem_paretoSet_iff, isEfficient_paper_iff]

/-- Set-builder representation of `Multiobjective.paretoSet X f` matching the coordinatewise
non-dominance definition of the decision-space Pareto front. -/
theorem paretoSet_eq_sep_paper (X : Set α) (f : α → κ → ℝ) :
    Multiobjective.paretoSet X f =
      {x ∈ X | ¬ ∃ xHat ∈ X, (∀ k, f xHat k ≤ f x k) ∧ ∃ i, f xHat i < f x i} := by
  ext x
  exact mem_paretoSet_paper_iff

private lemma obj_eq_of_le_of_mem_paretoSet {X : Set α} {f : α → κ → ℝ} {x xHat : α}
    (hx : x ∈ X) (hxHat : xHat ∈ Multiobjective.paretoSet X f)
    (hle : ∀ k, f x k ≤ f xHat k) : f x = f xHat :=
  (Multiobjective.isEfficient_iff_eq_of_le.mp hxHat).2 x hx hle

private lemma mem_paretoSet_of_obj_eq {X : Set α} {f : α → κ → ℝ} {x xHat : α}
    (hx : x ∈ X) (hxHat : xHat ∈ Multiobjective.paretoSet X f) (heq : f x = f xHat) :
    x ∈ Multiobjective.paretoSet X f := by
  refine Multiobjective.mem_paretoSet_iff.mpr ⟨hx, fun u hu hlt ↦ ?_⟩
  exact hxHat.not_lt hu (heq ▸ hlt)

/-- The Pareto front in objective space associated to a subset `Y : Set (κ → ℝ)` of objective
vectors, consisting of all `y ∈ Y` not strictly Pareto-dominated by any `yHat ∈ Y`. -/
def paretoFrontObj (Y : Set (κ → ℝ)) : Set (κ → ℝ) :=
  {y ∈ Y | ¬ ∃ yHat ∈ Y, (∀ k, yHat k ≤ y k) ∧ ∃ i, yHat i < y i}

/-- Definitional equality for `paretoFrontObj`. -/
theorem paretoFrontObj_def (Y : Set (κ → ℝ)) :
    paretoFrontObj Y = {y ∈ Y | ¬ ∃ yHat ∈ Y, (∀ k, yHat k ≤ y k) ∧ ∃ i, yHat i < y i} := rfl

/-- Membership characterization for `paretoFrontObj`. -/
@[simp, grind =]
theorem mem_paretoFrontObj_iff {Y : Set (κ → ℝ)} {y : κ → ℝ} :
    y ∈ paretoFrontObj Y ↔
      y ∈ Y ∧ ¬ ∃ yHat ∈ Y, (∀ k, yHat k ≤ y k) ∧ ∃ i, yHat i < y i := Iff.rfl

/-- Every point of `paretoFrontObj Y` belongs to `Y`. -/
theorem paretoFrontObj_subset (Y : Set (κ → ℝ)) : paretoFrontObj Y ⊆ Y := fun _ hy ↦ hy.1

/-- Bridge between `paretoFrontObj Y` and `Multiobjective.paretoSet Y id`. -/
theorem paretoFrontObj_eq_paretoSet_id (Y : Set (κ → ℝ)) :
    paretoFrontObj Y = Multiobjective.paretoSet Y id :=
  (paretoSet_eq_sep_paper Y id).symm

/-- Fundamental identity identifying the objective-space Pareto front
`paretoFrontObj (objectiveImage X f)` with `Multiobjective.paretoFront X f = f '' paretoSet X f`. -/
theorem paretoFrontObj_objectiveImage_eq_paretoFront (X : Set α) (f : α → κ → ℝ) :
    paretoFrontObj (objectiveImage X f) = Multiobjective.paretoFront X f := by
  ext y
  rw [mem_paretoFrontObj_iff, Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hndom⟩
    refine ⟨x, isEfficient_paper_iff.mpr ⟨hx, ?_⟩, rfl⟩
    rintro ⟨xHat, hxHat, hle, i, hlt⟩
    exact hndom ⟨f xHat, ⟨xHat, hxHat, rfl⟩, hle, i, hlt⟩
  · rintro ⟨x, hxEff, rfl⟩
    obtain ⟨hx, hndom⟩ := isEfficient_paper_iff.mp hxEff
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨_, ⟨xHat, hxHat, rfl⟩, hle, i, hlt⟩
    exact hndom ⟨xHat, hxHat, hle, i, hlt⟩

/-- Inclusion `Multiobjective.paretoFront X f ⊆ objectiveImage X f`. -/
theorem paretoFront_subset_objectiveImage (X : Set α) (f : α → κ → ℝ) :
    Multiobjective.paretoFront X f ⊆ objectiveImage X f :=
  Multiobjective.paretoFront_subset_image X f

end ParetoFronts

/-! ### 3. Approximate Pareto fronts and weighted-sum / epsilon-constraint scalarizations -/

section ApproxParetoAndScalarizations

variable {α κ : Type*}

/-- `Pm : Finset α` is an `m`-point approximate Pareto front for `(X, f)` if `Pm` has cardinality
`m` and every element of `Pm` belongs to `Multiobjective.paretoSet X f`. -/
def IsApproxParetoFront (X : Set α) (f : α → κ → ℝ) (m : ℕ) (Pm : Finset α) : Prop :=
  Pm.card = m ∧ (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f

/-- Definitional equality for `IsApproxParetoFront`. -/
theorem isApproxParetoFront_def (X : Set α) (f : α → κ → ℝ) (m : ℕ) (Pm : Finset α) :
    IsApproxParetoFront X f m Pm =
      (Pm.card = m ∧ (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f) := rfl

/-- Logical characterization of `IsApproxParetoFront`. -/
@[simp, grind =]
theorem isApproxParetoFront_iff {X : Set α} {f : α → κ → ℝ} {m : ℕ} {Pm : Finset α} :
    IsApproxParetoFront X f m Pm ↔
      Pm.card = m ∧ (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f := Iff.rfl

/-- Cardinality projection for `IsApproxParetoFront`. -/
theorem IsApproxParetoFront.card_eq {X : Set α} {f : α → κ → ℝ} {m : ℕ} {Pm : Finset α}
    (h : IsApproxParetoFront X f m Pm) : Pm.card = m := h.1

/-- Pareto-set inclusion projection for `IsApproxParetoFront`. -/
theorem IsApproxParetoFront.coe_subset_paretoSet {X : Set α} {f : α → κ → ℝ} {m : ℕ}
    {Pm : Finset α} (h : IsApproxParetoFront X f m Pm) :
    (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f := h.2

/-- Feasibility inclusion `(↑Pm : Set α) ⊆ X` for any approximate Pareto front `Pm`. -/
theorem IsApproxParetoFront.coe_subset_feasible {X : Set α} {f : α → κ → ℝ} {m : ℕ}
    {Pm : Finset α} (h : IsApproxParetoFront X f m Pm) : (↑Pm : Set α) ⊆ X :=
  h.2.trans (Multiobjective.paretoSet_subset X f)

/-- Every member of an approximate Pareto front `Pm` is Pareto efficient. -/
theorem IsApproxParetoFront.isEfficient_of_mem {X : Set α} {f : α → κ → ℝ} {m : ℕ}
    {Pm : Finset α} (h : IsApproxParetoFront X f m Pm) {x : α} (hx : x ∈ Pm) :
    Multiobjective.IsEfficient X f x := h.2 hx

/-- The empty finset `∅` is a `0`-point approximate Pareto front. -/
theorem isApproxParetoFront_empty (X : Set α) (f : α → κ → ℝ) :
    IsApproxParetoFront X f 0 ∅ := by
  simp [IsApproxParetoFront]

/-- Any singleton `{xHat}` of a Pareto-efficient point `xHat ∈ Multiobjective.paretoSet X f` forms
a `1`-point approximate Pareto front. -/
theorem isApproxParetoFront_singleton {X : Set α} {f : α → κ → ℝ} {xHat : α}
    (hxHat : xHat ∈ Multiobjective.paretoSet X f) :
    IsApproxParetoFront X f 1 {xHat} := by
  refine ⟨Finset.card_singleton xHat, ?_⟩
  rintro x hx
  rw [Finset.mem_coe, Finset.mem_singleton] at hx
  exact hx ▸ hxHat

/-- An approximate Pareto front `Pm` of cardinality `m` is nonempty iff `0 < m`. -/
theorem IsApproxParetoFront.nonempty_iff_pos {X : Set α} {f : α → κ → ℝ} {m : ℕ} {Pm : Finset α}
    (h : IsApproxParetoFront X f m Pm) : Pm.Nonempty ↔ 0 < m := by
  rw [← Finset.card_pos, h.1]

/-- The objective-space image `f '' (↑Pm : Set α)` of a finite decision subset `Pm : Finset α`. -/
def approxParetoFrontObj (f : α → κ → ℝ) (Pm : Finset α) : Set (κ → ℝ) :=
  f '' (↑Pm : Set α)

/-- Definitional equality for `approxParetoFrontObj`. -/
theorem approxParetoFrontObj_def (f : α → κ → ℝ) (Pm : Finset α) :
    approxParetoFrontObj f Pm = f '' (↑Pm : Set α) := rfl

/-- Membership characterization for `approxParetoFrontObj`. -/
@[simp, grind =]
theorem mem_approxParetoFrontObj_iff {f : α → κ → ℝ} {Pm : Finset α} {y : κ → ℝ} :
    y ∈ approxParetoFrontObj f Pm ↔ ∃ x ∈ Pm, f x = y := by
  simp [approxParetoFrontObj]

/-- Monotonicity of `approxParetoFrontObj` in `Pm`. -/
theorem approxParetoFrontObj_mono (f : α → κ → ℝ) {Pm₁ Pm₂ : Finset α} (hP : Pm₁ ⊆ Pm₂) :
    approxParetoFrontObj f Pm₁ ⊆ approxParetoFrontObj f Pm₂ :=
  Set.image_mono (Finset.coe_subset.mpr hP)

/-- When `IsApproxParetoFront X f m Pm` holds, `approxParetoFrontObj f Pm` is a subset of the
objective-space Pareto front `Multiobjective.paretoFront X f`. -/
theorem approxParetoFrontObj_subset_paretoFront {X : Set α} {f : α → κ → ℝ} {m : ℕ}
    {Pm : Finset α} (h : IsApproxParetoFront X f m Pm) :
    approxParetoFrontObj f Pm ⊆ Multiobjective.paretoFront X f :=
  Set.image_mono h.coe_subset_paretoSet

/-- Weighted-sum scalarization Pareto-set membership: for strictly positive weights `∀ k, 0 < w k`,
every feasible minimizer `xStar ∈ X` of `Multiobjective.weightedObj w f` on `X` belongs to
`Multiobjective.paretoSet X f`, without requiring convexity. -/
theorem mem_paretoSet_of_isMinOn_weightedObj [Fintype κ] {X : Set α} {f : α → κ → ℝ} {w : κ → ℝ}
    {xStar : α} (hxStar : xStar ∈ X) (hw : ∀ k, 0 < w k)
    (hmin : IsMinOn (Multiobjective.weightedObj w f) X xStar) :
    xStar ∈ Multiobjective.paretoSet X f :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar hw hmin

/-- Objective-unique Pareto-set membership for the epsilon-constraint scalarization
(`Multiobjective.epsilonConstraintSet`): if `xStar` belongs to
`Multiobjective.epsilonConstraintSet X f j εBound` and every epsilon-constraint feasible point `x`
with `f x j ≤ f xStar j` attains the same objective vector `f x = f xStar`, then `xStar` belongs
to `Multiobjective.paretoSet X f`. -/
theorem mem_paretoSet_of_obj_unique_isMinOn_epsilonConstraintSet {X : Set α} {f : α → κ → ℝ}
    {j : κ} {εBound : κ → ℝ} {xStar : α}
    (hxStar : xStar ∈ Multiobjective.epsilonConstraintSet X f j εBound)
    (huniq : ∀ x ∈ Multiobjective.epsilonConstraintSet X f j εBound,
      f x j ≤ f xStar j → f x = f xStar) :
    xStar ∈ Multiobjective.paretoSet X f := by
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxStar.1, fun xHat hxHat hle ↦ ?_⟩
  exact huniq xHat ⟨hxHat, fun k hk ↦ (hle k).trans (hxStar.2 k hk)⟩ (hle j)

end ApproxParetoAndScalarizations

/-! ### 4. Multi-criteria epsilon-optimal spaces and approximate epsilon-optimal spaces -/

section MultiEpsOptimalSpaces

variable {α κ : Type*}

/-- The pointwise epsilon-optimal fiber `{x ∈ X | ∀ k, f x k ≤ (1 + ε k) * f xHat k}` around a
reference decision `xHat : α`. -/
def pointEpsOptimalSpace (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) (xHat : α) : Set α :=
  {x ∈ X | ∀ k, f x k ≤ (1 + ε k) * f xHat k}

/-- Definitional equality for `pointEpsOptimalSpace`. -/
theorem pointEpsOptimalSpace_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) (xHat : α) :
    pointEpsOptimalSpace X f ε xHat = {x ∈ X | ∀ k, f x k ≤ (1 + ε k) * f xHat k} := rfl

/-- Membership characterization for `pointEpsOptimalSpace`. -/
@[simp, grind =]
theorem mem_pointEpsOptimalSpace_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {xHat x : α} :
    x ∈ pointEpsOptimalSpace X f ε xHat ↔ x ∈ X ∧ ∀ k, f x k ≤ (1 + ε k) * f xHat k := Iff.rfl

/-- Inclusion `pointEpsOptimalSpace X f ε xHat ⊆ X`. -/
theorem pointEpsOptimalSpace_subset (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) (xHat : α) :
    pointEpsOptimalSpace X f ε xHat ⊆ X := fun _ hx ↦ hx.1

/-- Reflexive membership `xHat ∈ pointEpsOptimalSpace X f ε xHat` when `xHat ∈ X`, `f` is
nonnegative on `X`, and `ε ≥ 0`. -/
theorem self_mem_pointEpsOptimalSpace {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {xHat : α}
    (hxHat : xHat ∈ X) (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) :
    xHat ∈ pointEpsOptimalSpace X f ε xHat := by
  refine ⟨hxHat, fun k ↦ ?_⟩
  have hfk : 0 ≤ f xHat k := hf xHat hxHat k
  nlinarith [hε k]

/-- Nonemptiness of `pointEpsOptimalSpace X f ε xHat` for `xHat ∈ X` under `IsNonnegObjectives X f`
and `∀ k, 0 ≤ ε k`. -/
theorem pointEpsOptimalSpace_nonempty {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {xHat : α}
    (hxHat : xHat ∈ X) (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) :
    (pointEpsOptimalSpace X f ε xHat).Nonempty :=
  ⟨xHat, self_mem_pointEpsOptimalSpace hxHat hf hε⟩

/-- Monotonicity of `pointEpsOptimalSpace X f ε xHat` in `ε` when `xHat ∈ X` and `f` has
nonnegative objectives on `X`. -/
theorem pointEpsOptimalSpace_mono_eps {X : Set α} {f : α → κ → ℝ} {ε₁ ε₂ : κ → ℝ} {xHat : α}
    (hxHat : xHat ∈ X) (hf : IsNonnegObjectives X f) (hε : ε₁ ≤ ε₂) :
    pointEpsOptimalSpace X f ε₁ xHat ⊆ pointEpsOptimalSpace X f ε₂ xHat := by
  intro x hx
  refine ⟨hx.1, fun k ↦ (hx.2 k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [hε k]) (hf xHat hxHat k)

/-- The multi-criteria epsilon-optimal decision space
`{x ∈ X | ∃ xHat ∈ Multiobjective.paretoSet X f, ∀ k, f x k ≤ (1 + ε k) * f xHat k}`. -/
def multiEpsOptimalSpace (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) : Set α :=
  {x ∈ X | ∃ xHat ∈ Multiobjective.paretoSet X f, ∀ k, f x k ≤ (1 + ε k) * f xHat k}

/-- Definitional equality for `multiEpsOptimalSpace`. -/
theorem multiEpsOptimalSpace_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    multiEpsOptimalSpace X f ε =
      {x ∈ X | ∃ xHat ∈ Multiobjective.paretoSet X f, ∀ k, f x k ≤ (1 + ε k) * f xHat k} := rfl

/-- Membership characterization for `multiEpsOptimalSpace`. -/
@[simp, grind =]
theorem mem_multiEpsOptimalSpace_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {x : α} :
    x ∈ multiEpsOptimalSpace X f ε ↔
      x ∈ X ∧ ∃ xHat ∈ Multiobjective.paretoSet X f, ∀ k, f x k ≤ (1 + ε k) * f xHat k := Iff.rfl

/-- Inclusion `multiEpsOptimalSpace X f ε ⊆ X`. -/
theorem multiEpsOptimalSpace_subset (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    multiEpsOptimalSpace X f ε ⊆ X := fun _ hx ↦ hx.1

/-- Every fiber `pointEpsOptimalSpace X f ε xHat` around `xHat ∈ Multiobjective.paretoSet X f` is
contained in `multiEpsOptimalSpace X f ε`. -/
theorem pointEpsOptimalSpace_subset_multiEpsOptimalSpace {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {xHat : α} (hxHat : xHat ∈ Multiobjective.paretoSet X f) :
    pointEpsOptimalSpace X f ε xHat ⊆ multiEpsOptimalSpace X f ε :=
  fun _ hx ↦ ⟨hx.1, xHat, hxHat, hx.2⟩

/-- Union representation of the multi-criteria epsilon-optimal space over the Pareto set:
`multiEpsOptimalSpace X f ε = ⋃ xHat ∈ paretoSet X f, pointEpsOptimalSpace X f ε xHat`. -/
theorem multiEpsOptimalSpace_eq_biUnion (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    multiEpsOptimalSpace X f ε =
      ⋃ xHat ∈ Multiobjective.paretoSet X f, pointEpsOptimalSpace X f ε xHat := by
  ext x
  simp only [mem_multiEpsOptimalSpace_iff, Set.mem_iUnion, mem_pointEpsOptimalSpace_iff]
  exact ⟨fun ⟨hx, xHat, hxHat, hle⟩ ↦ ⟨xHat, hxHat, hx, hle⟩,
    fun ⟨xHat, hxHat, hx, hle⟩ ↦ ⟨hx, xHat, hxHat, hle⟩⟩

/-- The multi-criteria epsilon-optimal space in objective space
`f '' multiEpsOptimalSpace X f ε`. -/
def multiEpsOptimalSpaceObj (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) : Set (κ → ℝ) :=
  f '' multiEpsOptimalSpace X f ε

/-- Definitional equality for `multiEpsOptimalSpaceObj`. -/
theorem multiEpsOptimalSpaceObj_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    multiEpsOptimalSpaceObj X f ε = f '' multiEpsOptimalSpace X f ε := rfl

/-- Membership characterization for `multiEpsOptimalSpaceObj`. -/
@[simp, grind =]
theorem mem_multiEpsOptimalSpaceObj_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {y : κ → ℝ} :
    y ∈ multiEpsOptimalSpaceObj X f ε ↔ ∃ x ∈ multiEpsOptimalSpace X f ε, f x = y := Iff.rfl

/-- Inclusion `multiEpsOptimalSpaceObj X f ε ⊆ objectiveImage X f`. -/
theorem multiEpsOptimalSpaceObj_subset_objectiveImage (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    multiEpsOptimalSpaceObj X f ε ⊆ objectiveImage X f :=
  Set.image_mono (multiEpsOptimalSpace_subset X f ε)

/-- Intrinsic objective-space characterization of `multiEpsOptimalSpaceObj X f ε` directly in terms
of `objectiveImage X f` and `Multiobjective.paretoFront X f`. -/
theorem multiEpsOptimalSpaceObj_eq_sep (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    multiEpsOptimalSpaceObj X f ε =
      {y ∈ objectiveImage X f |
        ∃ yHat ∈ Multiobjective.paretoFront X f, ∀ k, y k ≤ (1 + ε k) * yHat k} := by
  ext y
  simp only [mem_multiEpsOptimalSpaceObj_iff, mem_multiEpsOptimalSpace_iff, mem_objectiveImage_iff,
    Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨x, ⟨hx, xHat, hxHat, hle⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨f xHat, ⟨xHat, hxHat, rfl⟩, hle⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨_, ⟨xHat, hxHat, rfl⟩, hle⟩⟩
    exact ⟨x, ⟨hx, xHat, hxHat, hle⟩, rfl⟩

/-- The finite-sample approximate epsilon-optimal decision space
`{x ∈ X | ∃ xHat ∈ Pm, ∀ k, f x k ≤ (1 + ε k) * f xHat k}` generated by `Pm : Finset α`. -/
def approxMultiEpsOptimalSpace (X : Set α) (f : α → κ → ℝ) (Pm : Finset α) (ε : κ → ℝ) :
    Set α :=
  {x ∈ X | ∃ xHat ∈ Pm, ∀ k, f x k ≤ (1 + ε k) * f xHat k}

/-- Definitional equality for `approxMultiEpsOptimalSpace`. -/
theorem approxMultiEpsOptimalSpace_def (X : Set α) (f : α → κ → ℝ) (Pm : Finset α) (ε : κ → ℝ) :
    approxMultiEpsOptimalSpace X f Pm ε =
      {x ∈ X | ∃ xHat ∈ Pm, ∀ k, f x k ≤ (1 + ε k) * f xHat k} := rfl

/-- Membership characterization for `approxMultiEpsOptimalSpace`. -/
@[simp, grind =]
theorem mem_approxMultiEpsOptimalSpace_iff {X : Set α} {f : α → κ → ℝ} {Pm : Finset α}
    {ε : κ → ℝ} {x : α} :
    x ∈ approxMultiEpsOptimalSpace X f Pm ε ↔
      x ∈ X ∧ ∃ xHat ∈ Pm, ∀ k, f x k ≤ (1 + ε k) * f xHat k := Iff.rfl

/-- Inclusion `approxMultiEpsOptimalSpace X f Pm ε ⊆ X`. -/
theorem approxMultiEpsOptimalSpace_subset (X : Set α) (f : α → κ → ℝ) (Pm : Finset α)
    (ε : κ → ℝ) : approxMultiEpsOptimalSpace X f Pm ε ⊆ X := fun _ hx ↦ hx.1

/-- Empty-sample evaluation `approxMultiEpsOptimalSpace X f ∅ ε = ∅`. -/
@[simp, grind =]
theorem approxMultiEpsOptimalSpace_empty (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) :
    approxMultiEpsOptimalSpace X f ∅ ε = ∅ := by
  ext x
  simp

/-- Singleton-sample evaluation:
`approxMultiEpsOptimalSpace X f {xHat} ε = pointEpsOptimalSpace X f ε xHat`. -/
@[simp, grind =]
theorem approxMultiEpsOptimalSpace_singleton (X : Set α) (f : α → κ → ℝ) (xHat : α) (ε : κ → ℝ) :
    approxMultiEpsOptimalSpace X f {xHat} ε = pointEpsOptimalSpace X f ε xHat := by
  ext x
  simp

/-- Every fiber `pointEpsOptimalSpace X f ε xHat` for `xHat ∈ Pm` is contained in
`approxMultiEpsOptimalSpace X f Pm ε`. -/
theorem pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace {X : Set α} {f : α → κ → ℝ}
    {Pm : Finset α} {ε : κ → ℝ} {xHat : α} (hxHat : xHat ∈ Pm) :
    pointEpsOptimalSpace X f ε xHat ⊆ approxMultiEpsOptimalSpace X f Pm ε :=
  fun _ hx ↦ ⟨hx.1, xHat, hxHat, hx.2⟩

/-- Union representation of the approximate epsilon-optimal space over `Pm`:
`approxMultiEpsOptimalSpace X f Pm ε = ⋃ xHat ∈ Pm, pointEpsOptimalSpace X f ε xHat`. -/
theorem approxMultiEpsOptimalSpace_eq_biUnion (X : Set α) (f : α → κ → ℝ) (Pm : Finset α)
    (ε : κ → ℝ) :
    approxMultiEpsOptimalSpace X f Pm ε = ⋃ xHat ∈ Pm, pointEpsOptimalSpace X f ε xHat := by
  ext x
  simp only [mem_approxMultiEpsOptimalSpace_iff, Set.mem_iUnion, mem_pointEpsOptimalSpace_iff]
  exact ⟨fun ⟨hx, xHat, hxHat, hle⟩ ↦ ⟨xHat, hxHat, hx, hle⟩,
    fun ⟨xHat, hxHat, hx, hle⟩ ↦ ⟨hx, xHat, hxHat, hle⟩⟩

/-- The approximate multi-criteria epsilon-optimal space in objective space
`f '' approxMultiEpsOptimalSpace X f Pm ε`. -/
def approxMultiEpsOptimalSpaceObj (X : Set α) (f : α → κ → ℝ) (Pm : Finset α) (ε : κ → ℝ) :
    Set (κ → ℝ) :=
  f '' approxMultiEpsOptimalSpace X f Pm ε

/-- Definitional equality for `approxMultiEpsOptimalSpaceObj`. -/
theorem approxMultiEpsOptimalSpaceObj_def (X : Set α) (f : α → κ → ℝ) (Pm : Finset α)
    (ε : κ → ℝ) :
    approxMultiEpsOptimalSpaceObj X f Pm ε = f '' approxMultiEpsOptimalSpace X f Pm ε := rfl

/-- Membership characterization for `approxMultiEpsOptimalSpaceObj`. -/
@[simp, grind =]
theorem mem_approxMultiEpsOptimalSpaceObj_iff {X : Set α} {f : α → κ → ℝ} {Pm : Finset α}
    {ε : κ → ℝ} {y : κ → ℝ} :
    y ∈ approxMultiEpsOptimalSpaceObj X f Pm ε ↔
      ∃ x ∈ approxMultiEpsOptimalSpace X f Pm ε, f x = y := Iff.rfl

/-- Intrinsic objective-space characterization of `approxMultiEpsOptimalSpaceObj X f Pm ε` via
`approxParetoFrontObj f Pm`. -/
theorem approxMultiEpsOptimalSpaceObj_eq_sep (X : Set α) (f : α → κ → ℝ) (Pm : Finset α)
    (ε : κ → ℝ) :
    approxMultiEpsOptimalSpaceObj X f Pm ε =
      {y ∈ objectiveImage X f |
        ∃ yHat ∈ approxParetoFrontObj f Pm, ∀ k, y k ≤ (1 + ε k) * yHat k} := by
  ext y
  simp only [mem_approxMultiEpsOptimalSpaceObj_iff, mem_approxMultiEpsOptimalSpace_iff,
    mem_objectiveImage_iff, mem_approxParetoFrontObj_iff]
  constructor
  · rintro ⟨x, ⟨hx, xHat, hxHat, hle⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨f xHat, ⟨xHat, hxHat, rfl⟩, hle⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨_, ⟨xHat, hxHat, rfl⟩, hle⟩⟩
    exact ⟨x, ⟨hx, xHat, hxHat, hle⟩, rfl⟩

/-- Under `IsNonnegObjectives X f` and `∀ k, 0 ≤ ε k`, the Pareto set is contained in
`multiEpsOptimalSpace X f ε`. -/
theorem paretoSet_subset_multiEpsOptimalSpace {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) :
    Multiobjective.paretoSet X f ⊆ multiEpsOptimalSpace X f ε :=
  fun _ hxHat ↦ pointEpsOptimalSpace_subset_multiEpsOptimalSpace hxHat
    (self_mem_pointEpsOptimalSpace hxHat.mem hf hε)

/-- Under `IsNonnegObjectives X f` and `∀ k, 0 ≤ ε k`, the objective-space Pareto front is
contained in `multiEpsOptimalSpaceObj X f ε`. -/
theorem paretoFront_subset_multiEpsOptimalSpaceObj {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) :
    Multiobjective.paretoFront X f ⊆ multiEpsOptimalSpaceObj X f ε :=
  Set.image_mono (paretoSet_subset_multiEpsOptimalSpace hf hε)

/-- Under `IsNonnegObjectives X f`, `∀ k, 0 ≤ ε k`, and `(↑Pm : Set α) ⊆ X`, every point of `Pm`
belongs to `approxMultiEpsOptimalSpace X f Pm ε`. -/
theorem coe_subset_approxMultiEpsOptimalSpace {X : Set α} {f : α → κ → ℝ} {Pm : Finset α}
    {ε : κ → ℝ} (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) (hPmX : (↑Pm : Set α) ⊆ X) :
    (↑Pm : Set α) ⊆ approxMultiEpsOptimalSpace X f Pm ε :=
  fun _ hxHat ↦ pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace hxHat
    (self_mem_pointEpsOptimalSpace (hPmX hxHat) hf hε)

/-- Nonemptiness of `approxMultiEpsOptimalSpace X f Pm ε` when `Pm.Nonempty`, `(↑Pm : Set α) ⊆ X`,
`IsNonnegObjectives X f`, and `∀ k, 0 ≤ ε k`. -/
theorem approxMultiEpsOptimalSpace_nonempty {X : Set α} {f : α → κ → ℝ} {Pm : Finset α}
    {ε : κ → ℝ} (hPm : Pm.Nonempty) (hPmX : (↑Pm : Set α) ⊆ X) (hf : IsNonnegObjectives X f)
    (hε : ∀ k, 0 ≤ ε k) :
    (approxMultiEpsOptimalSpace X f Pm ε).Nonempty := by
  obtain ⟨xHat, hxHat⟩ := hPm
  exact ⟨xHat, coe_subset_approxMultiEpsOptimalSpace hf hε hPmX hxHat⟩

/-- Zero-deviation collapse: at `ε = 0`, `multiEpsOptimalSpace X f 0` equals the Pareto set
`Multiobjective.paretoSet X f`. -/
@[simp, grind =]
theorem multiEpsOptimalSpace_zero (X : Set α) (f : α → κ → ℝ) :
    multiEpsOptimalSpace X f 0 = Multiobjective.paretoSet X f := by
  ext x
  rw [mem_multiEpsOptimalSpace_iff]
  constructor
  · rintro ⟨hx, xHat, hxHat, hle⟩
    have hle' : ∀ k, f x k ≤ f xHat k := fun k ↦ by simpa using hle k
    exact mem_paretoSet_of_obj_eq hx hxHat (obj_eq_of_le_of_mem_paretoSet hx hxHat hle')
  · intro hx
    exact ⟨hx.mem, x, hx, fun k ↦ by simp⟩

/-- Zero-deviation collapse in objective space: at `ε = 0`, `multiEpsOptimalSpaceObj X f 0` equals
`Multiobjective.paretoFront X f`. -/
@[simp, grind =]
theorem multiEpsOptimalSpaceObj_zero (X : Set α) (f : α → κ → ℝ) :
    multiEpsOptimalSpaceObj X f 0 = Multiobjective.paretoFront X f := by
  rw [multiEpsOptimalSpaceObj_def, multiEpsOptimalSpace_zero, Multiobjective.paretoFront_def]

/-- Single-objective specialization (`[Unique κ]`): when `xStar ∈ X` minimizes
`fun x ↦ f x default` on `X`, `multiEpsOptimalSpace X f ε` collapses to the single-objective
`epsOptimalSpace X (fun x ↦ f x default) xStar (ε default)`. -/
theorem multiEpsOptimalSpace_unique_eq [Unique κ] {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {xStar : α} (hxStar : xStar ∈ X) (hmin : IsMinOn (fun x ↦ f x default) X xStar) :
    multiEpsOptimalSpace X f ε =
      epsOptimalSpace X (fun x ↦ f x default) xStar (ε default) := by
  have hxStarPar : xStar ∈ Multiobjective.paretoSet X f :=
    Multiobjective.isEfficient_iff_mem_and_isMinOn_unique.mpr ⟨hxStar, hmin⟩
  ext x
  simp only [mem_multiEpsOptimalSpace_iff, mem_epsOptimalSpace_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun hle ↦ ⟨xStar, hxStarPar, fun k ↦ ?_⟩⟩
  · rintro ⟨xHat, hxHat, hle⟩
    obtain ⟨hxHatMem, hxHatMin⟩ :=
      Multiobjective.isEfficient_iff_mem_and_isMinOn_unique.mp hxHat
    have hval : f xHat default = f xStar default :=
      le_antisymm (hxHatMin hxStar) (hmin hxHatMem)
    exact hval ▸ hle default
  · rw [Unique.eq_default k]
    exact hle

/-- Inclusion of the approximate epsilon-optimal space into the full epsilon-optimal space whenever
`(↑Pm : Set α) ⊆ Multiobjective.paretoSet X f`. -/
theorem approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace {X : Set α} {f : α → κ → ℝ}
    {Pm : Finset α} {ε : κ → ℝ} (hPm : (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f) :
    approxMultiEpsOptimalSpace X f Pm ε ⊆ multiEpsOptimalSpace X f ε :=
  fun _ ⟨hx, xHat, hxHat, hle⟩ ↦ ⟨hx, xHat, hPm hxHat, hle⟩

/-- Inclusion `approxMultiEpsOptimalSpace X f Pm ε ⊆ multiEpsOptimalSpace X f ε` for an `m`-point
approximate Pareto front `IsApproxParetoFront X f m Pm`. -/
theorem IsApproxParetoFront.approxMultiEpsOptimalSpace_subset {X : Set α} {f : α → κ → ℝ}
    {m : ℕ} {Pm : Finset α} (h : IsApproxParetoFront X f m Pm) (ε : κ → ℝ) :
    approxMultiEpsOptimalSpace X f Pm ε ⊆ multiEpsOptimalSpace X f ε :=
  approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace h.coe_subset_paretoSet

/-- Objective-space inclusion
`approxMultiEpsOptimalSpaceObj X f Pm ε ⊆ multiEpsOptimalSpaceObj X f ε`
whenever `(↑Pm : Set α) ⊆ Multiobjective.paretoSet X f`. -/
theorem approxMultiEpsOptimalSpaceObj_subset_multiEpsOptimalSpaceObj {X : Set α} {f : α → κ → ℝ}
    {Pm : Finset α} {ε : κ → ℝ} (hPm : (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f) :
    approxMultiEpsOptimalSpaceObj X f Pm ε ⊆ multiEpsOptimalSpaceObj X f ε :=
  Set.image_mono (approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPm)

/-- Objective-space inclusion for an `m`-point approximate Pareto front. -/
theorem IsApproxParetoFront.approxMultiEpsOptimalSpaceObj_subset {X : Set α} {f : α → κ → ℝ}
    {m : ℕ} {Pm : Finset α} (h : IsApproxParetoFront X f m Pm) (ε : κ → ℝ) :
    approxMultiEpsOptimalSpaceObj X f Pm ε ⊆ multiEpsOptimalSpaceObj X f ε :=
  approxMultiEpsOptimalSpaceObj_subset_multiEpsOptimalSpaceObj h.coe_subset_paretoSet

/-- Monotonicity of `approxMultiEpsOptimalSpace` in the sample set `Pm`: adding efficient points to
the approximate Pareto front enlarges coverage of the epsilon-optimal space. -/
theorem approxMultiEpsOptimalSpace_mono_finset {X : Set α} {f : α → κ → ℝ} {Pm₁ Pm₂ : Finset α}
    {ε : κ → ℝ} (hP : Pm₁ ⊆ Pm₂) :
    approxMultiEpsOptimalSpace X f Pm₁ ε ⊆ approxMultiEpsOptimalSpace X f Pm₂ ε :=
  fun _ ⟨hx, xHat, hxHat, hle⟩ ↦ ⟨hx, xHat, hP hxHat, hle⟩

/-- Monotonicity of `approxMultiEpsOptimalSpaceObj` in the sample set `Pm`. -/
theorem approxMultiEpsOptimalSpaceObj_mono_finset {X : Set α} {f : α → κ → ℝ}
    {Pm₁ Pm₂ : Finset α} {ε : κ → ℝ} (hP : Pm₁ ⊆ Pm₂) :
    approxMultiEpsOptimalSpaceObj X f Pm₁ ε ⊆ approxMultiEpsOptimalSpaceObj X f Pm₂ ε :=
  Set.image_mono (approxMultiEpsOptimalSpace_mono_finset hP)

/-- Monotonicity of `multiEpsOptimalSpace` in the suboptimality vector `ε` under
`IsNonnegObjectives X f`. -/
theorem multiEpsOptimalSpace_mono_eps {X : Set α} {f : α → κ → ℝ} {ε₁ ε₂ : κ → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ε₁ ≤ ε₂) :
    multiEpsOptimalSpace X f ε₁ ⊆ multiEpsOptimalSpace X f ε₂ := by
  rintro x ⟨hx, xHat, hxHat, hle⟩
  exact ⟨hx, xHat, hxHat,
    (pointEpsOptimalSpace_mono_eps hxHat.mem hf hε ⟨hx, hle⟩).2⟩

/-- Monotonicity of `approxMultiEpsOptimalSpace` in `(Pm, ε)` when `(↑Pm₁ : Set α) ⊆ X` and
`IsNonnegObjectives X f`. -/
theorem approxMultiEpsOptimalSpace_mono_eps {X : Set α} {f : α → κ → ℝ} {Pm₁ Pm₂ : Finset α}
    {ε₁ ε₂ : κ → ℝ} (hf : IsNonnegObjectives X f) (hPm₁ : (↑Pm₁ : Set α) ⊆ X)
    (hP : Pm₁ ⊆ Pm₂) (hε : ε₁ ≤ ε₂) :
    approxMultiEpsOptimalSpace X f Pm₁ ε₁ ⊆ approxMultiEpsOptimalSpace X f Pm₂ ε₂ := by
  rintro x ⟨hx, xHat, hxHat, hle⟩
  exact ⟨hx, xHat, hP hxHat,
    (pointEpsOptimalSpace_mono_eps (hPm₁ hxHat) hf hε ⟨hx, hle⟩).2⟩

end MultiEpsOptimalSpaces

/-! ### 5. Finite-sample linear threshold computation and sharpness -/

section ThresholdAlgorithm

variable {ι κ : Type*} [Fintype ι]

/-- The exact minimum threshold `c^* = inf_{x ∈ X^ε} d^T x` of a linear functional `dotProduct d`
over the full multi-criteria epsilon-optimal space `multiEpsOptimalSpace X f ε`. -/
noncomputable def multiOptimalThreshold (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ) (ε : κ → ℝ)
    (d : ι → ℝ) : ℝ :=
  sInf (dotProduct d '' multiEpsOptimalSpace X f ε)

/-- Definitional equality for `multiOptimalThreshold`. -/
theorem multiOptimalThreshold_def (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ) (ε : κ → ℝ)
    (d : ι → ℝ) :
    multiOptimalThreshold X f ε d = sInf (dotProduct d '' multiEpsOptimalSpace X f ε) := rfl

/-- When `dotProduct d '' multiEpsOptimalSpace X f ε` is bounded below, every
`x ∈ multiEpsOptimalSpace X f ε` satisfies `multiOptimalThreshold X f ε d ≤ dotProduct d x`. -/
theorem multiOptimalThreshold_le_dotProduct {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ}
    {d : ι → ℝ} (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε))
    {x : ι → ℝ} (hx : x ∈ multiEpsOptimalSpace X f ε) :
    multiOptimalThreshold X f ε d ≤ dotProduct d x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Greatest-lower-bound optimality of `multiOptimalThreshold`: any scalar `c` satisfying
`∀ x ∈ multiEpsOptimalSpace X f ε, c ≤ dotProduct d x` on a nonempty `multiEpsOptimalSpace X f ε`
satisfies `c ≤ multiOptimalThreshold X f ε d`. -/
theorem le_multiOptimalThreshold_iff {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ}
    {d : ι → ℝ} (hne : (multiEpsOptimalSpace X f ε).Nonempty)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε)) {c : ℝ} :
    c ≤ multiOptimalThreshold X f ε d ↔
      ∀ x ∈ multiEpsOptimalSpace X f ε, c ≤ dotProduct d x := by
  rw [multiOptimalThreshold_def, le_csInf_iff hbdd (hne.image (dotProduct d))]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The pointwise fiber minimum threshold `c_i = inf_{x ∈ X^ε(xHat)} d^T x` over
`pointEpsOptimalSpace X f ε xHat`. -/
noncomputable def pointOptimalThreshold (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ) (ε : κ → ℝ)
    (d xHat : ι → ℝ) : ℝ :=
  sInf (dotProduct d '' pointEpsOptimalSpace X f ε xHat)

/-- Definitional equality for `pointOptimalThreshold`. -/
theorem pointOptimalThreshold_def (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ) (ε : κ → ℝ)
    (d xHat : ι → ℝ) :
    pointOptimalThreshold X f ε d xHat = sInf (dotProduct d '' pointEpsOptimalSpace X f ε xHat) :=
  rfl

/-- Fiberwise lower bound `pointOptimalThreshold X f ε d xHat ≤ dotProduct d x` for any
`x ∈ pointEpsOptimalSpace X f ε xHat`. -/
theorem pointOptimalThreshold_le_dotProduct {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ}
    {d xHat : ι → ℝ} (hbdd : BddBelow (dotProduct d '' pointEpsOptimalSpace X f ε xHat))
    {x : ι → ℝ} (hx : x ∈ pointEpsOptimalSpace X f ε xHat) :
    pointOptimalThreshold X f ε d xHat ≤ dotProduct d x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Greatest-lower-bound characterization of `pointOptimalThreshold` when the fiber is nonempty
and bounded below. -/
theorem le_pointOptimalThreshold_iff {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ}
    {d xHat : ι → ℝ} (hne : (pointEpsOptimalSpace X f ε xHat).Nonempty)
    (hbdd : BddBelow (dotProduct d '' pointEpsOptimalSpace X f ε xHat)) {c : ℝ} :
    c ≤ pointOptimalThreshold X f ε d xHat ↔
      ∀ x ∈ pointEpsOptimalSpace X f ε xHat, c ≤ dotProduct d x := by
  rw [pointOptimalThreshold_def, le_csInf_iff hbdd (hne.image (dotProduct d))]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The minimum threshold `inf_{x ∈ X^ε_m} d^T x` over the approximate epsilon-optimal space
`approxMultiEpsOptimalSpace X f Pm ε`. -/
noncomputable def approxOptimalThreshold (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ)
    (Pm : Finset (ι → ℝ)) (ε : κ → ℝ) (d : ι → ℝ) : ℝ :=
  sInf (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε)

/-- Definitional equality for `approxOptimalThreshold`. -/
theorem approxOptimalThreshold_def (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ)
    (Pm : Finset (ι → ℝ)) (ε : κ → ℝ) (d : ι → ℝ) :
    approxOptimalThreshold X f Pm ε d =
      sInf (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε) := rfl

/-- Approximate-space lower bound `approxOptimalThreshold X f Pm ε d ≤ dotProduct d x` for
`x ∈ approxMultiEpsOptimalSpace X f Pm ε`. -/
theorem approxOptimalThreshold_le_dotProduct {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm : Finset (ι → ℝ)} {ε : κ → ℝ} {d : ι → ℝ}
    (hbdd : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε))
    {x : ι → ℝ} (hx : x ∈ approxMultiEpsOptimalSpace X f Pm ε) :
    approxOptimalThreshold X f Pm ε d ≤ dotProduct d x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Finite minimum-of-minima threshold `c̃ = min_{xHat ∈ Pm} c(xHat)` computed across a nonempty
sample `Pm : Finset (ι → ℝ)` of Pareto-efficient decisions. -/
noncomputable def alg2Threshold (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ)
    (Pm : Finset (ι → ℝ)) (hPm : Pm.Nonempty) (ε : κ → ℝ) (d : ι → ℝ) : ℝ :=
  Pm.inf' hPm (pointOptimalThreshold X f ε d)

/-- Definitional equality for `alg2Threshold`. -/
theorem alg2Threshold_def (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ)
    (Pm : Finset (ι → ℝ)) (hPm : Pm.Nonempty) (ε : κ → ℝ) (d : ι → ℝ) :
    alg2Threshold X f Pm hPm ε d = Pm.inf' hPm (pointOptimalThreshold X f ε d) := rfl

/-- Universal lower-bound characterization `c ≤ alg2Threshold X f Pm hPm ε d` across `xHat ∈ Pm`. -/
@[simp, grind =]
theorem le_alg2Threshold_iff {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)}
    {hPm : Pm.Nonempty} {ε : κ → ℝ} {d : ι → ℝ} {c : ℝ} :
    c ≤ alg2Threshold X f Pm hPm ε d ↔ ∀ xHat ∈ Pm, c ≤ pointOptimalThreshold X f ε d xHat :=
  Finset.le_inf'_iff hPm (pointOptimalThreshold X f ε d)

/-- For every `xHat ∈ Pm`, `alg2Threshold X f Pm hPm ε d ≤ pointOptimalThreshold X f ε d xHat`. -/
theorem alg2Threshold_le_pointOptimalThreshold {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm : Finset (ι → ℝ)} {hPm : Pm.Nonempty} {ε : κ → ℝ} {d xHat : ι → ℝ}
    (hxHat : xHat ∈ Pm) :
    alg2Threshold X f Pm hPm ε d ≤ pointOptimalThreshold X f ε d xHat :=
  Finset.inf'_le (pointOptimalThreshold X f ε d) hxHat

/-- Singleton evaluation of `alg2Threshold`. -/
@[simp, grind =]
theorem alg2Threshold_singleton (X : Set (ι → ℝ)) (f : (ι → ℝ) → κ → ℝ) (xHat : ι → ℝ)
    (ε : κ → ℝ) (d : ι → ℝ) :
    alg2Threshold X f {xHat} (Finset.singleton_nonempty xHat) ε d =
      pointOptimalThreshold X f ε d xHat :=
  Finset.inf'_singleton (pointOptimalThreshold X f ε d)

/-- Antitonicity of `alg2Threshold` with respect to `Pm` on arbitrary nonempty finite subsets:
`Pm₁ ⊆ Pm₂` implies `alg2Threshold X f Pm₂ _ ε d ≤ alg2Threshold X f Pm₁ hPm₁ ε d`. -/
theorem alg2Threshold_le_of_subset {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm₁ Pm₂ : Finset (ι → ℝ)} (hPm₁ : Pm₁.Nonempty) (hSub : Pm₁ ⊆ Pm₂) (ε : κ → ℝ)
    (d : ι → ℝ) :
    alg2Threshold X f Pm₂ (hPm₁.mono hSub) ε d ≤ alg2Threshold X f Pm₁ hPm₁ ε d :=
  Finset.le_inf' hPm₁ _ fun _ hxHat ↦
    Finset.inf'_le _ (hSub hxHat)

/-- Minimum-of-minima identity: minimizing `dotProduct d` over each fiber
`pointEpsOptimalSpace X f ε xHat` for `xHat ∈ Pm` and taking the finite minimum equals minimizing
`dotProduct d` over the union `approxMultiEpsOptimalSpace X f Pm ε`. -/
theorem alg2Threshold_eq_approxOptimalThreshold {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty) {ε : κ → ℝ} {d : ι → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hbdd : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε)) :
    alg2Threshold X f Pm hPm ε d = approxOptimalThreshold X f Pm ε d := by
  have hBddFiber : ∀ xHat ∈ Pm, BddBelow (dotProduct d '' pointEpsOptimalSpace X f ε xHat) :=
    fun xHat hxHat ↦ hbdd.mono
      (Set.image_mono (pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace hxHat))
  have hNeApprox : (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε).Nonempty :=
    (approxMultiEpsOptimalSpace_nonempty hPm hPmX hf hε).image (dotProduct d)
  apply le_antisymm
  · refine le_csInf hNeApprox ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxX, xHat, hxHat, hle⟩ := hx
    exact (alg2Threshold_le_pointOptimalThreshold hxHat).trans
      (pointOptimalThreshold_le_dotProduct (hBddFiber xHat hxHat) ⟨hxX, hle⟩)
  · refine Finset.le_inf' hPm _ fun xHat hxHat ↦ ?_
    have hNeFiber : (dotProduct d '' pointEpsOptimalSpace X f ε xHat).Nonempty :=
      (pointEpsOptimalSpace_nonempty (hPmX hxHat) hf hε).image (dotProduct d)
    exact csInf_le_csInf hbdd hNeFiber
      (Set.image_mono (pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace hxHat))

/-- Every point `x ∈ approxMultiEpsOptimalSpace X f Pm ε` satisfies the linear inequality
`alg2Threshold X f Pm hPm ε d ≤ dotProduct d x`. -/
theorem alg2Threshold_le_dotProduct_on_approx {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty) {ε : κ → ℝ} {d : ι → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hbdd : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε))
    {x : ι → ℝ} (hx : x ∈ approxMultiEpsOptimalSpace X f Pm ε) :
    alg2Threshold X f Pm hPm ε d ≤ dotProduct d x := by
  rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX hbdd]
  exact approxOptimalThreshold_le_dotProduct hbdd hx

/-- Upper-bound inequality `c^* ≤ c̃`: when `(↑Pm : Set (ι → ℝ)) ⊆ Multiobjective.paretoSet X f`,
the finite-sample threshold `alg2Threshold` upper-bounds the true near-optimal threshold
`multiOptimalThreshold`. -/
theorem multiOptimalThreshold_le_alg2Threshold_of_subset_paretoSet {X : Set (ι → ℝ)}
    {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty) {ε : κ → ℝ} {d : ι → ℝ}
    (hPmPar : (↑Pm : Set (ι → ℝ)) ⊆ Multiobjective.paretoSet X f)
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε)) :
    multiOptimalThreshold X f ε d ≤ alg2Threshold X f Pm hPm ε d := by
  have hSub : approxMultiEpsOptimalSpace X f Pm ε ⊆ multiEpsOptimalSpace X f ε :=
    approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPmPar
  have hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X := hPmPar.trans (Multiobjective.paretoSet_subset X f)
  have hBddApprox : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε) :=
    hbdd.mono (Set.image_mono hSub)
  have hNeApprox : (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε).Nonempty :=
    (approxMultiEpsOptimalSpace_nonempty hPm hPmX hf hε).image (dotProduct d)
  rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX hBddApprox]
  exact csInf_le_csInf hbdd hNeApprox (Set.image_mono hSub)

/-- Upper-bound inequality `c^* ≤ c̃` for an `m`-point approximate Pareto front
`IsApproxParetoFront X f m Pm`: `multiOptimalThreshold X f ε d ≤ alg2Threshold X f Pm hPm ε d`. -/
theorem multiOptimalThreshold_le_alg2Threshold {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {m : ℕ}
    {Pm : Finset (ι → ℝ)} (hApprox : IsApproxParetoFront X f m Pm) (hPm : Pm.Nonempty)
    {ε : κ → ℝ} {d : ι → ℝ} (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε)) :
    multiOptimalThreshold X f ε d ≤ alg2Threshold X f Pm hPm ε d :=
  multiOptimalThreshold_le_alg2Threshold_of_subset_paretoSet hPm hApprox.coe_subset_paretoSet hf
    hε hbdd

/-- Monotone tightening of `alg2Threshold` toward `multiOptimalThreshold` when enlarging the Pareto
sample `Pm₁ ⊆ Pm₂`: `c^* ≤ c̃(Pm₂) ≤ c̃(Pm₁)`. -/
theorem alg2Threshold_anti_paretoSubset {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm₁ Pm₂ : Finset (ι → ℝ)} (hPm₁ : Pm₁.Nonempty) (hSub : Pm₁ ⊆ Pm₂)
    (hPm₂Par : (↑Pm₂ : Set (ι → ℝ)) ⊆ Multiobjective.paretoSet X f)
    {ε : κ → ℝ} {d : ι → ℝ} (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε)) :
    multiOptimalThreshold X f ε d ≤ alg2Threshold X f Pm₂ (hPm₁.mono hSub) ε d ∧
      alg2Threshold X f Pm₂ (hPm₁.mono hSub) ε d ≤ alg2Threshold X f Pm₁ hPm₁ ε d :=
  ⟨multiOptimalThreshold_le_alg2Threshold_of_subset_paretoSet (hPm₁.mono hSub) hPm₂Par hf hε hbdd,
    alg2Threshold_le_of_subset hPm₁ hSub ε d⟩

/-- Exactness when `approxMultiEpsOptimalSpace X f Pm ε = multiEpsOptimalSpace X f ε`: the
finite-sample output `alg2Threshold` equals `multiOptimalThreshold`. -/
theorem alg2Threshold_eq_multiOptimalThreshold_of_space_eq {X : Set (ι → ℝ)}
    {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty) {ε : κ → ℝ} {d : ι → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε))
    (heq : approxMultiEpsOptimalSpace X f Pm ε = multiEpsOptimalSpace X f ε) :
    alg2Threshold X f Pm hPm ε d = multiOptimalThreshold X f ε d := by
  have hBddApprox : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε) :=
    heq.symm ▸ hbdd
  rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX hBddApprox,
    approxOptimalThreshold_def, multiOptimalThreshold_def, heq]

/-- When `approxMultiEpsOptimalSpace X f Pm ε = multiEpsOptimalSpace X f ε`, the linear inequality
`alg2Threshold X f Pm hPm ε d ≤ dotProduct d x` is genuinely necessary on the entire
`multiEpsOptimalSpace X f ε`. -/
theorem alg2Threshold_le_dotProduct_of_space_eq {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty) {ε : κ → ℝ} {d : ι → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε))
    (heq : approxMultiEpsOptimalSpace X f Pm ε = multiEpsOptimalSpace X f ε) :
    ∀ x ∈ multiEpsOptimalSpace X f ε, alg2Threshold X f Pm hPm ε d ≤ dotProduct d x := by
  intro x hx
  rw [alg2Threshold_eq_multiOptimalThreshold_of_space_eq hPm hf hε hPmX hbdd heq]
  exact multiOptimalThreshold_le_dotProduct hbdd hx

end ThresholdAlgorithm

/-! ### 6. Bi-objective sharpness witness for uncovered near-optimal points -/

section SharpnessWitness

/-- First Pareto-efficient benchmark point `![2, 1]` in `Fin 2 → ℝ`. -/
private def witnessPointA : Fin 2 → ℝ := ![2, 1]

/-- Second Pareto-efficient benchmark point `![1, 2]` in `Fin 2 → ℝ`. -/
private def witnessPointB : Fin 2 → ℝ := ![1, 2]

/-- Two-point feasible decision set `{![2, 1], ![1, 2]}` in `Fin 2 → ℝ` with coordinatewise
objectives `id : (Fin 2 → ℝ) → Fin 2 → ℝ`. -/
private def witnessFeasible : Set (Fin 2 → ℝ) := {witnessPointA, witnessPointB}

private lemma isNonnegObjectives_witness :
    IsNonnegObjectives witnessFeasible (id : (Fin 2 → ℝ) → Fin 2 → ℝ) := by
  rintro x (rfl | rfl) k <;> fin_cases k <;> simp [witnessPointA, witnessPointB]

private lemma witnessPointA_mem_paretoSet :
    witnessPointA ∈ Multiobjective.paretoSet witnessFeasible id := by
  refine isEfficient_paper_iff.mpr ⟨Set.mem_insert _ _, ?_⟩
  rintro ⟨xHat, hxHat, hle, _, hlt⟩
  rcases hxHat with rfl | rfl
  · exact lt_irrefl _ hlt
  · have h1 : witnessPointB 1 ≤ witnessPointA 1 := hle 1
    simp [witnessPointA, witnessPointB] at h1

private lemma witnessPointB_mem_paretoSet :
    witnessPointB ∈ Multiobjective.paretoSet witnessFeasible id := by
  refine isEfficient_paper_iff.mpr ⟨Set.mem_insert_of_mem _ rfl, ?_⟩
  rintro ⟨xHat, hxHat, hle, _, hlt⟩
  rcases hxHat with rfl | rfl
  · have h0 : witnessPointA 0 ≤ witnessPointB 0 := hle 0
    simp [witnessPointA, witnessPointB] at h0
  · exact lt_irrefl _ hlt

/-- Explicit bi-objective (`κ = Fin 2`) sharpness theorem on `Fin 2 → ℝ`: there exist a feasible
set `X : Set (Fin 2 → ℝ)`, a nonnegative objective map `f : (Fin 2 → ℝ) → Fin 2 → ℝ`, a `1`-point
approximate Pareto front `Pm` (`hPm : Pm.Nonempty`), a strictly positive suboptimality vector `ε`
(`∀ k, 0 < ε k`), a binary direction vector `d : Fin 2 → ℝ` (`Optimization.IsBinaryVec d`), and an
uncovered point `x ∈ multiEpsOptimalSpace X f ε \ approxMultiEpsOptimalSpace X f Pm ε` such that
`dotProduct d x < alg2Threshold X f Pm hPm ε d` and
`multiOptimalThreshold X f ε d < alg2Threshold X f Pm hPm ε d`. -/
theorem exists_mem_multiEpsOptimalSpace_sdiff_lt_alg2Threshold :
    ∃ (X : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (Pm : Finset (Fin 2 → ℝ))
      (hPm : Pm.Nonempty) (ε : Fin 2 → ℝ) (d : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      IsApproxParetoFront X f 1 Pm ∧
      IsNonnegObjectives X f ∧
      (∀ k, 0 < ε k) ∧
      Optimization.IsBinaryVec d ∧
      BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε) ∧
      x ∈ multiEpsOptimalSpace X f ε \ approxMultiEpsOptimalSpace X f Pm ε ∧
      dotProduct d x < alg2Threshold X f Pm hPm ε d ∧
      multiOptimalThreshold X f ε d < alg2Threshold X f Pm hPm ε d := by
  let Pm : Finset (Fin 2 → ℝ) := {witnessPointA}
  have hPm : Pm.Nonempty := Finset.singleton_nonempty witnessPointA
  let ε : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let d : Fin 2 → ℝ := ![1, 0]
  have hεPos : ∀ k, 0 < ε k := by
    intro k
    fin_cases k <;> norm_num [ε]
  have hεNonneg : ∀ k, 0 ≤ ε k := fun k ↦ (hεPos k).le
  have hBdd : BddBelow (dotProduct d '' multiEpsOptimalSpace witnessFeasible id ε) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, ⟨hy, -, -, -⟩, rfl⟩
    rcases hy with rfl | rfl <;>
      simp [dotProduct, Fin.sum_univ_two, d, witnessPointA, witnessPointB]
  have hBMem : witnessPointB ∈ multiEpsOptimalSpace witnessFeasible id ε :=
    paretoSet_subset_multiEpsOptimalSpace isNonnegObjectives_witness hεNonneg
      witnessPointB_mem_paretoSet
  have hPointEq : pointEpsOptimalSpace witnessFeasible id ε witnessPointA = {witnessPointA} := by
    ext y
    simp only [mem_pointEpsOptimalSpace_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hle⟩
      rcases hy with rfl | rfl
      · rfl
      · exfalso
        have h1 := hle 1
        norm_num [ε, witnessPointA, witnessPointB] at h1
    · rintro rfl
      exact self_mem_pointEpsOptimalSpace (Set.mem_insert _ _) isNonnegObjectives_witness hεNonneg
  have hAlg2 : alg2Threshold witnessFeasible id Pm hPm ε d = 2 := by
    rw [alg2Threshold_singleton, pointOptimalThreshold_def, hPointEq, Set.image_singleton,
      csInf_singleton]
    simp [dotProduct, Fin.sum_univ_two, d, witnessPointA]
  have hDotB : dotProduct d witnessPointB = 1 := by
    simp [dotProduct, Fin.sum_univ_two, d, witnessPointB]
  refine ⟨witnessFeasible, id, Pm, hPm, ε, d, witnessPointB,
    isApproxParetoFront_singleton witnessPointA_mem_paretoSet,
    isNonnegObjectives_witness, hεPos, ?_, hBdd, ?_, ?_, ?_⟩
  · rw [Optimization.isBinaryVec_iff]
    intro i
    rw [Optimization.isBinary_iff]
    fin_cases i <;> simp [d]
  · refine ⟨hBMem, ?_⟩
    rw [approxMultiEpsOptimalSpace_singleton, hPointEq, Set.mem_singleton_iff]
    intro hBA
    have h0 : witnessPointB 0 = witnessPointA 0 := congr_fun hBA 0
    simp [witnessPointA, witnessPointB] at h0
  · linarith
  · have hMultiLe : multiOptimalThreshold witnessFeasible id ε d ≤ 1 := by
      have hle := multiOptimalThreshold_le_dotProduct hBdd hBMem
      linarith
    linarith

end SharpnessWitness

/-! ### 6. Multi-objective boolean necessary conditions and finite-sample bridge -/

section MultiNecessaryConditions

variable {α κ : Type*}

/-- Multi-objective necessity predicate: a boolean condition `φ : ↥X → Bool` on the feasible set
`X` is necessary for $\boldsymbol{\epsilon}$-optimality if `φ x = true` holds for every solution in
`multiEpsOptimalSpace X f ε`. -/
def IsMultiNecessary (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) (φ : ↥X → Bool) : Prop :=
  IsNecessaryOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) φ

theorem isMultiNecessary_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) (φ : ↥X → Bool) :
    IsMultiNecessary X f ε φ = IsNecessaryOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) φ := rfl

@[simp, grind =]
theorem isMultiNecessary_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {φ : ↥X → Bool} :
    IsMultiNecessary X f ε φ ↔ ∀ x : ↥X, x.1 ∈ multiEpsOptimalSpace X f ε → φ x = true := by
  rw [isMultiNecessary_def, isNecessaryOn_iff]; rfl

/-- Ambient-element characterization of `IsMultiNecessary`: `φ` is necessary for
$\boldsymbol{\epsilon}$-optimality if and only if `φ ⟨x, hx.1⟩ = true` for every
`x ∈ multiEpsOptimalSpace X f ε`. -/
theorem isMultiNecessary_iff_forall_mem {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ} {φ : ↥X → Bool} :
    IsMultiNecessary X f ε φ ↔
      ∀ (x : α) (hx : x ∈ multiEpsOptimalSpace X f ε),
        φ ⟨x, multiEpsOptimalSpace_subset X f ε hx⟩ = true := by
  rw [isMultiNecessary_iff]
  exact ⟨fun h x hx ↦ h ⟨x, multiEpsOptimalSpace_subset X f ε hx⟩ hx, fun h ⟨x, _⟩ hx ↦ h x hx⟩

/-- Truth-space inclusion characterization
$\mathcal{X}^{\boldsymbol{\epsilon}} \subseteq \mathcal{I}_\phi$ of multi-objective necessity. -/
theorem isMultiNecessary_iff_subset_truthSpace {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {φ : ↥X → Bool} :
    IsMultiNecessary X f ε φ ↔ Subtype.val ⁻¹' multiEpsOptimalSpace X f ε ⊆ truthSpace φ := by
  rw [isMultiNecessary_def, isNecessaryOn_iff_subset_truthSpace]

/-- Fiberwise characterization of `IsMultiNecessary`: a condition `φ` is necessary on
`multiEpsOptimalSpace X f ε` if and only if it is necessary on every Pareto fiber
`pointEpsOptimalSpace X f ε xHat` for `xHat ∈ Multiobjective.paretoSet X f`. -/
theorem isMultiNecessary_iff_forall_pareto_fiber {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {φ : ↥X → Bool} :
    IsMultiNecessary X f ε φ ↔
      ∀ xHat ∈ Multiobjective.paretoSet X f,
        IsNecessaryOn (Subtype.val ⁻¹' pointEpsOptimalSpace X f ε xHat) φ := by
  rw [isMultiNecessary_def, multiEpsOptimalSpace_eq_biUnion, Set.preimage_iUnion₂,
    isNecessaryOn_biUnion_iff]

/-- Set $\Phi^{\mathcal{X}^{\boldsymbol{\epsilon}}}$ of multi-objective necessary conditions in a
candidate family `Φ : Set (↥X → Bool)`. -/
def multiNecessaryConditions (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ)
    (Φ : Set (↥X → Bool)) : Set (↥X → Bool) :=
  necessaryConditionsOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) Φ

theorem multiNecessaryConditions_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ) (Φ : Set (↥X → Bool)) :
    multiNecessaryConditions X f ε Φ =
      necessaryConditionsOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) Φ := rfl

@[simp, grind =]
theorem mem_multiNecessaryConditions_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    φ ∈ multiNecessaryConditions X f ε Φ ↔ φ ∈ Φ ∧ IsMultiNecessary X f ε φ := by
  rw [multiNecessaryConditions_def, mem_necessaryConditionsOn_iff, isMultiNecessary_def]

/-- Anti-monotonicity of `multiNecessaryConditions` in the suboptimality vector `ε` under
`IsNonnegObjectives X f`. -/
theorem multiNecessaryConditions_antitone {X : Set α} {f : α → κ → ℝ} {ε₁ ε₂ : κ → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ε₁ ≤ ε₂) (Φ : Set (↥X → Bool)) :
    multiNecessaryConditions X f ε₂ Φ ⊆ multiNecessaryConditions X f ε₁ Φ := by
  rw [multiNecessaryConditions_def, multiNecessaryConditions_def]
  exact necessaryConditionsOn_antitone (Set.preimage_mono (multiEpsOptimalSpace_mono_eps hf hε)) Φ

/-- Every multi-objective necessary condition on `multiEpsOptimalSpace X f ε` is also necessary on
`approxMultiEpsOptimalSpace X f Pm ε` whenever `(↑Pm : Set α) ⊆ Multiobjective.paretoSet X f`. -/
theorem multiNecessaryConditions_subset_approx {X : Set α} {f : α → κ → ℝ} {Pm : Finset α}
    {ε : κ → ℝ} (hPm : (↑Pm : Set α) ⊆ Multiobjective.paretoSet X f) (Φ : Set (↥X → Bool)) :
    multiNecessaryConditions X f ε Φ ⊆
      necessaryConditionsOn (Subtype.val ⁻¹' approxMultiEpsOptimalSpace X f Pm ε) Φ := by
  rw [multiNecessaryConditions_def]
  exact necessaryConditionsOn_antitone
    (Set.preimage_mono (approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPm)) Φ

/-- Multi-objective non-implied necessity predicate: `φ` belongs to
`multiNecessaryConditions X f ε Φ` and no other condition in
`multiNecessaryConditions X f ε Φ \ {φ}` implies `φ`. -/
def IsMultiNonImpliedNecessary (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ)
    (Φ : Set (↥X → Bool)) (φ : ↥X → Bool) : Prop :=
  IsNonImpliedNecessaryOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) Φ φ

theorem isMultiNonImpliedNecessary_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ)
    (Φ : Set (↥X → Bool)) (φ : ↥X → Bool) :
    IsMultiNonImpliedNecessary X f ε Φ φ =
      IsNonImpliedNecessaryOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) Φ φ := rfl

@[simp, grind =]
theorem isMultiNonImpliedNecessary_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    IsMultiNonImpliedNecessary X f ε Φ φ ↔
      φ ∈ multiNecessaryConditions X f ε Φ ∧
        ∀ φ' ∈ multiNecessaryConditions X f ε Φ \ {φ}, implicationFn φ φ' = false := by
  rw [isMultiNonImpliedNecessary_def, isNonImpliedNecessaryOn_iff, multiNecessaryConditions_def]

/-- Truth-space characterization of `IsMultiNonImpliedNecessary`. -/
theorem isMultiNonImpliedNecessary_iff_truthSpace {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    IsMultiNonImpliedNecessary X f ε Φ φ ↔
      φ ∈ multiNecessaryConditions X f ε Φ ∧
        ∀ φ' ∈ multiNecessaryConditions X f ε Φ \ {φ}, ¬ truthSpace φ' ⊆ truthSpace φ := by
  rw [isMultiNonImpliedNecessary_def, isNonImpliedNecessaryOn_iff_truthSpace,
    multiNecessaryConditions_def]

/-- Set $\overline{\Phi}^{\mathcal{X}^{\boldsymbol{\epsilon}}}$ of multi-objective non-implied
necessary conditions in `Φ`. -/
def multiNonImpliedNecessaryConditions (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ)
    (Φ : Set (↥X → Bool)) : Set (↥X → Bool) :=
  nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) Φ

theorem multiNonImpliedNecessaryConditions_def (X : Set α) (f : α → κ → ℝ) (ε : κ → ℝ)
    (Φ : Set (↥X → Bool)) :
    multiNonImpliedNecessaryConditions X f ε Φ =
      nonImpliedNecessaryConditionsOn (Subtype.val ⁻¹' multiEpsOptimalSpace X f ε) Φ := rfl

@[simp, grind =]
theorem mem_multiNonImpliedNecessaryConditions_iff {X : Set α} {f : α → κ → ℝ} {ε : κ → ℝ}
    {Φ : Set (↥X → Bool)} {φ : ↥X → Bool} :
    φ ∈ multiNonImpliedNecessaryConditions X f ε Φ ↔ IsMultiNonImpliedNecessary X f ε Φ φ := by
  rw [multiNonImpliedNecessaryConditions_def, mem_nonImpliedNecessaryConditionsOn_iff,
    isMultiNonImpliedNecessary_def]

/-- Single-objective specialization (`[Unique κ]`): when `xStar ∈ X` minimizes `f · default` on
`X`, multi-objective non-implied necessary conditions coincide with single-objective non-implied
necessary conditions. -/
theorem multiNonImpliedNecessaryConditions_unique_eq [Unique κ] {X : Set α} {f : α → κ → ℝ}
    {ε : κ → ℝ} {xStar : α} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (fun x ↦ f x default) X xStar) (Φ : Set (↥X → Bool)) :
    multiNonImpliedNecessaryConditions X f ε Φ =
      singleNonImpliedNecessaryConditions X (fun x ↦ f x default) xStar (ε default) Φ := by
  rw [multiNonImpliedNecessaryConditions_def, singleNonImpliedNecessaryConditions_def,
    multiEpsOptimalSpace_unique_eq hxStar hmin]

end MultiNecessaryConditions

section MultiLinearSumBridge

variable {ι κ : Type*} [Fintype ι]

/-- Bridge identifying `multiOptimalThreshold` with `singleObjOptimalThreshold` applied to
`multiEpsOptimalSpace X f ε`. -/
theorem multiOptimalThreshold_eq_singleObjOptimalThreshold (X : Set (ι → ℝ))
    (f : (ι → ℝ) → κ → ℝ) (ε : κ → ℝ) (d : ι → ℝ) :
    multiOptimalThreshold X f ε d =
      singleObjOptimalThreshold (multiEpsOptimalSpace X f ε) d := by
  rw [multiOptimalThreshold_def, singleObjOptimalThreshold_def]

/-- Bridge identifying `approxOptimalThreshold` with `singleObjOptimalThreshold` applied to
`approxMultiEpsOptimalSpace X f Pm ε`. -/
theorem approxOptimalThreshold_eq_singleObjOptimalThreshold (X : Set (ι → ℝ))
    (f : (ι → ℝ) → κ → ℝ) (Pm : Finset (ι → ℝ)) (ε : κ → ℝ) (d : ι → ℝ) :
    approxOptimalThreshold X f Pm ε d =
      singleObjOptimalThreshold (approxMultiEpsOptimalSpace X f Pm ε) d := by
  rw [approxOptimalThreshold_def, singleObjOptimalThreshold_def]

/-- Bridge identifying `pointOptimalThreshold` with `singleObjOptimalThreshold` applied to
`pointEpsOptimalSpace X f ε xHat`. -/
theorem pointOptimalThreshold_eq_singleObjOptimalThreshold (X : Set (ι → ℝ))
    (f : (ι → ℝ) → κ → ℝ) (ε : κ → ℝ) (d xHat : ι → ℝ) :
    pointOptimalThreshold X f ε d xHat =
      singleObjOptimalThreshold (pointEpsOptimalSpace X f ε xHat) d := by
  rw [pointOptimalThreshold_def, singleObjOptimalThreshold_def]

/-- Exact multi-objective uniqueness theorem: when `multiEpsOptimalSpace X f ε` is nonempty and
`dotProduct d` is bounded below on it, `linearSumCond X d (multiOptimalThreshold X f ε d)` is the
unique non-implied necessary condition in `linearSumCondSet X d`. -/
theorem multiNonImpliedNecessaryConditions_linearSumCondSet_eq_singleton
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ} {d : ι → ℝ}
    (hne : (multiEpsOptimalSpace X f ε).Nonempty)
    (hbdd : BddBelow (dotProduct d '' multiEpsOptimalSpace X f ε)) :
    multiNonImpliedNecessaryConditions X f ε (linearSumCondSet X d) =
      {linearSumCond X d (multiOptimalThreshold X f ε d)} := by
  rw [multiNonImpliedNecessaryConditions_def, multiOptimalThreshold_eq_singleObjOptimalThreshold]
  exact nonImpliedNecessaryConditionsOn_linearSumCondSet_eq_singleton
    (multiEpsOptimalSpace_subset X f ε) hne hbdd

/-- Attainment form of multi-objective non-implied necessary condition uniqueness when
`dotProduct d` attains its minimum over `multiEpsOptimalSpace X f ε` at `xMin`. -/
theorem multiNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ} {d xMin : ι → ℝ}
    (hxMin : xMin ∈ multiEpsOptimalSpace X f ε)
    (hmin : IsMinOn (dotProduct d) (multiEpsOptimalSpace X f ε) xMin) :
    multiOptimalThreshold X f ε d = dotProduct d xMin ∧
      multiNonImpliedNecessaryConditions X f ε (linearSumCondSet X d) =
        {linearSumCond X d (multiOptimalThreshold X f ε d)} := by
  have heq : multiOptimalThreshold X f ε d = dotProduct d xMin := by
    rw [multiOptimalThreshold_eq_singleObjOptimalThreshold]
    exact singleObjOptimalThreshold_eq_of_isMinOn hxMin hmin
  refine ⟨heq, ?_⟩
  rw [multiNonImpliedNecessaryConditions_def, heq]
  exact nonImpliedNecessaryConditionsOn_linearSumCondSet_of_isMinOn
    (multiEpsOptimalSpace_subset X f ε) hxMin hmin

/-- Finite-sample uniqueness theorem for the multi-objective threshold algorithm: when `Pm` is a
nonempty feasible subset, `IsNonnegObjectives X f` and `∀ k, 0 ≤ ε k` hold, and `dotProduct d` is
bounded below on `approxMultiEpsOptimalSpace X f Pm ε`, the condition
`linearSumCond X d (alg2Threshold X f Pm hPm ε d)` is the unique non-implied necessary condition
in `linearSumCondSet X d` on `approxMultiEpsOptimalSpace X f Pm ε`. -/
theorem nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_eq_singleton
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty)
    {ε : κ → ℝ} {d : ι → ℝ} (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k)
    (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hbdd : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε)) :
    nonImpliedNecessaryConditionsOn
        (Subtype.val ⁻¹' approxMultiEpsOptimalSpace X f Pm ε) (linearSumCondSet X d) =
      {linearSumCond X d (alg2Threshold X f Pm hPm ε d)} := by
  rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX hbdd,
    approxOptimalThreshold_eq_singleObjOptimalThreshold]
  exact nonImpliedNecessaryConditionsOn_linearSumCondSet_eq_singleton
    (approxMultiEpsOptimalSpace_subset X f Pm ε)
    (approxMultiEpsOptimalSpace_nonempty hPm hPmX hf hε) hbdd

/-- Attainment form of finite-sample uniqueness on `approxMultiEpsOptimalSpace X f Pm ε` when
`dotProduct d` attains its minimum at `xMin`. -/
theorem nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_of_isMinOn
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty)
    {ε : κ → ℝ} {d xMin : ι → ℝ} (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k)
    (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hxMin : xMin ∈ approxMultiEpsOptimalSpace X f Pm ε)
    (hmin : IsMinOn (dotProduct d) (approxMultiEpsOptimalSpace X f Pm ε) xMin) :
    alg2Threshold X f Pm hPm ε d = dotProduct d xMin ∧
      nonImpliedNecessaryConditionsOn
          (Subtype.val ⁻¹' approxMultiEpsOptimalSpace X f Pm ε) (linearSumCondSet X d) =
        {linearSumCond X d (alg2Threshold X f Pm hPm ε d)} := by
  have hbdd : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε) := by
    refine ⟨dotProduct d xMin, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  have heq : alg2Threshold X f Pm hPm ε d = dotProduct d xMin := by
    rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX hbdd,
      approxOptimalThreshold_eq_singleObjOptimalThreshold]
    exact singleObjOptimalThreshold_eq_of_isMinOn hxMin hmin
  exact ⟨heq, nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_eq_singleton
    hPm hf hε hPmX hbdd⟩

/-- Boolean-condition sharpness theorem: there exist a bi-objective instance `(X, f)` on
`Fin 2 → ℝ`, a `1`-point approximate Pareto front `Pm` (`hPm : Pm.Nonempty`), a strictly positive
suboptimality vector `ε`, and a binary vector `d` (`Optimization.IsBinaryVec d`) such that
`linearSumCond X d (alg2Threshold X f Pm hPm ε d)` is the unique non-implied necessary condition
on `approxMultiEpsOptimalSpace X f Pm ε` within `linearSumCondSet X d`, yet fails to be necessary
on the full `multiEpsOptimalSpace X f ε` (`¬ IsMultiNecessary X f ε (...)`). -/
theorem exists_alg2_nonImpliedOn_approx_not_isMultiNecessary :
    ∃ (X : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (Pm : Finset (Fin 2 → ℝ))
      (hPm : Pm.Nonempty) (ε : Fin 2 → ℝ) (d : Fin 2 → ℝ),
      IsApproxParetoFront X f 1 Pm ∧
      IsNonnegObjectives X f ∧
      (∀ k, 0 < ε k) ∧
      Optimization.IsBinaryVec d ∧
      nonImpliedNecessaryConditionsOn
        (Subtype.val ⁻¹' approxMultiEpsOptimalSpace X f Pm ε) (linearSumCondSet X d) =
          {linearSumCond X d (alg2Threshold X f Pm hPm ε d)} ∧
      ¬ IsMultiNecessary X f ε (linearSumCond X d (alg2Threshold X f Pm hPm ε d)) := by
  obtain ⟨X, f, Pm, hPm, ε, d, x, hApprox, hf, hεPos, hdBin, hBdd, hxDiff, hlt, _⟩ :=
    exists_mem_multiEpsOptimalSpace_sdiff_lt_alg2Threshold
  have hεNonneg : ∀ k, 0 ≤ ε k := fun k ↦ (hεPos k).le
  have hPmX : (↑Pm : Set (Fin 2 → ℝ)) ⊆ X := hApprox.coe_subset_feasible
  have hSub : approxMultiEpsOptimalSpace X f Pm ε ⊆ multiEpsOptimalSpace X f ε :=
    hApprox.approxMultiEpsOptimalSpace_subset ε
  have hBddApprox : BddBelow (dotProduct d '' approxMultiEpsOptimalSpace X f Pm ε) :=
    hBdd.mono (Set.image_mono hSub)
  refine ⟨X, f, Pm, hPm, ε, d, hApprox, hf, hεPos, hdBin,
    nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_eq_singleton
      hPm hf hεNonneg hPmX hBddApprox, ?_⟩
  intro hNec
  have hxTrue : linearSumCond X d (alg2Threshold X f Pm hPm ε d)
      ⟨x, multiEpsOptimalSpace_subset X f ε hxDiff.1⟩ = true :=
    (isMultiNecessary_iff_forall_mem.mp hNec) x hxDiff.1
  have hge : alg2Threshold X f Pm hPm ε d ≤ dotProduct d x :=
    linearSumCond_eq_true_iff.mp hxTrue
  linarith

end MultiLinearSumBridge

end Papers.arxiv_2302_12654
