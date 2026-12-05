module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Soboleva, Alice Hoover, Melinda
   Koelling, "Meeting Energy Needs by Balancing Cost and Sustainability through Linear
   Programming", arXiv:2311.15820v1, https://arxiv.org/abs/2311.15820. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15820.BaselineModels
public import Papers.arxiv_2311_15820.TimeOfDayModels
public import Papers.arxiv_2311_15820.NuclearGeothermalModels
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Objective Sensitivity, Polyhedral Extreme Points, Emissions Minimization, and Model Synthesis

This module formalizes under standard Lean axioms the polyhedral extreme-point theory,
operation-and-maintenance objective-function sensitivity, lifecycle emissions minimization, and
cross-model cost, overproduction, and emissions comparisons of Soboleva, Hoover, and Koelling
(`arXiv:2311.15820v1`):

1. **Polyhedral and extreme-point foundations for inequality-form linear programs**: exact
   equivalence between `{x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x}` and
   `TauCeti.polyhedron (ineqPolyFunctionals A) (ineqPolyBounds b)`, convexity, closedness, and
   `TauCeti.IsConvexPolyhedron` structure, Krein–Milman extreme-point attainment of linear
   objectives on nonempty compact sets (`exists_mem_extremePoints_forall_le_of_isCompact`), and
   specialization to bounded inequality-form linear programs
   (`exists_mem_extremePoints_isIneqPrimalOptimal_of_bddAbove`).
2. **Exact extreme points and operation-and-maintenance objective sensitivity**: compactness and
   convex-polyhedron structure of the shared-land wind–solar feasible region, complete five-vertex
   characterization
   `Set.extremePoints ℝ {x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x} =
   {model6Opt, model6VertDayZero, model6VertSpaceZero, model6VertBudSpace, model6VertEvBud}`,
   feasibility and objective comparisons for `appendixAPointA`–`appendixAPointD`, and uniqueness of
   `model6Opt` under the operation-and-maintenance objective `modelAOmCost = (10.35, 19.51)` both
   with and without the `$2 × 10^9` capital budget row (`modelAUnbudgetedMatrix`).
3. **Lifecycle emissions minimization**: five-row emissions-minimization linear program
   `(modelBMatrix, modelBRhs)` minimizing `windSolarEmissionsRate = (4970, 45000)` subject to
   diurnal demand, `$2 × 10^9` total LCOE cost cap, and shared land space, proving uniqueness of
   the pure-wind optimum `modelBOpt = model6VertDayZero = (5276800000 / 151, 0)` with zero solar
   generation, alongside emissions minimization across the rooftop-capped, geothermal, and
   reduced-space nuclear feasible regions (where land scarcity uniquely forces `model7ReducedOpt`).
4. **Cross-model synthesis**: unification `windSolarCost = timeOfDayCost`, embedding of `model6Opt`
   as `model7RelaxedOpt`, strict levelized-cost hierarchy
   `windSolarCost ⬝ᵥ model4Opt < model8Cost ⬝ᵥ model8Opt < windSolarCost ⬝ᵥ model6Opt <
   model7Cost ⬝ᵥ model7PrintedOpt < windSolarCost ⬝ᵥ model5Opt`, nuclear vs geothermal
   overproduction mitigation, and the strict lifecycle-emissions hierarchy across `model4Opt`,
   `model5Opt`, `model6Opt`, and `model8Opt`.

## Main declarations

- **Polyhedral and extreme-point foundations**: `ineqPolyFunctionals`, `ineqPolyBounds`,
  `ineqFeasible_eq_tauCeti_polyhedron`, `convex_ineqFeasible`, `isConvexPolyhedron_ineqFeasible`,
  `isClosed_ineqFeasible`, `exists_mem_extremePoints_forall_le_of_isCompact`,
  `isCompact_ineqFeasible_of_forall_le`,
  `exists_mem_extremePoints_isIneqPrimalOptimal_of_bddAbove`.
- **Shared-land feasible pentagon and candidate points**: `isCompact_model6Feasible`,
  `isConvexPolyhedron_model6Feasible`, `model6VertDayZero`, `model6VertSpaceZero`,
  `model6VertBudSpace`, `model6VertEvBud`, `extremePoints_model6Feasible_eq`,
  `appendixAPointA`, `appendixAPointB`, `appendixAPointC`, `appendixAPointD`,
  `not_isIneqPrimalFeasible_appendixAPointA`, `not_isIneqPrimalFeasible_appendixAPointC`,
  `isIneqPrimalFeasible_appendixAPointB`, `isIneqPrimalFeasible_appendixAPointD`.
- **Operation-and-maintenance objective sensitivity**: `modelAOmCost`, `modelAOmDualOpt`,
  `isIneqDualOptimal_modelAOmDualOpt`, `isIneqPrimalOptimal_modelAOm_iff`, `sInf_modelAOm_eq`,
  `modelAUnbudgetedMatrix`, `modelAUnbudgetedRhs`,
  `isIneqPrimalOptimal_modelAUnbudgeted_om_iff`,
  `isIneqPrimalOptimal_modelAUnbudgeted_lcoe_iff`,
  `isIneqPrimalFeasible_unbudgeted_appendixAPointA`,
  `not_isIneqPrimalFeasible_unbudgeted_appendixAPointC`.
- **Emissions-minimization linear programs**: `modelBMatrix`, `modelBRhs`, `modelBOpt`,
  `modelBDualOpt`, `modelBOpt_solar_eq_zero`, `isIneqDualOptimal_modelBDualOpt`,
  `isIneqPrimalOptimal_modelB_iff`, `sInf_modelB_eq`,
  `isIneqPrimalOptimal_model5_emissions_iff`, `isIneqPrimalOptimal_model8_emissions_iff`,
  `isIneqPrimalOptimal_model7Reduced_emissions_iff`.
- **Cross-model synthesis**: `windSolarCost_eq_timeOfDayCost`, `model7RelaxedOpt_eq_snoc_model6Opt`,
  `diurnal_clean_models_cost_hierarchy`, `annual_wind_lt_diurnal_geothermal_cost`,
  `nuclear_overproduction_and_emissions_comparison`,
  `geothermal_overproduction_and_emissions_tradeoff`.

## Source correspondence

Source paper: Daria Soboleva, Alice Hoover, and Melinda Koelling, *"Meeting Energy Needs by
Balancing Cost and Sustainability through Linear Programming"*, `arXiv:2311.15820v1`
(`main.tex`, lines 873–1112):
- Discussion synthesis (`main.tex`, lines 873–931): `windSolarCost_eq_timeOfDayCost`,
  `model7RelaxedOpt_eq_snoc_model6Opt`, `diurnal_clean_models_cost_hierarchy`,
  `annual_wind_lt_diurnal_geothermal_cost`, `nuclear_overproduction_and_emissions_comparison`,
  and `geothermal_overproduction_and_emissions_tradeoff`.
- `\label{change_objective_function_section}`, `\label{new_objective_function}`: `modelAOmCost`,
  `modelAOmDualOpt`, `isIneqPrimalOptimal_modelAOm_iff`, `isIneqDualOptimal_modelAOmDualOpt`,
  `sInf_modelAOm_eq`, `modelAUnbudgetedMatrix`, `modelAUnbudgetedRhs`,
  `isIneqPrimalOptimal_modelAUnbudgeted_om_iff`, and
  `isIneqPrimalOptimal_modelAUnbudgeted_lcoe_iff`.
- `\label{fig:constraints_colors}`,
  `\label{tab:results_old_objective_function}`: `ineqFeasible_eq_tauCeti_polyhedron`,
  `exists_mem_extremePoints_forall_le_of_isCompact`,
  `exists_mem_extremePoints_isIneqPrimalOptimal_of_bddAbove`, `isCompact_model6Feasible`,
  `extremePoints_model6Feasible_eq`, `appendixAPointA`, `appendixAPointB`, `appendixAPointC`,
  `appendixAPointD`, `not_isIneqPrimalFeasible_appendixAPointA`,
  `not_isIneqPrimalFeasible_appendixAPointC`, `isIneqPrimalFeasible_appendixAPointB`,
  `isIneqPrimalFeasible_appendixAPointD`, and `appendixAPointB_cost_lt_A_and_D`.
- `\label{minimizing_emission_constraint}` (qualitative recycling subsection label on line 1039)
  and `\label{minimizing_emissions_constraint}`,
  `\label{budget_cost}`: `modelBMatrix`, `modelBRhs`, `modelBOpt`, `modelBDualOpt`,
  `modelBOpt_solar_eq_zero`, `isIneqPrimalOptimal_modelB_iff`, `isIneqDualOptimal_modelBDualOpt`,
  `sInf_modelB_eq`, `isIneqPrimalOptimal_model5_emissions_iff`,
  `isIneqPrimalOptimal_model8_emissions_iff`, and
  `isIneqPrimalOptimal_model7Reduced_emissions_iff`.

## Formalization Notes

In `\label{change_objective_function_section}` (`arXiv:2311.15820v1`, lines 973 and 989–1025),
`\label{linear_model_3_1}` retains all six constraints of Section 6 including the capital budget
inequality `\label{budget_6}` (`27.45 x₁ + 39.12 x₂ ≤ 2 × 10^9`), and lists four candidate corner
points `A = (21812415, 77102051)`, `B = (24862479, 3900512)`, `C = (45223754, 74516399)`, and
`D = (47475469, 0)` from `\label{fig:constraints_colors}`. Points `A` and `C` exceed the
`$2 × 10^9` capital budget bound (`not_isIneqPrimalFeasible_appendixAPointA`,
`not_isIneqPrimalFeasible_appendixAPointC`), having been read from an unbudgeted
`3.578 × 10^{12}` g CO₂ emissions plot (`isIneqPrimalFeasible_unbudgeted_appendixAPointA`, while
`C` also exceeds shared land space in `not_isIneqPrimalFeasible_unbudgeted_appendixAPointC`).
The actual feasible region `{x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x}`
is a compact convex pentagon (`isCompact_model6Feasible`, `extremePoints_model6Feasible_eq`), and
its optimal vertex `model6Opt` uniquely minimizes both `timeOfDayCost` and the O&M-only objective
`modelAOmCost`, both with `\label{budget_6}` (`isIneqPrimalOptimal_modelAOm_iff`) and when
`\label{budget_6}` is omitted (`isIneqPrimalOptimal_modelAUnbudgeted_om_iff`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_15820

/-! ### Part 1: Polyhedral & Extreme-Point Foundations for Inequality-Form Linear Programs -/

/-- Family of linear functionals `Fin m ⊕ Fin n → Module.Dual ℝ (Fin n → ℝ)` cutting out the
inequality-form primal feasible set `{x | A *ᵥ x ≥ b ∧ x ≥ 0}`: `Sum.inl i` evaluates row `i` of
`A *ᵥ x`, and `Sum.inr j` projects onto coordinate `x j`. -/
def ineqPolyFunctionals {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fin m ⊕ Fin n → Module.Dual ℝ (Fin n → ℝ)
  | .inl i =>
    { toFun := fun x ↦ (A *ᵥ x) i
      map_add' := fun x y ↦ by rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r x ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
  | .inr j => LinearMap.proj j

lemma ineqPolyFunctionals_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ineqPolyFunctionals A = fun k ↦ match k with
      | .inl i =>
        { toFun := fun x ↦ (A *ᵥ x) i
          map_add' := fun x y ↦ by rw [Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun r x ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
      | .inr j => LinearMap.proj j := rfl

@[simp, grind =]
lemma ineqPolyFunctionals_inl_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : Fin n → ℝ) : ineqPolyFunctionals A (.inl i) x = (A *ᵥ x) i := rfl

@[simp, grind =]
lemma ineqPolyFunctionals_inr_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    (x : Fin n → ℝ) : ineqPolyFunctionals A (.inr j) x = x j := rfl

/-- Lower-bound vector `Fin m ⊕ Fin n → ℝ` pairing right-hand side `b` on `Fin m` with `0` on
`Fin n` for `TauCeti.polyhedron`. -/
def ineqPolyBounds {m n : ℕ} (b : Fin m → ℝ) : Fin m ⊕ Fin n → ℝ := Sum.elim b 0
lemma ineqPolyBounds_def {m n : ℕ} (b : Fin m → ℝ) : ineqPolyBounds (n := n) b = Sum.elim b 0 :=
  rfl
@[simp, grind =]
lemma ineqPolyBounds_inl {m n : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    ineqPolyBounds (n := n) b (.inl i) = b i := rfl
@[simp, grind =]
lemma ineqPolyBounds_inr {m n : ℕ} (b : Fin m → ℝ) (j : Fin n) :
    ineqPolyBounds (n := n) b (.inr j) = 0 := rfl

/-- The primal feasible region of any inequality-form linear program `{x | A *ᵥ x ≥ b ∧ x ≥ 0}`
coincides with `TauCeti.polyhedron (ineqPolyFunctionals A) (ineqPolyBounds b)`. -/
theorem ineqFeasible_eq_tauCeti_polyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x} =
      TauCeti.polyhedron (ineqPolyFunctionals A) (ineqPolyBounds b) := by
  ext x
  simp [LinearProgramming.isIneqPrimalFeasible_iff, TauCeti.mem_polyhedron, Sum.forall]

/-- The primal feasible set of any inequality-form linear program over `ℝ` is convex. -/
theorem convex_ineqFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x} := by
  rw [ineqFeasible_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

private def ineqContLinear {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fin m ⊕ Fin n → ((Fin n → ℝ) →L[ℝ] ℝ)
  | .inl i => ∑ j : Fin n, A i j • ContinuousLinearMap.proj (R := ℝ) j
  | .inr j => ContinuousLinearMap.proj (R := ℝ) j

private lemma ineqContLinear_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin m ⊕ Fin n)
    (x : Fin n → ℝ) :
    ineqContLinear A k x = ineqPolyFunctionals A k x := by
  cases k with
  | inl i => simp [ineqContLinear, Matrix.mulVec, dotProduct]
  | inr j => rfl

/-- The primal feasible set of any inequality-form linear program over `ℝ` is a convex polyhedron
in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_ineqFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x} := by
  let g : Fin m ⊕ Fin n → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun k ↦
    ContinuousAffineMap.const ℝ (Fin n → ℝ) (ineqPolyBounds b k) -
      (ineqContLinear A k).toContinuousAffineMap
  have hEq : {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x} =
      {x : Fin n → ℝ | ∀ k, g k x ≤ 0} := by
    rw [ineqFeasible_eq_tauCeti_polyhedron]
    ext x
    simp [TauCeti.mem_polyhedron, g, ineqContLinear_apply]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The primal feasible set of any inequality-form linear program over `ℝ` is topologically
closed. -/
theorem isClosed_ineqFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x} :=
  (isConvexPolyhedron_ineqFeasible A b).isClosed

/-- **Extreme-Point Attainment Theorem for Compact Sets**: for any nonempty compact subset
`P ⊆ Fin n → ℝ` and any linear cost vector `c : Fin n → ℝ`, the linear objective `x ↦ c ⬝ᵥ x`
attains its minimum over `P` at an extreme point `v ∈ Set.extremePoints ℝ P`. -/
theorem exists_mem_extremePoints_forall_le_of_isCompact {n : ℕ} {P : Set (Fin n → ℝ)}
    (hPcomp : IsCompact P) (hPne : P.Nonempty) (c : Fin n → ℝ) :
    ∃ v ∈ Set.extremePoints ℝ P, ∀ x ∈ P, c ⬝ᵥ v ≤ c ⬝ᵥ x := by
  let l : (Fin n → ℝ) →L[ℝ] ℝ := -(∑ j : Fin n, c j • ContinuousLinearMap.proj (R := ℝ) j)
  have hl : ∀ x : Fin n → ℝ, l x = -(c ⬝ᵥ x) := fun x ↦ by simp [l, dotProduct]
  let F : Set (Fin n → ℝ) := {y ∈ P | ∀ z ∈ P, l z ≤ l y}
  have hExp : IsExposed ℝ P F := fun _ ↦ ⟨l, rfl⟩
  obtain ⟨z, hzP, hzMax⟩ := hPcomp.exists_isMaxOn hPne l.continuous.continuousOn
  obtain ⟨v, hv⟩ := (hExp.isCompact hPcomp).extremePoints_nonempty ⟨z, hzP, hzMax⟩
  refine ⟨v, hExp.isExtreme.extremePoints_subset_extremePoints hv, fun x hxP ↦ ?_⟩
  have hle : l x ≤ l v := hv.1.2 x hxP
  rw [hl x, hl v, neg_le_neg_iff] at hle
  exact hle

/-- Coordinatewise boundedness above implies compactness of the inequality-form primal feasible
region `{x | LinearProgramming.IsIneqPrimalFeasible A b x}`. -/
theorem isCompact_ineqFeasible_of_forall_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {u : Fin n → ℝ}
    (hu : ∀ x, LinearProgramming.IsIneqPrimalFeasible A b x → x ≤ u) :
    IsCompact {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x} :=
  isCompact_Icc.of_isClosed_subset (isClosed_ineqFeasible A b) fun x hx ↦
    ⟨(LinearProgramming.isIneqPrimalFeasible_iff.mp hx).2, hu x hx⟩

/-- **Extreme-Point Attainment for Bounded Inequality-Form Linear Programs**: whenever the feasible
region `{x | LinearProgramming.IsIneqPrimalFeasible A b x}` is nonempty and coordinatewise bounded
above, every linear objective `c : Fin n → ℝ` admits a primal optimal extreme point `v`. -/
theorem exists_mem_extremePoints_isIneqPrimalOptimal_of_bddAbove {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : {x : Fin n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x}.Nonempty)
    (hbdd : ∃ u : Fin n → ℝ, ∀ x, LinearProgramming.IsIneqPrimalFeasible A b x → x ≤ u)
    (c : Fin n → ℝ) :
    ∃ v ∈ Set.extremePoints ℝ {x | LinearProgramming.IsIneqPrimalFeasible A b x},
      LinearProgramming.IsIneqPrimalOptimal A b c v := by
  obtain ⟨u, hu⟩ := hbdd
  obtain ⟨v, hvExt, hvMin⟩ :=
    exists_mem_extremePoints_forall_le_of_isCompact (isCompact_ineqFeasible_of_forall_le hu) hne c
  exact ⟨v, hvExt, LinearProgramming.isIneqPrimalOptimal_iff.mpr
    ⟨extremePoints_subset hvExt, fun x' hx' ↦ hvMin x' hx'⟩⟩

/-! ### Private Finite-Dimension Duality and Kernel Helpers -/

private lemma forall_fin2 {P : Fin 2 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma forall_fin5 {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma eq_fin2_of_coords {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext j; fin_cases j <;> assumption
private lemma eq_zero_fin2 {w : Fin 2 → ℝ} (h0 : w 0 = 0) (h1 : w 1 = 0) : w = 0 := by
  ext j; fin_cases j <;> assumption
private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]
private lemma dotProduct_fin3 (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by simp [dotProduct, Fin.sum_univ_three]
private lemma dotProduct_fin5 (u v : Fin 5 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
  simp [dotProduct, Fin.sum_univ_five]
private lemma dotProduct_fin6 (u v : Fin 6 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 := by
  simp [dotProduct, Fin.sum_univ_six]

private lemma primalDual_cert {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x₀ : n → ℝ} {y₀ : m → ℝ}
    (hx₀ : LinearProgramming.IsIneqPrimalFeasible A b x₀)
    (hy₀ : LinearProgramming.IsIneqDualFeasible A c y₀) (hgap : c ⬝ᵥ x₀ = b ⬝ᵥ y₀)
    (huniq : ∀ x : n → ℝ, (∀ j, (c j - (Aᵀ *ᵥ y₀) j) * x j = 0) →
      (∀ i, ((A *ᵥ x) i - b i) * y₀ i = 0) → x = x₀) :
    LinearProgramming.IsIneqDualOptimal A b c y₀ ∧
      (∀ x, LinearProgramming.IsIneqPrimalOptimal A b c x ↔ x = x₀) := by
  have hx₀_opt : LinearProgramming.IsIneqPrimalOptimal A b c x₀ :=
    LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq.mpr ⟨hx₀, y₀, hy₀, hgap⟩
  refine ⟨LinearProgramming.isIneqDualOptimal_iff.mpr
      ⟨hy₀, fun _ hy' ↦ (LinearProgramming.ineq_weak_duality hx₀ hy').trans_eq hgap⟩,
    fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ h ▸ hx₀_opt⟩⟩
  have hcx : c ⬝ᵥ x = b ⬝ᵥ y₀ :=
    (le_antisymm (hx.le_dotProduct hx₀) (hx₀_opt.le_dotProduct hx.isIneqPrimalFeasible)).trans hgap
  obtain ⟨hcs1, hcs2⟩ :=
    (LinearProgramming.ineq_complementary_slackness_iff hx.isIneqPrimalFeasible hy₀).mp hcx
  exact huniq x (fun j ↦ by simpa only [LinearProgramming.dualSlack_apply] using hcs1 j) hcs2

private lemma sInf_eq_of_primalOptimal {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x₀ : n → ℝ} {v : ℝ}
    (hx₀ : LinearProgramming.IsIneqPrimalOptimal A b c x₀) (hv : c ⬝ᵥ x₀ = v) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x}) = v := by
  rw [← hx₀.dotProduct_eq_sInf, hv]

private lemma active5_pairs {α : Type*} {P : α → Prop} {a₁ a₂ a₃ a₄ a₅ : α}
    (hcov : ∀ k, P k → k = a₁ ∨ k = a₂ ∨ k = a₃ ∨ k = a₄ ∨ k = a₅)
    (hn1 : ¬ ∀ k, P k → k = a₁) (hn2 : ¬ ∀ k, P k → k = a₂)
    (hn3 : ¬ ∀ k, P k → k = a₃) (hn4 : ¬ ∀ k, P k → k = a₄)
    (hn5 : ¬ ∀ k, P k → k = a₅) :
    (P a₁ ∧ P a₂) ∨ (P a₁ ∧ P a₃) ∨ (P a₁ ∧ P a₄) ∨ (P a₁ ∧ P a₅) ∨
      (P a₂ ∧ P a₃) ∨ (P a₂ ∧ P a₄) ∨ (P a₂ ∧ P a₅) ∨
      (P a₃ ∧ P a₄) ∨ (P a₃ ∧ P a₅) ∨ (P a₄ ∧ P a₅) := by
  by_contra hno
  push Not at hno
  by_cases p1 : P a₁
  · exact hn1 fun k hk ↦ by rcases hcov k hk with rfl | rfl | rfl | rfl | rfl <;> grind
  · by_cases p2 : P a₂
    · exact hn2 fun k hk ↦ by rcases hcov k hk with rfl | rfl | rfl | rfl | rfl <;> grind
    · by_cases p3 : P a₃
      · exact hn3 fun k hk ↦ by rcases hcov k hk with rfl | rfl | rfl | rfl | rfl <;> grind
      · by_cases p4 : P a₄
        · exact hn4 fun k hk ↦ by rcases hcov k hk with rfl | rfl | rfl | rfl | rfl <;> grind
        · exact hn5 fun k hk ↦ by rcases hcov k hk with rfl | rfl | rfl | rfl | rfl <;> grind

/-! ### Part 2: Exact Extreme Points of the Shared-Space Feasible Polygon & O&M Sensitivity -/

/-- The shared-land wind–solar feasible region is a convex polyhedron. -/
theorem isConvexPolyhedron_model6Feasible :
    TauCeti.IsConvexPolyhedron
      {x : Fin 2 → ℝ | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x} :=
  isConvexPolyhedron_ineqFeasible model6Matrix model6Rhs

/-- The shared-land wind–solar feasible region is nonempty and compact. -/
theorem isCompact_model6Feasible :
    {x : Fin 2 → ℝ | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x}.Nonempty ∧
      IsCompact
        {x : Fin 2 → ℝ | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x} := by
  refine ⟨⟨model6Opt, isIneqPrimalFeasible_model6Opt⟩,
    isCompact_ineqFeasible_of_forall_le (u := ![100000000, 100000000]) fun x hx ↦ ?_⟩
  rw [isIneqPrimalFeasible_model6_iff] at hx
  intro j; fin_cases j <;> simp <;> linarith

/-- Pure-wind daytime-demand vertex `(5276800000 / 151, 0)` of the shared-land wind–solar feasible
pentagon, where daytime demand (`0.3775 x₀ + 0.9797 x₁ = 13,192,000`) and `x₁ = 0` are active. -/
noncomputable def model6VertDayZero : Fin 2 → ℝ | 0 => 5276800000 / 151 | 1 => 0
lemma model6VertDayZero_def :
    model6VertDayZero = fun j : Fin 2 ↦
      match j with | 0 => (5276800000 / 151 : ℝ) | 1 => 0 := rfl
@[simp, grind =] lemma model6VertDayZero_zero : model6VertDayZero 0 = 5276800000 / 151 := rfl
@[simp, grind =] lemma model6VertDayZero_one : model6VertDayZero 1 = 0 := rfl

/-- Pure-wind land-capacity vertex `(255189022855 / 5328, 0)` of the shared-land wind–solar feasible
pentagon, where shared ground space and `x₁ = 0` are active. -/
noncomputable def model6VertSpaceZero : Fin 2 → ℝ | 0 => 255189022855 / 5328 | 1 => 0
lemma model6VertSpaceZero_def :
    model6VertSpaceZero = fun j : Fin 2 ↦
      match j with | 0 => (255189022855 / 5328 : ℝ) | 1 => 0 := rfl
@[simp, grind =] lemma model6VertSpaceZero_zero : model6VertSpaceZero 0 = 255189022855 / 5328 := rfl
@[simp, grind =] lemma model6VertSpaceZero_one : model6VertSpaceZero 1 = 0 := rfl

/-- Upper-right vertex `(51212868219920 / 1163637, 2617248259950 / 129293)` of the shared-land
wind–solar feasible pentagon, where capital budget and shared ground space are simultaneously
active. -/
noncomputable def model6VertBudSpace : Fin 2 → ℝ
  | 0 => 51212868219920 / 1163637 | 1 => 2617248259950 / 129293
lemma model6VertBudSpace_def :
    model6VertBudSpace = fun j : Fin 2 ↦ match j with
      | 0 => (51212868219920 / 1163637 : ℝ) | 1 => 2617248259950 / 129293 := rfl
@[simp, grind =]
lemma model6VertBudSpace_zero : model6VertBudSpace 0 = 51212868219920 / 1163637 := rfl
@[simp, grind =]
lemma model6VertBudSpace_one : model6VertBudSpace 1 = 2617248259950 / 129293 := rfl

/-- Upper-left vertex `(53738680000000 / 2333343, 81583825000000 / 2333343)` of the shared-land
wind–solar feasible pentagon, where evening demand and capital budget are simultaneously active. -/
noncomputable def model6VertEvBud : Fin 2 → ℝ
  | 0 => 53738680000000 / 2333343 | 1 => 81583825000000 / 2333343
lemma model6VertEvBud_def :
    model6VertEvBud = fun j : Fin 2 ↦ match j with
      | 0 => (53738680000000 / 2333343 : ℝ) | 1 => 81583825000000 / 2333343 := rfl
@[simp, grind =]
lemma model6VertEvBud_zero : model6VertEvBud 0 = 53738680000000 / 2333343 := rfl
@[simp, grind =]
lemma model6VertEvBud_one : model6VertEvBud 1 = 81583825000000 / 2333343 := rfl

/-- All five vertices of the shared-land wind–solar pentagon are primal feasible. -/
theorem isIneqPrimalFeasible_model6Vertices :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs model6Opt ∧
      LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs model6VertDayZero ∧
      LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs model6VertSpaceZero ∧
      LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs model6VertBudSpace ∧
      LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs model6VertEvBud := by
  refine ⟨isIneqPrimalFeasible_model6Opt, ?_, ?_, ?_, ?_⟩ <;>
    (rw [isIneqPrimalFeasible_model6_iff]; norm_num)

private lemma model6_strict_slacks {x : Fin 2 → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x) :
    0 < x 0 ∧
      model6Rhs 0 < (model6Matrix *ᵥ x) 0 ∧
      model6Rhs 3 < (model6Matrix *ᵥ x) 3 := by
  rw [isIneqPrimalFeasible_model6_iff] at hx
  simp only [model6Rhs_zero, model6Rhs_three, model6Matrix_mulVec_zero, model6Matrix_mulVec_three]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma mem_extremePoints_model6_of_two_active {x : Fin 2 → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x)
    (k₁ k₂ : Fin 6 ⊕ Fin 2)
    (hk₁ : ineqPolyFunctionals model6Matrix k₁ x = ineqPolyBounds model6Rhs k₁)
    (hk₂ : ineqPolyFunctionals model6Matrix k₂ x = ineqPolyBounds model6Rhs k₂)
    (hker : ∀ w : Fin 2 → ℝ,
      ineqPolyFunctionals model6Matrix k₁ w = 0 →
      ineqPolyFunctionals model6Matrix k₂ w = 0 → w = 0) :
    x ∈ Set.extremePoints ℝ
      {z | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs z} := by
  rw [ineqFeasible_eq_tauCeti_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff]
  have hmem :
      x ∈ TauCeti.polyhedron (ineqPolyFunctionals model6Matrix) (ineqPolyBounds model6Rhs) :=
    ineqFeasible_eq_tauCeti_polyhedron model6Matrix model6Rhs ▸ hx
  refine ⟨hmem, fun w hw ↦ hker w (hw k₁ ?_) (hw k₂ ?_)⟩
  · rwa [TauCeti.mem_activeSet]
  · rwa [TauCeti.mem_activeSet]

private lemma mem_vertices_of_mem_extremePoints_model6 {x : Fin 2 → ℝ}
    (hxExt : x ∈ Set.extremePoints ℝ
      {z | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs z}) :
    x = model6Opt ∨ x = model6VertDayZero ∨ x = model6VertSpaceZero ∨
      x = model6VertBudSpace ∨ x = model6VertEvBud := by
  have hxFeas : LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x :=
    extremePoints_subset hxExt
  rw [ineqFeasible_eq_tauCeti_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff] at hxExt
  obtain ⟨_, hker⟩ := hxExt
  obtain ⟨hx0_pos, hrow0, hrow3⟩ := model6_strict_slacks hxFeas
  have hcov : ∀ k ∈ TauCeti.activeSet (ineqPolyFunctionals model6Matrix)
      (ineqPolyBounds model6Rhs) x,
      k = .inl 1 ∨ k = .inl 2 ∨ k = .inl 4 ∨ k = .inl 5 ∨ k = .inr 1 := by
    intro k hk; rw [TauCeti.mem_activeSet] at hk
    rcases k with i | j
    · fin_cases i
      exacts [False.elim (hrow0.ne' hk), Or.inl rfl, Or.inr (Or.inl rfl),
        False.elim (hrow3.ne' hk), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
    · fin_cases j
      exacts [False.elim (hx0_pos.ne' hk), Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  have hnot_only : ∀ (k₀ : Fin 6 ⊕ Fin 2) (w : Fin 2 → ℝ), w 0 ≠ 0 →
      ineqPolyFunctionals model6Matrix k₀ w = 0 →
      ¬ ∀ k, k ∈ TauCeti.activeSet (ineqPolyFunctionals model6Matrix)
        (ineqPolyBounds model6Rhs) x → k = k₀ := fun k₀ w hw0 hkw hsub ↦
    hw0 (congrFun (hker w fun k hk ↦ by rw [hsub k hk]; exact hkw) 0)
  have hpairs := active5_pairs hcov
    (hnot_only (.inl 1) ![0.9797, -0.3775] (by norm_num) (by norm_num))
    (hnot_only (.inl 2) ![0.01, -0.2456] (by norm_num) (by norm_num))
    (hnot_only (.inl 4) ![39.12, -27.45] (by norm_num) (by norm_num))
    (hnot_only (.inl 5) ![204.5, -1065.6] (by norm_num) (by norm_num))
    (hnot_only (.inr 1) ![1, 0] (by norm_num) (by norm_num))
  rw [isIneqPrimalFeasible_model6_iff] at hxFeas
  simp only [TauCeti.mem_activeSet, ineqPolyFunctionals_inl_apply, ineqPolyFunctionals_inr_apply,
    ineqPolyBounds_inl, ineqPolyBounds_inr, model6Matrix_mulVec_one, model6Matrix_mulVec_two,
    model6Matrix_mulVec_four, model6Matrix_mulVec_five, model6Rhs_one, model6Rhs_two,
    model6Rhs_four, model6Rhs_five] at hpairs
  rcases hpairs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
      ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl (eq_fin2_of_coords (by rw [model6Opt_zero]; linarith)
      (by rw [model6Opt_one]; linarith))
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inl (eq_fin2_of_coords (by rw [model6VertDayZero_zero]; linarith)
      (by rw [model6VertDayZero_one]; linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_fin2_of_coords
      (by rw [model6VertEvBud_zero]; linarith) (by rw [model6VertEvBud_one]; linarith)))))
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_fin2_of_coords
      (by rw [model6VertBudSpace_zero]; linarith) (by rw [model6VertBudSpace_one]; linarith)))))
  · exfalso; linarith
  · exact Or.inr (Or.inr (Or.inl (eq_fin2_of_coords
      (by rw [model6VertSpaceZero_zero]; linarith) (by rw [model6VertSpaceZero_one]; linarith))))

/-- **Exact Five-Vertex Characterization of the Shared-Land Feasible Polyhedron**: the extreme
points of `{x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x}` are precisely the
five pentagon vertices `model6Opt`, `model6VertDayZero`, `model6VertSpaceZero`,
`model6VertBudSpace`, and `model6VertEvBud`. -/
theorem extremePoints_model6Feasible_eq :
    Set.extremePoints ℝ {x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x} =
      {model6Opt, model6VertDayZero, model6VertSpaceZero, model6VertBudSpace, model6VertEvBud} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨mem_vertices_of_mem_extremePoints_model6, ?_⟩
  obtain ⟨hOpt, hDZ, hSZ, hBS, hEB⟩ := isIneqPrimalFeasible_model6Vertices
  rintro (rfl | rfl | rfl | rfl | rfl)
  · refine mem_extremePoints_model6_of_two_active hOpt (.inl 1) (.inl 2)
      (by norm_num) (by norm_num) fun w hw1 hw2 ↦ ?_
    simp only [ineqPolyFunctionals_inl_apply, model6Matrix_mulVec_one,
      model6Matrix_mulVec_two] at hw1 hw2
    exact eq_zero_fin2 (by linarith) (by linarith)
  · refine mem_extremePoints_model6_of_two_active hDZ (.inl 1) (.inr 1)
      (by norm_num) (by norm_num) fun w hw1 hw2 ↦ ?_
    simp only [ineqPolyFunctionals_inl_apply, ineqPolyFunctionals_inr_apply,
      model6Matrix_mulVec_one] at hw1 hw2
    exact eq_zero_fin2 (by linarith) (by linarith)
  · refine mem_extremePoints_model6_of_two_active hSZ (.inl 5) (.inr 1)
      (by norm_num) (by norm_num) fun w hw1 hw2 ↦ ?_
    simp only [ineqPolyFunctionals_inl_apply, ineqPolyFunctionals_inr_apply,
      model6Matrix_mulVec_five] at hw1 hw2
    exact eq_zero_fin2 (by linarith) (by linarith)
  · refine mem_extremePoints_model6_of_two_active hBS (.inl 4) (.inl 5)
      (by norm_num) (by norm_num) fun w hw1 hw2 ↦ ?_
    simp only [ineqPolyFunctionals_inl_apply, model6Matrix_mulVec_four,
      model6Matrix_mulVec_five] at hw1 hw2
    exact eq_zero_fin2 (by linarith) (by linarith)
  · refine mem_extremePoints_model6_of_two_active hEB (.inl 2) (.inl 4)
      (by norm_num) (by norm_num) fun w hw1 hw2 ↦ ?_
    simp only [ineqPolyFunctionals_inl_apply, model6Matrix_mulVec_two,
      model6Matrix_mulVec_four] at hw1 hw2
    exact eq_zero_fin2 (by linarith) (by linarith)

/-! ### Candidate Corner Points and Erratum Analysis -/

/-- Candidate wind–solar point `A = (21,812,415, 77,102,051)` (in MWh/year). -/
def appendixAPointA : Fin 2 → ℝ := ![21812415, 77102051]
lemma appendixAPointA_def : appendixAPointA = ![21812415, 77102051] := rfl
@[simp, grind =] lemma appendixAPointA_zero : appendixAPointA 0 = 21812415 := rfl
@[simp, grind =] lemma appendixAPointA_one : appendixAPointA 1 = 77102051 := rfl

/-- Candidate wind–solar point `B = (24,862,479, 3,900,512)` (in MWh/year). -/
def appendixAPointB : Fin 2 → ℝ := ![24862479, 3900512]
lemma appendixAPointB_def : appendixAPointB = ![24862479, 3900512] := rfl
@[simp, grind =] lemma appendixAPointB_zero : appendixAPointB 0 = 24862479 := rfl
@[simp, grind =] lemma appendixAPointB_one : appendixAPointB 1 = 3900512 := rfl

/-- Candidate wind–solar point `C = (45,223,754, 74,516,399)` (in MWh/year). -/
def appendixAPointC : Fin 2 → ℝ := ![45223754, 74516399]
lemma appendixAPointC_def : appendixAPointC = ![45223754, 74516399] := rfl
@[simp, grind =] lemma appendixAPointC_zero : appendixAPointC 0 = 45223754 := rfl
@[simp, grind =] lemma appendixAPointC_one : appendixAPointC 1 = 74516399 := rfl

/-- Candidate pure-wind point `D = (47,475,469, 0)` (in MWh/year). -/
def appendixAPointD : Fin 2 → ℝ := ![47475469, 0]
lemma appendixAPointD_def : appendixAPointD = ![47475469, 0] := rfl
@[simp, grind =] lemma appendixAPointD_zero : appendixAPointD 0 = 47475469 := rfl
@[simp, grind =] lemma appendixAPointD_one : appendixAPointD 1 = 0 := rfl

/-- Candidate point `appendixAPointA` violates the `$2 × 10^9` capital budget bound
(`27.45 x₀ + 39.12 x₁ = 3,614,983,026.87 > 2,000,000,000`) and is therefore not primal feasible
for `(model6Matrix, model6Rhs)`. -/
theorem not_isIneqPrimalFeasible_appendixAPointA :
    2000000000 < 27.45 * appendixAPointA 0 + 39.12 * appendixAPointA 1 ∧
      ¬ LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs appendixAPointA := by
  rw [isIneqPrimalFeasible_model6_iff]; norm_num

/-- Candidate point `appendixAPointC` violates both the `$2 × 10^9` capital budget bound and the
`50,589,860,000` ft² shared ground-space bound, and is therefore not primal feasible for
`(model6Matrix, model6Rhs)`. -/
theorem not_isIneqPrimalFeasible_appendixAPointC :
    2000000000 < 27.45 * appendixAPointC 0 + 39.12 * appendixAPointC 1 ∧
      50589860000 <
        1065.6 * appendixAPointC 0 + 204.5 * (appendixAPointC 1 - 2190438) ∧
      ¬ LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs appendixAPointC := by
  rw [isIneqPrimalFeasible_model6_iff]; norm_num

/-- Candidate point `appendixAPointB` satisfies all six constraints of `(model6Matrix, model6Rhs)`.
-/
theorem isIneqPrimalFeasible_appendixAPointB :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs appendixAPointB := by
  rw [isIneqPrimalFeasible_model6_iff]; norm_num

/-- Candidate point `appendixAPointD` satisfies all six constraints of `(model6Matrix, model6Rhs)`.
-/
theorem isIneqPrimalFeasible_appendixAPointD :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs appendixAPointD := by
  rw [isIneqPrimalFeasible_model6_iff]; norm_num

/-! ### Operation-and-Maintenance Objective Sensitivity & Unbudgeted Invariance -/

/-- Levelized operation, maintenance, and transmission cost vector `(10.35, 19.51)` (in USD per
MWh) for onshore wind (`10.35`) and hybrid solar (`19.51`), excluding infrastructure construction
costs. -/
def modelAOmCost : Fin 2 → ℝ := ![10.35, 19.51]
lemma modelAOmCost_def : modelAOmCost = ![10.35, 19.51] := rfl
@[simp, grind =] lemma modelAOmCost_zero : modelAOmCost 0 = 10.35 := rfl
@[simp, grind =] lemma modelAOmCost_one : modelAOmCost 1 = 19.51 := rfl

/-- Explicit linear objective formula `10.35 * x 0 + 19.51 * x 1` for `modelAOmCost ⬝ᵥ x`. -/
@[grind =]
theorem modelAOmCost_dotProduct (x : Fin 2 → ℝ) :
    modelAOmCost ⬝ᵥ x = 10.35 * x 0 + 19.51 * x 1 := by
  rw [dotProduct_fin2, modelAOmCost_zero, modelAOmCost_one]

/-- Among the candidate points `appendixAPointA`, `appendixAPointB`, and `appendixAPointD`, point
`appendixAPointB` achieves strictly lower cost than both `appendixAPointD` and `appendixAPointA`
under both `modelAOmCost` and `timeOfDayCost`, while the exact vertex `model6Opt` achieves strictly
lower cost still. -/
theorem appendixAPointB_cost_lt_A_and_D :
    modelAOmCost ⬝ᵥ model6Opt < modelAOmCost ⬝ᵥ appendixAPointB ∧
      modelAOmCost ⬝ᵥ appendixAPointB < modelAOmCost ⬝ᵥ appendixAPointD ∧
      modelAOmCost ⬝ᵥ appendixAPointD < modelAOmCost ⬝ᵥ appendixAPointA ∧
      timeOfDayCost ⬝ᵥ model6Opt < timeOfDayCost ⬝ᵥ appendixAPointB ∧
      timeOfDayCost ⬝ᵥ appendixAPointB < timeOfDayCost ⬝ᵥ appendixAPointD ∧
      timeOfDayCost ⬝ᵥ appendixAPointD < timeOfDayCost ⬝ᵥ appendixAPointA := by
  norm_num [modelAOmCost_dotProduct, timeOfDayCost_dotProduct]

/-- Optimal dual multiplier vector for the shared-land wind–solar linear program under the
operation-and-maintenance objective `modelAOmCost`, supported on daytime (`117203900 / 5920983`)
and evening (`69371750 / 5920983`) demand. -/
noncomputable def modelAOmDualOpt : Fin 6 → ℝ
  | 1 => 117203900 / 5920983 | 2 => 69371750 / 5920983 | _ => 0
lemma modelAOmDualOpt_def :
    modelAOmDualOpt = fun i : Fin 6 ↦ match i with
      | 1 => (117203900 / 5920983 : ℝ) | 2 => 69371750 / 5920983 | _ => 0 := rfl
@[simp, grind =] lemma modelAOmDualOpt_zero : modelAOmDualOpt 0 = 0 := rfl
@[simp, grind =] lemma modelAOmDualOpt_one : modelAOmDualOpt 1 = 117203900 / 5920983 := rfl
@[simp, grind =] lemma modelAOmDualOpt_two : modelAOmDualOpt 2 = 69371750 / 5920983 := rfl
@[simp, grind =] lemma modelAOmDualOpt_three : modelAOmDualOpt 3 = 0 := rfl
@[simp, grind =] lemma modelAOmDualOpt_four : modelAOmDualOpt 4 = 0 := rfl
@[simp, grind =] lemma modelAOmDualOpt_five : modelAOmDualOpt 5 = 0 := rfl

private lemma modelAOm_cert :
    LinearProgramming.IsIneqDualOptimal model6Matrix model6Rhs modelAOmCost modelAOmDualOpt ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model6Matrix model6Rhs modelAOmCost x ↔
        x = model6Opt := by
  apply primalDual_cert isIneqPrimalFeasible_model6Opt
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply,
      model6Matrix_def]
  · rw [dotProduct_fin2, dotProduct_fin6]; norm_num
  · intro x _ hcs2
    have r1 := hcs2 1; have r2 := hcs2 2
    simp only [model6Matrix_mulVec_one, model6Matrix_mulVec_two, model6Rhs_one, model6Rhs_two,
      modelAOmDualOpt_one, modelAOmDualOpt_two] at r1 r2
    exact eq_fin2_of_coords (by rw [model6Opt_zero]; linarith) (by rw [model6Opt_one]; linarith)

/-- Dual optimality of `modelAOmDualOpt` for `(model6Matrix, model6Rhs, modelAOmCost)`. -/
theorem isIneqDualOptimal_modelAOmDualOpt :
    LinearProgramming.IsIneqDualOptimal model6Matrix model6Rhs modelAOmCost modelAOmDualOpt :=
  modelAOm_cert.1

/-- **Objective-Sensitivity Invariance Theorem**: replacing the full levelized cost objective
`timeOfDayCost = (37.80, 58.62)` by the operation-and-maintenance objective
`modelAOmCost = (10.35, 19.51)` preserves `model6Opt` as the exact unique primal optimal vertex. -/
theorem isIneqPrimalOptimal_modelAOm_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model6Matrix model6Rhs modelAOmCost x ↔
      x = model6Opt :=
  modelAOm_cert.2 x

/-- Exact infimal annual operation-and-maintenance cost `1962800579300000 / 5920983` USD
(`≈ 331,499,107.38` USD) over `(model6Matrix, model6Rhs)`. -/
theorem sInf_modelAOm_eq :
    modelAOmCost ⬝ᵥ model6Opt = 1962800579300000 / 5920983 ∧
      sInf ((modelAOmCost ⬝ᵥ ·) ''
        {x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x}) =
        1962800579300000 / 5920983 := by
  have hv : modelAOmCost ⬝ᵥ model6Opt = 1962800579300000 / 5920983 := by
    norm_num [modelAOmCost_dotProduct]
  exact ⟨hv, sInf_eq_of_primalOptimal (isIneqPrimalOptimal_modelAOm_iff.mpr rfl) hv⟩

/-- Five-row constraint matrix for the unbudgeted shared-land wind–solar linear program, omitting
the capital construction budget row when infrastructure funding is unrestricted: rows `0, 1, 2`
encode morning, daytime, and evening demand, row `3` encodes negated lifecycle emissions, and
row `4` encodes negated shared ground-plus-rooftop space. -/
def modelAUnbudgetedMatrix : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.3760  | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
    | 2, 0 => 0.2456  | 2, 1 => 0.01   | 3, 0 => -4970   | 3, 1 => -45000
    | 4, 0 => -1065.6 | 4, 1 => -204.5
lemma modelAUnbudgetedMatrix_def :
    modelAUnbudgetedMatrix = Matrix.of fun (i : Fin 5) (j : Fin 2) ↦ match i, j with
      | 0, 0 => (0.3760 : ℝ) | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
      | 2, 0 => 0.2456       | 2, 1 => 0.01   | 3, 0 => -4970   | 3, 1 => -45000
      | 4, 0 => -1065.6      | 4, 1 => -204.5 := rfl
@[simp, grind =]
lemma modelAUnbudgetedMatrix_apply (i : Fin 5) (j : Fin 2) :
    modelAUnbudgetedMatrix i j = match i, j with
      | 0, 0 => 0.3760  | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
      | 2, 0 => 0.2456  | 2, 1 => 0.01   | 3, 0 => -4970   | 3, 1 => -45000
      | 4, 0 => -1065.6 | 4, 1 => -204.5 := rfl

/-- Parametric right-hand side vector for `modelAUnbudgetedMatrix` with annual carbon emissions
cap `M` (in g CO₂). -/
def modelAUnbudgetedRhs (M : ℝ) : Fin 5 → ℝ
  | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
  | 3 => -M      | 4 => -(50589860000 + 204.5 * 2190438)
lemma modelAUnbudgetedRhs_def (M : ℝ) :
    modelAUnbudgetedRhs M = fun i : Fin 5 ↦ match i with
      | 0 => (7069000 : ℝ) | 1 => 13192000 | 2 => 6006000
      | 3 => -M | 4 => -(50589860000 + 204.5 * 2190438) := rfl
@[simp, grind =]
lemma modelAUnbudgetedRhs_apply (M : ℝ) (i : Fin 5) :
    modelAUnbudgetedRhs M i = match i with
      | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
      | 3 => -M | 4 => -(50589860000 + 204.5 * 2190438) := rfl

/-- Explicit primal feasibility characterization for
`(modelAUnbudgetedMatrix, modelAUnbudgetedRhs M)`. -/
theorem isIneqPrimalFeasible_modelAUnbudgeted_iff (M : ℝ) (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible modelAUnbudgetedMatrix (modelAUnbudgetedRhs M) x ↔
      7069000 ≤ 0.3760 * x 0 + 0.01 * x 1 ∧ 13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 ∧
        6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 ∧ 4970 * x 0 + 45000 * x 1 ≤ M ∧
        1065.6 * x 0 + 204.5 * (x 1 - 2190438) ≤ 50589860000 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin5, forall_fin2]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modelAUnbudgetedMatrix_apply,
    modelAUnbudgetedRhs_apply, Fin.isValue]
  exact ⟨fun ⟨⟨h0, h1, h2, h3, h4⟩, hx0, hx1⟩ ↦ ⟨h0, h1, h2, by linarith, by linarith, hx0, hx1⟩,
    fun ⟨h0, h1, h2, h3, h4, hx0, hx1⟩ ↦ ⟨⟨h0, h1, h2, by linarith, by linarith⟩, hx0, hx1⟩⟩

/-- When the `$2 × 10^9` capital budget row is dropped and the `3.578 × 10^{12}` g CO₂ emissions
bound is used, `appendixAPointA` becomes primal feasible. -/
theorem isIneqPrimalFeasible_unbudgeted_appendixAPointA :
    LinearProgramming.IsIneqPrimalFeasible modelAUnbudgetedMatrix
      (modelAUnbudgetedRhs 3578000000000) appendixAPointA := by
  rw [isIneqPrimalFeasible_modelAUnbudgeted_iff]; norm_num

/-- Even when the capital budget row is dropped, `appendixAPointC` remains infeasible for every
emissions bound `M` because it violates the shared ground-space constraint. -/
theorem not_isIneqPrimalFeasible_unbudgeted_appendixAPointC (M : ℝ) :
    ¬ LinearProgramming.IsIneqPrimalFeasible modelAUnbudgetedMatrix (modelAUnbudgetedRhs M)
      appendixAPointC := by
  rw [isIneqPrimalFeasible_modelAUnbudgeted_iff]; norm_num

private lemma isIneqPrimalOptimal_modelAUnbudgeted_of_dual {M : ℝ} (hM : 3578000000000 ≤ M)
    {c : Fin 2 → ℝ} {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hdual : LinearProgramming.IsIneqDualFeasible modelAUnbudgetedMatrix c ![0, y₁, y₂, 0, 0])
    (hgap : c ⬝ᵥ model6Opt = modelAUnbudgetedRhs M ⬝ᵥ ![0, y₁, y₂, 0, 0]) (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal modelAUnbudgetedMatrix (modelAUnbudgetedRhs M) c x ↔
      x = model6Opt := by
  refine (primalDual_cert (y₀ := ![0, y₁, y₂, 0, 0]) ?_ hdual hgap ?_).2 x
  · rw [isIneqPrimalFeasible_modelAUnbudgeted_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
    linarith [model6Opt_emissions_strict]
  · intro x' _ hcs2
    have r1 := (mul_eq_zero.mp (hcs2 1)).resolve_right hy₁
    have r2 := (mul_eq_zero.mp (hcs2 2)).resolve_right hy₂
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at r1 r2
    exact eq_fin2_of_coords (by rw [model6Opt_zero]; linarith) (by rw [model6Opt_one]; linarith)

/-- **Unbudgeted O&M Optimality Invariance**: for every emissions cap `M ≥ 3.578 × 10^{12}` g CO₂
(including both `3.578 × 10^{12}` and `16,325 × 10^9`), omitting the capital budget constraint
leaves `model6Opt` as the unique primal optimal solution under `modelAOmCost`. -/
theorem isIneqPrimalOptimal_modelAUnbudgeted_om_iff {M : ℝ} (hM : 3578000000000 ≤ M)
    {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal modelAUnbudgetedMatrix (modelAUnbudgetedRhs M)
      modelAOmCost x ↔ x = model6Opt :=
  isIneqPrimalOptimal_modelAUnbudgeted_of_dual hM (y₁ := 117203900 / 5920983)
    (y₂ := 69371750 / 5920983) (by norm_num) (by norm_num)
    (by rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2, forall_fin5]
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply])
    (by rw [dotProduct_fin2, dotProduct_fin5]; norm_num) x

/-- **Unbudgeted LCOE Optimality Invariance**: for every emissions cap `M ≥ 3.578 × 10^{12}` g CO₂,
omitting the capital budget constraint also leaves `model6Opt` as the unique primal optimal
solution under `timeOfDayCost`. -/
theorem isIneqPrimalOptimal_modelAUnbudgeted_lcoe_iff {M : ℝ} (hM : 3578000000000 ≤ M)
    {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal modelAUnbudgetedMatrix (modelAUnbudgetedRhs M)
      timeOfDayCost x ↔ x = model6Opt :=
  isIneqPrimalOptimal_modelAUnbudgeted_of_dual hM (y₁ := 116825600 / 1973661)
    (y₂ := 124196750 / 1973661) (by norm_num) (by norm_num)
    (by rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2, forall_fin5]
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply])
    (by rw [dotProduct_fin2, dotProduct_fin5]; norm_num) x

/-! ### Part 3: Lifecycle Emissions-Minimization Linear Programs -/

/-- Five-row constraint matrix for the wind–solar emissions-minimization linear program in
`A *ᵥ x ≥ b` form: rows `0, 1, 2` encode early-morning, daytime, and evening demand, row `3`
encodes the negated `$2 × 10^9` total LCOE cost cap (`-37.80 x₀ - 58.62 x₁ ≥ -2 × 10^9`), and
row `4` encodes the negated shared ground-plus-rooftop land-area bound. -/
def modelBMatrix : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.3760  | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
    | 2, 0 => 0.2456  | 2, 1 => 0.01   | 3, 0 => -37.80  | 3, 1 => -58.62
    | 4, 0 => -1065.6 | 4, 1 => -204.5
lemma modelBMatrix_def :
    modelBMatrix = Matrix.of fun (i : Fin 5) (j : Fin 2) ↦ match i, j with
      | 0, 0 => (0.3760 : ℝ) | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
      | 2, 0 => 0.2456       | 2, 1 => 0.01   | 3, 0 => -37.80  | 3, 1 => -58.62
      | 4, 0 => -1065.6      | 4, 1 => -204.5 := rfl
@[simp, grind =]
lemma modelBMatrix_apply (i : Fin 5) (j : Fin 2) :
    modelBMatrix i j = match i, j with
      | 0, 0 => 0.3760  | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
      | 2, 0 => 0.2456  | 2, 1 => 0.01   | 3, 0 => -37.80  | 3, 1 => -58.62
      | 4, 0 => -1065.6 | 4, 1 => -204.5 := rfl

/-- Right-hand side vector for the five-row emissions-minimization linear program. -/
def modelBRhs : Fin 5 → ℝ
  | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
  | 3 => -2000000000 | 4 => -(50589860000 + 204.5 * 2190438)
lemma modelBRhs_def :
    modelBRhs = fun i : Fin 5 ↦ match i with
      | 0 => (7069000 : ℝ) | 1 => 13192000 | 2 => 6006000
      | 3 => -2000000000 | 4 => -(50589860000 + 204.5 * 2190438) := rfl
@[simp, grind =] lemma modelBRhs_zero : modelBRhs 0 = 7069000 := rfl
@[simp, grind =] lemma modelBRhs_one : modelBRhs 1 = 13192000 := rfl
@[simp, grind =] lemma modelBRhs_two : modelBRhs 2 = 6006000 := rfl
@[simp, grind =] lemma modelBRhs_three : modelBRhs 3 = -2000000000 := rfl
@[simp, grind =] lemma modelBRhs_four : modelBRhs 4 = -(50589860000 + 204.5 * 2190438) := rfl

/-- Explicit inequality-by-inequality primal feasibility characterization for
`(modelBMatrix, modelBRhs)`. -/
theorem isIneqPrimalFeasible_modelB_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible modelBMatrix modelBRhs x ↔
      7069000 ≤ 0.3760 * x 0 + 0.01 * x 1 ∧ 13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 ∧
        6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 ∧ 37.80 * x 0 + 58.62 * x 1 ≤ 2000000000 ∧
        1065.6 * x 0 + 204.5 * (x 1 - 2190438) ≤ 50589860000 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin5, forall_fin2]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modelBMatrix_apply, modelBRhs_zero,
    modelBRhs_one, modelBRhs_two, modelBRhs_three, modelBRhs_four, Fin.isValue]
  exact ⟨fun ⟨⟨h0, h1, h2, h3, h4⟩, hx0, hx1⟩ ↦ ⟨h0, h1, h2, by linarith, by linarith, hx0, hx1⟩,
    fun ⟨h0, h1, h2, h3, h4, hx0, hx1⟩ ↦ ⟨⟨h0, h1, h2, by linarith, by linarith⟩, hx0, hx1⟩⟩

/-- Unique primal optimal generation vector `modelBOpt = model6VertDayZero = (5276800000 / 151, 0)`
for the wind–solar emissions-minimization linear program, using exclusively wind energy. -/
noncomputable abbrev modelBOpt : Fin 2 → ℝ := model6VertDayZero
lemma modelBOpt_def : modelBOpt = model6VertDayZero := rfl

/-- Optimal solar generation vanishes (`modelBOpt 1 = 0`) when minimizing lifecycle emissions. -/
theorem modelBOpt_solar_eq_zero : modelBOpt 1 = 0 := rfl

/-- Optimal dual shadow-price vector `(0, 1988000 / 151, 0, 0, 0)` (in g CO₂ per daytime MWh)
certifying pure-wind optimality for `(modelBMatrix, modelBRhs, windSolarEmissionsRate)`. -/
noncomputable def modelBDualOpt : Fin 5 → ℝ | 1 => 1988000 / 151 | _ => 0
lemma modelBDualOpt_def :
    modelBDualOpt = fun i : Fin 5 ↦ match i with | 1 => (1988000 / 151 : ℝ) | _ => 0 := rfl
@[simp, grind =] lemma modelBDualOpt_zero : modelBDualOpt 0 = 0 := rfl
@[simp, grind =] lemma modelBDualOpt_one : modelBDualOpt 1 = 1988000 / 151 := rfl
@[simp, grind =] lemma modelBDualOpt_two : modelBDualOpt 2 = 0 := rfl
@[simp, grind =] lemma modelBDualOpt_three : modelBDualOpt 3 = 0 := rfl
@[simp, grind =] lemma modelBDualOpt_four : modelBDualOpt 4 = 0 := rfl

private lemma modelB_cert :
    LinearProgramming.IsIneqDualOptimal modelBMatrix modelBRhs windSolarEmissionsRate
      modelBDualOpt ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal modelBMatrix modelBRhs windSolarEmissionsRate x ↔
        x = modelBOpt := by
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_modelB_iff]; norm_num
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2, forall_fin5]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply]
  · rw [dotProduct_fin2, dotProduct_fin5]; norm_num
  · intro x hcs1 hcs2
    have c1 := hcs1 1; have r1 := hcs2 1
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_five,
      Matrix.transpose_apply] at c1 r1
    exact eq_fin2_of_coords (by rw [modelBOpt_def, model6VertDayZero_zero]; linarith)
      (by rw [modelBOpt_def, model6VertDayZero_one]; linarith)

/-- Dual optimality of `modelBDualOpt` for the wind–solar emissions-minimization linear program. -/
theorem isIneqDualOptimal_modelBDualOpt :
    LinearProgramming.IsIneqDualOptimal modelBMatrix modelBRhs windSolarEmissionsRate
      modelBDualOpt :=
  modelB_cert.1

/-- **Unique Pure-Wind Emissions-Minimization Theorem**: `modelBOpt = (5276800000 / 151, 0)` is the
unique primal optimal solution of `(modelBMatrix, modelBRhs, windSolarEmissionsRate)`. -/
theorem isIneqPrimalOptimal_modelB_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal modelBMatrix modelBRhs windSolarEmissionsRate x ↔
      x = modelBOpt :=
  modelB_cert.2 x

/-- Exact infimal annual lifecycle carbon emissions `26225696000000 / 151` g CO₂
(`≈ 173,680,105,960.26` g CO₂) of `(modelBMatrix, modelBRhs, windSolarEmissionsRate)`. -/
theorem sInf_modelB_eq :
    windSolarEmissionsRate ⬝ᵥ modelBOpt = 26225696000000 / 151 ∧
      sInf ((windSolarEmissionsRate ⬝ᵥ ·) ''
        {x | LinearProgramming.IsIneqPrimalFeasible modelBMatrix modelBRhs x}) =
        26225696000000 / 151 := by
  have hv : windSolarEmissionsRate ⬝ᵥ modelBOpt = 26225696000000 / 151 := by
    norm_num [windSolarEmissionsRate_dotProduct]
  exact ⟨hv, sInf_eq_of_primalOptimal (isIneqPrimalOptimal_modelB_iff.mpr rfl) hv⟩

/-- Over the rooftop-capped diurnal wind–solar feasible set `(model5Matrix, model5Rhs)` as well,
minimizing `windSolarEmissionsRate` uniquely selects the pure-wind plan `modelBOpt`. -/
theorem isIneqPrimalOptimal_model5_emissions_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model5Matrix model5Rhs windSolarEmissionsRate x ↔
      x = modelBOpt := by
  let y₀ : Fin 7 → ℝ := ![0, 1988000 / 151, 0, 0, 0, 0, 0]
  refine (primalDual_cert (y₀ := y₀) ?_ ?_ ?_ ?_).2 x
  · rw [isIneqPrimalFeasible_model5_iff]; norm_num
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [y₀]⟩
    norm_num [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Matrix.transpose_apply,
      model5Matrix_def]
  · rw [dotProduct_fin2, dotProduct, Fin.sum_univ_seven]; norm_num [y₀]
  · intro x' hcs1 hcs2
    have c1 := hcs1 1; have r1 := hcs2 1
    norm_num [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_seven,
      Matrix.transpose_apply, model5Matrix_def] at c1 r1
    exact eq_fin2_of_coords (by rw [modelBOpt_def, model6VertDayZero_zero]; linarith)
      (by rw [modelBOpt_def, model6VertDayZero_one]; linarith)

/-- Lifecycle emissions vector `(4970, 45000, 38000)` (in g CO₂/MWh) for the three-source
wind–solar–geothermal system. -/
def windSolarGeoEmissions : Fin 3 → ℝ :=
  fun j ↦ match j.1 with | 0 => 4970 | 1 => 45000 | _ => 38000
lemma windSolarGeoEmissions_def :
    windSolarGeoEmissions = fun j : Fin 3 ↦ match j.1 with
      | 0 => 4970 | 1 => 45000 | _ => 38000 := rfl
@[simp, grind =] lemma windSolarGeoEmissions_zero : windSolarGeoEmissions 0 = 4970 := rfl
@[simp, grind =] lemma windSolarGeoEmissions_one : windSolarGeoEmissions 1 = 45000 := rfl
@[simp, grind =] lemma windSolarGeoEmissions_two : windSolarGeoEmissions 2 = 38000 := rfl

/-- Over the three-source wind–solar–geothermal feasible set `(model8Matrix, model8Rhs)`,
minimizing `windSolarGeoEmissions` uniquely selects pure wind `![5276800000 / 151, 0, 0]` (zero
solar and zero geothermal). -/
theorem isIneqPrimalOptimal_model8_emissions_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model8Matrix model8Rhs windSolarGeoEmissions x ↔
      x = ![5276800000 / 151, 0, 0] := by
  let y₀ : Fin 6 → ℝ := ![0, 1988000 / 151, 0, 0, 0, 0]
  refine (primalDual_cert (y₀ := y₀) ?_ ?_ ?_ ?_).2 x
  · rw [isIneqPrimalFeasible_model8_iff]; norm_num
  · rw [LinearProgramming.isIneqDualFeasible_iff, Fin.forall_fin_succ, Fin.forall_fin_two,
      forall_fin6]
    norm_num [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply]
  · rw [dotProduct_fin3, dotProduct_fin6]; norm_num [y₀]
  · intro x' hcs1 hcs2
    have c1 := hcs1 1; have c2 := hcs1 2; have r1 := hcs2 1
    norm_num [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six,
      Matrix.transpose_apply] at c1 c2 r1
    ext j; fin_cases j <;> norm_num <;> linarith

/-- Lifecycle emissions vector `(4970, 45000, 49000)` (in g CO₂/MWh) for the three-source
wind–solar–nuclear system. -/
def windSolarNucEmissions : Fin 3 → ℝ :=
  fun j ↦ match j.1 with | 0 => 4970 | 1 => 45000 | _ => 49000
lemma windSolarNucEmissions_def :
    windSolarNucEmissions = fun j : Fin 3 ↦ match j.1 with
      | 0 => 4970 | 1 => 45000 | _ => 49000 := rfl
@[simp, grind =] lemma windSolarNucEmissions_zero : windSolarNucEmissions 0 = 4970 := rfl
@[simp, grind =] lemma windSolarNucEmissions_one : windSolarNucEmissions 1 = 45000 := rfl
@[simp, grind =] lemma windSolarNucEmissions_two : windSolarNucEmissions 2 = 49000 := rfl

/-- Under the reduced ground-space cap `S = 205,898,600` ft² in the wind–solar–nuclear model,
land-use limitations prevent a pure-wind solution and minimizing `windSolarNucEmissions` uniquely
selects the mixed wind–nuclear vertex `model7ReducedOpt` (`x 0 > 0`, `x 1 = 0`, `x 2 > 0`). -/
theorem isIneqPrimalOptimal_model7Reduced_emissions_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs 205898600)
      windSolarNucEmissions x ↔ x = model7ReducedOpt := by
  let y₀ : Fin 6 → ℝ :=
    ![0, 0, 6524793362500 / 27872839, 0, 0, 1373837500 / 27872839]
  refine (primalDual_cert (y₀ := y₀) ?_ ?_ ?_ ?_).2 x
  · exact (isIneqPrimalOptimal_model7Reduced_iff.mpr rfl).isIneqPrimalFeasible
  · rw [LinearProgramming.isIneqDualFeasible_iff, Fin.forall_fin_succ, Fin.forall_fin_two,
      forall_fin6]
    norm_num [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply]
  · rw [dotProduct_fin3, dotProduct_fin6]; norm_num [y₀]
  · intro x' hcs1 hcs2
    have c1 := hcs1 1; have r2 := hcs2 2; have r5 := hcs2 5
    norm_num [y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six,
      Matrix.transpose_apply] at c1 r2 r5
    ext j; fin_cases j <;> norm_num <;> linarith

/-! ### Part 4: Cross-Model Synthesis & Headline Comparisons -/

/-- Exact agreement of the annual and diurnal two-source levelized cost vectors
`windSolarCost = timeOfDayCost = (37.80, 58.62)`. -/
theorem windSolarCost_eq_timeOfDayCost : windSolarCost = timeOfDayCost := by
  ext j; fin_cases j <;> simp

/-- The abundant-space optional-nuclear optimum `model7RelaxedOpt` embeds the shared-land
wind–solar optimum `model6Opt` with zero nuclear generation (`x 2 = 0`), achieving equal levelized
cost strictly below the mandatory-SMR optimum `model7PrintedOpt`. -/
theorem model7RelaxedOpt_eq_snoc_model6Opt :
    model7RelaxedOpt 0 = model6Opt 0 ∧ model7RelaxedOpt 1 = model6Opt 1 ∧
      model7RelaxedOpt 2 = 0 ∧ model7Cost ⬝ᵥ model7RelaxedOpt = windSolarCost ⬝ᵥ model6Opt ∧
      windSolarCost ⬝ᵥ model6Opt < model7Cost ⬝ᵥ model7PrintedOpt := by
  norm_num [model7Cost_dotProduct, windSolarCost_dotProduct]

/-- **Strict Levelized-Cost Hierarchy Across Diurnal Clean/Renewable Models**:
`model8Cost ⬝ᵥ model8Opt < windSolarCost ⬝ᵥ model6Opt < model7Cost ⬝ᵥ model7PrintedOpt <
windSolarCost ⬝ᵥ model5Opt` (`≈ $1,087.27M < $1,158.81M < $1,299.11M < $1,307.33M`). -/
theorem diurnal_clean_models_cost_hierarchy :
    model8Cost ⬝ᵥ model8Opt < windSolarCost ⬝ᵥ model6Opt ∧
      windSolarCost ⬝ᵥ model6Opt < model7Cost ⬝ᵥ model7PrintedOpt ∧
      model7Cost ⬝ᵥ model7PrintedOpt < windSolarCost ⬝ᵥ model5Opt := by
  norm_num [dotProduct_fin3, windSolarCost_dotProduct]

/-- Annual unconstrained-time-of-day pure-wind generation `model4Opt` (`≈ $968.48M`) has strictly
lower levelized cost than every diurnal clean/renewable optimum, while pure natural gas
`gasOnlyPlan 25621059` (`≈ $960.79M`) is cheaper still at the expense of tenfold-higher emissions.
-/
theorem annual_wind_lt_diurnal_geothermal_cost :
    model3Cost ⬝ᵥ gasOnlyPlan 25621059 < windSolarCost ⬝ᵥ model4Opt ∧
      windSolarCost ⬝ᵥ model4Opt < model8Cost ⬝ᵥ model8Opt := by
  rw [model3Cost_dotProduct_gasOnlyPlan, windSolarCost_dotProduct_model4Opt]
  norm_num [dotProduct_fin3]

/-- Adding a mandatory single-SMR nuclear plant (`model7PrintedOpt`) slightly reduces total annual
generation relative to `model6Opt`, but strictly increases both levelized cost and lifecycle carbon
emissions (under both `42,200` and `49,000` g CO₂/MWh nuclear rates). -/
theorem nuclear_overproduction_and_emissions_comparison :
    25621059 < model7PrintedOpt 0 + model7PrintedOpt 1 + model7PrintedOpt 2 ∧
      model7PrintedOpt 0 + model7PrintedOpt 1 + model7PrintedOpt 2 < model6Opt 0 + model6Opt 1 ∧
      windSolarCost ⬝ᵥ model6Opt < model7Cost ⬝ᵥ model7PrintedOpt ∧
      windSolarEmissionsRate ⬝ᵥ model6Opt <
        4970 * model7PrintedOpt 0 + 45000 * model7PrintedOpt 1 + 42200 * model7PrintedOpt 2 ∧
      4970 * model7PrintedOpt 0 + 45000 * model7PrintedOpt 1 + 42200 * model7PrintedOpt 2 <
        windSolarNucEmissions ⬝ᵥ model7PrintedOpt := by
  norm_num [windSolarCost_dotProduct, model7Cost_dotProduct, windSolarEmissionsRate_dotProduct,
    dotProduct_fin3]

/-- **Geothermal Overproduction Mitigation and Emissions Trade-Off Synthesis**:
total annual MWh generated in `model8Opt` (`≈ 27.69M` MWh) is strictly lower than in
`model7PrintedOpt`, `model6Opt`, and `model5Opt` while meeting `25,621,059` MWh; solar drops to
`0` and wind drops below `model6Opt 0`; and lifecycle carbon emissions form the strict chain
`emissions(model4Opt) < emissions(model5Opt) < emissions(model6Opt) < emissions(model8Opt) <
3.578 × 10^{12}` g CO₂. -/
theorem geothermal_overproduction_and_emissions_tradeoff :
    25621059 < model8Opt 0 + model8Opt 1 + model8Opt 2 ∧
      model8Opt 0 + model8Opt 1 + model8Opt 2 <
        model7PrintedOpt 0 + model7PrintedOpt 1 + model7PrintedOpt 2 ∧
      model8Opt 0 + model8Opt 1 + model8Opt 2 < model6Opt 0 + model6Opt 1 ∧
      model8Opt 0 + model8Opt 1 + model8Opt 2 < model5Opt 0 + model5Opt 1 ∧
      model8Opt 1 = 0 ∧ model8Opt 0 < model6Opt 0 ∧
      windSolarEmissionsRate ⬝ᵥ model4Opt < windSolarEmissionsRate ⬝ᵥ model5Opt ∧
      windSolarEmissionsRate ⬝ᵥ model5Opt < windSolarEmissionsRate ⬝ᵥ model6Opt ∧
      windSolarEmissionsRate ⬝ᵥ model6Opt < windSolarGeoEmissions ⬝ᵥ model8Opt ∧
      windSolarGeoEmissions ⬝ᵥ model8Opt < 3578000000000 := by
  norm_num [windSolarEmissionsRate_dotProduct, dotProduct_fin3]

end Papers.arxiv_2311_15820
