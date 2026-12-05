module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Push

/-!
# Epidemiological Strategies and Strategic Scales

Formalization of the abstract strategy comparison framework (Section 2.1) of Bitsouni, Gialelis,
and Tsilidis, *A novel comparison framework for epidemiological strategies applied to age-based
restrictions versus horizontal lockdowns* (`arXiv:2312.01517`).

## Main declarations

- Compartment rates and parameter maps: `transmissionRate`, `transmissionRate_def`,
  `transmissionRate_nonneg`, `removalRate`, `removalRate_def`, `removalRate_pos`, `RateMap`,
  `scaleProduct`, `scaleProduct_def`, `scaleProduct_fst`, `scaleProduct_snd`, `scaleProduct_one`.
- Strategies and substrategies: `IsStrategicScale`, `isStrategicScale_iff`,
  `isStrategicScale_self`, `IsStrategy`, `isStrategy_iff`, `isStrategy_empty`, `isStrategy_subset`,
  `IsSubstrategy`, `isSubstrategy_iff`, `IndepOfCoord`, `indepOfCoord_iff`, `IsHorizontalWrt`,
  `isHorizontalWrt_iff`, `IsCoordBased`, `isCoordBased_iff`, `IsHorizontal`, `isHorizontal_iff`,
  `isHorizontalWrt_empty`, `isHorizontalWrt_subset`, `isHorizontal_subset`,
  `isCoordBased_iff_exists`, `isStrategy_sUnion`, `isStrategy_iUnion`, `largestStrategy`,
  `largestStrategy_def`, `isStrategy_largestStrategy`, `mem_largestStrategy_iff`,
  `isStrategy_iff_subset_largestStrategy`.
- Uniqueness and nonvanishing conditions: `NonZeroVectorEverywhere`, `nonZeroVectorEverywhere_iff`,
  `ComponentwiseNonzero`, `componentwiseNonzero_iff`, `componentwiseNonzero_imp_nonZeroVector`,
  `existsUnique_strategicScale_of_componentwiseNonzero`,
  `existsUnique_strategicScale_of_nonZeroVector_dim_one`,
  `componentwiseNonzero_of_existsUnique_self`, `componentwiseNonzero_of_forall_existsUnique`,
  `nonZeroVectorEverywhere_not_imp_componentwiseNonzero`,
  `exists_nonZeroVectorEverywhere_not_existsUnique_strategicScale`.
- Strategic scale map and predicate substrategies: `strategicScale`, `strategicScale_fst`,
  `strategicScale_snd`, `strategicScale_eq`, `strategicScale_spec`,
  `isStrategicScale_strategicScale`, `isHorizontalWrt_iff_strategicScale`,
  `isHorizontalWrt_iff_strategicScale_of_isStrategy`, `predicateSubstrategy`,
  `mem_predicateSubstrategy_iff`, `predicateSubstrategy_subset`, `predicateSubstrategies_props`,
  `largestStrategy_coordBased_eq_diff`, `largestStrategy_horizontalWrt_eq_diff`,
  `isHorizontalWrt_largestStrategy_predicateSubstrategy`,
  `subset_predicateSubstrategy_indepOfCoord_of_isHorizontalWrt`,
  `isCoordBased_singleton_iff_mem_predicateSubstrategy`.

## Source correspondence

- Section 2.1 (`\label{sec:versus}`, `IDM_BGT_Age_based_restrictions.tex` lines 314–342),
  `\eqref{beta-def}` and `\eqref{gamma-def}`: `transmissionRate`, `removalRate`, `RateMap`.
- Section 2.1.1 (`\label{strategies}`, lines 344–466):
  - `\label{strdef1}`: `scaleProduct`, `IsStrategicScale`, `IsStrategy`.
  - `\label{strpr1}`: `isStrategy_subset`.
  - `\label{strdef2}`: `IsSubstrategy`.
  - `\label{strdef3}`: `IndepOfCoord`, `IsHorizontalWrt`, `IsCoordBased`, `IsHorizontal`.
  - `\label{strpr2}`: `isStrategy_sUnion`, `isStrategy_iUnion`.
  - `\label{strdef4}`: `largestStrategy`.
  - `\label{strpr3}` & `\eqref{uniqcond}`: `NonZeroVectorEverywhere`, `ComponentwiseNonzero`,
    `existsUnique_strategicScale_of_componentwiseNonzero`,
    `existsUnique_strategicScale_of_nonZeroVector_dim_one`,
    `componentwiseNonzero_of_forall_existsUnique`.
  - `\label{strdef5}`: `strategicScale`.
  - `\label{strpr4}` & complement remark (line 465): `predicateSubstrategy`,
    `predicateSubstrategies_props`, `largestStrategy_coordBased_eq_diff`.

## Formalization Notes

- In `\label{strpr3}` (lines 427–435), condition `\eqref{uniqcond}` only requires the combined
  vector `(β₀(x), γ₀(x))` to avoid `(0, ..., 0)` everywhere (`NonZeroVectorEverywhere`). This
  suffices when `n₁ + n₂ = 1` (`existsUnique_strategicScale_of_nonZeroVector_dim_one`), but fails
  when `n₁ + n₂ ≥ 2` (`nonZeroVectorEverywhere_not_imp_componentwiseNonzero` and
  `exists_nonZeroVectorEverywhere_not_existsUnique_strategicScale`), where a single zero
  coordinate still admits distinct strategic scales. The sharp necessary and sufficient condition
  is `ComponentwiseNonzero`.
- In `\label{strpr4}` (line 456), the definition of `S_j` writes `\mathfrak{P}_i` as a
  typographical error for `\mathfrak{P}_j`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2312_01517

/-! ### 1. Compartment Rates, Parameter Maps, and Hadamard Scaling -/

/-- Transmission rate `c * prob / N` from a non-infectious compartment to an infectious compartment,
where `c` is the average number of close contacts, `prob` is the probability of effective
transmission per contact, and `N` is the total population size. -/
def transmissionRate (c prob N : ℝ) : ℝ :=
  c * prob / N

/-- Explicit formula for `transmissionRate`. -/
theorem transmissionRate_def (c prob N : ℝ) :
    transmissionRate c prob N = c * prob / N := by
  rfl

/-- The transmission rate is nonnegative whenever contact count, transmission probability, and
total population are nonnegative. -/
theorem transmissionRate_nonneg {c prob N : ℝ} (hc : 0 ≤ c) (hprob : 0 ≤ prob) (hN : 0 ≤ N) :
    0 ≤ transmissionRate c prob N :=
  div_nonneg (mul_nonneg hc hprob) hN

/-- Removal rate `1 / P` from an infectious compartment to a non-infectious compartment, where `P`
is the average residence period before transition. -/
def removalRate (P : ℝ) : ℝ :=
  1 / P

/-- Explicit formula for `removalRate`. -/
theorem removalRate_def (P : ℝ) : removalRate P = 1 / P := by
  rfl

/-- The removal rate is strictly positive whenever the average residence period is positive. -/
theorem removalRate_pos {P : ℝ} (hP : 0 < P) : 0 < removalRate P :=
  one_div_pos.mpr hP

/-- Space `F(X; ℝ^{n₁} × ℝ^{n₂})` of vector-valued transmission and removal parameter maps
defined on an independent-variable domain `X ⊆ ℝ^m`. -/
abbrev RateMap {m : ℕ} (X : Set (Fin m → ℝ)) (n₁ n₂ : ℕ) :=
  ↥X → (Fin n₁ → ℝ) × (Fin n₂ → ℝ)

/-- Coordinatewise (Hadamard) product `r ⊙ z₀` of a scaling map `r : ↥X → Fin (n₁ + n₂) → ℝ`
with a reference parameter map `z₀ : RateMap X n₁ n₂`. -/
def scaleProduct {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (r : ↥X → Fin (n₁ + n₂) → ℝ) (z₀ : RateMap X n₁ n₂) : RateMap X n₁ n₂ :=
  fun x ↦ (fun i ↦ r x (Fin.castAdd n₂ i) * (z₀ x).1 i,
    fun j ↦ r x (Fin.natAdd n₁ j) * (z₀ x).2 j)

/-- Explicit formula for `scaleProduct` at `x : ↥X`. -/
theorem scaleProduct_def {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (r : ↥X → Fin (n₁ + n₂) → ℝ) (z₀ : RateMap X n₁ n₂) (x : ↥X) :
    scaleProduct r z₀ x =
      (fun i ↦ r x (Fin.castAdd n₂ i) * (z₀ x).1 i,
        fun j ↦ r x (Fin.natAdd n₁ j) * (z₀ x).2 j) := by
  rfl

/-- First block (transmission coordinates) of the Hadamard scaling product `scaleProduct r z₀`. -/
@[simp, grind =]
theorem scaleProduct_fst {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (r : ↥X → Fin (n₁ + n₂) → ℝ) (z₀ : RateMap X n₁ n₂) (x : ↥X) (i : Fin n₁) :
    (scaleProduct r z₀ x).1 i = r x (Fin.castAdd n₂ i) * (z₀ x).1 i := by
  rfl

/-- Second block (removal coordinates) of the Hadamard scaling product `scaleProduct r z₀`. -/
@[simp, grind =]
theorem scaleProduct_snd {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (r : ↥X → Fin (n₁ + n₂) → ℝ) (z₀ : RateMap X n₁ n₂) (x : ↥X) (j : Fin n₂) :
    (scaleProduct r z₀ x).2 j = r x (Fin.natAdd n₁ j) * (z₀ x).2 j := by
  rfl

/-- Scaling by the constant-one map leaves any parameter map unchanged. -/
@[simp, grind =]
theorem scaleProduct_one {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)} (z₀ : RateMap X n₁ n₂) :
    scaleProduct (1 : ↥X → Fin (n₁ + n₂) → ℝ) z₀ = z₀ := by
  ext x i
  · simp
  · simp

/-! ### 2. Strategies, Substrategies, and Coordinate Independence -/

/-- A function `r : ↥X → Fin (n₁ + n₂) → ℝ` is a strategic scale of `y` with respect to `z₀` when
`y` equals the Hadamard product `scaleProduct r z₀`. -/
def IsStrategicScale {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ y : RateMap X n₁ n₂) (r : ↥X → Fin (n₁ + n₂) → ℝ) : Prop :=
  y = scaleProduct r z₀

/-- Characterization of `IsStrategicScale`. -/
theorem isStrategicScale_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ y : RateMap X n₁ n₂) (r : ↥X → Fin (n₁ + n₂) → ℝ) :
    IsStrategicScale z₀ y r ↔ y = scaleProduct r z₀ :=
  Iff.rfl

/-- The constant-one map is a strategic scale of the reference map `z₀` with respect to itself. -/
theorem isStrategicScale_self {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)} (z₀ : RateMap X n₁ n₂) :
    IsStrategicScale z₀ z₀ 1 :=
  (scaleProduct_one z₀).symm

/-- A set `S` of parameter maps is a strategy in target range `P` with respect to reference map
`z₀` iff every element of `S` takes values in `P` and arises from scaling `z₀` by some strategic
scale. -/
def IsStrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)))
    (z₀ : RateMap X n₁ n₂) (S : Set (RateMap X n₁ n₂)) : Prop :=
  (∀ y ∈ S, ∀ x, y x ∈ P) ∧ ∀ y ∈ S, ∃ r, IsStrategicScale z₀ y r

/-- Characterization of `IsStrategy`. -/
theorem isStrategy_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)))
    (z₀ : RateMap X n₁ n₂) (S : Set (RateMap X n₁ n₂)) :
    IsStrategy P z₀ S ↔
      (∀ y ∈ S, ∀ x, y x ∈ P) ∧ ∀ y ∈ S, ∃ r, IsStrategicScale z₀ y r :=
  Iff.rfl

/-- The empty set is always a strategy. -/
theorem isStrategy_empty {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (z₀ : RateMap X n₁ n₂) :
    IsStrategy P z₀ ∅ :=
  ⟨fun _ hy ↦ False.elim hy, fun _ hy ↦ False.elim hy⟩

/-- Every subset of a strategy is itself a strategy. -/
theorem isStrategy_subset {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {S S₀ : Set (RateMap X n₁ n₂)} (hS : IsStrategy P z₀ S) (hsub : S₀ ⊆ S) :
    IsStrategy P z₀ S₀ :=
  ⟨fun y hy ↦ hS.1 y (hsub hy), fun y hy ↦ hS.2 y (hsub hy)⟩

/-- A set `S₀` is a substrategy of `S` when `S₀ ⊆ S`. -/
def IsSubstrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (S₀ S : Set (RateMap X n₁ n₂)) : Prop :=
  S₀ ⊆ S

/-- Characterization of `IsSubstrategy`. -/
theorem isSubstrategy_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (S₀ S : Set (RateMap X n₁ n₂)) :
    IsSubstrategy S₀ S ↔ S₀ ⊆ S :=
  Iff.rfl

/-- A strategic scale `r` is independent of the `i`-th independent coordinate on `X` if `r x = r x'`
whenever `x` and `x'` agree on all coordinates other than `i`. -/
def IndepOfCoord {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (i : Fin m) (r : ↥X → Fin (n₁ + n₂) → ℝ) : Prop :=
  ∀ x x' : ↥X, (∀ j : Fin m, j ≠ i → x.1 j = x'.1 j) → r x = r x'

/-- Characterization of `IndepOfCoord`. -/
theorem indepOfCoord_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (i : Fin m) (r : ↥X → Fin (n₁ + n₂) → ℝ) :
    IndepOfCoord i r ↔ ∀ x x' : ↥X, (∀ j : Fin m, j ≠ i → x.1 j = x'.1 j) → r x = r x' :=
  Iff.rfl

/-- A substrategy `S₀` is horizontal with respect to coordinate `xᵢ` relative to `z₀` iff every
element `y ∈ S₀` admits a strategic scale independent of `xᵢ`. -/
def IsHorizontalWrt {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) (i : Fin m) : Prop :=
  ∀ y ∈ S₀, ∃ r, IsStrategicScale z₀ y r ∧ IndepOfCoord i r

/-- Characterization of `IsHorizontalWrt`. -/
theorem isHorizontalWrt_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) (i : Fin m) :
    IsHorizontalWrt z₀ S₀ i ↔ ∀ y ∈ S₀, ∃ r, IsStrategicScale z₀ y r ∧ IndepOfCoord i r :=
  Iff.rfl

/-- A substrategy `S₀` is `xᵢ`-based relative to `z₀` iff it is not horizontal with respect to
coordinate `xᵢ`. -/
def IsCoordBased {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) (i : Fin m) : Prop :=
  ¬ IsHorizontalWrt z₀ S₀ i

/-- Characterization of `IsCoordBased`. -/
theorem isCoordBased_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) (i : Fin m) :
    IsCoordBased z₀ S₀ i ↔ ¬ IsHorizontalWrt z₀ S₀ i :=
  Iff.rfl

/-- A substrategy `S₀` is horizontal relative to `z₀` iff it is horizontal with respect to every
coordinate `xᵢ`. -/
def IsHorizontal {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) : Prop :=
  ∀ i : Fin m, IsHorizontalWrt z₀ S₀ i

/-- Characterization of `IsHorizontal`. -/
theorem isHorizontal_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) :
    IsHorizontal z₀ S₀ ↔ ∀ i : Fin m, IsHorizontalWrt z₀ S₀ i :=
  Iff.rfl

/-- The empty substrategy is vacuously horizontal with respect to any coordinate. -/
theorem isHorizontalWrt_empty {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (i : Fin m) :
    IsHorizontalWrt z₀ ∅ i :=
  fun _ hy ↦ False.elim hy

/-- Every subset of a substrategy horizontal with respect to `xᵢ` is also horizontal with respect
to `xᵢ`. -/
theorem isHorizontalWrt_subset {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ : RateMap X n₁ n₂} {S₀ S₁ : Set (RateMap X n₁ n₂)} {i : Fin m}
    (hS : IsHorizontalWrt z₀ S₁ i) (hsub : S₀ ⊆ S₁) :
    IsHorizontalWrt z₀ S₀ i :=
  fun y hy ↦ hS y (hsub hy)

/-- Every subset of a horizontal substrategy is horizontal. -/
theorem isHorizontal_subset {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ : RateMap X n₁ n₂} {S₀ S₁ : Set (RateMap X n₁ n₂)}
    (hS : IsHorizontal z₀ S₁) (hsub : S₀ ⊆ S₁) :
    IsHorizontal z₀ S₀ :=
  fun i ↦ isHorizontalWrt_subset (hS i) hsub

/-- Existential characterization of `IsCoordBased`: `S₀` is `xᵢ`-based iff some element `y ∈ S₀`
has no strategic scale independent of `xᵢ`. -/
theorem isCoordBased_iff_exists {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) (S₀ : Set (RateMap X n₁ n₂)) (i : Fin m) :
    IsCoordBased z₀ S₀ i ↔ ∃ y ∈ S₀, ∀ r, IsStrategicScale z₀ y r → ¬ IndepOfCoord i r := by
  rw [isCoordBased_iff, isHorizontalWrt_iff]
  push Not
  rfl

/-- Arbitrary unions of strategies with respect to `z₀` are strategies with respect to `z₀`. -/
theorem isStrategy_sUnion {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {ℱ : Set (Set (RateMap X n₁ n₂))} (hℱ : ∀ S ∈ ℱ, IsStrategy P z₀ S) :
    IsStrategy P z₀ (⋃₀ ℱ) := by
  refine ⟨fun y hy x ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hy with ⟨S, hS, hyS⟩
    exact (hℱ S hS).1 y hyS x
  · rcases hy with ⟨S, hS, hyS⟩
    exact (hℱ S hS).2 y hyS

/-- Indexed unions of strategies with respect to `z₀` are strategies with respect to `z₀`. -/
theorem isStrategy_iUnion {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {ι : Sort*} {S : ι → Set (RateMap X n₁ n₂)} (hS : ∀ j, IsStrategy P z₀ (S j)) :
    IsStrategy P z₀ (⋃ j, S j) :=
  isStrategy_sUnion (forall_mem_range.mpr hS)

/-- The largest strategy with respect to `z₀` in target range `P`, defined as the union of all
strategies in `P` relative to `z₀`. -/
def largestStrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (z₀ : RateMap X n₁ n₂) :
    Set (RateMap X n₁ n₂) :=
  ⋃₀ { S | IsStrategy P z₀ S }

/-- Explicit definition of `largestStrategy`. -/
theorem largestStrategy_def {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (z₀ : RateMap X n₁ n₂) :
    largestStrategy P z₀ = ⋃₀ { S | IsStrategy P z₀ S } := by
  rfl

/-- The largest strategy `largestStrategy P z₀` is itself a strategy. -/
theorem isStrategy_largestStrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂} :
    IsStrategy P z₀ (largestStrategy P z₀) :=
  isStrategy_sUnion fun _ hS ↦ hS

/-- A parameter map `y` belongs to `largestStrategy P z₀` iff `y` takes values in `P` and admits a
strategic scale with respect to `z₀`. -/
theorem mem_largestStrategy_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ y : RateMap X n₁ n₂} :
    y ∈ largestStrategy P z₀ ↔ (∀ x, y x ∈ P) ∧ ∃ r, IsStrategicScale z₀ y r := by
  refine ⟨fun hy ↦ ⟨isStrategy_largestStrategy.1 y hy, isStrategy_largestStrategy.2 y hy⟩, ?_⟩
  rintro ⟨hP, r, hr⟩
  refine mem_sUnion_of_mem (mem_singleton y) ?_
  refine ⟨fun _ hz ↦ ?_, fun _ hz ↦ ?_⟩
  · rw [mem_singleton_iff.mp hz]
    exact hP
  · rw [mem_singleton_iff.mp hz]
    exact ⟨r, hr⟩

/-- A set `S` is a strategy in `P` with respect to `z₀` iff `S` is a subset of
`largestStrategy P z₀`. -/
theorem isStrategy_iff_subset_largestStrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {S : Set (RateMap X n₁ n₂)} :
    IsStrategy P z₀ S ↔ S ⊆ largestStrategy P z₀ :=
  ⟨fun hS _ hy ↦ mem_sUnion_of_mem hy hS,
   fun hsub ↦ isStrategy_subset isStrategy_largestStrategy hsub⟩

/-! ### 3. Uniqueness of Strategic Scales and Nonvanishing Conditions -/

/-- A reference parameter map `z₀` avoids the zero vector everywhere if `z₀ x ≠ 0` for all
`x : ↥X`. -/
def NonZeroVectorEverywhere {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) : Prop :=
  ∀ x : ↥X, z₀ x ≠ 0

/-- Characterization of `NonZeroVectorEverywhere`. -/
theorem nonZeroVectorEverywhere_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) :
    NonZeroVectorEverywhere z₀ ↔ ∀ x : ↥X, z₀ x ≠ 0 := by
  rfl

/-- A reference parameter map `z₀` is componentwise nonzero if every transmission and removal
coordinate of `z₀ x` is nonzero for every `x : ↥X`. -/
def ComponentwiseNonzero {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) : Prop :=
  (∀ x i, (z₀ x).1 i ≠ 0) ∧ (∀ x j, (z₀ x).2 j ≠ 0)

/-- Characterization of `ComponentwiseNonzero`. -/
theorem componentwiseNonzero_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ : RateMap X n₁ n₂) :
    ComponentwiseNonzero z₀ ↔ (∀ x i, (z₀ x).1 i ≠ 0) ∧ (∀ x j, (z₀ x).2 j ≠ 0) := by
  rfl

/-- In positive total parameter dimension `0 < n₁ + n₂`, componentwise nonvanishing implies
avoiding the zero vector everywhere. -/
theorem componentwiseNonzero_imp_nonZeroVector {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ : RateMap X n₁ n₂} (hdim : 0 < n₁ + n₂) (hcnz : ComponentwiseNonzero z₀) :
    NonZeroVectorEverywhere z₀ := by
  intro x hx
  rcases Nat.add_pos_iff_pos_or_pos.mp hdim with hn₁ | hn₂
  · exact hcnz.1 x ⟨0, hn₁⟩ (by simp [hx])
  · exact hcnz.2 x ⟨0, hn₂⟩ (by simp [hx])

/-- Sharp uniqueness of strategic scales: when `z₀` is componentwise nonzero, every element of the
largest strategy `largestStrategy P z₀` has a unique strategic scale. -/
theorem existsUnique_strategicScale_of_componentwiseNonzero {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    (hcnz : ComponentwiseNonzero z₀) :
    ∀ y ∈ largestStrategy P z₀, ∃! r, IsStrategicScale z₀ y r := by
  intro y hy
  rcases (mem_largestStrategy_iff.mp hy).2 with ⟨r, hr⟩
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  have hprod : scaleProduct r' z₀ = scaleProduct r z₀ := hr'.symm.trans hr
  ext x k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hmul : r' x (Fin.castAdd n₂ i) * (z₀ x).1 i = r x (Fin.castAdd n₂ i) * (z₀ x).1 i := by
      simpa [scaleProduct_fst] using congrFun (congrArg Prod.fst (congrFun hprod x)) i
    exact mul_right_cancel₀ (hcnz.1 x i) hmul
  · have hmul : r' x (Fin.natAdd n₁ j) * (z₀ x).2 j = r x (Fin.natAdd n₁ j) * (z₀ x).2 j := by
      simpa [scaleProduct_snd] using congrFun (congrArg Prod.snd (congrFun hprod x)) j
    exact mul_right_cancel₀ (hcnz.2 x j) hmul

/-- When the total parameter dimension `n₁ + n₂ = 1`, avoiding the zero vector everywhere is
equivalent to componentwise nonvanishing, so strategic scales are unique. -/
theorem existsUnique_strategicScale_of_nonZeroVector_dim_one {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    (hdim : n₁ + n₂ = 1) (hnz : NonZeroVectorEverywhere z₀) :
    ∀ y ∈ largestStrategy P z₀, ∃! r, IsStrategicScale z₀ y r := by
  refine existsUnique_strategicScale_of_componentwiseNonzero ⟨fun x i hi ↦ ?_, fun x j hj ↦ ?_⟩
  · have hn₁ : n₁ = 1 := by
      have : 0 < n₁ := i.pos
      omega
    have hn₂ : n₂ = 0 := by omega
    apply hnz x
    ext k
    · have hk : k = i := Fin.ext (by omega)
      simpa [hk] using hi
    · exact (Fin.cast hn₂ ‹Fin n₂›).elim0
  · have hn₂ : n₂ = 1 := by
      have : 0 < n₂ := j.pos
      omega
    have hn₁ : n₁ = 0 := by omega
    apply hnz x
    ext k
    · exact (Fin.cast hn₁ ‹Fin n₁›).elim0
    · have hk : k = j := Fin.ext (by omega)
      simpa [hk] using hj

/-- If `z₀` itself admits a unique strategic scale with respect to `z₀`, then `z₀` must be
componentwise nonzero. -/
theorem componentwiseNonzero_of_existsUnique_self {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ : RateMap X n₁ n₂} (huniq : ∃! r, IsStrategicScale z₀ z₀ r) :
    ComponentwiseNonzero z₀ := by
  classical
  rcases huniq with ⟨r₀, _, hr₀⟩
  have h1 : (1 : ↥X → Fin (n₁ + n₂) → ℝ) = r₀ := hr₀ 1 (isStrategicScale_self z₀)
  refine ⟨fun x i hi ↦ ?_, fun x j hj ↦ ?_⟩
  · let r' : ↥X → Fin (n₁ + n₂) → ℝ :=
      fun y k ↦ if y = x ∧ k = Fin.castAdd n₂ i then 0 else 1
    have hscale : IsStrategicScale z₀ z₀ r' := by
      rw [isStrategicScale_iff]
      ext y a
      · simp only [scaleProduct_fst, r']
        split_ifs with h
        · have ha : a = i := Fin.ext (by
            have hv := congrArg Fin.val h.2
            simp only [Fin.val_castAdd] at hv
            exact hv)
          simp [h.1, ha, hi]
        · simp
      · simp only [scaleProduct_snd, r']
        split_ifs with h
        · exfalso
          have hv := congrArg Fin.val h.2
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        · simp
    have hr' : r' = r₀ := hr₀ r' hscale
    have hcontra : r' x (Fin.castAdd n₂ i) = (1 : ↥X → Fin (n₁ + n₂) → ℝ) x (Fin.castAdd n₂ i) :=
      congrFun (congrFun (hr'.trans h1.symm) x) (Fin.castAdd n₂ i)
    simp [r'] at hcontra
  · let r' : ↥X → Fin (n₁ + n₂) → ℝ :=
      fun y k ↦ if y = x ∧ k = Fin.natAdd n₁ j then 0 else 1
    have hscale : IsStrategicScale z₀ z₀ r' := by
      rw [isStrategicScale_iff]
      ext y a
      · simp only [scaleProduct_fst, r']
        split_ifs with h
        · exfalso
          have hv := congrArg Fin.val h.2
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        · simp
      · simp only [scaleProduct_snd, r']
        split_ifs with h
        · have ha : a = j := Fin.ext (by
            have hv := congrArg Fin.val h.2
            simp only [Fin.val_natAdd] at hv
            omega)
          simp [h.1, ha, hj]
        · simp
    have hr' : r' = r₀ := hr₀ r' hscale
    have hcontra : r' x (Fin.natAdd n₁ j) = (1 : ↥X → Fin (n₁ + n₂) → ℝ) x (Fin.natAdd n₁ j) :=
      congrFun (congrFun (hr'.trans h1.symm) x) (Fin.natAdd n₁ j)
    simp [r'] at hcontra

/-- Necessity converse for uniqueness: if `z₀` maps `X` into `P` and every member of
`largestStrategy P z₀` has a unique strategic scale, then `z₀` must be componentwise nonzero. -/
theorem componentwiseNonzero_of_forall_existsUnique {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    (hz₀ : ∀ x, z₀ x ∈ P)
    (huniq : ∀ y ∈ largestStrategy P z₀, ∃! r, IsStrategicScale z₀ y r) :
    ComponentwiseNonzero z₀ :=
  componentwiseNonzero_of_existsUnique_self
    (huniq z₀ (mem_largestStrategy_iff.mpr ⟨hz₀, 1, isStrategicScale_self z₀⟩))

/-- Counterexample showing `NonZeroVectorEverywhere` does not imply `ComponentwiseNonzero` when
`X` is nonempty and `n₁ + n₂ ≥ 2`. -/
theorem nonZeroVectorEverywhere_not_imp_componentwiseNonzero {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (hX : X.Nonempty) (hdim : 2 ≤ n₁ + n₂) :
    ∃ z₀ : RateMap X n₁ n₂, NonZeroVectorEverywhere z₀ ∧ ¬ ComponentwiseNonzero z₀ := by
  rcases hX with ⟨x₀, hx₀⟩
  by_cases hn₁ : 0 < n₁
  · refine ⟨fun _ ↦ (fun i ↦ if i.1 = 0 then 1 else 0, fun _ ↦ 0), fun x hx ↦ ?_, fun hcnz ↦ ?_⟩
    · have h0 := congrFun (congrArg Prod.fst hx) ⟨0, hn₁⟩
      simp at h0
    · by_cases hn₂ : 0 < n₂
      · exact hcnz.2 ⟨x₀, hx₀⟩ ⟨0, hn₂⟩ rfl
      · have hn₁' : 1 < n₁ := by omega
        exact hcnz.1 ⟨x₀, hx₀⟩ ⟨1, hn₁'⟩ rfl
  · have hn₁0 : n₁ = 0 := by omega
    have hn₂ : 1 < n₂ := by omega
    refine ⟨fun _ ↦ (fun i ↦ (Fin.cast hn₁0 i).elim0, fun j ↦ if j.1 = 0 then 1 else 0),
      fun x hx ↦ ?_, fun hcnz ↦ ?_⟩
    · have h0 := congrFun (congrArg Prod.snd hx) ⟨0, by omega⟩
      simp at h0
    · exact hcnz.2 ⟨x₀, hx₀⟩ ⟨1, hn₂⟩ rfl

/-- Counterexample to uniqueness under `NonZeroVectorEverywhere` alone when `X` is nonempty and
`n₁ + n₂ ≥ 2`: there exists a map `z₀` avoiding `0` everywhere such that `z₀` belongs to
`largestStrategy univ z₀` yet has non-unique strategic scales. -/
theorem exists_nonZeroVectorEverywhere_not_existsUnique_strategicScale {m n₁ n₂ : ℕ}
    {X : Set (Fin m → ℝ)} (hX : X.Nonempty) (hdim : 2 ≤ n₁ + n₂) :
    ∃ z₀ : RateMap X n₁ n₂, NonZeroVectorEverywhere z₀ ∧ z₀ ∈ largestStrategy univ z₀ ∧
      ¬ ∃! r, IsStrategicScale z₀ z₀ r := by
  rcases nonZeroVectorEverywhere_not_imp_componentwiseNonzero hX hdim with ⟨z₀, hnz, hncnz⟩
  refine ⟨z₀, hnz, mem_largestStrategy_iff.mpr ⟨fun _ ↦ mem_univ _, 1, isStrategicScale_self z₀⟩,
    fun huniq ↦ hncnz (componentwiseNonzero_of_existsUnique_self huniq)⟩

/-! ### 4. Strategic Scale Map and Predicate Substrategies -/

/-- Canonical strategic scale `strategicScale z₀ y` of `y` with respect to `z₀`, defined by
coordinatewise division `(y x).1 i / (z₀ x).1 i` on the first `n₁` indices and
`(y x).2 j / (z₀ x).2 j` on the remaining `n₂` indices. -/
def strategicScale {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ y : RateMap X n₁ n₂) : ↥X → Fin (n₁ + n₂) → ℝ :=
  fun x ↦ Fin.append (fun i ↦ (y x).1 i / (z₀ x).1 i) (fun j ↦ (y x).2 j / (z₀ x).2 j)

/-- First block (transmission indices) of `strategicScale z₀ y`. -/
@[simp, grind =]
theorem strategicScale_fst {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ y : RateMap X n₁ n₂) (x : ↥X) (i : Fin n₁) :
    strategicScale z₀ y x (Fin.castAdd n₂ i) = (y x).1 i / (z₀ x).1 i :=
  Fin.append_left _ _ i

/-- Second block (removal indices) of `strategicScale z₀ y`. -/
@[simp, grind =]
theorem strategicScale_snd {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (z₀ y : RateMap X n₁ n₂) (x : ↥X) (j : Fin n₂) :
    strategicScale z₀ y x (Fin.natAdd n₁ j) = (y x).2 j / (z₀ x).2 j :=
  Fin.append_right _ _ j

/-- When `z₀` is componentwise nonzero, any strategic scale `r` of `y` with respect to `z₀`
equals `strategicScale z₀ y`. -/
theorem strategicScale_eq {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ y : RateMap X n₁ n₂} {r : ↥X → Fin (n₁ + n₂) → ℝ}
    (hcnz : ComponentwiseNonzero z₀) (hr : IsStrategicScale z₀ y r) :
    strategicScale z₀ y = r := by
  ext x k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [strategicScale_fst, hr, scaleProduct_fst, mul_div_cancel_right₀ _ (hcnz.1 x i)]
  · rw [strategicScale_snd, hr, scaleProduct_snd, mul_div_cancel_right₀ _ (hcnz.2 x j)]

/-- Under `ComponentwiseNonzero z₀`, if `y` admits a strategic scale with respect to `z₀`, then
`strategicScale z₀ y` is a strategic scale of `y`. -/
theorem strategicScale_spec {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ y : RateMap X n₁ n₂}
    (hcnz : ComponentwiseNonzero z₀) (hr : ∃ r, IsStrategicScale z₀ y r) :
    IsStrategicScale z₀ y (strategicScale z₀ y) := by
  rcases hr with ⟨r, hr⟩
  rw [strategicScale_eq hcnz hr]
  exact hr

/-- Under `ComponentwiseNonzero z₀`, `strategicScale z₀ y` is always a strategic scale of `y`
with respect to `z₀`. -/
theorem isStrategicScale_strategicScale {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ y : RateMap X n₁ n₂} (hcnz : ComponentwiseNonzero z₀) :
    IsStrategicScale z₀ y (strategicScale z₀ y) := by
  rw [isStrategicScale_iff]
  ext x i
  · simp [div_mul_cancel₀ _ (hcnz.1 x i)]
  · simp [div_mul_cancel₀ _ (hcnz.2 x i)]

/-- Under `ComponentwiseNonzero z₀`, a substrategy `S₀` whose elements admit strategic scales is
horizontal with respect to `xᵢ` iff `strategicScale z₀ y` is independent of `xᵢ` for every
`y ∈ S₀`. -/
theorem isHorizontalWrt_iff_strategicScale {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {z₀ : RateMap X n₁ n₂} {S₀ : Set (RateMap X n₁ n₂)} {i : Fin m}
    (hcnz : ComponentwiseNonzero z₀) (hscale : ∀ y ∈ S₀, ∃ r, IsStrategicScale z₀ y r) :
    IsHorizontalWrt z₀ S₀ i ↔ ∀ y ∈ S₀, IndepOfCoord i (strategicScale z₀ y) := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · rcases h y hy with ⟨r, hr, hind⟩
    rwa [strategicScale_eq hcnz hr]
  · exact ⟨strategicScale z₀ y, strategicScale_spec hcnz (hscale y hy), h y hy⟩

/-- Under `ComponentwiseNonzero z₀`, a substrategy `S₀` that is a strategy in `P` is horizontal
with respect to `xᵢ` iff `strategicScale z₀ y` is independent of `xᵢ` for every `y ∈ S₀`. -/
theorem isHorizontalWrt_iff_strategicScale_of_isStrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {S₀ : Set (RateMap X n₁ n₂)} {i : Fin m}
    (hcnz : ComponentwiseNonzero z₀) (hS : IsStrategy P z₀ S₀) :
    IsHorizontalWrt z₀ S₀ i ↔ ∀ y ∈ S₀, IndepOfCoord i (strategicScale z₀ y) :=
  isHorizontalWrt_iff_strategicScale hcnz hS.2

/-- Substrategy of `S` cut out by a predicate `Q` on the canonical strategic scale
`strategicScale z₀ y`. -/
def predicateSubstrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (S : Set (RateMap X n₁ n₂)) (z₀ : RateMap X n₁ n₂)
    (Q : (↥X → Fin (n₁ + n₂) → ℝ) → Prop) : Set (RateMap X n₁ n₂) :=
  { y ∈ S | Q (strategicScale z₀ y) }

/-- Membership characterization for `predicateSubstrategy`. -/
@[simp, grind =]
theorem mem_predicateSubstrategy_iff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {S : Set (RateMap X n₁ n₂)} {z₀ y : RateMap X n₁ n₂}
    {Q : (↥X → Fin (n₁ + n₂) → ℝ) → Prop} :
    y ∈ predicateSubstrategy S z₀ Q ↔ y ∈ S ∧ Q (strategicScale z₀ y) :=
  Iff.rfl

/-- Every predicate substrategy of `S` is a subset of `S`. -/
theorem predicateSubstrategy_subset {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (S : Set (RateMap X n₁ n₂)) (z₀ : RateMap X n₁ n₂)
    (Q : (↥X → Fin (n₁ + n₂) → ℝ) → Prop) :
    predicateSubstrategy S z₀ Q ⊆ S :=
  fun _ hy ↦ hy.1

/-- Properties of predicate substrategies: given `ComponentwiseNonzero z₀`, a strategy `S`, and
predicates `Q₁ → Q₂`, the cut-out sets `S₁`, `S₂`, and `S₃` (for `Q₁`, `Q₂`, and `¬ Q₁`) are
strategies with `S₁ ⊆ S₂`, `S₃ = S \ S₁`, and every `y ∈ S₁` has `strategicScale z₀ y` as its
unique strategic scale. -/
theorem predicateSubstrategies_props {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {S : Set (RateMap X n₁ n₂)} {Q₁ Q₂ : (↥X → Fin (n₁ + n₂) → ℝ) → Prop}
    (hcnz : ComponentwiseNonzero z₀) (hS : IsStrategy P z₀ S) (himp : ∀ r, Q₁ r → Q₂ r) :
    let S₁ := predicateSubstrategy S z₀ Q₁
    let S₂ := predicateSubstrategy S z₀ Q₂
    let S₃ := predicateSubstrategy S z₀ (fun r ↦ ¬ Q₁ r)
    IsStrategy P z₀ S₁ ∧ IsStrategy P z₀ S₂ ∧ IsStrategy P z₀ S₃ ∧
      S₁ ⊆ S₂ ∧ S₃ = S \ S₁ ∧
      ∀ y ∈ S₁, IsStrategicScale z₀ y (strategicScale z₀ y) ∧
        ∃! r, IsStrategicScale z₀ y r := by
  refine ⟨isStrategy_subset hS (predicateSubstrategy_subset S z₀ Q₁),
    isStrategy_subset hS (predicateSubstrategy_subset S z₀ Q₂),
    isStrategy_subset hS (predicateSubstrategy_subset S z₀ (fun r ↦ ¬ Q₁ r)),
    fun _ ⟨hyS, hQ₁⟩ ↦ ⟨hyS, himp _ hQ₁⟩, ?_, fun y hy ↦ ?_⟩
  · ext y
    simp only [mem_predicateSubstrategy_iff, mem_sdiff]
    tauto
  · have hscale : IsStrategicScale z₀ y (strategicScale z₀ y) :=
      strategicScale_spec hcnz (hS.2 y hy.1)
    exact ⟨hscale, strategicScale z₀ y, hscale, fun r hr ↦ (strategicScale_eq hcnz hr).symm⟩

/-- In the largest strategy `largestStrategy P z₀`, the substrategy selected by
`fun r ↦ ¬ IndepOfCoord i r` is the set-theoretic complement of the substrategy selected by
`IndepOfCoord i`. -/
theorem largestStrategy_coordBased_eq_diff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (z₀ : RateMap X n₁ n₂) (i : Fin m) :
    predicateSubstrategy (largestStrategy P z₀) z₀ (fun r ↦ ¬ IndepOfCoord i r) =
      largestStrategy P z₀ \
        predicateSubstrategy (largestStrategy P z₀) z₀ (IndepOfCoord i) := by
  ext y
  simp only [mem_predicateSubstrategy_iff, mem_sdiff]
  tauto

/-- Symmetrically, the `IndepOfCoord i` substrategy of `largestStrategy P z₀` is the
set-theoretic complement of the `fun r ↦ ¬ IndepOfCoord i r` substrategy. -/
theorem largestStrategy_horizontalWrt_eq_diff {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (z₀ : RateMap X n₁ n₂) (i : Fin m) :
    predicateSubstrategy (largestStrategy P z₀) z₀ (IndepOfCoord i) =
      largestStrategy P z₀ \
        predicateSubstrategy (largestStrategy P z₀) z₀ (fun r ↦ ¬ IndepOfCoord i r) := by
  ext y
  simp only [mem_predicateSubstrategy_iff, mem_sdiff]
  tauto

/-- Under `ComponentwiseNonzero z₀`, the `IndepOfCoord i` predicate substrategy of
`largestStrategy P z₀` is horizontal with respect to coordinate `xᵢ`. -/
theorem isHorizontalWrt_largestStrategy_predicateSubstrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) {z₀ : RateMap X n₁ n₂} (i : Fin m)
    (hcnz : ComponentwiseNonzero z₀) :
    IsHorizontalWrt z₀ (predicateSubstrategy (largestStrategy P z₀) z₀ (IndepOfCoord i)) i := by
  have hS :
      IsStrategy P z₀ (predicateSubstrategy (largestStrategy P z₀) z₀ (IndepOfCoord i)) :=
    isStrategy_subset isStrategy_largestStrategy
      (predicateSubstrategy_subset (largestStrategy P z₀) z₀ (IndepOfCoord i))
  exact (isHorizontalWrt_iff_strategicScale_of_isStrategy hcnz hS).mpr fun _ hy ↦ hy.2

/-- Under `ComponentwiseNonzero z₀`, the `IndepOfCoord i` predicate substrategy
`predicateSubstrategy (largestStrategy P z₀) z₀ (IndepOfCoord i)` contains every
horizontal-with-respect-to-`xᵢ` strategy in `P`. -/
theorem subset_predicateSubstrategy_indepOfCoord_of_isHorizontalWrt {m n₁ n₂ : ℕ}
    {X : Set (Fin m → ℝ)} {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ : RateMap X n₁ n₂}
    {S₀ : Set (RateMap X n₁ n₂)} {i : Fin m}
    (hcnz : ComponentwiseNonzero z₀) (hS : IsStrategy P z₀ S₀)
    (hhor : IsHorizontalWrt z₀ S₀ i) :
    S₀ ⊆ predicateSubstrategy (largestStrategy P z₀) z₀ (IndepOfCoord i) := by
  intro y hy
  refine ⟨isStrategy_iff_subset_largestStrategy.mp hS hy, ?_⟩
  exact (isHorizontalWrt_iff_strategicScale_of_isStrategy hcnz hS).mp hhor y hy

/-- Under `ComponentwiseNonzero z₀`, a singleton `{y}` inside `largestStrategy P z₀` is
`xᵢ`-based iff `y` belongs to the `¬ IndepOfCoord i` predicate substrategy of
`largestStrategy P z₀`. -/
theorem isCoordBased_singleton_iff_mem_predicateSubstrategy {m n₁ n₂ : ℕ} {X : Set (Fin m → ℝ)}
    {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {z₀ y : RateMap X n₁ n₂} {i : Fin m}
    (hcnz : ComponentwiseNonzero z₀) (hy : y ∈ largestStrategy P z₀) :
    IsCoordBased z₀ {y} i ↔
      y ∈ predicateSubstrategy (largestStrategy P z₀) z₀ (fun r ↦ ¬ IndepOfCoord i r) := by
  have hS : IsStrategy P z₀ {y} :=
    isStrategy_iff_subset_largestStrategy.mpr (singleton_subset_iff.mpr hy)
  rw [isCoordBased_iff, isHorizontalWrt_iff_strategicScale_of_isStrategy hcnz hS]
  simp [hy]

end Papers.arxiv_2312_01517
