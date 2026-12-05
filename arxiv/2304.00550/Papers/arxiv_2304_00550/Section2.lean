module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00550.FermatTorricelli

/-!
# The Fermat--Torricelli Problem and Solving Methods

Paper-level recalls of the Section 2 definitions, Durier--Michelot characterizations, and collinear
results from `main.tex` (`arXiv:2304.00550v1`), grounded on
`PaperLib.Geometry.FermatTorricelli.Basic` under standard Lean axioms.

## Source correspondence (`main.tex`, Section 2)

* Def. 2.1 (`main.tex:78-80`): `ftObjective`, `ftSet`, `ftFinset`.
* Prop. 2.2 (`main.tex:84-86`): `fermatTorricelliSet_nonempty_isCompact_convex`,
  `fermatTorricelliFinset_nonempty_isCompact_convex`.
* Def. 2.3 (`main.tex:94-96`): `IsNorming`.
* Thm. 2.4 (`\label{thm:ftpoint}`, `main.tex:106-108`):
  `mem_fermatTorricelliSet_iff_exists_norming_functional`,
  `mem_fermatTorricelliFinset_iff_exists_norming_functional`.
* Def. 2.5 (`main.tex:116-118`): `ftCone`, `ftCone_eq_sub`.
* Thm. 2.6 (`\label{thm:ftlocus}`, `main.tex:124-126`):
  `fermatTorricelliSet_eq_iInter_fermatCone_of_mem`,
  `fermatTorricelliFinset_eq_biInter_fermatCone_of_mem`.
* Rem. 2.7 (`main.tex:136-138`): `fermatTorricelli_iInter_fermatCone_independent`.
* Prop. 2.8 (`\label{thm:oddset}`, `main.tex:142-144`):
  `fermatTorricelliSet_odd_collinear_eq_median`,
  `fermatTorricelliSet_even_collinear_eq_segment_of_strictConvex`,
  `exists_even_collinear_fermatTorricelliSet_ne_segment` (counterexample in `Fin 2 → ℝ` with the
  supremum norm refuting the unqualified even-collinear segment claim).
-/

public section

open scoped Pointwise
namespace Papers.arxiv_2304_00550
open NormedSpace

/-! ### Objective, Locus, and Basic Topological Properties -/

/-- The Fermat--Torricelli objective `x ↦ ∑ i, ‖x - p i‖` of a finite family `p : ι → X`. -/
abbrev ftObjective {X : Type*} [SeminormedAddCommGroup X] {ι : Type*} [Fintype ι]
    (p : ι → X) : X → ℝ :=
  fermatTorricelliObjective p

/-- The Fermat--Torricelli solution locus `ft(p)` of a finite family `p : ι → X`. -/
abbrev ftSet {X : Type*} [SeminormedAddCommGroup X] {ι : Type*} [Fintype ι]
    (p : ι → X) : Set X :=
  fermatTorricelliSet p

/-- The Fermat--Torricelli solution locus `ft(A)` of a finite set `A : Finset X`. -/
abbrev ftFinset {X : Type*} [SeminormedAddCommGroup X] (A : Finset X) : Set X :=
  fermatTorricelliFinset A

/-- In a finite-dimensional real normed space, the Fermat--Torricelli locus of a nonempty finite
family `p : ι → X` is nonempty, compact, and convex. -/
theorem fermatTorricelliSet_nonempty_isCompact_convex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → X) :
    (fermatTorricelliSet p).Nonempty ∧ IsCompact (fermatTorricelliSet p) ∧
      Convex ℝ (fermatTorricelliSet p) :=
  ⟨fermatTorricelliSet_nonempty p, isCompact_fermatTorricelliSet p,
    convex_fermatTorricelliSet p⟩

/-- In a finite-dimensional real normed space, the Fermat--Torricelli locus of a nonempty finite
set `A : Finset X` is nonempty, compact, and convex. -/
theorem fermatTorricelliFinset_nonempty_isCompact_convex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Finset X} (hA : A.Nonempty) :
    (fermatTorricelliFinset A).Nonempty ∧ IsCompact (fermatTorricelliFinset A) ∧
      Convex ℝ (fermatTorricelliFinset A) :=
  ⟨fermatTorricelliFinset_nonempty A, isCompact_fermatTorricelliFinset hA,
    convex_fermatTorricelliFinset A⟩

/-! ### Norming Functionals, Fermat Cones, and Durier--Michelot Characterizations -/

/-- A continuous linear functional `φ : StrongDual ℝ X` is norming for `x : X` when `‖φ‖ = 1`
and `φ x = ‖x‖`. -/
abbrev IsNorming {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : StrongDual ℝ X) (x : X) : Prop :=
  IsNormingFunctional φ x

/-- Durier--Michelot point criterion for a finite family `p : ι → X` at a point `x₀` distinct from
all anchors `p i`. -/
theorem mem_fermatTorricelliSet_iff_exists_norming_functional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X} (hx₀ : ∀ i, x₀ ≠ p i) :
    x₀ ∈ fermatTorricelliSet p ↔
      ∃ φ : ι → StrongDual ℝ X,
        (∀ i, IsNormingFunctional (φ i) (p i - x₀)) ∧ ∑ i, φ i = 0 :=
  mem_fermatTorricelliSet_iff_exists_norming hx₀

/-- Durier--Michelot point criterion for a finite set `A : Finset X` at a point `x₀ ∉ A`. -/
theorem mem_fermatTorricelliFinset_iff_exists_norming_functional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Finset X} {x₀ : X} (hx₀ : x₀ ∉ A) :
    x₀ ∈ fermatTorricelliFinset A ↔
      ∃ φ : X → StrongDual ℝ X,
        (∀ a ∈ A, IsNormingFunctional (φ a) (a - x₀)) ∧ ∑ a ∈ A, φ a = 0 :=
  mem_fermatTorricelliFinset_iff_exists_norming hx₀

/-- The Fermat cone `C(x, φ) = x - {a | φ a = ‖a‖}` associated with `x : X` and
`φ : StrongDual ℝ X`. -/
abbrev ftCone {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (φ : StrongDual ℝ X) : Set X :=
  fermatCone x φ

/-- Set-difference form `C(x, φ) = {x} - {a | φ a = ‖a‖}` of the Fermat cone. -/
theorem ftCone_eq_sub {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (φ : StrongDual ℝ X) :
    ftCone x φ = ({x} : Set X) - {a : X | φ a = ‖a‖} :=
  fermatCone_eq_sub x φ

/-- Durier--Michelot cone-locus representation for a finite family `p : ι → X`. -/
theorem fermatTorricelliSet_eq_iInter_fermatCone_of_mem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X} {φ : ι → StrongDual ℝ X}
    (hx₀ : x₀ ∈ fermatTorricelliSet p)
    (hφ : ∀ i, IsNormingFunctional (φ i) (p i - x₀)) (hsum : ∑ i, φ i = 0) :
    fermatTorricelliSet p = ⋂ i, fermatCone (p i) (φ i) :=
  fermatTorricelliSet_eq_iInter_fermatCone hx₀ hφ hsum

/-- Durier--Michelot cone-locus representation for a finite set `A : Finset X`. -/
theorem fermatTorricelliFinset_eq_biInter_fermatCone_of_mem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Finset X} {x₀ : X} {φ : X → StrongDual ℝ X}
    (hx₀ : x₀ ∈ fermatTorricelliFinset A)
    (hφ : ∀ a ∈ A, IsNormingFunctional (φ a) (a - x₀)) (hsum : ∑ a ∈ A, φ a = 0) :
    fermatTorricelliFinset A = ⋂ a ∈ A, fermatCone a (φ a) :=
  fermatTorricelliFinset_eq_biInter_fermatCone hx₀ hφ hsum

/-- The Durier--Michelot cone intersection does not depend on the choice of reference minimizer
or equilibrium norming functionals. -/
theorem fermatTorricelli_iInter_fermatCone_independent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] {p : ι → X} {x₀ x₁ : X} {φ ψ : ι → StrongDual ℝ X}
    (hφ : ∀ i, IsNormingFunctional (φ i) (p i - x₀)) (hsumφ : ∑ i, φ i = 0)
    (hψ : ∀ i, IsNormingFunctional (ψ i) (p i - x₁)) (hsumψ : ∑ i, ψ i = 0) :
    (⋂ i, fermatCone (p i) (φ i)) = ⋂ i, fermatCone (p i) (ψ i) :=
  iInter_fermatCone_eq_iInter_fermatCone hφ hsumφ hψ hsumψ

/-! ### Collinear Configurations and Sharpness Counterexample -/

/-- For an odd number `2 * k + 1` of points ordered along a line in a real normed space, the
Fermat--Torricelli locus consists solely of the middle point `p ⟨k, _⟩`. -/
theorem fermatTorricelliSet_odd_collinear_eq_median
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} {p : Fin (2 * k + 1) → X} (hp : IsOrderedAlongLine p) :
    fermatTorricelliSet p = {p ⟨k, by omega⟩} :=
  fermatTorricelliSet_odd_collinear hp

/-- In a strictly convex real normed space, the Fermat--Torricelli locus of `2 * k` (`k > 0`)
points ordered along a line is the median segment `segment ℝ (p ⟨k - 1, _⟩) (p ⟨k, _⟩)`. -/
theorem fermatTorricelliSet_even_collinear_eq_segment_of_strictConvex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {k : ℕ} {p : Fin (2 * k) → X} (hp : IsOrderedAlongLine p) (hk : 0 < k) :
    fermatTorricelliSet p = segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) :=
  fermatTorricelliSet_even_collinear_of_strictConvexSpace hp hk

/-- Counterexample refuting the unqualified even-collinear segment equality in general normed
spaces: in `Fin 2 → ℝ` with the supremum norm, `p 0 = ![0, -1]` and `p 1 = ![0, 1]` are strictly
ordered along a line, yet `![1, 0]` belongs to `fermatTorricelliSet p \ segment ℝ (p 0) (p 1)`. -/
theorem exists_even_collinear_fermatTorricelliSet_ne_segment :
    ∃ p : Fin 2 → (Fin 2 → ℝ),
      p 0 = ![0, -1] ∧ p 1 = ![0, 1] ∧ IsStrictlyOrderedAlongLine p ∧
      (![1, 0] : Fin 2 → ℝ) ∈ fermatTorricelliSet p \ segment ℝ (p 0) (p 1) ∧
      fermatTorricelliSet p ≠ segment ℝ (p 0) (p 1) :=
  exists_not_fermatTorricelliSet_eq_segment_fin_two

end Papers.arxiv_2304_00550
