module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.GonosomalClassification
public import Papers.arxiv_2304_01540.NormalizedOperator

import Mathlib.Tactic.LinearCombination

open scoped NonUnitalAlgEquiv

/-!
# Recessive-Lethal Type `(2, 1)` Algebras: Fixed Points and Mammalian X-Inactivation

Formalization of Section 5.2, lines 1185–1365 and 1816–1842, of U. A. Rozikov,
S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical
systems* (`arXiv:2304.01540v1`).

We construct the type-`(2, 1)` gonosomal algebra `RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂` on viable
genotypes `(XX, XX*, XY)`, derive coordinate formulas for `W` and `V`, classify all fixed points
of `W` in both `γ₁ δ₂ - γ₂ δ₁ = 0` and `γ₁ δ₂ - γ₂ δ₁ ≠ 0`, prove finite-time extinction when
`y^{(t₀)} = 0`, and transport fixed points and trajectory limit points to `XInactivationAlgebra`.

## Main declarations

- `Papers.arxiv_2304_01540.RecessiveLethalAlgebra`,
  `Papers.arxiv_2304_01540.recessiveLethalBasis`, `Papers.arxiv_2304_01540.recessiveLethalPt`,
  `Papers.arxiv_2304_01540.x1Coord`, `Papers.arxiv_2304_01540.x2Coord`,
  `Papers.arxiv_2304_01540.yCoord`: type-`(2, 1)` carrier, basis, coordinates, and `W`/`V` steps.
- `Papers.arxiv_2304_01540.isFixedPt_recessiveLethal_of_det_eq_zero_iff`,
  `Papers.arxiv_2304_01540.fixedPoints_recessiveLethal_of_det_eq_zero`,
  `Papers.arxiv_2304_01540.isFixedPt_recessiveLethal_of_det_ne_zero_iff`,
  `Papers.arxiv_2304_01540.fixedPoints_recessiveLethal_of_det_ne_zero`: Proposition 17.
- `Papers.arxiv_2304_01540.iterate_gonosomalOp_eq_zero_of_yCoord_eq_zero`: finite-time extinction.
- `Papers.arxiv_2304_01540.XInactivationAlgebra`,
  `Papers.arxiv_2304_01540.areConjugateOperators_recessiveLethal_xInactivation`,
  `Papers.arxiv_2304_01540.xInactivationFixedPointsEquiv`,
  `Papers.arxiv_2304_01540.xInactivationLimitPointsEquiv`: X-inactivation conjugacy transport.

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Lines 1185–1208: `RecessiveLethalAlgebra`, `recessiveLethalBasis`,
    `x1Coord_gonosomalOp`, `x2Coord_gonosomalOp`, `yCoord_gonosomalOp`,
    `normalizedOp_recessiveLethalBasis_eq`
  - Proposition 17 (lines 1210–1356): `isFixedPt_recessiveLethal_of_det_eq_zero_iff`,
    `fixedPoints_recessiveLethal_of_det_eq_zero`, `isFixedPt_recessiveLethal_of_det_ne_zero_iff`,
    `fixedPoints_recessiveLethal_of_det_ne_zero` (+ displayed Case 1 specializations)
  - Lines 1361–1363: `gonosomalOp_eq_zero_of_yCoord_eq_zero`,
    `iterate_gonosomalOp_eq_zero_of_yCoord_eq_zero`
  - Application (lines 1816–1842): `XInactivationAlgebra`, `xInactivationAlgEquiv`,
    `areConjugateOperators_recessiveLethal_xInactivation`, `xInactivationFixedPointsEquiv`,
    `xInactivationLimitPointsEquiv`

## Formalization Notes

1. Proposition 17 Case 1 (`main.tex` lines 1217–1221, `arXiv:2304.01540v1`): the formula
   `(γ₁ / ((γ₁ + γ₂)(1 - γ₁ - δ₂)), γ₂ / ((γ₁ + γ₂)(1 - γ₁ - δ₂)), 1 / (γ₁ + δ₂))` also yields a
   nonzero non-negative fixed point on `γ₁ > 0, γ₂ > 0, δ₁ = δ₂ = 0, γ₁ ≠ 1` (and symmetrically on
   `γ₁ = γ₂ = 0, δ₁ > 0, δ₂ > 0, δ₂ ≠ 1`).
2. Proposition 17 Case 2 (`main.tex` lines 1228–1240 vs. 1314–1355, `arXiv:2304.01540v1`): explicit
   denominator guards `γ₁ ≠ 1`, `δ₂ ≠ 1`, `γ₁ + γ₂ - δ₂ ≠ 0`, `δ₁ + δ₂ - γ₁ ≠ 0`, and
   `((1 - γ₁ - γ₂) δ₁ - (1 - δ₁ - δ₂) γ₁) y + (1 - δ₁ - δ₂) ≠ 0` in Case 2.7.
3. `main.tex` lines 1361–1363 (`arXiv:2304.01540v1`): `y^{(t₀)} = 0` gives `W^[t](z) = 0` for all
   `t ≥ t₀ + 1` (`z^{(t₀)}` itself can be nonzero, e.g. `z^{(0)} = (1, 0, 0)`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Type `(2, 1)` recessive-lethal algebra, coordinates, and operators -/

section CarrierAndOperators

/-- Female structure constants of the `(2, 1)` recessive-lethal gonosomal algebra. -/
def recessiveLethalFemaleConst (γ₁ γ₂ δ₁ δ₂ : ℝ) : Fin 2 → Fin 1 → Fin 2 → ℝ :=
  fun i _ k ↦ if i = 0 then (if k = 0 then γ₁ else γ₂) else (if k = 0 then δ₁ else δ₂)

theorem recessiveLethalFemaleConst_def (γ₁ γ₂ δ₁ δ₂ : ℝ) (i : Fin 2) (p : Fin 1) (k : Fin 2) :
    recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ i p k =
      if i = 0 then (if k = 0 then γ₁ else γ₂) else (if k = 0 then δ₁ else δ₂) := rfl

/-- Male structure constants `1 - γ₁ - γ₂` and `1 - δ₁ - δ₂` of the `(2, 1)` recessive-lethal
gonosomal algebra. -/
def recessiveLethalMaleConst (γ₁ γ₂ δ₁ δ₂ : ℝ) : Fin 2 → Fin 1 → Fin 1 → ℝ :=
  fun i _ _ ↦ if i = 0 then 1 - γ₁ - γ₂ else 1 - δ₁ - δ₂

theorem recessiveLethalMaleConst_def (γ₁ γ₂ δ₁ δ₂ : ℝ) (i : Fin 2) (p r : Fin 1) :
    recessiveLethalMaleConst γ₁ γ₂ δ₁ δ₂ i p r =
      if i = 0 then 1 - γ₁ - γ₂ else 1 - δ₁ - δ₂ := rfl

section ConstSimp
variable (γ₁ γ₂ δ₁ δ₂ : ℝ) (p : Fin 1)
@[simp] theorem recessiveLethalFemaleConst_zero_zero :
    recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ 0 p 0 = γ₁ := rfl
@[simp] theorem recessiveLethalFemaleConst_zero_one :
    recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ 0 p 1 = γ₂ := rfl
@[simp] theorem recessiveLethalFemaleConst_one_zero :
    recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ 1 p 0 = δ₁ := rfl
@[simp] theorem recessiveLethalFemaleConst_one_one :
    recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ 1 p 1 = δ₂ := rfl
@[simp] theorem recessiveLethalMaleConst_zero (r : Fin 1) :
    recessiveLethalMaleConst γ₁ γ₂ δ₁ δ₂ 0 p r = 1 - γ₁ - γ₂ := rfl
@[simp] theorem recessiveLethalMaleConst_one (r : Fin 1) :
    recessiveLethalMaleConst γ₁ γ₂ δ₁ δ₂ 1 p r = 1 - δ₁ - δ₂ := rfl
end ConstSimp

/-- Canonical coordinate carrier of the `(2, 1)` recessive-lethal gonosomal `ℝ`-algebra on
genotypes `(XX, XX*, XY)`. -/
abbrev RecessiveLethalAlgebra (γ₁ γ₂ δ₁ δ₂ : ℝ) : Type :=
  GonosomalModel (recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂)
    (recessiveLethalMaleConst γ₁ γ₂ δ₁ δ₂)

/-- Unit row-sum identity for the `(2, 1)` recessive-lethal structure constants. -/
theorem recessiveLethal_row_sum (γ₁ γ₂ δ₁ δ₂ : ℝ) (i : Fin 2) (p : Fin 1) :
    (∑ k : Fin 2, recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ i p k) +
      (∑ r : Fin 1, recessiveLethalMaleConst γ₁ γ₂ δ₁ δ₂ i p r) = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Canonical type-`(2, 1)` gonosomal basis `(e₁, e₂, e)` of `RecessiveLethalAlgebra`. -/
noncomputable def recessiveLethalBasis (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    GonosomalBasis ℝ (RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) 2 1 :=
  GonosomalModel.gonosomalBasis _ _ (by decide) (by decide) (recessiveLethal_row_sum γ₁ γ₂ δ₁ δ₂)

/-- `RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂` is a gonosomal `ℝ`-algebra of type `(2, 1)`. -/
theorem isGonosomalAlgebra_recessiveLethal (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    IsGonosomalAlgebra ℝ (RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) 2 1 :=
  ⟨recessiveLethalBasis γ₁ γ₂ δ₁ δ₂⟩

/-- Construct an element `(x₁, x₂, y)` of `RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂`. -/
def recessiveLethalPt (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂ :=
  GonosomalModel.ofPair _ _ (fun i ↦ if i = 0 then x₁ else x₂) (fun _ ↦ y)

theorem recessiveLethalPt_def (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y =
      GonosomalModel.ofPair _ _ (fun i ↦ if i = 0 then x₁ else x₂) (fun _ ↦ y) := rfl

section Coords
variable {γ₁ γ₂ δ₁ δ₂ : ℝ}

/-- First female coordinate `x₁` (genotype `XX`) on `RecessiveLethalAlgebra`. -/
def x1Coord (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : ℝ := z (.inl 0)
/-- Second female coordinate `x₂` (genotype `XX*`) on `RecessiveLethalAlgebra`. -/
def x2Coord (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : ℝ := z (.inl 1)
/-- Male coordinate `y` (genotype `XY`) on `RecessiveLethalAlgebra`. -/
def yCoord (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : ℝ := z (.inr 0)

theorem x1Coord_def (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : x1Coord z = z (.inl 0) := rfl
theorem x2Coord_def (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : x2Coord z = z (.inl 1) := rfl
theorem yCoord_def (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : yCoord z = z (.inr 0) := rfl

@[simp] theorem x1Coord_recessiveLethalPt (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    x1Coord (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) = x₁ := rfl
@[simp] theorem x2Coord_recessiveLethalPt (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    x2Coord (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) = x₂ := rfl
@[simp] theorem yCoord_recessiveLethalPt (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    yCoord (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) = y := rfl

/-- Coordinate extensionality on `RecessiveLethalAlgebra`. -/
theorem RecessiveLethalAlgebra.ext_coords {z w : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hx1 : x1Coord z = x1Coord w) (hx2 : x2Coord z = x2Coord w) (hy : yCoord z = yCoord w) :
    z = w := by
  ext idx; rcases idx with i | p
  · fin_cases i; exacts [hx1, hx2]
  · fin_cases p; exact hy

theorem recessiveLethalPt_coords (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (x1Coord z) (x2Coord z) (yCoord z) = z :=
  RecessiveLethalAlgebra.ext_coords rfl rfl rfl

@[simp] theorem recessiveLethalPt_zero (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 0 0 = 0 := RecessiveLethalAlgebra.ext_coords rfl rfl rfl

@[simp] theorem recessiveLethalPt_eq_iff {x₁ x₂ y x₁' x₂' y' : ℝ} :
    recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁' x₂' y' ↔
      x₁ = x₁' ∧ x₂ = x₂' ∧ y = y' :=
  ⟨fun h ↦ ⟨by simpa using congrArg x1Coord h, by simpa using congrArg x2Coord h,
    by simpa using congrArg yCoord h⟩, fun ⟨h1, h2, h3⟩ ↦ by subst h1; subst h2; subst h3; rfl⟩

theorem eq_recessiveLethalPt_iff {x₁ x₂ y : ℝ} {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y ↔
      x1Coord z = x₁ ∧ x2Coord z = x₂ ∧ yCoord z = y :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨h1, h2, h3⟩ ↦ RecessiveLethalAlgebra.ext_coords h1 h2 h3⟩

@[simp] theorem x1Coord_zero : x1Coord (0 : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) = 0 := rfl
@[simp] theorem x2Coord_zero : x2Coord (0 : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) = 0 := rfl
@[simp] theorem yCoord_zero : yCoord (0 : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) = 0 := rfl

section CoordSimp
variable (z w : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)
@[simp] theorem x1Coord_add : x1Coord (z + w) = x1Coord z + x1Coord w := rfl
@[simp] theorem x2Coord_add : x2Coord (z + w) = x2Coord z + x2Coord w := rfl
@[simp] theorem yCoord_add : yCoord (z + w) = yCoord z + yCoord w := rfl
end CoordSimp

section CoordUnarySimp
variable (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)
@[simp] theorem x1Coord_neg : x1Coord (-z) = -x1Coord z := rfl
@[simp] theorem x2Coord_neg : x2Coord (-z) = -x2Coord z := rfl
@[simp] theorem yCoord_neg : yCoord (-z) = -yCoord z := rfl
@[simp] theorem x1Coord_smul (c : ℝ) : x1Coord (c • z) = c * x1Coord z := rfl
@[simp] theorem x2Coord_smul (c : ℝ) : x2Coord (c • z) = c * x2Coord z := rfl
@[simp] theorem yCoord_smul (c : ℝ) : yCoord (c • z) = c * yCoord z := rfl
@[simp] theorem femaleCoord_recessiveLethalBasis_zero :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).femaleCoord z 0 = x1Coord z := by
  simp [recessiveLethalBasis, x1Coord_def]
@[simp] theorem femaleCoord_recessiveLethalBasis_one :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).femaleCoord z 1 = x2Coord z := by
  simp [recessiveLethalBasis, x2Coord_def]
@[simp] theorem maleCoord_recessiveLethalBasis_zero :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).maleCoord z 0 = yCoord z := by
  simp [recessiveLethalBasis, yCoord_def]
@[simp] theorem femaleWeight_recessiveLethalBasis :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).femaleWeight z = x1Coord z + x2Coord z := by
  simp [GonosomalBasis.femaleWeight_apply, Fin.sum_univ_two]
@[simp] theorem maleWeight_recessiveLethalBasis :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).maleWeight z = yCoord z := by
  simp [GonosomalBasis.maleWeight_apply]
@[simp] theorem weight_recessiveLethalBasis :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).weight z = x1Coord z + x2Coord z + yCoord z := by
  rw [GonosomalBasis.weight_eq_add, femaleWeight_recessiveLethalBasis,
    maleWeight_recessiveLethalBasis]
@[simp] theorem l1Norm_recessiveLethalBasis :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm z = |x1Coord z| + |x2Coord z| + |yCoord z| := by
  simp [GonosomalBasis.l1Norm_def, Fin.sum_univ_two]
end CoordUnarySimp

theorem eq_zero_iff_coords {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    z = 0 ↔ x1Coord z = 0 ∧ x2Coord z = 0 ∧ yCoord z = 0 := by
  rw [← recessiveLethalPt_zero, eq_recessiveLethalPt_iff]

/-- Coordinatewise characterization of convergence in `RecessiveLethalAlgebra`. -/
theorem tendsto_recessiveLethalAlgebra_iff {α : Type*} {l : Filter α}
    {f : α → RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    Filter.Tendsto f l (nhds z) ↔
      Filter.Tendsto (fun a ↦ x1Coord (f a)) l (nhds (x1Coord z)) ∧
        Filter.Tendsto (fun a ↦ x2Coord (f a)) l (nhds (x2Coord z)) ∧
        Filter.Tendsto (fun a ↦ yCoord (f a)) l (nhds (yCoord z)) := by
  refine (tendsto_pi_nhds (f := fun a (idx : Fin 2 ⊕ Fin 1) ↦ f a idx)
    (g := (z : Fin 2 ⊕ Fin 1 → ℝ))).trans
    ⟨fun h ↦ ⟨h (.inl 0), h (.inl 1), h (.inr 0)⟩, fun ⟨h1, h2, h3⟩ idx ↦ ?_⟩
  rcases idx with i | p
  · fin_cases i; exacts [h1, h2]
  · fin_cases p; exact h3

theorem mem_nonnegCone_recessiveLethalBasis_iff {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    z ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone ↔
      0 ≤ x1Coord z ∧ 0 ≤ x2Coord z ∧ 0 ≤ yCoord z := by
  simp [GonosomalBasis.mem_nonnegCone_iff, Fin.forall_fin_two, Unique.forall_iff, and_assoc]

theorem mem_simplex_recessiveLethalBasis_iff {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    z ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex ↔
      (0 ≤ x1Coord z ∧ 0 ≤ x2Coord z ∧ 0 ≤ yCoord z) ∧ x1Coord z + x2Coord z + yCoord z = 1 := by
  rw [GonosomalBasis.mem_simplex_iff, mem_nonnegCone_recessiveLethalBasis_iff,
    weight_recessiveLethalBasis]

/-- Stochasticity criterion for `recessiveLethalBasis`: all structure constants are non-negative
iff `0 ≤ γ₁, γ₂, δ₁, δ₂` and `γ₁ + γ₂ ≤ 1`, `δ₁ + δ₂ ≤ 1`. -/
theorem isStochastic_recessiveLethalBasis_iff :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic ↔
      0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ γ₁ + γ₂ ≤ 1 ∧ δ₁ + δ₂ ≤ 1 := by
  simp only [GonosomalBasis.isStochastic_def, Fin.forall_fin_two, Unique.forall_iff,
    recessiveLethalBasis, GonosomalModel.femaleConst_gonosomalBasis,
    GonosomalModel.maleConst_gonosomalBasis, recessiveLethalFemaleConst_zero_zero,
    recessiveLethalFemaleConst_zero_one, recessiveLethalFemaleConst_one_zero,
    recessiveLethalFemaleConst_one_one, recessiveLethalMaleConst_zero,
    recessiveLethalMaleConst_one]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩ ↦ ⟨h1, h2, h3, h4, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- First female coordinate of `gonosomalOp z`: `x₁' = (γ₁ x₁ + δ₁ x₂) y`. -/
@[simp] theorem x1Coord_gonosomalOp (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    x1Coord (gonosomalOp (K := ℝ) z) = (γ₁ * x1Coord z + δ₁ * x2Coord z) * yCoord z := by
  have h := (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).femaleCoord_gonosomalOp (K := ℝ) z 0
  simp only [femaleCoord_recessiveLethalBasis_zero, Fin.sum_univ_two, Fin.sum_univ_one,
    femaleCoord_recessiveLethalBasis_one, maleCoord_recessiveLethalBasis_zero] at h
  rw [h]; simp [recessiveLethalBasis]; ring

/-- Second female coordinate of `gonosomalOp z`: `x₂' = (γ₂ x₁ + δ₂ x₂) y`. -/
@[simp] theorem x2Coord_gonosomalOp (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    x2Coord (gonosomalOp (K := ℝ) z) = (γ₂ * x1Coord z + δ₂ * x2Coord z) * yCoord z := by
  have h := (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).femaleCoord_gonosomalOp (K := ℝ) z 1
  simp only [femaleCoord_recessiveLethalBasis_one, Fin.sum_univ_two, Fin.sum_univ_one,
    femaleCoord_recessiveLethalBasis_zero, maleCoord_recessiveLethalBasis_zero] at h
  rw [h]; simp [recessiveLethalBasis]; ring

/-- Male coordinate of `gonosomalOp z`: `y' = ((1 - γ₁ - γ₂) x₁ + (1 - δ₁ - δ₂) x₂) y`. -/
@[simp] theorem yCoord_gonosomalOp (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    yCoord (gonosomalOp (K := ℝ) z) =
      ((1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z) * yCoord z := by
  have h := (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).maleCoord_gonosomalOp (K := ℝ) z 0
  simp only [maleCoord_recessiveLethalBasis_zero, Fin.sum_univ_two, Fin.sum_univ_one,
    femaleCoord_recessiveLethalBasis_zero, femaleCoord_recessiveLethalBasis_one] at h
  rw [h]; simp [recessiveLethalBasis]; ring

/-- Explicit action of `gonosomalOp` on `recessiveLethalPt`. -/
theorem gonosomalOp_recessiveLethalPt (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    gonosomalOp (K := ℝ) (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ * x₁ + δ₁ * x₂) * y) ((γ₂ * x₁ + δ₂ * x₂) * y)
        (((1 - γ₁ - γ₂) * x₁ + (1 - δ₁ - δ₂) * x₂) * y) := by rw [eq_recessiveLethalPt_iff]; simp

/-- One-step normalized operator formula whenever `x₁ + x₂ ≠ 0` and `y ≠ 0`. -/
theorem normalizedOp_recessiveLethalBasis_eq {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hx : x1Coord z + x2Coord z ≠ 0) (hy : yCoord z ≠ 0) :
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp z =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ * x1Coord z + δ₁ * x2Coord z) / (x1Coord z + x2Coord z))
        ((γ₂ * x1Coord z + δ₂ * x2Coord z) / (x1Coord z + x2Coord z))
        (((1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z) / (x1Coord z + x2Coord z)) := by
  rw [GonosomalBasis.normalizedOp_def, (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).weight_gonosomalOp,
    femaleWeight_recessiveLethalBasis, maleWeight_recessiveLethalBasis, eq_recessiveLethalPt_iff]
  simp only [x1Coord_smul, x1Coord_gonosomalOp, x2Coord_smul, x2Coord_gonosomalOp, yCoord_smul,
    yCoord_gonosomalOp]
  exact ⟨by field_simp [hx, hy], by field_simp [hx, hy], by field_simp [hx, hy]⟩

/-- Whenever the male coordinate `y` of `z` vanishes, `gonosomalOp z = 0`. -/
theorem gonosomalOp_eq_zero_of_yCoord_eq_zero {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hy : yCoord z = 0) : gonosomalOp (K := ℝ) z = 0 := by rw [eq_zero_iff_coords]; simp [hy]

/-- If `yCoord (W^[t₀] z) = 0`, then `W^[t] z = 0` for all `t ≥ t₀ + 1`. -/
theorem iterate_gonosomalOp_eq_zero_of_yCoord_eq_zero {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    {t₀ t : ℕ} (hy : yCoord ((gonosomalOp (K := ℝ))^[t₀] z) = 0) (ht : t₀ + 1 ≤ t) :
    (gonosomalOp (K := ℝ))^[t] z = 0 :=
  GonosomalBasis.iterate_gonosomalOp_eq_zero_of_le
    (by rw [Function.iterate_succ_apply']; exact gonosomalOp_eq_zero_of_yCoord_eq_zero hy) ht
end Coords
end CarrierAndOperators

/-! ### 2. Complete fixed-point classification of `gonosomalOp` -/

section FixedPointClassification

/-- Reduced linear-quadratic fixed-point system for `gonosomalOp` on `RecessiveLethalAlgebra`. -/
theorem isFixedPt_gonosomalOp_recessiveLethal_iff {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) z ↔
      z = 0 ∨
        (yCoord z ≠ 0 ∧
          (γ₁ * yCoord z - 1) * x1Coord z + (δ₁ * yCoord z) * x2Coord z = 0 ∧
          (γ₂ * yCoord z) * x1Coord z + (δ₂ * yCoord z - 1) * x2Coord z = 0 ∧
          (1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z = 1) := by
  change gonosomalOp (K := ℝ) z = z ↔ _
  constructor
  · intro hfix
    have hx1 : (γ₁ * x1Coord z + δ₁ * x2Coord z) * yCoord z = x1Coord z := by
      simpa using congrArg x1Coord hfix
    have hx2 : (γ₂ * x1Coord z + δ₂ * x2Coord z) * yCoord z = x2Coord z := by
      simpa using congrArg x2Coord hfix
    have hy : ((1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z) * yCoord z = yCoord z := by
      simpa using congrArg yCoord hfix
    by_cases hy0 : yCoord z = 0
    · exact Or.inl (eq_zero_iff_coords.mpr
        ⟨by simpa [hy0] using hx1.symm, by simpa [hy0] using hx2.symm, hy0⟩)
    · refine Or.inr ⟨hy0, by linear_combination hx1, by linear_combination hx2, ?_⟩
      apply mul_right_cancel₀ hy0; linear_combination hy
  · rintro (rfl | ⟨_, h1, h2, h3⟩)
    · exact gonosomalOp_zero
    · exact RecessiveLethalAlgebra.ext_coords (by rw [x1Coord_gonosomalOp]; linear_combination h1)
        (by rw [x2Coord_gonosomalOp]; linear_combination h2)
        (by rw [yCoord_gonosomalOp, h3, one_mul])

/-- Every nonzero fixed point of `gonosomalOp` satisfies
`(γ₁ δ₂ - γ₂ δ₁) y^2 - (γ₁ + δ₂) y + 1 = 0`. -/
theorem fixedPt_yCoord_quad_eq_zero {γ₁ γ₂ δ₁ δ₂ : ℝ} {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) z) (hz : z ≠ 0) :
    (γ₁ * δ₂ - γ₂ * δ₁) * (yCoord z) ^ 2 - (γ₁ + δ₂) * yCoord z + 1 = 0 := by
  obtain ⟨_, h1, h2, h3⟩ := (isFixedPt_gonosomalOp_recessiveLethal_iff.mp hfix).resolve_left hz
  set q := (γ₁ * δ₂ - γ₂ * δ₁) * (yCoord z) ^ 2 - (γ₁ + δ₂) * yCoord z + 1
  have hqx1 : q * x1Coord z = 0 := by
    linear_combination (δ₂ * yCoord z - 1) * h1 - δ₁ * yCoord z * h2
  have hqx2 : q * x2Coord z = 0 := by
    linear_combination (γ₁ * yCoord z - 1) * h2 - γ₂ * yCoord z * h1
  by_contra hq
  rw [(mul_eq_zero.mp hqx1).resolve_left hq, (mul_eq_zero.mp hqx2).resolve_left hq] at h3
  norm_num at h3

private lemma prop_ratio_sol (a b c x y : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hsum : c * (x + y) = 1) (hrat : b * x - a * y = 0) :
    a + b ≠ 0 ∧ x = a / ((a + b) * c) ∧ y = b / ((a + b) * c) := by
  have habx : (a + b) * x = a / c := by
    apply mul_right_cancel₀ hc; rw [div_mul_cancel₀ _ hc]; linear_combination a * hsum + c * hrat
  have hab : a + b ≠ 0 := fun h0 ↦ div_ne_zero ha hc (by rw [h0, zero_mul] at habx; exact habx.symm)
  have hx : x = a / ((a + b) * c) := by apply mul_left_cancel₀ hab; rw [habx]; field_simp [hab, hc]
  refine ⟨hab, hx, ?_⟩
  apply mul_left_cancel₀ ha; rw [show a * y = b * x by linear_combination -hrat, hx]
  field_simp [hab, hc, ha]

/-- Complete fixed-point classification in the degenerate case `γ₁ δ₂ - γ₂ δ₁ = 0`. -/
theorem isFixedPt_recessiveLethal_of_det_eq_zero_iff {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hdet : γ₁ * δ₂ - γ₂ * δ₁ = 0) {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) z ↔
      z = 0 ∨ (γ₁ + δ₂ ≠ 0 ∧ γ₁ + δ₂ ≠ 1 ∧
        ((γ₁ ≠ 0 ∧ γ₁ + γ₂ ≠ 0 ∧
            z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (γ₁ / ((γ₁ + γ₂) * (1 - γ₁ - δ₂)))
              (γ₂ / ((γ₁ + γ₂) * (1 - γ₁ - δ₂))) (1 / (γ₁ + δ₂))) ∨
          (γ₁ = 0 ∧ δ₁ + δ₂ ≠ 0 ∧
            z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ / ((δ₁ + δ₂) * (1 - δ₂)))
              (δ₂ / ((δ₁ + δ₂) * (1 - δ₂))) (1 / δ₂)))) := by
  constructor
  · intro hfix
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    have hquad := fixedPt_yCoord_quad_eq_zero hfix hz
    rw [hdet, zero_mul, zero_sub] at hquad
    obtain ⟨_, h1, h2, h3⟩ := (isFixedPt_gonosomalOp_recessiveLethal_iff.mp hfix).resolve_left hz
    have htr_ne : γ₁ + δ₂ ≠ 0 := fun h0 ↦ by rw [h0] at hquad; norm_num at hquad
    have hy_mul : (γ₁ + δ₂) * yCoord z - 1 = 0 := by linear_combination -hquad
    have hy_val : yCoord z = 1 / (γ₁ + δ₂) := by
      apply mul_left_cancel₀ htr_ne; field_simp [htr_ne]; linear_combination hy_mul
    have hs1 : γ₂ * x1Coord z - γ₁ * x2Coord z = 0 := by
      linear_combination (γ₁ + δ₂) * h2 - (γ₂ * x1Coord z + δ₂ * x2Coord z) * hy_mul
    have hs2 : δ₂ * x1Coord z - δ₁ * x2Coord z = 0 := by
      linear_combination -(γ₁ + δ₂) * h1 + (γ₁ * x1Coord z + δ₁ * x2Coord z) * hy_mul
    have hsum_eq : (1 - γ₁ - δ₂) * (x1Coord z + x2Coord z) = 1 := by
      linear_combination h3 + hs1 - hs2
    have h1_sub_ne : 1 - γ₁ - δ₂ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hsum_eq; norm_num at hsum_eq
    refine ⟨htr_ne, fun h1' ↦ h1_sub_ne (by linarith), ?_⟩
    by_cases hγ1 : γ₁ = 0
    · right
      obtain ⟨hdd, hx2_val, hx1_val⟩ := prop_ratio_sol δ₂ δ₁ (1 - δ₂) (x2Coord z) (x1Coord z)
        (fun h0 ↦ htr_ne (by linarith)) (fun h0 ↦ h1_sub_ne (by linarith))
        (by linear_combination hsum_eq + hγ1 * (x1Coord z + x2Coord z)) (by linear_combination -hs2)
      rw [add_comm δ₂ δ₁] at hdd hx1_val hx2_val
      exact ⟨hγ1, hdd, eq_recessiveLethalPt_iff.mpr ⟨hx1_val, hx2_val, by simpa [hγ1] using hy_val⟩⟩
    · left
      obtain ⟨hgg, hx1_val, hx2_val⟩ := prop_ratio_sol γ₁ γ₂ (1 - γ₁ - δ₂) (x1Coord z) (x2Coord z)
        hγ1 h1_sub_ne hsum_eq hs1
      exact ⟨hγ1, hgg, eq_recessiveLethalPt_iff.mpr ⟨hx1_val, hx2_val, hy_val⟩⟩
  · rintro (rfl | ⟨htr0, htr1, ⟨hγ1, hgg, rfl⟩ | ⟨hγ1, hdd, rfl⟩⟩)
    · exact gonosomalOp_zero
    · rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right
      have h1s : 1 - γ₁ - δ₂ ≠ 0 := fun h ↦ htr1 (by linarith)
      simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
      exact ⟨one_div_ne_zero htr0, by field_simp [htr0, hgg, h1s]; linarith [hdet],
        by field_simp [htr0, hgg, h1s]; ring, by field_simp [hgg, h1s]; linarith [hdet]⟩
    · rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right
      have hδ2 : δ₂ ≠ 0 := fun h ↦ htr0 (by linarith)
      have h1d : 1 - δ₂ ≠ 0 := fun h ↦ htr1 (by linarith)
      have hgd : γ₂ * δ₁ = 0 := by linear_combination hγ1 * δ₂ - hdet
      subst hγ1; simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt,
        yCoord_recessiveLethalPt]
      exact ⟨one_div_ne_zero hδ2, by field_simp [hδ2, hdd, h1d]; ring,
        by field_simp [hδ2, hdd, h1d]; linarith [hgd], by field_simp [hdd, h1d]; linarith [hgd]⟩

/-- Set equality form of the `γ₁ δ₂ - γ₂ δ₁ = 0` fixed-point classification. -/
theorem fixedPoints_recessiveLethal_of_det_eq_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hdet : γ₁ * δ₂ - γ₂ * δ₁ = 0) :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)) =
      {z | z = 0 ∨ (γ₁ + δ₂ ≠ 0 ∧ γ₁ + δ₂ ≠ 1 ∧
        ((γ₁ ≠ 0 ∧ γ₁ + γ₂ ≠ 0 ∧
            z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (γ₁ / ((γ₁ + γ₂) * (1 - γ₁ - δ₂)))
              (γ₂ / ((γ₁ + γ₂) * (1 - γ₁ - δ₂))) (1 / (γ₁ + δ₂))) ∨
          (γ₁ = 0 ∧ δ₁ + δ₂ ≠ 0 ∧
            z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ / ((δ₁ + δ₂) * (1 - δ₂)))
              (δ₂ / ((δ₁ + δ₂) * (1 - δ₂))) (1 / δ₂))))} :=
  Set.ext fun _ ↦ isFixedPt_recessiveLethal_of_det_eq_zero_iff hdet

/-- Specialization of the `γ₁ δ₂ - γ₂ δ₁ = 0` classification when `γ₁ ≠ 0`, `γ₁ ≠ 1`, `δ₂ = 0`,
and `γ₂ = 0`. -/
theorem isFixedPt_recessiveLethal_case1_gamma2_delta2_zero_iff {γ₁ δ₁ : ℝ}
    (hγ1_0 : γ₁ ≠ 0) (hγ1_1 : γ₁ ≠ 1) {z : RecessiveLethalAlgebra γ₁ 0 δ₁ 0} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) z ↔
      z = 0 ∨ z = recessiveLethalPt γ₁ 0 δ₁ 0 (1 / (1 - γ₁)) 0 (1 / γ₁) := by
  rw [isFixedPt_recessiveLethal_of_det_eq_zero_iff (by ring)]
  simp only [add_zero, sub_zero, ne_eq, hγ1_0, not_false_eq_true, hγ1_1, true_and, false_and,
    or_false, zero_div]
  rw [show γ₁ / (γ₁ * (1 - γ₁)) = 1 / (1 - γ₁) by field_simp [hγ1_0]]

/-- Specialization of the `γ₁ δ₂ - γ₂ δ₁ = 0` classification when `γ₁ = 0`, `δ₂ ≠ 0`, `δ₂ ≠ 1`,
and `δ₁ = 0`. -/
theorem isFixedPt_recessiveLethal_case1_gamma1_delta1_zero_iff {γ₂ δ₂ : ℝ}
    (hδ2_0 : δ₂ ≠ 0) (hδ2_1 : δ₂ ≠ 1) {z : RecessiveLethalAlgebra 0 γ₂ 0 δ₂} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) z ↔
      z = 0 ∨ z = recessiveLethalPt 0 γ₂ 0 δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂) := by
  rw [isFixedPt_recessiveLethal_of_det_eq_zero_iff (by ring)]
  simp only [zero_add, ne_eq, hδ2_0, not_false_eq_true, hδ2_1, not_true_eq_false, false_and,
    true_and, false_or, zero_div]
  rw [show δ₂ / (δ₂ * (1 - δ₂)) = 1 / (1 - δ₂) by field_simp [hδ2_0]]

/-- Specialization of the `γ₁ δ₂ - γ₂ δ₁ = 0` classification when `γ₁ δ₂ ≠ 0`, `γ₁ + δ₂ ≠ 0`,
`γ₁ + δ₂ ≠ 1`, `γ₂ δ₁ ≠ 0`, and `γ₁ + γ₂ ≠ 0`. -/
theorem isFixedPt_recessiveLethal_case1_interior_iff {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hdet : γ₁ * δ₂ - γ₂ * δ₁ = 0) (hγ1δ2 : γ₁ * δ₂ ≠ 0)
    (htr0 : γ₁ + δ₂ ≠ 0) (htr1 : γ₁ + δ₂ ≠ 1) (hgg : γ₁ + γ₂ ≠ 0)
    {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) z ↔
      z = 0 ∨ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (γ₁ / ((γ₁ + γ₂) * (1 - γ₁ - δ₂)))
        (γ₂ / ((γ₁ + γ₂) * (1 - γ₁ - δ₂))) (1 / (γ₁ + δ₂)) := by
  rw [isFixedPt_recessiveLethal_of_det_eq_zero_iff hdet]
  simp [htr0, htr1, left_ne_zero_of_mul hγ1δ2, hgg]

private lemma axis_x1_sol {γ₁ γ₂ δ₁ δ₂ : ℝ} {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hγ1 : γ₁ ≠ 0) (hγ2 : γ₂ = 0) (hx2 : x2Coord z = 0) (h1 : (γ₁ * yCoord z - 1) * x1Coord z = 0)
    (h3 : (1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z = 1) :
    γ₁ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁) := by
  have h3' : (1 - γ₁) * x1Coord z = 1 := by
    linear_combination h3 + hγ2 * x1Coord z - (1 - δ₁ - δ₂) * hx2
  have hy1 := (mul_eq_zero.mp h1).resolve_right fun h ↦ by rw [h] at h3'; norm_num at h3'
  have hγ1_1 : γ₁ ≠ 1 := fun h ↦ by rw [h] at h3'; norm_num at h3'
  have h1g : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_1.symm
  refine ⟨hγ1_1, eq_recessiveLethalPt_iff.mpr ⟨?_, hx2, ?_⟩⟩
  · apply mul_left_cancel₀ h1g; field_simp [h1g]; linarith
  · apply mul_left_cancel₀ hγ1; field_simp [hγ1]; linarith

private lemma axis_x2_sol {γ₁ γ₂ δ₁ δ₂ : ℝ} {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hδ2 : δ₂ ≠ 0) (hδ1 : δ₁ = 0) (hx1 : x1Coord z = 0) (h2 : (δ₂ * yCoord z - 1) * x2Coord z = 0)
    (h3 : (1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z = 1) :
    δ₂ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂) := by
  have h3' : (1 - δ₂) * x2Coord z = 1 := by
    linear_combination h3 - (1 - γ₁ - γ₂) * hx1 + hδ1 * x2Coord z
  have hy2 := (mul_eq_zero.mp h2).resolve_right fun h ↦ by rw [h] at h3'; norm_num at h3'
  have hδ2_1 : δ₂ ≠ 1 := fun h ↦ by rw [h] at h3'; norm_num at h3'
  have h1d : 1 - δ₂ ≠ 0 := sub_ne_zero.mpr hδ2_1.symm
  refine ⟨hδ2_1, eq_recessiveLethalPt_iff.mpr ⟨hx1, ?_, ?_⟩⟩
  · apply mul_left_cancel₀ h1d; field_simp [h1d]; linarith
  · apply mul_left_cancel₀ hδ2; field_simp [hδ2]; linarith

private lemma off_axis_tri_sol (a b d u v : ℝ) (hb : b ≠ 0)
    (hrel : b * u + (d - a) * v = 0) (h3 : (1 - a - b) * u + (1 - d) * v = 1) :
    a ≠ 1 ∧ a + b - d ≠ 0 ∧
      u = (a - d) / ((1 - a) * (a + b - d)) ∧ v = b / ((1 - a) * (a + b - d)) := by
  have hprod : (1 - a) * (a + b - d) * v = b := by linear_combination b * h3 - (1 - a - b) * hrel
  have ha1 : a ≠ 1 := fun h ↦ hb (by rw [h] at hprod; linarith)
  have hden : a + b - d ≠ 0 := fun h ↦ hb (by rw [h] at hprod; linarith)
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hv : v = b / ((1 - a) * (a + b - d)) := by
    apply mul_left_cancel₀ (mul_ne_zero h1a hden)
    rw [mul_div_cancel₀ _ (mul_ne_zero h1a hden), hprod]
  refine ⟨ha1, hden, ?_, hv⟩
  apply mul_left_cancel₀ hb
  rw [show b * u = (a - d) * v by linear_combination hrel, hv]; field_simp [h1a, hden, hb]

private lemma isFixedPt_axis_x1 {γ₁ δ₁ δ₂ : ℝ} (hγ1 : γ₁ ≠ 0) (hγ1_1 : γ₁ ≠ 1) :
    Function.IsFixedPt (gonosomalOp (K := ℝ))
      (recessiveLethalPt γ₁ 0 δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁)) := by
  have h1g : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_1.symm
  rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right; simp only [x1Coord_recessiveLethalPt,
    x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
  exact ⟨one_div_ne_zero hγ1, by field_simp [hγ1, h1g]; ring,
    by field_simp [hγ1, h1g]; ring, by field_simp [h1g]; ring⟩

private lemma isFixedPt_axis_x2 {γ₁ γ₂ δ₂ : ℝ} (hδ2 : δ₂ ≠ 0) (hδ2_1 : δ₂ ≠ 1) :
    Function.IsFixedPt (gonosomalOp (K := ℝ))
      (recessiveLethalPt γ₁ γ₂ 0 δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂)) := by
  have h1d : 1 - δ₂ ≠ 0 := sub_ne_zero.mpr hδ2_1.symm
  rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right; simp only [x1Coord_recessiveLethalPt,
    x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
  exact ⟨one_div_ne_zero hδ2, by field_simp [hδ2, h1d]; ring,
    by field_simp [hδ2, h1d]; ring, by field_simp [h1d]; ring⟩

/-- Complete fixed-point classification in the non-degenerate case `γ₁ δ₂ - γ₂ δ₁ ≠ 0`. -/
theorem isFixedPt_recessiveLethal_of_det_ne_zero_iff {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hdet : γ₁ * δ₂ - γ₂ * δ₁ ≠ 0) {z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} :
    Function.IsFixedPt (gonosomalOp (K := ℝ)) z ↔
      z = 0 ∨
        (δ₁ = 0 ∧ γ₂ = 0 ∧ γ₁ = δ₂ ∧ γ₁ ≠ 1 ∧ ∃ lam : ℝ,
          z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (lam / (1 - γ₁)) ((1 - lam) / (1 - γ₁)) (1 / γ₁)) ∨
        (δ₁ = 0 ∧ γ₂ = 0 ∧ γ₁ ≠ δ₂ ∧
          ((γ₁ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁)) ∨
            (δ₂ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂)))) ∨
        (δ₁ = 0 ∧ γ₂ ≠ 0 ∧
          ((γ₁ ≠ 1 ∧ γ₁ + γ₂ - δ₂ ≠ 0 ∧
              z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ - δ₂) / ((1 - γ₁) * (γ₁ + γ₂ - δ₂)))
                (γ₂ / ((1 - γ₁) * (γ₁ + γ₂ - δ₂))) (1 / γ₁)) ∨
            (δ₂ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂)))) ∨
        (δ₁ ≠ 0 ∧ γ₂ = 0 ∧
          ((δ₂ ≠ 1 ∧ δ₁ + δ₂ - γ₁ ≠ 0 ∧
              z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ / ((1 - δ₂) * (δ₁ + δ₂ - γ₁)))
                ((δ₂ - γ₁) / ((1 - δ₂) * (δ₁ + δ₂ - γ₁))) (1 / δ₂)) ∨
            (γ₁ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁)))) ∨
        (δ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ ∃ y : ℝ,
          (γ₁ * δ₂ - γ₂ * δ₁) * y ^ 2 - (γ₁ + δ₂) * y + 1 = 0 ∧
          ((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂) ≠ 0 ∧
          z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂
            ((δ₁ * y) / (((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂)))
            ((1 - γ₁ * y) / (((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂)))
            y) := by
  constructor
  · intro hfix
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    have hquad := fixedPt_yCoord_quad_eq_zero hfix hz
    obtain ⟨hy0, h1, h2, h3⟩ := (isFixedPt_gonosomalOp_recessiveLethal_iff.mp hfix).resolve_left hz
    by_cases hδ1 : δ₁ = 0
    · have hγ1 : γ₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hδ1])
      have hδ2 : δ₂ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hδ1])
      have h1' : (γ₁ * yCoord z - 1) * x1Coord z = 0 := by
        linear_combination h1 - hδ1 * yCoord z * x2Coord z
      by_cases hγ2 : γ₂ = 0
      · have h2' : (δ₂ * yCoord z - 1) * x2Coord z = 0 := by
          linear_combination h2 - hγ2 * yCoord z * x1Coord z
        by_cases hgd : γ₁ = δ₂
        · left
          have hy_eq : γ₁ * yCoord z - 1 = 0 := by
            by_contra hne
            have hx1 := (mul_eq_zero.mp h1').resolve_left hne
            have h2g : (γ₁ * yCoord z - 1) * x2Coord z = 0 := by
              linear_combination h2' + hgd * yCoord z * x2Coord z
            rw [hx1, (mul_eq_zero.mp h2g).resolve_left hne] at h3; norm_num at h3
          have hsum : (1 - γ₁) * (x1Coord z + x2Coord z) = 1 := by
            linear_combination h3 + hγ2 * x1Coord z + hδ1 * x2Coord z - hgd * x2Coord z
          have hγ1_1 : γ₁ ≠ 1 := fun h ↦ by rw [h] at hsum; norm_num at hsum
          have h1g : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_1.symm
          refine ⟨hδ1, hγ2, hgd, hγ1_1, (1 - γ₁) * x1Coord z, eq_recessiveLethalPt_iff.mpr
            ⟨by field_simp [h1g], ?_, ?_⟩⟩
          · apply mul_left_cancel₀ h1g; rw [mul_div_cancel₀ _ h1g]; linear_combination hsum
          · apply mul_left_cancel₀ hγ1; field_simp [hγ1]; linear_combination hy_eq
        · right; left; refine ⟨hδ1, hγ2, hgd, ?_⟩
          rcases mul_eq_zero.mp h1' with hy1 | hx1
          · have hdy : δ₂ * yCoord z - 1 ≠ 0 := fun h ↦ hgd (by
              apply mul_right_cancel₀ hy0; linear_combination hy1 - h)
            exact Or.inl (axis_x1_sol hγ1 hγ2 ((mul_eq_zero.mp h2').resolve_left hdy) h1' h3)
          · exact Or.inr (axis_x2_sol hδ2 hδ1 hx1 h2' h3)
      · right; right; left; refine ⟨hδ1, hγ2, ?_⟩
        rcases mul_eq_zero.mp h1' with hy1 | hx1
        · left
          have hy_val : yCoord z = 1 / γ₁ := by
            apply mul_left_cancel₀ hγ1; field_simp [hγ1]; linear_combination hy1
          obtain ⟨hγ1_1, hden, hx1_val, hx2_val⟩ :=
            off_axis_tri_sol γ₁ γ₂ δ₂ (x1Coord z) (x2Coord z) hγ2
              (by linear_combination γ₁ * h2 - (γ₂ * x1Coord z + δ₂ * x2Coord z) * hy1)
              (by linear_combination h3 + hδ1 * x2Coord z)
          exact ⟨hγ1_1, hden, eq_recessiveLethalPt_iff.mpr ⟨hx1_val, hx2_val, hy_val⟩⟩
        · exact Or.inr (axis_x2_sol hδ2 hδ1 hx1
            (by linear_combination h2 - γ₂ * yCoord z * hx1) h3)
    · by_cases hγ2 : γ₂ = 0
      · right; right; right; left
        have hγ1 : γ₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hγ2])
        have hδ2 : δ₂ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hγ2])
        have h2' : (δ₂ * yCoord z - 1) * x2Coord z = 0 := by
          linear_combination h2 - hγ2 * yCoord z * x1Coord z
        refine ⟨hδ1, hγ2, ?_⟩
        rcases mul_eq_zero.mp h2' with hy2 | hx2
        · left
          have hy_val : yCoord z = 1 / δ₂ := by
            apply mul_left_cancel₀ hδ2; field_simp [hδ2]; linear_combination hy2
          obtain ⟨hδ2_1, hden, hx2_val, hx1_val⟩ :=
            off_axis_tri_sol δ₂ δ₁ γ₁ (x2Coord z) (x1Coord z) hδ1
              (by linear_combination δ₂ * h1 - (γ₁ * x1Coord z + δ₁ * x2Coord z) * hy2)
              (by linear_combination h3 + hγ2 * x1Coord z)
          rw [show δ₂ + δ₁ - γ₁ = δ₁ + δ₂ - γ₁ by ring] at hden hx1_val hx2_val
          exact ⟨hδ2_1, hden, eq_recessiveLethalPt_iff.mpr ⟨hx1_val, hx2_val, hy_val⟩⟩
        · exact Or.inr (axis_x1_sol hγ1 hγ2 hx2
            (by linear_combination h1 - δ₁ * yCoord z * hx2) h3)
      · right; right; right; right
        set den := ((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * yCoord z + (1 - δ₁ - δ₂)
        have hden_eq : den * x1Coord z = δ₁ * yCoord z := by
          linear_combination (δ₁ * yCoord z) * h3 - (1 - δ₁ - δ₂) * h1
        have hden_ne : den ≠ 0 := fun h0 ↦
          mul_ne_zero hδ1 hy0 (by rw [h0, zero_mul] at hden_eq; exact hden_eq.symm)
        have hx1_val : x1Coord z = (δ₁ * yCoord z) / den := by
          apply mul_left_cancel₀ hden_ne; rw [mul_div_cancel₀ _ hden_ne, hden_eq]
        have hx2_val : x2Coord z = (1 - γ₁ * yCoord z) / den := by
          apply mul_left_cancel₀ (mul_ne_zero hδ1 hy0)
          rw [show δ₁ * yCoord z * x2Coord z = (1 - γ₁ * yCoord z) * x1Coord z by
            linear_combination h1, hx1_val]; field_simp [hden_ne, hδ1, hy0]
        exact ⟨hδ1, hγ2, yCoord z, hquad, hden_ne,
          eq_recessiveLethalPt_iff.mpr ⟨hx1_val, hx2_val, rfl⟩⟩
  · rintro (rfl | ⟨hδ1, hγ2, hgd, hγ1_1, lam, rfl⟩ |
      ⟨hδ1, hγ2, _, ⟨hγ1_1, rfl⟩ | ⟨hδ2_1, rfl⟩⟩ |
      ⟨hδ1, _, ⟨hγ1_1, hden, rfl⟩ | ⟨hδ2_1, rfl⟩⟩ |
      ⟨_, hγ2, ⟨hδ2_1, hden, rfl⟩ | ⟨hγ1_1, rfl⟩⟩ | ⟨_, _, y, hquad, hden, rfl⟩)
    · exact gonosomalOp_zero
    · have hγ1 : γ₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hδ1])
      have h1g : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_1.symm
      rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right; subst hδ1; subst hγ2; subst hgd
      simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
      exact ⟨one_div_ne_zero hγ1, by field_simp [hγ1, h1g]; ring,
        by field_simp [hγ1, h1g]; ring, by field_simp [h1g]; ring⟩
    · subst hγ2; exact isFixedPt_axis_x1 (fun h0 ↦ hdet (by simp [h0, hδ1])) hγ1_1
    · subst hδ1; exact isFixedPt_axis_x2 (fun h0 ↦ hdet (by simp [h0, hγ2])) hδ2_1
    · have hγ1 : γ₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hδ1])
      have h1g : 1 - γ₁ ≠ 0 := sub_ne_zero.mpr hγ1_1.symm
      rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right; subst hδ1
      simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
      exact ⟨one_div_ne_zero hγ1, by field_simp [hγ1, h1g, hden]; ring,
        by field_simp [hγ1, h1g, hden]; ring, by field_simp [h1g, hden]; ring⟩
    · subst hδ1; exact isFixedPt_axis_x2 (fun h0 ↦ hdet (by simp [h0])) hδ2_1
    · have hδ2 : δ₂ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hγ2])
      have h1d : 1 - δ₂ ≠ 0 := sub_ne_zero.mpr hδ2_1.symm
      rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right; subst hγ2
      simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
      exact ⟨one_div_ne_zero hδ2, by field_simp [hδ2, h1d, hden]; ring,
        by field_simp [hδ2, h1d, hden]; ring, by field_simp [h1d, hden]; ring⟩
    · subst hγ2; exact isFixedPt_axis_x1 (fun h0 ↦ hdet (by simp [h0])) hγ1_1
    · have hy0 : y ≠ 0 := fun h ↦ by rw [h] at hquad; norm_num at hquad
      rw [isFixedPt_gonosomalOp_recessiveLethal_iff]; right
      set den := ((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂)
      simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
      exact ⟨hy0, by field_simp [hden]; ring, by field_simp [hden]; linear_combination -hquad,
        by field_simp [hden]; dsimp [den]; ring⟩

/-- Set equality form of the `γ₁ δ₂ - γ₂ δ₁ ≠ 0` fixed-point classification. -/
theorem fixedPoints_recessiveLethal_of_det_ne_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hdet : γ₁ * δ₂ - γ₂ * δ₁ ≠ 0) :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)) =
      {z | z = 0 ∨
        (δ₁ = 0 ∧ γ₂ = 0 ∧ γ₁ = δ₂ ∧ γ₁ ≠ 1 ∧ ∃ lam : ℝ,
          z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (lam / (1 - γ₁)) ((1 - lam) / (1 - γ₁)) (1 / γ₁)) ∨
        (δ₁ = 0 ∧ γ₂ = 0 ∧ γ₁ ≠ δ₂ ∧
          ((γ₁ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁)) ∨
            (δ₂ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂)))) ∨
        (δ₁ = 0 ∧ γ₂ ≠ 0 ∧
          ((γ₁ ≠ 1 ∧ γ₁ + γ₂ - δ₂ ≠ 0 ∧
              z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ - δ₂) / ((1 - γ₁) * (γ₁ + γ₂ - δ₂)))
                (γ₂ / ((1 - γ₁) * (γ₁ + γ₂ - δ₂))) (1 / γ₁)) ∨
            (δ₂ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 (1 / (1 - δ₂)) (1 / δ₂)))) ∨
        (δ₁ ≠ 0 ∧ γ₂ = 0 ∧
          ((δ₂ ≠ 1 ∧ δ₁ + δ₂ - γ₁ ≠ 0 ∧
              z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ / ((1 - δ₂) * (δ₁ + δ₂ - γ₁)))
                ((δ₂ - γ₁) / ((1 - δ₂) * (δ₁ + δ₂ - γ₁))) (1 / δ₂)) ∨
            (γ₁ ≠ 1 ∧ z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (1 / (1 - γ₁)) 0 (1 / γ₁)))) ∨
        (δ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ ∃ y : ℝ,
          (γ₁ * δ₂ - γ₂ * δ₁) * y ^ 2 - (γ₁ + δ₂) * y + 1 = 0 ∧
          ((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂) ≠ 0 ∧
          z = recessiveLethalPt γ₁ γ₂ δ₁ δ₂
            ((δ₁ * y) / (((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂)))
            ((1 - γ₁ * y) / (((1 - γ₁ - γ₂) * δ₁ - (1 - δ₁ - δ₂) * γ₁) * y + (1 - δ₁ - δ₂)))
            y)} :=
  Set.ext fun _ ↦ isFixedPt_recessiveLethal_of_det_ne_zero_iff hdet

end FixedPointClassification

/-! ### 3. Application: Mammalian dosage compensation and X-inactivation -/

section XInactivation
variable (γ₁ γ₂ δ₁ δ₂ : ℝ)

/-- Type-`(1, 2)` gonosomal `ℝ`-algebra modeling mammalian X-inactivation on `(XX, XY, X*Y)`. -/
abbrev XInactivationAlgebra : Type :=
  GonosomalModel (fun p i q ↦ recessiveLethalMaleConst γ₁ γ₂ δ₁ δ₂ i p q)
    (fun p i k ↦ recessiveLethalFemaleConst γ₁ γ₂ δ₁ δ₂ i p k)

/-- Explicit `ℝ`-algebra isomorphism between `RecessiveLethalAlgebra` and `XInactivationAlgebra`. -/
def xInactivationAlgEquiv :
    RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂ ≃ₙₐ[ℝ] XInactivationAlgebra γ₁ γ₂ δ₁ δ₂ :=
  GonosomalModel.swapAlgEquiv _ _

/-- `XInactivationAlgebra γ₁ γ₂ δ₁ δ₂` is a gonosomal `ℝ`-algebra of type `(1, 2)`. -/
theorem isGonosomalAlgebra_xInactivation :
    IsGonosomalAlgebra ℝ (XInactivationAlgebra γ₁ γ₂ δ₁ δ₂) 1 2 :=
  (isGonosomalAlgebra_recessiveLethal γ₁ γ₂ δ₁ δ₂).swap.of_algEquiv
    (xInactivationAlgEquiv γ₁ γ₂ δ₁ δ₂)

/-- Conjugacy of `gonosomalOp` on `RecessiveLethalAlgebra` and `XInactivationAlgebra`. -/
theorem areConjugateOperators_recessiveLethal_xInactivation :
    AreConjugateOperators ℝ (RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)
      (XInactivationAlgebra γ₁ γ₂ δ₁ δ₂) :=
  areConjugateOperators_iff_nonempty_algEquiv.mpr ⟨xInactivationAlgEquiv γ₁ γ₂ δ₁ δ₂⟩

/-- Fixed-point bijection between `RecessiveLethalAlgebra` and `XInactivationAlgebra`. -/
noncomputable def xInactivationFixedPointsEquiv :
    Function.fixedPoints (gonosomalOp (K := ℝ) (A := RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)) ≃
      Function.fixedPoints (gonosomalOp (K := ℝ) (A := XInactivationAlgebra γ₁ γ₂ δ₁ δ₂)) :=
  conjFixedPointsEquiv (xInactivationAlgEquiv γ₁ γ₂ δ₁ δ₂)

/-- Trajectory limit-point bijection between `RecessiveLethalAlgebra` and `XInactivationAlgebra`. -/
noncomputable def xInactivationLimitPointsEquiv :
    limitPoints (RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) ≃
      limitPoints (XInactivationAlgebra γ₁ γ₂ δ₁ δ₂) :=
  conjLimitPointsEquiv (isGonosomalAlgebra_recessiveLethal γ₁ γ₂ δ₁ δ₂)
    (xInactivationAlgEquiv γ₁ γ₂ δ₁ δ₂)

end XInactivation

end Papers.arxiv_2304_01540

end
