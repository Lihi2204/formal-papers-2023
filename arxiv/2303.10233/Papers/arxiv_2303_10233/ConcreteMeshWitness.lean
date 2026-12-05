module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Pestana, David J. Silvester, "Fast
   solution of incompressible flow problems with two-level pressure approximation",
   arXiv:2303.10233, https://arxiv.org/abs/2303.10233, DOI:
   https://doi.org/10.1007/s00211-024-01420-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10233.InfSupAndIdealPrecond
public import Papers.arxiv_2303_10233.OseenPreconditioning
public import Papers.arxiv_2303_10233.PressureMassMatrix
public import Papers.arxiv_2303_10233.SingularPreconditionedMinres

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concrete Two-Triangle Unit-Square Instantiation of Enriched `P1*` Mixed Systems

This module constructs a concrete two-dimensional finite element mesh on the open unit square
`(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` bisected along the diagonal `x₀ = x₁` into two right
triangles, equips it with the four continuous piecewise-linear `P1` Lagrange nodal hat basis
functions and two elementwise-constant indicators, and jointly instantiates the enriched pressure
mass matrix, singular preconditioned MINRES, ideal block-diagonal preconditioner, singular inf-sup
pencil, enclosed-flow two-dimensional nullspace, two-field PCD nullspace equality, and two-stage
residual jump theorems under standard Lean axioms only.

## Main declarations

- `unitSquare2D`, `unitSquare2D_isOpen`, `unitSquare2D_isConnected`, `unitSquare2D_isBounded`
- `unitSquareTriangles`, `unitSquareTriangles_isElementDecomposition`
- `unitSquareP1Basis`, `unitSquareP1Basis_isLagrangePressureBasis`
- `unitSquareDivVel`, `unitSquareEnclosedDivVel`, `unitSquareConvection`, `unitSquareStepOneVel`
- `unitSquare_p1Star_prop1_massMatrix`, `unitSquare_p1Star_rem2_and_minres`,
  `unitSquare_p1Star_idealPrecond_and_infSupPencil`, `unitSquare_p1Star_oseen_and_twoStage`,
  `unitSquare_p1Star_enclosedFlow_twoDim_ker`

## Source correspondence

Concrete two-triangle `P1*` finite element mesh instantiation (`(0, 1)²` bisected into two right
triangles, cf. the bisected-square `P2--P1*` meshes in `\label{ex:2d_cavity}` and
`\label{ex.cavity}` of `two_level_pressure.tex`,
`arXiv:2303.10233`) jointly inhabiting Proposition 1, Remark 2, Algorithm 3 and Section 2.2,
Section 2.4, and Section 3 / Proposition 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10233

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Open Unit Square Domain and Two-Triangle Mesh Decomposition -/

section UnitSquareGeometry

/-- The open unit square `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1} := by
  rfl

/-- Membership characterization of `unitSquare2D`. -/
@[simp]
theorem mem_unitSquare2D (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare2D ↔ x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 := by
  rfl

private lemma toLp_vec2_apply_zero (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 0 = a := rfl

private lemma toLp_vec2_apply_one (a b : ℝ) : (WithLp.toLp 2 ![a, b]) 1 = b := rfl

private lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma toLp_vec2_mem_unitSquare2D {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : WithLp.toLp 2 ![a, b] ∈ unitSquare2D :=
  ⟨ha, hb⟩

/-- The open unit square `(0, 1)²` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem unitSquare2D_isOpen : IsOpen unitSquare2D := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  rw [unitSquare2D_def]
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

/-- The open unit square `(0, 1)²` is connected (being nonempty and convex). -/
theorem unitSquare2D_isConnected : IsConnected unitSquare2D := by
  have hne : unitSquare2D.Nonempty := by
    refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)], ?_⟩
    exact toLp_vec2_mem_unitSquare2D (by norm_num) (by norm_num)
  have hconv : Convex ℝ unitSquare2D := by
    intro x hx y hy a b ha hb hab
    simp only [mem_unitSquare2D, Set.mem_Ioo] at hx hy ⊢
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      constructor <;> constructor <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
  exact ⟨hne, hconv.isPreconnected⟩

/-- The open unit square `(0, 1)²` is bounded. -/
theorem unitSquare2D_isBounded : Bornology.IsBounded unitSquare2D := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [mem_unitSquare2D, Set.mem_Ioo] at hx
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]

/-- Two right triangles partitioning `(0, 1)²` along the diagonal `x₀ = x₁`:
`unitSquareTriangles 0` is the lower-right triangle (`x₁ ≤ x₀`) and `unitSquareTriangles 1` is the
upper-left triangle (`x₀ < x₁`). -/
def unitSquareTriangles : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 ≤ x 0}
  | 1 => {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 0 < x 1}

/-- Definitional unfolding of `unitSquareTriangles`. -/
theorem unitSquareTriangles_def :
    unitSquareTriangles = fun j : Fin 2 ↦
      match j with
      | 0 => {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 ≤ x 0}
      | 1 => {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 0 < x 1} := by
  ext j x
  match j with
  | 0 => rfl
  | 1 => rfl

/-- Characterization of the lower-right triangle `unitSquareTriangles 0`. -/
@[simp]
theorem unitSquareTriangles_zero :
    unitSquareTriangles 0 =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 ≤ x 0} := by
  rfl

/-- Characterization of the upper-left triangle `unitSquareTriangles 1`. -/
@[simp]
theorem unitSquareTriangles_one :
    unitSquareTriangles 1 =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 0 < x 1} := by
  rfl

private def diagSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 = x 1}
  add_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢
    linarith
  zero_mem' := by simp
  smul_mem' := fun c x hx ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx]

private lemma volume_diagSubmodule_eq_zero :
    volume (diagSubmodule : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  refine Measure.addHaar_submodule volume diagSubmodule ?_
  intro htop
  have hmem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ diagSubmodule := by
    rw [htop]; exact Submodule.mem_top
  change (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 = (WithLp.toLp 2 ![(1 : ℝ), 0]) 1 at hmem
  rw [toLp_vec2_apply_zero, toLp_vec2_apply_one] at hmem
  norm_num at hmem

private lemma isOpen_lowerRightStrict :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 < x 0} := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have heq :
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 < x 0} =
        unitSquare2D ∩ {x | x 1 < x 0} := by
    ext x; simp [and_assoc]
  rw [heq]
  exact unitSquare2D_isOpen.inter (isOpen_lt h1 h0)

private lemma isOpen_unitSquareTriangles_one : IsOpen (unitSquareTriangles 1) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have heq : unitSquareTriangles 1 = unitSquare2D ∩ {x | x 0 < x 1} := by
    ext x; simp [and_assoc]
  rw [heq]
  exact unitSquare2D_isOpen.inter (isOpen_lt h0 h1)

/-- The two right triangles form a valid element decomposition of `unitSquare2D`. -/
theorem unitSquareTriangles_isElementDecomposition :
    IsElementDecomposition unitSquare2D unitSquareTriangles := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have hS0_sub :
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 < x 0} ⊆
        interior (unitSquareTriangles 0) :=
    interior_maximal (fun x ⟨hx0, hx1, hlt⟩ ↦ ⟨hx0, hx1, hlt.le⟩) isOpen_lowerRightStrict
  have hT1_int : interior (unitSquareTriangles 1) = unitSquareTriangles 1 :=
    isOpen_unitSquareTriangles_one.interior_eq
  rw [isElementDecomposition_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    match j with
    | 0 =>
      have heq : unitSquareTriangles 0 = unitSquare2D ∩ {x | x 1 ≤ x 0} := by
        ext x; simp [and_assoc]
      rw [heq]
      exact unitSquare2D_isOpen.measurableSet.inter (isClosed_le h1 h0).measurableSet
    | 1 => exact isOpen_unitSquareTriangles_one.measurableSet
  · intro j
    match j with
    | 0 =>
      refine ⟨WithLp.toLp 2 ![(3 / 4 : ℝ), (1 / 4 : ℝ)], hS0_sub ?_⟩
      change (3 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (1 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (1 / 4 : ℝ) < 3 / 4
      norm_num
    | 1 =>
      rw [hT1_int]
      refine ⟨WithLp.toLp 2 ![(1 / 4 : ℝ), (3 / 4 : ℝ)], ?_⟩
      change (1 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (3 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (1 / 4 : ℝ) < 3 / 4
      norm_num
  · intro j x hx
    have hx' : x ∈ unitSquareTriangles j := interior_subset hx
    match j with
    | 0 => exact ⟨hx'.1, hx'.2.1⟩
    | 1 => exact ⟨hx'.1, hx'.2.1⟩
  · intro j
    match j with
    | 0 =>
      refine measure_mono_null (fun x ⟨hxT, hxInt⟩ ↦ ?_) volume_diagSubmodule_eq_zero
      change x 0 = x 1
      have hnotlt : ¬ x 1 < x 0 := fun hlt ↦ hxInt (hS0_sub ⟨hxT.1, hxT.2.1, hlt⟩)
      linarith [hxT.2.2]
    | 1 => rw [hT1_int, Set.sdiff_self, measure_empty]
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1' : x ∈ unitSquareTriangles j₁ := interior_subset hx1
    have h2' : x ∈ unitSquareTriangles j₂ := interior_subset hx2
    match j₁, j₂ with
    | 0, 0 => exact hne rfl
    | 0, 1 => linarith [h1'.2.2, h2'.2.2]
    | 1, 0 => linarith [h1'.2.2, h2'.2.2]
    | 1, 1 => exact hne rfl
  · refine measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_) volume_diagSubmodule_eq_zero
    change x 0 = x 1
    have hnot0 : x ∉ interior (unitSquareTriangles 0) :=
      fun h ↦ hxU (Set.mem_iUnion.mpr ⟨0, h⟩)
    have hnot1 : x ∉ interior (unitSquareTriangles 1) :=
      fun h ↦ hxU (Set.mem_iUnion.mpr ⟨1, h⟩)
    have h1 : ¬ x 1 < x 0 := fun hlt ↦ hnot0 (hS0_sub ⟨hxΩ.1, hxΩ.2, hlt⟩)
    have h2 : ¬ x 0 < x 1 := fun hlt ↦ hnot1 (by rw [hT1_int]; exact ⟨hxΩ.1, hxΩ.2, hlt⟩)
    linarith

end UnitSquareGeometry

/-! ### 2. Continuous `P1` Lagrange Nodal Hat Basis on the Two-Triangle Mesh -/

section P1LagrangeBasis

/-- Continuous piecewise-linear `P1` Lagrange nodal hat basis on the two-triangle unit square
mesh: `φ 0` at `(0, 0)`, `φ 1` at `(1, 0)`, `φ 2` at `(0, 1)`, and `φ 3` at `(1, 1)`. -/
def unitSquareP1Basis : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => 1 - max (x 0) (x 1)
  | 1, x => max (x 0 - x 1) 0
  | 2, x => max (x 1 - x 0) 0
  | 3, x => min (x 0) (x 1)

/-- Definitional unfolding of `unitSquareP1Basis`. -/
theorem unitSquareP1Basis_def :
    unitSquareP1Basis = fun i : Fin 4 ↦ fun x : EuclideanSpace ℝ (Fin 2) ↦
      match i with
      | 0 => 1 - max (x 0) (x 1)
      | 1 => max (x 0 - x 1) 0
      | 2 => max (x 1 - x 0) 0
      | 3 => min (x 0) (x 1) := by
  ext i x
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- Evaluation of the nodal hat function at `(0, 0)`. -/
@[simp]
theorem unitSquareP1Basis_zero (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareP1Basis 0 x = 1 - max (x 0) (x 1) := by
  rfl

/-- Evaluation of the nodal hat function at `(1, 0)`. -/
@[simp]
theorem unitSquareP1Basis_one (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareP1Basis 1 x = max (x 0 - x 1) 0 := by
  rfl

/-- Evaluation of the nodal hat function at `(0, 1)`. -/
@[simp]
theorem unitSquareP1Basis_two (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareP1Basis 2 x = max (x 1 - x 0) 0 := by
  rfl

/-- Evaluation of the nodal hat function at `(1, 1)`. -/
@[simp]
theorem unitSquareP1Basis_three (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareP1Basis 3 x = min (x 0) (x 1) := by
  rfl

/-- The four `P1` nodal hat functions form a continuous Lagrange pressure basis on
`unitSquare2D`. -/
theorem unitSquareP1Basis_isLagrangePressureBasis :
    IsLagrangePressureBasis unitSquare2D unitSquareP1Basis := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  rw [isLagrangePressureBasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    match i with
    | 0 => exact (continuous_const.sub (h0.max h1)).continuousOn
    | 1 => exact ((h0.sub h1).max continuous_const).continuousOn
    | 2 => exact ((h1.sub h0).max continuous_const).continuousOn
    | 3 => exact (h0.min h1).continuousOn
  · intro x _
    rw [Fin.sum_univ_four]
    simp only [unitSquareP1Basis_zero, unitSquareP1Basis_one, unitSquareP1Basis_two,
      unitSquareP1Basis_three]
    by_cases hle : x 1 ≤ x 0
    · rw [max_eq_left hle, min_eq_right hle, max_eq_left (sub_nonneg.mpr hle),
        max_eq_right (sub_nonpos.mpr hle)]
      ring
    · have hlt : x 0 ≤ x 1 := le_of_not_ge hle
      rw [max_eq_right hlt, min_eq_left hlt, max_eq_right (sub_nonpos.mpr hlt),
        max_eq_left (sub_nonneg.mpr hlt)]
      ring
  · intro c hc
    have e0 := hc _ (toLp_vec2_mem_unitSquare2D (a := 1 / 4) (b := 1 / 8)
      (by norm_num) (by norm_num))
    have e1 := hc _ (toLp_vec2_mem_unitSquare2D (a := 3 / 4) (b := 1 / 8)
      (by norm_num) (by norm_num))
    have e2 := hc _ (toLp_vec2_mem_unitSquare2D (a := 1 / 8) (b := 3 / 4)
      (by norm_num) (by norm_num))
    have e3 := hc _ (toLp_vec2_mem_unitSquare2D (a := 3 / 4) (b := 5 / 8)
      (by norm_num) (by norm_num))
    simp only [Fin.sum_univ_four, unitSquareP1Basis_zero, unitSquareP1Basis_one,
      unitSquareP1Basis_two, unitSquareP1Basis_three, vec2_zero, vec2_one] at e0 e1 e2 e3
    norm_num [max_def, min_def] at e0 e1 e2 e3
    ext i
    match i with
    | 0 => simp only [Pi.zero_apply]; linarith
    | 1 => simp only [Pi.zero_apply]; linarith
    | 2 => simp only [Pi.zero_apply]; linarith
    | 3 => simp only [Pi.zero_apply]; linarith

/-- The continuous `P1` pressure mass block on `unitSquare2D` is positive definite. -/
theorem unitSquare_continuousPressureMassMatrix_posDef :
    (continuousPressureMassMatrix unitSquare2D unitSquareP1Basis).PosDef := by
  set Q₁ := continuousPressureMassMatrix unitSquare2D unitSquareP1Basis
  set M_Q := pressureMassMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles
  have hQ₁_symm : Q₁.IsSymm := by
    ext i j
    simp only [Q₁, Matrix.transpose_apply, continuousPressureMassMatrix_apply, mul_comm]
  have hMQ_psd : M_Q.PosSemidef :=
    pressureMassMatrix_posSemidef unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hQ₁_symm, fun c hc ↦ ?_⟩
  set p : Fin 4 ⊕ Fin 2 → ℝ := Sum.elim c 0
  have hquad : p ⬝ᵥ (M_Q *ᵥ p) = c ⬝ᵥ (Q₁ *ᵥ c) := by
    simp only [p, M_Q, Q₁, pressureMassMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
  have hnn : 0 ≤ c ⬝ᵥ (Q₁ *ᵥ c) := by
    rw [← hquad]
    simpa only [star_trivial] using hMQ_psd.dotProduct_mulVec_nonneg p
  refine lt_of_le_of_ne (by simpa only [star_trivial] using hnn) (Ne.symm fun h0 ↦ hc ?_)
  have hp0 : p ⬝ᵥ (M_Q *ᵥ p) = 0 := by simpa only [star_trivial, hquad] using h0
  have hMp : M_Q *ᵥ p = 0 := (hMQ_psd.dotProduct_mulVec_zero_iff).mp (by simpa using hp0)
  obtain ⟨α, hα⟩ :=
    (pressureMassMatrix_mulVec_eq_zero_iff unitSquare2D_isOpen unitSquare2D_isConnected
      unitSquare2D_isBounded unitSquareTriangles_isElementDecomposition
      unitSquareP1Basis_isLagrangePressureBasis p).mp hMp
  have hα0 : α = 0 := by
    have h := congrFun hα (Sum.inr 0)
    simp only [p, Sum.elim_inr, Pi.zero_apply, Pi.smul_apply, pressureNullVec_inr, smul_eq_mul,
      mul_neg, mul_one] at h
    linarith
  ext i
  have h := congrFun hα (Sum.inl i)
  simp only [p, Sum.elim_inl, hα0, zero_smul, Pi.zero_apply] at h
  exact h

/-- The discontinuous `P0` pressure mass block on `unitSquare2D` is positive definite. -/
theorem unitSquare_discontinuousPressureMassMatrix_posDef :
    (discontinuousPressureMassMatrix unitSquare2D unitSquareTriangles).PosDef :=
  discontinuousPressureMassMatrix_posDef unitSquare2D_isBounded
    unitSquareTriangles_isElementDecomposition

end P1LagrangeBasis

/-! ### 3. Concrete Velocity Divergence Families, Convection Matrix, and Exact Integrals -/

section ConcreteOperators

/-- Concrete 3-DOF open-boundary velocity divergence family on `(0, 1)²`:
`divVel 0 x = 1`, `divVel 1 x = x 0 - x 1`, `divVel 2 x = (x 0 - x 1) ^ 3`. -/
def unitSquareDivVel : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, _ => 1
  | 1, x => x 0 - x 1
  | 2, x => (x 0 - x 1) ^ 3

/-- Definitional unfolding of `unitSquareDivVel`. -/
theorem unitSquareDivVel_def :
    unitSquareDivVel = fun m : Fin 3 ↦ fun x : EuclideanSpace ℝ (Fin 2) ↦
      match m with
      | 0 => 1
      | 1 => x 0 - x 1
      | 2 => (x 0 - x 1) ^ 3 := by
  ext m x
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- Evaluation of the zeroth mode of `unitSquareDivVel`. -/
@[simp]
theorem unitSquareDivVel_zero (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareDivVel 0 x = 1 := by
  rfl

/-- Evaluation of the first mode of `unitSquareDivVel`. -/
@[simp]
theorem unitSquareDivVel_one (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareDivVel 1 x = x 0 - x 1 := by
  rfl

/-- Evaluation of the second mode of `unitSquareDivVel`. -/
@[simp]
theorem unitSquareDivVel_two (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareDivVel 2 x = (x 0 - x 1) ^ 3 := by
  rfl

/-- Concrete 3-DOF zero-mean (enclosed-flow) velocity divergence family on `(0, 1)²`:
`x 0 - x 1`, `(x 0 - x 1) ^ 3`, and `x 0 - 1 / 2`. -/
noncomputable def unitSquareEnclosedDivVel : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => x 0 - x 1
  | 1, x => (x 0 - x 1) ^ 3
  | 2, x => x 0 - 1 / 2

/-- Definitional unfolding of `unitSquareEnclosedDivVel`. -/
theorem unitSquareEnclosedDivVel_def :
    unitSquareEnclosedDivVel = fun m : Fin 3 ↦ fun x : EuclideanSpace ℝ (Fin 2) ↦
      match m with
      | 0 => x 0 - x 1
      | 1 => (x 0 - x 1) ^ 3
      | 2 => x 0 - 1 / 2 := by
  ext m x
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- Evaluation of the zeroth mode of `unitSquareEnclosedDivVel`. -/
@[simp]
theorem unitSquareEnclosedDivVel_zero (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareEnclosedDivVel 0 x = x 0 - x 1 := by
  rfl

/-- Evaluation of the first mode of `unitSquareEnclosedDivVel`. -/
@[simp]
theorem unitSquareEnclosedDivVel_one (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareEnclosedDivVel 1 x = (x 0 - x 1) ^ 3 := by
  rfl

/-- Evaluation of the second mode of `unitSquareEnclosedDivVel`. -/
@[simp]
theorem unitSquareEnclosedDivVel_two (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareEnclosedDivVel 2 x = x 0 - 1 / 2 := by
  rfl

/-- Nonzero skew-symmetric discrete convection matrix on `Fin 3` with a `2 × 2` skew block on
indices `0` and `1`. -/
def unitSquareConvection : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]

/-- Definitional unfolding of `unitSquareConvection`. -/
theorem unitSquareConvection_def :
    unitSquareConvection = Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] := by
  rfl

/-- Entrywise evaluation of `unitSquareConvection`. -/
@[simp]
theorem unitSquareConvection_apply (i j : Fin 3) :
    unitSquareConvection i j =
      (![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) i j := by
  rw [unitSquareConvection_def, Matrix.of_apply]

/-- `unitSquareConvection` is skew-symmetric. -/
theorem unitSquareConvection_skew : unitSquareConvectionᵀ = -unitSquareConvection := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `unitSquareConvection` is nonzero. -/
theorem unitSquareConvection_ne_zero : unitSquareConvection ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- Concrete nonzero velocity vector `![0, -2, 5]` that is `P1`-weakly divergence-free
(`B₁ *ᵥ u₁ = 0`) yet fails elementwise incompressibility (`B₀ *ᵥ u₁ ≠ 0`). -/
def unitSquareStepOneVel : Fin 3 → ℝ :=
  ![0, -2, 5]

/-- Definitional unfolding of `unitSquareStepOneVel`. -/
theorem unitSquareStepOneVel_def : unitSquareStepOneVel = ![0, -2, 5] := by
  rfl

/-- Zeroth entry of `unitSquareStepOneVel`. -/
@[simp]
theorem unitSquareStepOneVel_zero : unitSquareStepOneVel 0 = 0 := by
  rfl

/-- First entry of `unitSquareStepOneVel`. -/
@[simp]
theorem unitSquareStepOneVel_one : unitSquareStepOneVel 1 = -2 := by
  rfl

/-- Second entry of `unitSquareStepOneVel`. -/
@[simp]
theorem unitSquareStepOneVel_two : unitSquareStepOneVel 2 = 5 := by
  rfl

/-- `unitSquareStepOneVel` is nonzero. -/
theorem unitSquareStepOneVel_ne_zero : unitSquareStepOneVel ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

private lemma continuous_integrableOn_unitSquare2D {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) : IntegrableOn f unitSquare2D volume :=
  (hf.continuousOn.integrableOn_compact unitSquare2D_isBounded.isCompact_closure).mono_set
    subset_closure

/-- Every mode of `unitSquareDivVel` is integrable on `unitSquare2D`. -/
theorem unitSquareDivVel_integrableOn (m : Fin 3) :
    IntegrableOn (unitSquareDivVel m) unitSquare2D volume := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  match m with
  | 0 => exact continuous_integrableOn_unitSquare2D continuous_const
  | 1 => exact continuous_integrableOn_unitSquare2D (h0.sub h1)
  | 2 => exact continuous_integrableOn_unitSquare2D ((h0.sub h1).pow 3)

/-- Every mode of `unitSquareEnclosedDivVel` is integrable on `unitSquare2D`. -/
theorem unitSquareEnclosedDivVel_integrableOn (m : Fin 3) :
    IntegrableOn (unitSquareEnclosedDivVel m) unitSquare2D volume := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  match m with
  | 0 => exact continuous_integrableOn_unitSquare2D (h0.sub h1)
  | 1 => exact continuous_integrableOn_unitSquare2D ((h0.sub h1).pow 3)
  | 2 => exact continuous_integrableOn_unitSquare2D (h0.sub continuous_const)

private noncomputable def toProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma toProdEquiv_symm_apply (p : ℝ × ℝ) :
    toProdEquiv.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  match i with
  | 0 => rfl
  | 1 => rfl

private lemma volume_preserving_toProdEquiv :
    MeasurePreserving toProdEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

private lemma setIntegral_unitSquare2D_eq_prod (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in unitSquare2D, f x =
      ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        f (WithLp.toLp 2 ![p.1, p.2]) ∂(volume.prod volume) := by
  have hpre : toProdEquiv.symm ⁻¹' unitSquare2D = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp [toProdEquiv_symm_apply]
  have hmp : MeasurePreserving toProdEquiv.symm volume volume :=
    volume_preserving_toProdEquiv.symm
  rw [← hmp.setIntegral_preimage_emb toProdEquiv.symm.measurableEmbedding f unitSquare2D, hpre,
    Measure.volume_eq_prod]
  simp_rw [toProdEquiv_symm_apply]

private lemma setIntegral_triangle_eq_indicator (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in unitSquareTriangles j, f x =
      ∫ x in unitSquare2D, (unitSquareTriangles j).indicator f x := by
  rw [setIntegral_indicator (unitSquareTriangles_isElementDecomposition.measurableSet j)]
  have hinter : unitSquare2D ∩ unitSquareTriangles j = unitSquareTriangles j := by
    ext x
    match j with
    | 0 => simp only [Set.mem_inter_iff, mem_unitSquare2D, unitSquareTriangles_zero,
        Set.mem_ofPred_eq]; tauto
    | 1 => simp only [Set.mem_inter_iff, mem_unitSquare2D, unitSquareTriangles_one,
        Set.mem_ofPred_eq]; tauto
  rw [hinter]

private lemma setIntegral_unitSquare2D_eq_zero_of_swap_neg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hneg : ∀ a b : ℝ, f (WithLp.toLp 2 ![b, a]) = -f (WithLp.toLp 2 ![a, b])) :
    ∫ x in unitSquare2D, f x = 0 := by
  have hswap :
      ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          f (WithLp.toLp 2 ![p.1, p.2]) ∂(volume.prod volume) =
        -(∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          f (WithLp.toLp 2 ![p.1, p.2]) ∂(volume.prod volume)) := by
    calc
      ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          f (WithLp.toLp 2 ![p.1, p.2]) ∂(volume.prod volume)
        = ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            f (WithLp.toLp 2 ![p.swap.1, p.swap.2]) ∂(volume.prod volume) :=
          (MeasureTheory.setIntegral_prod_swap (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1)
            (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 ![p.1, p.2]))).symm
      _ = ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            -f (WithLp.toLp 2 ![p.1, p.2]) ∂(volume.prod volume) := by
          congr 1; ext ⟨a, b⟩; exact hneg a b
      _ = -(∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            f (WithLp.toLp 2 ![p.1, p.2]) ∂(volume.prod volume)) := integral_neg _
  rw [setIntegral_unitSquare2D_eq_prod]
  linarith

private lemma setIntegral_unitSquareTriangles_zero_sub_pow (k : ℕ) :
    ∫ x in unitSquareTriangles 0, (x 0 - x 1) ^ k =
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set g : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ k else 0
  have hpre :
      ∫ x in unitSquareTriangles 0, (x 0 - x 1) ^ k =
        ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g p ∂(volume.prod volume) := by
    rw [setIntegral_triangle_eq_indicator 0, setIntegral_unitSquare2D_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨a, b⟩ hab ↦ ?_
    simp only [Set.mem_prod] at hab
    by_cases hle : b ≤ a
    · have hmem : WithLp.toLp 2 ![a, b] ∈ unitSquareTriangles 0 := ⟨hab.1, hab.2, hle⟩
      simp only [g, hle, ite_true, Set.indicator_of_mem hmem, vec2_zero, vec2_one]
    · have hmem : WithLp.toLp 2 ![a, b] ∉ unitSquareTriangles 0 := fun hm ↦ hle hm.2.2
      simp only [g, hle, ite_false, Set.indicator_of_notMem hmem]
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ k :=
      (continuous_fst.sub continuous_snd).pow k
    have hbase : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ k)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hind_eq : g = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ (p.1 - p.2) ^ k) := by
      ext ⟨a, b⟩; by_cases h : b ≤ a <;> simp [g, h]
    rw [hind_eq]
    exact hbase.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  rw [hpre, MeasureTheory.setIntegral_prod g hg_int]
  have hinner :
      ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        (∫ b in Set.Ioo (0 : ℝ) 1, g (a, b)) = a ^ (k + 1) / ((k : ℝ) + 1) := by
    intro a ha
    have hind_a : (fun b : ℝ ↦ g (a, b)) = (Set.Iic a).indicator (fun b ↦ (a - b) ^ k) := by
      ext b; by_cases h : b ≤ a <;> simp [g, h]
    have hinter_a : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic a = Set.Ioc (0 : ℝ) a := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨⟨hb0, _⟩, hba⟩ ↦ ⟨hb0, hba⟩,
        fun ⟨hb0, hba⟩ ↦ ⟨⟨hb0, lt_of_le_of_lt hba ha.2⟩, hba⟩⟩
    rw [hind_a, setIntegral_indicator measurableSet_Iic, hinter_a,
      ← intervalIntegral.integral_of_le ha.1.le,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ k) a, sub_self, sub_zero, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero, div_div]
  congr 1
  push_cast
  ring

private lemma setIntegral_unitSquareTriangles_one_sub_pow (k : ℕ) :
    ∫ x in unitSquareTriangles 1, (x 0 - x 1) ^ k =
      (-1 : ℝ) ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set S0 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 ∧ x 1 < x 0}
  have hpre0 :
      ∫ x in unitSquareTriangles 0, (x 0 - x 1) ^ k =
        ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          (if p.2 < p.1 then (p.1 - p.2) ^ k else 0) ∂(volume.prod volume) := by
    have hae : (unitSquareTriangles 0 : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] S0 := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun x ⟨hxT, hxnot⟩ ↦ ?_) volume_diagSubmodule_eq_zero, ?_⟩
      · change x 0 = x 1
        have hnotlt : ¬ x 1 < x 0 := fun hlt ↦ hxnot ⟨hxT.1, hxT.2.1, hlt⟩
        linarith [hxT.2.2]
      · have hemp : S0 \ unitSquareTriangles 0 = ∅ := by
          ext x
          simp only [Set.mem_sdiff, S0, unitSquareTriangles_zero, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2, hlt⟩, hnot⟩
          exact hnot ⟨h1, h2, hlt.le⟩
        rw [hemp, measure_empty]
    have hind : ∫ x in S0, (x 0 - x 1) ^ k =
        ∫ x in unitSquare2D, S0.indicator (fun y ↦ (y 0 - y 1) ^ k) x := by
      rw [setIntegral_indicator isOpen_lowerRightStrict.measurableSet]
      have hinter : unitSquare2D ∩ S0 = S0 := by
        ext x; simp only [S0, Set.mem_inter_iff, mem_unitSquare2D, Set.mem_ofPred_eq]; tauto
      rw [hinter]
    rw [setIntegral_congr_set hae, hind, setIntegral_unitSquare2D_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨a, b⟩ hab ↦ ?_
    simp only [Set.mem_prod] at hab
    by_cases hlt : b < a
    · have hmem : WithLp.toLp 2 ![a, b] ∈ S0 := ⟨hab.1, hab.2, hlt⟩
      simp only [hlt, ite_true, Set.indicator_of_mem hmem, vec2_zero, vec2_one]
    · have hmem : WithLp.toLp 2 ![a, b] ∉ S0 := fun hm ↦ hlt hm.2.2
      simp only [hlt, ite_false, Set.indicator_of_notMem hmem]
  have hpre1 :
      ∫ x in unitSquareTriangles 1, (x 0 - x 1) ^ k =
        ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          (if p.1 < p.2 then (p.1 - p.2) ^ k else 0) ∂(volume.prod volume) := by
    rw [setIntegral_triangle_eq_indicator 1, setIntegral_unitSquare2D_eq_prod]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨a, b⟩ hab ↦ ?_
    simp only [Set.mem_prod] at hab
    by_cases hlt : a < b
    · have hmem : WithLp.toLp 2 ![a, b] ∈ unitSquareTriangles 1 := ⟨hab.1, hab.2, hlt⟩
      simp only [hlt, ite_true, Set.indicator_of_mem hmem, vec2_zero, vec2_one]
    · have hmem : WithLp.toLp 2 ![a, b] ∉ unitSquareTriangles 1 := fun hm ↦ hlt hm.2.2
      simp only [hlt, ite_false, Set.indicator_of_notMem hmem]
  have hswap := MeasureTheory.setIntegral_prod_swap (μ := volume) (ν := volume)
    (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1)
    (fun p : ℝ × ℝ ↦ if p.1 < p.2 then (p.1 - p.2) ^ k else 0)
  rw [hpre1, ← hswap]
  have hcongr :
      (fun p : ℝ × ℝ ↦ if p.swap.1 < p.swap.2 then (p.swap.1 - p.swap.2) ^ k else 0) =
        fun p : ℝ × ℝ ↦ (-1 : ℝ) ^ k * (if p.2 < p.1 then (p.1 - p.2) ^ k else 0) := by
    ext ⟨a, b⟩
    simp only [Prod.swap_prod_mk]
    by_cases hlt : b < a
    · simp only [hlt, ite_true]
      have hsub : b - a = (-1 : ℝ) * (a - b) := by ring
      rw [hsub, mul_pow]
    · simp [hlt]
  rw [hcongr, integral_const_mul, ← hpre0, setIntegral_unitSquareTriangles_zero_sub_pow k]
  ring

/-- Every mode of `unitSquareEnclosedDivVel` has zero net integral over `unitSquare2D`. -/
theorem unitSquareEnclosedDivVel_integral_eq_zero (m : Fin 3) :
    ∫ x in unitSquare2D, unitSquareEnclosedDivVel m x = 0 := by
  match m with
  | 0 =>
    refine setIntegral_unitSquare2D_eq_zero_of_swap_neg fun a b ↦ ?_
    simp only [unitSquareEnclosedDivVel_zero, vec2_zero, vec2_one]
    ring
  | 1 =>
    refine setIntegral_unitSquare2D_eq_zero_of_swap_neg fun a b ↦ ?_
    simp only [unitSquareEnclosedDivVel_one, vec2_zero, vec2_one]
    ring
  | 2 =>
    rw [setIntegral_unitSquare2D_eq_prod]
    have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 - (1 / 2 : ℝ))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((continuous_fst.sub continuous_const).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hfun : (fun p : ℝ × ℝ ↦ unitSquareEnclosedDivVel 2 (WithLp.toLp 2 ![p.1, p.2])) =
        fun p : ℝ × ℝ ↦ p.1 - (1 / 2 : ℝ) := by
      ext ⟨a, b⟩; rfl
    rw [hfun, MeasureTheory.setIntegral_prod _ hint]
    have hinner : ∀ a : ℝ, (∫ _ in Set.Ioo (0 : ℝ) 1, (a - (1 / 2 : ℝ))) = a - 1 / 2 := by
      intro a
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    simp_rw [hinner]
    have hid_int : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      (continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hid_int intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num

private lemma unitSquare_B1_mulVec_stepOneVel :
    continuousDivergenceMatrix unitSquare2D unitSquareP1Basis unitSquareDivVel *ᵥ
      unitSquareStepOneVel = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, continuousDivergenceMatrix_apply,
    unitSquareStepOneVel_zero, unitSquareStepOneVel_one, unitSquareStepOneVel_two,
    unitSquareDivVel_one, unitSquareDivVel_two, mul_zero, zero_add, Pi.zero_apply]
  match i with
  | 0 =>
    have h1 : ∫ x in unitSquare2D, unitSquareP1Basis 0 x * (x 0 - x 1) = 0 := by
      refine setIntegral_unitSquare2D_eq_zero_of_swap_neg fun a b ↦ ?_
      simp only [unitSquareP1Basis_zero, vec2_zero, vec2_one, max_comm]
      ring
    have h3 : ∫ x in unitSquare2D, unitSquareP1Basis 0 x * (x 0 - x 1) ^ 3 = 0 := by
      refine setIntegral_unitSquare2D_eq_zero_of_swap_neg fun a b ↦ ?_
      simp only [unitSquareP1Basis_zero, vec2_zero, vec2_one, max_comm]
      ring
    rw [h1, h3]; ring
  | 1 =>
    have hφ1_eq : ∀ k : ℕ,
        ∫ x in unitSquare2D, unitSquareP1Basis 1 x * (x 0 - x 1) ^ k =
          ∫ x in unitSquareTriangles 0, (x 0 - x 1) ^ (k + 1) := by
      intro k
      rw [setIntegral_triangle_eq_indicator 0]
      refine setIntegral_congr_fun unitSquare2D_isOpen.measurableSet fun x hx ↦ ?_
      by_cases hle : x 1 ≤ x 0
      · have hmem : x ∈ unitSquareTriangles 0 := ⟨hx.1, hx.2, hle⟩
        simp only [unitSquareP1Basis_one, max_eq_left (sub_nonneg.mpr hle),
          Set.indicator_of_mem hmem]
        ring
      · have hmem : x ∉ unitSquareTriangles 0 := fun hm ↦ hle hm.2.2
        simp only [unitSquareP1Basis_one, max_eq_right (sub_nonpos.mpr (le_of_not_ge hle)),
          zero_mul, Set.indicator_of_notMem hmem]
    have h1 : ∫ x in unitSquare2D, unitSquareP1Basis 1 x * (x 0 - x 1) = 1 / 12 := by
      have h := hφ1_eq 1
      simp_rw [pow_one] at h
      rw [h, setIntegral_unitSquareTriangles_zero_sub_pow 2]
      norm_num
    have h3 : ∫ x in unitSquare2D, unitSquareP1Basis 1 x * (x 0 - x 1) ^ 3 = 1 / 30 := by
      rw [hφ1_eq 3, setIntegral_unitSquareTriangles_zero_sub_pow 4]
      norm_num
    rw [h1, h3]; norm_num
  | 2 =>
    have hφ2_eq : ∀ k : ℕ,
        ∫ x in unitSquare2D, unitSquareP1Basis 2 x * (x 0 - x 1) ^ k =
          -∫ x in unitSquareTriangles 1, (x 0 - x 1) ^ (k + 1) := by
      intro k
      rw [setIntegral_triangle_eq_indicator 1, ← integral_neg]
      refine setIntegral_congr_fun unitSquare2D_isOpen.measurableSet fun x hx ↦ ?_
      by_cases hlt : x 0 < x 1
      · have hmem : x ∈ unitSquareTriangles 1 := ⟨hx.1, hx.2, hlt⟩
        simp only [unitSquareP1Basis_two, max_eq_left (sub_nonneg.mpr hlt.le),
          Set.indicator_of_mem hmem]
        ring
      · have hmem : x ∉ unitSquareTriangles 1 := fun hm ↦ hlt hm.2.2
        simp only [unitSquareP1Basis_two, max_eq_right (sub_nonpos.mpr (le_of_not_gt hlt)),
          zero_mul, Set.indicator_of_notMem hmem, neg_zero]
    have h1 : ∫ x in unitSquare2D, unitSquareP1Basis 2 x * (x 0 - x 1) = -(1 / 12) := by
      have h := hφ2_eq 1
      simp_rw [pow_one] at h
      rw [h, setIntegral_unitSquareTriangles_one_sub_pow 2]
      norm_num
    have h3 : ∫ x in unitSquare2D, unitSquareP1Basis 2 x * (x 0 - x 1) ^ 3 = -(1 / 30) := by
      rw [hφ2_eq 3, setIntegral_unitSquareTriangles_one_sub_pow 4]
      norm_num
    rw [h1, h3]; norm_num
  | 3 =>
    have h1 : ∫ x in unitSquare2D, unitSquareP1Basis 3 x * (x 0 - x 1) = 0 := by
      refine setIntegral_unitSquare2D_eq_zero_of_swap_neg fun a b ↦ ?_
      simp only [unitSquareP1Basis_three, vec2_zero, vec2_one, min_comm]
      ring
    have h3 : ∫ x in unitSquare2D, unitSquareP1Basis 3 x * (x 0 - x 1) ^ 3 = 0 := by
      refine setIntegral_unitSquare2D_eq_zero_of_swap_neg fun a b ↦ ?_
      simp only [unitSquareP1Basis_three, vec2_zero, vec2_one, min_comm]
      ring
    rw [h1, h3]; ring

private lemma unitSquare_B0_mulVec_stepOneVel :
    discontinuousDivergenceMatrix unitSquare2D unitSquareTriangles unitSquareDivVel *ᵥ
      unitSquareStepOneVel = ![1 / 12, -(1 / 12)] := by
  have hT := unitSquareTriangles_isElementDecomposition
  ext j
  rw [discontinuousDivergenceMatrix_mulVec_apply hT unitSquareDivVel_integrableOn]
  have hsum :
      (fun x ↦ ∑ m : Fin 3, unitSquareStepOneVel m * unitSquareDivVel m x) =
        fun x ↦ (-2 : ℝ) * (x 0 - x 1) + (5 : ℝ) * (x 0 - x 1) ^ 3 := by
    ext x
    simp [Fin.sum_univ_three]
  rw [hsum]
  have hsub : ∀ i : Fin 2, unitSquareTriangles i ⊆ unitSquare2D := fun i x hx ↦ by
    match i with
    | 0 => exact ⟨hx.1, hx.2.1⟩
    | 1 => exact ⟨hx.1, hx.2.1⟩
  have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-2 : ℝ) * (x 0 - x 1)) (unitSquareTriangles j) volume :=
    ((unitSquareDivVel_integrableOn 1).mono_set (hsub j)).const_mul (-2)
  have hint3 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (5 : ℝ) * (x 0 - x 1) ^ 3) (unitSquareTriangles j) volume :=
    ((unitSquareDivVel_integrableOn 2).mono_set (hsub j)).const_mul 5
  rw [integral_add hint1 hint3, integral_const_mul, integral_const_mul]
  match j with
  | 0 =>
    have h1 := setIntegral_unitSquareTriangles_zero_sub_pow 1
    simp_rw [pow_one] at h1
    rw [h1, setIntegral_unitSquareTriangles_zero_sub_pow 3]
    simp only [Matrix.cons_val_zero]
    norm_num
  | 1 =>
    have h1 := setIntegral_unitSquareTriangles_one_sub_pow 1
    simp_rw [pow_one] at h1
    rw [h1, setIntegral_unitSquareTriangles_one_sub_pow 3]
    simp only [Matrix.cons_val_one]
    norm_num

/-- The enriched discrete divergence matrix on `unitSquare2D` with `unitSquareDivVel` is
nonzero. -/
theorem unitSquare_divergenceMatrix_ne_zero :
    divergenceMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles unitSquareDivVel ≠ 0 := by
  intro h0
  have hB0 :
      discontinuousDivergenceMatrix unitSquare2D unitSquareTriangles unitSquareDivVel = 0 := by
    ext j m
    have hij := congrFun (congrFun h0 (Sum.inr j)) m
    simpa [divergenceMatrix_eq_fromRows] using hij
  have hval := unitSquare_B0_mulVec_stepOneVel
  rw [hB0, Matrix.zero_mulVec] at hval
  have h00 := congrFun hval 0
  simp at h00

end ConcreteOperators

/-! ### 4. Joint Intended-Domain Instantiations Across All Four Modules -/

section JointInstantiations

/-- Joint instantiation of the enriched pressure mass matrix characterization on the two-triangle
unit-square `P1*` mesh: `M_Q` is positive semidefinite with exact one-dimensional kernel spanned
by the nonzero vector `pressureNullVec (Fin 4) (Fin 2)`. -/
theorem unitSquare_p1Star_prop1_massMatrix :
    let M_Q := pressureMassMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles
    M_Q.PosSemidef ∧
      LinearMap.ker M_Q.mulVecLin = Submodule.span ℝ {pressureNullVec (Fin 4) (Fin 2)} ∧
      pressureNullVec (Fin 4) (Fin 2) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact pressureMassMatrix_posSemidef unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
  · exact ker_pressureMassMatrix_eq_span_pressureNullVec unitSquare2D_isOpen
      unitSquare2D_isConnected unitSquare2D_isBounded unitSquareTriangles_isElementDecomposition
      unitSquareP1Basis_isLagrangePressureBasis
  · exact pressureNullVec_ne_zero

/-- Joint instantiation of the saddle-point nullspace, singular block-diagonal preconditioner,
singular preconditioned MINRES consistency and exact residual invariance under arbitrary nullspace
perturbations `ζ`, and nonsingularity of the augmented Lagrange-multiplier preconditioner on the
concrete two-triangle `P1*` mesh. -/
theorem unitSquare_p1Star_rem2_and_minres
    (x_sol x₀ : Fin 3 ⊕ (Fin 4 ⊕ Fin 2) → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let M_Q := pressureMassMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles
    let B := divergenceMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles unitSquareDivVel
    let K := stokesSaddleMatrix A B
    let P := stokesBlockPrecond A M_Q
    let w := saddleNullVec (ι_u := Fin 3) (pressureNullVec (Fin 4) (Fin 2))
    let b := K *ᵥ x_sol
    pressureNullVec (Fin 4) (Fin 2) ∈ LinearMap.ker Bᵀ.mulVecLin ∧
      K *ᵥ w = 0 ∧
      P.PosSemidef ∧
      LinearMap.ker P.mulVecLin = Submodule.span ℝ {w} ∧
      (w ⬝ᵥ (minresIter K P w b x₀ ζ k).vPrev = 0 ∧
        w ⬝ᵥ (minresIter K P w b x₀ ζ k).vCurr = 0 ∧
        P *ᵥ (minresIter K P w b x₀ ζ k).zRawCurr = (minresIter K P w b x₀ ζ k).vCurr) ∧
      (K *ᵥ minresX K P w b x₀ ζ k = K *ᵥ minresX K P w b x₀ 0 k ∧
        b - K *ᵥ minresX K P w b x₀ ζ k = b - K *ᵥ minresX K P w b x₀ 0 k) ∧
      IsUnit (augmentedPrecondMatrix P w) := by
  intro A M_Q B K P w b
  have hBker : pressureNullVec (Fin 4) (Fin 2) ∈ LinearMap.ker Bᵀ.mulVecLin :=
    pressureNullVec_mem_ker_divergenceMatrix_transpose unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
      unitSquareDivVel_integrableOn
  have hBt : Bᵀ *ᵥ pressureNullVec (Fin 4) (Fin 2) = 0 :=
    divergenceMatrix_transpose_mulVec_pressureNullVec unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
      unitSquareDivVel_integrableOn
  have hKw : K *ᵥ w = 0 := stokesSaddleMatrix_mulVec_saddleNullVec A B _ hBt
  have hKsymm : K.IsSymm := by
    ext (i | i) (j | j) <;> simp [K, A, Matrix.one_apply, eq_comm]
  have hMQ := unitSquare_p1Star_prop1_massMatrix
  have hP := stokesBlockPrecond_posSemidef_and_ker (M := A) Matrix.PosDef.one hMQ.1 hMQ.2.1
  have hw_ne : w ≠ 0 := by
    intro h0
    have h := congrFun h0 (Sum.inr (Sum.inl 0))
    simp [w] at h
  have hcons : ∃ x, K *ᵥ x = b := ⟨x_sol, rfl⟩
  refine ⟨hBker, hKw, hP.1, hP.2, ?_, ?_, ?_⟩
  · exact minres_orth_and_consistent x₀ hKsymm hKw hP.1 hP.2 hw_ne hcons ζ k
  · exact minres_residual_invariant x₀ hKsymm hKw hP.1 hP.2 hw_ne hcons ζ k
  · exact isUnit_augmentedPrecondMatrix hP.1 hP.2 hw_ne

/-- Joint instantiation of the ideal block-diagonal Stokes preconditioner and the singular
generalized inf-sup eigenvalue pencil on the concrete two-triangle `P1*` mesh: positive
semidefiniteness, common nullspace, three-point generalized spectrum with concrete golden-ratio
eigenpair realization, pencil singularity at `pressureNullVec`, and shift invariance along
`pressureNullVec`. -/
theorem unitSquare_p1Star_idealPrecond_and_infSupPencil
    (v : Fin 4 ⊕ Fin 2 → ℝ) (lam ζ : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let M_Q := pressureMassMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles
    let B := divergenceMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles unitSquareDivVel
    let k := pressureNullVec (Fin 4) (Fin 2)
    (idealStokesPrecond A B).PosSemidef ∧
      (Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim 0 k = 0 ∧
        idealStokesPrecond A B *ᵥ Sum.elim 0 k = 0) ∧
      (∀ (μ : ℝ) (u : Fin 3 → ℝ) (p : Fin 4 ⊕ Fin 2 → ℝ),
        Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p =
          μ • (idealStokesPrecond A B *ᵥ Sum.elim u p) →
        idealStokesPrecond A B *ᵥ Sum.elim u p ≠ 0 →
        μ = 1 ∨ μ = (1 + Real.sqrt 5) / 2 ∨ μ = (1 - Real.sqrt 5) / 2) ∧
      (∃ (u : Fin 3 → ℝ) (p : Fin 4 ⊕ Fin 2 → ℝ),
        Matrix.fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p =
          ((1 + Real.sqrt 5) / 2) • (idealStokesPrecond A B *ᵥ Sum.elim u p) ∧
        idealStokesPrecond A B *ᵥ Sum.elim u p ≠ 0) ∧
      Matrix.schurComplement1 A B *ᵥ k = lam • (M_Q *ᵥ k) ∧
      (Matrix.schurComplement1 A B *ᵥ (v + ζ • k) = Matrix.schurComplement1 A B *ᵥ v ∧
        M_Q *ᵥ (v + ζ • k) = M_Q *ᵥ v ∧
        (v + ζ • k) ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ (v + ζ • k)) =
          v ⬝ᵥ (Matrix.schurComplement1 A B *ᵥ v) ∧
        (v + ζ • k) ⬝ᵥ (M_Q *ᵥ (v + ζ • k)) = v ⬝ᵥ (M_Q *ᵥ v) ∧
        infSupRayleighQuotient A B M_Q (v + ζ • k) = infSupRayleighQuotient A B M_Q v) := by
  intro A M_Q B k
  have hBt : Bᵀ *ᵥ k = 0 :=
    divergenceMatrix_transpose_mulVec_pressureNullVec unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
      unitSquareDivVel_integrableOn
  have hMk : M_Q *ᵥ k = 0 :=
    pressureMassMatrix_mulVec_pressureNullVec unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
  have hAsym : A.IsSymm := Matrix.isSymm_one
  have hMsym : M_Q.IsSymm :=
    pressureMassMatrix_isSymm unitSquare2D unitSquareP1Basis unitSquareTriangles
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact idealStokesPrecond_posSemidef (A := A) Matrix.PosDef.one B
  · exact idealStokesPrecond_singular_nullVec A hBt
  · intro μ u p heig hns
    exact idealStokesPrecond_genEigenvalue_mem (A := A) Matrix.PosDef.one heig hns
  · exact idealStokesPrecond_exists_eigenpair_golden (A := A) Matrix.PosDef.one
      unitSquare_divergenceMatrix_ne_zero (Or.inl rfl)
  · exact infSupPencil_singular_at_nullVec A hBt hMk lam
  · exact infSupPencil_shift_invariant hAsym hBt hMsym hMk v ζ

/-- Joint instantiation of discrete Oseen coercivity, two-field PCD Schur complement nullspace
equality, local elementwise incompressibility identity, and the two-stage intermediate residual
bound on the concrete two-triangle `P1*` mesh, including an explicit nonzero velocity vector
`u₁ = ![0, -2, 5]` with zero continuous-pressure divergence (`B₁ *ᵥ u₁ = 0`) and strictly positive
local discontinuous-pressure residual jump `‖B₀ *ᵥ u₁‖² = 1 / 72 > 0`. -/
theorem unitSquare_p1Star_oseen_and_twoStage {ν c η : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) (hη : 0 ≤ η) :
    let F : Matrix (Fin 3) (Fin 3) ℝ := ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) + unitSquareConvection
    let Q₁ := continuousPressureMassMatrix unitSquare2D unitSquareP1Basis
    let Q₀ := discontinuousPressureMassMatrix unitSquare2D unitSquareTriangles
    let B₁ := continuousDivergenceMatrix unitSquare2D unitSquareP1Basis unitSquareDivVel
    let B₀ := discontinuousDivergenceMatrix unitSquare2D unitSquareTriangles unitSquareDivVel
    let u₁ := unitSquareStepOneVel
    let f : Fin 3 → ℝ := F *ᵥ u₁
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) ∧
      LinearMap.ker (twoFieldPcdSchur Q₁ 1 Q₀ 1 B₁ B₀ 1).mulVecLin =
        LinearMap.ker (Matrix.fromRows B₁ B₀ * F⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ).mulVecLin ∧
      u₁ ≠ 0 ∧
      B₁ *ᵥ u₁ = 0 ∧
      B₀ *ᵥ u₁ ≠ 0 ∧
      ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 =
        ∑ j : Fin 2,
          (∫ x in unitSquareTriangles j, ∑ m : Fin 3, u₁ m * unitSquareDivVel m x) ^ 2 ∧
      ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 = 1 / 72 ∧
      ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ 0 0)‖ ^ 2 ≤
        c ^ 2 * η ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2 + ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 ∧
      0 < ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ 0 0)‖ ^ 2 := by
  intro F Q₁ Q₀ B₁ B₀ u₁ f
  have hcoer : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v) :=
    coercive_of_posDef_add_skew hν Matrix.PosDef.one unitSquareConvection_skew
  have hQ₁ : IsUnit Q₁ := unitSquare_continuousPressureMassMatrix_posDef.isUnit
  have hQ₀ : IsUnit Q₀ := unitSquare_discontinuousPressureMassMatrix_posDef.isUnit
  have hker :=
    ker_twoFieldPcdSchur_eq_ker_oseenSchur B₁ B₀ hQ₁ isUnit_one hQ₀ isUnit_one Matrix.PosDef.one
      hcoer
  have hB1u : B₁ *ᵥ u₁ = 0 := unitSquare_B1_mulVec_stepOneVel
  have hB0u_eq : B₀ *ᵥ u₁ = ![1 / 12, -(1 / 12)] := unitSquare_B0_mulVec_stepOneVel
  have hB0u_ne : B₀ *ᵥ u₁ ≠ 0 := by
    intro h0
    rw [hB0u_eq] at h0
    have h := congrFun h0 0
    simp at h
  have hnorm_local :=
    norm_sq_discontinuousDivergenceMatrix_mulVec unitSquareTriangles_isElementDecomposition
      unitSquareDivVel_integrableOn u₁
  have hnorm_val : ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 = 1 / 72 := by
    rw [hB0u_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hred_zero : oseenReducedResidual F B₁ f u₁ 0 = 0 := by
    rw [oseenReducedResidual_eq_sumElim, hB1u, Matrix.mulVec_zero, sub_self, sub_zero, neg_zero]
    ext (i | j) <;> rfl
  have hstop : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ 0)‖ ≤
      c * η * ‖WithLp.toLp 2 f‖ := by
    rw [hred_zero]
    have hz : ‖WithLp.toLp 2 (0 : Fin 3 ⊕ Fin 4 → ℝ)‖ = 0 := by
      simpa only [WithLp.toLp_zero] using norm_zero
    rw [hz]
    exact mul_nonneg (mul_nonneg hc hη) (norm_nonneg _)
  have hupper := twoStage_residual_bound_of_norm_le F B₁ B₀ f u₁ 0 hstop
  have hlower := twoStage_residual_lower_bound F B₁ B₀ f u₁ 0
  have hpos : 0 < ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ 0 0)‖ ^ 2 := by
    linarith [hnorm_val, hlower]
  exact ⟨hcoer, hker, unitSquareStepOneVel_ne_zero, hB1u, hB0u_ne, hnorm_local, hnorm_val, hupper,
    hpos⟩

/-- Joint instantiation of the enclosed-flow two-dimensional divergence nullspace on the concrete
two-triangle `P1*` mesh with `unitSquareEnclosedDivVel`: both `[1, 0]` and `[0, 1]` lie in
`ker Bᵀ` and are linearly independent. -/
theorem unitSquare_p1Star_enclosedFlow_twoDim_ker :
    let B :=
      divergenceMatrix unitSquare2D unitSquareP1Basis unitSquareTriangles unitSquareEnclosedDivVel
    let v₁ : Fin 4 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let v₂ : Fin 4 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    v₁ ∈ LinearMap.ker Bᵀ.mulVecLin ∧
      v₂ ∈ LinearMap.ker Bᵀ.mulVecLin ∧
      (∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) := by
  intro B v₁ v₂
  have hmem :=
    enclosedFlow_twoDim_ker_divergenceMatrix_transpose unitSquare2D_isOpen unitSquare2D_isBounded
      unitSquareTriangles_isElementDecomposition unitSquareP1Basis_isLagrangePressureBasis
      unitSquareEnclosedDivVel_integrableOn unitSquareEnclosedDivVel_integral_eq_zero
  refine ⟨hmem.1, hmem.2, fun a b hab ↦ ⟨?_, ?_⟩⟩
  · have h := congrFun hab (Sum.inl 0)
    simpa [v₁, v₂] using h
  · have h := congrFun hab (Sum.inr 0)
    simpa [v₁, v₂] using h

end JointInstantiations

end Papers.arxiv_2303_10233

end
