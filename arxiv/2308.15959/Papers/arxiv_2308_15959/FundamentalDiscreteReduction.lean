module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.FundamentalPermutability

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Reduction of Fundamental Transformations and 3-Cube Connection

This module formalizes the discrete reduction of fundamental transformations and the elementary
3-cube connection to `DiscreteConjugateNets` in
Section 3.4 of Adam Doliwa, *"Bäcklund transformations as integrable discretization. The geometric
approach"*, `arXiv:2308.15959v3`, together with two-dimensional congruence collinearity and a
concrete three-dimensional witness, under standard Lean axioms.

## Main declarations

* `fundLameCoeff`, `fundShiftX`, `fundRotCoeff`, `fundShiftScalarPot`, `fundShiftMatEntry`,
  `fundShiftLameCoeff`, `fundShiftRotCoeff`, `scalarFundamentalTransformR_sub_eq_lame_smul`,
  `fundSuperposition2R_sub_scalarFundamentalTransformR`, `fundShiftX_sub_eq_rotCoeff_smul`,
  `fundShiftLameCoeff_sub_eq`, `fundShiftRotCoeff_sub_eq_discreteDarboux`: discrete reduction of
  the fundamental transformation to Lamé coefficients, scaled tangents, rotation coefficients, the
  adjoint Lamé equation, and the discrete Darboux equation.
* `fundCubeR`, `fundCubeH`, `fundCubeX`, `fundCube_faces_discreteLaplace`: assembly of an
  elementary $3$-cube satisfying the `DiscreteConjugateNets` discrete Laplace equations,
  coplanarity, edge scalings, linear shifts, adjoint Lamé shifts, and discrete Darboux equations.
* `scalarFundamentalTransform_congruence_collinear`: congruence collinearity of `r`, `r̂`, and
  adjoint Lévy transforms.
* `permWitnessTheta`, `permWitnessR`, `permWitnessTheta_isUnit`, `permWitness_valid`: concrete
  non-diagonal three-dimensional witness in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (`arXiv:2308.15959v3`):
* Section 3.4 (`\label{eq:fund-Xa-b}`, lines 760–808): discrete reduction connecting directly to
  `\label{eq:Laplace-dis}`, and `\label{eq:MQL-Q}`.
* Section 3.1/3.3 (`\label{fig:fund-uv}`, lines 540–569): congruence line containing `r`, `r̂`,
  and the adjoint Lévy transforms `r_{(i)}`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Affine EuclideanSpace

namespace Papers.arxiv_2308_15959

open LatticePotential

/-! ### 1. Discrete Reduction and Elementary 3-Cube Connection -/

section DiscreteReduction

variable {N : ℕ}

/-- Discrete Lamé coefficient `H_a = -θa / θaa` of a scalar fundamental transform. -/
noncomputable def fundLameCoeff (θa θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  -(θa x / θaa x)

/-- Definitional unfolding of `fundLameCoeff`. -/
theorem fundLameCoeff_def (θa θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundLameCoeff θa θaa x = -(θa x / θaa x) := by rfl

/-- Pointwise evaluation of `fundLameCoeff`. -/
@[simp, grind =]
theorem fundLameCoeff_apply (θa θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundLameCoeff θa θaa x = -(θa x / θaa x) := by rfl

/-- Schur-shifted tangent vector `X_b^{{a}} = X_b - (θab / θaa) • X_a` (Eq. `eq:fund-Xa-b`). -/
noncomputable def fundShiftX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xb Xa : (Fin N → ℝ) → E) (θab θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : E :=
  Xb x - (θab x / θaa x) • Xa x

/-- Definitional unfolding of `fundShiftX`. -/
theorem fundShiftX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xb Xa : (Fin N → ℝ) → E) (θab θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftX Xb Xa θab θaa x = Xb x - (θab x / θaa x) • Xa x := by rfl

/-- Pointwise evaluation of `fundShiftX`. -/
@[simp, grind =]
theorem fundShiftX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xb Xa : (Fin N → ℝ) → E) (θab θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftX Xb Xa θab θaa x = Xb x - (θab x / θaa x) • Xa x := by rfl

/-- Discrete rotation coefficient `Q_{ab} = -θba / θbb`. -/
noncomputable def fundRotCoeff (θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  -(θba x / θbb x)

/-- Definitional unfolding of `fundRotCoeff`. -/
theorem fundRotCoeff_def (θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundRotCoeff θba θbb x = -(θba x / θbb x) := by rfl

/-- Pointwise evaluation of `fundRotCoeff`. -/
@[simp, grind =]
theorem fundRotCoeff_apply (θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundRotCoeff θba θbb x = -(θba x / θbb x) := by rfl

/-- Schur-shifted scalar potential `θ^{b{a}} = θb - (θba / θaa) * θa`. -/
noncomputable def fundShiftScalarPot (θb θba θaa θa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  schurScalarPot θb θba θaa θa x

/-- Definitional unfolding of `fundShiftScalarPot`. -/
theorem fundShiftScalarPot_def (θb θba θaa θa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftScalarPot θb θba θaa θa x = θb x - (θba x / θaa x) * θa x := by
  rw [fundShiftScalarPot, schurScalarPot_apply]

/-- Pointwise evaluation of `fundShiftScalarPot`. -/
@[simp, grind =]
theorem fundShiftScalarPot_apply (θb θba θaa θa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftScalarPot θb θba θaa θa x = θb x - (θba x / θaa x) * θa x := by
  rw [fundShiftScalarPot, schurScalarPot_apply]

/-- Schur-shifted matrix entry `θ^{a{c}}_b = θab - (θac / θcc) * θcb`. -/
noncomputable def fundShiftMatEntry (θab θac θcc θcb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  schurScalarPot θab θac θcc θcb x

/-- Definitional unfolding of `fundShiftMatEntry`. -/
theorem fundShiftMatEntry_def (θab θac θcc θcb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftMatEntry θab θac θcc θcb x = θab x - (θac x / θcc x) * θcb x := by
  rw [fundShiftMatEntry, schurScalarPot_apply]

/-- Pointwise evaluation of `fundShiftMatEntry`. -/
@[simp, grind =]
theorem fundShiftMatEntry_apply (θab θac θcc θcb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftMatEntry θab θac θcc θcb x = θab x - (θac x / θcc x) * θcb x := by
  rw [fundShiftMatEntry, schurScalarPot_apply]

/-- Schur-shifted discrete Lamé coefficient `H_b^{{a}} = -θ^{b{a}} / θ^{b{a}}_b`. -/
noncomputable def fundShiftLameCoeff (θb θa θbb θba θaa θab : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  -(fundShiftScalarPot θb θba θaa θa x / fundShiftMatEntry θbb θba θaa θab x)

/-- Definitional unfolding of `fundShiftLameCoeff`. -/
theorem fundShiftLameCoeff_def (θb θa θbb θba θaa θab : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftLameCoeff θb θa θbb θba θaa θab x =
      -(fundShiftScalarPot θb θba θaa θa x / fundShiftMatEntry θbb θba θaa θab x) := by rfl

/-- Pointwise evaluation of `fundShiftLameCoeff`. -/
@[simp, grind =]
theorem fundShiftLameCoeff_apply (θb θa θbb θba θaa θab : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftLameCoeff θb θa θbb θba θaa θab x =
      -(fundShiftScalarPot θb θba θaa θa x / fundShiftMatEntry θbb θba θaa θab x) := by rfl

/-- Schur-shifted discrete rotation coefficient `Q_{ab}^{{c}} = -θ^{b{c}}_a / θ^{b{c}}_b`. -/
noncomputable def fundShiftRotCoeff (θba θbc θbb θca θcb θcc : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  -(fundShiftMatEntry θba θbc θcc θca x / fundShiftMatEntry θbb θbc θcc θcb x)

/-- Definitional unfolding of `fundShiftRotCoeff`. -/
theorem fundShiftRotCoeff_def (θba θbc θbb θca θcb θcc : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftRotCoeff θba θbc θbb θca θcb θcc x =
      -(fundShiftMatEntry θba θbc θcc θca x / fundShiftMatEntry θbb θbc θcc θcb x) := by rfl

/-- Pointwise evaluation of `fundShiftRotCoeff`. -/
@[simp, grind =]
theorem fundShiftRotCoeff_apply (θba θbc θbb θca θcb θcc : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftRotCoeff θba θbc θbb θca θcb θcc x =
      -(fundShiftMatEntry θba θbc θcc θca x / fundShiftMatEntry θbb θbc θcc θcb x) := by rfl

/-- Edge scaling `r^{a} - r = H_a • X_a` for the scalar fundamental transform. -/
theorem scalarFundamentalTransformR_sub_eq_lame_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa : (Fin N → ℝ) → E) (θa θaa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    scalarFundamentalTransformR r Xa θa θaa x - r x = fundLameCoeff θa θaa x • Xa x := by
  rw [scalarFundamentalTransformR_apply, fundLameCoeff_apply]; module

/-- Schur edge scaling `r^{a,b} - r^{a} = H_b^{{a}} • X_b^{{a}}`. -/
theorem fundSuperposition2R_sub_scalarFundamentalTransformR {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ)
    {x : Fin N → ℝ} (hθaa : θaa x ≠ 0) (hdet : θaa x * θbb x - θab x * θba x ≠ 0) :
    fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x -
        scalarFundamentalTransformR r Xa θa θaa x =
      fundShiftLameCoeff θb θa θbb θba θaa θab x • fundShiftX Xb Xa θab θaa x := by
  rw [fundSuperposition2R_apply, scalarFundamentalTransformR_apply, fundShiftLameCoeff_apply,
    fundShiftScalarPot_apply, fundShiftMatEntry_apply, fundShiftX_apply]
  let d := θaa x * θbb x - θab x * θba x
  have hd : θbb x - θba x / θaa x * θab x = d / θaa x := by dsimp [d]; field_simp
  have hc1 : θa x / θaa x - (θbb x * θa x - θab x * θb x) / d =
      ((θb x - θba x / θaa x * θa x) / (d / θaa x)) * (θab x / θaa x) := by
    dsimp [d]; field_simp; ring
  have hc2 : (θaa x * θb x - θba x * θa x) / d =
      (θb x - θba x / θaa x * θa x) / (d / θaa x) := by
    dsimp [d]; field_simp
  rw [hd]
  calc r x - ((θbb x * θa x - θab x * θb x) / d) • Xa x -
        ((θaa x * θb x - θba x * θa x) / d) • Xb x - (r x - (θa x / θaa x) • Xa x)
    _ = (θa x / θaa x - (θbb x * θa x - θab x * θb x) / d) • Xa x -
          ((θaa x * θb x - θba x * θa x) / d) • Xb x := by module
    _ = (((θb x - θba x / θaa x * θa x) / (d / θaa x)) * (θab x / θaa x)) • Xa x -
          ((θb x - θba x / θaa x * θa x) / (d / θaa x)) • Xb x := by rw [hc1, hc2]
    _ = (-((θb x - θba x / θaa x * θa x) / (d / θaa x))) •
          (Xb x - (θab x / θaa x) • Xa x) := by module

/-- Linear shift equation `X_a^{{b}} - X_a = Q_{ab} • X_b` (`eq:lin-X-dis`). -/
theorem fundShiftX_sub_eq_rotCoeff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xa Xb : (Fin N → ℝ) → E) (θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundShiftX Xa Xb θba θbb x - Xa x = fundRotCoeff θba θbb x • Xb x := by
  rw [fundShiftX_apply, fundRotCoeff_apply]; module

/-- Adjoint Lamé equation `H_b^{{a}} - H_b = H_a^{{b}} * Q_{ab}` (`eq:lin-H`). -/
theorem fundShiftLameCoeff_sub_eq (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hθaa : θaa x ≠ 0) (hθbb : θbb x ≠ 0) (hdet : θaa x * θbb x - θab x * θba x ≠ 0) :
    fundShiftLameCoeff θb θa θbb θba θaa θab x - fundLameCoeff θb θbb x =
      fundShiftLameCoeff θa θb θaa θab θbb θba x * fundRotCoeff θba θbb x := by
  rw [fundShiftLameCoeff_apply, fundShiftLameCoeff_apply, fundLameCoeff_apply, fundRotCoeff_apply,
    fundShiftScalarPot_apply, fundShiftScalarPot_apply, fundShiftMatEntry_apply,
    fundShiftMatEntry_apply]
  let d := θaa x * θbb x - θab x * θba x
  have hd_ne : d ≠ 0 := hdet
  have hd1 : θbb x - θba x / θaa x * θab x = d / θaa x := by dsimp [d]; field_simp
  have hd2 : θaa x - θab x / θbb x * θba x = d / θbb x := by dsimp [d]; field_simp
  rw [hd1, hd2]; field_simp [hd_ne]; dsimp [d]; ring

/-- Discrete Darboux equation `Q_{ab}^{{c}} - Q_{ab} = Q_{ac}^{{b}} * Q_{cb}` (`eq:MQL-Q`). -/
theorem fundShiftRotCoeff_sub_eq_discreteDarboux (θba θbb θbc θca θcb θcc : (Fin N → ℝ) → ℝ)
    {x : Fin N → ℝ} (hθbb : θbb x ≠ 0) (hθcc : θcc x ≠ 0)
    (hdetbc : θbb x * θcc x - θbc x * θcb x ≠ 0) :
    fundShiftRotCoeff θba θbc θbb θca θcb θcc x - fundRotCoeff θba θbb x =
      fundShiftRotCoeff θca θcb θcc θba θbc θbb x * fundRotCoeff θbc θbb x := by
  rw [fundShiftRotCoeff_apply, fundShiftRotCoeff_apply, fundRotCoeff_apply, fundRotCoeff_apply,
    fundShiftMatEntry_apply, fundShiftMatEntry_apply, fundShiftMatEntry_apply,
    fundShiftMatEntry_apply]
  let d := θbb x * θcc x - θbc x * θcb x
  have hd_ne : d ≠ 0 := hdetbc
  have hd1 : θbb x - θbc x / θcc x * θcb x = d / θcc x := by dsimp [d]; field_simp
  have hd2 : θcc x - θcb x / θbb x * θbc x = d / θbb x := by dsimp [d]; field_simp
  rw [hd1, hd2]; field_simp [hd_ne]; dsimp [d]; ring

/-- Elementary $3$-cube lattice vertices `(r, r^a, r^b, r^c, r^{ab}, r^{ac}, r^{bc}, r^{abc})`
indexed on `Fin 3 → ℤ`. -/
noncomputable def fundCubeR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) (n : Fin 3 → ℤ) : E :=
  match n 0 == 0, n 1 == 0, n 2 == 0 with
  | true, true, true => r x
  | false, true, true => scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x
  | true, false, true => scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x
  | true, true, false => scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x
  | false, false, true => fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0)
      (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x
  | false, true, false => fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0)
      (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x
  | true, false, false => fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1)
      (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x
  | false, false, false => fundSuperposition3R r Xa Xb Xc θa θb θc Θ x

/-- Definitional unfolding of `fundCubeR`. -/
theorem fundCubeR_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) (n : Fin 3 → ℤ) :
    fundCubeR r Xa Xb Xc θa θb θc Θ x n =
      match n 0 == 0, n 1 == 0, n 2 == 0 with
      | true, true, true => r x
      | false, true, true => scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x
      | true, false, true => scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x
      | true, true, false => scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x
      | false, false, true => fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0)
          (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x
      | false, true, false => fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0)
          (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x
      | true, false, false => fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1)
          (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x
      | false, false, false => fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by rfl

/-- Pointwise evaluation of `fundCubeR`. -/
@[simp, grind =]
theorem fundCubeR_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ) (n : Fin 3 → ℤ) :
    fundCubeR r Xa Xb Xc θa θb θc Θ x n =
      match n 0 == 0, n 1 == 0, n 2 == 0 with
      | true, true, true => r x
      | false, true, true => scalarFundamentalTransformR r Xa θa (fun y ↦ Θ y 0 0) x
      | true, false, true => scalarFundamentalTransformR r Xb θb (fun y ↦ Θ y 1 1) x
      | true, true, false => scalarFundamentalTransformR r Xc θc (fun y ↦ Θ y 2 2) x
      | false, false, true => fundSuperposition2R r Xa Xb θa θb (fun y ↦ Θ y 0 0)
          (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 1 1) x
      | false, true, false => fundSuperposition2R r Xa Xc θa θc (fun y ↦ Θ y 0 0)
          (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 2 2) x
      | true, false, false => fundSuperposition2R r Xb Xc θb θc (fun y ↦ Θ y 1 1)
          (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 2 2) x
      | false, false, false => fundSuperposition3R r Xa Xb Xc θa θb θc Θ x := by rfl

/-- Elementary $3$-cube Lamé coefficients `H_a^n` for `n` on the unit cube with `n a = 0`. -/
noncomputable def fundCubeH (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ)
    (a : Fin 3) (n : Fin 3 → ℤ) : ℝ :=
  let θv : Fin 3 → (Fin N → ℝ) → ℝ := ![θa, θb, θc]
  let b := a.succAbove 0
  let c := a.succAbove 1
  match n b == 0, n c == 0 with
  | true, true => fundLameCoeff (θv a) (fun y ↦ Θ y a a) x
  | false, true => fundShiftLameCoeff (θv a) (θv b) (fun y ↦ Θ y a a) (fun y ↦ Θ y a b)
      (fun y ↦ Θ y b b) (fun y ↦ Θ y b a) x
  | true, false => fundShiftLameCoeff (θv a) (θv c) (fun y ↦ Θ y a a) (fun y ↦ Θ y a c)
      (fun y ↦ Θ y c c) (fun y ↦ Θ y c a) x
  | false, false => -(((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) a)

/-- Definitional unfolding of `fundCubeH`. -/
theorem fundCubeH_def (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ)
    (a : Fin 3) (n : Fin 3 → ℤ) :
    fundCubeH θa θb θc Θ x a n =
      let θv : Fin 3 → (Fin N → ℝ) → ℝ := ![θa, θb, θc]
      let b := a.succAbove 0
      let c := a.succAbove 1
      match n b == 0, n c == 0 with
      | true, true => fundLameCoeff (θv a) (fun y ↦ Θ y a a) x
      | false, true => fundShiftLameCoeff (θv a) (θv b) (fun y ↦ Θ y a a) (fun y ↦ Θ y a b)
          (fun y ↦ Θ y b b) (fun y ↦ Θ y b a) x
      | true, false => fundShiftLameCoeff (θv a) (θv c) (fun y ↦ Θ y a a) (fun y ↦ Θ y a c)
          (fun y ↦ Θ y c c) (fun y ↦ Θ y c a) x
      | false, false => -(((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) a) := by rfl

/-- Pointwise evaluation of `fundCubeH`. -/
@[simp, grind =]
theorem fundCubeH_apply (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ)
    (a : Fin 3) (n : Fin 3 → ℤ) :
    fundCubeH θa θb θc Θ x a n =
      let θv : Fin 3 → (Fin N → ℝ) → ℝ := ![θa, θb, θc]
      let b := a.succAbove 0
      let c := a.succAbove 1
      match n b == 0, n c == 0 with
      | true, true => fundLameCoeff (θv a) (fun y ↦ Θ y a a) x
      | false, true => fundShiftLameCoeff (θv a) (θv b) (fun y ↦ Θ y a a) (fun y ↦ Θ y a b)
          (fun y ↦ Θ y b b) (fun y ↦ Θ y b a) x
      | true, false => fundShiftLameCoeff (θv a) (θv c) (fun y ↦ Θ y a a) (fun y ↦ Θ y a c)
          (fun y ↦ Θ y c c) (fun y ↦ Θ y c a) x
      | false, false => -(((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) a) := by rfl

/-- Elementary $3$-cube scaled tangent vectors `X_a^n` for `n` on the unit cube with `n a = 0`. -/
noncomputable def fundCubeX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xa Xb Xc : (Fin N → ℝ) → E) (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ)
    (a : Fin 3) (n : Fin 3 → ℤ) : E :=
  let Xv : Fin 3 → (Fin N → ℝ) → E := ![Xa, Xb, Xc]
  let b := a.succAbove 0
  let c := a.succAbove 1
  match n b == 0, n c == 0 with
  | true, true => Xv a x
  | false, true => fundShiftX (Xv a) (Xv b) (fun y ↦ Θ y b a) (fun y ↦ Θ y b b) x
  | true, false => fundShiftX (Xv a) (Xv c) (fun y ↦ Θ y c a) (fun y ↦ Θ y c c) x
  | false, false =>
      let d := Θ x b b * Θ x c c - Θ x b c * Θ x c b
      let αb := (Θ x c c * Θ x b a - Θ x b c * Θ x c a) / d
      let αc := (Θ x b b * Θ x c a - Θ x c b * Θ x b a) / d
      Xv a x - (αb • Xv b x + αc • Xv c x)

/-- Definitional unfolding of `fundCubeX`. -/
theorem fundCubeX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xa Xb Xc : (Fin N → ℝ) → E) (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ)
    (a : Fin 3) (n : Fin 3 → ℤ) :
    fundCubeX Xa Xb Xc Θ x a n =
      let Xv : Fin 3 → (Fin N → ℝ) → E := ![Xa, Xb, Xc]
      let b := a.succAbove 0
      let c := a.succAbove 1
      match n b == 0, n c == 0 with
      | true, true => Xv a x
      | false, true => fundShiftX (Xv a) (Xv b) (fun y ↦ Θ y b a) (fun y ↦ Θ y b b) x
      | true, false => fundShiftX (Xv a) (Xv c) (fun y ↦ Θ y c a) (fun y ↦ Θ y c c) x
      | false, false =>
          let d := Θ x b b * Θ x c c - Θ x b c * Θ x c b
          let αb := (Θ x c c * Θ x b a - Θ x b c * Θ x c a) / d
          let αc := (Θ x b b * Θ x c a - Θ x c b * Θ x b a) / d
          Xv a x - (αb • Xv b x + αc • Xv c x) := by rfl

/-- Pointwise evaluation of `fundCubeX`. -/
@[simp, grind =]
theorem fundCubeX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xa Xb Xc : (Fin N → ℝ) → E) (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin N → ℝ)
    (a : Fin 3) (n : Fin 3 → ℤ) :
    fundCubeX Xa Xb Xc Θ x a n =
      let Xv : Fin 3 → (Fin N → ℝ) → E := ![Xa, Xb, Xc]
      let b := a.succAbove 0
      let c := a.succAbove 1
      match n b == 0, n c == 0 with
      | true, true => Xv a x
      | false, true => fundShiftX (Xv a) (Xv b) (fun y ↦ Θ y b a) (fun y ↦ Θ y b b) x
      | true, false => fundShiftX (Xv a) (Xv c) (fun y ↦ Θ y c a) (fun y ↦ Θ y c c) x
      | false, false =>
          let d := Θ x b b * Θ x c c - Θ x b c * Θ x c b
          let αb := (Θ x c c * Θ x b a - Θ x b c * Θ x c a) / d
          let αc := (Θ x b b * Θ x c a - Θ x c b * Θ x b a) / d
          Xv a x - (αb • Xv b x + αc • Xv c x) := by rfl

private lemma fin3_cases_eq (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma fin3_ne_cases {a b : Fin 3} (hab : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
  revert a b hab; decide

private lemma fin3_distinct_cases {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
  revert a b c hab hbc hac; decide

private lemma fin3_succAbove_0_0 : (0 : Fin 3).succAbove 0 = 1 := rfl
private lemma fin3_succAbove_0_1 : (0 : Fin 3).succAbove 1 = 2 := rfl
private lemma fin3_succAbove_1_0 : (1 : Fin 3).succAbove 0 = 0 := rfl
private lemma fin3_succAbove_1_1 : (1 : Fin 3).succAbove 1 = 2 := rfl
private lemma fin3_succAbove_2_0 : (2 : Fin 3).succAbove 0 = 0 := rfl
private lemma fin3_succAbove_2_1 : (2 : Fin 3).succAbove 1 = 1 := rfl

private lemma edge_top_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r0 Xi Xj Xk : E) (θb θc mbb mbc mcb mcc mba mca va vb vc : ℝ)
    (hrb : mba * va + mbb * vb + mbc * vc = θb)
    (hrc : mca * va + mcb * vb + mcc * vc = θc)
    (hd : mbb * mcc - mbc * mcb ≠ 0) :
    let d := mbb * mcc - mbc * mcb
    (r0 - (va • Xi + vb • Xj + vc • Xk)) -
      (r0 - ((mcc * θb - mbc * θc) / d) • Xj - ((mbb * θc - mcb * θb) / d) • Xk) =
      (-va) • (Xi - (((mcc * mba - mbc * mca) / d) • Xj +
        ((mbb * mca - mcb * mba) / d) • Xk)) := by
  let d := mbb * mcc - mbc * mcb
  have hj : (mcc * θb - mbc * θc) / d - vb = va * ((mcc * mba - mbc * mca) / d) := by
    apply mul_left_cancel₀ hd; dsimp [d]
    rw [mul_sub, mul_div_cancel₀ _ hd, mul_left_comm, mul_div_cancel₀ _ hd, ← hrb, ← hrc]; ring
  have hk : (mbb * θc - mcb * θb) / d - vc = va * ((mbb * mca - mcb * mba) / d) := by
    apply mul_left_cancel₀ hd; dsimp [d]
    rw [mul_sub, mul_div_cancel₀ _ hd, mul_left_comm, mul_div_cancel₀ _ hd, ← hrb, ← hrc]; ring
  calc (r0 - (va • Xi + vb • Xj + vc • Xk)) -
        (r0 - ((mcc * θb - mbc * θc) / d) • Xj - ((mbb * θc - mcb * θb) / d) • Xk)
    _ = (-va) • Xi + ((mcc * θb - mbc * θc) / d - vb) • Xj +
          ((mbb * θc - mcb * θb) / d - vc) • Xk := by module
    _ = (-va) • Xi + (va * ((mcc * mba - mbc * mca) / d)) • Xj +
          (va * ((mbb * mca - mcb * mba) / d)) • Xk := by rw [hj, hk]
    _ = (-va) • (Xi - (((mcc * mba - mbc * mca) / d) • Xj +
          ((mbb * mca - mcb * mba) / d) • Xk)) := by module

private lemma linX1_core_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xi Xj Xk : E) (mbb mbc mcb mcc mba mca : ℝ)
    (hcc : mcc ≠ 0) (hd : mbb * mcc - mbc * mcb ≠ 0) :
    let d := mbb * mcc - mbc * mcb
    (Xi - (((mcc * mba - mbc * mca) / d) • Xj + ((mbb * mca - mcb * mba) / d) • Xk)) -
      (Xi - (mca / mcc) • Xk) =
      (-((mba - mbc / mcc * mca) / (mbb - mbc / mcc * mcb))) • (Xj - (mcb / mcc) • Xk) := by
  let d := mbb * mcc - mbc * mcb
  have hd_ne : d ≠ 0 := hd
  have hd1 : mbb - mbc / mcc * mcb = d / mcc := by dsimp [d]; field_simp
  have hj : -((mcc * mba - mbc * mca) / d) = -((mba - mbc / mcc * mca) / (d / mcc)) := by
    field_simp
  have hk : mca / mcc - (mbb * mca - mcb * mba) / d =
      (-((mba - mbc / mcc * mca) / (d / mcc))) * -(mcb / mcc) := by
    field_simp [hd_ne]; dsimp [d]; ring
  rw [hd1]
  calc (Xi - (((mcc * mba - mbc * mca) / d) • Xj + ((mbb * mca - mcb * mba) / d) • Xk)) -
        (Xi - (mca / mcc) • Xk)
    _ = (-((mcc * mba - mbc * mca) / d)) • Xj +
          (mca / mcc - (mbb * mca - mcb * mba) / d) • Xk := by module
    _ = (-((mba - mbc / mcc * mca) / (d / mcc))) • Xj +
          ((-((mba - mbc / mcc * mca) / (d / mcc))) * -(mcb / mcc)) • Xk := by rw [hj, hk]
    _ = (-((mba - mbc / mcc * mca) / (d / mcc))) • (Xj - (mcb / mcc) • Xk) := by module

private lemma linX1_core_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Xi Xj Xk : E) (mjj mjk mkj mkk mji mki : ℝ)
    (hjj : mjj ≠ 0) (hd : mjj * mkk - mjk * mkj ≠ 0) :
    let d := mjj * mkk - mjk * mkj
    (Xi - (((mkk * mji - mjk * mki) / d) • Xj + ((mjj * mki - mkj * mji) / d) • Xk)) -
      (Xi - (mji / mjj) • Xj) =
      (-((mki - mkj / mjj * mji) / (mkk - mkj / mjj * mjk))) • (Xk - (mjk / mjj) • Xj) := by
  have hd' : mkk * mjj - mkj * mjk ≠ 0 := by intro h; apply hd; linarith
  have h := linX1_core_fst Xi Xk Xj mkk mkj mjk mjj mki mji hjj hd'
  have hden : mkk * mjj - mkj * mjk = mjj * mkk - mjk * mkj := by ring
  simpa only [hden, add_comm (((mjj * mki - mkj * mji) / (mjj * mkk - mjk * mkj)) • Xk)] using h

private lemma rot1_core (θb θc mbb mbc mcb mcc mba mca va vb vc : ℝ)
    (hva : va ≠ 0) (hcc : mcc ≠ 0) (hd : mbb * mcc - mbc * mcb ≠ 0)
    (hrb : mba * va + mbb * vb + mbc * vc = θb)
    (hrc : mca * va + mcb * vb + mcc * vc = θc) :
    (-vb - -((θb - mbc / mcc * θc) / (mbb - mbc / mcc * mcb))) / (-va) =
      -((mba - mbc / mcc * mca) / (mbb - mbc / mcc * mcb)) := by
  let d := mbb * mcc - mbc * mcb
  have hd1 : mbb - mbc / mcc * mcb = d / mcc := by dsimp [d]; field_simp
  rw [hd1, ← hrb, ← hrc]; dsimp [d]; field_simp; ring

/-- **Connection theorem on the elementary 3-cube**: all six faces satisfy the
`DiscreteConjugateNets` discrete Laplace equations with coefficients `H_a^{n+e_b} / H_a^n` and
coplanarity, all twelve edges satisfy the edge scaling `def:HX`, all face tangent/Lamé pairs
satisfy `eq:lin-X-dis` and `eq:lin-H`, and the rotation coefficients satisfy `eq:MQL-Q` at `0`. -/
theorem fundCube_faces_discreteLaplace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb Xc : (Fin N → ℝ) → E) (θa θb θc : (Fin N → ℝ) → ℝ)
    (Θ : (Fin N → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {x : Fin N → ℝ}
    (h00 : Θ x 0 0 ≠ 0) (h11 : Θ x 1 1 ≠ 0) (h22 : Θ x 2 2 ≠ 0)
    (hdet12 : Θ x 0 0 * Θ x 1 1 - Θ x 0 1 * Θ x 1 0 ≠ 0)
    (hdet13 : Θ x 0 0 * Θ x 2 2 - Θ x 0 2 * Θ x 2 0 ≠ 0)
    (hdet23 : Θ x 1 1 * Θ x 2 2 - Θ x 1 2 * Θ x 2 1 ≠ 0)
    (hΘ : IsUnit (Θ x)) (hθa : θa x ≠ 0) (hθb : θb x ≠ 0) (hθc : θc x ≠ 0)
    (hsba : schurScalarPot θb (fun y ↦ Θ y 1 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsca : schurScalarPot θc (fun y ↦ Θ y 2 0) (fun y ↦ Θ y 0 0) θa x ≠ 0)
    (hsab : schurScalarPot θa (fun y ↦ Θ y 0 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hscb : schurScalarPot θc (fun y ↦ Θ y 2 1) (fun y ↦ Θ y 1 1) θb x ≠ 0)
    (hsac : schurScalarPot θa (fun y ↦ Θ y 0 2) (fun y ↦ Θ y 2 2) θc x ≠ 0)
    (hsbc : schurScalarPot θb (fun y ↦ Θ y 1 2) (fun y ↦ Θ y 2 2) θc x ≠ 0)
    (hv0 : ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 0 ≠ 0)
    (hv1 : ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 1 ≠ 0)
    (hv2 : ((Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]) 2 ≠ 0) :
    let R := fundCubeR r Xa Xb Xc θa θb θc Θ x
    let H := fundCubeH θa θb θc Θ x
    let X := fundCubeX Xa Xb Xc Θ x
    (∀ a : Fin 3, ∀ n : Fin 3 → ℤ, (∀ i, n i = 0 ∨ n i = 1) → n a = 0 → H a n ≠ 0) ∧
    (∀ a : Fin 3, ∀ n : Fin 3 → ℤ, (∀ i, n i = 0 ∨ n i = 1) → n a = 0 →
      R (latticeShift n a) - R n = H a n • X a n) ∧
    (∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) → n a = 0 → n b = 0 →
      R (latticeShift (latticeShift n a) b) - R n =
        (H a (latticeShift n b) / H a n) • (R (latticeShift n a) - R n) +
        (H b (latticeShift n a) / H b n) • (R (latticeShift n b) - R n)) ∧
    (∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) → n a = 0 → n b = 0 →
      Coplanar ℝ ({R n, R (latticeShift n a), R (latticeShift n b),
        R (latticeShift (latticeShift n a) b)} : Set E)) ∧
    (∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) → n a = 0 → n b = 0 →
      X a (latticeShift n b) - X a n = discreteRotationCoeff H a b n • X b n ∧
      H b (latticeShift n a) - H b n = H a (latticeShift n b) * discreteRotationCoeff H a b n) ∧
    (∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      discreteRotationCoeff H a b (latticeShift 0 c) - discreteRotationCoeff H a b 0 =
        discreteRotationCoeff H a c (latticeShift 0 b) * discreteRotationCoeff H c b 0) := by
  dsimp only
  set R := fundCubeR r Xa Xb Xc θa θb θc Θ x
  set H := fundCubeH θa θb θc Θ x
  set X := fundCubeX Xa Xb Xc Θ x
  let v : Fin 3 → ℝ := (Θ x)⁻¹ *ᵥ ![θa x, θb x, θc x]
  have hMv : Θ x *ᵥ v = ![θa x, θb x, θc x] := by
    dsimp [v]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΘ), Matrix.one_mulVec]
  have hr0 : Θ x 0 0 * v 0 + Θ x 0 1 * v 1 + Θ x 0 2 * v 2 = θa x := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hMv 0
  have hr1 : Θ x 1 0 * v 0 + Θ x 1 1 * v 1 + Θ x 1 2 * v 2 = θb x := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hMv 1
  have hr2 : Θ x 2 0 * v 0 + Θ x 2 1 * v 1 + Θ x 2 2 * v 2 = θc x := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hMv 2
  have hdet21 : Θ x 1 1 * Θ x 0 0 - Θ x 1 0 * Θ x 0 1 ≠ 0 := by intro h; apply hdet12; linarith
  have hdet31 : Θ x 2 2 * Θ x 0 0 - Θ x 2 0 * Θ x 0 2 ≠ 0 := by intro h; apply hdet13; linarith
  have hdet32 : Θ x 2 2 * Θ x 1 1 - Θ x 2 1 * Θ x 1 2 ≠ 0 := by intro h; apply hdet23; linarith
  have hs_ne : ∀ {a b d e f : ℝ}, f ≠ 0 → d ≠ 0 → a * d - b * e ≠ 0 →
      -(f / (a - b / d * e)) ≠ 0 := fun {a b d e f} hf hd hdet' ↦ by
    have : a - b / d * e ≠ 0 := by intro h; apply hdet'; field_simp at h; linear_combination h
    exact neg_ne_zero.mpr (div_ne_zero hf this)
  have b00 : ((0 : ℤ) == 0) = true := rfl
  have b10 : ((1 : ℤ) == 0) = false := rfl
  have b01 : ((0 : ℤ) + 1 == 0) = false := rfl
  have e01 : ((0 : Fin 3) = 1) = False := by decide
  have e10 : ((1 : Fin 3) = 0) = False := by decide
  have e02 : ((0 : Fin 3) = 2) = False := by decide
  have e20 : ((2 : Fin 3) = 0) = False := by decide
  have e12 : ((1 : Fin 3) = 2) = False := by decide
  have e21 : ((2 : Fin 3) = 1) = False := by decide
  have hH_ne : ∀ a : Fin 3, ∀ n : Fin 3 → ℤ, (∀ i, n i = 0 ∨ n i = 1) → n a = 0 → H a n ≠ 0 := by
    rw [schurScalarPot_apply] at hsba hsca hsab hscb hsac hsbc
    intro a n hn _
    rcases fin3_cases_eq a with rfl | rfl | rfl
    · rcases hn 1 with h1 | h1 <;> rcases hn 2 with h2 | h2 <;>
        simp only [H, fundCubeH_apply, fin3_succAbove_0_0, fin3_succAbove_0_1, h1, h2, b00, b10,
          fundLameCoeff_apply, fundShiftLameCoeff_apply, fundShiftScalarPot_apply,
          fundShiftMatEntry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact neg_ne_zero.mpr (div_ne_zero hθa h00)
      · exact hs_ne hsac h22 hdet13
      · exact hs_ne hsab h11 hdet12
      · exact neg_ne_zero.mpr hv0
    · rcases hn 0 with h0 | h0 <;> rcases hn 2 with h2 | h2 <;>
        simp only [H, fundCubeH_apply, fin3_succAbove_1_0, fin3_succAbove_1_1, h0, h2, b00, b10,
          fundLameCoeff_apply, fundShiftLameCoeff_apply, fundShiftScalarPot_apply,
          fundShiftMatEntry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact neg_ne_zero.mpr (div_ne_zero hθb h11)
      · exact hs_ne hsbc h22 hdet23
      · exact hs_ne hsba h00 hdet21
      · exact neg_ne_zero.mpr hv1
    · rcases hn 0 with h0 | h0 <;> rcases hn 1 with h1 | h1 <;>
        simp only [H, fundCubeH_apply, fin3_succAbove_2_0, fin3_succAbove_2_1, h0, h1, b00, b10,
          fundLameCoeff_apply, fundShiftLameCoeff_apply, fundShiftScalarPot_apply,
          fundShiftMatEntry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact neg_ne_zero.mpr (div_ne_zero hθc h22)
      · exact hs_ne hscb h11 hdet32
      · exact hs_ne hsca h00 hdet31
      · exact neg_ne_zero.mpr hv2
  have hEdge : ∀ a : Fin 3, ∀ n : Fin 3 → ℤ, (∀ i, n i = 0 ∨ n i = 1) → n a = 0 →
      R (latticeShift n a) - R n = H a n • X a n := by
    intro a n hn ha
    rcases fin3_cases_eq a with rfl | rfl | rfl
    · rcases hn 1 with h1 | h1 <;> rcases hn 2 with h2 | h2 <;>
        simp only [R, H, X, fundCubeR_apply, fundCubeH_apply, fundCubeX_apply, latticeShift_def,
          Function.update_apply, Fin.isValue, fin3_succAbove_0_0, fin3_succAbove_0_1,
          Matrix.cons_val_zero, ha, h1, h2, b00, b10, b01, ite_true, ite_false, e10, e20]
      · exact scalarFundamentalTransformR_sub_eq_lame_smul r Xa θa (fun y ↦ Θ y 0 0) x
      · rw [fundSuperposition2R_swap]
        exact fundSuperposition2R_sub_scalarFundamentalTransformR r Xc Xa θc θa _ _ _ _ h22 hdet31
      · rw [fundSuperposition2R_swap]
        exact fundSuperposition2R_sub_scalarFundamentalTransformR r Xb Xa θb θa _ _ _ _ h11 hdet21
      · rw [fundSuperposition3R_apply, fundSuperposition2R_apply]
        exact edge_top_core (r x) (Xa x) (Xb x) (Xc x) (θb x) (θc x) (Θ x 1 1) (Θ x 1 2)
          (Θ x 2 1) (Θ x 2 2) (Θ x 1 0) (Θ x 2 0) (v 0) (v 1) (v 2) hr1 hr2 hdet23
    · rcases hn 0 with h0 | h0 <;> rcases hn 2 with h2 | h2 <;>
        simp only [R, H, X, fundCubeR_apply, fundCubeH_apply, fundCubeX_apply, latticeShift_def,
          Function.update_apply, Fin.isValue, fin3_succAbove_1_0, fin3_succAbove_1_1,
          Matrix.cons_val_one, Matrix.cons_val_zero, ha, h0, h2, b00, b10, b01, ite_true, ite_false,
          e01, e21]
      · exact scalarFundamentalTransformR_sub_eq_lame_smul r Xb θb (fun y ↦ Θ y 1 1) x
      · rw [fundSuperposition2R_swap]
        exact fundSuperposition2R_sub_scalarFundamentalTransformR r Xc Xb θc θb _ _ _ _ h22 hdet32
      · exact fundSuperposition2R_sub_scalarFundamentalTransformR r Xa Xb θa θb _ _ _ _ h00 hdet12
      · rw [fundSuperposition3R_apply, fundSuperposition2R_apply,
          show v 0 • Xa x + v 1 • Xb x + v 2 • Xc x =
            v 1 • Xb x + v 0 • Xa x + v 2 • Xc x by module]
        exact edge_top_core (r x) (Xb x) (Xa x) (Xc x) (θa x) (θc x) (Θ x 0 0) (Θ x 0 2)
          (Θ x 2 0) (Θ x 2 2) (Θ x 0 1) (Θ x 2 1) (v 1) (v 0) (v 2)
          (by linarith) (by linarith) hdet13
    · rcases hn 0 with h0 | h0 <;> rcases hn 1 with h1 | h1 <;>
        simp only [R, H, X, fundCubeR_apply, fundCubeH_apply, fundCubeX_apply, latticeShift_def,
          Function.update_apply, Fin.isValue, fin3_succAbove_2_0, fin3_succAbove_2_1,
          Matrix.cons_val, ha, h0, h1, b00, b10, b01, ite_true, ite_false, e02, e12]
      · exact scalarFundamentalTransformR_sub_eq_lame_smul r Xc θc (fun y ↦ Θ y 2 2) x
      · exact fundSuperposition2R_sub_scalarFundamentalTransformR r Xb Xc θb θc _ _ _ _ h11 hdet23
      · exact fundSuperposition2R_sub_scalarFundamentalTransformR r Xa Xc θa θc _ _ _ _ h00 hdet13
      · rw [fundSuperposition3R_apply, fundSuperposition2R_apply,
          show v 0 • Xa x + v 1 • Xb x + v 2 • Xc x =
            v 2 • Xc x + v 0 • Xa x + v 1 • Xb x by module]
        exact edge_top_core (r x) (Xc x) (Xa x) (Xb x) (θa x) (θb x) (Θ x 0 0) (Θ x 0 1)
          (Θ x 1 0) (Θ x 1 1) (Θ x 0 2) (Θ x 1 2) (v 2) (v 0) (v 1)
          (by linarith) (by linarith) hdet12
  have hrot0 : ∀ a b : Fin 3, a ≠ b →
      discreteRotationCoeff H a b 0 = fundRotCoeff (fun y ↦ Θ y b a) (fun y ↦ Θ y b b) x := by
    intro a b hab
    have hHb : H a (latticeShift 0 b) ≠ 0 := hH_ne a (latticeShift 0 b) (fun i ↦ by
      rcases eq_or_ne i b with rfl | hib
      · right; rw [latticeShift_self, Pi.zero_apply]; rfl
      · left; exact latticeShift_of_ne _ hib) (latticeShift_of_ne 0 hab)
    rw [discreteRotationCoeff_apply, div_eq_iff hHb, mul_comm]
    rcases fin3_ne_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [H, fundCubeH_apply, latticeShift_def, Function.update_apply,
        fin3_succAbove_0_0, fin3_succAbove_0_1, fin3_succAbove_1_0, fin3_succAbove_1_1,
        fin3_succAbove_2_0, fin3_succAbove_2_1, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, b00, b01, ite_true, ite_false,
        e01, e10, e02, e20, e12, e21]
    · exact fundShiftLameCoeff_sub_eq θa θb _ _ _ _ h00 h11 hdet12
    · exact fundShiftLameCoeff_sub_eq θa θc _ _ _ _ h00 h22 hdet13
    · exact fundShiftLameCoeff_sub_eq θb θa _ _ _ _ h11 h00 hdet21
    · exact fundShiftLameCoeff_sub_eq θb θc _ _ _ _ h11 h22 hdet23
    · exact fundShiftLameCoeff_sub_eq θc θa _ _ _ _ h22 h00 hdet31
    · exact fundShiftLameCoeff_sub_eq θc θb _ _ _ _ h22 h11 hdet32
  have hrot1 : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      discreteRotationCoeff H a b (latticeShift 0 c) =
        fundShiftRotCoeff (fun y ↦ Θ y b a) (fun y ↦ Θ y b c) (fun y ↦ Θ y b b)
          (fun y ↦ Θ y c a) (fun y ↦ Θ y c b) (fun y ↦ Θ y c c) x := by
    intro a b c hab hbc hac
    rcases fin3_distinct_cases hab hbc hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [discreteRotationCoeff_apply, H, fundCubeH_apply, fundShiftRotCoeff_apply,
        fundShiftLameCoeff_apply, fundShiftScalarPot_apply, fundShiftMatEntry_apply,
        latticeShift_def, Function.update_apply, fin3_succAbove_0_0, fin3_succAbove_0_1,
        fin3_succAbove_1_0, fin3_succAbove_1_1, fin3_succAbove_2_0, fin3_succAbove_2_1,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        b00, b01, ite_true, ite_false, e01, e10, e02, e20, e12, e21]
    · exact rot1_core (θb x) (θc x) (Θ x 1 1) (Θ x 1 2) (Θ x 2 1) (Θ x 2 2) (Θ x 1 0) (Θ x 2 0)
        (v 0) (v 1) (v 2) hv0 h22 hdet23 hr1 hr2
    · exact rot1_core (θc x) (θb x) (Θ x 2 2) (Θ x 2 1) (Θ x 1 2) (Θ x 1 1) (Θ x 2 0) (Θ x 1 0)
        (v 0) (v 2) (v 1) hv0 h11 hdet32 (by linarith) (by linarith)
    · exact rot1_core (θa x) (θc x) (Θ x 0 0) (Θ x 0 2) (Θ x 2 0) (Θ x 2 2) (Θ x 0 1) (Θ x 2 1)
        (v 1) (v 0) (v 2) hv1 h22 hdet13 (by linarith) (by linarith)
    · exact rot1_core (θc x) (θa x) (Θ x 2 2) (Θ x 2 0) (Θ x 0 2) (Θ x 0 0) (Θ x 2 1) (Θ x 0 1)
        (v 1) (v 2) (v 0) hv1 h00 hdet31 (by linarith) (by linarith)
    · exact rot1_core (θa x) (θb x) (Θ x 0 0) (Θ x 0 1) (Θ x 1 0) (Θ x 1 1) (Θ x 0 2) (Θ x 1 2)
        (v 2) (v 0) (v 1) hv2 h11 hdet12 (by linarith) (by linarith)
    · exact rot1_core (θb x) (θa x) (Θ x 1 1) (Θ x 1 0) (Θ x 0 1) (Θ x 0 0) (Θ x 1 2) (Θ x 0 2)
        (v 2) (v 1) (v 0) hv2 h00 hdet21 (by linarith) (by linarith)
  have hLin0 : ∀ a b : Fin 3, a ≠ b →
      X a (latticeShift 0 b) - X a 0 = discreteRotationCoeff H a b 0 • X b 0 := by
    intro a b hab
    rw [hrot0 a b hab]
    rcases fin3_ne_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [X, fundCubeX_apply, latticeShift_def, Function.update_apply,
        fin3_succAbove_0_0, fin3_succAbove_0_1, fin3_succAbove_1_0, fin3_succAbove_1_1,
        fin3_succAbove_2_0, fin3_succAbove_2_1, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, b00, b01, ite_true, ite_false,
        e01, e10, e02, e20, e12, e21]
    · exact fundShiftX_sub_eq_rotCoeff_smul Xa Xb _ _ x
    · exact fundShiftX_sub_eq_rotCoeff_smul Xa Xc _ _ x
    · exact fundShiftX_sub_eq_rotCoeff_smul Xb Xa _ _ x
    · exact fundShiftX_sub_eq_rotCoeff_smul Xb Xc _ _ x
    · exact fundShiftX_sub_eq_rotCoeff_smul Xc Xa _ _ x
    · exact fundShiftX_sub_eq_rotCoeff_smul Xc Xb _ _ x
  have hLin1 : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      X a (latticeShift (latticeShift 0 c) b) - X a (latticeShift 0 c) =
        discreteRotationCoeff H a b (latticeShift 0 c) • X b (latticeShift 0 c) := by
    intro a b c hab hbc hac
    rw [hrot1 a b c hab hbc hac]
    rcases fin3_distinct_cases hab hbc hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [X, fundCubeX_apply, fundShiftX_apply, fundShiftRotCoeff_apply,
        fundShiftMatEntry_apply, latticeShift_def, Function.update_apply, fin3_succAbove_0_0,
        fin3_succAbove_0_1, fin3_succAbove_1_0, fin3_succAbove_1_1, fin3_succAbove_2_0,
        fin3_succAbove_2_1, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, b00, b01, ite_true, ite_false,
        e01, e10, e02, e20, e12, e21]
    · exact linX1_core_fst (Xa x) (Xb x) (Xc x) (Θ x 1 1) (Θ x 1 2) (Θ x 2 1) (Θ x 2 2)
        (Θ x 1 0) (Θ x 2 0) h22 hdet23
    · exact linX1_core_snd (Xa x) (Xb x) (Xc x) (Θ x 1 1) (Θ x 1 2) (Θ x 2 1) (Θ x 2 2)
        (Θ x 1 0) (Θ x 2 0) h11 hdet23
    · exact linX1_core_fst (Xb x) (Xa x) (Xc x) (Θ x 0 0) (Θ x 0 2) (Θ x 2 0) (Θ x 2 2)
        (Θ x 0 1) (Θ x 2 1) h22 hdet13
    · exact linX1_core_snd (Xb x) (Xa x) (Xc x) (Θ x 0 0) (Θ x 0 2) (Θ x 2 0) (Θ x 2 2)
        (Θ x 0 1) (Θ x 2 1) h00 hdet13
    · exact linX1_core_fst (Xc x) (Xa x) (Xb x) (Θ x 0 0) (Θ x 0 1) (Θ x 1 0) (Θ x 1 1)
        (Θ x 0 2) (Θ x 1 2) h11 hdet12
    · exact linX1_core_snd (Xc x) (Xa x) (Xb x) (Θ x 0 0) (Θ x 0 1) (Θ x 1 0) (Θ x 1 1)
        (Θ x 0 2) (Θ x 1 2) h00 hdet12
  have hLin : ∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) →
      n a = 0 → n b = 0 →
      X a (latticeShift n b) - X a n = discreteRotationCoeff H a b n • X b n ∧
      H b (latticeShift n a) - H b n =
        H a (latticeShift n b) * discreteRotationCoeff H a b n := by
    intro a b n hab hn ha hb
    refine ⟨?_, discreteLameCoeff_shift_sub (hH_ne a (latticeShift n b) (fun i ↦ by
      rcases eq_or_ne i b with rfl | hib
      · right; rw [latticeShift_self, hb]; rfl
      · rw [latticeShift_of_ne _ hib]; exact hn i) (by rw [latticeShift_of_ne _ hab, ha]))⟩
    rcases fin3_ne_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hn 2 with hc | hc
      · have : n = 0 := by ext i; fin_cases i <;> assumption
        rw [this]; exact hLin0 0 1 (by decide)
      · have : n = latticeShift 0 2 := by
          ext i; fin_cases i <;> simp [ha, hb, hc]
        rw [this]; exact hLin1 0 1 2 (by decide) (by decide) (by decide)
    · rcases hn 1 with hc | hc
      · have : n = 0 := by ext i; fin_cases i <;> assumption
        rw [this]; exact hLin0 0 2 (by decide)
      · have : n = latticeShift 0 1 := by
          ext i; fin_cases i <;> simp [ha, hb, hc]
        rw [this]; exact hLin1 0 2 1 (by decide) (by decide) (by decide)
    · rcases hn 2 with hc | hc
      · have : n = 0 := by ext i; fin_cases i <;> assumption
        rw [this]; exact hLin0 1 0 (by decide)
      · have : n = latticeShift 0 2 := by
          ext i; fin_cases i <;> simp [ha, hb, hc]
        rw [this]; exact hLin1 1 0 2 (by decide) (by decide) (by decide)
    · rcases hn 0 with hc | hc
      · have : n = 0 := by ext i; fin_cases i <;> assumption
        rw [this]; exact hLin0 1 2 (by decide)
      · have : n = latticeShift 0 0 := by
          ext i; fin_cases i <;> simp [ha, hb, hc]
        rw [this]; exact hLin1 1 2 0 (by decide) (by decide) (by decide)
    · rcases hn 1 with hc | hc
      · have : n = 0 := by ext i; fin_cases i <;> assumption
        rw [this]; exact hLin0 2 0 (by decide)
      · have : n = latticeShift 0 1 := by
          ext i; fin_cases i <;> simp [ha, hb, hc]
        rw [this]; exact hLin1 2 0 1 (by decide) (by decide) (by decide)
    · rcases hn 0 with hc | hc
      · have : n = 0 := by ext i; fin_cases i <;> assumption
        rw [this]; exact hLin0 2 1 (by decide)
      · have : n = latticeShift 0 0 := by
          ext i; fin_cases i <;> simp [ha, hb, hc]
        rw [this]; exact hLin1 2 1 0 (by decide) (by decide) (by decide)
  have hLap : ∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) →
      n a = 0 → n b = 0 →
      R (latticeShift (latticeShift n a) b) - R n =
        (H a (latticeShift n b) / H a n) • (R (latticeShift n a) - R n) +
        (H b (latticeShift n a) / H b n) • (R (latticeShift n b) - R n) := by
    intro a b n hab hn ha hb
    have hnb : ∀ i, latticeShift n b i = 0 ∨ latticeShift n b i = 1 := fun i ↦ by
      rcases eq_or_ne i b with rfl | hib
      · right; rw [latticeShift_self, hb]; rfl
      · rw [latticeShift_of_ne _ hib]; exact hn i
    obtain ⟨hlinX, hlinH⟩ := hLin a b n hab hn ha hb
    have hXa : X a (latticeShift n b) = discreteRotationCoeff H a b n • X b n + X a n :=
      sub_eq_iff_eq_add.mp hlinX
    have hstep : R (latticeShift (latticeShift n a) b) - R n =
        H a (latticeShift n b) • X a n + H b (latticeShift n a) • X b n := by
      calc R (latticeShift (latticeShift n a) b) - R n
        _ = (R (latticeShift (latticeShift n b) a) - R (latticeShift n b)) +
              (R (latticeShift n b) - R n) := by rw [latticeShift_comm n a b]; abel
        _ = H a (latticeShift n b) • X a (latticeShift n b) + H b n • X b n := by
            rw [hEdge a (latticeShift n b) hnb (by rw [latticeShift_of_ne _ hab, ha]),
              hEdge b n hn hb]
        _ = H a (latticeShift n b) • (discreteRotationCoeff H a b n • X b n + X a n) +
              H b n • X b n := by rw [hXa]
        _ = H a (latticeShift n b) • X a n +
              (H a (latticeShift n b) * discreteRotationCoeff H a b n + H b n) • X b n := by
            module
        _ = H a (latticeShift n b) • X a n + H b (latticeShift n a) • X b n := by
            rw [← hlinH, sub_add_cancel]
    rw [hstep, hEdge a n hn ha, hEdge b n hn hb, smul_smul, smul_smul,
      div_mul_cancel₀ _ (hH_ne a n hn ha), div_mul_cancel₀ _ (hH_ne b n hn hb)]
  have hCop : ∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) →
      n a = 0 → n b = 0 →
      Coplanar ℝ ({R n, R (latticeShift n a), R (latticeShift n b),
        R (latticeShift (latticeShift n a) b)} : Set E) := by
    intro a b n hab hn ha hb
    let S : Set E := {R n, R (latticeShift n a), R (latticeShift n b)}
    have hp₀ : R n ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
    have hp₁ : R (latticeShift n a) ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
    have hp₂ : R (latticeShift n b) ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
    have hp₃ : R (latticeShift (latticeShift n a) b) ∈ affineSpan ℝ S := by
      have hv : R (latticeShift (latticeShift n a) b) -ᵥ R n ∈ (affineSpan ℝ S).direction := by
        change R (latticeShift (latticeShift n a) b) - R n ∈ (affineSpan ℝ S).direction
        rw [hLap a b n hab hn ha hb]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp₁ hp₀))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp₂ hp₀))
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp₀
    have hset : ({R n, R (latticeShift n a), R (latticeShift n b),
        R (latticeShift (latticeShift n a) b)} : Set E) =
        insert (R (latticeShift (latticeShift n a) b)) S := by
      ext z; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change Coplanar ℝ ({R n, R (latticeShift n a), R (latticeShift n b),
      R (latticeShift (latticeShift n a) b)} : Set E)
    rw [hset, coplanar_insert_iff_of_mem_affineSpan hp₃]
    exact (collinear_pair ℝ (R (latticeShift n a)) (R (latticeShift n b))).coplanar_insert (R n)
  have hDar : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      discreteRotationCoeff H a b (latticeShift 0 c) - discreteRotationCoeff H a b 0 =
        discreteRotationCoeff H a c (latticeShift 0 b) * discreteRotationCoeff H c b 0 := by
    intro a b c hab hbc hac
    rw [hrot1 a b c hab hbc hac, hrot0 a b hab, hrot1 a c b hac hbc.symm hab, hrot0 c b hbc.symm]
    have hbb : Θ x b b ≠ 0 := by fin_cases b <;> assumption
    have hcc : Θ x c c ≠ 0 := by fin_cases c <;> assumption
    have hdetbc : Θ x b b * Θ x c c - Θ x b c * Θ x c b ≠ 0 := by
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | assumption
    exact fundShiftRotCoeff_sub_eq_discreteDarboux _ _ _ _ _ _ hbb hcc hdetbc
  exact ⟨hH_ne, hEdge, hLap, hCop, hLin, hDar⟩

end DiscreteReduction

/-! ### 2. Two-Dimensional Congruence Collinearity (`fig:fund-uv`) -/

section CongruenceGeometry

/-- **Congruence collinearity (`fig:fund-uv`)**: the base net point `r x`, scalar fundamental
transform `r̂ x`, and `i`-th adjoint Lévy transform `r_{(i)} x` lie collinearly on the line
through `r x` in direction `X' x`. -/
theorem scalarFundamentalTransform_congruence_collinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (r X' : (Fin N → ℝ) → E) (θ θ' : (Fin N → ℝ) → ℝ)
    (h Ystar : Fin N → (Fin N → ℝ) → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    Collinear ℝ ({r x, scalarFundamentalTransformR r X' θ θ' x,
      adjointLevyTransformND r h Ystar X' i x} : Set E) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨r x, X' x, ?_⟩
  rintro p (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨-(θ x / θ' x), by rw [scalarFundamentalTransformR_apply, vadd_eq_add]; module⟩
  · exact ⟨-(h i x / Ystar i x), by rw [adjointLevyTransformND_apply, vadd_eq_add]; module⟩

end CongruenceGeometry

/-! ### 3. Concrete Three-Dimensional Witness in `EuclideanSpace ℝ (Fin 3)` -/

section Witness3D

/-- Explicit non-diagonal, non-symmetric `3 × 3` matrix potential `Θ` on `Fin 3 → ℝ`. -/
noncomputable def permWitnessTheta : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ !![10, 1, 2; 2, 10, 1; 1, 2, 10]

/-- Constant base conjugate net `r ≡ 0` in `EuclideanSpace ℝ (Fin 3)` for the 3D witness. -/
noncomputable def permWitnessR : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ 0

/-- Invertibility of `permWitnessTheta x` (`det = 949 ≠ 0`). -/
theorem permWitnessTheta_isUnit (x : Fin 3 → ℝ) : IsUnit (permWitnessTheta x) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (permWitnessTheta x).det = 949 := by
    rw [permWitnessTheta, Matrix.det_fin_three]; norm_num
  rw [hdet]; norm_num

/-- **Joint concrete 3D witness**: `permWitnessTheta` is non-symmetric and invertible with
nonvanishing diagonal entries, `2 × 2` minors, and Schur potentials; the three coordinate tangents
are linearly independent; the three face triangles are non-collinear and their planes intersect
uniquely at `!₂[-1, -1, -1]`; all 8 cube vertices are distinct; and all `fundCubeH` and rotation
coefficients on the elementary 3-cube are nonvanishing and satisfy the discrete Darboux and
discrete Laplace equations. -/
theorem permWitness_valid (x : Fin 3 → ℝ) :
    let Xa : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    let Xb : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 1, 0]
    let Xc : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let θa : (Fin 3 → ℝ) → ℝ := fun _ ↦ 13
    let θb : (Fin 3 → ℝ) → ℝ := fun _ ↦ 13
    let θc : (Fin 3 → ℝ) → ℝ := fun _ ↦ 13
    let ra := scalarFundamentalTransformR permWitnessR Xa θa (fun y ↦ permWitnessTheta y 0 0) x
    let rb := scalarFundamentalTransformR permWitnessR Xb θb (fun y ↦ permWitnessTheta y 1 1) x
    let rc := scalarFundamentalTransformR permWitnessR Xc θc (fun y ↦ permWitnessTheta y 2 2) x
    let rab := fundSuperposition2R permWitnessR Xa Xb θa θb (fun y ↦ permWitnessTheta y 0 0)
      (fun y ↦ permWitnessTheta y 0 1) (fun y ↦ permWitnessTheta y 1 0)
      (fun y ↦ permWitnessTheta y 1 1) x
    let rac := fundSuperposition2R permWitnessR Xa Xc θa θc (fun y ↦ permWitnessTheta y 0 0)
      (fun y ↦ permWitnessTheta y 0 2) (fun y ↦ permWitnessTheta y 2 0)
      (fun y ↦ permWitnessTheta y 2 2) x
    let rbc := fundSuperposition2R permWitnessR Xb Xc θb θc (fun y ↦ permWitnessTheta y 1 1)
      (fun y ↦ permWitnessTheta y 1 2) (fun y ↦ permWitnessTheta y 2 1)
      (fun y ↦ permWitnessTheta y 2 2) x
    let rabc := fundSuperposition3R permWitnessR Xa Xb Xc θa θb θc permWitnessTheta x
    let R := fundCubeR permWitnessR Xa Xb Xc θa θb θc permWitnessTheta x
    let H := fundCubeH θa θb θc permWitnessTheta x
    permWitnessTheta x 0 1 ≠ permWitnessTheta x 1 0 ∧
      LinearIndependent ℝ ![Xa x, Xb x, Xc x] ∧
      ¬ Collinear ℝ ({ra, rab, rac} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({rb, rab, rbc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({rc, rac, rbc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∃! p : EuclideanSpace ℝ (Fin 3),
        p ∈ affineSpan ℝ ({ra, rab, rac} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        p ∈ affineSpan ℝ ({rb, rab, rbc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        p ∈ affineSpan ℝ ({rc, rac, rbc} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      rabc = !₂[-1, -1, -1] ∧
      ([permWitnessR x, ra, rb, rc, rab, rac, rbc, rabc] :
        List (EuclideanSpace ℝ (Fin 3))).Pairwise (· ≠ ·) ∧
      (∀ a b : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → (∀ i, n i = 0 ∨ n i = 1) → n a = 0 → n b = 0 →
        R (latticeShift (latticeShift n a) b) - R n =
          (H a (latticeShift n b) / H a n) • (R (latticeShift n a) - R n) +
          (H b (latticeShift n a) / H b n) • (R (latticeShift n b) - R n)) ∧
      (∀ a b : Fin 3, a ≠ b → discreteRotationCoeff H a b 0 ≠ 0) ∧
      (∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
        discreteRotationCoeff H a b (latticeShift 0 c) ≠ 0 ∧
        discreteRotationCoeff H a b (latticeShift 0 c) - discreteRotationCoeff H a b 0 =
          discreteRotationCoeff H a c (latticeShift 0 b) * discreteRotationCoeff H c b 0) := by
  extract_lets Xa Xb Xc θa θb θc ra rb rc rab rac rbc rabc R H
  have hnonsym : permWitnessTheta x 0 1 ≠ permWitnessTheta x 1 0 := by
    rw [permWitnessTheta]; norm_num
  have hli : LinearIndependent ℝ ![Xa x, Xb x, Xc x] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hk := fun k : Fin 3 ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Xa, Xb, Xc] at hk
    fin_cases i <;> [simpa using hk 0; simpa using hk 1; simpa using hk 2]
  have h00 : permWitnessTheta x 0 0 ≠ 0 := by rw [permWitnessTheta]; norm_num
  have h11 : permWitnessTheta x 1 1 ≠ 0 := by rw [permWitnessTheta]; norm_num
  have h22 : permWitnessTheta x 2 2 ≠ 0 := by rw [permWitnessTheta]; norm_num
  have hdet12 : permWitnessTheta x 0 0 * permWitnessTheta x 1 1 -
      permWitnessTheta x 0 1 * permWitnessTheta x 1 0 ≠ 0 := by rw [permWitnessTheta]; norm_num
  have hdet13 : permWitnessTheta x 0 0 * permWitnessTheta x 2 2 -
      permWitnessTheta x 0 2 * permWitnessTheta x 2 0 ≠ 0 := by rw [permWitnessTheta]; norm_num
  have hdet23 : permWitnessTheta x 1 1 * permWitnessTheta x 2 2 -
      permWitnessTheta x 1 2 * permWitnessTheta x 2 1 ≠ 0 := by rw [permWitnessTheta]; norm_num
  have hsba : schurScalarPot θb (fun y ↦ permWitnessTheta y 1 0) (fun y ↦ permWitnessTheta y 0 0)
      θa x ≠ 0 := by rw [schurScalarPot_apply, permWitnessTheta]; norm_num
  have hsca : schurScalarPot θc (fun y ↦ permWitnessTheta y 2 0) (fun y ↦ permWitnessTheta y 0 0)
      θa x ≠ 0 := by rw [schurScalarPot_apply, permWitnessTheta]; norm_num
  have hsab : schurScalarPot θa (fun y ↦ permWitnessTheta y 0 1) (fun y ↦ permWitnessTheta y 1 1)
      θb x ≠ 0 := by rw [schurScalarPot_apply, permWitnessTheta]; norm_num
  have hscb : schurScalarPot θc (fun y ↦ permWitnessTheta y 2 1) (fun y ↦ permWitnessTheta y 1 1)
      θb x ≠ 0 := by rw [schurScalarPot_apply, permWitnessTheta]; norm_num
  have hsac : schurScalarPot θa (fun y ↦ permWitnessTheta y 0 2) (fun y ↦ permWitnessTheta y 2 2)
      θc x ≠ 0 := by rw [schurScalarPot_apply, permWitnessTheta]; norm_num
  have hsbc : schurScalarPot θb (fun y ↦ permWitnessTheta y 1 2) (fun y ↦ permWitnessTheta y 2 2)
      θc x ≠ 0 := by rw [schurScalarPot_apply, permWitnessTheta]; norm_num
  have hmul : permWitnessTheta x *ᵥ ![1, 1, 1] = ![13, 13, 13] := by
    ext i; fin_cases i <;>
      simp [permWitnessTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hinv_vec : (permWitnessTheta x)⁻¹ *ᵥ ![13, 13, 13] = ![1, 1, 1] := by
    calc (permWitnessTheta x)⁻¹ *ᵥ ![13, 13, 13]
      _ = (permWitnessTheta x)⁻¹ *ᵥ (permWitnessTheta x *ᵥ ![1, 1, 1]) := by rw [hmul]
      _ = ((permWitnessTheta x)⁻¹ * permWitnessTheta x) *ᵥ ![1, 1, 1] :=
          Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 1] := by
          rw [Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp (permWitnessTheta_isUnit x))]
      _ = ![1, 1, 1] := Matrix.one_mulVec _
  have hinv_entry : ∀ i : Fin 3, ((permWitnessTheta x)⁻¹ *ᵥ ![θa x, θb x, θc x]) i = 1 :=
    fun i ↦ by change ((permWitnessTheta x)⁻¹ *ᵥ ![13, 13, 13]) i = 1; rw [hinv_vec]
               fin_cases i <;> rfl
  have hinv_mat :
      ((!![(10 : ℝ), 1, 2; 2, 10, 1; 1, 2, 10] : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ *ᵥ
        ![13, 13, 13]) = ![1, 1, 1] := by
    simpa [permWitnessTheta] using hinv_vec
  have hrabc : rabc = !₂[-1, -1, -1] := by
    dsimp [rabc]; rw [fundSuperposition3R_apply]
    change permWitnessR x - (((permWitnessTheta x)⁻¹ *ᵥ ![13, 13, 13]) 0 • Xa x +
      ((permWitnessTheta x)⁻¹ *ᵥ ![13, 13, 13]) 1 • Xb x +
      ((permWitnessTheta x)⁻¹ *ᵥ ![13, 13, 13]) 2 • Xc x) = !₂[-1, -1, -1]
    rw [hinv_vec]; ext k; fin_cases k <;> simp [permWitnessR, Xa, Xb, Xc]
  have hdistinct : ([permWitnessR x, ra, rb, rc, rab, rac, rbc, rabc] :
      List (EuclideanSpace ℝ (Fin 3))).Pairwise (· ≠ ·) := by
    rw [hrabc]
    simp only [ra, rb, rc, rab, rac, rbc, permWitnessR, scalarFundamentalTransformR_apply,
      fundSuperposition2R_apply, permWitnessTheta, θa, θb, θc, Xa, Xb, Xc, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    repeat' constructor
    all_goals
      intro h
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
      first | (norm_num at hc0; done) | (norm_num at hc1; done) | norm_num at hc2
  have hcube := fundCube_faces_discreteLaplace permWitnessR Xa Xb Xc θa θb θc permWitnessTheta
    h00 h11 h22 hdet12 hdet13 hdet23 (permWitnessTheta_isUnit x)
    (by norm_num) (by norm_num) (by norm_num) hsba hsca hsab hscb hsac hsbc
    (by rw [hinv_entry 0]; norm_num) (by rw [hinv_entry 1]; norm_num)
    (by rw [hinv_entry 2]; norm_num)
  have b00 : ((0 : ℤ) == 0) = true := rfl
  have b10 : ((1 : ℤ) == 0) = false := rfl
  have hQ0_ne : ∀ a b : Fin 3, a ≠ b → discreteRotationCoeff H a b 0 ≠ 0 := by
    intro a b hab
    have hHb : H a (latticeShift 0 b) ≠ 0 := hcube.1 a (latticeShift 0 b) (fun i ↦ by
      rcases eq_or_ne i b with rfl | hib
      · right; rw [latticeShift_self, Pi.zero_apply]; rfl
      · left; exact latticeShift_of_ne _ hib) (latticeShift_of_ne 0 hab)
    rw [discreteRotationCoeff_apply]; refine div_ne_zero (fun heq ↦ ?_) hHb
    have hzero : H b (latticeShift 0 a) - H b 0 = 0 := by linarith
    revert hzero
    rcases fin3_ne_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [H, fundCubeH_apply, fundLameCoeff_apply, fundShiftLameCoeff_apply,
        fundShiftScalarPot_apply, fundShiftMatEntry_apply, permWitnessTheta, θa, θb, θc,
        latticeShift_def, Function.update_apply, fin3_succAbove_0_0, fin3_succAbove_0_1,
        fin3_succAbove_1_0, fin3_succAbove_1_1, fin3_succAbove_2_0, fin3_succAbove_2_1,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num [b00, b10]
  have hQ1_ne : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      discreteRotationCoeff H a b (latticeShift 0 c) ≠ 0 := by
    intro a b c hab hbc hac
    have hHb : H a (latticeShift (latticeShift 0 c) b) ≠ 0 :=
      hcube.1 a _ (fun i ↦ by
        rcases eq_or_ne i b with rfl | hib
        · right; rw [latticeShift_self, latticeShift_of_ne _ hbc, Pi.zero_apply]; rfl
        · rcases eq_or_ne i c with rfl | hic
          · right; rw [latticeShift_of_ne _ hib, latticeShift_self, Pi.zero_apply]; rfl
          · left; rw [latticeShift_of_ne _ hib, latticeShift_of_ne _ hic, Pi.zero_apply])
        (by rw [latticeShift_of_ne _ hab, latticeShift_of_ne _ hac, Pi.zero_apply])
    rw [discreteRotationCoeff_apply]; refine div_ne_zero (fun heq ↦ ?_) hHb
    have hzero : H b (latticeShift (latticeShift 0 c) a) - H b (latticeShift 0 c) = 0 := by
      linarith
    revert hzero
    rcases fin3_distinct_cases hab hbc hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [H, fundCubeH_apply, fundShiftLameCoeff_apply, fundShiftScalarPot_apply,
        fundShiftMatEntry_apply, permWitnessTheta, θa, θb, θc, latticeShift_def,
        Function.update_apply, fin3_succAbove_0_0, fin3_succAbove_0_1, fin3_succAbove_1_0,
        fin3_succAbove_1_1, fin3_succAbove_2_0, fin3_succAbove_2_1, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hinv_mat] <;>
      norm_num [b00, b10]
  have htri := fundSuperposition3R_triangles_not_collinear permWitnessR Xa Xb Xc θa θb θc
    permWitnessTheta hli h00 h11 h22 hdet12 hdet13 hdet23 hsba hsca hsab hscb hsac hsbc
  simp only [fundSuperposition3Face_zero, fundSuperposition3Face_one,
    fundSuperposition3Face_two] at htri
  have huniq := existsUnique_fundSuperposition3R_plane_inter permWitnessR Xa Xb Xc θa θb θc
    permWitnessTheta hli h00 h11 h22 hdet12 hdet13 hdet23 (permWitnessTheta_isUnit x)
    hsba hsca hsab hscb hsac hsbc
  simp only [fundSuperposition3Face_zero, fundSuperposition3Face_one,
    fundSuperposition3Face_two] at huniq
  exact ⟨hnonsym, hli, htri.1, htri.2.1, htri.2.2, huniq, hrabc, hdistinct,
    hcube.2.2.1, hQ0_ne, fun a b c hab hbc hac ↦ ⟨hQ1_ne a b c hab hbc hac,
      hcube.2.2.2.2.2 a b c hab hbc hac⟩⟩

end Witness3D

end Papers.arxiv_2308_15959
