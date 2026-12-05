module

public import PaperLib.Analysis.PDE.Integrable.KdvHierarchy
public import Papers.arxiv_2305_08449.CommutingFlows
public import Papers.arxiv_2305_08449.DeformationAlgorithm
public import Papers.arxiv_2305_08449.GeneralizedDeformation
public import Papers.arxiv_2305_08449.LaxIntegrability
public import Papers.arxiv_2305_08449.StructuralProperties
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Deformed KdV Equation and Hierarchy (`arXiv:2305.08449v1`, Section 4 Example)

This module formalizes Example 1 of Casati and Zhang (`arXiv:2305.08449v1`, Section 4):
1. The `(1+1)`-dimensional KdV hierarchy flows `F_{2n+1} = Φ^n u_x` (in particular `F_1 = u_x`,
   `F_3 = u_{xxx} + 6 u u_x`, and `F_5`), all-`n` pairwise jet-commutativity
   (`AreCommutingJetFlows`), the conserved density `ρ = (1/2) u_x^2 - u^3`, exact all-`n`
   conserved currents `J_{2n+1}` satisfying `∂_x J_{2n+1} = (u_x ∂_x - 3 u^2) F_{2n+1}`
   (line 404, via `PaperLib.Analysis.PDE.Integrable.KdvHierarchy`), explicit fluxes
   `J_1, J_3, J_5`, and a counterexample demonstrating that the printed formula for `J_5` in
   lines 401–402 of the source preprint has opposite overall sign and two typographical misprints.
2. The implicit quadratic equation `ρ̄ = (1/2)(u_x + ρ̄ u_y)^2 - u^3` (Eq. (20), line 368) defining
   `ρ̄` and `L̂ = ∂_x + ρ̄ ∂_y`, its two roots `ρ̄_±` (Eq. (21), line 372), the convergence
   `lim_{u_y → 0} ρ̄_- = ρ`, and the divergence of `ρ̄_+` as `u_y → 0`.
3. Non-circular commutativity `[L̂, T̂_{2n+1}] = 0` for all `n : ℕ` (together with a counterexample
   `exists_deformedKdV_not_regular_lie_ne_zero` showing `IsRegular (1 - L̂ u * u_y)` is sharp),
   the deformed KdV equation (Eq. (22), line 378) `u_t = L̂(L̂^2 u + 3 u^2) - J̄_3 u_y`, its
   `(2+1)`-dimensional Schrödinger Lax pair wired through `LaxIntegrability` Propositions 2 and 4
   (`deformedKdV_laxEquation_iff`, `deformedKdV_laxEquation_of_eq`,
   `deformedKdV_lax_operator_compatibility`, `deformedKdV_lax_compatibility`), and non-circular
   all-`(m, n)` involutivity `[∂_{t_{2m+1}}, ∂_{t_{2n+1}}] u = 0` (lines 410–411) via
   `StructuralProperties`.

## Source correspondence

* KdV density `ρ`, flows `F_1, F_3, F_5`, and conserved currents `J_1, J_3, J_5`, `J_{2n+1}`
  (lines 353–356, 386–407): `kdvFlow1`, `kdvFlow3`, `kdvFlow5`, `kdvDensity`, `kdvFlux1`,
  `kdvFlux3`, `kdvFlux5`, `printedKdVFlux5`, `not_jetTotalDerivT_kdvFlow5_printedKdVFlux5`,
  `jetTotalDerivT_kdvJetFlow_kdvDensity`, `jetTotalDerivT_kdvJetFlux_sub_eq_zero`.
* Implicit quadratic Eq. (20) and branches `ρ̄_±` Eq. (21) (lines 363–375):
  `deformedKdVDensityPlus`, `deformedKdVDensityMinus`, `deformedKdVDensityPlus_spec`,
  `deformedKdVDensityMinus_spec`, `eq_deformedKdVDensityPlus_or_minus`,
  `tendsto_deformedKdVDensityMinus_nhdsWithin_zero`,
  `not_tendsto_deformedKdVDensityPlus_nhdsWithin_zero`.
* Deformed KdV equation Eq. (22), Lax pair, and hierarchy involutivity (lines 357–385, 391–414):
  `deformedKdVSpatialDeriv`, `deformedKdVTimeDeriv`,
  `lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero`, `exists_deformedKdV_not_regular_lie_ne_zero`,
  `deformedKdV_eq_iff`, `deformedKdV_laxEquation_iff`, `deformedKdV_laxEquation_of_eq`,
  `deformedKdV_lax_operator_compatibility`, `deformedKdV_lax_compatibility`,
  `deformedKdV_hierarchy_eq_iff`, `lie_deformedKdVSpatialDeriv_kdvJetFlux_eq_zero`,
  `lie_deformedKdV_all_n_noncircular`, `lie_deformedKdV3_deformedKdV5_apply_eq_zero`.

## Formalization notes

* In Section 4 Example 1 (lines 401–402), the printed formula for `J_5` has the opposite overall
  sign together with two typographical slips (`- 30 u^2 u_{xx}` instead of `+ 30 u^2 u_x^2` and
  `- (1/2) u_{xxx}^3` instead of `+ (1/2) u_{xxx}^2`), refuted in
  `not_jetTotalDerivT_kdvFlow5_printedKdVFlux5` and repaired in `kdvFlux5`
  (`jetTotalDerivT_kdvFlow5_kdvDensity`). In addition, the left-hand side of the hierarchy display
  on line 393 prints `u_{t_{2m+1}}` instead of `u_{t_{2n+1}}`.
  See `Papers/arxiv_2305_08449/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation Filter Topology
open PseudoDifferential hiding C

section KdVJetHierarchy

private theorem toRatDerivation_eq_self {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) :
    IntegrablePDE.toRatDerivation D = D :=
  Derivation.ext fun _ ↦ rfl

private theorem derivation_mvPoly_C
    (D : Derivation ℚ (MvPolynomial (Unit × ℕ) ℚ) (MvPolynomial (Unit × ℕ) ℚ)) (r : ℚ) :
    D (C r) = 0 := by
  rw [C_eq_algebraMap, Derivation.map_algebraMap]

private theorem derivation_mvPoly_one
    (D : Derivation ℚ (MvPolynomial (Unit × ℕ) ℚ) (MvPolynomial (Unit × ℕ) ℚ)) :
    D 1 = 0 := by
  rw [← map_one (algebraMap ℚ (MvPolynomial (Unit × ℕ) ℚ)), Derivation.map_algebraMap]

/-- First flow `F_1 = u_x` of the `(1+1)`-dimensional KdV hierarchy. -/
@[expose] noncomputable def kdvFlow1 : Unit → MvPolynomial (Unit × ℕ) ℚ
  | () => X ((), 1)

theorem kdvFlow1_unit : kdvFlow1 () = X ((), 1) :=
  rfl

/-- Third-order flow `F_3 = u_{xxx} + 6 u u_x` of the `(1+1)`-dimensional KdV hierarchy. -/
@[expose] noncomputable def kdvFlow3 : Unit → MvPolynomial (Unit × ℕ) ℚ
  | () => X ((), 3) + 6 * X ((), 0) * X ((), 1)

theorem kdvFlow3_unit : kdvFlow3 () = X ((), 3) + 6 * X ((), 0) * X ((), 1) :=
  rfl

/-- Fifth-order flow `F_5 = u_{xxxxx} + 10 u u_{xxx} + 20 u_x u_{xx} + 30 u^2 u_x` of the
`(1+1)`-dimensional KdV hierarchy. -/
@[expose] noncomputable def kdvFlow5 : Unit → MvPolynomial (Unit × ℕ) ℚ
  | () =>
    X ((), 5) + 10 * X ((), 0) * X ((), 3) + 20 * X ((), 1) * X ((), 2) +
      30 * X ((), 0) ^ 2 * X ((), 1)

theorem kdvFlow5_unit :
    kdvFlow5 () =
      X ((), 5) + 10 * X ((), 0) * X ((), 3) + 20 * X ((), 1) * X ((), 2) +
        30 * X ((), 0) ^ 2 * X ((), 1) :=
  rfl

/-- Conserved density `ρ = (1/2) u_x^2 - u^3` of the KdV hierarchy (`Example 1`). -/
@[expose] noncomputable def kdvDensity : MvPolynomial (Unit × ℕ) ℚ :=
  C (1 / 2 : ℚ) * X ((), 1) ^ 2 - X ((), 0) ^ 3

/-- Conserved flux `J_1 = ρ = (1/2) u_x^2 - u^3` for the first KdV flow `F_1 = u_x`. -/
@[expose] noncomputable def kdvFlux1 : MvPolynomial (Unit × ℕ) ℚ :=
  kdvDensity

theorem kdvFlux1_def : kdvFlux1 = kdvDensity :=
  rfl

/-- Conserved flux `J_3 = u_x u_{xxx} - (1/2) u_{xx}^2 - 3 u^2 u_{xx} + 6 u u_x^2 - (9/2) u^4`
for the KdV flow `F_3`. -/
@[expose] noncomputable def kdvFlux3 : MvPolynomial (Unit × ℕ) ℚ :=
  X ((), 1) * X ((), 3) - C (1 / 2 : ℚ) * X ((), 2) ^ 2 - 3 * X ((), 0) ^ 2 * X ((), 2) +
    6 * X ((), 0) * X ((), 1) ^ 2 - C (9 / 2 : ℚ) * X ((), 0) ^ 4

theorem kdvFlux3_def :
    kdvFlux3 =
      X ((), 1) * X ((), 3) - C (1 / 2 : ℚ) * X ((), 2) ^ 2 - 3 * X ((), 0) ^ 2 * X ((), 2) +
        6 * X ((), 0) * X ((), 1) ^ 2 - C (9 / 2 : ℚ) * X ((), 0) ^ 4 :=
  rfl

/-- Exact conserved flux `J_5` satisfying `∂_{t_5} ρ = ∂_x J_5` for the fifth-order KdV flow
`F_5`. -/
@[expose] noncomputable def kdvFlux5 : MvPolynomial (Unit × ℕ) ℚ :=
  -18 * X ((), 0) ^ 5 - 30 * X ((), 0) ^ 3 * X ((), 2) + 30 * X ((), 0) ^ 2 * X ((), 1) ^ 2 +
    14 * X ((), 1) ^ 2 * X ((), 2) - 8 * X ((), 0) * X ((), 2) ^ 2 +
    16 * X ((), 0) * X ((), 1) * X ((), 3) + C (1 / 2 : ℚ) * X ((), 3) ^ 2 -
    3 * X ((), 0) ^ 2 * X ((), 4) - X ((), 2) * X ((), 4) + X ((), 1) * X ((), 5)

theorem kdvFlux5_def :
    kdvFlux5 =
      -18 * X ((), 0) ^ 5 - 30 * X ((), 0) ^ 3 * X ((), 2) + 30 * X ((), 0) ^ 2 * X ((), 1) ^ 2 +
        14 * X ((), 1) ^ 2 * X ((), 2) - 8 * X ((), 0) * X ((), 2) ^ 2 +
        16 * X ((), 0) * X ((), 1) * X ((), 3) + C (1 / 2 : ℚ) * X ((), 3) ^ 2 -
        3 * X ((), 0) ^ 2 * X ((), 4) - X ((), 2) * X ((), 4) + X ((), 1) * X ((), 5) :=
  rfl

/-- The printed expression for `J_5` in lines 401–402 of `arXiv:2305.08449v1`, which carries
the opposite overall sign and two typographical misprints (`- 30 u^2 u_{xx}` and
`- (1/2) u_{xxx}^3`). -/
@[expose] noncomputable def printedKdVFlux5 : MvPolynomial (Unit × ℕ) ℚ :=
  18 * X ((), 0) ^ 5 + 30 * X ((), 0) ^ 3 * X ((), 2) - 30 * X ((), 0) ^ 2 * X ((), 2) -
    14 * X ((), 1) ^ 2 * X ((), 2) + 8 * X ((), 0) * X ((), 2) ^ 2 -
    16 * X ((), 0) * X ((), 1) * X ((), 3) - C (1 / 2 : ℚ) * X ((), 3) ^ 3 +
    3 * X ((), 0) ^ 2 * X ((), 4) + X ((), 2) * X ((), 4) - X ((), 1) * X ((), 5)

theorem kdvFlow1_eq_kdvJetFlow : kdvFlow1 () = IntegrablePDE.kdvJetFlow 0 := by
  rw [kdvFlow1_unit, IntegrablePDE.kdvJetFlow_zero]

theorem kdvFlow3_eq_kdvJetFlow : kdvFlow3 () = IntegrablePDE.kdvJetFlow 1 := by
  rw [kdvFlow3_unit, IntegrablePDE.kdvJetFlow_one]

theorem kdvFlow5_eq_kdvJetFlow : kdvFlow5 () = IntegrablePDE.kdvJetFlow 2 := by
  rw [kdvFlow5_unit, IntegrablePDE.kdvJetFlow_two]

theorem kdvDensity_eq_kdvJetDensity : kdvDensity = IntegrablePDE.kdvJetDensity := by
  rw [kdvDensity, IntegrablePDE.kdvJetDensity_def, smul_eq_C_mul]

theorem kdvFlux1_eq_kdvJetFlux : kdvFlux1 = IntegrablePDE.kdvJetFlux 0 := by
  rw [kdvFlux1, kdvDensity_eq_kdvJetDensity, IntegrablePDE.kdvJetFlux_zero]

theorem kdvFlux3_eq_kdvJetFlux : kdvFlux3 = IntegrablePDE.kdvJetFlux 1 := by
  rw [kdvFlux3, IntegrablePDE.kdvJetFlux_one, smul_eq_C_mul, smul_eq_C_mul]

theorem kdvFlux5_eq_kdvJetFlux : kdvFlux5 = IntegrablePDE.kdvJetFlux 2 := by
  rw [kdvFlux5, IntegrablePDE.kdvJetFlux_two, smul_eq_C_mul]

theorem jetTotalDerivT_kdvJetFlow_eq (n : ℕ) :
    jetTotalDerivT (fun _ : Unit ↦ IntegrablePDE.kdvJetFlow n) =
      IntegrablePDE.kdvJetTimeDeriv n := by
  refine derivation_ext fun ⟨i, p⟩ ↦ ?_
  cases i
  rw [jetTotalDerivT_X, IntegrablePDE.kdvJetTimeDeriv_X, jetTotalDerivX_def]

theorem deformJetPoly_kdvJetFlow_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (u : A) (n : ℕ) :
    deformJetPoly D (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlow n) =
      IntegrablePDE.kdvHierarchyFlow D u n := by
  have h := IntegrablePDE.differentialAeval_kdvJetFlow D u n
  rwa [toRatDerivation_eq_self D] at h

theorem kdvFlow1_constantCoeff : constantCoeff (kdvFlow1 ()) = 0 := by
  rw [kdvFlow1_eq_kdvJetFlow, IntegrablePDE.constantCoeff_kdvJetFlow]

theorem kdvFlow3_constantCoeff : constantCoeff (kdvFlow3 ()) = 0 := by
  rw [kdvFlow3_eq_kdvJetFlow, IntegrablePDE.constantCoeff_kdvJetFlow]

theorem kdvFlow5_constantCoeff : constantCoeff (kdvFlow5 ()) = 0 := by
  rw [kdvFlow5_eq_kdvJetFlow, IntegrablePDE.constantCoeff_kdvJetFlow]

/-- The conserved density `ρ = (1/2) u_x^2 - u^3` depends only on `(u, u_x)`. -/
theorem kdvDensity_mem_supported_order_le_one :
    kdvDensity ∈ supported ℚ {im : Unit × ℕ | im.2 ≤ 1} := by
  unfold kdvDensity
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) 2))
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) 3)

/-- **All-`n` KdV conservation law**: for every `n : ℕ`,
`∂_{t_{2n+1}} ρ = ∂_x J_{2n+1}` on `MvPolynomial (Unit × ℕ) ℚ`. -/
theorem jetTotalDerivT_kdvJetFlow_kdvDensity (n : ℕ) :
    jetTotalDerivT (fun _ : Unit ↦ IntegrablePDE.kdvJetFlow n) kdvDensity =
      jetTotalDerivX (IntegrablePDE.kdvJetFlux n) := by
  rw [kdvDensity_eq_kdvJetDensity, jetTotalDerivT_kdvJetFlow_eq, jetTotalDerivX_def]
  exact IntegrablePDE.isJetConservationLaw_kdvJetFlux n

/-- **Conserved current operator identity for all `n : ℕ`** (line 404):
`∂_x J_{2n+1} = u_x ∂_x F_{2n+1} - 3 u^2 F_{2n+1}`. -/
theorem kdvJetFlux_eq_operator (n : ℕ) :
    jetTotalDerivX (IntegrablePDE.kdvJetFlux n) =
      X ((), 1) * jetTotalDerivX (IntegrablePDE.kdvJetFlow n) -
        3 * X ((), 0) ^ 2 * IntegrablePDE.kdvJetFlow n :=
  IntegrablePDE.differentialDeriv_kdvJetFlux_eq n

/-- Potential identity `∂_x w_n = F_{2n+1}` defining `∂_x^{-1} F_{2n+1}` in lines 388–390. -/
theorem kdvJetPotential_deriv (n : ℕ) :
    jetTotalDerivX (IntegrablePDE.kdvJetPotential n) = IntegrablePDE.kdvJetFlow n :=
  rfl

/-- **Lenard–Magri recursion for `F_{2n+1} = Φ^n u_x`** (lines 388–390):
`F_{2n+3} = (∂_x^2 + 4 u) F_{2n+1} + 2 u_x w_n` with `∂_x w_n = F_{2n+1}`. -/
theorem kdvJetFlow_recursion (n : ℕ) :
    IntegrablePDE.kdvJetFlow (n + 1) =
      (jetTotalDerivX : Derivation ℚ _ _)^[2] (IntegrablePDE.kdvJetFlow n) +
        4 * X ((), 0) * IntegrablePDE.kdvJetFlow n +
        2 * X ((), 1) * IntegrablePDE.kdvJetPotential n := by
  rw [IntegrablePDE.kdvJetFlow_def, IntegrablePDE.kdvHierarchyFlow_recursion,
    ← IntegrablePDE.kdvJetFlow_def, ← IntegrablePDE.kdvJetPotential_def, jetTotalDerivX_def,
    differentialDeriv_X]

/-- **All-`(m, n)` jet commutativity of the `(1+1)`-dimensional KdV hierarchy**:
`AreCommutingJetFlows F_{2m+1} F_{2n+1}` for all `m, n : ℕ`. -/
theorem areCommutingJetFlows_kdvJetFlow (m n : ℕ) :
    AreCommutingJetFlows (fun _ : Unit ↦ IntegrablePDE.kdvJetFlow m)
      (fun _ : Unit ↦ IntegrablePDE.kdvJetFlow n) := by
  rw [← lie_jetTotalDerivT_eq_zero_iff, jetTotalDerivT_kdvJetFlow_eq,
    jetTotalDerivT_kdvJetFlow_eq]
  exact IntegrablePDE.lie_kdvJetTimeDeriv_eq_zero m n

/-- **All-`(m, n)` KdV flux involution**: `∂_{t_{2m+1}} J_{2n+1} - ∂_{t_{2n+1}} J_{2m+1} = 0` for
every pair `m, n : ℕ`. -/
theorem jetTotalDerivT_kdvJetFlux_sub_eq_zero (m n : ℕ) :
    jetTotalDerivT (fun _ : Unit ↦ IntegrablePDE.kdvJetFlow m) (IntegrablePDE.kdvJetFlux n) -
        jetTotalDerivT (fun _ : Unit ↦ IntegrablePDE.kdvJetFlow n)
          (IntegrablePDE.kdvJetFlux m) = 0 :=
  jetTotalDerivT_flux_sub_eq_zero_of_jetDensity_of_constantCoeff
    (areCommutingJetFlows_kdvJetFlow m n)
    (jetTotalDerivT_kdvJetFlow_kdvDensity m)
    (jetTotalDerivT_kdvJetFlow_kdvDensity n)
    (fun _ ↦ IntegrablePDE.constantCoeff_kdvJetFlow m)
    (fun _ ↦ IntegrablePDE.constantCoeff_kdvJetFlow n)

/-- Conservation law `∂_{t_1} ρ = ∂_x J_1` for the first KdV flow `F_1 = u_x`. -/
theorem jetTotalDerivT_kdvFlow1_kdvDensity :
    jetTotalDerivT kdvFlow1 kdvDensity = jetTotalDerivX kdvFlux1 := by
  have hF : kdvFlow1 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 0 := funext fun i ↦ by
    cases i; exact kdvFlow1_eq_kdvJetFlow
  rw [hF, kdvFlux1_eq_kdvJetFlux]
  exact jetTotalDerivT_kdvJetFlow_kdvDensity 0

/-- Conservation law `∂_{t_3} ρ = ∂_x J_3` for the third-order KdV flow `F_3`. -/
theorem jetTotalDerivT_kdvFlow3_kdvDensity :
    jetTotalDerivT kdvFlow3 kdvDensity = jetTotalDerivX kdvFlux3 := by
  have hF : kdvFlow3 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 1 := funext fun i ↦ by
    cases i; exact kdvFlow3_eq_kdvJetFlow
  rw [hF, kdvFlux3_eq_kdvJetFlux]
  exact jetTotalDerivT_kdvJetFlow_kdvDensity 1

/-- Conservation law `∂_{t_5} ρ = ∂_x J_5` for the fifth-order KdV flow `F_5`. -/
theorem jetTotalDerivT_kdvFlow5_kdvDensity :
    jetTotalDerivT kdvFlow5 kdvDensity = jetTotalDerivX kdvFlux5 := by
  have hF : kdvFlow5 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 2 := funext fun i ↦ by
    cases i; exact kdvFlow5_eq_kdvJetFlow
  rw [hF, kdvFlux5_eq_kdvJetFlux]
  exact jetTotalDerivT_kdvJetFlow_kdvDensity 2

/-- **Source formula check for `J_5` (lines 401–402)**: the printed expression `printedKdVFlux5`
does not satisfy `∂_{t_5} ρ = ∂_x J_5`. -/
theorem not_jetTotalDerivT_kdvFlow5_printedKdVFlux5 :
    jetTotalDerivT kdvFlow5 kdvDensity ≠ jetTotalDerivX printedKdVFlux5 := by
  intro hcons
  have heval := congrArg (MvPolynomial.eval (fun _ : Unit × ℕ ↦ (1 : ℚ))) hcons
  revert heval
  simp only [kdvDensity, printedKdVFlux5, kdvFlow5_unit, ← map_ofNat C, map_sub, map_add,
    pow_succ, pow_zero, Derivation.leibniz, smul_eq_mul, derivation_mvPoly_C,
    derivation_mvPoly_one, jetTotalDerivT_X, jetTotalDerivX_X, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  simp only [map_ofNat, map_add, map_mul, eval_X, eval_C]
  norm_num

/-- Pairwise jet-commutativity `[F_1, F_3] = 0` of the first and third KdV flows. -/
theorem areCommutingJetFlows_kdvFlow1_kdvFlow3 :
    AreCommutingJetFlows kdvFlow1 kdvFlow3 := by
  have h1 : kdvFlow1 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 0 := funext fun i ↦ by
    cases i; exact kdvFlow1_eq_kdvJetFlow
  have h3 : kdvFlow3 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 1 := funext fun i ↦ by
    cases i; exact kdvFlow3_eq_kdvJetFlow
  rw [h1, h3]
  exact areCommutingJetFlows_kdvJetFlow 0 1

/-- Pairwise jet-commutativity `[F_1, F_5] = 0` of the first and fifth KdV flows. -/
theorem areCommutingJetFlows_kdvFlow1_kdvFlow5 :
    AreCommutingJetFlows kdvFlow1 kdvFlow5 := by
  have h1 : kdvFlow1 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 0 := funext fun i ↦ by
    cases i; exact kdvFlow1_eq_kdvJetFlow
  have h5 : kdvFlow5 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 2 := funext fun i ↦ by
    cases i; exact kdvFlow5_eq_kdvJetFlow
  rw [h1, h5]
  exact areCommutingJetFlows_kdvJetFlow 0 2

/-- Pairwise jet-commutativity `[F_3, F_5] = 0` of the third and fifth KdV flows. -/
theorem areCommutingJetFlows_kdvFlow3_kdvFlow5 :
    AreCommutingJetFlows kdvFlow3 kdvFlow5 := by
  have h3 : kdvFlow3 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 1 := funext fun i ↦ by
    cases i; exact kdvFlow3_eq_kdvJetFlow
  have h5 : kdvFlow5 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 2 := funext fun i ↦ by
    cases i; exact kdvFlow5_eq_kdvJetFlow
  rw [h3, h5]
  exact areCommutingJetFlows_kdvJetFlow 1 2

end KdVJetHierarchy

section DeformedKdVDensityRoots

/-- Discriminant `2 u^3 u_y^2 - 2 u_x u_y + 1` of the implicit quadratic equation
`ρ̄ = (1/2)(u_x + ρ̄ u_y)^2 - u^3` (Eq. (20), line 368 of `arXiv:2305.08449v1`). -/
@[expose] def deformedKdVDiscriminant (u ux uy : ℝ) : ℝ :=
  2 * u ^ 3 * uy ^ 2 - 2 * ux * uy + 1

/-- Plus branch `ρ̄_+ = (-u_x u_y + 1 + √(2 u^3 u_y^2 - 2 u_x u_y + 1)) / u_y^2` of the deformed
KdV conserved density. -/
@[expose] noncomputable def deformedKdVDensityPlus (u ux uy : ℝ) : ℝ :=
  (-ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy)) / uy ^ 2

/-- Minus branch `ρ̄_- = (-u_x u_y + 1 - √(2 u^3 u_y^2 - 2 u_x u_y + 1)) / u_y^2` of the deformed
KdV conserved density, selected by the limit `lim_{u_y → 0} ρ̄_- = (1/2) u_x^2 - u^3`. -/
@[expose] noncomputable def deformedKdVDensityMinus (u ux uy : ℝ) : ℝ :=
  (-ux * uy + 1 - Real.sqrt (deformedKdVDiscriminant u ux uy)) / uy ^ 2

/-- Both branches `ρ̄_+` and `ρ̄_-` solve the implicit quadratic equation
`ρ̄ = (1/2)(u_x + ρ̄ u_y)^2 - u^3` whenever `u_y ≠ 0` and the discriminant is nonnegative. -/
theorem deformedKdVDensityPlus_spec {u ux uy : ℝ} (huy : uy ≠ 0)
    (hdisc : 0 ≤ deformedKdVDiscriminant u ux uy) :
    deformedKdVDensityPlus u ux uy =
      (ux + deformedKdVDensityPlus u ux uy * uy) ^ 2 / 2 - u ^ 3 := by
  unfold deformedKdVDensityPlus
  have huy2 : uy ^ 2 ≠ 0 := pow_ne_zero 2 huy
  have hsq : Real.sqrt (deformedKdVDiscriminant u ux uy) ^ 2 = deformedKdVDiscriminant u ux uy :=
    Real.sq_sqrt hdisc
  have hmul :
      (-ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy)) / uy ^ 2 * uy =
        (-ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy)) / uy := by
    rw [sq, div_mul_eq_div_div, div_mul_cancel₀ _ huy]
  rw [hmul]
  field_simp [huy, huy2]
  unfold deformedKdVDiscriminant at hsq ⊢
  linear_combination -hsq

/-- Minus branch `ρ̄_-` solves the implicit quadratic equation
`ρ̄ = (1/2)(u_x + ρ̄ u_y)^2 - u^3` whenever `u_y ≠ 0` and the discriminant is nonnegative. -/
theorem deformedKdVDensityMinus_spec {u ux uy : ℝ} (huy : uy ≠ 0)
    (hdisc : 0 ≤ deformedKdVDiscriminant u ux uy) :
    deformedKdVDensityMinus u ux uy =
      (ux + deformedKdVDensityMinus u ux uy * uy) ^ 2 / 2 - u ^ 3 := by
  unfold deformedKdVDensityMinus
  have huy2 : uy ^ 2 ≠ 0 := pow_ne_zero 2 huy
  have hsq : Real.sqrt (deformedKdVDiscriminant u ux uy) ^ 2 = deformedKdVDiscriminant u ux uy :=
    Real.sq_sqrt hdisc
  have hmul :
      (-ux * uy + 1 - Real.sqrt (deformedKdVDiscriminant u ux uy)) / uy ^ 2 * uy =
        (-ux * uy + 1 - Real.sqrt (deformedKdVDiscriminant u ux uy)) / uy := by
    rw [sq, div_mul_eq_div_div, div_mul_cancel₀ _ huy]
  rw [hmul]
  field_simp [huy, huy2]
  unfold deformedKdVDiscriminant at hsq ⊢
  linear_combination -hsq

/-- Complete classification of real solutions to `ρ̄ = (1/2)(u_x + ρ̄ u_y)^2 - u^3` for `u_y ≠ 0`:
any solution equals `ρ̄_+` or `ρ̄_-`. -/
theorem eq_deformedKdVDensityPlus_or_minus {u ux uy r : ℝ} (huy : uy ≠ 0)
    (hr : r = (ux + r * uy) ^ 2 / 2 - u ^ 3) :
    r = deformedKdVDensityPlus u ux uy ∨ r = deformedKdVDensityMinus u ux uy := by
  have huy2 : uy ^ 2 ≠ 0 := pow_ne_zero 2 huy
  have hquad : (r * uy ^ 2 + ux * uy - 1) ^ 2 = deformedKdVDiscriminant u ux uy := by
    unfold deformedKdVDiscriminant
    linear_combination (-2 * uy ^ 2) * hr
  have habs := Real.sqrt_sq_eq_abs (r * uy ^ 2 + ux * uy - 1)
  rw [hquad] at habs
  rcases abs_cases (r * uy ^ 2 + ux * uy - 1) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    unfold deformedKdVDensityPlus
    rw [eq_div_iff huy2]
    linarith [habs, hpos]
  · right
    unfold deformedKdVDensityMinus
    rw [eq_div_iff huy2]
    linarith [habs, hneg]

/-- Rationalized form of `ρ̄_-` removing the `0/0` removable singularity at `u_y = 0`:
`ρ̄_- = (u_x^2 - 2 u^3) / (1 - u_x u_y + √(2 u^3 u_y^2 - 2 u_x u_y + 1))`. -/
theorem deformedKdVDensityMinus_eq_div {u ux uy : ℝ} (huy : uy ≠ 0)
    (hdisc : 0 ≤ deformedKdVDiscriminant u ux uy)
    (hden : 1 - ux * uy + Real.sqrt (deformedKdVDiscriminant u ux uy) ≠ 0) :
    deformedKdVDensityMinus u ux uy =
      (ux ^ 2 - 2 * u ^ 3) /
        (1 - ux * uy + Real.sqrt (deformedKdVDiscriminant u ux uy)) := by
  unfold deformedKdVDensityMinus
  have huy2 : uy ^ 2 ≠ 0 := pow_ne_zero 2 huy
  have hsq : Real.sqrt (deformedKdVDiscriminant u ux uy) ^ 2 = deformedKdVDiscriminant u ux uy :=
    Real.sq_sqrt hdisc
  rw [div_eq_div_iff huy2 hden]
  unfold deformedKdVDiscriminant at hsq ⊢
  linear_combination -hsq

/-- **Branch selection as `u_y → 0`**: the minus branch `ρ̄_-` converges to the undeformed KdV
conserved density `ρ = (1/2) u_x^2 - u^3` as `u_y → 0` (`u_y ≠ 0`). -/
theorem tendsto_deformedKdVDensityMinus_nhdsWithin_zero (u ux : ℝ) :
    Tendsto (fun uy ↦ deformedKdVDensityMinus u ux uy) (𝓝[≠] 0) (𝓝 (ux ^ 2 / 2 - u ^ 3)) := by
  have hdisc_cont : Continuous (fun uy ↦ deformedKdVDiscriminant u ux uy) := by
    unfold deformedKdVDiscriminant
    fun_prop
  have hden_cont :
      Continuous (fun uy ↦ 1 - ux * uy + Real.sqrt (deformedKdVDiscriminant u ux uy)) := by
    fun_prop
  have hdisc0 : (0 : ℝ) < deformedKdVDiscriminant u ux 0 := by
    simp [deformedKdVDiscriminant]
  have hden0 :
      1 - ux * 0 + Real.sqrt (deformedKdVDiscriminant u ux 0) = 2 := by
    simp [deformedKdVDiscriminant]
    norm_num
  have hdisc_nhds : ∀ᶠ uy in 𝓝[≠] (0 : ℝ), 0 ≤ deformedKdVDiscriminant u ux uy :=
    nhdsWithin_le_nhds
      (((hdisc_cont.tendsto 0).eventually (Ioi_mem_nhds hdisc0)).mono fun _ h ↦ le_of_lt h)
  have hden_nhds :
      ∀ᶠ uy in 𝓝[≠] (0 : ℝ),
        1 - ux * uy + Real.sqrt (deformedKdVDiscriminant u ux uy) ≠ 0 := by
    refine nhdsWithin_le_nhds (hden_cont.continuousAt.eventually_ne (by rw [hden0]; norm_num))
  have hlim :
      Tendsto
        (fun uy ↦
          (ux ^ 2 - 2 * u ^ 3) /
            (1 - ux * uy + Real.sqrt (deformedKdVDiscriminant u ux uy)))
        (𝓝[≠] 0) (𝓝 (ux ^ 2 / 2 - u ^ 3)) := by
    have hlim' :
        Tendsto
          (fun uy ↦
            (ux ^ 2 - 2 * u ^ 3) /
              (1 - ux * uy + Real.sqrt (deformedKdVDiscriminant u ux uy)))
          (𝓝 0) (𝓝 ((ux ^ 2 - 2 * u ^ 3) / 2)) := by
      have hden_tend := hden_cont.tendsto 0
      rw [hden0] at hden_tend
      exact Tendsto.div tendsto_const_nhds hden_tend (by norm_num)
    have hval : (ux ^ 2 - 2 * u ^ 3) / 2 = ux ^ 2 / 2 - u ^ 3 := by ring
    rw [hval] at hlim'
    exact hlim'.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hdisc_nhds, hden_nhds] with uy huy hdisc hden
  exact (deformedKdVDensityMinus_eq_div huy hdisc hden).symm

/-- **Divergence of the plus branch `ρ̄_+` as `u_y → 0`**: `ρ̄_+` has no finite limit as
`u_y → 0` (`u_y ≠ 0`), confirming that only `ρ̄_-` deforms `ρ`. -/
theorem not_tendsto_deformedKdVDensityPlus_nhdsWithin_zero (u ux : ℝ) :
    ¬ ∃ L : ℝ, Tendsto (fun uy ↦ deformedKdVDensityPlus u ux uy) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hnum_cont :
      Continuous (fun uy ↦ -ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy)) := by
    unfold deformedKdVDiscriminant
    fun_prop
  have hnum0 :
      -ux * 0 + 1 + Real.sqrt (deformedKdVDiscriminant u ux 0) = 2 := by
    simp [deformedKdVDiscriminant]
    norm_num
  have hmul :
      Tendsto (fun uy ↦ deformedKdVDensityPlus u ux uy * uy ^ 2) (𝓝[≠] 0) (𝓝 (L * 0 ^ 2)) :=
    hL.mul ((continuous_pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  have hnum_lim :
      Tendsto (fun uy ↦ -ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy))
        (𝓝[≠] 0) (𝓝 2) := by
    have hnum_tend :
        Tendsto (fun uy ↦ -ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy))
          (𝓝[≠] 0) (𝓝 (-ux * 0 + 1 + Real.sqrt (deformedKdVDiscriminant u ux 0))) :=
      (hnum_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hnum0] at hnum_tend
  have hmul' :
      Tendsto (fun uy ↦ -ux * uy + 1 + Real.sqrt (deformedKdVDiscriminant u ux uy))
        (𝓝[≠] 0) (𝓝 (L * 0 ^ 2)) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with uy huy
    unfold deformedKdVDensityPlus
    exact div_mul_cancel₀ _ (pow_ne_zero 2 huy)
  have heq : (2 : ℝ) = L * 0 ^ 2 := tendsto_nhds_unique hnum_lim hmul'
  norm_num at heq

end DeformedKdVDensityRoots

section DeformedKdVLaxAndHierarchy

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Deformed spatial operator `L̂ = ∂_x + ρ̄ ∂_y` for the deformed KdV system (`Example 1`). -/
@[expose] noncomputable def deformedKdVSpatialDeriv (dx dy : Derivation ℚ A A) (rbar : A) :
    Derivation ℚ A A :=
  dx + rbar • dy

theorem deformedKdVSpatialDeriv_def (dx dy : Derivation ℚ A A) (rbar : A) :
    deformedKdVSpatialDeriv dx dy rbar = dx + rbar • dy :=
  rfl

@[simp]
theorem deformedKdVSpatialDeriv_apply (dx dy : Derivation ℚ A A) (rbar a : A) :
    deformedKdVSpatialDeriv dx dy rbar a = dx a + rbar * dy a := by
  simp [deformedKdVSpatialDeriv_def]

/-- Deformed time operator `T̂ = ∂_t + J̄ ∂_y` associated to a KdV flux polynomial
`J : MvPolynomial (Unit × ℕ) ℚ`. -/
@[expose] noncomputable def deformedKdVTimeDeriv (dt dx dy : Derivation ℚ A A) (rbar u : A)
    (J : MvPolynomial (Unit × ℕ) ℚ) : Derivation ℚ A A :=
  dt + deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) J • dy

theorem deformedKdVTimeDeriv_def (dt dx dy : Derivation ℚ A A) (rbar u : A)
    (J : MvPolynomial (Unit × ℕ) ℚ) :
    deformedKdVTimeDeriv dt dx dy rbar u J =
      dt + deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) J • dy :=
  rfl

@[simp]
theorem deformedKdVTimeDeriv_apply (dt dx dy : Derivation ℚ A A) (rbar u : A)
    (J : MvPolynomial (Unit × ℕ) ℚ) (a : A) :
    deformedKdVTimeDeriv dt dx dy rbar u J a =
      dt a + deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) J * dy a := by
  simp [deformedKdVTimeDeriv_def]

private theorem apply_deformJetPoly_jetTotalDerivX (L : Derivation ℚ A A) (u : Unit → A)
    (f : MvPolynomial (Unit × ℕ) ℚ) :
    L (deformJetPoly L u f) = deformJetPoly L u (jetTotalDerivX f) := by
  refine map_aeval_eq_aeval_derivation L _ jetTotalDerivX (fun ⟨i, p⟩ ↦ ?_) f
  simp [Function.iterate_succ_apply']

/-- **Non-circular commutativity `[L̂, T̂] = 0` for deformed KdV flows**: whenever `rbar` satisfies
the implicit relation `rbar = (1/2)(L̂ u)^2 - u^3`, the Jacobian factor `1 - (L̂ u) * ∂_y u` is
regular, `(F, J)` conserves the KdV density `ρ = (1/2) u_x^2 - u^3`, and `u` solves the deformed
flow `T̂ u = F̄`, the deformed operators `L̂` and `T̂` commute (`[L̂, T̂] = 0`). -/
theorem lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero
    (dt dx dy : Derivation ℚ A A) (rbar u : A)
    (F J : MvPolynomial (Unit × ℕ) ℚ)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxy : ⁅dx, dy⁆ = 0)
    (hty : ⁅dt, dy⁆ = 0)
    (hrbar :
      rbar =
        algebraMap ℚ A (1 / 2 : ℚ) * (deformedKdVSpatialDeriv dx dy rbar u) ^ 2 - u ^ 3)
    (hcons : jetTotalDerivT (fun _ : Unit ↦ F) kdvDensity = jetTotalDerivX J)
    (hTu : deformedKdVTimeDeriv dt dx dy rbar u J u =
      deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) F)
    (hreg : IsRegular (1 - deformedKdVSpatialDeriv dx dy rbar u * dy u)) :
    ⁅deformedKdVSpatialDeriv dx dy rbar, deformedKdVTimeDeriv dt dx dy rbar u J⁆ = 0 := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  set T : Derivation ℚ A A := deformedKdVTimeDeriv dt dx dy rbar u J
  set Jbar : A := deformJetPoly L (fun _ : Unit ↦ u) J
  have hyy : ∀ α β : Unit, ⁅(fun _ : Unit ↦ dy) α, (fun _ : Unit ↦ dy) β⁆ = 0 := by
    intro _ _
    refine Derivation.ext fun a ↦ ?_
    rw [Derivation.commutator_apply, sub_self, zero_apply]
  have hcomm : ⁅L, T⁆ = (L Jbar - T rbar) • dy := by
    have h :=
      lie_add_sum_smul_eq_sum dx dt (fun _ : Unit ↦ dy) (fun _ ↦ rbar) (fun _ ↦ Jbar)
        hxt (fun _ ↦ hxy) (fun _ ↦ hty) hyy
    simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      deformedKdVSpatialDeriv_def, deformedKdVTimeDeriv_def, L, T, Jbar] using h
  set c : A := L Jbar - T rbar
  have hc_eval : ⁅L, T⁆ u = c * dy u := by
    rw [hcomm, smul_apply, smul_eq_mul]
  have hTLu : T (L u) = L (T u) - c * dy u := by
    rw [← hc_eval, Derivation.commutator_apply]
    ring
  have hhalf : (algebraMap ℚ A (1 / 2 : ℚ)) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  have hTrbar : T rbar = L (T u) * L u - 3 * u ^ 2 * T u - L u * dy u * c := by
    have hrbar' : rbar = algebraMap ℚ A (1 / 2 : ℚ) * L u ^ 2 - u ^ 3 := hrbar
    rw [hrbar']
    simp only [map_sub, sq, pow_three, Derivation.leibniz, smul_eq_mul,
      Derivation.map_algebraMap, mul_zero, add_zero, hTLu]
    calc
      algebraMap ℚ A (1 / 2 : ℚ) *
            (L u * (L (T u) - c * dy u) + L u * (L (T u) - c * dy u)) -
          (u * (u * T u + u * T u) + u * u * T u) =
        (algebraMap ℚ A (1 / 2 : ℚ) * 2) * (L u * (L (T u) - c * dy u)) -
          3 * (u * u) * T u := by
        ring
      _ = L (T u) * L u - 3 * (u * u) * T u - L u * dy u * c := by
        rw [hhalf, one_mul]
        ring
  have hLJbar : L Jbar = L (T u) * L u - 3 * u ^ 2 * T u := by
    have hL_J : L Jbar = deformJetPoly L (fun _ : Unit ↦ u) (jetTotalDerivX J) :=
      apply_deformJetPoly_jetTotalDerivX L (fun _ : Unit ↦ u) J
    rw [hL_J, ← hcons]
    simp only [kdvDensity, map_sub, sq, pow_three, Derivation.leibniz, smul_eq_mul,
      derivation_mvPoly_C, jetTotalDerivT_X, Function.iterate_one, Function.iterate_zero_apply]
    simp only [map_add, map_mul, deformJetPoly_C, deformJetPoly_X, Function.iterate_one,
      Function.iterate_zero_apply, ← hTu, ← apply_deformJetPoly_jetTotalDerivX]
    calc
      (algebraMap ℚ A (1 / 2 : ℚ) * (L u * L (T u) + L u * L (T u)) +
            (L u * L u) * 0) -
          (u * (u * T u + u * T u) + u * u * T u) =
        ((algebraMap ℚ A (1 / 2 : ℚ)) * 2) * (L (T u) * L u) - 3 * (u * u) * T u := by
        ring
      _ = L (T u) * L u - 3 * (u * u) * T u := by
        rw [hhalf, one_mul]
  have hc_eq : c = (L u * dy u) * c := by
    calc c = L Jbar - T rbar := rfl
      _ = (L u * dy u) * c := by
        rw [hLJbar, hTrbar]
        ring
  have hc_vanish : (1 - L u * dy u) * c = 0 := by
    rw [sub_mul, one_mul, ← hc_eq, sub_self]
  have hc0 : c = 0 := hreg.left (hc_vanish.trans (mul_zero _).symm)
  rw [hcomm, hc0, zero_smul]

/-- **Deformed KdV equation (Eq. (22), line 378 of `arXiv:2305.08449v1`)**: the deformed third-order
flow `T̂_3 u = F̄_3` is equivalent to `∂_t u = L̂(L̂^2 u + 3 u^2) - J̄_3 ∂_y u`. -/
theorem deformedKdV_eq_iff (dt dx dy : Derivation ℚ A A) (rbar u : A) :
    deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3 u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvFlow3 ()) ↔
      dt u =
        deformedKdVSpatialDeriv dx dy rbar
            ((deformedKdVSpatialDeriv dx dy rbar)^[2] u + 3 * u ^ 2) -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar)
            (fun _ : Unit ↦ u) kdvFlux3 * dy u := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  have hF3 :
      deformJetPoly L (fun _ : Unit ↦ u) (kdvFlow3 ()) = L (L^[2] u + 3 * u ^ 2) := by
    rw [kdvFlow3_eq_kdvJetFlow, deformJetPoly_kdvJetFlow_eq,
      IntegrablePDE.kdvHierarchyFlow_def, IntegrablePDE.kdvPotential_one]
  rw [deformedKdVTimeDeriv_apply, hF3, eq_sub_iff_add_eq]

/-- **Universal Schrödinger Lax operator `M = ∂_x^2 + u - λ`** for the `(1+1)`-dimensional KdV
equation in `DiffOp (jetTotalDerivX (R := ℚ) (κ := Unit))`. -/
@[expose] noncomputable def kdvLaxM (lam : ℚ) :
    DiffOp (jetTotalDerivX (R := ℚ) (κ := Unit)) :=
  TauCeti.OreExtension.X ^ 2 + TauCeti.OreExtension.C (X ((), 0) - C lam)

/-- **Universal third-order KdV auxiliary Lax operator `N = 4 ∂_x^3 + 6 u ∂_x + 3 u_x`**
in `DiffOp (jetTotalDerivX (R := ℚ) (κ := Unit))`. -/
@[expose] noncomputable def kdvLaxN :
    DiffOp (jetTotalDerivX (R := ℚ) (κ := Unit)) :=
  (4 : ℕ) • TauCeti.OreExtension.X ^ 3 +
    TauCeti.OreExtension.C (6 * X ((), 0)) * TauCeti.OreExtension.X +
    TauCeti.OreExtension.C (3 * X ((), 1))

theorem kdvLaxN_eq_kdvLaxB_one :
    kdvLaxN = IntegrablePDE.kdvLaxB (jetTotalDerivX (R := ℚ) (κ := Unit)) (X ((), 0)) 1 := by
  rw [IntegrablePDE.kdvLaxB_one, jetTotalDerivX_X, kdvLaxN]

theorem kdvLaxM_coeff_mem_orderZero (lam : ℚ) (k : ℕ) :
    (kdvLaxM lam).coeff k ∈ (embedOrderZero (R := ℚ) (κ := Unit)).range := by
  rw [kdvLaxM, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.X_pow_eq_monomial,
    TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.coeff_C]
  split_ifs with hk2 hk0 hk0'
  · omega
  · exact ⟨1, by simp⟩
  · exact ⟨X () - C lam, by simp [map_sub]⟩
  · exact ⟨0, by simp⟩

private theorem oreExtension_C_algebraMap_comm {R₀ A₀ : Type*} [CommRing R₀] [CommRing A₀]
    [Algebra R₀ A₀] {D : Derivation R₀ A₀ A₀} (c : R₀) (P : DiffOp D) :
    P * TauCeti.OreExtension.C (algebraMap R₀ A₀ c) =
      TauCeti.OreExtension.C (algebraMap R₀ A₀ c) * P := by
  induction P using TauCeti.OreExtension.induction_on_mul with
  | C a =>
    rw [← TauCeti.OreExtension.C_mul, ← TauCeti.OreExtension.C_mul, mul_comm]
  | X =>
    rw [TauCeti.OreExtension.X_mul_C, AlgHom.id_apply, Derivation.toSigmaDerivation_apply,
      Derivation.map_algebraMap, map_zero, add_zero]
  | add P Q hP hQ => rw [add_mul, mul_add, hP, hQ]
  | mul P Q hP hQ => rw [mul_assoc, hQ, ← mul_assoc, hP, mul_assoc]

theorem lie_kdvLaxN_kdvLaxM (lam : ℚ) :
    ⁅kdvLaxN, kdvLaxM lam⁆ = TauCeti.OreExtension.C (kdvFlow3 ()) := by
  have hN : toPseudoDiffOp kdvLaxN =
      IntegrablePDE.kdvLaxBOp (jetTotalDerivX (R := ℚ) (κ := Unit)) (X ((), 0)) 1 := by
    rw [kdvLaxN_eq_kdvLaxB_one, IntegrablePDE.kdvLaxBOp_def]
  let lamOp : DiffOp (jetTotalDerivX (R := ℚ) (κ := Unit)) :=
    TauCeti.OreExtension.C (C lam)
  have hM : toPseudoDiffOp (kdvLaxM lam) =
      IntegrablePDE.kdvLaxPairOp (jetTotalDerivX (R := ℚ) (κ := Unit)) (X ((), 0)) -
        toPseudoDiffOp lamOp := by
    dsimp only [lamOp]
    rw [kdvLaxM, IntegrablePDE.kdvLaxPairOp_def, map_add, map_pow, toPseudoDiffOp_X,
      d_pow_natCast, Nat.cast_ofNat, map_sub, map_sub, toPseudoDiffOp_C, toPseudoDiffOp_C]
    abel
  have hcomm_lam : ⁅kdvLaxN, lamOp⁆ = 0 := by
    have hC : lamOp =
        TauCeti.OreExtension.C (algebraMap ℚ (MvPolynomial (Unit × ℕ) ℚ) lam) := rfl
    rw [Ring.lie_def, hC,
      oreExtension_C_algebraMap_comm (R₀ := ℚ) (A₀ := MvPolynomial (Unit × ℕ) ℚ) lam kdvLaxN,
      sub_self]
  apply toPseudoDiffOp_injective (D := jetTotalDerivX (R := ℚ) (κ := Unit))
  have hcomm_lam' :
      ⁅IntegrablePDE.kdvLaxBOp (jetTotalDerivX (R := ℚ) (κ := Unit)) (X ((), 0)) 1,
        toPseudoDiffOp lamOp⁆ = 0 := by
    rw [← hN, Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Ring.lie_def, hcomm_lam, map_zero]
  rw [Ring.lie_def, map_sub, map_mul, map_mul, hN, hM, mul_sub, sub_mul,
    sub_sub_sub_comm, ← Ring.lie_def, ← Ring.lie_def, hcomm_lam', sub_zero,
    IntegrablePDE.lie_kdvLaxBOp_kdvLaxPairOp, toPseudoDiffOp_C,
    IntegrablePDE.kdvHierarchyFlow_one, jetTotalDerivX_X,
    show (jetTotalDerivX : Derivation ℚ _ _)^[3] (X ((), 0)) = X ((), 3) by
      simp, kdvFlow3_unit]

theorem jetLaxResidual_kdv (lam : ℚ) :
    jetLaxResidual (kdvLaxM lam) kdvLaxN =
      TauCeti.OreExtension.C (X ((), 0, 1) - embedBijetZero (kdvFlow3 ())) := by
  rw [jetLaxResidual_def]
  have hM_T :
      oreMapDeriv bijetTotalDerivT (embedBijetDiffOp (kdvLaxM lam)) =
        TauCeti.OreExtension.C (X ((), 0, 1)) := by
    refine TauCeti.OreExtension.ext fun k ↦ ?_
    rw [coeff_oreMapDeriv, coeff_embedBijetDiffOp, kdvLaxM, TauCeti.OreExtension.coeff_add,
      TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial,
      TauCeti.OreExtension.coeff_C, TauCeti.OreExtension.coeff_C]
    split_ifs with hk2 hk0 hk0'
    · omega
    · simp
    · simp [embedBijetZero_def]
    · simp
  have hNM :
      ⁅embedBijetDiffOp kdvLaxN, embedBijetDiffOp (kdvLaxM lam)⁆ =
        TauCeti.OreExtension.C (embedBijetZero (kdvFlow3 ())) := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Ring.lie_def,
      lie_kdvLaxN_kdvLaxM, embedBijetDiffOp_C]
  rw [hM_T, hNM, map_sub]

theorem kdvLaxResidual_differentialSpan_eq (lam : ℚ) :
    Ideal.differentialSpan (bijetTotalDerivX (R := ℚ) (κ := Unit))
        (Set.range fun k : ℕ ↦ (jetLaxResidual (kdvLaxM lam) kdvLaxN).coeff k) =
      Ideal.differentialSpan (bijetTotalDerivX (R := ℚ) (κ := Unit))
        (Set.range fun i : Unit ↦ X (i, 0, 1) - embedBijetZero (kdvFlow3 i)) := by
  have hcoeff (k : ℕ) :
      (jetLaxResidual (kdvLaxM lam) kdvLaxN).coeff k =
        if k = 0 then X ((), 0, 1) - embedBijetZero (kdvFlow3 ()) else 0 := by
    rw [jetLaxResidual_kdv, TauCeti.OreExtension.coeff_C]
  refine le_antisymm ?_ ?_
  · rw [Ideal.differentialSpan_le_iff (Ideal.isDifferential_differentialSpan _ _)]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hcoeff k]
    split_ifs
    · exact Ideal.mem_differentialSpan_of_mem _ ⟨(), rfl⟩
    · exact Ideal.zero_mem _
  · rw [Ideal.differentialSpan_le_iff (Ideal.isDifferential_differentialSpan _ _)]
    rintro _ ⟨i, rfl⟩
    cases i
    have h0 := Ideal.mem_differentialSpan_of_mem (bijetTotalDerivX (R := ℚ) (κ := Unit))
      (s := Set.range fun k : ℕ ↦ (jetLaxResidual (kdvLaxM lam) kdvLaxN).coeff k) ⟨0, rfl⟩
    simpa [hcoeff 0] using h0

theorem deformDiffOp_kdvLaxM_evalDiffOp (L : Derivation ℚ A A) (u ψ : A) (lam : ℚ) :
    evalDiffOp L (deformDiffOp L (fun _ : Unit ↦ u) (kdvLaxM lam)) ψ =
      L^[2] ψ + u * ψ - algebraMap ℚ A lam * ψ := by
  rw [kdvLaxM, map_add, map_pow, deformDiffOp_X, deformDiffOp_C, map_add,
    LinearMap.add_apply, evalDiffOp_C, map_sub (deformJetPoly _ _), deformJetPoly_X_zero,
    deformJetPoly_C]
  have hX2 : evalDiffOp L (TauCeti.OreExtension.X ^ 2) ψ = L^[2] ψ := by
    rw [TauCeti.OreExtension.X_pow_eq_monomial, evalDiffOp_monomial, one_mul]
  rw [hX2, sub_mul]
  ring

theorem deformDiffOp_kdvLaxN_evalDiffOp (L : Derivation ℚ A A) (u ψ : A) :
    evalDiffOp L (deformDiffOp L (fun _ : Unit ↦ u) kdvLaxN) ψ =
      4 * L^[3] ψ + 6 * u * L ψ + 3 * L u * ψ := by
  have hdeform :
      deformDiffOp L (fun _ : Unit ↦ u) kdvLaxN =
        (4 : ℕ) • TauCeti.OreExtension.X ^ 3 +
          TauCeti.OreExtension.C (6 * u) * TauCeti.OreExtension.X +
          TauCeti.OreExtension.C (3 * L u) := by
    have h6 : deformJetPoly L (fun _ : Unit ↦ u) (6 * X ((), 0)) = 6 * u := by
      simp [map_ofNat]
    have h3 : deformJetPoly L (fun _ : Unit ↦ u) (3 * X ((), 1)) = 3 * L u := by
      simp [map_ofNat]
    rw [kdvLaxN, map_add, map_add, map_nsmul, map_pow, map_mul, deformDiffOp_X, deformDiffOp_C,
      deformDiffOp_C, h6, h3]
  rw [hdeform, map_add, map_add, map_nsmul, map_mul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    evalDiffOp_X, evalDiffOp_C, evalDiffOp_C]
  have hX3 : evalDiffOp L (TauCeti.OreExtension.X ^ 3) ψ = L^[3] ψ := by
    rw [TauCeti.OreExtension.X_pow_eq_monomial, evalDiffOp_monomial, one_mul]
  rw [hX3, nsmul_eq_mul, Nat.cast_ofNat]

/-- **KdV specialization of Proposition 4 (Lax equivalence)**: for arbitrary derivations
`L, T : Derivation ℚ A A` (in particular `(L̂, T̂_3)`), the deformed Schrödinger Lax equation
`T(M̄) = [N̄, M̄]` is unconditionally equivalent to `T u = L(L^2 u + 3 u^2)` (and hence for
`T = T̂_3` to the deformed KdV equation `u_t = L̂(L̂^2 u + 3 u^2) - J̄_3 u_y`). -/
theorem deformedKdV_laxEquation_iff (L T : Derivation ℚ A A) (u : A) (lam : ℚ) :
    oreMapDeriv T (deformDiffOp L (fun _ : Unit ↦ u) (kdvLaxM lam)) =
        ⁅deformDiffOp L (fun _ : Unit ↦ u) kdvLaxN,
          deformDiffOp L (fun _ : Unit ↦ u) (kdvLaxM lam)⁆ ↔
      T u = L (L^[2] u + 3 * u ^ 2) := by
  rw [deformedLaxEquation_iff_deformedSystem L T (fun _ ↦ u)
    (kdvLaxM_coeff_mem_orderZero lam) (kdvLaxResidual_differentialSpan_eq lam)]
  have hF3 :
      deformJetPoly L (fun _ : Unit ↦ u) (kdvFlow3 ()) = L (L^[2] u + 3 * u ^ 2) := by
    rw [kdvFlow3_eq_kdvJetFlow, deformJetPoly_kdvJetFlow_eq,
      IntegrablePDE.kdvHierarchyFlow_def, IntegrablePDE.kdvPotential_one]
  constructor
  · intro h
    simpa only [hF3] using h ()
  · intro h i
    cases i
    simpa only [hF3] using h

/-- **KdV specialization of Proposition 2 (Lax compatibility via `LaxIntegrability`)**:
when `[L̂, T̂_3] = 0` and `ψ` satisfies the deformed linear system `L̂^2 ψ + u ψ = λ ψ` and
`ψ_t = 4 L̂^3 ψ + 6 u L̂ ψ + 3 (L̂ u) ψ - J̄_3 ψ_y`, Proposition 2 gives
`(T̂_3(M̄) - [N̄, M̄]) ψ = 0`. -/
theorem deformedKdV_lax_operator_compatibility (dt dx dy : Derivation ℚ A A) (rbar u ψ : A)
    (lam : ℚ)
    (hLT :
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3⁆ = 0)
    (hspec : (deformedKdVSpatialDeriv dx dy rbar)^[2] ψ + u * ψ = algebraMap ℚ A lam * ψ)
    (hpsi :
      dt ψ =
        4 * (deformedKdVSpatialDeriv dx dy rbar)^[3] ψ +
          6 * u * deformedKdVSpatialDeriv dx dy rbar ψ +
          3 * deformedKdVSpatialDeriv dx dy rbar u * ψ -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvFlux3 * dy ψ) :
    evalDiffOp (deformedKdVSpatialDeriv dx dy rbar)
      (oreMapDeriv (deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3)
          (deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvLaxM lam)) -
        ⁅deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvLaxN,
          deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvLaxM lam)⁆)
      ψ = 0 := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  set T : Derivation ℚ A A := deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3
  have hM : evalDiffOp L (deformDiffOp L (fun _ : Unit ↦ u) (kdvLaxM lam)) ψ = 0 := by
    rw [deformDiffOp_kdvLaxM_evalDiffOp, hspec, sub_self]
  have hT : T ψ = evalDiffOp L (deformDiffOp L (fun _ : Unit ↦ u) kdvLaxN) ψ := by
    rw [deformDiffOp_kdvLaxN_evalDiffOp, deformedKdVTimeDeriv_apply, hpsi]
    ring
  exact evalDiffOp_laxResidual_eq_zero_of_linearSystem hLT hM hT

/-- **Lax equation for the deformed KdV equation (Section 4, Example 1)**: whenever `u` solves the
deformed KdV equation `∂_t u = L̂(L̂^2 u + 3 u^2) - J̄_3 ∂_y u`, the deformed Lax operators
satisfy `T̂_3(M̄) = [N̄, M̄]`. -/
theorem deformedKdV_laxEquation_of_eq (dt dx dy : Derivation ℚ A A) (rbar u : A) (lam : ℚ)
    (hu :
      dt u =
        deformedKdVSpatialDeriv dx dy rbar
            ((deformedKdVSpatialDeriv dx dy rbar)^[2] u + 3 * u ^ 2) -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvFlux3 * dy u) :
    oreMapDeriv (deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3)
        (deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvLaxM lam)) =
      ⁅deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvLaxN,
        deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvLaxM lam)⁆ := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  set T : Derivation ℚ A A := deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3
  have hTu : T u = L (L^[2] u + 3 * u ^ 2) := by
    have h := (deformedKdV_eq_iff dt dx dy rbar u).mpr hu
    rwa [kdvFlow3_eq_kdvJetFlow, deformJetPoly_kdvJetFlow_eq,
      IntegrablePDE.kdvHierarchyFlow_def, IntegrablePDE.kdvPotential_one] at h
  exact (deformedKdV_laxEquation_iff L T u lam).mpr hTu

/-- **Lax pair compatibility for the deformed KdV equation (Section 4, Example 1)**: when
`[L̂, T̂_3] = 0`, `u` solves `u_t = L̂(L̂^2 u + 3 u^2) - J̄_3 u_y`, and `ψ` satisfies
`ψ_t = 4 L̂^3 ψ + 6 u L̂ ψ + 3 (L̂ u) ψ - J̄_3 ψ_y`, `T̂_3` preserves the eigenspace via
`T̂_3(L̂^2 ψ + u ψ - λ ψ) = N̄(L̂^2 ψ + u ψ - λ ψ)`, proved directly through `LaxIntegrability`
Propositions 2 and 4. -/
theorem deformedKdV_lax_compatibility (dt dx dy : Derivation ℚ A A) (rbar u ψ : A) (lam : ℚ)
    (hLT :
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3⁆ = 0)
    (hu :
      dt u =
        deformedKdVSpatialDeriv dx dy rbar
            ((deformedKdVSpatialDeriv dx dy rbar)^[2] u + 3 * u ^ 2) -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvFlux3 * dy u)
    (hpsi :
      dt ψ =
        4 * (deformedKdVSpatialDeriv dx dy rbar)^[3] ψ +
          6 * u * deformedKdVSpatialDeriv dx dy rbar ψ +
          3 * deformedKdVSpatialDeriv dx dy rbar u * ψ -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvFlux3 * dy ψ) :
    deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3
        ((deformedKdVSpatialDeriv dx dy rbar)^[2] ψ + u * ψ - algebraMap ℚ A lam * ψ) =
      evalDiffOp (deformedKdVSpatialDeriv dx dy rbar)
        (deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvLaxN)
        ((deformedKdVSpatialDeriv dx dy rbar)^[2] ψ + u * ψ - algebraMap ℚ A lam * ψ) := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  set T : Derivation ℚ A A := deformedKdVTimeDeriv dt dx dy rbar u kdvFlux3
  set M : DiffOp L := deformDiffOp L (fun _ : Unit ↦ u) (kdvLaxM lam)
  set N : DiffOp L := deformDiffOp L (fun _ : Unit ↦ u) kdvLaxN
  have hT : T ψ = evalDiffOp L N ψ := by
    rw [deformDiffOp_kdvLaxN_evalDiffOp, deformedKdVTimeDeriv_apply, hpsi]
    ring
  have hLax : oreMapDeriv T M = ⁅N, M⁆ :=
    deformedKdV_laxEquation_of_eq dt dx dy rbar u lam hu
  have hcompat := laxCompatibility_operator_eq hLT M N ψ
  rw [hLax, sub_self, map_zero, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    Derivation.coeFn_coe, hT, sub_self, map_zero, sub_zero, sub_eq_zero] at hcompat
  rw [← deformDiffOp_kdvLaxM_evalDiffOp L u ψ lam]
  exact hcompat

/-- **Deformed KdV hierarchy equation for all `n : ℕ`** (line 393): `T̂_{2n+1} u = F̄_{2n+1}` is
equivalent to `∂_{t_{2n+1}} u = F_{2n+1}|_{∂_x → L̂} - J̄_{2n+1} u_y`. -/
theorem deformedKdV_hierarchy_eq_iff (dt dx dy : Derivation ℚ A A) (rbar u : A) (n : ℕ) :
    deformedKdVTimeDeriv dt dx dy rbar u (IntegrablePDE.kdvJetFlux n) u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
          (IntegrablePDE.kdvJetFlow n) ↔
      dt u =
        IntegrablePDE.kdvHierarchyFlow (deformedKdVSpatialDeriv dx dy rbar) u n -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
            (IntegrablePDE.kdvJetFlux n) * dy u := by
  rw [deformedKdVTimeDeriv_apply,
    deformJetPoly_kdvJetFlow_eq (deformedKdVSpatialDeriv dx dy rbar) u n, eq_sub_iff_add_eq]

/-- **Non-circular commutativity `[L̂, T̂_{2n+1}] = 0` for every order `n : ℕ`** in the
deformed KdV hierarchy. -/
theorem lie_deformedKdVSpatialDeriv_kdvJetFlux_eq_zero
    (dt dx dy : Derivation ℚ A A) (rbar u : A) (n : ℕ)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxy : ⁅dx, dy⁆ = 0)
    (hty : ⁅dt, dy⁆ = 0)
    (hrbar :
      rbar =
        algebraMap ℚ A (1 / 2 : ℚ) * (deformedKdVSpatialDeriv dx dy rbar u) ^ 2 - u ^ 3)
    (hTu : deformedKdVTimeDeriv dt dx dy rbar u (IntegrablePDE.kdvJetFlux n) u =
      deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
        (IntegrablePDE.kdvJetFlow n))
    (hreg : IsRegular (1 - deformedKdVSpatialDeriv dx dy rbar u * dy u)) :
    ⁅deformedKdVSpatialDeriv dx dy rbar,
      deformedKdVTimeDeriv dt dx dy rbar u (IntegrablePDE.kdvJetFlux n)⁆ = 0 :=
  lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero dt dx dy rbar u
    (IntegrablePDE.kdvJetFlow n) (IntegrablePDE.kdvJetFlux n)
    hxt hxy hty hrbar (jetTotalDerivT_kdvJetFlow_kdvDensity n) hTu hreg

/-- Flux symmetry `∂_{t_3} J_5 - ∂_{t_5} J_3 = 0` for the third-order and fifth-order KdV flows. -/
theorem jetTotalDerivT_kdvFlow3_kdvFlux5_sub :
    jetTotalDerivT kdvFlow3 kdvFlux5 - jetTotalDerivT kdvFlow5 kdvFlux3 = 0 := by
  have h3 : kdvFlow3 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 1 := funext fun i ↦ by
    cases i; exact kdvFlow3_eq_kdvJetFlow
  have h5 : kdvFlow5 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 2 := funext fun i ↦ by
    cases i; exact kdvFlow5_eq_kdvJetFlow
  rw [h3, h5, kdvFlux3_eq_kdvJetFlux, kdvFlux5_eq_kdvJetFlux]
  exact jetTotalDerivT_kdvJetFlux_sub_eq_zero 1 2

/-- Flux symmetry `∂_{t_1} J_3 - ∂_{t_3} J_1 = 0` for the first and third KdV flows. -/
theorem jetTotalDerivT_kdvFlow1_kdvFlux3_sub :
    jetTotalDerivT kdvFlow1 kdvFlux3 - jetTotalDerivT kdvFlow3 kdvFlux1 = 0 := by
  have h1 : kdvFlow1 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 0 := funext fun i ↦ by
    cases i; exact kdvFlow1_eq_kdvJetFlow
  have h3 : kdvFlow3 = fun _ : Unit ↦ IntegrablePDE.kdvJetFlow 1 := funext fun i ↦ by
    cases i; exact kdvFlow3_eq_kdvJetFlow
  rw [h1, h3, kdvFlux1_eq_kdvJetFlux, kdvFlux3_eq_kdvJetFlux]
  exact jetTotalDerivT_kdvJetFlux_sub_eq_zero 0 1

/-- **Commutativity of the deformed KdV hierarchy flows (Section 4, Example 1, lines 410–411)**:
for any two commuting `(1+1)`-dimensional KdV flows `(Fm, Jm)` and `(Fn, Jn)` satisfying
`∂_{t_m} J_n - ∂_{t_n} J_m = 0`, if `[L̂, T̂_m] = 0`, `[L̂, T̂_n] = 0`, and `u` solves both deformed
KdV flows `T̂_m u = F̄_m` and `T̂_n u = F̄_n`, then the deformed evolutionary time derivations
commute on `u`: `[∂_{t_m}, ∂_{t_n}] u = 0`. -/
theorem lie_deformedKdV_timeDeriv_apply_eq_zero
    (dtm dtn dx dy : Derivation ℚ A A) (rbar u : A)
    (Fm Fn : Unit → MvPolynomial (Unit × ℕ) ℚ)
    (Jm Jn : MvPolynomial (Unit × ℕ) ℚ)
    (htm_y : ⁅dtm, dy⁆ = 0)
    (htn_y : ⁅dtn, dy⁆ = 0)
    (hLTm : ⁅deformedKdVSpatialDeriv dx dy rbar, deformedKdVTimeDeriv dtm dx dy rbar u Jm⁆ = 0)
    (hLTn : ⁅deformedKdVSpatialDeriv dx dy rbar, deformedKdVTimeDeriv dtn dx dy rbar u Jn⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hfluxSym : jetTotalDerivT Fm Jn - jetTotalDerivT Fn Jm = 0)
    (hum : deformedKdVTimeDeriv dtm dx dy rbar u Jm u =
      deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (Fm ()))
    (hun : deformedKdVTimeDeriv dtn dx dy rbar u Jn u =
      deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (Fn ())) :
    ⁅dtm, dtn⁆ u = 0 := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  set Tm : Derivation ℚ A A := deformedKdVTimeDeriv dtm dx dy rbar u Jm
  set Tn : Derivation ℚ A A := deformedKdVTimeDeriv dtn dx dy rbar u Jn
  set Jmbar : A := deformJetPoly L (fun _ : Unit ↦ u) Jm
  set Jnbar : A := deformJetPoly L (fun _ : Unit ↦ u) Jn
  have hyy : ∀ α β : Unit, ⁅(fun _ : Unit ↦ dy) α, (fun _ : Unit ↦ dy) β⁆ = 0 := by
    intro _ _
    ext a
    rw [Derivation.commutator_apply, sub_self, zero_apply]
  have hTm_deform (p : MvPolynomial (Unit × ℕ) ℚ) :
      Tm (deformJetPoly L (fun _ : Unit ↦ u) p) =
        deformJetPoly L (fun _ : Unit ↦ u) (jetTotalDerivT Fm p) :=
    apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLTm
      (fun i ↦ by cases i; exact hum) p
  have hTn_deform (p : MvPolynomial (Unit × ℕ) ℚ) :
      Tn (deformJetPoly L (fun _ : Unit ↦ u) p) =
        deformJetPoly L (fun _ : Unit ↦ u) (jetTotalDerivT Fn p) :=
    apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT hLTn
      (fun i ↦ by cases i; exact hun) p
  have hTu : ⁅Tm, Tn⁆ u = 0 := by
    rw [Derivation.commutator_apply, hun, hum, hTm_deform, hTn_deform, ← map_sub,
      hcomm (), sub_self, map_zero]
  have hflux : Tm Jnbar - Tn Jmbar = 0 := by
    dsimp only [Jmbar, Jnbar]
    rw [hTm_deform, hTn_deform, ← map_sub, hfluxSym, map_zero]
  have hexp :=
    lie_add_sum_smul_timeDeriv_apply dtm dtn (fun _ : Unit ↦ dy)
      (fun _ ↦ Jmbar) (fun _ ↦ Jnbar) (fun _ ↦ htm_y) (fun _ ↦ htn_y) hyy u
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hexp
  change ⁅Tm, Tn⁆ u = ⁅dtm, dtn⁆ u + (Tm Jnbar - Tn Jmbar) * dy u at hexp
  rw [hflux, zero_mul, add_zero] at hexp
  rw [← hexp]
  exact hTu

/-- **All-`(m, n)` deformed KdV hierarchy involution via `StructuralProperties` (lines 410–411)**:
for arbitrary hierarchy levels `m, n : ℕ`, if `[L̂, T̂_{2m+1}] = 0`, `[L̂, T̂_{2n+1}] = 0`, and `u`
solves both deformed KdV hierarchy flows `T̂_{2m+1} u = F̄_{2m+1}` and `T̂_{2n+1} u = F̄_{2n+1}`,
then `[∂_{t_{2m+1}}, ∂_{t_{2n+1}}] u = 0`. -/
theorem lie_deformedKdV_all_n_timeDeriv_apply_eq_zero
    (dtm dtn dx dy : Derivation ℚ A A) (rbar u : A) (m n : ℕ)
    (htm_y : ⁅dtm, dy⁆ = 0)
    (htn_y : ⁅dtn, dy⁆ = 0)
    (hLTm :
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dtm dx dy rbar u (IntegrablePDE.kdvJetFlux m)⁆ = 0)
    (hLTn :
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dtn dx dy rbar u (IntegrablePDE.kdvJetFlux n)⁆ = 0)
    (hum :
      deformedKdVTimeDeriv dtm dx dy rbar u (IntegrablePDE.kdvJetFlux m) u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
          (IntegrablePDE.kdvJetFlow m))
    (hun :
      deformedKdVTimeDeriv dtn dx dy rbar u (IntegrablePDE.kdvJetFlux n) u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
          (IntegrablePDE.kdvJetFlow n)) :
    ⁅dtm, dtn⁆ u = 0 := by
  set L : Derivation ℚ A A := deformedKdVSpatialDeriv dx dy rbar
  have hyy : ∀ α β : Unit, ⁅(fun _ : Unit ↦ dy) α, (fun _ : Unit ↦ dy) β⁆ = 0 := by
    intro _ _
    ext a
    rw [Derivation.commutator_apply, sub_self, zero_apply]
  have hLTm' :
      ⁅L, dtm + ∑ _ : Unit,
        deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlux m) • dy⁆ = 0 := by
    simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      deformedKdVSpatialDeriv_def, deformedKdVTimeDeriv_def, L] using hLTm
  have hLTn' :
      ⁅L, dtn + ∑ _ : Unit,
        deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlux n) • dy⁆ = 0 := by
    simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      deformedKdVSpatialDeriv_def, deformedKdVTimeDeriv_def, L] using hLTn
  have hum' : ∀ i : Unit,
      (dtm + ∑ _ : Unit,
        deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlux m) • dy)
          ((fun _ : Unit ↦ u) i) =
        deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlow m) := fun i ↦ by
    cases i
    simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      deformedKdVTimeDeriv_def, L] using hum
  have hun' : ∀ i : Unit,
      (dtn + ∑ _ : Unit,
        deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlux n) • dy)
          ((fun _ : Unit ↦ u) i) =
        deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlow n) := fun i ↦ by
    cases i
    simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      deformedKdVTimeDeriv_def, L] using hun
  exact gen_lie_timeDeriv_apply_eq_zero dtm dtn L (fun _ : Unit ↦ dy)
    (fun _ ↦ kdvDensity) (fun _ ↦ IntegrablePDE.kdvJetFlux m)
    (fun _ ↦ IntegrablePDE.kdvJetFlux n) (fun _ ↦ IntegrablePDE.kdvJetFlow m)
    (fun _ ↦ IntegrablePDE.kdvJetFlow n) (fun _ ↦ u)
    (fun _ ↦ htm_y) (fun _ ↦ htn_y) hyy hLTm' hLTn'
    (areCommutingJetFlows_kdvJetFlow n m)
    (fun _ ↦ jetTotalDerivT_kdvJetFlow_kdvDensity m)
    (fun _ ↦ jetTotalDerivT_kdvJetFlow_kdvDensity n)
    (fun _ ↦ IntegrablePDE.constantCoeff_kdvJetFlow m)
    (fun _ ↦ IntegrablePDE.constantCoeff_kdvJetFlow n)
    hum' hun' ()

/-- **Non-circular all-`(m, n)` involutivity of the deformed KdV hierarchy (lines 410–411)**: given
only base commuting derivations `(dtm, dtn, dx, dy)`, a solution `rbar` of the implicit relation
`rbar = (1/2) (L̂ u)^2 - u^3`, implicit-function regularity `IsRegular (1 - L̂ u * dy u)`, and
both deformed KdV hierarchy flows `T̂_{2m+1} u = F̄_{2m+1}` and `T̂_{2n+1} u = F̄_{2n+1}`, we obtain
`[∂_{t_{2m+1}}, ∂_{t_{2n+1}}] u = 0` without assuming `[L̂, T̂_m] = 0` or `[L̂, T̂_n] = 0`. -/
theorem lie_deformedKdV_all_n_noncircular
    (dtm dtn dx dy : Derivation ℚ A A) (rbar u : A) (m n : ℕ)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxy : ⁅dx, dy⁆ = 0)
    (htm_y : ⁅dtm, dy⁆ = 0)
    (htn_y : ⁅dtn, dy⁆ = 0)
    (hrbar :
      rbar =
        algebraMap ℚ A (1 / 2 : ℚ) * (deformedKdVSpatialDeriv dx dy rbar u) ^ 2 - u ^ 3)
    (hreg : IsRegular (1 - deformedKdVSpatialDeriv dx dy rbar u * dy u))
    (hum :
      deformedKdVTimeDeriv dtm dx dy rbar u (IntegrablePDE.kdvJetFlux m) u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
          (IntegrablePDE.kdvJetFlow m))
    (hun :
      deformedKdVTimeDeriv dtn dx dy rbar u (IntegrablePDE.kdvJetFlux n) u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
          (IntegrablePDE.kdvJetFlow n)) :
    ⁅dtm, dtn⁆ u = 0 :=
  lie_deformedKdV_all_n_timeDeriv_apply_eq_zero dtm dtn dx dy rbar u m n htm_y htn_y
    (lie_deformedKdVSpatialDeriv_kdvJetFlux_eq_zero dtm dx dy rbar u m
      hxtm hxy htm_y hrbar hum hreg)
    (lie_deformedKdVSpatialDeriv_kdvJetFlux_eq_zero dtn dx dy rbar u n
      hxtn hxy htn_y hrbar hun hreg)
    hum hun

/-- In particular, the third-order and fifth-order deformed KdV flows commute on `u`:
`[∂_{t_3}, ∂_{t_5}] u = 0`. -/
theorem lie_deformedKdV3_deformedKdV5_apply_eq_zero
    (dt3 dt5 dx dy : Derivation ℚ A A) (rbar u : A)
    (ht3_y : ⁅dt3, dy⁆ = 0)
    (ht5_y : ⁅dt5, dy⁆ = 0)
    (hLT3 :
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt3 dx dy rbar u kdvFlux3⁆ = 0)
    (hLT5 :
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt5 dx dy rbar u kdvFlux5⁆ = 0)
    (hu3 : deformedKdVTimeDeriv dt3 dx dy rbar u kdvFlux3 u =
      deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvFlow3 ()))
    (hu5 : deformedKdVTimeDeriv dt5 dx dy rbar u kdvFlux5 u =
      deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvFlow5 ())) :
    ⁅dt3, dt5⁆ u = 0 := by
  rw [kdvFlux3_eq_kdvJetFlux] at hLT3 hu3
  rw [kdvFlux5_eq_kdvJetFlux] at hLT5 hu5
  rw [kdvFlow3_eq_kdvJetFlow] at hu3
  rw [kdvFlow5_eq_kdvJetFlow] at hu5
  exact lie_deformedKdV_all_n_timeDeriv_apply_eq_zero dt3 dt5 dx dy rbar u 1 2
    ht3_y ht5_y hLT3 hLT5 hu3 hu5

end DeformedKdVLaxAndHierarchy

section NonRegularCounterexample

private abbrev NonRegPoly : Type := MvPolynomial (Fin 5) ℚ

private noncomputable def nonRegIdeal : Ideal NonRegPoly :=
  Ideal.span {X 1 * X 2 - 1, X 1 ^ 2 + 2 * X 0 ^ 3, X 4 ^ 2}

private abbrev NonRegAlg : Type := NonRegPoly ⧸ nonRegIdeal

private noncomputable def nonRegDx0 : Derivation ℚ NonRegPoly NonRegPoly :=
  pderiv 3

private noncomputable def nonRegDt0 : Derivation ℚ NonRegPoly NonRegPoly :=
  -pderiv 3

private noncomputable def nonRegDy0 : Derivation ℚ NonRegPoly NonRegPoly :=
  (X 2 : NonRegPoly) • pderiv 0 + (-(3 : NonRegPoly) * X 0 ^ 2 * X 2 ^ 2) • pderiv 1 +
    ((3 : NonRegPoly) * X 0 ^ 2 * X 2 ^ 4) • pderiv 2

private theorem nonRegDy0_X0 : nonRegDy0 (X 0) = X 2 := by simp [nonRegDy0, pderiv_X]
private theorem nonRegDy0_X1 : nonRegDy0 (X 1) = -3 * X 0 ^ 2 * X 2 ^ 2 := by
  simp [nonRegDy0, pderiv_X]
private theorem nonRegDy0_X2 : nonRegDy0 (X 2) = 3 * X 0 ^ 2 * X 2 ^ 4 := by
  simp [nonRegDy0, pderiv_X]
private theorem nonRegDy0_X3 : nonRegDy0 (X 3) = 0 := by simp [nonRegDy0, pderiv_X]
private theorem nonRegDy0_X4 : nonRegDy0 (X 4) = 0 := by simp [nonRegDy0, pderiv_X]

private theorem pderiv3_two : (pderiv (3 : Fin 5)) (2 : NonRegPoly) = 0 := by
  rw [← map_ofNat (algebraMap ℚ NonRegPoly) 2, Derivation.map_algebraMap]

private theorem pderiv3_three : (pderiv (3 : Fin 5)) (3 : NonRegPoly) = 0 := by
  rw [← map_ofNat (algebraMap ℚ NonRegPoly) 3, Derivation.map_algebraMap]

private theorem nonRegIdeal_isDifferential_dx0 : nonRegIdeal.IsDifferential nonRegDx0 := by
  rw [nonRegIdeal, Ideal.isDifferential_span_iff]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp [nonRegDx0, Derivation.leibniz_pow, pderiv_X, pderiv3_two]

private theorem nonRegIdeal_isDifferential_dt0 : nonRegIdeal.IsDifferential nonRegDt0 :=
  nonRegIdeal_isDifferential_dx0.neg_derivation

private theorem nonRegIdeal_isDifferential_dy0 : nonRegIdeal.IsDifferential nonRegDy0 := by
  rw [nonRegIdeal, Ideal.isDifferential_span_iff]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  have hmem : X 1 * X 2 - 1 ∈ nonRegIdeal := Ideal.subset_span (by simp)
  rcases hg with rfl | rfl | rfl
  · have heq :
        nonRegDy0 (X 1 * X 2 - 1) = (3 * X 0 ^ 2 * X 2 ^ 3) * (X 1 * X 2 - 1) := by
      simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
        nonRegDy0_X1, nonRegDy0_X2, sub_zero]
      ring
    exact heq ▸ Ideal.mul_mem_left _ _ hmem
  · have h2 : nonRegDy0 (2 : NonRegPoly) = 0 := by
      rw [← map_ofNat (algebraMap ℚ NonRegPoly) 2, Derivation.map_algebraMap]
    have heq :
        nonRegDy0 (X 1 ^ 2 + 2 * X 0 ^ 3) = (-6 * X 0 ^ 2 * X 2) * (X 1 * X 2 - 1) := by
      simp only [map_add, Derivation.leibniz, smul_eq_mul, h2, Derivation.leibniz_pow,
        nonRegDy0_X0, nonRegDy0_X1]
      ring
    exact heq ▸ Ideal.mul_mem_left _ _ hmem
  · simp [Derivation.leibniz_pow, nonRegDy0_X4]

private theorem lie_nonRegDx0_nonRegDt0 : ⁅nonRegDx0, nonRegDt0⁆ = 0 :=
  Derivation.ext fun p ↦ by simp [nonRegDx0, nonRegDt0]

private theorem lie_nonRegDx0_nonRegDy0 : ⁅nonRegDx0, nonRegDy0⁆ = 0 := by
  refine derivation_ext fun i ↦ ?_
  fin_cases i <;>
    simp [Derivation.commutator_apply, nonRegDx0, nonRegDy0_X0, nonRegDy0_X1, nonRegDy0_X2,
      nonRegDy0_X3, nonRegDy0_X4, Derivation.leibniz_pow, pderiv_X, pderiv3_three]

private theorem lie_nonRegDt0_nonRegDy0 : ⁅nonRegDt0, nonRegDy0⁆ = 0 := by
  refine Derivation.ext fun p ↦ ?_
  have hp := Derivation.congr_fun lie_nonRegDx0_nonRegDy0 p
  simp only [Derivation.commutator_apply, zero_apply] at hp ⊢
  change (-nonRegDx0) (nonRegDy0 p) - nonRegDy0 ((-nonRegDx0) p) = 0
  simp only [neg_apply, map_neg]
  linear_combination -hp

private theorem lie_nonRegQuotient_eq_zero {D₁ D₂ : Derivation ℚ NonRegPoly NonRegPoly}
    {h₁ : nonRegIdeal.IsDifferential D₁} {h₂ : nonRegIdeal.IsDifferential D₂}
    (hcomm : ⁅D₁, D₂⁆ = 0) :
    ⁅D₁.quotient nonRegIdeal h₁, D₂.quotient nonRegIdeal h₂⁆ = 0 := by
  refine Derivation.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Derivation.commutator_apply, Derivation.quotient_mk, Derivation.quotient_mk,
    Derivation.quotient_mk, Derivation.quotient_mk, ← map_sub, ← Derivation.commutator_apply,
    hcomm, zero_apply, map_zero, zero_apply]

private noncomputable def nonRegVal : Fin 5 → DualNumber ℚ
  | 0 => algebraMap ℚ (DualNumber ℚ) (-1 / 2)
  | 1 => algebraMap ℚ (DualNumber ℚ) (1 / 2)
  | 2 => algebraMap ℚ (DualNumber ℚ) 2
  | 3 => 0
  | 4 => DualNumber.eps

private noncomputable def nonRegEval0 : NonRegPoly →ₐ[ℚ] DualNumber ℚ :=
  aeval nonRegVal

private theorem nonRegIdeal_le_ker_eval0 :
    ∀ p : NonRegPoly, p ∈ nonRegIdeal → nonRegEval0 p = 0 := by
  have hle : nonRegIdeal ≤ RingHom.ker nonRegEval0.toRingHom := by
    rw [nonRegIdeal, Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    change nonRegEval0 g = 0
    rcases hg with rfl | rfl | rfl
    · rw [nonRegEval0, map_sub, map_mul, map_one, aeval_X, aeval_X]
      simp only [nonRegVal, ← map_mul, ← map_one (algebraMap ℚ (DualNumber ℚ)), ← map_sub]
      rw [show (1 / 2 : ℚ) * 2 - 1 = 0 by norm_num, map_zero]
    · rw [nonRegEval0, map_add, map_mul, map_pow, map_pow, map_ofNat, aeval_X, aeval_X]
      simp only [nonRegVal, ← map_pow, ← map_ofNat (algebraMap ℚ (DualNumber ℚ)) 2, ← map_mul,
        ← map_add]
      rw [show (1 / 2 : ℚ) ^ 2 + 2 * (-1 / 2 : ℚ) ^ 3 = 0 by norm_num, map_zero]
    · simp only [nonRegEval0, map_pow, aeval_X, nonRegVal]
      exact DualNumber.eps_pow_two
  exact fun p hp ↦ hle hp

private noncomputable def nonRegEval : NonRegAlg →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ nonRegIdeal nonRegEval0 nonRegIdeal_le_ker_eval0

/-- **Sharpness of the implicit-function regularity hypothesis `IsRegular (1 - L̂ u * ∂_y u)`**:
there exist a commutative `ℚ`-algebra `A`, pairwise commuting derivations `dt, dx, dy`, and
elements `rbar, u : A` satisfying `rbar = (1/2) (L̂ u)^2 - u^3` and the first deformed KdV flow
`T̂_1 u = F̄_1`, while `1 - L̂ u * ∂_y u` is a zero divisor (`¬ IsRegular (1 - L̂ u * ∂_y u)`) and
`[L̂, T̂_1] ≠ 0`. Thus `hreg` cannot be omitted from
`lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero` or
`lie_deformedKdVSpatialDeriv_kdvJetFlux_eq_zero`. -/
theorem exists_deformedKdV_not_regular_lie_ne_zero :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (dt dx dy : Derivation ℚ A A) (rbar u : A),
      ⁅dx, dt⁆ = 0 ∧ ⁅dx, dy⁆ = 0 ∧ ⁅dt, dy⁆ = 0 ∧
      rbar =
        algebraMap ℚ A (1 / 2 : ℚ) * (deformedKdVSpatialDeriv dx dy rbar u) ^ 2 - u ^ 3 ∧
      deformedKdVTimeDeriv dt dx dy rbar u (IntegrablePDE.kdvJetFlux 0) u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u)
          (IntegrablePDE.kdvJetFlow 0) ∧
      ¬ IsRegular (1 - deformedKdVSpatialDeriv dx dy rbar u * dy u) ∧
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt dx dy rbar u (IntegrablePDE.kdvJetFlux 0)⁆ ≠ 0 := by
  let dx : Derivation ℚ NonRegAlg NonRegAlg :=
    nonRegDx0.quotient nonRegIdeal nonRegIdeal_isDifferential_dx0
  let dt : Derivation ℚ NonRegAlg NonRegAlg :=
    nonRegDt0.quotient nonRegIdeal nonRegIdeal_isDifferential_dt0
  let dy : Derivation ℚ NonRegAlg NonRegAlg :=
    nonRegDy0.quotient nonRegIdeal nonRegIdeal_isDifferential_dy0
  let mk : NonRegPoly →ₐ[ℚ] NonRegAlg := Ideal.Quotient.mkₐ ℚ nonRegIdeal
  let rbar : NonRegAlg := mk (X 1 ^ 2 + X 3 * X 4)
  let u : NonRegAlg := mk (X 0)
  let L : Derivation ℚ NonRegAlg NonRegAlg := deformedKdVSpatialDeriv dx dy rbar
  let T : Derivation ℚ NonRegAlg NonRegAlg :=
    deformedKdVTimeDeriv dt dx dy rbar u (IntegrablePDE.kdvJetFlux 0)
  have hdx_mk (p : NonRegPoly) : dx (mk p) = mk (nonRegDx0 p) :=
    Derivation.quotient_mk nonRegDx0 nonRegIdeal nonRegIdeal_isDifferential_dx0 p
  have hdt_neg (a : NonRegAlg) : dt a = -dx a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Derivation.quotient_mk, Derivation.quotient_mk, nonRegDt0, neg_apply, map_neg]
    rfl
  have hdx_u : dx u = 0 := by
    rw [show u = mk (X 0) from rfl, hdx_mk, nonRegDx0, pderiv_X]
    simp
  have hdy_u : dy u = mk (X 2) := by
    change nonRegDy0.quotient nonRegIdeal nonRegIdeal_isDifferential_dy0
        (Ideal.Quotient.mk nonRegIdeal (X 0)) = Ideal.Quotient.mk nonRegIdeal (X 2)
    rw [Derivation.quotient_mk, nonRegDy0_X0]
  have hLu : L u = rbar * mk (X 2) := by
    dsimp only [L]
    rw [deformedKdVSpatialDeriv_apply, hdx_u, zero_add, hdy_u]
  have hrbar : rbar = algebraMap ℚ NonRegAlg (1 / 2 : ℚ) * (L u) ^ 2 - u ^ 3 := by
    have hhalf : (C (1 / 2 : ℚ) : NonRegPoly) * 2 = 1 := by
      rw [← map_ofNat (C : ℚ →+* NonRegPoly) 2, ← map_mul]
      norm_num
    have hdiff_id :
        (C (1 / 2 : ℚ) : NonRegPoly) * ((X 1 ^ 2 + X 3 * X 4) * X 2) ^ 2 - X 0 ^ 3 -
            (X 1 ^ 2 + X 3 * X 4) =
          (C (1 / 2 : ℚ) * X 1 ^ 2 * (X 1 * X 2 + 1) +
              (C (1 / 2 : ℚ) * 2) * X 3 * X 4 * (X 1 * X 2 + 1)) *
              (X 1 * X 2 - 1) -
            C (1 / 2 : ℚ) * (X 1 ^ 2 + 2 * X 0 ^ 3) +
            C (1 / 2 : ℚ) * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2 := by
      have hLHS :
          (C (1 / 2 : ℚ) : NonRegPoly) * ((X 1 ^ 2 + X 3 * X 4) * X 2) ^ 2 - X 0 ^ 3 -
              (X 1 ^ 2 + X 3 * X 4) =
            (C (1 / 2 : ℚ) : NonRegPoly) * ((X 1 ^ 2 + X 3 * X 4) * X 2) ^ 2 -
              (C (1 / 2 : ℚ) * 2) * X 0 ^ 3 - (C (1 / 2 : ℚ) * 2) * (X 1 ^ 2 + X 3 * X 4) := by
        rw [hhalf, one_mul, one_mul]
      rw [hLHS]
      ring
    have hdiff_mem :
        (C (1 / 2 : ℚ) : NonRegPoly) * ((X 1 ^ 2 + X 3 * X 4) * X 2) ^ 2 - X 0 ^ 3 -
            (X 1 ^ 2 + X 3 * X 4) ∈ nonRegIdeal := by
      rw [hdiff_id]
      exact Ideal.add_mem _
        (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have hq : algebraMap ℚ NonRegAlg (1 / 2 : ℚ) * (L u) ^ 2 - u ^ 3 - rbar = 0 := by
      have hq' : mk ((C (1 / 2 : ℚ) : NonRegPoly) * ((X 1 ^ 2 + X 3 * X 4) * X 2) ^ 2 -
          X 0 ^ 3 - (X 1 ^ 2 + X 3 * X 4)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_mem
      simpa only [map_sub, map_mul, map_pow, C_eq_algebraMap, AlgHom.commutes, hLu, rbar, u]
        using hq'
    exact (sub_eq_zero.mp hq).symm
  have hJbar :
      deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlux 0) = rbar := by
    rw [← kdvFlux1_eq_kdvJetFlux, kdvFlux1_def, kdvDensity, map_sub, map_mul, map_pow, map_pow,
      deformJetPoly_C, deformJetPoly_X, deformJetPoly_X, Function.iterate_one,
      Function.iterate_zero_apply]
    exact hrbar.symm
  have hTu :
      T u = deformJetPoly L (fun _ : Unit ↦ u) (IntegrablePDE.kdvJetFlow 0) := by
    rw [← kdvFlow1_eq_kdvJetFlow, kdvFlow1_unit, deformJetPoly_X, Function.iterate_one]
    dsimp only [T]
    rw [deformedKdVTimeDeriv_apply, hJbar, hdt_neg, hdx_u, neg_zero, zero_add, hLu, hdy_u]
  have heval_mk (p : NonRegPoly) : nonRegEval (mk p) = nonRegEval0 p := rfl
  have he_ne : mk (X 4) ≠ 0 := by
    intro h0
    have hev := congrArg nonRegEval h0
    rw [heval_mk, nonRegEval0, aeval_X, map_zero] at hev
    have hsnd := congrArg TrivSqZeroExt.snd hev
    simp [nonRegVal] at hsnd
  have hnot_reg : ¬ IsRegular (1 - L u * dy u) := by
    intro hreg
    have hprod_mem :
        (X 4 : NonRegPoly) * (1 - (X 1 ^ 2 + X 3 * X 4) * X 2 ^ 2) ∈ nonRegIdeal := by
      rw [show (X 4 : NonRegPoly) * (1 - (X 1 ^ 2 + X 3 * X 4) * X 2 ^ 2) =
        (-X 4 * (X 1 * X 2 + 1)) * (X 1 * X 2 - 1) - (X 3 * X 2 ^ 2) * (X 4 ^ 2) by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have hprod_zero : mk (X 4) * (1 - L u * dy u) = 0 := by
      have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hprod_mem
      change mk ((X 4 : NonRegPoly) * (1 - (X 1 ^ 2 + X 3 * X 4) * X 2 ^ 2)) = 0 at hq
      have hrew :
          mk ((X 4 : NonRegPoly) * (1 - (X 1 ^ 2 + X 3 * X 4) * X 2 ^ 2)) =
            mk (X 4) * (1 - L u * dy u) := by
        simp only [map_mul, map_sub, map_one, map_pow, hLu, hdy_u, rbar]
        ring
      rwa [← hrew]
    have hzero' : (1 - L u * dy u) * mk (X 4) = (1 - L u * dy u) * 0 := by
      rw [mul_comm, hprod_zero, mul_zero]
    exact he_ne (hreg.left hzero')
  have hlie_ne : ⁅L, T⁆ ≠ 0 := by
    intro h0
    have h0u := Derivation.congr_fun h0 u
    rw [Derivation.commutator_apply, zero_apply] at h0u
    have hdx_rbar : dx rbar = mk (X 4) := by
      rw [show rbar = mk (X 1 ^ 2 + X 3 * X 4) from rfl, hdx_mk, nonRegDx0]
      simp [Derivation.leibniz_pow, pderiv_X]
    have hdx_dyu : dx (dy u) = 0 := by rw [hdy_u, hdx_mk, nonRegDx0, pderiv_X]; simp
    have hT_eq : T = dt + rbar • dy := by dsimp only [T]; rw [deformedKdVTimeDeriv_def, hJbar]
    have hLTu : L (T u) - T (L u) = 2 * (mk (X 4) * mk (X 2)) := by
      have hTL : T u = rbar * dy u := by
        rw [hT_eq, add_apply, smul_apply, smul_eq_mul, hdt_neg, hdx_u, neg_zero, zero_add]
      have hLL : L u = rbar * dy u := by rw [hLu, hdy_u]
      rw [hTL, ← hLL]
      have hL_eval : L (L u) = dx (rbar * dy u) + rbar * dy (L u) := by
        dsimp only [L]; rw [deformedKdVSpatialDeriv_apply, hLL]
      have hT_eval : T (L u) = -dx (rbar * dy u) + rbar * dy (L u) := by
        rw [hT_eq, add_apply, smul_apply, smul_eq_mul, hLL, hdt_neg]
      have hdx_prod : dx (rbar * dy u) = mk (X 4) * mk (X 2) := by
        rw [dx.leibniz, smul_eq_mul, smul_eq_mul, hdx_rbar, hdx_dyu, mul_zero, zero_add, hdy_u,
          mul_comm]
      rw [hL_eval, hT_eval, hdx_prod]
      ring
    rw [hLTu] at h0u
    have hev := congrArg nonRegEval h0u
    rw [map_mul, map_mul, map_ofNat, heval_mk, heval_mk, nonRegEval0, aeval_X, aeval_X,
      map_zero] at hev
    have hsnd := congrArg TrivSqZeroExt.snd hev
    rw [← map_ofNat (algebraMap ℚ (DualNumber ℚ)) 2] at hsnd
    simp only [nonRegVal, TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps, DualNumber.snd_eps,
      TrivSqZeroExt.snd_zero, smul_eq_mul, op_smul_eq_mul] at hsnd
    norm_num at hsnd
  refine ⟨NonRegAlg, inferInstance, inferInstance, dt, dx, dy, rbar, u,
    lie_nonRegQuotient_eq_zero lie_nonRegDx0_nonRegDt0,
    lie_nonRegQuotient_eq_zero lie_nonRegDx0_nonRegDy0,
    lie_nonRegQuotient_eq_zero lie_nonRegDt0_nonRegDy0,
    hrbar, hTu, hnot_reg, hlie_ne⟩

end NonRegularCounterexample

end Papers.arxiv_2305_08449
