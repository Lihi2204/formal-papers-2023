module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Valenzuela, "Quantization of
   counterexamples to Dirac's conjecture", arXiv:2306.03080 (v1),
   https://arxiv.org/abs/2306.03080. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03080.SecondaryConstraints
public import PaperLib.Geometry.Symplectic.DiracBracket

import TauCeti.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cawley's Counterexample to Dirac's Conjecture

Formalizes Section 4 (`main.tex` lines 326–400) of Mauricio Valenzuela, *Quantization of
counterexamples to Dirac's conjecture* (`arXiv:2306.03080v1`) under standard Lean axioms: phase
space, Legendre transform (Eq. (30)), Euler–Lagrange reduction (`cawleyEulerLagrange_canonical_iff`,
`cawleyEulerLagrange_iff`), total Hamiltonian dynamics (Eqs. (33)–(37)), secondary/tertiary
constraints, ineffectiveness, Castellani reduction, Dirac extended Hamiltonian contrast
(`cawley_px_z_effective`, `cawleyExtendedHamiltonian`,
`hamiltonianVectorField_cawleyExtendedHamiltonian`, `cawley_extendedHamiltonian_gauges_away`),
initial-condition equivalence (Eqs. (38)–(39)), Dirac-bracket gauge fixing (Eqs. (41)–(46)), and
global Grönwall uniqueness.

See `README.md#formalization-notes` for `cawley_tertiary_sign_discrepancy` (`main.tex:348`)
and `cawley_gaugeFixed_literal_pz_deriv_false` (`main.tex:387`, Eq. (44)).
-/

public section

namespace Papers.arxiv_2306_03080

noncomputable section

open ContinuousLinearMap Set TauCeti
open scoped ContDiff

/-! ### Phase Space, Lagrangian, and Legendre Transform -/

/-- Reduced symplectic phase space with coordinates `((x, p_x), (z, p_z))`. -/
@[nolint defsWithUnderscore]
def cawleyBaseSymp : SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))

theorem cawleyBaseSymp_def :
    cawleyBaseSymp = (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ)) := (rfl)

@[simp]
theorem cawleyBaseSymp_apply (u v : (ℝ × ℝ) × (ℝ × ℝ)) :
    cawleyBaseSymp u v =
      (u.1.1 * v.1.2 - u.1.2 * v.1.1) + (u.2.1 * v.2.2 - u.2.2 * v.2.1) := by
  simp [cawleyBaseSymp_def]; ring

/-- Full 6-dimensional symplectic phase space `(((x, p_x), (z, p_z)), (y, p_y))`. -/
@[nolint defsWithUnderscore]
def cawleySymp : SymplecticForm (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
  cawleyBaseSymp.prod (stdSymplecticForm (V := ℝ))

theorem cawleySymp_def : cawleySymp = cawleyBaseSymp.prod (stdSymplecticForm (V := ℝ)) := (rfl)

@[simp]
theorem cawleySymp_apply (u v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleySymp u v = (u.1.1.1 * v.1.1.2 - u.1.1.2 * v.1.1.1) +
      (u.1.2.1 * v.1.2.2 - u.1.2.2 * v.1.2.1) + (u.2.1 * v.2.2 - u.2.2 * v.2.1) := by
  simp [cawleySymp_def]; ring

/-- Continuous linear equivalence identifying `(ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)`
with `(((x, p_x), (z, p_z)), (y, p_y))`. -/
@[nolint defsWithUnderscore]
def cawleyCotangentEquiv :
    ((ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) ≃L[ℝ] (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) where
  toFun qp := (((qp.1.1, qp.2 (1, 0, 0)), (qp.1.2.2, qp.2 (0, 0, 1))), (qp.1.2.1, qp.2 (0, 1, 0)))
  invFun u :=
    ((u.1.1.1, u.2.1, u.1.2.1), u.1.1.2 • fst ℝ ℝ (ℝ × ℝ) +
      u.2.2 • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) + u.1.2.2 • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv qp := by
    rcases qp with ⟨⟨x, y, z⟩, p⟩
    refine Prod.ext rfl (ContinuousLinearMap.ext fun ⟨a, b, c⟩ ↦ ?_)
    have hvec : (a, b, c) = a • (1, (0 : ℝ), (0 : ℝ)) + b • (0, (1 : ℝ), (0 : ℝ)) +
        c • (0, (0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hvec]
    simp only [add_apply, smul_apply, coe_fst', coe_comp, Function.comp_apply, coe_snd',
      smul_eq_mul, map_add, map_smul]; ring
  right_inv := by rintro ⟨⟨⟨x, px⟩, ⟨z, pz⟩⟩, ⟨y, py⟩⟩; ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem cawleyCotangentEquiv_apply (qp : (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) :
    cawleyCotangentEquiv qp =
      (((qp.1.1, qp.2 (1, 0, 0)), (qp.1.2.2, qp.2 (0, 0, 1))), (qp.1.2.1, qp.2 (0, 1, 0))) :=
  (rfl)

@[simp]
theorem cawleyCotangentEquiv_symm_apply (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyCotangentEquiv.symm u =
      ((u.1.1.1, u.2.1, u.1.2.1), u.1.1.2 • fst ℝ ℝ (ℝ × ℝ) +
        u.2.2 • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) +
        u.1.2.2 • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) := (rfl)

/-- `cawleyCotangentEquiv` pulls `cawleySymp` back to `strongDualCotangentSymplecticForm`. -/
theorem cawleySymp_cawleyCotangentEquiv
    (qp₁ qp₂ : (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) :
    cawleySymp (cawleyCotangentEquiv qp₁) (cawleyCotangentEquiv qp₂) =
      strongDualCotangentSymplecticForm qp₁ qp₂ := by
  have hdec : ∀ x y z : ℝ, (x, y, z) = x • (1, (0 : ℝ), (0 : ℝ)) +
      y • (0, (1 : ℝ), (0 : ℝ)) + z • (0, (0 : ℝ), (1 : ℝ)) := fun x y z ↦ by ext <;> simp
  rcases qp₁ with ⟨⟨x₁, y₁, z₁⟩, p₁⟩; rcases qp₂ with ⟨⟨x₂, y₂, z₂⟩, p₂⟩
  simp only [cawleySymp_apply, cawleyCotangentEquiv_apply, strongDualCotangentSymplecticForm_apply]
  conv_rhs => rw [hdec x₁ y₁ z₁, hdec x₂ y₂ z₂]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- `cawleyCotangentEquiv` is a linear symplectomorphism onto `cawleySymp`. -/
theorem isSymplectomorphism_cawleyCotangentEquiv :
    SymplecticForm.IsSymplectomorphism strongDualCotangentSymplecticForm cawleySymp
      cawleyCotangentEquiv.toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff.2 cawleySymp_cawleyCotangentEquiv

/-- Cawley's Lagrangian `L((x, y, z), (vx, vy, vz)) = vx * vz + (1/2) * y * z^2`. -/
@[nolint defsWithUnderscore]
def cawleyLagrangian (qv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  qv.2.1 * qv.2.2.2 + 2⁻¹ * qv.1.2.1 * qv.1.2.2 ^ 2

theorem cawleyLagrangian_def :
    cawleyLagrangian = fun qv ↦ qv.2.1 * qv.2.2.2 + 2⁻¹ * qv.1.2.1 * qv.1.2.2 ^ 2 := (rfl)

@[simp]
theorem cawleyLagrangian_apply (qv : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    cawleyLagrangian qv = qv.2.1 * qv.2.2.2 + 2⁻¹ * qv.1.2.1 * qv.1.2.2 ^ 2 := (rfl)

/-- Primary constraint `c₀(x, p_x, z, p_z, y, p_y) = p_y` for Cawley's system. -/
@[nolint defsWithUnderscore]
def cawleyPrimaryConstraint : Fin 1 → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ := fun _ u ↦ u.2.2

theorem cawleyPrimaryConstraint_def :
    cawleyPrimaryConstraint = fun (_ : Fin 1) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) ↦ u.2.2 :=
  (rfl)

@[simp]
theorem cawleyPrimaryConstraint_apply (i : Fin 1) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyPrimaryConstraint i u = u.2.2 := (rfl)

/-- Canonical Hamiltonian `H_C(x, p_x, z, p_z, y, p_y) = p_x * p_z - (1/2) * y * z^2`. -/
@[nolint defsWithUnderscore]
def cawleyCanonicalHamiltonian (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  u.1.1.2 * u.1.2.2 - 2⁻¹ * u.2.1 * u.1.2.1 ^ 2

theorem cawleyCanonicalHamiltonian_def :
    cawleyCanonicalHamiltonian =
      fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ u.1.1.2 * u.1.2.2 - 2⁻¹ * u.2.1 * u.1.2.1 ^ 2 :=
  (rfl)

@[simp]
theorem cawleyCanonicalHamiltonian_apply (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyCanonicalHamiltonian u = u.1.1.2 * u.1.2.2 - 2⁻¹ * u.2.1 * u.1.2.1 ^ 2 := (rfl)

/-- Velocity recovery map `w((x, y, z), p) = (p_z, 0, p_x)` on the cotangent bundle. -/
@[nolint defsWithUnderscore]
def cawleyVel (qp : (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (qp.2 (0, 0, 1), 0, qp.2 (1, 0, 0))

theorem cawleyVel_def :
    cawleyVel = fun qp : (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ) ↦
      (qp.2 (0, 0, 1), 0, qp.2 (1, 0, 0)) := (rfl)

@[simp]
theorem cawleyVel_apply (qp : (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) :
    cawleyVel qp = (qp.2 (0, 0, 1), 0, qp.2 (1, 0, 0)) := (rfl)

private theorem hasFDerivAt_cawleyLagrangian_vel (q v : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ cawleyLagrangian (q, u))
      (v.2.2 • fst ℝ ℝ (ℝ × ℝ) + v.1 • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) v := by
  have hv3 := hasFDerivAt_snd.comp v (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have h : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ cawleyLagrangian (q, u)) _ v :=
    ((hasFDerivAt_fst.fun_mul hv3).add_const (2⁻¹ * q.2.1 * q.2.2 ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [cawleyLagrangian_apply]; rfl)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy, dz⟩ ↦ by simp; ring)

/-- The Legendre transform of `cawleyLagrangian` gives `p_x = vz`, `p_z = vx`, and `p_y = 0`. -/
theorem cawleyCotangentEquiv_linearLegendreMap (q v : ℝ × ℝ × ℝ) :
    cawleyCotangentEquiv (linearLegendreMap cawleyLagrangian (q, v)) =
      (((q.1, v.2.2), (q.2.2, v.1)), (q.2.1, 0)) := by
  rw [cawleyCotangentEquiv_apply, linearLegendreMap_fst, linearLegendreMap_snd,
    (hasFDerivAt_cawleyLagrangian_vel q v).fderiv]; simp

/-- The Legendre image of `cawleyLagrangian` always lies on `p_y = 0`. -/
theorem mem_primaryConstraintSurface_cawley_linearLegendreMap (q v : ℝ × ℝ × ℝ) :
    cawleyCotangentEquiv (linearLegendreMap cawleyLagrangian (q, v)) ∈
      primaryConstraintSurface cawleyPrimaryConstraint := by
  rw [mem_primaryConstraintSurface_iff, cawleyCotangentEquiv_linearLegendreMap]; intro _; simp

/-- The Legendre Hamiltonian along `cawleyVel` agrees with `cawleyCanonicalHamiltonian`. -/
theorem legendreHamiltonian_cawley_eq (qp : (ℝ × ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ × ℝ)) :
    legendreHamiltonian cawleyLagrangian cawleyVel qp =
      cawleyCanonicalHamiltonian (cawleyCotangentEquiv qp) := by
  have hsplit : (qp.2 (0, 0, 1), (0 : ℝ), qp.2 (1, 0, 0)) =
      qp.2 (0, 0, 1) • (1, (0 : ℝ), (0 : ℝ)) + qp.2 (1, 0, 0) • (0, (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hp : qp.2 (qp.2 (0, 0, 1), 0, qp.2 (1, 0, 0)) =
      qp.2 (0, 0, 1) * qp.2 (1, 0, 0) + qp.2 (1, 0, 0) * qp.2 (0, 0, 1) := by
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [legendreHamiltonian_apply, cawleyVel_apply, hp, cawleyLagrangian_apply,
    cawleyCanonicalHamiltonian_apply, cawleyCotangentEquiv_apply]; ring

/-- Along the Legendre image, `canonicalEnergy cawleyLagrangian` equals both
`cawleyCanonicalHamiltonian` and `legendreHamiltonian cawleyLagrangian cawleyVel`. -/
theorem canonicalEnergy_cawley_eq (q v : ℝ × ℝ × ℝ) :
    canonicalEnergy cawleyLagrangian q v =
        cawleyCanonicalHamiltonian
          (cawleyCotangentEquiv (linearLegendreMap cawleyLagrangian (q, v))) ∧
      canonicalEnergy cawleyLagrangian q v =
        legendreHamiltonian cawleyLagrangian cawleyVel
          (linearLegendreMap cawleyLagrangian (q, v)) := by
  have hE : canonicalEnergy cawleyLagrangian q v = v.2.2 * v.1 - 2⁻¹ * q.2.1 * q.2.2 ^ 2 := by
    rw [canonicalEnergy_apply, (hasFDerivAt_cawleyLagrangian_vel q v).fderiv,
      cawleyLagrangian_apply]; simp; ring
  have hHC : cawleyCanonicalHamiltonian
      (cawleyCotangentEquiv (linearLegendreMap cawleyLagrangian (q, v))) =
      v.2.2 * v.1 - 2⁻¹ * q.2.1 * q.2.2 ^ 2 := by
    rw [cawleyCotangentEquiv_linearLegendreMap, cawleyCanonicalHamiltonian_apply]
  exact ⟨hE.trans hHC.symm, by rw [legendreHamiltonian_cawley_eq, hE, hHC]⟩

private theorem hasFDerivAt_cawleyLagrangian_pos (q v : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ cawleyLagrangian (p, v))
      ((2⁻¹ * q.2.2 ^ 2) • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) +
        (q.2.1 * q.2.2) • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) q := by
  have hy := hasFDerivAt_fst.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have hz := hasFDerivAt_snd.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ cawleyLagrangian (p, v)) _ q :=
    (((hy.const_mul (2⁻¹ : ℝ)).fun_mul (hz.pow 2)).const_add (v.1 * v.2.2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [cawleyLagrangian_apply]; rfl)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy, dz⟩ ↦ ?_)
  simp; ring

/-- Equivalence between the canonical Euler–Lagrange equations for `cawleyLagrangian` and the
component system `z'' = 0`, `-(1/2) z^2 = 0`, and `x'' - y z = 0` for `C²` trajectories `(x, z)`.
-/
theorem cawleyEulerLagrange_canonical_iff {x z : ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (hz : ContDiff ℝ 2 z) (y : ℝ → ℝ) :
    (∀ t, HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ cawleyLagrangian ((x s, y s, z s), u))
          (deriv x s, deriv y s, deriv z s))
        (fderiv ℝ (fun q ↦ cawleyLagrangian (q, (deriv x t, deriv y t, deriv z t)))
          (x t, y t, z t)) t) ↔
      ∀ t, deriv (deriv z) t = 0 ∧ -(2⁻¹ * z t ^ 2) = 0 ∧ deriv (deriv x) t - y t * z t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · have ht : HasDerivAt
        (fun s ↦ deriv z s • fst ℝ ℝ (ℝ × ℝ) +
          deriv x s • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))
        ((2⁻¹ * z t ^ 2) • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) +
          (y t * z t) • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) t := by
      refine ((h t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only
        rw [(hasFDerivAt_cawleyLagrangian_vel (x s, y s, z s)
            (deriv x s, deriv y s, deriv z s)).fderiv]
      · rw [(hasFDerivAt_cawleyLagrangian_pos (x t, y t, z t)
            (deriv x t, deriv y t, deriv z t)).fderiv]
    have h1 :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
        t ht
    have h2 :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
        t ht
    have h3 :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
        t ht
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply, add_apply, smul_apply,
      coe_fst', coe_comp, Function.comp_apply, coe_snd', smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2 h3
    have h20 : (0 : ℝ) = 2⁻¹ * z t ^ 2 := by
      simpa [deriv_const] using h2.deriv
    exact ⟨h1.deriv, by linarith, by linarith [h3.deriv]⟩
  · have hdx_diff : Differentiable ℝ (deriv x) :=
      (hx.iterate_deriv' 1 1).differentiable one_ne_zero
    have hdz_diff : Differentiable ℝ (deriv z) :=
      (hz.iterate_deriv' 1 1).differentiable one_ne_zero
    let Φ : (ℝ × ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ × ℝ) :=
      (fst ℝ ℝ (ℝ × ℝ)).smulRight (fst ℝ ℝ (ℝ × ℝ)) +
        (((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))).smulRight
          ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) +
        ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))).smulRight
          ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))))
    intro t
    have hdz : HasDerivAt (deriv z) 0 t := (hdz_diff t).hasDerivAt.congr_deriv (h t).1
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2⁻¹ * z t ^ 2) t := by
      convert hasDerivAt_const t (0 : ℝ) using 1
      linarith [(h t).2.1]
    have hdx : HasDerivAt (deriv x) (y t * z t) t :=
      (hdx_diff t).hasDerivAt.congr_deriv (by linarith [(h t).2.2])
    have ht := Φ.hasFDerivAt.comp_hasDerivAt t (hdz.prodMk (h0.prodMk hdx))
    refine (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [(hasFDerivAt_cawleyLagrangian_vel (x s, y s, z s)
        (deriv x s, deriv y s, deriv z s)).fderiv]
      simp [Φ]
    · rw [(hasFDerivAt_cawleyLagrangian_pos (x t, y t, z t)
        (deriv x t, deriv y t, deriv z t)).fderiv]
      simp [Φ]

/-- Complete integration of Cawley's Euler–Lagrange equations for `C²` paths `(x, z)` and
arbitrary `y : ℝ → ℝ`: `z(t) = 0` and `x(t) = t * x'(0) + x(0)`. -/
theorem cawleyEulerLagrange_iff {x z : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hz : ContDiff ℝ 2 z)
    (y : ℝ → ℝ) :
    (∀ t, deriv (deriv z) t = 0 ∧ -(2⁻¹ * z t ^ 2) = 0 ∧ deriv (deriv x) t - y t * z t = 0) ↔
      ∀ t, z t = 0 ∧ x t = t * deriv x 0 + x 0 := by
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · have hz_eq : ∀ t, z t = 0 := fun t ↦ by
      have hdz_diff : Differentiable ℝ (deriv z) :=
        (hz.iterate_deriv' 1 1).differentiable one_ne_zero
      have hdz0 : ∀ s, deriv z s = deriv z 0 := fun s ↦
        is_const_of_deriv_eq_zero hdz_diff (fun r ↦ (h r).1) s 0
      have hz_lin : ∀ s, z s = z 0 + s * deriv z 0 := fun s ↦ by
        have hdiff : ∀ r, HasDerivAt (fun u ↦ z u - (z 0 + u * deriv z 0)) 0 r := fun r ↦ by
          have h1 : HasDerivAt z (deriv z 0) r := by
            simpa [hdz0 r] using (hz.differentiable two_ne_zero r).hasDerivAt
          have h2 : HasDerivAt (fun u ↦ z 0 + u * deriv z 0) (deriv z 0) r := by
            simpa using ((hasDerivAt_id r).mul_const (deriv z 0)).const_add (z 0)
          simpa using h1.fun_sub h2
        have hc := is_const_of_deriv_eq_zero (fun r ↦ (hdiff r).differentiableAt)
          (fun r ↦ (hdiff r).deriv) s 0
        simp only [zero_mul, add_zero, sub_self, sub_eq_zero] at hc
        exact hc
      have hz0 : z 0 = 0 := sq_eq_zero_iff.mp (by linarith [(h 0).2.1])
      have hz1 : z 1 = 0 := sq_eq_zero_iff.mp (by linarith [(h 1).2.1])
      have hdz_zero : deriv z 0 = 0 := by linarith [hz_lin 1]
      rw [hz_lin t, hz0, hdz_zero]; ring
    have hdx_diff : Differentiable ℝ (deriv x) :=
      (hx.iterate_deriv' 1 1).differentiable one_ne_zero
    have hdx0 : ∀ s, deriv x s = deriv x 0 := fun s ↦
      is_const_of_deriv_eq_zero hdx_diff
        (fun r ↦ by have hr := (h r).2.2; rw [hz_eq r, mul_zero, sub_zero] at hr; exact hr) s 0
    intro t
    have hdiff : ∀ r, HasDerivAt (fun u ↦ x u - (u * deriv x 0 + x 0)) 0 r := fun r ↦ by
      have h1 : HasDerivAt x (deriv x 0) r := by
        simpa [hdx0 r] using (hx.differentiable two_ne_zero r).hasDerivAt
      have h2 : HasDerivAt (fun u ↦ u * deriv x 0 + x 0) (deriv x 0) r := by
        simpa using ((hasDerivAt_id r).mul_const (deriv x 0)).add_const (x 0)
      simpa using h1.fun_sub h2
    have hc := is_const_of_deriv_eq_zero (fun r ↦ (hdiff r).differentiableAt)
      (fun r ↦ (hdiff r).deriv) t 0
    simp only [zero_mul, zero_add, sub_self, sub_eq_zero] at hc
    exact ⟨hz_eq t, hc⟩
  · have hz_fun : z = fun _ ↦ (0 : ℝ) := funext fun s ↦ (h s).1
    have hx_fun : x = fun s ↦ s * deriv x 0 + x 0 := funext fun s ↦ (h s).2
    have hdx_fun : deriv x = fun _ ↦ deriv x 0 := funext fun s ↦ by
      have hd : HasDerivAt x (deriv x 0) s := by
        rw [hx_fun]
        simpa using ((hasDerivAt_id s).mul_const (deriv x 0)).add_const (x 0)
      exact hd.deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [hz_fun, deriv_const', deriv_const']
    · rw [hz_fun]; norm_num
    · rw [hz_fun, hdx_fun, deriv_const']; ring

/-! ### Total Hamiltonian Dynamics, Secondary Constraints, and Castellani Chain -/

/-- Total Hamiltonian `H_T = H_C + μ(0) * p_y` for Cawley's system. -/
@[nolint defsWithUnderscore]
def cawleyTotalHamiltonian (μ : Fin 1 → ℝ) : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ :=
  totalHamiltonian cawleyCanonicalHamiltonian cawleyPrimaryConstraint μ

theorem cawleyTotalHamiltonian_def (μ : Fin 1 → ℝ) :
    cawleyTotalHamiltonian μ =
      totalHamiltonian cawleyCanonicalHamiltonian cawleyPrimaryConstraint μ := (rfl)

@[simp]
theorem cawleyTotalHamiltonian_apply (μ : Fin 1 → ℝ) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyTotalHamiltonian μ u =
      u.1.1.2 * u.1.2.2 - 2⁻¹ * u.2.1 * u.1.2.1 ^ 2 + μ 0 * u.2.2 := by
  simp [cawleyTotalHamiltonian_def]

/-- Explicit Hamiltonian vector field `X_{H_T}` for Cawley's total Hamiltonian. -/
theorem hamiltonianVectorField_cawleyTotalHamiltonian (μ : Fin 1 → ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleySymp.hamiltonianVectorField (cawleyTotalHamiltonian μ) u =
      (((u.1.2.2, 0), (u.1.1.2, u.2.1 * u.1.2.1)), (μ 0, 2⁻¹ * u.1.2.1 ^ 2)) := by
  have hF := hasFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ) (p := u)
  have hS := hasFDerivAt_snd (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ) (p := u)
  have hH : HasFDerivAt (cawleyTotalHamiltonian μ) _ u :=
    ((((hasFDerivAt_snd.comp u (hasFDerivAt_fst.comp u hF)).fun_mul
        (hasFDerivAt_snd.comp u (hasFDerivAt_snd.comp u hF))).sub
      (((hasFDerivAt_fst.comp u hS).const_mul (2⁻¹ : ℝ)).fun_mul
        ((hasFDerivAt_fst.comp u (hasFDerivAt_snd.comp u hF)).pow 2))).add
      ((hasFDerivAt_snd.comp u hS).const_mul (μ 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by rw [cawleyTotalHamiltonian_apply]; rfl)
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  rintro ⟨⟨⟨dx, dpx⟩, ⟨dz, dpz⟩⟩, ⟨dy, dpy⟩⟩; simp; ring

/-- Equivalence between `IsTotalHamiltonianTraj` for Cawley's system and the six Hamilton
equations of motion together with `p_y = 0`. -/
theorem isTotalHamiltonianTraj_cawley_iff (μ : ℝ → Fin 1 → ℝ)
    (γ : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian cawleyPrimaryConstraint μ γ ↔
      ∀ t, HasDerivAt (fun s ↦ (γ s).1.1.1) ((γ t).1.2.2) t ∧
        HasDerivAt (fun s ↦ (γ s).1.1.2) 0 t ∧
        HasDerivAt (fun s ↦ (γ s).1.2.1) ((γ t).1.1.2) t ∧
        HasDerivAt (fun s ↦ (γ s).1.2.2) ((γ t).2.1 * (γ t).1.2.1) t ∧
        HasDerivAt (fun s ↦ (γ s).2.1) (μ t 0) t ∧
        HasDerivAt (fun s ↦ (γ s).2.2) (2⁻¹ * (γ t).1.2.1 ^ 2) t ∧ (γ t).2.2 = 0 := by
  rw [isTotalHamiltonianTraj_iff]
  refine ⟨fun ⟨hD, hC⟩ t ↦ ?_, fun h ↦ ⟨fun t ↦ ?_, fun t _ ↦ (h t).2.2.2.2.2.2⟩⟩
  · have ht := hD t
    rw [← cawleyTotalHamiltonian_def, hamiltonianVectorField_cawleyTotalHamiltonian] at ht
    exact ⟨ht.fst.fst.fst, ht.fst.fst.snd, ht.fst.snd.fst, ht.fst.snd.snd, ht.snd.fst,
      ht.snd.snd, hC t 0⟩
  · have ht := h t
    rw [← cawleyTotalHamiltonian_def, hamiltonianVectorField_cawleyTotalHamiltonian]
    exact ((ht.1.prodMk ht.2.1).prodMk (ht.2.2.1.prodMk ht.2.2.2.1)).prodMk
      (ht.2.2.2.2.1.prodMk ht.2.2.2.2.2.1)

/-- The Poisson-bracket time derivative `{p_y, H_T}` equals `(1/2) z^2`. -/
theorem cawley_timeDerivConstraint_zero_eq (μ : Fin 1 → ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    timeDerivConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 0 u = 2⁻¹ * u.1.2.1 ^ 2 := by
  rw [timeDerivConstraint_apply, diracSecondaryConstraint_zero,
    SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_cawleyTotalHamiltonian]
  have hpy : HasFDerivAt (cawleyPrimaryConstraint 0) _ u :=
    (hasFDerivAt_snd.comp u
      (hasFDerivAt_snd (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ cawleyPrimaryConstraint_apply 0 w)
  rw [hpy.fderiv]; simp

/-- The secondary constraint `c_{(1)} = {H_T, p_y}` equals `-(1/2) z^2`. -/
theorem cawley_secondaryConstraint_eq (μ : Fin 1 → ℝ) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 1 u = -(2⁻¹ * u.1.2.1 ^ 2) := by
  rw [← neg_neg (diracSecondaryConstraint _ _ _ 1 u),
    ← timeDerivConstraint_eq_neg_diracSecondaryConstraint, cawley_timeDerivConstraint_zero_eq]

private theorem hasFDerivAt_cawley_secondary (μ : Fin 1 → ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    HasFDerivAt (diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
        (cawleyPrimaryConstraint 0) 1)
      ((-u.1.2.1) • (fst ℝ ℝ ℝ).comp ((snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ)))) u := by
  have hz := hasFDerivAt_fst.comp u (hasFDerivAt_snd.comp u
    (hasFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ)))
  have h : HasFDerivAt (diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 1) _ u :=
    ((hz.pow 2).const_mul (2⁻¹ : ℝ)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by rw [cawley_secondaryConstraint_eq]; rfl)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨⟨dx, dpx⟩, ⟨dz, dpz⟩⟩, ⟨dy, dpy⟩⟩ ↦ ?_)
  simp; ring

/-- The Poisson-bracket time derivative `{c_{(1)}, H_T}` equals `-z * p_x`. -/
theorem cawley_timeDerivConstraint_one_eq (μ : Fin 1 → ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    timeDerivConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 1 u = -(u.1.2.1 * u.1.1.2) := by
  rw [timeDerivConstraint_apply, SymplecticForm.poissonBracket_eq_fderiv,
    (hasFDerivAt_cawley_secondary μ u).fderiv, hamiltonianVectorField_cawleyTotalHamiltonian]
  simp

/-- The tertiary constraint `c_{(2)} = {H_T, c_{(1)}}` equals `+z * p_x`. -/
theorem cawley_tertiaryConstraint_eq (μ : Fin 1 → ℝ) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 2 u = u.1.2.1 * u.1.1.2 := by
  rw [← neg_neg (diracSecondaryConstraint _ _ _ 2 u),
    ← timeDerivConstraint_eq_neg_diracSecondaryConstraint, cawley_timeDerivConstraint_one_eq,
    neg_neg]

/-- Sign-discrepancy disproof: `c_{(2)} = {H_T, c_{(1)}} = +z p_x` differs from `-z p_x`
whenever `z ≠ 0` and `p_x ≠ 0` (the literal expression `-z p_x` is `{c_{(1)}, H_T}`). -/
theorem cawley_tertiary_sign_discrepancy (μ : Fin 1 → ℝ)
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (hz : u.1.2.1 ≠ 0) (hpx : u.1.1.2 ≠ 0) :
    diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 2 u ≠ -(u.1.2.1 * u.1.1.2) := by
  rw [cawley_tertiaryConstraint_eq]; exact fun _ ↦ mul_ne_zero hz hpx (by linarith)

/-- The secondary constraint `c_{(1)} = -(1/2) z^2` is ineffective on `{z = 0}`. -/
theorem isIneffectiveOn_cawley_secondaryConstraint (μ : Fin 1 → ℝ) :
    IsIneffectiveOn (diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 1) {u | u.1.2.1 = 0} := by
  rw [isIneffectiveOn_iff]; intro u hu
  rw [(hasFDerivAt_cawley_secondary μ u).fderiv, show u.1.2.1 = 0 from hu]; simp

/-- The tertiary constraint `c_{(2)} = z * p_x` is ineffective on `{z = 0 ∧ p_x = 0}`. -/
theorem isIneffectiveOn_cawley_tertiaryConstraint (μ : Fin 1 → ℝ) :
    IsIneffectiveOn (diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 2) {u | u.1.2.1 = 0 ∧ u.1.1.2 = 0} := by
  rw [isIneffectiveOn_iff]; intro u hu
  have hF := hasFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ) (p := u)
  have hmul : HasFDerivAt (diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
      (cawleyPrimaryConstraint 0) 2) _ u :=
    ((hasFDerivAt_fst.comp u (hasFDerivAt_snd.comp u hF)).fun_mul
      (hasFDerivAt_snd.comp u (hasFDerivAt_fst.comp u hF))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ cawley_tertiaryConstraint_eq μ w)
  rw [hmul.fderiv]; dsimp only [Function.comp_apply]; rw [hu.1, hu.2]; simp

/-- The constraint triple `(p_x, p_y, z)` is first-class on the entire phase space. -/
theorem isFirstClassOn_cawley_constraints :
    IsFirstClassOn cawleySymp
      (![fun u ↦ u.1.1.2, fun u ↦ u.2.2, fun u ↦ u.1.2.1] :
        Fin 3 → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ) Set.univ := by
  rw [isFirstClassOn_iff]; intro i j u _
  have h01 : cawleySymp.poissonBracket
      (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.1.1.2) (fun w ↦ w.2.2) u = 0 := by
    rw [cawleySymp_def]
    change (cawleyBaseSymp.prod (stdSymplecticForm (V := ℝ))).poissonBracket
        ((fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.1.2) ∘ Prod.fst) (Prod.snd ∘ Prod.snd) (u.1, u.2) = 0
    exact cawleyBaseSymp.poissonBracket_prod_fst_snd (stdSymplecticForm (V := ℝ))
      (by fun_prop) (by fun_prop)
  have h02 : cawleySymp.poissonBracket
      (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.1.1.2) (fun w ↦ w.1.2.1) u = 0 := by
    rw [cawleySymp_def]
    change (cawleyBaseSymp.prod (stdSymplecticForm (V := ℝ))).poissonBracket
        ((fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.1.2) ∘ Prod.fst)
        ((fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.2.1) ∘ Prod.fst) (u.1, u.2) = 0
    rw [SymplecticForm.poissonBracket_prod_fst _ _ (by fun_prop) (by fun_prop), cawleyBaseSymp_def]
    change ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))).poissonBracket
        (Prod.snd ∘ Prod.fst) (Prod.fst ∘ Prod.snd) (u.1.1, u.1.2) = 0
    exact (stdSymplecticForm (V := ℝ)).poissonBracket_prod_fst_snd (stdSymplecticForm (V := ℝ))
      (by fun_prop) (by fun_prop)
  have h12 : cawleySymp.poissonBracket
      (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.2.2) (fun w ↦ w.1.2.1) u = 0 := by
    rw [← cawleySymp.neg_poissonBracket, cawleySymp_def]
    change -(cawleyBaseSymp.prod (stdSymplecticForm (V := ℝ))).poissonBracket
        ((fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.2.1) ∘ Prod.fst) (Prod.snd ∘ Prod.snd) (u.1, u.2) = 0
    rw [cawleyBaseSymp.poissonBracket_prod_fst_snd (stdSymplecticForm (V := ℝ))
      (by fun_prop) (by fun_prop), neg_zero]
  fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, ← cawleySymp.neg_poissonBracket]

/-- On `{z = 0 ∧ p_x = 0}`, the Castellani generator chain `(p_y, c_{(1)}, c_{(2)})` reduces in
Poisson brackets to the primary generator term `ε''(t) * p_y`. -/
theorem cawley_castellaniGenerator_poissonBracket_eq (μ : Fin 1 → ℝ) (f : _ → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (hu : u.1.2.1 = 0 ∧ u.1.1.2 = 0) :
    let G : Fin 3 → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ :=
      ![cawleyPrimaryConstraint 0,
        diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
          (cawleyPrimaryConstraint 0) 1,
        diracSecondaryConstraint cawleySymp (cawleyTotalHamiltonian μ)
          (cawleyPrimaryConstraint 0) 2]
    cawleySymp.poissonBracket f (castellaniGenerator G ε t) u =
      cawleySymp.poissonBracket f
        (fun w ↦ iteratedDeriv 2 ε t * cawleyPrimaryConstraint 0 w) u := by
  intro G
  have hGdiff : ∀ n : Fin 3, DifferentiableAt ℝ (G n) u := fun n ↦ by
    fin_cases n
    · have hc0 : G 0 = fun w ↦ w.2.2 := funext (cawleyPrimaryConstraint_apply 0)
      change DifferentiableAt ℝ (G 0) u; rw [hc0]; fun_prop
    · exact (hasFDerivAt_cawley_secondary μ u).differentiableAt
    · have hc2 : G 2 = fun w ↦ w.1.2.1 * w.1.1.2 := funext (cawley_tertiaryConstraint_eq μ)
      change DifferentiableAt ℝ (G 2) u; rw [hc2]; fun_prop
  have hineff : ∀ n : Fin 3, n ≠ 0 →
      IsIneffectiveOn (G n) {w | w.1.2.1 = 0 ∧ w.1.1.2 = 0} := fun n hn ↦ by
    fin_cases n
    · exact absurd rfl hn
    · exact (isIneffectiveOn_iff _ _).2 fun w hw ↦
        (isIneffectiveOn_iff _ _).1 (isIneffectiveOn_cawley_secondaryConstraint μ) w hw.1
    · exact isIneffectiveOn_cawley_tertiaryConstraint μ
  rw [poissonBracket_castellaniGenerator_eq_primary_of_isIneffectiveOn cawleySymp f G ε t hu
    hGdiff hineff, cawleySymp.poissonBracket_const_mul_right]; rfl

/-- Shifting `y ↦ y + ε` and `μ ↦ μ + ε'` preserves `IsTotalHamiltonianTraj` for Cawley's
system (and hence reduced equations of motion). -/
theorem cawley_gaugeShift_isTotalHamiltonianTraj {μ : ℝ → Fin 1 → ℝ}
    {γ : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} {ε ε' : ℝ → ℝ}
    (hγ : IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian
      cawleyPrimaryConstraint μ γ)
    (hε : ∀ t, HasDerivAt ε (ε' t) t) :
    IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian cawleyPrimaryConstraint
      (fun t _ ↦ μ t 0 + ε' t) (fun t ↦ ((γ t).1, ((γ t).2.1 + ε t, (γ t).2.2))) := by
  rw [isTotalHamiltonianTraj_cawley_iff] at hγ ⊢; intro t
  have ht := hγ t
  have hpy0 : (fun s ↦ (γ s).2.2) = fun _ ↦ (0 : ℝ) := funext fun s ↦ (hγ s).2.2.2.2.2.2
  have hpy' : HasDerivAt (fun s ↦ (γ s).2.2) 0 t := by rw [hpy0]; exact hasDerivAt_const t (0 : ℝ)
  have hz : (γ t).1.2.1 = 0 :=
    sq_eq_zero_iff.mp (by linarith [ht.2.2.2.2.2.1.unique hpy'])
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_, ht.2.2.2.2.1.add (hε t), ht.2.2.2.2.2.1, ht.2.2.2.2.2.2⟩
  simpa [hz] using ht.2.2.2.1

/-- Closed-form integration of `p_x' = 0` and `z' = p_x` in Cawley's equations of motion. -/
theorem cawley_eom_z_px_formula {z px : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z (px t) t) (hpx : ∀ t, HasDerivAt px 0 t) (t : ℝ) :
    px t = px 0 ∧ z t = z 0 + t * px 0 := by
  have hpx_eq : ∀ s, px s = px 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hpx r).differentiableAt) (fun r ↦ (hpx r).deriv) s 0
  have hdiff : ∀ s, HasDerivAt (fun r ↦ z r - (z 0 + r * px 0)) 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ z 0 + r * px 0) (px 0) s := by
      simpa using ((hasDerivAt_id s).mul_const (px 0)).const_add (z 0)
    have hzs : HasDerivAt z (px 0) s := by simpa [hpx_eq s] using hz s
    simpa using hzs.fun_sub hlin
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t 0
  simp only [zero_mul, add_zero, sub_self, sub_eq_zero] at hconst
  exact ⟨hpx_eq t, hconst⟩

/-- Along `z' = p_x, p_x' = 0`, global vanishing of `(z, p_x)` is equivalent to `(z 0, p_x 0) = 0`.
-/
theorem cawley_eom_secondary_iff_initial {z px : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z (px t) t) (hpx : ∀ t, HasDerivAt px 0 t) :
    (∀ t, z t = 0 ∧ px t = 0) ↔ z 0 = 0 ∧ px 0 = 0 := by
  refine ⟨fun h ↦ h 0, fun h0 t ↦ ?_⟩
  have hf := cawley_eom_z_px_formula hz hpx t; simp [hf.1, hf.2, h0.1, h0.2]

/-- If `z' = p_x`, `p_x' = 0`, and `z(0) = 0 ∧ p_x(0) = 0`, all time derivatives at `0` vanish. -/
theorem cawley_eom_iteratedDeriv_eq_zero {z px : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z (px t) t) (hpx : ∀ t, HasDerivAt px 0 t)
    (h0 : z 0 = 0 ∧ px 0 = 0) (n : ℕ) :
    iteratedDeriv n z 0 = 0 ∧ iteratedDeriv n px 0 = 0 := by
  have hall := (cawley_eom_secondary_iff_initial hz hpx).2 h0
  simp [funext fun t ↦ (hall t).1, funext fun t ↦ (hall t).2]

/-- Every total Hamiltonian trajectory of Cawley's system satisfies `z = 0`, `p_x = 0`,
`p_z' = 0`, and `x(t) = t * p_z(0) + x(0)`. -/
theorem cawley_isTotalHamiltonianTraj_solution {μ : ℝ → Fin 1 → ℝ}
    {γ : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)}
    (hγ : IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian
      cawleyPrimaryConstraint μ γ) (t : ℝ) :
    (γ t).1.2.1 = 0 ∧ (γ t).1.1.2 = 0 ∧ (γ t).1.2.2 = (γ 0).1.2.2 ∧
      (γ t).1.1.1 = t * (γ 0).1.2.2 + (γ 0).1.1.1 := by
  rw [isTotalHamiltonianTraj_cawley_iff] at hγ
  have hz : ∀ s, (γ s).1.2.1 = 0 := fun s ↦ by
    have hpy0 : (fun r ↦ (γ r).2.2) = fun _ ↦ (0 : ℝ) := funext fun r ↦ (hγ r).2.2.2.2.2.2
    have hpy' : HasDerivAt (fun r ↦ (γ r).2.2) 0 s := by rw [hpy0]; exact hasDerivAt_const s (0 : ℝ)
    exact sq_eq_zero_iff.mp (by linarith [(hγ s).2.2.2.2.2.1.unique hpy'])
  have hpx : ∀ s, (γ s).1.1.2 = 0 := fun s ↦ by
    have hz0 : (fun r ↦ (γ r).1.2.1) = fun _ ↦ (0 : ℝ) := funext hz
    have hz' : HasDerivAt (fun r ↦ (γ r).1.2.1) 0 s := by
      rw [hz0]; exact hasDerivAt_const s (0 : ℝ)
    exact (hz'.unique (hγ s).2.2.1).symm
  have hxpz := cawley_eom_z_px_formula (fun s ↦ (hγ s).1)
    (fun s ↦ by simpa [hz s] using (hγ s).2.2.2.1) t
  exact ⟨hz t, hpx t, hxpz.1, by linarith [hxpz.2]⟩

/-- Canonical bracket relations `{x, p_x} = 1` and `{z, p_z} = 1`, showing that `p_x` and `z`
act as effective symmetry generators if promoted to the Dirac extended Hamiltonian. -/
theorem cawley_px_z_effective (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleySymp.poissonBracket (fun w ↦ w.1.1.1) (fun w ↦ w.1.1.2) u = 1 ∧
      cawleySymp.poissonBracket (fun w ↦ w.1.2.1) (fun w ↦ w.1.2.2) u = 1 := by
  have hF := hasFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ) (p := u)
  have hf1 : fderiv ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.1.1.1) u =
      (fst ℝ ℝ ℝ).comp ((fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ))) :=
    (hasFDerivAt_fst.comp u (hasFDerivAt_fst.comp u hF)).fderiv
  have hp1 : fderiv ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.1.1.2) u =
      (snd ℝ ℝ ℝ).comp ((fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ))) :=
    (hasFDerivAt_snd.comp u (hasFDerivAt_fst.comp u hF)).fderiv
  have hf2 : fderiv ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.1.2.1) u =
      (fst ℝ ℝ ℝ).comp ((snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ))) :=
    (hasFDerivAt_fst.comp u (hasFDerivAt_snd.comp u hF)).fderiv
  have hp2 : fderiv ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ w.1.2.2) u =
      (snd ℝ ℝ ℝ).comp ((snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ))) :=
    (hasFDerivAt_snd.comp u (hasFDerivAt_snd.comp u hF)).fderiv
  have hXpx :
      cawleySymp.hamiltonianVectorField (fun w ↦ w.1.1.2) u = (((1, 0), (0, 0)), (0, 0)) := by
    rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hp1]
    rintro ⟨⟨⟨dx, dpx⟩, ⟨dz, dpz⟩⟩, ⟨dy, dpy⟩⟩; simp
  have hXpz :
      cawleySymp.hamiltonianVectorField (fun w ↦ w.1.2.2) u = (((0, 0), (1, 0)), (0, 0)) := by
    rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hp2]
    rintro ⟨⟨⟨dx, dpx⟩, ⟨dz, dpz⟩⟩, ⟨dy, dpy⟩⟩; simp
  refine ⟨?_, ?_⟩
  · rw [SymplecticForm.poissonBracket_eq_fderiv, hXpx, hf1]; simp
  · rw [SymplecticForm.poissonBracket_eq_fderiv, hXpz, hf2]; simp

/-- Dirac extended Hamiltonian `H_E = H_T + μ_x * p_x + μ_z * z` adding the first-class
secondary and tertiary constraints `(p_x, z)` with Lagrange multipliers `(μ_x, μ_z)`. -/
@[nolint defsWithUnderscore]
def cawleyExtendedHamiltonian (μ μx μz : ℝ) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  cawleyTotalHamiltonian (fun _ ↦ μ) u + μx * u.1.1.2 + μz * u.1.2.1

theorem cawleyExtendedHamiltonian_def (μ μx μz : ℝ) :
    cawleyExtendedHamiltonian μ μx μz =
      fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
        cawleyTotalHamiltonian (fun _ ↦ μ) u + μx * u.1.1.2 + μz * u.1.2.1 := (rfl)

@[simp]
theorem cawleyExtendedHamiltonian_apply (μ μx μz : ℝ) (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyExtendedHamiltonian μ μx μz u =
      u.1.1.2 * u.1.2.2 - 2⁻¹ * u.2.1 * u.1.2.1 ^ 2 + μ * u.2.2 + μx * u.1.1.2 + μz * u.1.2.1 := by
  simp [cawleyExtendedHamiltonian_def]

/-- Explicit Hamiltonian vector field `X_{H_E}` for Cawley's Dirac extended Hamiltonian. -/
theorem hamiltonianVectorField_cawleyExtendedHamiltonian (μ μx μz : ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleySymp.hamiltonianVectorField (cawleyExtendedHamiltonian μ μx μz) u =
      (((u.1.2.2 + μx, 0), (u.1.1.2, u.2.1 * u.1.2.1 - μz)), (μ, 2⁻¹ * u.1.2.1 ^ 2)) := by
  have hF := hasFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ) (p := u)
  have hS := hasFDerivAt_snd (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ × ℝ) (p := u)
  have hpx := hasFDerivAt_snd.comp u (hasFDerivAt_fst.comp u hF)
  have hz := hasFDerivAt_fst.comp u (hasFDerivAt_snd.comp u hF)
  have hH : HasFDerivAt (cawleyExtendedHamiltonian μ μx μz) _ u :=
    (((((hpx.fun_mul (hasFDerivAt_snd.comp u (hasFDerivAt_snd.comp u hF))).sub
        (((hasFDerivAt_fst.comp u hS).const_mul (2⁻¹ : ℝ)).fun_mul (hz.pow 2))).add
        ((hasFDerivAt_snd.comp u hS).const_mul μ)).add
        (hpx.const_mul μx)).add
        (hz.const_mul μz)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by rw [cawleyExtendedHamiltonian_apply]; rfl)
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  rintro ⟨⟨⟨dx, dpx⟩, ⟨dz, dpz⟩⟩, ⟨dy, dpy⟩⟩; simp; ring

/-- Under the Dirac extended Hamiltonian `H_E`, any smooth curves `x(t), y(t), p_z(t)` are
realized on the constraint surface `p_x = z = p_y = 0` by choosing multipliers
`μ = y'`, `μ_x = x' - p_z`, and `μ_z = -p_z'`, erroneously gauging away all physical degrees of
freedom. -/
theorem cawley_extendedHamiltonian_gauges_away {x y pz x' y' pz' : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hpz : ∀ t, HasDerivAt pz (pz' t) t) :
    let γ : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) := fun t ↦ (((x t, 0), (0, pz t)), (y t, 0))
    (∀ t, HasDerivAt γ
      (cawleySymp.hamiltonianVectorField
        (cawleyExtendedHamiltonian (y' t) (x' t - pz t) (-pz' t)) (γ t)) t) ∧
      (∀ t, (γ t).1.1.2 = 0 ∧ (γ t).1.2.1 = 0 ∧ (γ t).2.2 = 0) := by
  intro γ
  refine ⟨fun t ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  rw [hamiltonianVectorField_cawleyExtendedHamiltonian]
  have h1 : HasDerivAt (fun s ↦ (γ s).1.1.1) (pz t + (x' t - pz t)) t := by
    simpa [γ] using hx t
  have h4 : HasDerivAt (fun s ↦ (γ s).1.2.2) (y t * 0 - -pz' t) t := by
    simpa [γ] using hpz t
  exact ((h1.prodMk (hasDerivAt_const t (0 : ℝ))).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk h4)).prodMk
    ((hy t).prodMk (by simpa [γ] using hasDerivAt_const t (0 : ℝ)))

/-! ### Gauge Fixing, Dirac Bracket, and Global Uniqueness -/

/-- Second-class gauge-fixing constraints `(y - a(x, p_z), p_y)` for Cawley's system. -/
@[nolint defsWithUnderscore]
def cawleyGaugeConstraints (a : ℝ × ℝ → ℝ) :
    Fin 2 → (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ :=
  ![fun u ↦ u.2.1 - a (u.1.1.1, u.1.2.2), fun u ↦ u.2.2]

theorem cawleyGaugeConstraints_def (a : ℝ × ℝ → ℝ) :
    cawleyGaugeConstraints a = ![fun u ↦ u.2.1 - a (u.1.1.1, u.1.2.2), fun u ↦ u.2.2] := (rfl)

@[simp]
theorem cawleyGaugeConstraints_zero_apply (a : ℝ × ℝ → ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyGaugeConstraints a 0 u = u.2.1 - a (u.1.1.1, u.1.2.2) := (rfl)

@[simp]
theorem cawleyGaugeConstraints_one_apply (a : ℝ × ℝ → ℝ)
    (u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :
    cawleyGaugeConstraints a 1 u = u.2.2 := (rfl)

private theorem differentiableAt_cawleyGaugeFun {a : ℝ × ℝ → ℝ}
    {v : (ℝ × ℝ) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (v.1.1, v.2.2)) :
    DifferentiableAt ℝ (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ a (w.1.1, w.2.2)) v :=
  ha.comp v ((differentiableAt_fst.comp v differentiableAt_fst).prodMk
    (differentiableAt_snd.comp v differentiableAt_snd))

/-- The gauge-fixing constraint matrix has determinant `1` wherever `a` is differentiable at
`(x, p_z)`. -/
theorem det_constraintMatrix_cawleyGaugeConstraints {a : ℝ × ℝ → ℝ}
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (u.1.1.1, u.1.2.2)) :
    (cawleySymp.constraintMatrix (cawleyGaugeConstraints a) u).det = 1 := by
  have hp01 : cawleySymp.poissonBracket (cawleyGaugeConstraints a 0)
      (cawleyGaugeConstraints a 1) u = 1 := by
    have h0 : DifferentiableAt ℝ (cawleyGaugeConstraints a 0) u := by
      rw [show cawleyGaugeConstraints a 0 = fun w ↦ w.2.1 - a (w.1.1.1, w.1.2.2) from
        funext (cawleyGaugeConstraints_zero_apply a)]
      exact (differentiableAt_fst.comp u differentiableAt_snd).sub
        ((differentiableAt_cawleyGaugeFun ha).comp u differentiableAt_fst)
    have h1 : DifferentiableAt ℝ (cawleyGaugeConstraints a 1) u := by
      rw [show cawleyGaugeConstraints a 1 = fun w ↦ w.2.2 from
        funext (cawleyGaugeConstraints_one_apply a)]
      fun_prop
    rw [cawleySymp_def, cawleyBaseSymp.poissonBracket_prod (stdSymplecticForm (V := ℝ)) h0 h1]
    have hslice0 : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ w.1 - a (u.1.1.1, u.1.2.2)) u.2 = (0, -1) :=
      stdSymplecticForm_hamiltonianVectorField
        ((hasFDerivAt_fst.sub_const (a (u.1.1.1, u.1.2.2))).congr_fderiv (by ext <;> simp))
    have hslice1 : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ w.2) u.2 = (1, 0) := by
      rw [stdSymplecticForm_hamiltonianVectorField (a := 0) (b := 1)
        (hasFDerivAt_snd.congr_fderiv (by ext <;> simp)), neg_zero]
    simp [SymplecticForm.poissonBracket_def, hslice0, hslice1]
  rw [Matrix.det_fin_two]; simp [hp01, ← cawleySymp.neg_poissonBracket]

/-- The gauge-fixing constraints `(y - a(x, p_z), p_y)` are second-class wherever `a` is
differentiable at `(x, p_z)`. -/
theorem isUnit_det_constraintMatrix_cawleyGaugeConstraints {a : ℝ × ℝ → ℝ}
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (u.1.1.1, u.1.2.2)) :
    IsUnit (cawleySymp.constraintMatrix (cawleyGaugeConstraints a) u).det := by
  rw [det_constraintMatrix_cawleyGaugeConstraints ha]; exact isUnit_one

/-- Maskawa–Nakajima Dirac-bracket reduction for Cawley's gauge constraints: on observables
depending only on `(x, p_x, z, p_z)`, the Dirac bracket equals `cawleyBaseSymp.poissonBracket`. -/
theorem diracBracket_cawleyGaugeConstraints_eq (a : ℝ × ℝ → ℝ)
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (u.1.1.1, u.1.2.2))
    {f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : DifferentiableAt ℝ f u.1)
    (hg : DifferentiableAt ℝ g u.1) :
    cawleySymp.diracBracket (cawleyGaugeConstraints a) (f ∘ Prod.fst) (g ∘ Prod.fst) u =
      cawleyBaseSymp.poissonBracket f g u.1 := by
  rw [cawleySymp_def, cawleyGaugeConstraints_def]
  exact cawleyBaseSymp.diracBracket_prod_real_graph_gauge_eq (fun w ↦ a (w.1.1, w.2.2))
    (differentiableAt_cawleyGaugeFun ha) u.2.1 u.2.2 hf hg

private theorem stdSymplecticForm_real_poissonBracket_eq {F G : ℝ × ℝ → ℝ} {qp : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F qp) (hG : DifferentiableAt ℝ G qp) :
    (stdSymplecticForm (V := ℝ)).poissonBracket F G qp =
      deriv (fun q ↦ F (q, qp.2)) qp.1 * deriv (fun p ↦ G (qp.1, p)) qp.2 -
        deriv (fun p ↦ F (qp.1, p)) qp.2 * deriv (fun q ↦ G (q, qp.2)) qp.1 := by
  have h1 : ∀ {H : ℝ × ℝ → ℝ}, DifferentiableAt ℝ H qp →
      HasFDerivAt H ((innerSL ℝ (deriv (fun q ↦ H (q, qp.2)) qp.1)).coprod
        (innerSL ℝ (deriv (fun p ↦ H (qp.1, p)) qp.2))) qp := by
    intro H hH
    have hq : HasDerivAt (fun q ↦ H (q, qp.2)) (fderiv ℝ H qp (1, 0)) qp.1 :=
      hH.hasFDerivAt.comp_hasDerivAt qp.1 ((hasDerivAt_id qp.1).prodMk (hasDerivAt_const qp.1 qp.2))
    have hp : HasDerivAt (fun p ↦ H (qp.1, p)) (fderiv ℝ H qp (0, 1)) qp.2 :=
      hH.hasFDerivAt.comp_hasDerivAt qp.2 ((hasDerivAt_const qp.2 qp.1).prodMk (hasDerivAt_id qp.2))
    refine hH.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    have hvec : (dq, dp) = dq • ((1 : ℝ), (0 : ℝ)) + dp • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hvec, map_add, map_smul, map_smul]
    simp [hq.deriv, hp.deriv]
  rw [stdSymplecticForm_poissonBracket (h1 hF) (h1 hG)]; simp; ring

/-- Coordinate expansion of `cawleyBaseSymp.poissonBracket` on differentiable observables of
`(x, p_x, z, p_z)`. -/
theorem cawleyBaseSymp_poissonBracket_eq_coords {f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {v : (ℝ × ℝ) × (ℝ × ℝ)} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    cawleyBaseSymp.poissonBracket f g v =
      (deriv (fun q ↦ f ((q, v.1.2), v.2)) v.1.1 *
          deriv (fun p ↦ g ((v.1.1, p), v.2)) v.1.2 -
        deriv (fun p ↦ f ((v.1.1, p), v.2)) v.1.2 *
          deriv (fun q ↦ g ((q, v.1.2), v.2)) v.1.1) +
      (deriv (fun q ↦ f (v.1, (q, v.2.2))) v.2.1 *
          deriv (fun p ↦ g (v.1, (v.2.1, p))) v.2.2 -
        deriv (fun p ↦ f (v.1, (v.2.1, p))) v.2.2 *
          deriv (fun q ↦ g (v.1, (q, v.2.2))) v.2.1) := by
  have hf1 : DifferentiableAt ℝ (fun w ↦ f (w, v.2)) v.1 := hf.comp v.1 (by fun_prop)
  have hg1 : DifferentiableAt ℝ (fun w ↦ g (w, v.2)) v.1 := hg.comp v.1 (by fun_prop)
  have hf2 : DifferentiableAt ℝ (fun w ↦ f (v.1, w)) v.2 := hf.comp v.2 (by fun_prop)
  have hg2 : DifferentiableAt ℝ (fun w ↦ g (v.1, w)) v.2 := hg.comp v.2 (by fun_prop)
  rw [cawleyBaseSymp_def, SymplecticForm.poissonBracket_prod _ _ hf hg,
    stdSymplecticForm_real_poissonBracket_eq hf1 hg1,
    stdSymplecticForm_real_poissonBracket_eq hf2 hg2]

/-- Maskawa–Nakajima Dirac vector field reduction for Cawley's gauge constraints. -/
theorem diracVectorField_cawleyGaugeConstraints_eq (a : ℝ × ℝ → ℝ)
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (u.1.1.1, u.1.2.2))
    {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hH : DifferentiableAt ℝ H u.1) :
    cawleySymp.diracVectorField (cawleyGaugeConstraints a) (H ∘ Prod.fst) u =
      (cawleyBaseSymp.hamiltonianVectorField H u.1,
        (fderiv ℝ (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ a (w.1.1, w.2.2)) u.1
          (cawleyBaseSymp.hamiltonianVectorField H u.1), 0)) := by
  rw [cawleySymp_def, cawleyGaugeConstraints_def]
  exact cawleyBaseSymp.diracVectorField_prod_real_graph_gauge_eq (fun w ↦ a (w.1.1, w.2.2))
    (differentiableAt_cawleyGaugeFun ha) u.2.1 u.2.2 hH

/-- Gauge-fixed Hamiltonian `H_f(x, p_x, z, p_z) = p_x * p_z - (1/2) * a(x, p_z) * z^2`. -/
@[nolint defsWithUnderscore]
def cawleyGaugeFixedHamiltonian (a : ℝ × ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  v.1.2 * v.2.2 - 2⁻¹ * a (v.1.1, v.2.2) * v.2.1 ^ 2

theorem cawleyGaugeFixedHamiltonian_def (a : ℝ × ℝ → ℝ) :
    cawleyGaugeFixedHamiltonian a =
      fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.1.2 * v.2.2 - 2⁻¹ * a (v.1.1, v.2.2) * v.2.1 ^ 2 := (rfl)

@[simp]
theorem cawleyGaugeFixedHamiltonian_apply (a : ℝ × ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    cawleyGaugeFixedHamiltonian a v = v.1.2 * v.2.2 - 2⁻¹ * a (v.1.1, v.2.2) * v.2.1 ^ 2 := (rfl)

/-- On the gauge surface `y = a(x, p_z)`, the canonical Hamiltonian equals `H_f`. -/
theorem cawleyCanonicalHamiltonian_eq_gaugeFixed (a : ℝ × ℝ → ℝ)
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (hy : u.2.1 = a (u.1.1.1, u.1.2.2)) :
    cawleyCanonicalHamiltonian u = cawleyGaugeFixedHamiltonian a u.1 := by simp [hy]

private theorem deriv_fst_eq_fderiv_e1 {a : ℝ × ℝ → ℝ} {x p : ℝ}
    (ha : DifferentiableAt ℝ a (x, p)) :
    deriv (fun s ↦ a (s, p)) x = fderiv ℝ a (x, p) (1, 0) :=
  (ha.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x p))).deriv

private theorem deriv_snd_eq_fderiv_e2 {a : ℝ × ℝ → ℝ} {x p : ℝ}
    (ha : DifferentiableAt ℝ a (x, p)) :
    deriv (fun s ↦ a (x, s)) p = fderiv ℝ a (x, p) (0, 1) :=
  (ha.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_const p x).prodMk (hasDerivAt_id p))).deriv

/-- Exact Hamiltonian vector field of `cawleyGaugeFixedHamiltonian a`. -/
theorem hamiltonianVectorField_cawleyGaugeFixedHamiltonian {a : ℝ × ℝ → ℝ}
    {v : (ℝ × ℝ) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (v.1.1, v.2.2)) :
    cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) v =
      ((v.2.2, 2⁻¹ * deriv (fun s ↦ a (s, v.2.2)) v.1.1 * v.2.1 ^ 2),
        (v.1.2 - 2⁻¹ * deriv (fun s ↦ a (v.1.1, s)) v.2.2 * v.2.1 ^ 2,
          a (v.1.1, v.2.2) * v.2.1)) := by
  have hF := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := v)
  have hS := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := v)
  have hpz := hasFDerivAt_snd.comp v hS
  have hH : HasFDerivAt (cawleyGaugeFixedHamiltonian a) _ v :=
    (((hasFDerivAt_snd.comp v hF).fun_mul hpz).sub
      (((ha.hasFDerivAt.comp v ((hasFDerivAt_fst.comp v hF).prodMk hpz)).const_mul
        (2⁻¹ : ℝ)).fun_mul ((hasFDerivAt_fst.comp v hS).pow 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by rw [cawleyGaugeFixedHamiltonian_apply]; rfl)
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  rintro ⟨⟨dx, dpx⟩, ⟨dz, dpz⟩⟩
  have hvec : (dx, dpz) = dx • ((1 : ℝ), (0 : ℝ)) + dpz • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  simp only [cawleyBaseSymp_apply, sub_apply, add_apply, smul_apply, coe_comp,
    Function.comp_apply, coe_fst', coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul]
  rw [hvec, map_add, map_smul, map_smul, ← deriv_fst_eq_fderiv_e1 ha, ← deriv_snd_eq_fderiv_e2 ha]
  simp only [smul_eq_mul]; ring

/-- Component form of Hamilton's equations for `cawleyGaugeFixedHamiltonian a`. -/
theorem hasDerivAt_cawleyGaugeFixedTraj_iff {a : ℝ × ℝ → ℝ} (ha : ∀ p, DifferentiableAt ℝ a p)
    (γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) :
    (∀ t, HasDerivAt γ
        (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) (γ t)) t) ↔
      ∀ t, HasDerivAt (fun s ↦ (γ s).1.1) ((γ t).2.2) t ∧
        HasDerivAt (fun s ↦ (γ s).1.2)
          (2⁻¹ * deriv (fun s ↦ a (s, (γ t).2.2)) (γ t).1.1 * (γ t).2.1 ^ 2) t ∧
        HasDerivAt (fun s ↦ (γ s).2.1)
          ((γ t).1.2 - 2⁻¹ * deriv (fun s ↦ a ((γ t).1.1, s)) (γ t).2.2 * (γ t).2.1 ^ 2) t ∧
        HasDerivAt (fun s ↦ (γ s).2.2) (a ((γ t).1.1, (γ t).2.2) * (γ t).2.1) t := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have ht := h t; rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian (ha _)] at ht
    exact ⟨ht.fst.fst, ht.fst.snd, ht.snd.fst, ht.snd.snd⟩
  · have ht := h t; rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian (ha _)]
    exact (ht.1.prodMk ht.2.1).prodMk (ht.2.2.1.prodMk ht.2.2.2)

/-- Equation-of-motion discrepancy disproof: for `a(x, p_z) = p_z` at
`(x = 0, p_x = 0, z = 1, p_z = 0)`, the true `p_z`-component of `X_{H_f}` is `a * z = 0`, whereas
the literal expression `a * z - (1/2) (∂_{p_z} a) z^2` evaluates to `-1/2`. -/
theorem cawley_gaugeFixed_literal_pz_deriv_false :
    let a : ℝ × ℝ → ℝ := Prod.snd
    let v : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0))
    (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) v).2.2 ≠
      a (v.1.1, v.2.2) * v.2.1 - 2⁻¹ * deriv (fun s ↦ a (v.1.1, s)) v.2.2 * v.2.1 ^ 2 := by
  intro a v; rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian differentiableAt_snd]
  have hd : deriv (fun s : ℝ ↦ a (v.1.1, s)) v.2.2 = 1 := by
    change deriv (fun s : ℝ ↦ s) 0 = 1; simp
  simp [a, v, hd]

/-- Global uniqueness of `z = 0` and `p_x = 0` for any `C¹` gauge function `a`: any trajectory of
`cawleyGaugeFixedHamiltonian a` starting at `z(0) = 0, p_x(0) = 0` satisfies `z(t) = 0` and
`p_x(t) = 0` for all `t : ℝ`, by Grönwall's inequality on `[-R, R]`. -/
theorem cawleyGaugeFixed_z_px_eq_zero_of_contDiff {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ
      (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) (γ t)) t)
    (hz0 : (γ 0).2.1 = 0) (hpx0 : (γ 0).1.2 = 0) (t : ℝ) :
    (γ t).2.1 = 0 ∧ (γ t).1.2 = 0 := by
  have had : ∀ p, DifferentiableAt ℝ a p := fun p ↦ (ha.differentiable one_ne_zero) p
  have hcontγ : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt
  have hcont_fd : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  let R : ℝ := |t| + 1
  let φ : ℝ → ℝ × ℝ × ℝ := fun s ↦
    (fderiv ℝ a ((γ s).1.1, (γ s).2.2) (1, 0), fderiv ℝ a ((γ s).1.1, (γ s).2.2) (0, 1),
      (γ s).2.1)
  have hcontφ : Continuous φ :=
    ((hcont_fd.comp (by fun_prop)).clm_apply continuous_const).prodMk
      (((hcont_fd.comp (by fun_prop)).clm_apply continuous_const).prodMk (by fun_prop))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn hcontφ.continuousOn
  let M : ℝ := max M₀ 0
  let u : ℝ → ℝ × ℝ := fun s ↦ ((γ s).2.1, (γ s).1.2)
  let u' : ℝ → ℝ × ℝ := fun s ↦
    ((γ s).1.2 - 2⁻¹ * deriv (fun r ↦ a ((γ s).1.1, r)) (γ s).2.2 * (γ s).2.1 ^ 2,
     2⁻¹ * deriv (fun r ↦ a (r, (γ s).2.2)) (γ s).1.1 * (γ s).2.1 ^ 2)
  have hu : ∀ s ∈ Icc (-R) R, HasDerivWithinAt u (u' s) (Icc (-R) R) s := fun s _ ↦ by
    have hs := hγ s; rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian (had _)] at hs
    have hu1 : HasDerivAt u (u' s) s := hs.snd.fst.prodMk hs.fst.snd
    exact hu1.hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (-R) R, ‖u' s‖ ≤ (1 + 2⁻¹ * M ^ 2) * ‖u s‖ := fun s hs ↦ by
    have hφs : ‖φ s‖ ≤ M := (hM₀ s hs).trans (le_max_left M₀ 0)
    have hd1 : |deriv (fun r ↦ a (r, (γ s).2.2)) (γ s).1.1| ≤ M := by
      rw [deriv_fst_eq_fderiv_e1 (had _)]; exact (norm_fst_le (φ s)).trans hφs
    have hd2 : |deriv (fun r ↦ a ((γ s).1.1, r)) (γ s).2.2| ≤ M := by
      rw [deriv_snd_eq_fderiv_e2 (had _)]
      exact (norm_fst_le (φ s).2).trans ((norm_snd_le (φ s)).trans hφs)
    have h3 : |(γ s).2.1| ≤ M := (norm_snd_le (φ s).2).trans ((norm_snd_le (φ s)).trans hφs)
    have huz : |(γ s).2.1| ≤ ‖u s‖ := norm_fst_le (u s)
    have hupx : |(γ s).1.2| ≤ ‖u s‖ := norm_snd_le (u s)
    have hq : ∀ c : ℝ, |c| ≤ M → |2⁻¹ * c * (γ s).2.1 ^ 2| ≤ 2⁻¹ * M ^ 2 * ‖u s‖ := by
      intro c hc
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), sq, abs_mul]
      calc 2⁻¹ * |c| * (|(γ s).2.1| * |(γ s).2.1|) ≤ 2⁻¹ * M * (M * ‖u s‖) := by gcongr
        _ = 2⁻¹ * M ^ 2 * ‖u s‖ := by ring
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ((abs_sub _ _).trans ?_) ((hq _ hd1).trans (by nlinarith [norm_nonneg (u s)]))
    linarith [hupx, hq _ hd2]
  have heq := eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hu hbound
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (Prod.ext hz0 hpx0)
    t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact Prod.ext_iff.1 heq

/-- Along any gauge-fixed trajectory with smooth `a` and `z(0) = 0, p_x(0) = 0`, all time
derivatives of `z` and `p_x` at `t = 0` vanish. -/
theorem cawleyGaugeFixed_iteratedDeriv_eq_zero {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ
      (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) (γ t)) t)
    (hz0 : (γ 0).2.1 = 0) (hpx0 : (γ 0).1.2 = 0) (n : ℕ) :
    iteratedDeriv n (fun t ↦ (γ t).2.1) 0 = 0 ∧
      iteratedDeriv n (fun t ↦ (γ t).1.2) 0 = 0 := by
  have hall := fun t ↦ cawleyGaugeFixed_z_px_eq_zero_of_contDiff (ha.of_le (by simp)) hγ hz0 hpx0 t
  simp [funext fun t ↦ (hall t).1, funext fun t ↦ (hall t).2]

/-- Complete explicit solution of the gauge-fixed Cawley system for any `C¹` gauge function `a`
and initial conditions `z(0) = 0, p_x(0) = 0`. -/
theorem cawleyGaugeFixed_solution {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ
      (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) (γ t)) t)
    (hz0 : (γ 0).2.1 = 0) (hpx0 : (γ 0).1.2 = 0) (t : ℝ) :
    (γ t).1.1 = t * (γ 0).2.2 + (γ 0).1.1 ∧
      (γ t).1.2 = 0 ∧ (γ t).2.1 = 0 ∧ (γ t).2.2 = (γ 0).2.2 := by
  have had : ∀ p, DifferentiableAt ℝ a p := fun p ↦ (ha.differentiable one_ne_zero) p
  have hall := fun s ↦ cawleyGaugeFixed_z_px_eq_zero_of_contDiff ha hγ hz0 hpx0 s
  have hpz : ∀ s, HasDerivAt (fun r ↦ (γ r).2.2) 0 s := fun s ↦ by
    have hs := hγ s; rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian (had _)] at hs
    have hs' : HasDerivAt (fun r ↦ (γ r).2.2) (a ((γ s).1.1, (γ s).2.2) * (γ s).2.1) s :=
      hs.snd.snd
    exact hs'.congr_deriv (by simp [(hall s).1])
  have hx : ∀ s, HasDerivAt (fun r ↦ (γ r).1.1) ((γ s).2.2) s := fun s ↦ by
    have hs := hγ s; rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian (had _)] at hs
    exact hs.fst.fst
  have hxz := cawley_eom_z_px_formula hx hpz t
  exact ⟨by linarith [hxz.2], (hall t).2, (hall t).1, hxz.1⟩

/-- Lifting the gauge-fixed solution `(x(t), 0, 0, p₀z)` onto `y = a(x, p_z), p_y = 0` yields a
trajectory of the original total Hamiltonian system and an integral curve of `X_{H_f}^D`. -/
theorem cawley_gaugeFixed_lift_isTotalHamiltonianTraj {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (x₀ p₀z : ℝ) :
    let x : ℝ → ℝ := fun t ↦ t * p₀z + x₀
    let γ_base : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t ↦ ((x t, 0), (0, p₀z))
    let γ_lift : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) :=
      fun t ↦ (γ_base t, (a (x t, p₀z), 0))
    let μ : ℝ → Fin 1 → ℝ := fun t _ ↦ p₀z * deriv (fun s ↦ a (s, p₀z)) (x t)
    IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian cawleyPrimaryConstraint μ γ_lift ∧
      (∀ t i, cawleyGaugeConstraints a i (γ_lift t) = 0) ∧
      (∀ t, HasDerivAt γ_base
        (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) (γ_base t)) t) ∧
      (∀ t, HasDerivAt γ_lift
        (cawleySymp.diracVectorField (cawleyGaugeConstraints a)
          (cawleyGaugeFixedHamiltonian a ∘ Prod.fst) (γ_lift t)) t) := by
  intro x γ_base γ_lift μ
  have had : ∀ p, DifferentiableAt ℝ a p := fun p ↦ (ha.differentiable one_ne_zero) p
  have hx : ∀ t, HasDerivAt x p₀z t := fun t ↦
    (((hasDerivAt_id' t).mul_const p₀z).add_const x₀).congr_deriv (one_mul p₀z)
  have hy : ∀ t, HasDerivAt (fun s ↦ a (x s, p₀z)) (μ t 0) t := fun t ↦ by
    have hcomp := (had (x t, p₀z)).hasFDerivAt.comp_hasDerivAt t
      ((hx t).prodMk (hasDerivAt_const t p₀z))
    have hvec : (p₀z, (0 : ℝ)) = p₀z • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul, smul_eq_mul, ← deriv_fst_eq_fderiv_e1 (had (x t, p₀z))] at hcomp
    exact hcomp
  have hbase : ∀ t, HasDerivAt γ_base
      (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a) (γ_base t)) t :=
    fun t ↦ by
      rw [hamiltonianVectorField_cawleyGaugeFixedHamiltonian (had _)]
      simp only [γ_base, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      exact ((hx t).prodMk (hasDerivAt_const t 0)).prodMk
        ((hasDerivAt_const t 0).prodMk (hasDerivAt_const t p₀z))
  have htot : IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian
      cawleyPrimaryConstraint μ γ_lift := by
    rw [isTotalHamiltonianTraj_cawley_iff]
    refine fun t ↦ ⟨hx t, hasDerivAt_const t 0, hasDerivAt_const t 0, ?_, hy t, ?_, rfl⟩
    · simpa [γ_lift, γ_base] using hasDerivAt_const t p₀z
    · simpa [γ_lift, γ_base] using hasDerivAt_const t (0 : ℝ)
  have hgauge : ∀ t i, cawleyGaugeConstraints a i (γ_lift t) = 0 := fun t i ↦ by
    fin_cases i <;> simp [γ_lift, γ_base]
  have hdirac : ∀ t, HasDerivAt γ_lift
      (cawleySymp.diracVectorField (cawleyGaugeConstraints a)
        (cawleyGaugeFixedHamiltonian a ∘ Prod.fst) (γ_lift t)) t := fun t ↦ by
    have hH : DifferentiableAt ℝ (cawleyGaugeFixedHamiltonian a) (γ_base t) := by
      rw [cawleyGaugeFixedHamiltonian_def]
      exact ((differentiableAt_snd.comp _ differentiableAt_fst).mul
        (differentiableAt_snd.comp _ differentiableAt_snd)).sub
        (((differentiableAt_cawleyGaugeFun (had _)).const_mul _).mul
          ((differentiableAt_fst.comp _ differentiableAt_snd).pow 2))
    rw [diracVectorField_cawleyGaugeConstraints_eq a (had _) hH]
    exact (hbase t).prodMk (((differentiableAt_cawleyGaugeFun (had _)).hasFDerivAt.comp_hasDerivAt t
      (hbase t)).prodMk (hasDerivAt_const t 0))
  exact ⟨htot, hgauge, hbase, hdirac⟩

/-- Joint non-vacuity witness for Cawley's counterexample with `a(x, p_z) = x + 2 * p_z`,
trajectory `x(t) = 3 * t + 1`, first-class triple `(p_x, p_y, z)`, and gauge determinant `1`. -/
theorem nonvacuous_cawleyCounterexample_witness :
    ∃ (a : ℝ × ℝ → ℝ) (γ_lift : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (μ : ℝ → Fin 1 → ℝ),
      ContDiff ℝ ∞ a ∧
      IsTotalHamiltonianTraj cawleySymp cawleyCanonicalHamiltonian
        cawleyPrimaryConstraint μ γ_lift ∧
      IsFirstClassOn cawleySymp
        (![fun u ↦ u.1.1.2, fun u ↦ u.2.2, fun u ↦ u.1.2.1] :
          Fin 3 → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ) Set.univ ∧
      (∀ t, (cawleySymp.constraintMatrix (cawleyGaugeConstraints a) (γ_lift t)).det = 1) ∧
      (∀ t i, cawleyGaugeConstraints a i (γ_lift t) = 0) ∧
      (γ_lift 0).1.1.1 ≠ (γ_lift 1).1.1.1 := by
  let a : ℝ × ℝ → ℝ := fun xp ↦ xp.1 + 2 * xp.2
  have ha : ContDiff ℝ ∞ a := contDiff_fst.add (contDiff_const.mul contDiff_snd)
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hsol := cawley_gaugeFixed_lift_isTotalHamiltonianTraj ha1 (1 : ℝ) (3 : ℝ)
  refine ⟨a, _, _, ha, hsol.1, isFirstClassOn_cawley_constraints, ?_, hsol.2.1, ?_⟩
  · intro t; exact det_constraintMatrix_cawleyGaugeConstraints ((ha1.differentiable one_ne_zero) _)
  · norm_num

end

end Papers.arxiv_2306_03080
