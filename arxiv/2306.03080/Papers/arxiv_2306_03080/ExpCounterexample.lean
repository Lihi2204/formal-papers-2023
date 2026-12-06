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
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Counterexample to Dirac's Conjecture

Formalizes Section 3 of Mauricio Valenzuela, *Quantization of counterexamples to Dirac's
conjecture* (`arXiv:2306.03080v1`): the Lagrangian `L = (1/2) e^y \dot x^2`, Euler–Lagrange
reduction, Legendre map, total Hamiltonian equations, ineffective secondary constraint `c_{(1)}`,
Castellani chain reduction, Dirac extended Hamiltonian gauge-away contrast `H_E = H_T + \mu_x p_x`,
Maskawa–Nakajima gauge fixing `y - a(x) = 0`, and global gauge-fixed solution under standard Lean
axioms.

## Source correspondence & discrepancy notes (`main.tex`, lines 206–296)

* Eqs. (11)–(13) (`main.tex:210–222`): `expLagrangian`, `expEulerLagrange_iff`,
  `expCotangentEquiv_linearLegendreMap`, `canonicalEnergy_eq_expCanonicalHamiltonian`.
* Eqs. (15)–(17) (`main.tex:230–240`): `isTotalHamiltonianTraj_exp_iff`,
  `diracSecondaryConstraint_exp_one`, `exp_totalTraj_reduced`, `isIneffectiveOn_expSecondary`,
  `exp_castellani_reduces`, `isTotalHamiltonianTraj_exp_gaugeShift`.
* Extended Hamiltonian contrast (`main.tex`, lines 129, 296): `expExtendedHamiltonian`,
  `expExtendedHamiltonian_def`, `expExtendedHamiltonian_apply`,
  `hamiltonianVectorField_expExtendedHamiltonian`, `exp_extendedHamiltonian_gauges_away_x`.
* Eqs. (19)–(23) (`main.tex:258–282`): `det_constraintMatrix_expGaugeConstraints`,
  `exp_gaugeFixed_multiplier_eq_zero`, `diracBracket_expGaugeConstraints_eq`,
  `hasDerivAt_expGaugeFixed_iff`, `exp_gaugeFixed_global_solution`.
* Source discrepancies (`README.md#formalization-notes`): `exp_secondary_sign_discrepancy`
  (`main.tex:235`) and `exp_gaugeFixed_literal_eom_false` (`main.tex:285`).
-/

public section

namespace Papers.arxiv_2306_03080

noncomputable section

open ContinuousLinearMap Set TauCeti
open scoped InnerProductSpace

private lemma eq_zero_of_exp_mul_sq {c y p : ℝ} (hc : 0 < c)
    (h : c * Real.exp y * p ^ 2 = 0) : p = 0 :=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (mul_pos hc (Real.exp_pos y)).ne')

private lemma strongDual_pair_decomp (p : StrongDual ℝ (ℝ × ℝ)) (q : ℝ × ℝ) :
    p q = q.1 * p (1, 0) + q.2 * p (0, 1) := by
  have hmk : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
  calc
    p q = p (q.1 • (1, 0) + q.2 • (0, 1)) := by rw [← hmk]
    _ = q.1 * p (1, 0) + q.2 * p (0, 1) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma std_vf_snd (w : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField Prod.snd w = (1, 0) := by
  rw [stdSymplecticForm_hamiltonianVectorField (a := 0) (b := 1) (hasFDerivAt_snd.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [innerSL_apply_apply])), neg_zero]

/-! ### Phase Space, Lagrangian, and Legendre Transform -/

section PhaseSpaceAndLagrangian

/-- Canonical symplectic form on `(ℝ × ℝ) × (ℝ × ℝ)` in coordinates `((x, p_x), (y, p_y))`. -/
@[nolint defsWithUnderscore]
def expSymp : SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))

theorem expSymp_def :
    expSymp = (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ)) := (rfl)

@[simp]
theorem expSymp_apply (u w : (ℝ × ℝ) × (ℝ × ℝ)) :
    expSymp u w = (u.1.1 * w.1.2 - u.1.2 * w.1.1) + (u.2.1 * w.2.2 - u.2.2 * w.2.1) := by
  simp [expSymp_def, SymplecticForm.prod_apply, stdSymplecticForm_apply]; ring

/-- Linear-cotangent identification `((x, y), p) ↦ ((x, p(1, 0)), (y, p(0, 1)))`. -/
@[nolint defsWithUnderscore]
def expCotangentEquiv : ((ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ((z.1.1, z.2 (1, 0)), (z.1.2, z.2 (0, 1)))
      invFun := fun w ↦ ((w.1.1, w.2.1), w.1.2 • fst ℝ ℝ ℝ + w.2.2 • snd ℝ ℝ ℝ)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun ⟨⟨x, y⟩, p⟩ ↦ Prod.ext rfl (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by
        simp [strongDual_pair_decomp p (u, v)]; ring)
      right_inv := fun ⟨⟨x, px⟩, ⟨y, py⟩⟩ ↦ by simp }

@[simp]
theorem expCotangentEquiv_apply (z : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    expCotangentEquiv z = ((z.1.1, z.2 (1, 0)), (z.1.2, z.2 (0, 1))) := (rfl)

@[simp]
theorem expCotangentEquiv_symm_apply (w : (ℝ × ℝ) × (ℝ × ℝ)) :
    expCotangentEquiv.symm w = ((w.1.1, w.2.1), w.1.2 • fst ℝ ℝ ℝ + w.2.2 • snd ℝ ℝ ℝ) := (rfl)

/-- `expCotangentEquiv` pulls `expSymp` back to `strongDualCotangentSymplecticForm`. -/
theorem expSymp_expCotangentEquiv (a b : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    expSymp (expCotangentEquiv a) (expCotangentEquiv b) =
      strongDualCotangentSymplecticForm a b := by
  simp only [expSymp_apply, expCotangentEquiv_apply, strongDualCotangentSymplecticForm_apply,
    strongDual_pair_decomp b.2 a.1, strongDual_pair_decomp a.2 b.1]; ring

theorem isSymplectomorphism_expCotangentEquiv :
    SymplecticForm.IsSymplectomorphism strongDualCotangentSymplecticForm expSymp
      expCotangentEquiv.toLinearEquiv :=
  (SymplecticForm.isSymplectomorphism_iff).2 expSymp_expCotangentEquiv

/-- The exponential counterexample Lagrangian `L((x, y), (vx, vy)) = (1/2) e^y vx^2`. -/
@[nolint defsWithUnderscore]
def expLagrangian (qv : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp qv.1.2 * qv.2.1 ^ 2

theorem expLagrangian_def :
    expLagrangian = fun qv ↦ (1 / 2 : ℝ) * Real.exp qv.1.2 * qv.2.1 ^ 2 := (rfl)

@[simp]
theorem expLagrangian_apply (qv : (ℝ × ℝ) × (ℝ × ℝ)) :
    expLagrangian qv = (1 / 2 : ℝ) * Real.exp qv.1.2 * qv.2.1 ^ 2 := (rfl)

/-- Velocity Fréchet derivative of `expLagrangian`: `∂_v L (q, v) = (e^{q.2} v.1) • fst`. -/
theorem hasFDerivAt_expLagrangian_vel (q v : ℝ × ℝ) :
    HasFDerivAt (fun u ↦ expLagrangian (q, u)) ((Real.exp q.2 * v.1) • fst ℝ ℝ ℝ) v := by
  have hsq : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1 ^ 2) ((2 * v.1) • fst ℝ ℝ ℝ) v := by
    simpa [pow_one] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := v)).pow 2
  refine ((hsq.const_mul ((1 / 2 : ℝ) * Real.exp q.2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp [expLagrangian_apply])).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring)

/-- Position Fréchet derivative of `expLagrangian`: `∂_q L (q, v) = ((1/2) e^{q.2} v.1^2) • snd`.
-/
theorem hasFDerivAt_expLagrangian_pos (q v : ℝ × ℝ) :
    HasFDerivAt (fun q' ↦ expLagrangian (q', v))
      (((1 / 2 : ℝ) * Real.exp q.2 * v.1 ^ 2) • snd ℝ ℝ ℝ) q := by
  have hexp := (Real.hasDerivAt_exp q.2).hasFDerivAt.comp q hasFDerivAt_snd
  refine ((hexp.const_mul ((1 / 2 : ℝ) * v.1 ^ 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' ↦ by simp [expLagrangian_apply]; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring)

/-- Time derivative of `e^{y(s)} x'(s)` equals `e^{y(t)} (y'(t) x'(t) + x''(t))`. -/
theorem expEulerLagrange_deriv_eq {x y : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 1 y)
    (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (y s) * deriv x s)
      (Real.exp (y t) * (deriv y t * deriv x t + deriv (deriv x) t)) t :=
  ((((hy.differentiable one_ne_zero) t).hasDerivAt.exp).mul
    (((hx.deriv' (n := 1)).differentiable one_ne_zero) t).hasDerivAt).congr_deriv (by ring)

/-- Canonical `fderiv` Euler–Lagrange equations for `expLagrangian` along `C²` `x` and `y` hold
iff `e^y (x')^2 = 0` and `e^y (y' x' + x'') = 0` hold everywhere. -/
theorem expEulerLagrange_canonical_iff {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (y : ℝ → ℝ) :
    (∀ t, HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ expLagrangian ((x s, y s), u)) (deriv x s, deriv y s))
        (fderiv ℝ (fun q ↦ expLagrangian (q, (deriv x t, deriv y t))) (x t, y t)) t) ↔
      (∀ t, Real.exp (y t) * deriv x t ^ 2 = 0 ∧
        Real.exp (y t) * (deriv y t * deriv x t + deriv (deriv x) t) = 0) := by
  have hx2 : Differentiable ℝ (deriv x) := (hx.iterate_deriv' 1 1).differentiable one_ne_zero
  have hv : ∀ s, fderiv ℝ (fun u ↦ expLagrangian ((x s, y s), u)) (deriv x s, deriv y s) =
      (Real.exp (y s) * deriv x s) • fst ℝ ℝ ℝ := fun s ↦
    (hasFDerivAt_expLagrangian_vel (x s, y s) (deriv x s, deriv y s)).fderiv
  have hq : ∀ t, fderiv ℝ (fun q ↦ expLagrangian (q, (deriv x t, deriv y t))) (x t, y t) =
      ((1 / 2 : ℝ) * Real.exp (y t) * deriv x t ^ 2) • snd ℝ ℝ ℝ := fun t ↦
    (hasFDerivAt_expLagrangian_pos (x t, y t) (deriv x t, deriv y t)).fderiv
  constructor
  · intro hEL t
    have hdx : ∀ s, deriv x s = 0 := fun s ↦ by
      have h01 := (hEL s).clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))
      have hfn : (fun r ↦ (fderiv ℝ (fun u ↦ expLagrangian ((x r, y r), u))
          (deriv x r, deriv y r)) ((0 : ℝ), (1 : ℝ))) = fun _ ↦ (0 : ℝ) := by
        funext r; rw [hv r]; simp
      rw [hfn, hq s] at h01
      simpa using (hasDerivAt_const s (0 : ℝ)).unique h01
    have hddx : deriv (deriv x) t = 0 :=
      ((hx2 t).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (hdx s).symm)).unique (hasDerivAt_const t (0 : ℝ))
    simp [hdx t, hddx]
  · intro h t
    have hdx : ∀ s, deriv x s = 0 := fun s ↦ by simpa using (h s).1
    have hfn : (fun s ↦ fderiv ℝ (fun u ↦ expLagrangian ((x s, y s), u))
        (deriv x s, deriv y s)) = fun _ ↦ (0 : ℝ × ℝ →L[ℝ] ℝ) := by
      funext s; rw [hv s, hdx s, mul_zero, zero_smul]
    rw [hfn, hq t, hdx t]; simp [hasDerivAt_const]

/-- Euler–Lagrange reduction (Eq. (12)): for `C²` `x` and arbitrary `y`, the Euler–Lagrange
equations hold everywhere iff `x` is constant (`x t = x 0`). -/
theorem expEulerLagrange_iff {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (y : ℝ → ℝ) :
    (∀ t, Real.exp (y t) * deriv x t ^ 2 = 0 ∧
      Real.exp (y t) * (deriv y t * deriv x t + deriv (deriv x) t) = 0) ↔
      ∀ t, x t = x 0 := by
  have hx1 : Differentiable ℝ x := (hx.of_le one_le_two).differentiable one_ne_zero
  refine ⟨fun h t ↦ is_const_of_deriv_eq_zero hx1 (fun s ↦ by simpa using (h s).1) t 0,
    fun hxc t ↦ ?_⟩
  have hdx : deriv x = fun _ ↦ (0 : ℝ) := by funext s; rw [funext hxc]; simp
  simp [show deriv x t = 0 by rw [hdx], show deriv (deriv x) t = 0 by rw [hdx]; simp]

/-- Equivalent derivative form of `expEulerLagrange_iff`: `∀ t, x' t = 0 ∧ x'' t = 0`. -/
theorem expEulerLagrange_deriv_iff {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (y : ℝ → ℝ) :
    (∀ t, Real.exp (y t) * deriv x t ^ 2 = 0 ∧
      Real.exp (y t) * (deriv y t * deriv x t + deriv (deriv x) t) = 0) ↔
      ∀ t, deriv x t = 0 ∧ deriv (deriv x) t = 0 := by
  rw [expEulerLagrange_iff hx y]
  have hx1 : Differentiable ℝ x := (hx.of_le one_le_two).differentiable one_ne_zero
  refine ⟨fun hxc t ↦ ?_, fun h t ↦ is_const_of_deriv_eq_zero hx1 (fun s ↦ (h s).1) t 0⟩
  have hdx : deriv x = fun _ ↦ (0 : ℝ) := by funext s; rw [funext hxc]; simp
  exact ⟨by rw [hdx], by rw [hdx]; simp⟩

/-- Primary constraint `c₀(x, p_x, y, p_y) = p_y`. -/
@[nolint defsWithUnderscore]
def expPrimaryConstraint : Fin 1 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun _ z ↦ z.2.2

theorem expPrimaryConstraint_def :
    expPrimaryConstraint = fun (_ : Fin 1) (z : (ℝ × ℝ) × (ℝ × ℝ)) ↦ z.2.2 := (rfl)

@[simp]
theorem expPrimaryConstraint_apply (i : Fin 1) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expPrimaryConstraint i z = z.2.2 := (rfl)

/-- Canonical Hamiltonian `H_C((x, p_x), (y, p_y)) = (1/2) e^{-y} p_x^2`. -/
@[nolint defsWithUnderscore]
def expCanonicalHamiltonian (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2

theorem expCanonicalHamiltonian_def :
    expCanonicalHamiltonian = fun z ↦ (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 := (rfl)

@[simp]
theorem expCanonicalHamiltonian_apply (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expCanonicalHamiltonian z = (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 := (rfl)

/-- Velocity recovery map `w((x, y), p) = (e^{-y} p(1, 0), 0)`. -/
@[nolint defsWithUnderscore]
def expVelocityMap (zp : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) : ℝ × ℝ :=
  (Real.exp (-zp.1.2) * zp.2 (1, 0), 0)

theorem expVelocityMap_def :
    expVelocityMap = fun zp ↦ (Real.exp (-zp.1.2) * zp.2 (1, 0), 0) := (rfl)

@[simp]
theorem expVelocityMap_apply (zp : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    expVelocityMap zp = (Real.exp (-zp.1.2) * zp.2 (1, 0), 0) := (rfl)

/-- Coordinate formula for the Legendre map of `expLagrangian` under `expCotangentEquiv`. -/
theorem expCotangentEquiv_linearLegendreMap (q v : ℝ × ℝ) :
    expCotangentEquiv (linearLegendreMap expLagrangian (q, v)) =
      ((q.1, Real.exp q.2 * v.1), (q.2, 0)) := by
  rw [expCotangentEquiv_apply, linearLegendreMap_fst, linearLegendreMap_snd,
    (hasFDerivAt_expLagrangian_vel q v).fderiv]; simp

/-- The Legendre map of `expLagrangian` lands on the primary constraint surface `p_y = 0`. -/
theorem mem_primaryConstraintSurface_expCotangentEquiv_linearLegendreMap (q v : ℝ × ℝ) :
    expCotangentEquiv (linearLegendreMap expLagrangian (q, v)) ∈
      primaryConstraintSurface expPrimaryConstraint := by
  rw [mem_primaryConstraintSurface_iff, expCotangentEquiv_linearLegendreMap]; intro _; simp

/-- Canonical energy of `expLagrangian` equals `(1/2) e^y vx^2`. -/
theorem canonicalEnergy_expLagrangian (q v : ℝ × ℝ) :
    canonicalEnergy expLagrangian q v = (1 / 2 : ℝ) * Real.exp q.2 * v.1 ^ 2 := by
  rw [canonicalEnergy_apply, (hasFDerivAt_expLagrangian_vel q v).fderiv]
  simp [expLagrangian_apply]; ring

/-- `legendreHamiltonian expLagrangian expVelocityMap` agrees with
`expCanonicalHamiltonian ∘ expCotangentEquiv`. -/
theorem legendreHamiltonian_expLagrangian_eq (zp : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ)) :
    legendreHamiltonian expLagrangian expVelocityMap zp =
      expCanonicalHamiltonian (expCotangentEquiv zp) := by
  rw [legendreHamiltonian_apply, expVelocityMap_apply,
    strongDual_pair_decomp zp.2 (Real.exp (-zp.1.2) * zp.2 (1, 0), 0),
    expLagrangian_apply, expCanonicalHamiltonian_apply, expCotangentEquiv_apply]
  have hc : Real.exp zp.1.2 * Real.exp (-zp.1.2) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']
  linear_combination -(1 / 2 : ℝ) * Real.exp (-zp.1.2) * zp.2 (1, 0) ^ 2 * hc

/-- Along `FL(q, v)`, `expCanonicalHamiltonian ∘ expCotangentEquiv` equals `canonicalEnergy`. -/
theorem canonicalEnergy_eq_expCanonicalHamiltonian (q v : ℝ × ℝ) :
    expCanonicalHamiltonian (expCotangentEquiv (linearLegendreMap expLagrangian (q, v))) =
      canonicalEnergy expLagrangian q v := by
  simp only [expCotangentEquiv_linearLegendreMap, expCanonicalHamiltonian_apply,
    canonicalEnergy_expLagrangian]
  rw [mul_pow, Real.exp_neg, sq (Real.exp q.2), ← mul_assoc, mul_assoc (1 / 2 : ℝ),
    ← mul_assoc (Real.exp q.2)⁻¹, inv_mul_cancel₀ (Real.exp_pos q.2).ne', one_mul]

end PhaseSpaceAndLagrangian

/-! ### Total Hamiltonian Dynamics, Secondary Constraint, and Ineffectiveness -/

section TotalDynamicsAndIneffectiveness

/-- Total Hamiltonian `H_T(z) = (1/2) e^{-y} p_x^2 + μ 0 * p_y`. -/
@[nolint defsWithUnderscore]
def expTotalHamiltonian (μ : Fin 1 → ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
  totalHamiltonian expCanonicalHamiltonian expPrimaryConstraint μ

theorem expTotalHamiltonian_def (μ : Fin 1 → ℝ) :
    expTotalHamiltonian μ = totalHamiltonian expCanonicalHamiltonian expPrimaryConstraint μ := (rfl)

@[simp]
theorem expTotalHamiltonian_apply (μ : Fin 1 → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expTotalHamiltonian μ z = (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 + μ 0 * z.2.2 := by
  simp [expTotalHamiltonian_def, totalHamiltonian_apply]

private lemma differentiableAt_expCanonicalHamiltonian (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    DifferentiableAt ℝ expCanonicalHamiltonian z := by
  have he : DifferentiableAt ℝ (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ (1 / 2 : ℝ) * Real.exp (-w.2.1)) z :=
    (((differentiableAt_fst (𝕜 := ℝ) (p := z.2)).comp z
      (differentiableAt_snd (𝕜 := ℝ) (p := z))).neg.exp).const_mul (1 / 2 : ℝ)
  simpa [expCanonicalHamiltonian_def] using he.fun_mul
    (((differentiableAt_snd (𝕜 := ℝ) (p := z.1)).comp z
      (differentiableAt_fst (𝕜 := ℝ) (p := z))).pow 2)

private lemma hasFDerivAt_expPrimaryConstraint (i : Fin 1) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    HasFDerivAt (expPrimaryConstraint i) ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) z :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)).comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))

private lemma hamiltonianVectorField_expCanonicalHamiltonian (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expSymp.hamiltonianVectorField expCanonicalHamiltonian z =
      ((Real.exp (-z.2.1) * z.1.2, 0), (0, (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2)) := by
  rw [expSymp_def, show z = (z.1, z.2) from rfl,
    SymplecticForm.hamiltonianVectorField_prod _ _ (differentiableAt_expCanonicalHamiltonian z)]
  have hL : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun u ↦ expCanonicalHamiltonian (u, z.2)) z.1 = (Real.exp (-z.2.1) * z.1.2, 0) :=
    (stdSymplecticForm_hamiltonianVectorField (a := 0) (b := Real.exp (-z.2.1) * z.1.2)
      ((((hasFDerivAt_snd (𝕜 := ℝ) (p := z.1)).pow 2).const_mul
        ((1 / 2 : ℝ) * Real.exp (-z.2.1))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [innerSL_apply_apply]; ring))).trans
      (by simp)
  have hR : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun w ↦ expCanonicalHamiltonian (z.1, w)) z.2 =
      (0, (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2) :=
    (stdSymplecticForm_hamiltonianVectorField
      (a := -(1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2) (b := 0)
      (((((hasFDerivAt_fst (𝕜 := ℝ) (p := z.2)).neg.exp).mul_const
        ((1 / 2 : ℝ) * z.1.2 ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
          simp [expCanonicalHamiltonian_apply]; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [innerSL_apply_apply]; ring))).trans
      (by simp)
  rw [hL, hR]

private lemma hamiltonianVectorField_expPrimaryConstraint (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expSymp.hamiltonianVectorField (expPrimaryConstraint 0) z = ((0, 0), (1, 0)) := by
  rw [expSymp_def, show z = (z.1, z.2) from rfl, SymplecticForm.hamiltonianVectorField_prod _ _
    (hasFDerivAt_expPrimaryConstraint 0 z).differentiableAt,
    show (fun u ↦ expPrimaryConstraint 0 (u, z.2)) = fun _ ↦ z.2.2 from rfl,
    SymplecticForm.hamiltonianVectorField_const,
    show (fun w ↦ expPrimaryConstraint 0 (z.1, w)) = Prod.snd from rfl, std_vf_snd z.2]; rfl

/-- Explicit Hamiltonian vector field of `expTotalHamiltonian μ` (Eq. (15)). -/
theorem hamiltonianVectorField_expTotalHamiltonian (μ : Fin 1 → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expSymp.hamiltonianVectorField (expTotalHamiltonian μ) z =
      ((Real.exp (-z.2.1) * z.1.2, 0), (μ 0, (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2)) := by
  rw [expTotalHamiltonian_def, hamiltonianVectorField_totalHamiltonian expSymp μ
    (differentiableAt_expCanonicalHamiltonian z)
    (fun i ↦ (hasFDerivAt_expPrimaryConstraint i z).differentiableAt), Fin.sum_univ_one]
  change expSymp.hamiltonianVectorField expCanonicalHamiltonian z +
      μ 0 • expSymp.hamiltonianVectorField (expPrimaryConstraint 0) z = _
  rw [hamiltonianVectorField_expCanonicalHamiltonian, hamiltonianVectorField_expPrimaryConstraint]
  ext <;> simp

/-- Characterization of `IsTotalHamiltonianTraj` for the exponential system (Eq. (15)). -/
theorem isTotalHamiltonianTraj_exp_iff (μ : ℝ → Fin 1 → ℝ) (γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) :
    IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ ↔
      ∀ t,
        HasDerivAt (fun s ↦ (γ s).1.1) (Real.exp (-(γ t).2.1) * (γ t).1.2) t ∧
        HasDerivAt (fun s ↦ (γ s).1.2) 0 t ∧
        HasDerivAt (fun s ↦ (γ s).2.1) (μ t 0) t ∧
        HasDerivAt (fun s ↦ (γ s).2.2) ((1 / 2 : ℝ) * Real.exp (-(γ t).2.1) * (γ t).1.2 ^ 2) t ∧
        (γ t).2.2 = 0 := by
  rw [isTotalHamiltonianTraj_iff]
  refine ⟨fun ⟨hd, hp⟩ t ↦ ?_, fun h ↦ ⟨fun t ↦ ?_, fun t i ↦ ?_⟩⟩
  · have hdt := hd t; rw [← expTotalHamiltonian_def, hamiltonianVectorField_expTotalHamiltonian]
      at hdt
    exact ⟨hdt.fst.fst, hdt.fst.snd, hdt.snd.fst, hdt.snd.snd, by simpa using hp t 0⟩
  · obtain ⟨hx, hpx, hy, hpy, _⟩ := h t
    rw [← expTotalHamiltonian_def, hamiltonianVectorField_expTotalHamiltonian]
    exact (hx.prodMk hpx).prodMk (hy.prodMk hpy)
  · simpa [Fin.eq_zero i] using (h t).2.2.2.2

/-- Exact secondary constraint `c_{(1)} = {H_T, p_y} = -(1/2) e^{-y} p_x^2`. -/
theorem diracSecondaryConstraint_exp_one (μ : Fin 1 → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1 z =
      -((1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2) := by
  rw [diracSecondaryConstraint_succ_apply, diracSecondaryConstraint_zero,
    SymplecticForm.poissonBracket_eq_neg_fderiv, (hasFDerivAt_expPrimaryConstraint 0 z).fderiv,
    hamiltonianVectorField_expTotalHamiltonian]; simp

/-- Exact Poisson-bracket time derivative `{c_{(0)}, H_T} = +(1/2) e^{-y} p_x^2`. -/
theorem timeDerivConstraint_exp_zero (μ : Fin 1 → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    timeDerivConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 0 z =
      (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 := by
  rw [timeDerivConstraint_eq_neg_diracSecondaryConstraint, diracSecondaryConstraint_exp_one,
    neg_neg]

/-- **Sign-Discrepancy Disproof (`main.tex:235`)**: `c_{(1)} = {H_T, p_y}` has opposite sign to
`ṗ_y = (1/2) e^{-y} p_x^2` wherever `p_x ≠ 0`. -/
theorem exp_secondary_sign_discrepancy (μ : Fin 1 → ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (hz : z.1.2 ≠ 0) :
    diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1 z ≠
      (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 := by
  rw [diracSecondaryConstraint_exp_one]
  have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 := by positivity
  linarith

/-- The zero locus of `c_{(1)}` coincides with `p_x = 0`. -/
theorem diracSecondaryConstraint_exp_one_eq_zero_iff (μ : Fin 1 → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1 z = 0 ↔
      z.1.2 = 0 := by
  rw [diracSecondaryConstraint_exp_one]
  exact ⟨fun h ↦ eq_zero_of_exp_mul_sq (by norm_num) (neg_eq_zero.mp h), fun h ↦ by simp [h]⟩

/-- Along any integral curve of `X_{H_T}`, `p_x` is conserved, and `c_{(1)} = 0` everywhere iff
`p_x(0) = 0`. -/
theorem exp_totalTraj_px_const {μ : ℝ → Fin 1 → ℝ} {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ
      (expSymp.hamiltonianVectorField (expTotalHamiltonian (μ t)) (γ t)) t) :
    (∀ t, (γ t).1.2 = (γ 0).1.2) ∧
      ((∀ t, diracSecondaryConstraint expSymp (expTotalHamiltonian (μ t))
        (expPrimaryConstraint 0) 1 (γ t) = 0) ↔ (γ 0).1.2 = 0) := by
  have hpx : ∀ t, HasDerivAt (fun s ↦ (γ s).1.2) 0 t := fun t ↦ by
    have ht := hγ t; rw [hamiltonianVectorField_expTotalHamiltonian] at ht; exact ht.fst.snd
  have hc : ∀ t, (γ t).1.2 = (γ 0).1.2 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hpx s).differentiableAt) (fun s ↦ (hpx s).deriv) t 0
  refine ⟨hc, ?_⟩
  simp only [diracSecondaryConstraint_exp_one_eq_zero_iff]
  exact ⟨fun h ↦ h 0, fun h0 t ↦ by rw [hc t, h0]⟩

/-- Reduced equations (Eq. (17)): every `IsTotalHamiltonianTraj` satisfies `p_x = 0`,
`p_y = 0`, `x' = 0`, `p_x' = 0`, `p_y' = 0`, `y' = μ`, and `x(t) = x(0)`. -/
theorem exp_totalTraj_reduced {μ : ℝ → Fin 1 → ℝ} {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (γ s).1.1) 0 t ∧ HasDerivAt (fun s ↦ (γ s).2.1) (μ t 0) t ∧
      HasDerivAt (fun s ↦ (γ s).1.2) 0 t ∧ HasDerivAt (fun s ↦ (γ s).2.2) 0 t ∧
      (γ t).1.2 = 0 ∧ (γ t).2.2 = 0 ∧ (γ t).1.1 = (γ 0).1.1 := by
  have hiff := (isTotalHamiltonianTraj_exp_iff μ γ).1 hγ
  have hpy_c : (fun s ↦ (γ s).2.2) = fun _ ↦ (0 : ℝ) := funext fun s ↦ (hiff s).2.2.2.2
  have hpx0 : ∀ s, (γ s).1.2 = 0 := fun s ↦ eq_zero_of_exp_mul_sq (by norm_num)
    ((hiff s).2.2.2.1.unique (by rw [hpy_c]; exact hasDerivAt_const s (0 : ℝ)))
  have hx' : ∀ s, HasDerivAt (fun r ↦ (γ r).1.1) 0 s := fun s ↦ by
    simpa [hpx0 s] using (hiff s).1
  have hx0 : (γ t).1.1 = (γ 0).1.1 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hx' s).differentiableAt) (fun s ↦ (hx' s).deriv) t 0
  exact ⟨hx' t, (hiff t).2.2.1, (hiff t).2.1, by simpa [hpx0 t] using (hiff t).2.2.2.1,
    hpx0 t, (hiff t).2.2.2.2, hx0⟩

/-- Recovery of the Euler–Lagrange equations and Legendre lift along `IsTotalHamiltonianTraj`. -/
theorem exp_totalTraj_eulerLagrange {μ : ℝ → Fin 1 → ℝ} {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ) :
    ContDiff ℝ 2 (fun t ↦ (γ t).1.1) ∧
      (∀ t, Real.exp (γ t).2.1 * deriv (fun s ↦ (γ s).1.1) t ^ 2 = 0 ∧
        Real.exp (γ t).2.1 * (deriv (fun s ↦ (γ s).2.1) t * deriv (fun s ↦ (γ s).1.1) t +
          deriv (deriv (fun s ↦ (γ s).1.1)) t) = 0) ∧
      (∀ t, expCotangentEquiv (linearLegendreMap expLagrangian
          (((γ t).1.1, (γ t).2.1),
            (deriv (fun s ↦ (γ s).1.1) t, deriv (fun s ↦ (γ s).2.1) t))) = γ t) := by
  have hxC2 : ContDiff ℝ 2 (fun t ↦ (γ t).1.1) := by
    rw [show (fun t ↦ (γ t).1.1) = fun _ ↦ (γ 0).1.1 from
      funext fun t ↦ (exp_totalTraj_reduced hγ t).2.2.2.2.2.2]
    exact contDiff_const
  refine ⟨hxC2, (expEulerLagrange_iff hxC2 _).2 fun t ↦ (exp_totalTraj_reduced hγ t).2.2.2.2.2.2,
    fun t ↦ ?_⟩
  rw [expCotangentEquiv_linearLegendreMap, (exp_totalTraj_reduced hγ t).1.deriv]
  ext <;> simp [(exp_totalTraj_reduced hγ t).2.2.2.2.1, (exp_totalTraj_reduced hγ t).2.2.2.2.2.1]

/-- The secondary constraint `c_{(1)}` is ineffective on `{z | z.1.2 = 0}`. -/
theorem isIneffectiveOn_expSecondary (μ : Fin 1 → ℝ) :
    IsIneffectiveOn
      (diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1)
      {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = 0} := by
  have hfun : diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1 =
      fun z ↦ (-(1 / 2 : ℝ) * Real.exp (-z.2.1)) * z.1.2 ^ 2 := by
    funext z; rw [diracSecondaryConstraint_exp_one]; ring
  rw [hfun]
  exact isIneffectiveOn_mul_sq (fun z _ ↦ (((differentiableAt_fst (𝕜 := ℝ) (p := z.2)).comp z
      (differentiableAt_snd (𝕜 := ℝ) (p := z))).neg.exp).const_mul _)
    (fun z _ ↦ (differentiableAt_snd (𝕜 := ℝ) (p := z.1)).comp z
      (differentiableAt_fst (𝕜 := ℝ) (p := z))) (fun _ hz ↦ hz)

/-- On `{z | z.1.2 = 0}`, `c_{(1)}` generates zero Poisson bracket and zero Hamiltonian vector
field. -/
theorem expSecondary_generates_no_trans (μ : Fin 1 → ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)} (hz : z.1.2 = 0) :
    (∀ g, expSymp.poissonBracket g
        (diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1) z =
        0) ∧
      expSymp.hamiltonianVectorField
        (diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1) z =
        0 :=
  poissonBracket_eq_zero_of_isIneffectiveOn expSymp (isIneffectiveOn_expSecondary μ) hz

/-- Both `c_{(0)}` and `c_{(1)}` are first-class on `{z | z.1.2 = 0}`. -/
theorem isFirstClassOn_expConstraints (μ : Fin 1 → ℝ) :
    IsFirstClassOn expSymp
      ![expPrimaryConstraint 0,
        diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1]
      {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = 0} := by
  rw [isFirstClassOn_iff]; intro i j z hz
  fin_cases i <;> fin_cases j <;> dsimp
  · exact SymplecticForm.poissonBracket_self _ _ _
  · exact (expSecondary_generates_no_trans μ hz).1 _
  · rw [← expSymp.neg_poissonBracket, (expSecondary_generates_no_trans μ hz).1 _, neg_zero]
  · exact SymplecticForm.poissonBracket_self _ _ _

/-- The square-root momentum `p_x` is effective: `{x, p_x} = 1 ≠ 0` and
`X_{p_x} = ((1, 0), (0, 0))`. -/
theorem exp_px_effective (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expSymp.poissonBracket (fun w ↦ w.1.1) (fun w ↦ w.1.2) z = 1 ∧
      expSymp.hamiltonianVectorField (fun w ↦ w.1.2) z = ((1, 0), (0, 0)) := by
  have hXpx : expSymp.hamiltonianVectorField (fun w ↦ w.1.2) z = ((1, 0), (0, 0)) := by
    rw [expSymp_def, show z = (z.1, z.2) from rfl,
      show (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.2) = Prod.snd ∘ Prod.fst from rfl,
      SymplecticForm.hamiltonianVectorField_prod _ _
        ((differentiableAt_snd (𝕜 := ℝ) (p := z.1)).comp z
          (differentiableAt_fst (𝕜 := ℝ) (p := z))),
      show (fun x ↦ (Prod.snd ∘ Prod.fst) (x, z.2)) = Prod.snd from rfl, std_vf_snd z.1,
      show (fun y : ℝ × ℝ ↦ (Prod.snd ∘ Prod.fst) (z.1, y)) = fun _ ↦ z.1.2 from rfl,
      SymplecticForm.hamiltonianVectorField_const]; rfl
  refine ⟨?_, hXpx⟩
  rw [SymplecticForm.poissonBracket_eq_fderiv, hXpx,
    show (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := z.1)).comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).fderiv]
  simp

/-- Castellani chain reduction on `{p_x = 0}`: `c_{(1)}` drops out, leaving `ε'(t) * {f, p_y}`. -/
theorem exp_castellani_reduces (μ : Fin 1 → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)} (hz : z.1.2 = 0) :
    expSymp.poissonBracket f
        (castellaniGenerator
          ![expPrimaryConstraint 0,
            diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1]
          ε t) z =
      deriv ε t * expSymp.poissonBracket f (expPrimaryConstraint 0) z := by
  have hd1 : DifferentiableAt ℝ
      (diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1) z := by
    rw [show diracSecondaryConstraint expSymp (expTotalHamiltonian μ)
          (expPrimaryConstraint 0) 1 =
        fun w ↦ -((1 / 2 : ℝ) * Real.exp (-w.2.1) * w.1.2 ^ 2) from
      funext fun w ↦ diracSecondaryConstraint_exp_one μ w]
    exact ((((differentiableAt_fst (𝕜 := ℝ) (p := z.2)).comp z
      (differentiableAt_snd (𝕜 := ℝ) (p := z))).neg.exp).const_mul _ |>.mul
      (((differentiableAt_snd (𝕜 := ℝ) (p := z.1)).comp z
        (differentiableAt_fst (𝕜 := ℝ) (p := z))).pow 2)).neg
  have hG : ∀ n : Fin 2, DifferentiableAt ℝ
      (![expPrimaryConstraint 0,
        diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1] n) z
    | ⟨0, _⟩ => (hasFDerivAt_expPrimaryConstraint 0 z).differentiableAt
    | ⟨1, _⟩ => hd1
    | ⟨_ + 2, h⟩ => by omega
  have hineff : ∀ n : Fin 2, n ≠ 0 → IsIneffectiveOn
      (![expPrimaryConstraint 0,
        diracSecondaryConstraint expSymp (expTotalHamiltonian μ) (expPrimaryConstraint 0) 1] n)
      {w : (ℝ × ℝ) × (ℝ × ℝ) | w.1.2 = 0}
    | ⟨0, _⟩, hn => absurd rfl hn
    | ⟨1, _⟩, _ => isIneffectiveOn_expSecondary μ
    | ⟨_ + 2, h⟩, _ => by omega
  simpa [iteratedDeriv_one] using
    poissonBracket_castellaniGenerator_eq_primary_of_isIneffectiveOn expSymp f _ ε t hz hG hineff

/-- Shifting `y ↦ y + ε` and `μ ↦ μ + ε'` preserves `IsTotalHamiltonianTraj`. -/
theorem isTotalHamiltonianTraj_exp_gaugeShift {μ : ℝ → Fin 1 → ℝ} {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ)
    {ε ε' : ℝ → ℝ} (hε : ∀ t, HasDerivAt ε (ε' t) t) :
    IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint
      (fun t i ↦ μ t i + ε' t) (fun t ↦ ((γ t).1, ((γ t).2.1 + ε t, (γ t).2.2))) := by
  rw [isTotalHamiltonianTraj_exp_iff]; intro t
  obtain ⟨hx, hy, hpx, hpy, hp0, hpy0, _⟩ := exp_totalTraj_reduced hγ t
  exact ⟨by simpa [hp0] using hx, hpx, hy.add (hε t), by simpa [hp0] using hpy, hpy0⟩

/-- Dirac extended Hamiltonian `H_E(z) = H_T(z) + μ_x p_x = (1/2) e^{-y} p_x^2 + μ p_y + μ_x p_x`
promoting the secondary constraint root `p_x` to a gauge generator (`main.tex` lines 129, 296). -/
@[nolint defsWithUnderscore]
def expExtendedHamiltonian (μ μx : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  expTotalHamiltonian (fun _ ↦ μ) z + μx * z.1.2

theorem expExtendedHamiltonian_def (μ μx : ℝ) :
    expExtendedHamiltonian μ μx =
      fun z ↦ expTotalHamiltonian (fun _ ↦ μ) z + μx * z.1.2 := (rfl)

@[simp]
theorem expExtendedHamiltonian_apply (μ μx : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expExtendedHamiltonian μ μx z =
      (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2 + μ * z.2.2 + μx * z.1.2 := by
  simp [expExtendedHamiltonian_def]

/-- Explicit Hamiltonian vector field of the extended Hamiltonian `H_E`:
`X_{H_E} = ((e^{-y} p_x + μ_x, 0), (μ, (1/2) e^{-y} p_x^2))`. -/
theorem hamiltonianVectorField_expExtendedHamiltonian (μ μx : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expSymp.hamiltonianVectorField (expExtendedHamiltonian μ μx) z =
      ((Real.exp (-z.2.1) * z.1.2 + μx, 0),
        (μ, (1 / 2 : ℝ) * Real.exp (-z.2.1) * z.1.2 ^ 2)) := by
  have hF : DifferentiableAt ℝ (expTotalHamiltonian (fun _ ↦ μ)) z := by
    rw [show expTotalHamiltonian (fun _ ↦ μ) =
      fun w ↦ expCanonicalHamiltonian w + μ * expPrimaryConstraint 0 w from
      funext fun w ↦ by simp [expTotalHamiltonian_apply, expCanonicalHamiltonian_apply]]
    exact (differentiableAt_expCanonicalHamiltonian z).add
      ((hasFDerivAt_expPrimaryConstraint 0 z).differentiableAt.const_mul μ)
  have hG : DifferentiableAt ℝ (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ (-μx) * w.1.2) z :=
    ((differentiableAt_snd (𝕜 := ℝ) (p := z.1)).comp z
      (differentiableAt_fst (𝕜 := ℝ) (p := z))).const_mul (-μx)
  have heq : expExtendedHamiltonian μ μx =
      expTotalHamiltonian (fun _ ↦ μ) - fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ (-μx) * w.1.2 := by
    funext w; simp [sub_eq_add_neg]
  rw [heq, expSymp.hamiltonianVectorField_sub hF hG,
    expSymp.hamiltonianVectorField_const_mul (-μx) (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.2) z,
    hamiltonianVectorField_expTotalHamiltonian, (exp_px_effective z).2]
  ext <;> simp

/-- Under the extended Hamiltonian `H_E = H_T + μ_x p_x`, any differentiable curve `x(t)`
(with `μ_x(t) = x'(t)`) and `y(t)` (with `μ(t) = y'(t)`) solves `γ' = X_{H_E}(γ)` on the
constraint surface `p_x = 0, p_y = 0`, rendering `x(t)` pure gauge (in contrast to
`exp_totalTraj_reduced`, where `x(t) = x(0)` is physical). -/
theorem exp_extendedHamiltonian_gauges_away_x {x y x' y' : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t) :
    let γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t ↦ ((x t, 0), (y t, 0))
    (∀ t, HasDerivAt γ
      (expSymp.hamiltonianVectorField (expExtendedHamiltonian (y' t) (x' t)) (γ t)) t) ∧
      (∀ t, (γ t).1.2 = 0 ∧ (γ t).2.2 = 0) := by
  intro γ
  refine ⟨fun t ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
  rw [hamiltonianVectorField_expExtendedHamiltonian]
  simpa [γ] using
    ((hx t).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk ((hy t).prodMk (hasDerivAt_const t (0 : ℝ)))

end TotalDynamicsAndIneffectiveness

/-! ### Gauge Fixing, Maskawa–Nakajima Reduction, and Global Solution -/

section GaugeFixingAndReduction

/-- Gauge-fixing constraints `χ₀ = y - a(x)` and `χ₁ = p_y` (Eq. (19)). -/
@[nolint defsWithUnderscore]
def expGaugeConstraints (a : ℝ → ℝ) : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
  ![fun z ↦ z.2.1 - a z.1.1, fun z ↦ z.2.2]

theorem expGaugeConstraints_def (a : ℝ → ℝ) :
    expGaugeConstraints a = ![fun z ↦ z.2.1 - a z.1.1, fun z ↦ z.2.2] := (rfl)

@[simp]
theorem expGaugeConstraints_zero (a : ℝ → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expGaugeConstraints a 0 z = z.2.1 - a z.1.1 := (rfl)

@[simp]
theorem expGaugeConstraints_one (a : ℝ → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    expGaugeConstraints a 1 z = z.2.2 := (rfl)

/-- `{y - a(x), p_y} = 1` whenever `a` is differentiable at `x`. -/
theorem poissonBracket_expGaugeConstraints (a : ℝ → ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (ha : DifferentiableAt ℝ a z.1.1) :
    expSymp.poissonBracket (expGaugeConstraints a 0) (expGaugeConstraints a 1) z = 1 := by
  have h0 : DifferentiableAt ℝ (expGaugeConstraints a 0) z :=
    ((differentiableAt_fst (𝕜 := ℝ) (p := z.2)).comp z
      (differentiableAt_snd (𝕜 := ℝ) (p := z))).sub
      (ha.comp z ((differentiableAt_fst (𝕜 := ℝ) (p := z.1)).comp z
        (differentiableAt_fst (𝕜 := ℝ) (p := z))))
  have h1 : DifferentiableAt ℝ (expGaugeConstraints a 1) z :=
    (differentiableAt_snd (𝕜 := ℝ) (p := z.2)).comp z (differentiableAt_snd (𝕜 := ℝ) (p := z))
  rw [expSymp_def, show z = (z.1, z.2) from rfl, SymplecticForm.poissonBracket_prod _ _ h0 h1]
  have hs0 : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun w : ℝ × ℝ ↦ w.1 - a z.1.1) z.2 = (0, -1) :=
    (stdSymplecticForm_hamiltonianVectorField (a := 1) (b := 0)
      ((hasFDerivAt_fst.sub_const (a z.1.1)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [innerSL_apply_apply]))).trans (by simp)
  have hc : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun _ : ℝ × ℝ ↦ z.2.2) z.1 = 0 := by rw [SymplecticForm.hamiltonianVectorField_const]; rfl
  simp only [SymplecticForm.poissonBracket_def, expGaugeConstraints_zero, expGaugeConstraints_one]
  rw [hs0, show (fun w : ℝ × ℝ ↦ w.2) = Prod.snd from rfl, std_vf_snd z.2, hc]
  simp [stdSymplecticForm_apply]

/-- The gauge-fixed constraint matrix has determinant `1`, hence is second-class. -/
theorem det_constraintMatrix_expGaugeConstraints (a : ℝ → ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (ha : DifferentiableAt ℝ a z.1.1) :
    (expSymp.constraintMatrix (expGaugeConstraints a) z).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [poissonBracket_expGaugeConstraints a ha, ← expSymp.neg_poissonBracket]

theorem isUnit_det_constraintMatrix_expGaugeConstraints (a : ℝ → ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (ha : DifferentiableAt ℝ a z.1.1) :
    IsUnit (expSymp.constraintMatrix (expGaugeConstraints a) z).det := by
  rw [det_constraintMatrix_expGaugeConstraints a ha]; exact isUnit_one

/-- Consistency of `y = a(x)` forces `μ = x' a'(x) = 0` (Eq. (20)) and fixes `γ`. -/
theorem exp_gaugeFixed_multiplier_eq_zero {a : ℝ → ℝ} {μ : ℝ → Fin 1 → ℝ}
    {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ)
    (hgf : ∀ t, (γ t).2.1 = a (γ t).1.1) (ha : ∀ t, DifferentiableAt ℝ a (γ t).1.1) (t : ℝ) :
    μ t 0 = deriv (fun s ↦ (γ s).1.1) t * deriv a (γ t).1.1 ∧
      μ t 0 = 0 ∧ γ t = (((γ 0).1.1, 0), (a (γ 0).1.1, 0)) := by
  obtain ⟨hx, hy, _, _, hpx, hpy, hx0⟩ := exp_totalTraj_reduced hγ t
  have hcomp : HasDerivAt (fun s ↦ a (γ s).1.1) (deriv a (γ t).1.1 * 0) t :=
    (ha t).hasDerivAt.comp t hx
  rw [← show (fun s ↦ (γ s).2.1) = fun s ↦ a (γ s).1.1 from funext hgf] at hcomp
  have hμ0 : μ t 0 = 0 := by simpa using hy.unique hcomp
  refine ⟨by rw [hμ0, hx.deriv, zero_mul], hμ0, ?_⟩; ext <;> simp [hx0, hpx, hgf t, hpy]

/-- **Maskawa–Nakajima Dirac bracket reduction (Eq. (21))** for `(x, p_x)` observables. -/
theorem diracBracket_expGaugeConstraints_eq (a : ℝ → ℝ) {x px y py : ℝ}
    (ha : DifferentiableAt ℝ a x) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (x, px)) (hg : DifferentiableAt ℝ g (x, px)) :
    expSymp.diracBracket (expGaugeConstraints a) (f ∘ Prod.fst) (g ∘ Prod.fst)
        ((x, px), (y, py)) =
      (stdSymplecticForm (V := ℝ)).poissonBracket f g (x, px) := by
  rw [expSymp_def, expGaugeConstraints_def]
  exact (stdSymplecticForm (V := ℝ)).diracBracket_prod_real_graph_gauge_eq
    (fun qp : ℝ × ℝ ↦ a qp.1) (ha.comp (x, px) differentiableAt_fst) y py hf hg

/-- Coordinate form of Eq. (21): `{f, g}_D = ∂_x f ∂_{p_x} g - ∂_{p_x} f ∂_x g`. -/
theorem diracBracket_expGaugeConstraints_coords (a : ℝ → ℝ) {x px y py : ℝ}
    (ha : DifferentiableAt ℝ a x) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (x, px)) (hg : DifferentiableAt ℝ g (x, px)) :
    expSymp.diracBracket (expGaugeConstraints a) (f ∘ Prod.fst) (g ∘ Prod.fst)
        ((x, px), (y, py)) =
      deriv (fun u ↦ f (u, px)) x * deriv (fun v ↦ g (x, v)) px -
        deriv (fun v ↦ f (x, v)) px * deriv (fun u ↦ g (u, px)) x := by
  rw [diracBracket_expGaugeConstraints_eq a ha hf hg,
    stdSymplecticForm_poissonBracket_eq_sum_orthonormal
      (OrthonormalBasis.singleton (Fin 1) ℝ) hf hg]
  simp

/-- Maskawa–Nakajima Dirac vector field reduction for `(x, p_x)` Hamiltonians. -/
theorem diracVectorField_expGaugeConstraints_eq (a : ℝ → ℝ) {x px y py : ℝ}
    (ha : DifferentiableAt ℝ a x) {H : ℝ × ℝ → ℝ} (hH : DifferentiableAt ℝ H (x, px)) :
    expSymp.diracVectorField (expGaugeConstraints a) (H ∘ Prod.fst) ((x, px), (y, py)) =
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (x, px),
        (deriv a x * ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (x, px)).1, 0)) := by
  rw [expSymp_def, expGaugeConstraints_def,
    (stdSymplecticForm (V := ℝ)).diracVectorField_prod_real_graph_gauge_eq
      (fun qp : ℝ × ℝ ↦ a qp.1) (ha.comp (x, px) differentiableAt_fst) y py hH,
    show fderiv ℝ (fun qp : ℝ × ℝ ↦ a qp.1) (x, px) = deriv a x • fst ℝ ℝ ℝ from
      ((ha.hasDerivAt.hasFDerivAt.comp (x, px)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, px)))).fderiv).trans
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_eq_mul, mul_comm])]
  simp [smul_eq_mul]

/-- Gauge-fixed Hamiltonian `H_f(x, p_x) = (1/2) e^{-a(x)} p_x^2` (`main.tex:276`). -/
@[nolint defsWithUnderscore]
def expGaugeFixedHamiltonian (a : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-a z.1) * z.2 ^ 2

theorem expGaugeFixedHamiltonian_def (a : ℝ → ℝ) :
    expGaugeFixedHamiltonian a = fun z ↦ (1 / 2 : ℝ) * Real.exp (-a z.1) * z.2 ^ 2 := (rfl)

@[simp]
theorem expGaugeFixedHamiltonian_apply (a : ℝ → ℝ) (z : ℝ × ℝ) :
    expGaugeFixedHamiltonian a z = (1 / 2 : ℝ) * Real.exp (-a z.1) * z.2 ^ 2 := (rfl)

/-- On `y = a(x)`, `expCanonicalHamiltonian` equals `expGaugeFixedHamiltonian a`. -/
theorem expCanonicalHamiltonian_eq_expGaugeFixedHamiltonian {a : ℝ → ℝ}
    {z : (ℝ × ℝ) × (ℝ × ℝ)} (hz : z.2.1 = a z.1.1) :
    expCanonicalHamiltonian z = expGaugeFixedHamiltonian a z.1 := by
  simp [expCanonicalHamiltonian_apply, expGaugeFixedHamiltonian_apply, hz]

private lemma hasFDerivAt_expGaugeFixedHamiltonian {a : ℝ → ℝ} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.1) :
    HasFDerivAt (expGaugeFixedHamiltonian a)
      ((innerSL ℝ (-(1 / 2 : ℝ) * deriv a z.1 * Real.exp (-a z.1) * z.2 ^ 2)).coprod
        (innerSL ℝ (Real.exp (-a z.1) * z.2))) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp (-a w.1))
      ((-deriv a z.1 * Real.exp (-a z.1)) • fst ℝ ℝ ℝ) z :=
    ((ha.hasDerivAt.neg.exp).hasFDerivAt.comp z hasFDerivAt_fst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring)
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 ^ 2) ((2 * z.2) • snd ℝ ℝ ℝ) z := by
    simpa [pow_one] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2
  refine (((h1.mul h2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by
      simp [expGaugeFixedHamiltonian_apply]; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [innerSL_apply_apply]; ring)

/-- Hamiltonian vector field of `H_f` on `ℝ × ℝ`. -/
theorem hamiltonianVectorField_expGaugeFixedHamiltonian {a : ℝ → ℝ} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.1) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField (expGaugeFixedHamiltonian a) z =
      (Real.exp (-a z.1) * z.2, (1 / 2 : ℝ) * deriv a z.1 * Real.exp (-a z.1) * z.2 ^ 2) := by
  rw [stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_expGaugeFixedHamiltonian ha)]
  ext <;> simp

/-- Exact 4D Dirac vector field of `H_f ∘ Prod.fst` under `expGaugeConstraints a`. -/
theorem diracVectorField_expGaugeFixedHamiltonian {a : ℝ → ℝ} {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (ha : DifferentiableAt ℝ a z.1.1) :
    expSymp.diracVectorField (expGaugeConstraints a) (expGaugeFixedHamiltonian a ∘ Prod.fst) z =
      ((Real.exp (-a z.1.1) * z.1.2,
          (1 / 2 : ℝ) * deriv a z.1.1 * Real.exp (-a z.1.1) * z.1.2 ^ 2),
        (deriv a z.1.1 * (Real.exp (-a z.1.1) * z.1.2), 0)) := by
  rw [diracVectorField_expGaugeConstraints_eq a ha
      (hasFDerivAt_expGaugeFixedHamiltonian ha).differentiableAt,
    hamiltonianVectorField_expGaugeFixedHamiltonian ha]

/-- Exact gauge-fixed Dirac equations of motion for `H_f`. -/
theorem hasDerivAt_expGaugeFixed_iff {a : ℝ → ℝ} {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (ha : ∀ t, DifferentiableAt ℝ a (γ t).1.1) (t : ℝ) :
    HasDerivAt γ (expSymp.diracVectorField (expGaugeConstraints a)
        (expGaugeFixedHamiltonian a ∘ Prod.fst) (γ t)) t ↔
      HasDerivAt (fun s ↦ (γ s).1.1) (Real.exp (-a (γ t).1.1) * (γ t).1.2) t ∧
        HasDerivAt (fun s ↦ (γ s).1.2)
          ((1 / 2 : ℝ) * deriv a (γ t).1.1 * Real.exp (-a (γ t).1.1) * (γ t).1.2 ^ 2) t ∧
        HasDerivAt (fun s ↦ (γ s).2.1)
          (deriv a (γ t).1.1 * (Real.exp (-a (γ t).1.1) * (γ t).1.2)) t ∧
        HasDerivAt (fun s ↦ (γ s).2.2) 0 t := by
  rw [diracVectorField_expGaugeFixedHamiltonian (ha t)]
  exact ⟨fun h ↦ ⟨h.fst.fst, h.fst.snd, h.snd.fst, h.snd.snd⟩,
    fun ⟨hx, hpx, hy, hpy⟩ ↦ (hx.prodMk hpx).prodMk (hy.prodMk hpy)⟩

/-- **Equation-of-Motion Discrepancy Disproof (`main.tex:285`)**: literal `\dot x = p_x`,
`\dot p_x = 0` omits `e^{-a(x)}` and `(1/2) a'(x) e^{-a(x)} p_x^2`; for `a = id` at `(0, 1)`, the
vector field is `(1, 1/2) ≠ (1, 0)`. -/
theorem exp_gaugeFixed_literal_eom_false :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField (expGaugeFixedHamiltonian id) (0, 1) ≠
      (1, 0) := by
  rw [hamiltonianVectorField_expGaugeFixedHamiltonian (differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ)))]
  simp only [id_eq, neg_zero, Real.exp_zero, mul_one, one_pow, ne_eq, Prod.mk.injEq, not_and]
  intro _; norm_num

/-- **Sharp Repair and Global Solution (Eq. (23)):** Under `Differentiable ℝ a`, any Dirac
integral curve of `H_f` with `p_x(0) = 0` conserves `H_f = 0`, hence has `p_x(t) = 0` and
`x(t) = x(0)` globally, and on the gauge slice solves the un-gauge-fixed system with `μ = 0`. -/
theorem exp_gaugeFixed_global_solution {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ (expSymp.diracVectorField (expGaugeConstraints a)
      (expGaugeFixedHamiltonian a ∘ Prod.fst) (γ t)) t)
    (hp0 : (γ 0).1.2 = 0) :
    (∀ t, expGaugeFixedHamiltonian a (γ t).1 = 0) ∧ (∀ t, (γ t).1.2 = 0) ∧
      (∀ t, HasDerivAt (fun s ↦ (γ s).1.1) 0 t ∧ HasDerivAt (fun s ↦ (γ s).1.2) 0 t) ∧
      (∀ t, (γ t).1.1 = (γ 0).1.1) ∧
      (((γ 0).2.1 = a (γ 0).1.1 ∧ (γ 0).2.2 = 0) →
        (∀ t, γ t = (((γ 0).1.1, 0), (a (γ 0).1.1, 0))) ∧
          IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint
            (fun _ _ ↦ 0) γ) := by
  have hdt : ∀ t, HasDerivAt (fun s ↦ (γ s).1.1) (Real.exp (-a (γ t).1.1) * (γ t).1.2) t ∧
      HasDerivAt (fun s ↦ (γ s).1.2)
        ((1 / 2 : ℝ) * deriv a (γ t).1.1 * Real.exp (-a (γ t).1.1) * (γ t).1.2 ^ 2) t ∧
      HasDerivAt (fun s ↦ (γ s).2.1)
        (deriv a (γ t).1.1 * (Real.exp (-a (γ t).1.1) * (γ t).1.2)) t ∧
      HasDerivAt (fun s ↦ (γ s).2.2) 0 t := fun t ↦
    (hasDerivAt_expGaugeFixed_iff (fun s ↦ ha (γ s).1.1) t).1 (hγ t)
  have hH0 : ∀ t, expGaugeFixedHamiltonian a (γ t).1 = 0 := fun t ↦ by
    have hcons := SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      (stdSymplecticForm (V := ℝ)) isPreconnected_univ
      (fun s _ ↦ by
        rw [hamiltonianVectorField_expGaugeFixedHamiltonian (ha (γ s).1.1)]
        exact ((hdt s).1.prodMk (hdt s).2.1).hasDerivWithinAt)
      (fun s _ ↦ (hasFDerivAt_expGaugeFixedHamiltonian (ha (γ s).1.1)).differentiableAt)
      (mem_univ 0) (mem_univ t)
    rw [hcons, expGaugeFixedHamiltonian_apply, hp0]; ring
  have hpx : ∀ t, (γ t).1.2 = 0 := fun t ↦ eq_zero_of_exp_mul_sq (by norm_num) (hH0 t)
  have hdx : ∀ t, HasDerivAt (fun s ↦ (γ s).1.1) 0 t ∧ HasDerivAt (fun s ↦ (γ s).1.2) 0 t :=
    fun t ↦ ⟨by simpa [hpx t] using (hdt t).1, by simpa [hpx t] using (hdt t).2.1⟩
  have hx : ∀ t, (γ t).1.1 = (γ 0).1.1 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hdx s).1.differentiableAt)
      (fun s ↦ (hdx s).1.deriv) t 0
  refine ⟨hH0, hpx, hdx, hx, ?_⟩; rintro ⟨hy0, hpy0⟩
  have hy' : ∀ t, HasDerivAt (fun s ↦ (γ s).2.1) 0 t := fun t ↦ by
    simpa [hpx t] using (hdt t).2.2.1
  have hy : ∀ t, (γ t).2.1 = a (γ 0).1.1 := fun t ↦
    (is_const_of_deriv_eq_zero (fun s ↦ (hy' s).differentiableAt)
      (fun s ↦ (hy' s).deriv) t 0).trans hy0
  have hpy : ∀ t, (γ t).2.2 = 0 := fun t ↦
    (is_const_of_deriv_eq_zero (fun s ↦ (hdt s).2.2.2.differentiableAt)
      (fun s ↦ (hdt s).2.2.2.deriv) t 0).trans hpy0
  refine ⟨fun t ↦ by ext <;> simp [hx t, hpx t, hy t, hpy t], ?_⟩
  rw [isTotalHamiltonianTraj_exp_iff]; intro t
  exact ⟨by simpa [hpx t] using (hdx t).1, (hdx t).2, hy' t,
    by simpa [hpx t] using (hdt t).2.2.2, hpy t⟩

/-- Constant curve `((x₀, 0), (a x₀, 0))` solves the gauge-fixed Dirac equations. -/
theorem exp_gaugeFixed_const_solves {a : ℝ → ℝ} (ha : Differentiable ℝ a) (x₀ : ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ ((x₀, (0 : ℝ)), (a x₀, (0 : ℝ))))
      (expSymp.diracVectorField (expGaugeConstraints a)
        (expGaugeFixedHamiltonian a ∘ Prod.fst) ((x₀, 0), (a x₀, 0))) t := by
  rw [diracVectorField_expGaugeFixedHamiltonian (ha x₀)]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact ((hasDerivAt_const t x₀).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk
    ((hasDerivAt_const t (a x₀)).prodMk (hasDerivAt_const t (0 : ℝ)))

/-- Concrete non-vacuous witness jointly inhabiting the un-gauge-fixed total Hamiltonian system
(`γ_ugf t = ((1, 0), (t, 0))`, `μ = 1`), ineffective/first-class constraints, and the gauge-fixed
Dirac trajectory (`a(x) = x^2`, `x₀ = 1`) solving Eqs. (23) and (17). -/
theorem nonvacuous_expCounterexample_witness :
    let a : ℝ → ℝ := fun x ↦ x ^ 2
    let μ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ_ugf : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t ↦ ((1, 0), (t, 0))
    let γ_gf : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun _ ↦ ((1, 0), (1, 0))
    IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ_ugf ∧
      γ_ugf 0 ≠ γ_ugf 1 ∧
      IsIneffectiveOn
        (diracSecondaryConstraint expSymp (expTotalHamiltonian (μ 0)) (expPrimaryConstraint 0) 1)
        {z | z.1.2 = 0} ∧
      IsFirstClassOn expSymp
        ![expPrimaryConstraint 0,
          diracSecondaryConstraint expSymp (expTotalHamiltonian (μ 0)) (expPrimaryConstraint 0) 1]
        {z | z.1.2 = 0} ∧
      IsUnit (expSymp.constraintMatrix (expGaugeConstraints a) (γ_gf 0)).det ∧
      (∀ t, HasDerivAt γ_gf (expSymp.diracVectorField (expGaugeConstraints a)
        (expGaugeFixedHamiltonian a ∘ Prod.fst) (γ_gf t)) t) ∧
      (∀ t i, expGaugeConstraints a i (γ_gf t) = 0) ∧
      IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint
        (fun _ _ ↦ 0) γ_gf := by
  intro a μ γ_ugf γ_gf
  have ha : Differentiable ℝ a := differentiable_id.pow 2
  have hugf :
      IsTotalHamiltonianTraj expSymp expCanonicalHamiltonian expPrimaryConstraint μ γ_ugf := by
    rw [isTotalHamiltonianTraj_exp_iff]; intro t
    simp only [γ_ugf, μ, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      and_true]
    exact ⟨hasDerivAt_const t (1 : ℝ), hasDerivAt_const t (0 : ℝ), hasDerivAt_id t,
      hasDerivAt_const t (0 : ℝ)⟩
  have hgf : ∀ t, HasDerivAt γ_gf (expSymp.diracVectorField (expGaugeConstraints a)
      (expGaugeFixedHamiltonian a ∘ Prod.fst) (γ_gf t)) t := fun t ↦ by
    simpa [γ_gf, a] using exp_gaugeFixed_const_solves ha 1 t
  refine ⟨hugf, by simp [γ_ugf], isIneffectiveOn_expSecondary (μ 0),
    isFirstClassOn_expConstraints (μ 0), isUnit_det_constraintMatrix_expGaugeConstraints a (ha 1),
    hgf, fun t i ↦ by fin_cases i <;> simp [γ_gf, a],
    ((exp_gaugeFixed_global_solution ha hgf rfl).2.2.2.2 ⟨by simp [γ_gf, a], rfl⟩).2⟩

end GaugeFixingAndReduction

end

end Papers.arxiv_2306_03080
