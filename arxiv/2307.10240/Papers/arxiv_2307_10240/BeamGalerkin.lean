module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_10240.FirstOrderSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prismatic Beam Galerkin Reduction and Hinged-Clamped Eigenmode Existence

Formalizes Section V.B.3 and Appendix D of Thomas Thurnher, George Haller, and Shobhit Jain,
*Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical Systems under
Parametric Resonance* (`arXiv:2307.10240v1`), under standard Lean axioms.

## Main declarations

* `IsHingedClamped`, `IsBeamEigenmode`, `beamStretchingTension`, `beamAxialCoeff`,
  `beamCubicCoeff`, `beamPdeResidual`.
* `beamAxialCoeff_eq_neg_integral_deriv_mul`, `beamAxialCoeff_symm`,
  `integral_mul_iteratedDeriv_four_eq`, `eigenmode_orthogonal_of_ne`, `beamAxialCoeff_diag_neg`.
* `beamModalField`, `beamModalField_hingedClamped`, `beamPdeResidual_modal_eq`,
  `galerkin_projection_beamPdeResidual_iff`, `beamGalerkin_iff_firstOrder`.
* `hingedClampedCharFn`, `exists_two_roots_hingedClampedCharFn`, `exists_root_hingedClampedCharFn`,
  `exists_hingedClamped_eigenmode`, `exists_two_hingedClamped_eigenmodes`,
  `prismatic_beam_axial_sign_counterexample`.

## Source correspondence

* `\label{sec:ExamplesSD_PB}`, `\label{eq:PB_lin_modal_eqs}`: `IsHingedClamped`, `IsBeamEigenmode`,
  `beamStretchingTension`, `beamAxialCoeff`, `beamCubicCoeff`, `beamPdeResidual`,
  `beamAxialCoeff_eq_neg_integral_deriv_mul`, `integral_mul_iteratedDeriv_four_eq`,
  `eigenmode_orthogonal_of_ne`, `beamAxialCoeff_diag_neg`, `exists_hingedClamped_eigenmode`,
  `exists_two_hingedClamped_eigenmodes`.
* `\label{eq:modal_exp}`, `\label{eq:modal_eqs}`: `beamModalField`,
  `galerkin_projection_beamPdeResidual_iff`, `beamDampingMatrix`, `beamStiffnessMatrix`,
  `beamInternalForce`, `beamHarmonicAxialLoad`, `beamParametricExcitation`,
  `beamGalerkin_iff_firstOrder`, `beamGalerkin_zero_equilibrium`,
  `beamGalerkin_excitation_periodic`.

## Formalization Notes

* In Section V.B.3 (line 753) and Appendix D (`\label{eq:modal_eqs}`, line 2200) of
  `arXiv:2307.10240v1`, projecting the axial load $-\epsilon p_a(t) \partial^2 w / \partial y^2$
  of `\label{eq:PDEPBParam}` and `\label{eq:PDEPB}` against $\psi_j$ with
  $a_{ji} = \int_0^l \psi_j \psi_i'' \, dy$ yields $-\epsilon \sum_i p_a(t) z_i a_{ji}$ on the
  right-hand side rather than $+\epsilon \sum_i p_a(t) z_i a_{ji}$ (moreover, line 2154 omits an
  additive separator before $p_t(y,t)$, which line 2209 sets to zero); see
  `galerkin_projection_beamPdeResidual_iff` and `prismatic_beam_axial_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open scoped BigOperators ContDiff Interval Topology
open Matrix MeasureTheory Set

/-! ### 1. Prismatic Beam PDE Residual, Boundary Conditions, and Modal Coefficients -/

/-- Hinged-at-`0` and clamped-at-`l` boundary conditions `psi 0 = 0`, `psi'' 0 = 0`,
`psi l = 0`, and `psi' l = 0` for a prismatic Euler-Bernoulli beam on `[0, l]`. -/
def IsHingedClamped (l : ℝ) (psi : ℝ → ℝ) : Prop :=
  psi 0 = 0 ∧ iteratedDeriv 2 psi 0 = 0 ∧ psi l = 0 ∧ deriv psi l = 0
theorem isHingedClamped_def (l : ℝ) (psi : ℝ → ℝ) : IsHingedClamped l psi =
    (psi 0 = 0 ∧ iteratedDeriv 2 psi 0 = 0 ∧ psi l = 0 ∧ deriv psi l = 0) := rfl
@[simp, grind =] theorem isHingedClamped_iff (l : ℝ) (psi : ℝ → ℝ) : IsHingedClamped l psi ↔
    psi 0 = 0 ∧ iteratedDeriv 2 psi 0 = 0 ∧ psi l = 0 ∧ deriv psi l = 0 := Iff.rfl

/-- Normalized `C^4` hinged-clamped spatial eigenmode of the linearized prismatic beam on `[0, l]`
with positive natural frequency `omega` satisfying `psi'''' = omega ^ 2 * psi` on `[0, l]`. -/
def IsBeamEigenmode (l omega : ℝ) (psi : ℝ → ℝ) : Prop :=
  0 < l ∧ 0 < omega ∧ ContDiff ℝ 4 psi ∧ IsHingedClamped l psi ∧
    (∀ y ∈ Icc 0 l, iteratedDeriv 4 psi y = omega ^ 2 * psi y) ∧ (∫ y in 0..l, (psi y) ^ 2) = 1
theorem isBeamEigenmode_def (l omega : ℝ) (psi : ℝ → ℝ) : IsBeamEigenmode l omega psi =
    (0 < l ∧ 0 < omega ∧ ContDiff ℝ 4 psi ∧ IsHingedClamped l psi ∧
      (∀ y ∈ Icc 0 l, iteratedDeriv 4 psi y = omega ^ 2 * psi y) ∧
      (∫ y in 0..l, (psi y) ^ 2) = 1) := rfl
theorem isBeamEigenmode_iff (l omega : ℝ) (psi : ℝ → ℝ) : IsBeamEigenmode l omega psi ↔
    0 < l ∧ 0 < omega ∧ ContDiff ℝ 4 psi ∧ IsHingedClamped l psi ∧
      (∀ y ∈ Icc 0 l, iteratedDeriv 4 psi y = omega ^ 2 * psi y) ∧
      (∫ y in 0..l, (psi y) ^ 2) = 1 := Iff.rfl

/-- Nondimensional midplane axial stretching tension `(slendernessSq / 2) * ∫_0^l (w_y y)^2 dy`
induced by nonlinear bending-stretching coupling, where `slendernessSq = r^2 / L^2`. -/
noncomputable def beamStretchingTension (slendernessSq l : ℝ) (w_y : ℝ → ℝ) : ℝ :=
  (slendernessSq / 2) * ∫ y in 0..l, (w_y y) ^ 2
theorem beamStretchingTension_def (slendernessSq l : ℝ) (w_y : ℝ → ℝ) :
    beamStretchingTension slendernessSq l w_y = (slendernessSq / 2) * ∫ y in 0..l, (w_y y) ^ 2 :=
  rfl

/-- Axial Galerkin coupling coefficient `a_{ji} = ∫_0^l psi_j(y) psi_i''(y) dy`. -/
noncomputable def beamAxialCoeff (l : ℝ) (psi_j psi_i : ℝ → ℝ) : ℝ :=
  ∫ y in 0..l, psi_j y * iteratedDeriv 2 psi_i y
theorem beamAxialCoeff_def (l : ℝ) (psi_j psi_i : ℝ → ℝ) :
    beamAxialCoeff l psi_j psi_i = ∫ y in 0..l, psi_j y * iteratedDeriv 2 psi_i y := rfl

/-- Cubic geometric-nonlinearity Galerkin tensor `alpha_{jiks}` coupling axial stretching of modes
`s, k` with curvature projection of mode `i` onto mode `j`. -/
noncomputable def beamCubicCoeff (slendernessSq l : ℝ) (psi_j psi_i psi_k psi_s : ℝ → ℝ) : ℝ :=
  ((slendernessSq / 2) * ∫ y in 0..l, deriv psi_s y * deriv psi_k y) * beamAxialCoeff l psi_j psi_i
theorem beamCubicCoeff_def (slendernessSq l : ℝ) (psi_j psi_i psi_k psi_s : ℝ → ℝ) :
    beamCubicCoeff slendernessSq l psi_j psi_i psi_k psi_s =
      ((slendernessSq / 2) * ∫ y in 0..l, deriv psi_s y * deriv psi_k y) *
        beamAxialCoeff l psi_j psi_i := rfl

/-- Pointwise residual of the nondimensional prismatic beam PDE under tip axial load `p_a`,
distributed viscous damping `c`, and zero transverse distributed load. -/
noncomputable def beamPdeResidual (slendernessSq l eps c : ℝ) (p_a : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  iteratedDeriv 4 (fun ξ ↦ w ξ t) y + iteratedDeriv 2 (fun τ ↦ w y τ) t -
    eps * (beamStretchingTension slendernessSq l (deriv (fun ξ ↦ w ξ t)) *
        iteratedDeriv 2 (fun ξ ↦ w ξ t) y - 2 * c * deriv (fun τ ↦ w y τ) t -
      p_a t * iteratedDeriv 2 (fun ξ ↦ w ξ t) y)
theorem beamPdeResidual_def (slendernessSq l eps c : ℝ) (p_a : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (y t : ℝ) :
    beamPdeResidual slendernessSq l eps c p_a w y t =
      iteratedDeriv 4 (fun ξ ↦ w ξ t) y + iteratedDeriv 2 (fun τ ↦ w y τ) t -
        eps * (beamStretchingTension slendernessSq l (deriv (fun ξ ↦ w ξ t)) *
            iteratedDeriv 2 (fun ξ ↦ w ξ t) y - 2 * c * deriv (fun τ ↦ w y τ) t -
          p_a t * iteratedDeriv 2 (fun ξ ↦ w ξ t) y) := rfl

/-! ### 2. Integration-by-Parts Spectral Identities and Diagonal Axial Negativity -/

private lemma hasDerivAt_iteratedDeriv4 {psi : ℝ → ℝ} (h : ContDiff ℝ 4 psi)
    (m : ℕ) (hm : (m : ℕ∞ω) < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv m psi) (iteratedDeriv (m + 1) psi x) x := by
  rw [iteratedDeriv_succ]
  exact (h.differentiable_iteratedDeriv m hm x).hasDerivAt

private lemma intervalIntegrable_iteratedDeriv4 {psi : ℝ → ℝ} (h : ContDiff ℝ 4 psi)
    (m : ℕ) (hm : (m : ℕ∞ω) ≤ 4) (a b : ℝ) :
    IntervalIntegrable (iteratedDeriv m psi) volume a b :=
  (h.continuous_iteratedDeriv m hm).intervalIntegrable a b

/-- Integration by parts expresses `beamAxialCoeff l psi_j psi_i` as the negative `L^2` inner
product of slopes `- ∫_0^l psi_j'(y) psi_i'(y) dy` whenever `psi_j` vanishes at `0` and `l`. -/
theorem beamAxialCoeff_eq_neg_integral_deriv_mul {l : ℝ} {psi_j psi_i : ℝ → ℝ}
    (hj : ContDiff ℝ 4 psi_j) (hi : ContDiff ℝ 4 psi_i) (hcj : IsHingedClamped l psi_j) :
    beamAxialCoeff l psi_j psi_i = -∫ y in 0..l, deriv psi_j y * deriv psi_i y := by
  rw [beamAxialCoeff_def, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ by
      simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv4 hj 0 (by norm_num) y)
    (fun y _ ↦ by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv4 hi 1 (by norm_num) y)
    (by simpa only [iteratedDeriv_one] using
      intervalIntegrable_iteratedDeriv4 hj 1 (by norm_num) 0 l)
    (intervalIntegrable_iteratedDeriv4 hi 2 (by norm_num) 0 l), hcj.1, hcj.2.2.1]
  ring

/-- The axial coupling matrix `a_{ji}` is symmetric on `C^4` hinged-clamped functions. -/
theorem beamAxialCoeff_symm {l : ℝ} {psi_j psi_i : ℝ → ℝ}
    (hj : ContDiff ℝ 4 psi_j) (hi : ContDiff ℝ 4 psi_i)
    (hcj : IsHingedClamped l psi_j) (hci : IsHingedClamped l psi_i) :
    beamAxialCoeff l psi_j psi_i = beamAxialCoeff l psi_i psi_j := by
  rw [beamAxialCoeff_eq_neg_integral_deriv_mul hj hi hcj,
    beamAxialCoeff_eq_neg_integral_deriv_mul hi hj hci]
  exact congr_arg Neg.neg (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)

/-- On `C^4` hinged-clamped modes, `beamCubicCoeff` factors into a product of two axial coupling
coefficients `-(slendernessSq / 2) * a_{sk} * a_{ji}`. -/
theorem beamCubicCoeff_eq_neg_mul_beamAxialCoeff {slendernessSq l : ℝ}
    {psi_j psi_i psi_k psi_s : ℝ → ℝ}
    (hs : ContDiff ℝ 4 psi_s) (hk : ContDiff ℝ 4 psi_k) (hcs : IsHingedClamped l psi_s) :
    beamCubicCoeff slendernessSq l psi_j psi_i psi_k psi_s =
      -(slendernessSq / 2) * beamAxialCoeff l psi_s psi_k * beamAxialCoeff l psi_j psi_i := by
  rw [beamCubicCoeff_def, beamAxialCoeff_eq_neg_integral_deriv_mul hs hk hcs]; ring

/-- Double integration by parts shows that the hinged-clamped biharmonic pairing equals the `L^2`
bending-curvature pairing `∫_0^l psi_j''(y) psi_i''(y) dy`. -/
theorem integral_mul_iteratedDeriv_four_eq {l : ℝ} {psi_j psi_i : ℝ → ℝ}
    (hj : ContDiff ℝ 4 psi_j) (hi : ContDiff ℝ 4 psi_i)
    (hcj : IsHingedClamped l psi_j) (hci : IsHingedClamped l psi_i) :
    (∫ y in 0..l, psi_j y * iteratedDeriv 4 psi_i y) =
      ∫ y in 0..l, iteratedDeriv 2 psi_j y * iteratedDeriv 2 psi_i y := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ by
        simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
          hasDerivAt_iteratedDeriv4 hj 0 (by norm_num) y)
      (fun y _ ↦ hasDerivAt_iteratedDeriv4 hi 3 (by norm_num) y)
      (by simpa only [iteratedDeriv_one] using
        intervalIntegrable_iteratedDeriv4 hj 1 (by norm_num) 0 l)
      (intervalIntegrable_iteratedDeriv4 hi 4 (by norm_num) 0 l),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ by
        simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv4 hj 1 (by norm_num) y)
      (fun y _ ↦ hasDerivAt_iteratedDeriv4 hi 2 (by norm_num) y)
      (intervalIntegrable_iteratedDeriv4 hj 2 (by norm_num) 0 l)
      (intervalIntegrable_iteratedDeriv4 hi 3 (by norm_num) 0 l),
    hcj.1, hcj.2.2.1, hcj.2.2.2, hci.2.1]
  ring

/-- Symmetry of the fourth-order spatial operator on `C^4` hinged-clamped functions. -/
theorem integral_mul_iteratedDeriv_four_symm {l : ℝ} {psi_j psi_i : ℝ → ℝ}
    (hj : ContDiff ℝ 4 psi_j) (hi : ContDiff ℝ 4 psi_i)
    (hcj : IsHingedClamped l psi_j) (hci : IsHingedClamped l psi_i) :
    (∫ y in 0..l, psi_j y * iteratedDeriv 4 psi_i y) =
      ∫ y in 0..l, psi_i y * iteratedDeriv 4 psi_j y := by
  rw [integral_mul_iteratedDeriv_four_eq hj hi hcj hci,
    integral_mul_iteratedDeriv_four_eq hi hj hci hcj]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Hinged-clamped beam eigenmodes with distinct positive natural frequencies are `L^2`-orthogonal
on `[0, l]`. -/
theorem eigenmode_orthogonal_of_ne {l omega_i omega_j : ℝ} {psi_i psi_j : ℝ → ℝ}
    (hi : IsBeamEigenmode l omega_i psi_i) (hj : IsBeamEigenmode l omega_j psi_j)
    (hne : omega_i ≠ omega_j) : (∫ y in 0..l, psi_i y * psi_j y) = 0 := by
  rcases hi with ⟨hl, hom_i, hcd_i, hhc_i, heq_i, -⟩
  rcases hj with ⟨-, hom_j, hcd_j, hhc_j, heq_j, -⟩
  have hleft : (∫ y in 0..l, psi_j y * iteratedDeriv 4 psi_i y) =
      omega_i ^ 2 * ∫ y in 0..l, psi_i y * psi_j y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hl.le] at hy; rw [heq_i y hy]; ring
  have hright : (∫ y in 0..l, psi_i y * iteratedDeriv 4 psi_j y) =
      omega_j ^ 2 * ∫ y in 0..l, psi_i y * psi_j y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hl.le] at hy; rw [heq_j y hy]; ring
  have hsym := integral_mul_iteratedDeriv_four_symm hcd_j hcd_i hhc_j hhc_i
  rw [hleft, hright] at hsym
  have hdiff : (omega_i - omega_j) * (omega_i + omega_j) * ∫ y in 0..l, psi_i y * psi_j y = 0 := by
    linear_combination hsym
  exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne) (by linarith))

/-- Every hinged-clamped beam eigenmode has strictly negative diagonal axial coupling
`beamAxialCoeff l psi psi < 0`. -/
theorem beamAxialCoeff_diag_neg {l omega : ℝ} {psi : ℝ → ℝ} (h : IsBeamEigenmode l omega psi) :
    beamAxialCoeff l psi psi < 0 := by
  rcases h with ⟨hl, -, hcd, hhc, -, hnorm⟩
  rw [beamAxialCoeff_eq_neg_integral_deriv_mul hcd hcd hhc]
  simp only [← sq, Right.neg_neg_iff]
  have hd_cont : Continuous (deriv psi) := by
    simpa using hcd.continuous_iteratedDeriv 1 (by norm_num)
  have hex : ∃ c ∈ Icc 0 l, 0 < (deriv psi c) ^ 2 := by
    by_contra! hle
    have hd_zero : ∀ y ∈ Icc 0 l, deriv psi y = 0 := fun y hy ↦
      sq_eq_zero_iff.mp (le_antisymm (hle y hy) (sq_nonneg _))
    have hpsi_zero : ∀ y ∈ Icc 0 l, psi y = 0 := fun y hy ↦ by
      have hsub : [[0, y]] ⊆ Icc 0 l := uIcc_of_le hy.1 ▸ Icc_subset_Icc_right hy.2
      have hdiff : Differentiable ℝ psi := by
        simpa using hcd.differentiable_iteratedDeriv 0 (by norm_num)
      have hftc : (∫ x in 0..y, deriv psi x) = psi y - psi 0 :=
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x) (hd_cont.intervalIntegrable 0 y)
      have hint0 : (∫ x in 0..y, deriv psi x) = 0 :=
        (intervalIntegral.integral_congr fun x hx ↦ hd_zero x (hsub hx)).trans
          intervalIntegral.integral_zero
      linarith [hhc.1]
    have hnorm0 : (∫ y in 0..l, (psi y) ^ 2) = 0 :=
      (intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hl.le] at hy; simp [hpsi_zero y hy]).trans intervalIntegral.integral_zero
    linarith
  exact intervalIntegral.integral_pos hl (hd_cont.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) hex

/-- Diagonal axial coupling `a_{ii}` of any hinged-clamped beam eigenmode is nonzero. -/
theorem beamAxialCoeff_diag_ne_zero {l omega : ℝ} {psi : ℝ → ℝ} (h : IsBeamEigenmode l omega psi) :
    beamAxialCoeff l psi psi ≠ 0 := (beamAxialCoeff_diag_neg h).ne

/-! ### 3. Exact Galerkin Projection and First-Order Mechanical System Realization -/

/-- Finite-mode Galerkin displacement field `w(y, t) = ∑ i, psi_i(y) * z_i(t)`. -/
def beamModalField {n : ℕ} (psi : Fin n → ℝ → ℝ) (z : ℝ → Fin n → ℝ) (y t : ℝ) : ℝ :=
  ∑ i : Fin n, psi i y * z t i
theorem beamModalField_def {n : ℕ} (psi : Fin n → ℝ → ℝ) (z : ℝ → Fin n → ℝ) :
    beamModalField psi z = fun y t ↦ ∑ i : Fin n, psi i y * z t i := rfl
@[simp, grind =] theorem beamModalField_apply {n : ℕ} (psi : Fin n → ℝ → ℝ) (z : ℝ → Fin n → ℝ)
    (y t : ℝ) : beamModalField psi z y t = ∑ i : Fin n, psi i y * z t i := rfl

private lemma iteratedDeriv_beamModalField_space {n : ℕ} (m : ℕ) {psi : Fin n → ℝ → ℝ}
    (hpsi : ∀ i, ContDiff ℝ 4 (psi i)) (hm : (m : ℕ∞ω) ≤ 4) (z : ℝ → Fin n → ℝ) (y t : ℝ) :
    iteratedDeriv m (fun ξ ↦ beamModalField psi z ξ t) y =
      ∑ i : Fin n, iteratedDeriv m (psi i) y * z t i := by
  simp only [beamModalField_apply]
  rw [iteratedDeriv_fun_sum fun i _ ↦ (((hpsi i).of_le hm).contDiffAt).mul contDiffAt_const]
  simp only [iteratedDeriv_mul_const_field]

private lemma deriv_beamModalField_space {n : ℕ} {psi : Fin n → ℝ → ℝ}
    (hpsi : ∀ i, ContDiff ℝ 4 (psi i)) (z : ℝ → Fin n → ℝ) (y t : ℝ) :
    deriv (fun ξ ↦ beamModalField psi z ξ t) y = ∑ i : Fin n, deriv (psi i) y * z t i := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_beamModalField_space 1 hpsi (by norm_num) z y t

private lemma deriv_beamModalField_time {n : ℕ} (psi : Fin n → ℝ → ℝ)
    {z : ℝ → Fin n → ℝ} {dz_t : Fin n → ℝ} {t : ℝ} (hz : HasDerivAt z dz_t t) (y : ℝ) :
    HasDerivAt (fun τ ↦ beamModalField psi z y τ) (∑ i : Fin n, psi i y * dz_t i) t :=
  HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hz i).const_mul (psi i y)

/-- Every linear superposition `beamModalField psi z` of `C^4` hinged-clamped mode shapes satisfies
`IsHingedClamped l` at every instant `t`. -/
theorem beamModalField_hingedClamped {n : ℕ} {l : ℝ} {psi : Fin n → ℝ → ℝ}
    (hcd : ∀ i, ContDiff ℝ 4 (psi i)) (hhc : ∀ i, IsHingedClamped l (psi i))
    (z : ℝ → Fin n → ℝ) (t : ℝ) : IsHingedClamped l (fun y ↦ beamModalField psi z y t) := by
  rw [isHingedClamped_iff, iteratedDeriv_beamModalField_space 2 hcd (by norm_num),
    deriv_beamModalField_space hcd]
  exact ⟨by simp [fun i ↦ (hhc i).1], by simp [fun i ↦ (hhc i).2.1],
    by simp [fun i ↦ (hhc i).2.2.1], by simp [fun i ↦ (hhc i).2.2.2]⟩

/-- Explicit evaluation of `beamPdeResidual` on `beamModalField psi z` along twice-differentiable
modal coordinates `(z, dz, ddz)`. -/
theorem beamPdeResidual_modal_eq {n : ℕ} (slendernessSq l eps c : ℝ) (p_a : ℝ → ℝ)
    (psi : Fin n → ℝ → ℝ) {z dz : ℝ → Fin n → ℝ} {ddz : Fin n → ℝ} {t : ℝ}
    (hz : ∀ τ, HasDerivAt z (dz τ) τ) (hdz : HasDerivAt dz ddz t) (y : ℝ) :
    beamPdeResidual slendernessSq l eps c p_a (beamModalField psi z) y t =
      iteratedDeriv 4 (fun ξ ↦ beamModalField psi z ξ t) y + (∑ i, psi i y * ddz i) -
        eps * (beamStretchingTension slendernessSq l
            (deriv (fun ξ ↦ beamModalField psi z ξ t)) *
              iteratedDeriv 2 (fun ξ ↦ beamModalField psi z ξ t) y -
          2 * c * (∑ i, psi i y * dz t i) -
          p_a t * iteratedDeriv 2 (fun ξ ↦ beamModalField psi z ξ t) y) := by
  have hd₁ : deriv (fun τ ↦ beamModalField psi z y τ) = fun τ ↦ ∑ i, psi i y * dz τ i :=
    funext fun τ ↦ (deriv_beamModalField_time psi (hz τ) y).deriv
  have hd₂ : iteratedDeriv 2 (fun τ ↦ beamModalField psi z y τ) t = ∑ i, psi i y * ddz i := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd₁]
    exact (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hdz i).const_mul (psi i y)).deriv
  rw [beamPdeResidual_def, hd₂, congr_fun hd₁ t]

private lemma integral_sum_mul_const {n : ℕ} (l : ℝ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (v : Fin n → ℝ) :
    (∫ y in 0..l, ∑ i : Fin n, f i y * v i) = ∑ i : Fin n, (∫ y in 0..l, f i y) * v i := by
  rw [intervalIntegral.integral_finsetSum (f := fun i y ↦ f i y * v i) fun i _ ↦
    ((hf i).mul continuous_const).intervalIntegrable 0 l]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_mul_const (v i) (f i)

private lemma integral_mul_sum_const {n : ℕ} (l : ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (v : Fin n → ℝ) :
    (∫ y in 0..l, g y * ∑ i : Fin n, f i y * v i) =
      ∑ i : Fin n, (∫ y in 0..l, g y * f i y) * v i := by
  rw [intervalIntegral.integral_congr (g := fun y ↦ ∑ i : Fin n, (g y * f i y) * v i) fun y _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_sum_mul_const l (fun i y ↦ g y * f i y) (fun i ↦ hg.mul (hf i)) v]

private lemma integral_orthonormal_sum {n : ℕ} {l : ℝ} {psi : Fin n → ℝ → ℝ}
    (hcd : ∀ i, ContDiff ℝ 4 (psi i))
    (horth : ∀ j i, (∫ y in 0..l, psi j y * psi i y) = if j = i then 1 else 0)
    (v : Fin n → ℝ) (j : Fin n) :
    (∫ y in 0..l, psi j y * ∑ i : Fin n, psi i y * v i) = v j := by
  have hc0 : ∀ i, Continuous (psi i) := fun i ↦ (hcd i).continuous_iteratedDeriv 0 (by norm_num)
  rw [integral_mul_sum_const l (psi j) (hc0 j) psi hc0 v]
  simp [horth j]

/-- Exact `L^2` Galerkin projection of `beamPdeResidual` on an orthonormal family of hinged-clamped
eigenmodes `psi`. -/
theorem integral_mul_beamPdeResidual_modal {n : ℕ} (slendernessSq l eps c : ℝ) (p_a : ℝ → ℝ)
    {omega : Fin n → ℝ} {psi : Fin n → ℝ → ℝ}
    (hmode : ∀ i, IsBeamEigenmode l (omega i) (psi i))
    (horth : ∀ j i, (∫ y in 0..l, psi j y * psi i y) = if j = i then 1 else 0)
    {z dz : ℝ → Fin n → ℝ} {ddz : Fin n → ℝ} {t : ℝ}
    (hz : ∀ τ, HasDerivAt z (dz τ) τ) (hdz : HasDerivAt dz ddz t) (j : Fin n) :
    (∫ y in 0..l, psi j y *
        beamPdeResidual slendernessSq l eps c p_a (beamModalField psi z) y t) =
      (omega j) ^ 2 * z t j + ddz j + 2 * c * eps * dz t j -
        ((∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
            z t i * z t k * z t s) -
          eps * ∑ i, p_a t * z t i * beamAxialCoeff l (psi j) (psi i)) := by
  have hl : 0 < l := (hmode j).1
  have hcd : ∀ i, ContDiff ℝ 4 (psi i) := fun i ↦ (hmode i).2.2.1
  have hc0 : ∀ i, Continuous (psi i) := fun i ↦ (hcd i).continuous_iteratedDeriv 0 (by norm_num)
  have hc1 : ∀ i, Continuous (deriv (psi i)) := fun i ↦ by
    simpa using (hcd i).continuous_iteratedDeriv 1 (by norm_num)
  have hc2 : ∀ i, Continuous (iteratedDeriv 2 (psi i)) :=
    fun i ↦ (hcd i).continuous_iteratedDeriv 2 (by norm_num)
  have hc4 : ∀ i, Continuous (iteratedDeriv 4 (psi i)) :=
    fun i ↦ (hcd i).continuous_iteratedDeriv 4 (by norm_num)
  let H := beamStretchingTension slendernessSq l (deriv (fun ξ ↦ beamModalField psi z ξ t))
  have hH : H = ∑ k, ∑ s, ((slendernessSq / 2) * ∫ y in 0..l, deriv (psi s) y * deriv (psi k) y) *
      z t k * z t s := by
    have hsq : ∀ y, (deriv (fun ξ ↦ beamModalField psi z ξ t) y) ^ 2 =
        ∑ k : Fin n, (∑ s : Fin n, (deriv (psi s) y * deriv (psi k) y) * z t s) * z t k :=
      fun y ↦ by
        rw [deriv_beamModalField_space hcd, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    change (slendernessSq / 2) *
      (∫ y in 0..l, (deriv (fun ξ ↦ beamModalField psi z ξ t) y) ^ 2) = _
    rw [intervalIntegral.integral_congr fun y _ ↦ hsq y,
      integral_sum_mul_const l
        (fun k y ↦ ∑ s : Fin n, (deriv (psi s) y * deriv (psi k) y) * z t s)
        (fun k ↦ by fun_prop) (z t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_sum_mul_const l (fun s y ↦ deriv (psi s) y * deriv (psi k) y)
      (fun s ↦ (hc1 s).mul (hc1 k)) (z t), Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hcurv : (∫ y in 0..l, psi j y * iteratedDeriv 2 (fun ξ ↦ beamModalField psi z ξ t) y) =
      ∑ i, beamAxialCoeff l (psi j) (psi i) * z t i := by
    rw [intervalIntegral.integral_congr (g := fun y ↦ psi j y * ∑ i, iteratedDeriv 2 (psi i) y *
          z t i) fun y _ ↦ congr_arg (psi j y * ·)
          (iteratedDeriv_beamModalField_space 2 hcd (by norm_num) z y t),
      integral_mul_sum_const l (psi j) (hc0 j) (fun i ↦ iteratedDeriv 2 (psi i)) hc2 (z t)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [beamAxialCoeff_def]
  have hbih : (∫ y in 0..l, psi j y * iteratedDeriv 4 (fun ξ ↦ beamModalField psi z ξ t) y) =
      (omega j) ^ 2 * z t j := by
    rw [intervalIntegral.integral_congr (g := fun y ↦ psi j y * ∑ i, iteratedDeriv 4 (psi i) y *
          z t i) fun y _ ↦ congr_arg (psi j y * ·)
          (iteratedDeriv_beamModalField_space 4 hcd (by norm_num) z y t),
      integral_mul_sum_const l (psi j) (hc0 j) (fun i ↦ iteratedDeriv 4 (psi i)) hc4 (z t)]
    have hterm : ∀ i : Fin n, (∫ y in 0..l, psi j y * iteratedDeriv 4 (psi i) y) * z t i =
        (omega i) ^ 2 * (if j = i then 1 else 0) * z t i := fun i ↦ by
      rw [← horth j i, ← intervalIntegral.integral_const_mul]; congr 1
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hl.le] at hy; rw [(hmode i).2.2.2.2.1 y hy]; ring
    simp [hterm]
  let f4 (y : ℝ) := psi j y * iteratedDeriv 4 (fun ξ ↦ beamModalField psi z ξ t) y
  let fddz (y : ℝ) := psi j y * ∑ i, psi i y * ddz i
  let fdz (y : ℝ) := psi j y * ∑ i, psi i y * dz t i
  let f2 (y : ℝ) := psi j y * iteratedDeriv 2 (fun ξ ↦ beamModalField psi z ξ t) y
  have hf4 : Continuous f4 := by
    have heq : f4 = fun y ↦ psi j y * ∑ i, iteratedDeriv 4 (psi i) y * z t i :=
      funext fun y ↦ congr_arg (psi j y * ·)
        (iteratedDeriv_beamModalField_space 4 hcd (by norm_num) z y t)
    rw [heq]; fun_prop
  have hf2 : Continuous f2 := by
    have heq : f2 = fun y ↦ psi j y * ∑ i, iteratedDeriv 2 (psi i) y * z t i :=
      funext fun y ↦ congr_arg (psi j y * ·)
        (iteratedDeriv_beamModalField_space 2 hcd (by norm_num) z y t)
    rw [heq]; fun_prop
  have hfddz : Continuous fddz := by dsimp [fddz]; fun_prop
  have hfdz : Continuous fdz := by dsimp [fdz]; fun_prop
  rw [intervalIntegral.integral_congr fun y _ ↦ (show
      psi j y * beamPdeResidual slendernessSq l eps c p_a (beamModalField psi z) y t =
      (f4 y + fddz y) + ((2 * c * eps) * fdz y - (eps * H - eps * p_a t) * f2 y) by
        rw [beamPdeResidual_modal_eq slendernessSq l eps c p_a psi hz hdz y]
        dsimp [f4, fddz, fdz, f2, H]; ring),
    intervalIntegral.integral_add (f := fun y ↦ f4 y + fddz y)
      (g := fun y ↦ (2 * c * eps) * fdz y - (eps * H - eps * p_a t) * f2 y)
      ((hf4.add hfddz).intervalIntegrable 0 l)
      (((continuous_const.mul hfdz).sub (continuous_const.mul hf2)).intervalIntegrable 0 l),
    intervalIntegral.integral_add (f := f4) (g := fddz)
      (hf4.intervalIntegrable 0 l) (hfddz.intervalIntegrable 0 l),
    intervalIntegral.integral_sub (f := fun y ↦ (2 * c * eps) * fdz y)
      (g := fun y ↦ (eps * H - eps * p_a t) * f2 y)
      ((continuous_const.mul hfdz).intervalIntegrable 0 l)
      ((continuous_const.mul hf2).intervalIntegrable 0 l),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only [f4, fddz, fdz, f2]
  rw [hbih, integral_orthonormal_sum hcd horth ddz j,
    integral_orthonormal_sum hcd horth (dz t) j, hcurv, hH]
  have hcubic : eps * (∑ k, ∑ s,
      ((slendernessSq / 2) * ∫ y in 0..l, deriv (psi s) y * deriv (psi k) y) * z t k * z t s) *
      (∑ i, beamAxialCoeff l (psi j) (psi i) * z t i) =
      ∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
        z t i * z t k * z t s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [beamCubicCoeff_def]; ring
  have haxial : eps * p_a t * (∑ i, beamAxialCoeff l (psi j) (psi i) * z t i) =
      eps * ∑ i, p_a t * z t i * beamAxialCoeff l (psi j) (psi i) := by
    rw [mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination -hcubic + haxial

/-- Vanishing of the `j`-th Galerkin PDE projection on `[0, l]` is equivalent to the repaired
second-order modal ODE with `- eps * ∑ i, p_a t * z t i * beamAxialCoeff l (psi j) (psi i)`. -/
theorem galerkin_projection_beamPdeResidual_iff {n : ℕ} (slendernessSq l eps c : ℝ)
    (p_a : ℝ → ℝ) {omega : Fin n → ℝ} {psi : Fin n → ℝ → ℝ}
    (hmode : ∀ i, IsBeamEigenmode l (omega i) (psi i))
    (horth : ∀ j i, (∫ y in 0..l, psi j y * psi i y) = if j = i then 1 else 0)
    {z dz : ℝ → Fin n → ℝ} {ddz : Fin n → ℝ} {t : ℝ}
    (hz : ∀ τ, HasDerivAt z (dz τ) τ) (hdz : HasDerivAt dz ddz t) (j : Fin n) :
    (∫ y in 0..l, psi j y *
        beamPdeResidual slendernessSq l eps c p_a (beamModalField psi z) y t) = 0 ↔
      (omega j) ^ 2 * z t j + ddz j + 2 * c * eps * dz t j =
        (∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
            z t i * z t k * z t s) -
          eps * ∑ i, p_a t * z t i * beamAxialCoeff l (psi j) (psi i) := by
  rw [integral_mul_beamPdeResidual_modal slendernessSq l eps c p_a hmode horth hz hdz j,
    sub_eq_zero]

/-- Modal viscous damping matrix `(2 * eps * c) • 1` of the `n`-mode prismatic beam ROM. -/
def beamDampingMatrix (n : ℕ) (eps c : ℝ) : Matrix (Fin n) (Fin n) ℝ := (2 * eps * c) • 1
theorem beamDampingMatrix_def (n : ℕ) (eps c : ℝ) :
    beamDampingMatrix n eps c = (2 * eps * c) • 1 := rfl

/-- Diagonal modal stiffness matrix `diag(omega_0^2, ..., omega_{n-1}^2)` of the `n`-mode beam. -/
def beamStiffnessMatrix {n : ℕ} (omega : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ (omega j) ^ 2
theorem beamStiffnessMatrix_def {n : ℕ} (omega : Fin n → ℝ) :
    beamStiffnessMatrix omega = Matrix.diagonal fun j ↦ (omega j) ^ 2 := rfl

/-- Autonomous cubic internal restoring force `- ∑_{i,k,s} eps * alpha_{jiks} * q_i * q_k * q_s`
of the `n`-mode Galerkin beam system. -/
noncomputable def beamInternalForce {n : ℕ} (eps slendernessSq l : ℝ) (psi : Fin n → ℝ → ℝ)
    (q _dq : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ -∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
    q i * q k * q s
theorem beamInternalForce_def {n : ℕ} (eps slendernessSq l : ℝ) (psi : Fin n → ℝ → ℝ)
    (q dq : Fin n → ℝ) : beamInternalForce eps slendernessSq l psi q dq =
      fun j ↦ -∑ i, ∑ k, ∑ s,
        eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) * q i * q k * q s :=
  rfl
@[simp, grind =] theorem beamInternalForce_apply {n : ℕ} (eps slendernessSq l : ℝ)
    (psi : Fin n → ℝ → ℝ) (q dq : Fin n → ℝ) (j : Fin n) :
    beamInternalForce eps slendernessSq l psi q dq j = -∑ i, ∑ k, ∑ s,
      eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) * q i * q k * q s :=
  rfl

/-- Harmonic tip axial forcing `p_a(t) = mu * cos(Omega * t)`. -/
noncomputable def beamHarmonicAxialLoad (mu Omega t : ℝ) : ℝ := mu * Real.cos (Omega * t)
theorem beamHarmonicAxialLoad_def (mu Omega t : ℝ) :
    beamHarmonicAxialLoad mu Omega t = mu * Real.cos (Omega * t) := rfl

/-- Pure parametric modal excitation `- ∑_i (mu * cos(phi_0)) * q_i * a_{ji}` induced by harmonic
tip axial loading on the `n`-mode Galerkin beam system. -/
noncomputable def beamParametricExcitation {n : ℕ} (l mu : ℝ) (psi : Fin n → ℝ → ℝ)
    (phi : Fin 1 → ℝ) (q _dq : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ -∑ i, (mu * Real.cos (phi 0)) * q i * beamAxialCoeff l (psi j) (psi i)
theorem beamParametricExcitation_def {n : ℕ} (l mu : ℝ) (psi : Fin n → ℝ → ℝ)
    (phi : Fin 1 → ℝ) (q dq : Fin n → ℝ) : beamParametricExcitation l mu psi phi q dq =
      fun j ↦ -∑ i, (mu * Real.cos (phi 0)) * q i * beamAxialCoeff l (psi j) (psi i) := rfl
@[simp, grind =] theorem beamParametricExcitation_apply {n : ℕ} (l mu : ℝ) (psi : Fin n → ℝ → ℝ)
    (phi : Fin 1 → ℝ) (q dq : Fin n → ℝ) (j : Fin n) :
    beamParametricExcitation l mu psi phi q dq j =
      -∑ i, (mu * Real.cos (phi 0)) * q i * beamAxialCoeff l (psi j) (psi i) := rfl

/-- Exact equivalence between the `n`-mode Galerkin PDE projection under harmonic axial loading and
the first-order phase-space descriptor system of `FirstOrderSetup`. -/
theorem beamGalerkin_iff_firstOrder {n : ℕ} (slendernessSq l eps c mu Omega : ℝ)
    {omega : Fin n → ℝ} {psi : Fin n → ℝ → ℝ}
    (hmode : ∀ i, IsBeamEigenmode l (omega i) (psi i))
    (horth : ∀ j i, (∫ y in 0..l, psi j y * psi i y) = if j = i then 1 else 0)
    {z dz : ℝ → Fin n → ℝ} {ddz : Fin n → ℝ} {t : ℝ}
    (hz : ∀ τ, HasDerivAt z (dz τ) τ) (hdz : HasDerivAt dz ddz t) :
    (∀ j : Fin n, (∫ y in 0..l, psi j y *
        beamPdeResidual slendernessSq l eps c (beamHarmonicAxialLoad mu Omega)
          (beamModalField psi z) y t) = 0) ↔
      ∃ dw : Fin n ⊕ Fin n → ℝ, HasDerivAt (fun τ ↦ Sum.elim (z τ) (dz τ)) dw t ∧
        firstOrderMatrixB (1 : Matrix (Fin n) (Fin n) ℝ) (beamDampingMatrix n eps c) *ᵥ dw =
          firstOrderMatrixA (1 : Matrix (Fin n) (Fin n) ℝ) (beamStiffnessMatrix omega) *ᵥ
              Sum.elim (z t) (dz t) +
            firstOrderNonlinearity (beamInternalForce eps slendernessSq l psi)
              (Sum.elim (z t) (dz t)) +
            eps • firstOrderExcitation (totalExcitation 0 (beamParametricExcitation l mu psi))
              (t • ![Omega]) (Sum.elim (z t) (dz t)) := by
  have hM : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  rw [secondOrder_ode_iff_firstOrder (beamDampingMatrix n eps c) (beamStiffnessMatrix omega) hM
    (beamInternalForce eps slendernessSq l psi)
    (totalExcitation 0 (beamParametricExcitation l mu psi)) ![Omega] eps t (hz t) hdz]
  simp only [true_and, funext_iff,
    galerkin_projection_beamPdeResidual_iff slendernessSq l eps c
      (beamHarmonicAxialLoad mu Omega) hmode horth hz hdz]
  refine forall_congr' fun j ↦ ?_
  simp only [beamDampingMatrix_def, beamStiffnessMatrix_def, beamHarmonicAxialLoad_def,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply,
    beamInternalForce_apply, totalExcitation_apply, Pi.zero_apply, zero_add,
    beamParametricExcitation_apply, Matrix.cons_val_zero, smul_eq_mul, mul_comm t Omega]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The trivial undeflected state `0` is an exact equilibrium of the `n`-mode beam first-order
system for every forcing phase `phi`. -/
theorem beamGalerkin_zero_equilibrium {n : ℕ} (slendernessSq l eps c mu : ℝ)
    (omega : Fin n → ℝ) (psi : Fin n → ℝ → ℝ) (phi : Fin 1 → ℝ) :
    firstOrderMatrixB (1 : Matrix (Fin n) (Fin n) ℝ) (beamDampingMatrix n eps c) *ᵥ 0 =
      firstOrderMatrixA (1 : Matrix (Fin n) (Fin n) ℝ) (beamStiffnessMatrix omega) *ᵥ 0 +
        firstOrderNonlinearity (beamInternalForce eps slendernessSq l psi) 0 +
        eps • firstOrderExcitation (totalExcitation 0 (beamParametricExcitation l mu psi))
          phi 0 :=
  firstOrder_zero_equilibrium_of_pureParametric 1 (beamDampingMatrix n eps c)
    (beamStiffnessMatrix omega) (beamInternalForce eps slendernessSq l psi)
    (beamParametricExcitation l mu psi) (by ext j; simp) (fun _ ↦ by ext j; simp) eps phi

/-- For nonzero forcing frequency `Omega ≠ 0`, the beam parametric excitation has period
`2 * Real.pi / Omega`. -/
theorem beamGalerkin_excitation_periodic {n : ℕ} (l mu : ℝ) (psi : Fin n → ℝ → ℝ)
    {Omega : ℝ} (hOmega : Omega ≠ 0) (q dq : Fin n → ℝ) :
    Function.Periodic
      (fun t : ℝ ↦ totalExcitation 0 (beamParametricExcitation l mu psi) (t • ![Omega]) q dq)
      (2 * Real.pi / Omega) := by
  simpa using totalExcitation_periodic_of_one 0 (beamParametricExcitation l mu psi) ![Omega] q dq
    (fun _ ↦ rfl) (fun _ ↦ by ext j; simp [Real.cos_add_two_pi]) (by simpa using hOmega)

/-! ### 4. Hinged-Clamped Eigenmode Existence and Axial Sign Counterexample -/

/-- Transcendental characteristic function `sin x * cosh x - cos x * sinh x` whose positive roots
determine the nondimensional wavenumbers `beta = x / l` of a hinged-clamped Euler-Bernoulli beam. -/
noncomputable def hingedClampedCharFn (x : ℝ) : ℝ :=
  Real.sin x * Real.cosh x - Real.cos x * Real.sinh x
theorem hingedClampedCharFn_def (x : ℝ) :
    hingedClampedCharFn x = Real.sin x * Real.cosh x - Real.cos x * Real.sinh x := rfl

/-- By the intermediate value theorem, `hingedClampedCharFn` admits a fundamental root in
`(π, 3π / 2)` and a second root in `(2π, 5π / 2)`. -/
theorem exists_two_roots_hingedClampedCharFn :
    (∃ x₁ ∈ Ioo Real.pi (3 * Real.pi / 2), hingedClampedCharFn x₁ = 0) ∧
      ∃ x₂ ∈ Ioo (2 * Real.pi) (5 * Real.pi / 2), hingedClampedCharFn x₂ = 0 := by
  have hcont : Continuous hingedClampedCharFn := by rw [funext hingedClampedCharFn_def]; fun_prop
  constructor
  · have hpi : 0 < hingedClampedCharFn Real.pi := by
      rw [hingedClampedCharFn_def, Real.sin_pi, Real.cos_pi]
      linarith [Real.sinh_pos_iff.mpr Real.pi_pos]
    have h3pi2 : hingedClampedCharFn (3 * Real.pi / 2) < 0 := by
      rw [hingedClampedCharFn_def, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      linarith [Real.one_le_cosh (Real.pi / 2 + Real.pi)]
    obtain ⟨x₁, hx₁, hzero⟩ :=
      intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont.continuousOn ⟨h3pi2.le, hpi.le⟩
    refine ⟨x₁, ⟨lt_of_le_of_ne hx₁.1 ?_, lt_of_le_of_ne hx₁.2 ?_⟩, hzero⟩ <;>
      (rintro rfl; linarith)
  · have h2pi : hingedClampedCharFn (2 * Real.pi) < 0 := by
      rw [hingedClampedCharFn_def, Real.sin_two_pi, Real.cos_two_pi]
      linarith [Real.sinh_pos_iff.mpr (mul_pos two_pos Real.pi_pos)]
    have h5pi2 : 0 < hingedClampedCharFn (5 * Real.pi / 2) := by
      rw [hingedClampedCharFn_def, show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      linarith [Real.one_le_cosh (Real.pi / 2 + 2 * Real.pi)]
    obtain ⟨x₂, hx₂, hzero⟩ :=
      intermediate_value_Icc (by linarith [Real.pi_pos]) hcont.continuousOn ⟨h2pi.le, h5pi2.le⟩
    refine ⟨x₂, ⟨lt_of_le_of_ne hx₂.1 ?_, lt_of_le_of_ne hx₂.2 ?_⟩, hzero⟩ <;>
      (rintro rfl; linarith)

/-- By the intermediate value theorem, `hingedClampedCharFn` admits a fundamental root in the open
interval `(π, 3π / 2)`. -/
theorem exists_root_hingedClampedCharFn :
    ∃ x₁ ∈ Ioo Real.pi (3 * Real.pi / 2), hingedClampedCharFn x₁ = 0 :=
  exists_two_roots_hingedClampedCharFn.1

private lemma exists_eigenmode_of_charRoot {l x : ℝ} (hl : 0 < l) (hx : Real.pi / 2 < x)
    (hchar : hingedClampedCharFn x = 0) :
    ∃ psi : ℝ → ℝ, IsBeamEigenmode l ((x / l) ^ 2) psi := by
  have hx_pos : 0 < x := lt_trans (half_pos Real.pi_pos) hx
  let beta : ℝ := x / l
  have hbeta_pos : 0 < beta := div_pos hx_pos hl
  have hbl : beta * l = x := div_mul_cancel₀ x hl.ne'
  let raw₀ (y : ℝ) : ℝ := Real.sinh x * Real.sin (beta * y) - Real.sin x * Real.sinh (beta * y)
  let raw₁ (y : ℝ) : ℝ :=
    beta * (Real.sinh x * Real.cos (beta * y) - Real.sin x * Real.cosh (beta * y))
  let raw₂ (y : ℝ) : ℝ :=
    beta ^ 2 * (-Real.sinh x * Real.sin (beta * y) - Real.sin x * Real.sinh (beta * y))
  let raw₃ (y : ℝ) : ℝ :=
    beta ^ 3 * (-Real.sinh x * Real.cos (beta * y) - Real.sin x * Real.cosh (beta * y))
  have hlin : ∀ y, HasDerivAt (fun ξ ↦ beta * ξ) beta y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_mul beta
  have hd₀ : deriv raw₀ = raw₁ := funext fun y ↦ HasDerivAt.deriv <| by
    convert (((hlin y).sin).const_mul (Real.sinh x)).sub
      (((hlin y).sinh).const_mul (Real.sin x)) using 1; ring
  have hd₁ : deriv raw₁ = raw₂ := funext fun y ↦ HasDerivAt.deriv <| by
    convert ((((hlin y).cos).const_mul (Real.sinh x)).sub
      (((hlin y).cosh).const_mul (Real.sin x))).const_mul beta using 1; ring
  have hd₂ : deriv raw₂ = raw₃ := funext fun y ↦ HasDerivAt.deriv <| by
    convert ((((hlin y).sin).const_mul (-Real.sinh x)).sub
      (((hlin y).sinh).const_mul (Real.sin x))).const_mul (beta ^ 2) using 1; ring
  have hd₃ : deriv raw₃ = fun y ↦ (beta ^ 2) ^ 2 * raw₀ y := funext fun y ↦ HasDerivAt.deriv <| by
    convert ((((hlin y).cos).const_mul (-Real.sinh x)).sub
      (((hlin y).cosh).const_mul (Real.sin x))).const_mul (beta ^ 3) using 1
    dsimp [raw₀]; ring
  have hit₂ : iteratedDeriv 2 raw₀ = raw₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd₀, hd₁]
  have hit₄ : iteratedDeriv 4 raw₀ = fun y ↦ (beta ^ 2) ^ 2 * raw₀ y := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, show (3 : ℕ) = 2 + 1 from rfl,
      iteratedDeriv_succ, hit₂, hd₂, hd₃]
  have hraw_cd : ContDiff ℝ 4 raw₀ := by dsimp [raw₀]; fun_prop
  let y₀ : ℝ := l * (Real.pi / (2 * x))
  have hy₀_mem : y₀ ∈ Icc 0 l := ⟨by positivity,
    mul_le_of_le_one_right hl.le ((div_le_one (by positivity)).mpr (by linarith))⟩
  have hby₀ : beta * y₀ = Real.pi / 2 := by dsimp [beta, y₀]; field_simp [hl.ne', hx_pos.ne']
  have hraw_y₀ : 0 < raw₀ y₀ := by
    dsimp [raw₀]; rw [hby₀, Real.sin_pi_div_two]
    have hlt_sinh : Real.sinh (Real.pi / 2) < Real.sinh x := Real.sinh_lt_sinh.mpr hx
    have hle_mul : Real.sin x * Real.sinh (Real.pi / 2) ≤ 1 * Real.sinh (Real.pi / 2) :=
      mul_le_mul_of_nonneg_right (Real.sin_le_one x)
        (Real.sinh_pos_iff.mpr (half_pos Real.pi_pos)).le
    linarith
  let N : ℝ := ∫ y in 0..l, (raw₀ y) ^ 2
  have hraw_cont : Continuous raw₀ := hraw_cd.continuous_iteratedDeriv 0 (by norm_num)
  have hN_pos : 0 < N := intervalIntegral.integral_pos hl (hraw_cont.pow 2).continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨y₀, hy₀_mem, sq_pos_of_pos hraw_y₀⟩
  let psi (y : ℝ) : ℝ := (Real.sqrt N)⁻¹ * raw₀ y
  refine ⟨psi, hl, sq_pos_of_pos hbeta_pos, contDiff_const.mul hraw_cd, ?_, ?_, ?_⟩
  · rw [isHingedClamped_iff]
    refine ⟨by simp [psi, raw₀], ?_, by dsimp [psi, raw₀]; rw [hbl]; ring, ?_⟩
    · rw [show psi = fun y ↦ (Real.sqrt N)⁻¹ * raw₀ y from rfl, iteratedDeriv_const_mul_field,
        hit₂]; simp [raw₂]
    · rw [show psi = fun y ↦ (Real.sqrt N)⁻¹ * raw₀ y from rfl, deriv_const_mul_field, hd₀]
      dsimp [raw₁]; rw [hbl, show Real.sinh x * Real.cos x - Real.sin x * Real.cosh x =
        -hingedClampedCharFn x by rw [hingedClampedCharFn_def]; ring, hchar]; ring
  · intro y _
    rw [show psi = fun ξ ↦ (Real.sqrt N)⁻¹ * raw₀ ξ from rfl, iteratedDeriv_const_mul_field, hit₄]
    dsimp [psi, beta]; ring
  · have hsq : (fun y ↦ (psi y) ^ 2) = fun y ↦ N⁻¹ * (raw₀ y) ^ 2 := by
      ext y; dsimp [psi]; rw [mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
    rw [hsq, intervalIntegral.integral_const_mul, inv_mul_cancel₀ hN_pos.ne']

/-- Every beam of positive nondimensional length `0 < l` possesses a `C^4` normalized hinged-clamped
fundamental eigenmode `psi` with strictly positive natural frequency `omega > 0`. -/
theorem exists_hingedClamped_eigenmode {l : ℝ} (hl : 0 < l) :
    ∃ omega > 0, ∃ psi : ℝ → ℝ, IsBeamEigenmode l omega psi := by
  obtain ⟨x₁, ⟨hx₁_gt, -⟩, hchar⟩ := exists_root_hingedClampedCharFn
  obtain ⟨psi, hpsi⟩ := exists_eigenmode_of_charRoot hl (by linarith [Real.pi_pos]) hchar
  exact ⟨(x₁ / l) ^ 2, hpsi.2.1, psi, hpsi⟩

/-- Every beam of positive nondimensional length `0 < l` admits at least two distinct `L^2`-
orthonormal `C^4` hinged-clamped eigenmodes (`Fin 2`) with `0 < omega 0 < omega 1`. -/
theorem exists_two_hingedClamped_eigenmodes {l : ℝ} (hl : 0 < l) :
    ∃ (omega : Fin 2 → ℝ) (psi : Fin 2 → ℝ → ℝ),
      0 < omega 0 ∧ omega 0 < omega 1 ∧ (∀ i, IsBeamEigenmode l (omega i) (psi i)) ∧
      ∀ j i, (∫ y in 0..l, psi j y * psi i y) = if j = i then 1 else 0 := by
  obtain ⟨⟨x₁, ⟨hx₁_gt, hx₁_lt⟩, hchar₁⟩, ⟨x₂, ⟨hx₂_gt, -⟩, hchar₂⟩⟩ :=
    exists_two_roots_hingedClampedCharFn
  obtain ⟨psi₁, hpsi₁⟩ := exists_eigenmode_of_charRoot hl (by linarith [Real.pi_pos]) hchar₁
  obtain ⟨psi₂, hpsi₂⟩ := exists_eigenmode_of_charRoot hl (by linarith [Real.pi_pos]) hchar₂
  have hx_lt : x₁ / l < x₂ / l := div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hl
  have hlt_sq : (x₁ / l) ^ 2 < (x₂ / l) ^ 2 :=
    pow_lt_pow_left₀ hx_lt (div_pos (lt_trans Real.pi_pos hx₁_gt) hl).le (by decide)
  let omega : Fin 2 → ℝ := ![(x₁ / l) ^ 2, (x₂ / l) ^ 2]
  let psi : Fin 2 → ℝ → ℝ := ![psi₁, psi₂]
  have hmode : ∀ i : Fin 2, IsBeamEigenmode l (omega i) (psi i) := fun i ↦ by
    fin_cases i <;> [exact hpsi₁; exact hpsi₂]
  refine ⟨omega, psi, hpsi₁.2.1, hlt_sq, hmode, fun j i ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa [← sq] using (hmode j).2.2.2.2.2
  · simp only [hji, ↓reduceIte]
    exact eigenmode_orthogonal_of_ne (hmode j) (hmode i) fun heq ↦ by
      fin_cases j <;> fin_cases i <;> simp_all [omega]

/-- Two-mode (`Fin 2`, `N = 4` phase-space) hinged-clamped prismatic beam witness on `l = 17 / 10`
(`eps = 10⁻¹ ^ 4`, `slendernessSq = 10⁻¹ ^ 4`, `c = 200`, `mu = 1`, `Omega = 1`, `z 0 = ![1, 0]`)
with distinct positive eigenfrequencies `omega 0 < omega 1`, satisfying the exact Galerkin PDE
projection and repaired `- eps * ∑ i, p_a * z_i * a_{ji}` modal equations while refuting the
opposite-sign `+ eps * ∑ i, p_a * z_i * a_{ji}` modal equation. -/
theorem prismatic_beam_axial_sign_counterexample :
    let l : ℝ := 17 / 10
    let slendernessSq : ℝ := (10⁻¹ : ℝ) ^ 4
    let eps : ℝ := (10⁻¹ : ℝ) ^ 4
    let c : ℝ := 200
    let mu : ℝ := 1
    let Omega : ℝ := 1
    let p_a : ℝ → ℝ := beamHarmonicAxialLoad mu Omega
    ∃ (omega : Fin 2 → ℝ) (psi : Fin 2 → ℝ → ℝ) (z dz : ℝ → Fin 2 → ℝ) (ddz : Fin 2 → ℝ),
      omega 0 < omega 1 ∧ (∀ i, IsBeamEigenmode l (omega i) (psi i)) ∧
      (∀ j i, (∫ y in 0..l, psi j y * psi i y) = if j = i then 1 else 0) ∧
      beamAxialCoeff l (psi 0) (psi 0) < 0 ∧
      (∀ τ, HasDerivAt z (dz τ) τ) ∧ HasDerivAt dz ddz 0 ∧ z 0 = ![1, 0] ∧
      (∀ j, (∫ y in 0..l, psi j y *
        beamPdeResidual slendernessSq l eps c p_a (beamModalField psi z) y 0) = 0) ∧
      (∀ j, (omega j) ^ 2 * z 0 j + ddz j + 2 * c * eps * dz 0 j =
        (∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
            z 0 i * z 0 k * z 0 s) -
          eps * ∑ i, p_a 0 * z 0 i * beamAxialCoeff l (psi j) (psi i)) ∧
      (omega 0) ^ 2 * z 0 0 + ddz 0 + 2 * c * eps * dz 0 0 ≠
        (∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi 0) (psi i) (psi k) (psi s) *
            z 0 i * z 0 k * z 0 s) +
          eps * ∑ i, p_a 0 * z 0 i * beamAxialCoeff l (psi 0) (psi i) := by
  intro l slendernessSq eps c mu Omega p_a
  obtain ⟨omega, psi, -, hom_lt, hmode, horth⟩ :=
    exists_two_hingedClamped_eigenmodes (l := l) (by norm_num [l])
  have ha_neg : beamAxialCoeff l (psi 0) (psi 0) < 0 := beamAxialCoeff_diag_neg (hmode 0)
  let z₀ : Fin 2 → ℝ := ![1, 0]
  let acc (j : Fin 2) : ℝ :=
    (∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
        z₀ i * z₀ k * z₀ s) -
      eps * (∑ i, p_a 0 * z₀ i * beamAxialCoeff l (psi j) (psi i)) - (omega j) ^ 2 * z₀ j
  let z (τ : ℝ) : Fin 2 → ℝ := fun j ↦ z₀ j + (acc j / 2) * τ ^ 2
  let dz (τ : ℝ) : Fin 2 → ℝ := fun j ↦ acc j * τ
  let ddz : Fin 2 → ℝ := acc
  have hz : ∀ τ, HasDerivAt z (dz τ) τ := fun τ ↦ hasDerivAt_pi.mpr fun j ↦ by
    convert (hasDerivAt_const τ (z₀ j)).add
      ((hasDerivAt_pow 2 τ).const_mul (acc j / 2)) using 1; ring
  have hdz : HasDerivAt dz ddz 0 := hasDerivAt_pi.mpr fun j ↦ by
    simpa [ddz] using (hasDerivAt_id (0 : ℝ)).const_mul (acc j)
  have hz0 : z 0 = ![1, 0] := by ext j; fin_cases j <;> simp [z, z₀]
  have hrep : ∀ j : Fin 2, (omega j) ^ 2 * z 0 j + ddz j + 2 * c * eps * dz 0 j =
      (∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi j) (psi i) (psi k) (psi s) *
          z 0 i * z 0 k * z 0 s) -
        eps * ∑ i, p_a 0 * z 0 i * beamAxialCoeff l (psi j) (psi i) := fun j ↦ by
    rw [hz0]; change (omega j) ^ 2 * z₀ j + acc j + 2 * c * eps * (acc j * 0) = _
    dsimp [acc]; ring
  have hpde : ∀ j : Fin 2, (∫ y in 0..l, psi j y *
      beamPdeResidual slendernessSq l eps c p_a (beamModalField psi z) y 0) = 0 := fun j ↦
    (galerkin_projection_beamPdeResidual_iff slendernessSq l eps c p_a hmode horth hz hdz j).mpr
      (hrep j)
  have hviol : (omega 0) ^ 2 * z 0 0 + ddz 0 + 2 * c * eps * dz 0 0 ≠
      (∑ i, ∑ k, ∑ s, eps * beamCubicCoeff slendernessSq l (psi 0) (psi i) (psi k) (psi s) *
          z 0 i * z 0 k * z 0 s) +
        eps * ∑ i, p_a 0 * z 0 i * beamAxialCoeff l (psi 0) (psi i) := by
    rw [hrep 0, hz0]
    have hsum_ax : (∑ i : Fin 2, p_a 0 * (![1, 0] : Fin 2 → ℝ) i *
        beamAxialCoeff l (psi 0) (psi i)) = beamAxialCoeff l (psi 0) (psi 0) := by
      simp [Fin.sum_univ_two, p_a, beamHarmonicAxialLoad_def, mu, Omega]
    rw [hsum_ax]
    have hprod : eps * beamAxialCoeff l (psi 0) (psi 0) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) ha_neg
    intro heq
    linarith
  exact ⟨omega, psi, z, dz, ddz, hom_lt, hmode, horth, ha_neg, hz, hdz, hz0, hpde, hrep, hviol⟩

end Papers.arxiv_2307_10240
