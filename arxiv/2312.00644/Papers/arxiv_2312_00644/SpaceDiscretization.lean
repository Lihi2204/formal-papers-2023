module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Ergys Çokaj, Andrea Leone,
   Sigrid Leyendecker, Davide Murari, Brynjulf Owren, Rodrigo T. Sato Martín de Almagro, and
   Martina Stavole, "Neural networks for the approximation of Euler's elastica", arXiv:2312.00644
   (v2), https://arxiv.org/abs/2312.00644. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00644.ContinuousModel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spatial Discretization of Planar Euler's Elastica: Hermite Curvature, Action, and DEL

Spatial discretization of the constrained planar Euler's elastica model from Subsections 2.1 and 2.2
of Celledoni et al., *"Neural networks for the approximation of Euler's elastica"*
(`arXiv:2312.00644v2`).

## Main declarations

* `EulerElastica.discreteCurvMinus`, `EulerElastica.discreteCurvPlus`,
  `EulerElastica.cubicHermite`, `EulerElastica.hasDerivAt_cubicHermite`,
  `EulerElastica.deriv_deriv_cubicHermite`, `EulerElastica.exists_discreteCurv_discontinuity`,
  `EulerElastica.discreteCurvMinus_cubicPoly`, `EulerElastica.discreteCurvPlus_cubicPoly`,
  `EulerElastica.discreteCurvMinus_norm_sub_iteratedDerivWithin_le`,
  `EulerElastica.discreteCurvPlus_norm_sub_iteratedDerivWithin_le`,
  `EulerElastica.discreteCurvMinus_norm_sub_deriv_le`,
  `EulerElastica.discreteCurvPlus_norm_sub_deriv_le`: piecewise-linear curvature approximations,
  cubic Hermite interpolation, inter-panel discontinuity witness, cubic exactness, and `O(h²)`
  Taylor consistency bounds.
* `EulerElastica.discreteAugmentedLagrangian`, `EulerElastica.discreteAction`,
  `EulerElastica.discreteAction_eq_of_norm_dq_eq_one`,
  `EulerElastica.discreteAction_nonneg_of_norm_dq_eq_one`,
  `EulerElastica.discreteAction_eq_of_eq_interior_lam`: trapezoidal discrete augmented Lagrangian,
  discrete action, unit-tangent bending-energy reduction, and boundary-multiplier invariance.
* `EulerElastica.delGrad1`–`EulerElastica.delGrad4`, `EulerElastica.delD1`–`EulerElastica.delD6`,
  `EulerElastica.IsDiscreteBeamEL`, `EulerElastica.isDiscreteBeamEL_iff_grad`,
  `EulerElastica.IsDiscreteBeamEL.norm_dq_eq_one`, `EulerElastica.IsInteriorVariation`,
  `EulerElastica.hasDerivAt_discreteAction`,
  `EulerElastica.hasDerivAt_discreteAction_of_isInteriorVariation`,
  `EulerElastica.stationary_discreteAction_iff_isDiscreteBeamEL`,
  `EulerElastica.stationary_discreteAction_iff_isDiscreteBeamEL_of_unitBoundary`,
  `EulerElastica.isDiscreteBeamEL_of_isLocalMinOn`: partial gradients and Fréchet derivatives,
  discrete Euler-Lagrange equations, interior inextensibility, discrete first variation, Discrete
  Hamilton's Principle (`iff`), and necessity for local minimizers.
* `EulerElastica.isDiscreteBeamEL_lineElastica`,
  `EulerElastica.isMinOn_discreteAction_lineElastica`, `EulerElastica.curvedTwoPanelQ`,
  `EulerElastica.curvedTwoPanelDQ`, `EulerElastica.curvedTwoPanelLam`,
  `EulerElastica.isDiscreteBeamEL_curvedTwoPanel`,
  `EulerElastica.discreteAction_curvedTwoPanel_pos`,
  `EulerElastica.exists_curved_discrete_elastica`,
  `EulerElastica.exists_curved_discrete_elastica_paper_params`: straight-line equilibrium/minimum
  and explicit curved 3-node discrete elastica equilibria (general and `EI = 10, L = 3.3, d = 3`).

## Source correspondence

From `mainV2.tex` (`arXiv:2312.00644v2`):
`\label{eqsdiscrete}` (lines 197–218), `\label{eq:discrete_action}` (Eq. 6, lines 219–224),
`\label{eq:DEL_beam}` (Eq. 7, lines 225–236), `\label{subsec:bifurcation}` (lines 238–247).

-/

public section

open Filter Set
open scoped EuclideanSpace InnerProductSpace Real Topology

namespace Papers.arxiv_2312_00644

/-! ### Section 1: Piecewise-Linear Curvature and Cubic Hermite Interpolation -/

section HermiteAndCurvature

/-- Left-endpoint piecewise-linear curvature `(q''_k)^-` on `[s_k, s_{k+1}]` of step `h`. -/
noncomputable def discreteCurvMinus (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / h ^ 2) • (h • ((-2 : ℝ) • dq1 - (4 : ℝ) • dq0) + (6 : ℝ) • (q1 - q0))

theorem discreteCurvMinus_def (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvMinus h q0 dq0 q1 dq1 =
      (1 / h ^ 2) • (h • ((-2 : ℝ) • dq1 - (4 : ℝ) • dq0) + (6 : ℝ) • (q1 - q0)) := by rfl

@[simp, grind =]
theorem discreteCurvMinus_apply (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    discreteCurvMinus h q0 dq0 q1 dq1 i =
      (1 / h ^ 2) * (h * (-2 * dq1 i - 4 * dq0 i) + 6 * (q1 i - q0 i)) := by rfl

@[simp, grind =]
theorem discreteCurvMinus_zero (h : ℝ) : discreteCurvMinus h 0 0 0 0 = 0 := by ext i; simp

@[simp]
theorem discreteCurvMinus_zero_step (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvMinus 0 q0 dq0 q1 dq1 = 0 := by ext i; simp

/-- Additivity of `discreteCurvMinus h` in the four nodal jet arguments `(q0, dq0, q1, dq1)`. -/
theorem discreteCurvMinus_add (h : ℝ) (q0 dq0 q1 dq1 r0 dr0 r1 dr1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvMinus h (q0 + r0) (dq0 + dr0) (q1 + r1) (dq1 + dr1) = discreteCurvMinus h q0 dq0
      q1 dq1 + discreteCurvMinus h r0 dr0 r1 dr1 := by
  ext i; simp only [discreteCurvMinus_apply, PiLp.add_apply]; ring

/-- Homogeneity of `discreteCurvMinus h` under simultaneous real scalar multiplication. -/
theorem discreteCurvMinus_smul (h c : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvMinus h (c • q0) (c • dq0) (c • q1) (c • dq1) = c • discreteCurvMinus h q0 dq0
      q1 dq1 := by ext i; simp only [discreteCurvMinus_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Right-endpoint piecewise-linear curvature `(q''_{k+1})^+` on `[s_k, s_{k+1}]` of step `h`. -/
noncomputable def discreteCurvPlus (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / h ^ 2) • (h • ((4 : ℝ) • dq1 + (2 : ℝ) • dq0) - (6 : ℝ) • (q1 - q0))

theorem discreteCurvPlus_def (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvPlus h q0 dq0 q1 dq1 =
      (1 / h ^ 2) • (h • ((4 : ℝ) • dq1 + (2 : ℝ) • dq0) - (6 : ℝ) • (q1 - q0)) := by rfl

@[simp, grind =]
theorem discreteCurvPlus_apply (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    discreteCurvPlus h q0 dq0 q1 dq1 i =
      (1 / h ^ 2) * (h * (4 * dq1 i + 2 * dq0 i) - 6 * (q1 i - q0 i)) := by rfl

@[simp, grind =]
theorem discreteCurvPlus_zero (h : ℝ) : discreteCurvPlus h 0 0 0 0 = 0 := by ext i; simp

@[simp]
theorem discreteCurvPlus_zero_step (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvPlus 0 q0 dq0 q1 dq1 = 0 := by ext i; simp

/-- Additivity of `discreteCurvPlus h` in the four nodal jet arguments `(q0, dq0, q1, dq1)`. -/
theorem discreteCurvPlus_add (h : ℝ) (q0 dq0 q1 dq1 r0 dr0 r1 dr1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvPlus h (q0 + r0) (dq0 + dr0) (q1 + r1) (dq1 + dr1) = discreteCurvPlus h q0 dq0 q1
      dq1 + discreteCurvPlus h r0 dr0 r1 dr1 := by
  ext i; simp only [discreteCurvPlus_apply, PiLp.add_apply]; ring

/-- Homogeneity of `discreteCurvPlus h` under simultaneous real scalar multiplication. -/
theorem discreteCurvPlus_smul (h c : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    discreteCurvPlus h (c • q0) (c • dq0) (c • q1) (c • dq1) = c • discreteCurvPlus h q0 dq0 q1
      dq1 := by ext i; simp only [discreteCurvPlus_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Vector-valued cubic Hermite interpolant on `[0, h]` matching `(q0, dq0)` and `(q1, dq1)`. -/
noncomputable def cubicHermite (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let τ := s / h
  (2 * τ ^ 3 - 3 * τ ^ 2 + 1) • q0 + (τ ^ 3 - 2 * τ ^ 2 + τ) • (h • dq0) +
    (-2 * τ ^ 3 + 3 * τ ^ 2) • q1 + (τ ^ 3 - τ ^ 2) • (h • dq1)

theorem cubicHermite_def (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    cubicHermite h q0 dq0 q1 dq1 s = (2 * (s / h) ^ 3 - 3 * (s / h) ^ 2 + 1) • q0 +
      ((s / h) ^ 3 - 2 * (s / h) ^ 2 + (s / h)) • (h • dq0) +
      (-2 * (s / h) ^ 3 + 3 * (s / h) ^ 2) • q1 + ((s / h) ^ 3 - (s / h) ^ 2) • (h • dq1) := by
  rfl

@[simp, grind =]
theorem cubicHermite_apply (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (i : Fin 2) :
    cubicHermite h q0 dq0 q1 dq1 s i = (2 * (s / h) ^ 3 - 3 * (s / h) ^ 2 + 1) * q0 i +
      ((s / h) ^ 3 - 2 * (s / h) ^ 2 + (s / h)) * (h * dq0 i) +
      (-2 * (s / h) ^ 3 + 3 * (s / h) ^ 2) * q1 i +
      ((s / h) ^ 3 - (s / h) ^ 2) * (h * dq1 i) := by rfl

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`) of `cubicHermite` on `ℝ`. -/
theorem contDiff_cubicHermite {n : WithTop ℕ∞} (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (cubicHermite h q0 dq0 q1 dq1) := by
  rw [show cubicHermite h q0 dq0 q1 dq1 = fun s ↦
      (2 * (s / h) ^ 3 - 3 * (s / h) ^ 2 + 1) • q0 +
        ((s / h) ^ 3 - 2 * (s / h) ^ 2 + (s / h)) • (h • dq0) +
        (-2 * (s / h) ^ 3 + 3 * (s / h) ^ 2) • q1 +
        ((s / h) ^ 3 - (s / h) ^ 2) • (h • dq1) from funext (cubicHermite_def h q0 dq0 q1 dq1)]
  have hτ : ContDiff ℝ n (fun s : ℝ ↦ s / h) := contDiff_id.div_const h
  fun_prop

/-- Left-endpoint value `cubicHermite h q0 dq0 q1 dq1 0 = q0`. -/
@[simp]
theorem cubicHermite_zero (h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    cubicHermite h q0 dq0 q1 dq1 0 = q0 := by ext i; simp

/-- Right-endpoint value `cubicHermite h q0 dq0 q1 dq1 h = q1` for `h ≠ 0`. -/
theorem cubicHermite_step {h : ℝ} (hh : h ≠ 0) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    cubicHermite h q0 dq0 q1 dq1 h = q1 := by ext i; simp [div_self hh]; ring

/-- Exact first-derivative formula for `cubicHermite` at every `s : ℝ` when `h ≠ 0`. -/
theorem hasDerivAt_cubicHermite {h : ℝ} (hh : h ≠ 0)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (cubicHermite h q0 dq0 q1 dq1)
      (((6 * (s / h) ^ 2 - 6 * (s / h)) / h) • q0 +
        (3 * (s / h) ^ 2 - 4 * (s / h) + 1) • dq0 +
        ((-6 * (s / h) ^ 2 + 6 * (s / h)) / h) • q1 +
        (3 * (s / h) ^ 2 - 2 * (s / h)) • dq1) s := by
  have hτ : HasDerivAt (fun t : ℝ ↦ t / h) (1 / h) s := by
    simpa [one_div] using (hasDerivAt_id s).div_const h
  have hτ2 : HasDerivAt (fun t : ℝ ↦ (t / h) ^ 2) (2 * (s / h) ^ 1 * (1 / h)) s := hτ.pow 2
  have hτ3 : HasDerivAt (fun t : ℝ ↦ (t / h) ^ 3) (3 * (s / h) ^ 2 * (1 / h)) s := hτ.pow 3
  have hsum := ((((((hτ3.const_mul 2).sub (hτ2.const_mul 3)).add (hasDerivAt_const s 1)).smul_const
    q0).add (((hτ3.sub (hτ2.const_mul 2)).add hτ).smul_const (h • dq0))).add
    (((hτ3.const_mul (-2)).add (hτ2.const_mul 3)).smul_const q1)).add
    ((hτ3.sub hτ2).smul_const (h • dq1))
  rw [show cubicHermite h q0 dq0 q1 dq1 = fun t ↦
      (2 * (t / h) ^ 3 - 3 * (t / h) ^ 2 + 1) • q0 +
        ((t / h) ^ 3 - 2 * (t / h) ^ 2 + (t / h)) • (h • dq0) +
        (-2 * (t / h) ^ 3 + 3 * (t / h) ^ 2) • q1 +
        ((t / h) ^ 3 - (t / h) ^ 2) • (h • dq1) from funext (cubicHermite_def h q0 dq0 q1 dq1)]
  convert hsum using 1
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_one]; field_simp [hh]; ring

/-- Left-endpoint tangent matching `deriv (cubicHermite h q0 dq0 q1 dq1) 0 = dq0` for `h ≠ 0`. -/
theorem deriv_cubicHermite_zero {h : ℝ} (hh : h ≠ 0) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    deriv (cubicHermite h q0 dq0 q1 dq1) 0 = dq0 := by
  rw [(hasDerivAt_cubicHermite hh q0 dq0 q1 dq1 0).deriv]; ext i; simp

/-- Right-endpoint tangent matching `deriv (cubicHermite h q0 dq0 q1 dq1) h = dq1` for `h ≠ 0`. -/
theorem deriv_cubicHermite_step {h : ℝ} (hh : h ≠ 0) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    deriv (cubicHermite h q0 dq0 q1 dq1) h = dq1 := by
  rw [(hasDerivAt_cubicHermite hh q0 dq0 q1 dq1 h).deriv]; ext i; simp [div_self hh]; ring

/-- Exact affine-linear second derivative of `cubicHermite` when `h ≠ 0`. -/
theorem hasDerivAt_deriv_cubicHermite {h : ℝ} (hh : h ≠ 0)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (deriv (cubicHermite h q0 dq0 q1 dq1))
      ((1 - s / h) • discreteCurvMinus h q0 dq0 q1 dq1 +
        (s / h) • discreteCurvPlus h q0 dq0 q1 dq1) s := by
  rw [show deriv (cubicHermite h q0 dq0 q1 dq1) = fun t ↦
      ((6 * (t / h) ^ 2 - 6 * (t / h)) / h) • q0 + (3 * (t / h) ^ 2 - 4 * (t / h) + 1) • dq0 +
        ((-6 * (t / h) ^ 2 + 6 * (t / h)) / h) • q1 + (3 * (t / h) ^ 2 - 2 * (t / h)) • dq1 from
    funext fun t ↦ (hasDerivAt_cubicHermite hh q0 dq0 q1 dq1 t).deriv]
  have hτ : HasDerivAt (fun t : ℝ ↦ t / h) (1 / h) s := by
    simpa [one_div] using (hasDerivAt_id s).div_const h
  have hτ2 : HasDerivAt (fun t : ℝ ↦ (t / h) ^ 2) (2 * (s / h) ^ 1 * (1 / h)) s := hτ.pow 2
  have hsum := (((((((hτ2.const_mul 6).sub (hτ.const_mul 6)).div_const h).smul_const q0).add
    ((((hτ2.const_mul 3).sub (hτ.const_mul 4)).add (hasDerivAt_const s 1)).smul_const dq0)).add
    ((((hτ2.const_mul (-6)).add (hτ.const_mul 6)).div_const h).smul_const q1)).add
    (((hτ2.const_mul 3).sub (hτ.const_mul 2)).smul_const dq1))
  convert hsum using 1
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_one,
    discreteCurvMinus_apply, discreteCurvPlus_apply]; field_simp [hh]; ring

/-- Pointwise affine-linear formula for the second derivative of `cubicHermite` (`h ≠ 0`). -/
theorem deriv_deriv_cubicHermite {h : ℝ} (hh : h ≠ 0)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    deriv (deriv (cubicHermite h q0 dq0 q1 dq1)) s =
      (1 - s / h) • discreteCurvMinus h q0 dq0 q1 dq1 +
        (s / h) • discreteCurvPlus h q0 dq0 q1 dq1 :=
  (hasDerivAt_deriv_cubicHermite hh q0 dq0 q1 dq1 s).deriv

/-- Left-endpoint second derivative of `cubicHermite` equals `discreteCurvMinus` (`h ≠ 0`). -/
theorem deriv_deriv_cubicHermite_zero {h : ℝ} (hh : h ≠ 0)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (cubicHermite h q0 dq0 q1 dq1)) 0 = discreteCurvMinus h q0 dq0 q1 dq1 := by
  rw [deriv_deriv_cubicHermite hh, zero_div, sub_zero, one_smul, zero_smul, add_zero]

/-- Right-endpoint second derivative of `cubicHermite` equals `discreteCurvPlus` (`h ≠ 0`). -/
theorem deriv_deriv_cubicHermite_step {h : ℝ} (hh : h ≠ 0)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (cubicHermite h q0 dq0 q1 dq1)) h = discreteCurvPlus h q0 dq0 q1 dq1 := by
  rw [deriv_deriv_cubicHermite hh, div_self hh, sub_self, zero_smul, one_smul, zero_add]

/-- Inter-panel curvature discontinuity witness: for any `h ≠ 0`, there is a 3-node unit-tangent
trajectory `(q, dq)` with `discreteCurvPlus ≠ discreteCurvMinus` across the interior node. -/
theorem exists_discreteCurv_discontinuity {h : ℝ} (hh : h ≠ 0) :
    ∃ (q dq : Fin 3 → EuclideanSpace ℝ (Fin 2)), (∀ k : Fin 3, ‖dq k‖ = 1) ∧
      discreteCurvPlus h (q 0) (dq 0) (q 1) (dq 1) ≠
        discreteCurvMinus h (q 1) (dq 1) (q 2) (dq 2) := by
  refine ⟨fun _ ↦ 0, ![unitDir 0, unitDir (Real.pi / 2), unitDir 0], fun k ↦ ?_, fun heq ↦ ?_⟩
  · fin_cases k <;> simp
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [discreteCurvPlus_apply, discreteCurvMinus_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply, unitDir_apply_zero, Real.cos_zero,
      Real.cos_pi_div_two, sub_self, mul_zero, sub_zero, add_zero] at h0
    have h4 : (4 : ℝ) / h = 0 := by
      have : (1 / h ^ 2) * (h * 2) - (1 / h ^ 2) * (h * (-2)) = (4 : ℝ) / h := by
        field_simp [hh]; ring
      linarith
    exact (div_ne_zero (by norm_num) hh) h4

private lemma deriv_cubicPoly_eq (c0 c1 c2 c3 : EuclideanSpace ℝ (Fin 2)) :
    let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c0 + t • c1 + t ^ 2 • c2 + t ^ 3 • c3
    (∀ t : ℝ, deriv p t = c1 + (2 * t) • c2 + (3 * t ^ 2) • c3) ∧
      (∀ t : ℝ, deriv (deriv p) t = (2 : ℝ) • c2 + (6 * t) • c3) := by
  intro p
  have hp1 : ∀ t : ℝ, HasDerivAt p (c1 + (2 * t) • c2 + (3 * t ^ 2) • c3) t := fun t ↦
    ((((hasDerivAt_const t c0).add ((hasDerivAt_id t).smul_const c1)).add
      ((hasDerivAt_pow 2 t).smul_const c2)).add ((hasDerivAt_pow 3 t).smul_const c3)).congr_deriv
      (by ext i; simp [pow_succ])
  have hdp : deriv p = fun t ↦ c1 + (2 * t) • c2 + (3 * t ^ 2) • c3 :=
    funext fun t ↦ (hp1 t).deriv
  refine ⟨fun t ↦ (hp1 t).deriv, fun t ↦ ?_⟩
  rw [hdp]
  exact (((hasDerivAt_const t c1).add (((hasDerivAt_id t).const_mul 2).smul_const c2)).add
    (((hasDerivAt_pow 2 t).const_mul 3).smul_const c3)).congr_deriv (by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring)
    |>.deriv

/-- Exactness of `discreteCurvMinus` on vector cubic polynomials (`h ≠ 0`). -/
theorem discreteCurvMinus_cubicPoly {h : ℝ} (hh : h ≠ 0)
    (c0 c1 c2 c3 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c0 + t • c1 + t ^ 2 • c2 + t ^ 3 • c3
    discreteCurvMinus h (p s) (deriv p s) (p (s + h)) (deriv p (s + h)) = deriv (deriv p) s := by
  intro p; obtain ⟨hd1, hd2⟩ := deriv_cubicPoly_eq c0 c1 c2 c3; rw [hd2 s, hd1 s, hd1 (s + h)]
  ext i; simp only [discreteCurvMinus_apply, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hh]; ring

/-- Exactness of `discreteCurvPlus` on vector cubic polynomials (`h ≠ 0`). -/
theorem discreteCurvPlus_cubicPoly {h : ℝ} (hh : h ≠ 0)
    (c0 c1 c2 c3 : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c0 + t • c1 + t ^ 2 • c2 + t ^ 3 • c3
    discreteCurvPlus h (p s) (deriv p s) (p (s + h)) (deriv p (s + h)) =
      deriv (deriv p) (s + h) := by
  intro p; obtain ⟨hd1, hd2⟩ := deriv_cubicPoly_eq c0 c1 c2 c3; rw [hd2 (s + h), hd1 s, hd1 (s + h)]
  ext i; simp only [discreteCurvPlus_apply, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hh]; ring

private lemma iteratedDerivWithin_shift_eq {f : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (j k : ℕ) :
    iteratedDerivWithin j (iteratedDerivWithin k f I) I = iteratedDerivWithin (j + k) f I := by
  induction j with
  | zero => simp [iteratedDerivWithin_zero]
  | succ j ih =>
    rw [iteratedDerivWithin_succ, ih, ← iteratedDerivWithin_succ, show j + 1 + k = j + k + 1 by
      omega]

private lemma contDiffOn_iteratedDerivWithin {f : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    {m k : ℕ} (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ (m + k : ℕ) f I) :
    ContDiffOn ℝ (m : ℕ) (iteratedDerivWithin k f I) I := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI] at hf ⊢
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;> rw [iteratedDerivWithin_shift_eq]
  · exact hf.1 (j + k) (by omega)
  · exact hf.2 (j + k) (by omega)

private lemma taylorWithinEval_step (f : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s h : ℝ) :
    taylorWithinEval f 3 I s (s + h) =
        f s + h • iteratedDerivWithin 1 f I s + ((2 : ℝ)⁻¹ * h ^ 2) • iteratedDerivWithin 2 f I s +
          ((6 : ℝ)⁻¹ * h ^ 3) • iteratedDerivWithin 3 f I s ∧
      taylorWithinEval f 2 I s (s + h) =
        f s + h • iteratedDerivWithin 1 f I s +
          ((2 : ℝ)⁻¹ * h ^ 2) • iteratedDerivWithin 2 f I s ∧
      taylorWithinEval f 1 I s (s + h) = f s + h • iteratedDerivWithin 1 f I s := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [taylorWithinEval_succ, taylor_within_zero_eval, add_sub_cancel_left]
    norm_num [Nat.factorial]

private lemma discreteCurv_taylor_est {q : ℝ → EuclideanSpace ℝ (Fin 2)} {s h M4 : ℝ}
    (hh : 0 < h) (hq : ContDiffOn ℝ 4 q (Set.Icc s (s + h)))
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDerivWithin 4 q (Set.Icc s (s + h)) t‖ ≤ M4) :
    let I := Set.Icc s (s + h)
    ∃ r0 r1 r2 : EuclideanSpace ℝ (Fin 2),
      (discreteCurvMinus h (q s) (iteratedDerivWithin 1 q I s) (q (s + h))
          (iteratedDerivWithin 1 q I (s + h)) - iteratedDerivWithin 2 q I s =
        (6 / h ^ 2) • r0 - (2 / h) • r1) ∧
      (discreteCurvPlus h (q s) (iteratedDerivWithin 1 q I s) (q (s + h))
          (iteratedDerivWithin 1 q I (s + h)) - iteratedDerivWithin 2 q I (s + h) =
        (4 / h) • r1 - (6 / h ^ 2) • r0 - r2) ∧
      ‖r0‖ ≤ M4 * h ^ 4 / 6 ∧ ‖r1‖ ≤ M4 * h ^ 3 / 2 ∧ ‖r2‖ ≤ M4 * h ^ 2 := by
  intro I
  have hx : s + h ∈ I := right_mem_Icc.mpr (by linarith)
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith : s < s + h)
  have hq3 : ContDiffOn ℝ ((3 + 1 : ℕ) : ℕ∞) q I := by exact_mod_cast hq
  have hr0 := taylor_mean_remainder_bound (n := 3) hq3 hx hM4
  rw [(taylorWithinEval_step q I s h).1, add_sub_cancel_left] at hr0
  have hq1 : ContDiffOn ℝ ((2 + 1 : ℕ) : ℕ∞) (iteratedDerivWithin 1 q I) I :=
    contDiffOn_iteratedDerivWithin (m := 3) (k := 1) hu (by exact_mod_cast hq)
  have hr1 := taylor_mean_remainder_bound (n := 2) hq1 hx fun y hy ↦ by
    change ‖iteratedDerivWithin 3 (iteratedDerivWithin 1 q I) I y‖ ≤ M4
    rw [iteratedDerivWithin_shift_eq]; exact hM4 y hy
  rw [(taylorWithinEval_step _ I s h).2.1, add_sub_cancel_left,
    iteratedDerivWithin_shift_eq 1 1, iteratedDerivWithin_shift_eq 2 1] at hr1
  have hq2 : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞) (iteratedDerivWithin 2 q I) I :=
    contDiffOn_iteratedDerivWithin (m := 2) (k := 2) hu (by exact_mod_cast hq)
  have hr2 := taylor_mean_remainder_bound (n := 1) hq2 hx fun y hy ↦ by
    change ‖iteratedDerivWithin 2 (iteratedDerivWithin 2 q I) I y‖ ≤ M4
    rw [iteratedDerivWithin_shift_eq]; exact hM4 y hy
  rw [(taylorWithinEval_step _ I s h).2.2, add_sub_cancel_left,
    iteratedDerivWithin_shift_eq 1 2] at hr2
  refine ⟨_, _, _, ?_, ?_,
    by simpa [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] using hr0,
    by simpa [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] using hr1,
    by simpa using hr2⟩
  · ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      discreteCurvMinus_apply, iteratedDerivWithin_one]; field_simp [hh.ne']; ring
  · ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      discreteCurvPlus_apply, iteratedDerivWithin_one]; field_simp [hh.ne']; ring

/-- Explicit second-order `O(h²)` consistency error bound for `discreteCurvMinus` on
`Set.Icc s (s + h)` using within-interval derivatives (`iteratedDerivWithin`). -/
theorem discreteCurvMinus_norm_sub_iteratedDerivWithin_le {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h M4 : ℝ} (hh : 0 < h) (hq : ContDiffOn ℝ 4 q (Set.Icc s (s + h)))
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDerivWithin 4 q (Set.Icc s (s + h)) t‖ ≤ M4) :
    ‖discreteCurvMinus h (q s) (iteratedDerivWithin 1 q (Set.Icc s (s + h)) s)
        (q (s + h)) (iteratedDerivWithin 1 q (Set.Icc s (s + h)) (s + h)) -
        iteratedDerivWithin 2 q (Set.Icc s (s + h)) s‖ ≤ 2 * M4 * h ^ 2 := by
  obtain ⟨r0, r1, _, hdiff, _, hr0, hr1, _⟩ := discreteCurv_taylor_est hh hq hM4
  have htri : ‖(6 / h ^ 2) • r0 - (2 / h) • r1‖ ≤ (6 / h ^ 2) * ‖r0‖ + (2 / h) * ‖r1‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have hb0 : (6 / h ^ 2) * ‖r0‖ ≤ M4 * h ^ 2 :=
    (mul_le_mul_of_nonneg_left hr0 (by positivity)).trans_eq (by field_simp [hh.ne'])
  have hb1 : (2 / h) * ‖r1‖ ≤ M4 * h ^ 2 :=
    (mul_le_mul_of_nonneg_left hr1 (by positivity)).trans_eq (by field_simp [hh.ne'])
  rw [hdiff]; linarith

/-- Explicit second-order `O(h²)` consistency error bound for `discreteCurvPlus` on
`Set.Icc s (s + h)` using within-interval derivatives (`iteratedDerivWithin`). -/
theorem discreteCurvPlus_norm_sub_iteratedDerivWithin_le {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h M4 : ℝ} (hh : 0 < h) (hq : ContDiffOn ℝ 4 q (Set.Icc s (s + h)))
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDerivWithin 4 q (Set.Icc s (s + h)) t‖ ≤ M4) :
    ‖discreteCurvPlus h (q s) (iteratedDerivWithin 1 q (Set.Icc s (s + h)) s)
        (q (s + h)) (iteratedDerivWithin 1 q (Set.Icc s (s + h)) (s + h)) -
        iteratedDerivWithin 2 q (Set.Icc s (s + h)) (s + h)‖ ≤ 4 * M4 * h ^ 2 := by
  obtain ⟨r0, r1, r2, _, hdiff, hr0, hr1, hr2⟩ := discreteCurv_taylor_est hh hq hM4
  have htri : ‖(4 / h) • r1 - (6 / h ^ 2) • r0 - r2‖ ≤
      (4 / h) * ‖r1‖ + (6 / h ^ 2) * ‖r0‖ + ‖r2‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have hb0 : (6 / h ^ 2) * ‖r0‖ ≤ M4 * h ^ 2 :=
    (mul_le_mul_of_nonneg_left hr0 (by positivity)).trans_eq (by field_simp [hh.ne'])
  have hb1 : (4 / h) * ‖r1‖ ≤ 2 * M4 * h ^ 2 :=
    (mul_le_mul_of_nonneg_left hr1 (by positivity)).trans_eq (by field_simp [hh.ne']; ring)
  rw [hdiff]; linarith

private lemma iteratedDerivWithin_Icc_eq_deriv_and_second {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h : ℝ} (hh : 0 < h) (hqs : ContDiffAt ℝ 2 q s) (hqsh : ContDiffAt ℝ 2 q (s + h)) :
    let I := Set.Icc s (s + h)
    iteratedDerivWithin 1 q I s = deriv q s ∧
      iteratedDerivWithin 1 q I (s + h) = deriv q (s + h) ∧
      iteratedDerivWithin 2 q I s = deriv (deriv q) s ∧
      iteratedDerivWithin 2 q I (s + h) = deriv (deriv q) (s + h) := by
  intro I
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith : s < s + h)
  have hs_mem : s ∈ I := left_mem_Icc.mpr (by linarith)
  have hsh_mem : s + h ∈ I := right_mem_Icc.mpr (by linarith)
  have heq1 : Set.EqOn (derivWithin q I) (deriv q) I := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with hts | hst
    · rw [← hts]; exact (hqs.differentiableAt (by norm_num)).derivWithin (hu s hs_mem)
    · rcases eq_or_lt_of_le ht.2 with hth | hth
      · rw [hth]; exact (hqsh.differentiableAt (by norm_num)).derivWithin (hu (s + h) hsh_mem)
      · exact derivWithin_of_mem_nhds (Icc_mem_nhds hst hth)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_one]; exact heq1 hs_mem
  · rw [iteratedDerivWithin_one]; exact heq1 hsh_mem
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr heq1 (heq1 hs_mem)]
    exact ((hqs.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).derivWithin
      (hu s hs_mem)
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr heq1 (heq1 hsh_mem)]
    exact ((hqsh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).derivWithin
      (hu (s + h) hsh_mem)

/-- Explicit second-order `O(h²)` consistency error bound for `discreteCurvMinus` against
`deriv (deriv q) s` when `q` is `C⁴` on `[s, s + h]` and `C²` at `s`, `s + h`. -/
theorem discreteCurvMinus_norm_sub_deriv_le {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h M4 : ℝ} (hh : 0 < h) (hq : ContDiffOn ℝ 4 q (Set.Icc s (s + h)))
    (hqs : ContDiffAt ℝ 2 q s) (hqsh : ContDiffAt ℝ 2 q (s + h))
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDerivWithin 4 q (Set.Icc s (s + h)) t‖ ≤ M4) :
    ‖discreteCurvMinus h (q s) (deriv q s) (q (s + h)) (deriv q (s + h)) -
        deriv (deriv q) s‖ ≤ 2 * M4 * h ^ 2 := by
  obtain ⟨hd1_s, hd1_sh, hd2_s, _⟩ := iteratedDerivWithin_Icc_eq_deriv_and_second hh hqs hqsh
  rw [← hd1_s, ← hd1_sh, ← hd2_s]; exact discreteCurvMinus_norm_sub_iteratedDerivWithin_le hh hq hM4

/-- Explicit second-order `O(h²)` consistency error bound for `discreteCurvPlus` against
`deriv (deriv q) (s + h)` when `q` is `C⁴` on `[s, s + h]` and `C²` at `s`, `s + h`. -/
theorem discreteCurvPlus_norm_sub_deriv_le {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h M4 : ℝ} (hh : 0 < h) (hq : ContDiffOn ℝ 4 q (Set.Icc s (s + h)))
    (hqs : ContDiffAt ℝ 2 q s) (hqsh : ContDiffAt ℝ 2 q (s + h))
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDerivWithin 4 q (Set.Icc s (s + h)) t‖ ≤ M4) :
    ‖discreteCurvPlus h (q s) (deriv q s) (q (s + h)) (deriv q (s + h)) -
        deriv (deriv q) (s + h)‖ ≤ 4 * M4 * h ^ 2 := by
  obtain ⟨hd1_s, hd1_sh, _, hd2_sh⟩ := iteratedDerivWithin_Icc_eq_deriv_and_second hh hqs hqsh
  rw [← hd1_s, ← hd1_sh, ← hd2_sh]; exact discreteCurvPlus_norm_sub_iteratedDerivWithin_le hh hq hM4

/-- Global `C⁴` specialization of `discreteCurvMinus_norm_sub_deriv_le`. -/
theorem discreteCurvMinus_norm_sub_deriv_le_of_contDiff {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h M4 : ℝ} (hh : 0 < h) (hq : ContDiff ℝ 4 q)
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDeriv 4 q t‖ ≤ M4) :
    ‖discreteCurvMinus h (q s) (deriv q s) (q (s + h)) (deriv q (s + h)) -
        deriv (deriv q) s‖ ≤ 2 * M4 * h ^ 2 := by
  have hu : UniqueDiffOn ℝ (Set.Icc s (s + h)) := uniqueDiffOn_Icc (by linarith : s < s + h)
  refine discreteCurvMinus_norm_sub_deriv_le hh hq.contDiffOn
    (hq.contDiffAt.of_le (by norm_num)) (hq.contDiffAt.of_le (by norm_num)) fun t ht ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hq.contDiffAt ht]; exact hM4 t ht

/-- Global `C⁴` specialization of `discreteCurvPlus_norm_sub_deriv_le`. -/
theorem discreteCurvPlus_norm_sub_deriv_le_of_contDiff {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s h M4 : ℝ} (hh : 0 < h) (hq : ContDiff ℝ 4 q)
    (hM4 : ∀ t ∈ Set.Icc s (s + h), ‖iteratedDeriv 4 q t‖ ≤ M4) :
    ‖discreteCurvPlus h (q s) (deriv q s) (q (s + h)) (deriv q (s + h)) -
        deriv (deriv q) (s + h)‖ ≤ 4 * M4 * h ^ 2 := by
  have hu : UniqueDiffOn ℝ (Set.Icc s (s + h)) := uniqueDiffOn_Icc (by linarith : s < s + h)
  refine discreteCurvPlus_norm_sub_deriv_le hh hq.contDiffOn
    (hq.contDiffAt.of_le (by norm_num)) (hq.contDiffAt.of_le (by norm_num)) fun t ht ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hq.contDiffAt ht]; exact hM4 t ht

end HermiteAndCurvature

/-! ### Section 2: Trapezoidal Discrete Augmented Lagrangian and Discrete Action -/

section DiscreteAction

/-- Trapezoidal discrete augmented Lagrangian `L̃_d` on a panel of step size `h`. -/
noncomputable def discreteAugmentedLagrangian (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) : ℝ :=
  (h / 2) *
    (augmentedLagrangian stiffness q0 dq0 (discreteCurvMinus h q0 dq0 q1 dq1) lam0 +
      augmentedLagrangian stiffness q1 dq1 (discreteCurvPlus h q0 dq0 q1 dq1) lam1)

theorem discreteAugmentedLagrangian_def (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      (h / 2) * (augmentedLagrangian stiffness q0 dq0 (discreteCurvMinus h q0 dq0 q1 dq1) lam0 +
        augmentedLagrangian stiffness q1 dq1 (discreteCurvPlus h q0 dq0 q1 dq1) lam1) := by rfl

@[simp]
theorem discreteAugmentedLagrangian_apply (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      (h / 2) * (augmentedLagrangian stiffness q0 dq0 (discreteCurvMinus h q0 dq0 q1 dq1) lam0 +
        augmentedLagrangian stiffness q1 dq1 (discreteCurvPlus h q0 dq0 q1 dq1) lam1) := by rfl

/-- Discrete action functional `S_d` over `N` uniform panels of step size `stepSize L N`. -/
noncomputable def discreteAction (stiffness L : ℝ) {N : ℕ}
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, discreteAugmentedLagrangian stiffness (stepSize L N)
    (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ)

theorem discreteAction_def (stiffness L : ℝ) {N : ℕ}
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ) :
    discreteAction stiffness L q dq lam = ∑ k : Fin N, discreteAugmentedLagrangian stiffness
      (stepSize L N) (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ)
      (lam k.castSucc) (lam k.succ) := by rfl

/-- Along any unit-tangent trajectory (`∀ k, ‖dq k‖ = 1`), `discreteAction` is independent of
`lam` and equals the trapezoidal discrete bending energy. -/
theorem discreteAction_eq_of_norm_dq_eq_one (stiffness L : ℝ) {N : ℕ}
    {q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} (hunit : ∀ k : Fin (N + 1), ‖dq k‖ = 1)
    (lam : Fin (N + 1) → ℝ) :
    discreteAction stiffness L q dq lam = (stepSize L N / 2) * ∑ k : Fin N,
      (1 / 2) * stiffness *
        (‖discreteCurvMinus (stepSize L N) (q k.castSucc) (dq k.castSucc)
            (q k.succ) (dq k.succ)‖ ^ 2 +
          ‖discreteCurvPlus (stepSize L N) (q k.castSucc) (dq k.castSucc)
            (q k.succ) (dq k.succ)‖ ^ 2) := by
  rw [discreteAction_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discreteAugmentedLagrangian_def, augmentedLagrangian_def, augmentedLagrangian_def,
    unconstrainedLagrangian_def, unconstrainedLagrangian_def,
    (inextensibilityConstraint_eq_zero_iff _ _).mpr (hunit k.castSucc),
    (inextensibilityConstraint_eq_zero_iff _ _).mpr (hunit k.succ),
    mul_zero, add_zero, mul_zero, add_zero]
  ring

/-- Nonnegativity of `discreteAction` along unit-tangent trajectories for `0 ≤ L`, `0 ≤ EI`. -/
theorem discreteAction_nonneg_of_norm_dq_eq_one {stiffness L : ℝ} (hstiff : 0 ≤ stiffness)
    (hL : 0 ≤ L) {N : ℕ} {q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)}
    (hunit : ∀ k : Fin (N + 1), ‖dq k‖ = 1) (lam : Fin (N + 1) → ℝ) :
    0 ≤ discreteAction stiffness L q dq lam := by
  rw [discreteAction_eq_of_norm_dq_eq_one stiffness L hunit lam]
  have hstep : 0 ≤ stepSize L N / 2 := by
    rw [stepSize_def]; exact div_nonneg (div_nonneg hL (Nat.cast_nonneg N)) (by norm_num)
  exact mul_nonneg hstep (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (by norm_num) hstiff) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Boundary multiplier invariance: when `‖dq 0‖ = 1` and `‖dq (Fin.last N)‖ = 1`,
`discreteAction stiffness L q dq` depends only on the interior values of `lam`. -/
theorem discreteAction_eq_of_eq_interior_lam (stiffness L : ℝ) {N : ℕ}
    {q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)}
    (h0 : ‖dq 0‖ = 1) (hN : ‖dq (Fin.last N)‖ = 1) {lam lam' : Fin (N + 1) → ℝ}
    (hint : ∀ i : Fin (N + 1), 0 < i.1 → i.1 < N → lam' i = lam i) :
    discreteAction stiffness L q dq lam' = discreteAction stiffness L q dq lam := by
  rw [discreteAction_def, discreteAction_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hleft : lam' k.castSucc * inextensibilityConstraint (q k.castSucc) (dq k.castSucc) =
      lam k.castSucc * inextensibilityConstraint (q k.castSucc) (dq k.castSucc) := by
    by_cases hk0 : k.1 = 0
    · rw [show k.castSucc = 0 from Fin.ext hk0,
        (inextensibilityConstraint_eq_zero_iff (q 0) (dq 0)).mpr h0, mul_zero, mul_zero]
    · rw [hint k.castSucc (Nat.pos_of_ne_zero hk0) k.2]
  have hright : lam' k.succ * inextensibilityConstraint (q k.succ) (dq k.succ) =
      lam k.succ * inextensibilityConstraint (q k.succ) (dq k.succ) := by
    by_cases hkN : k.1 + 1 = N
    · rw [show k.succ = Fin.last N from Fin.ext hkN,
        (inextensibilityConstraint_eq_zero_iff (q (Fin.last N)) (dq (Fin.last N))).mpr hN,
        mul_zero, mul_zero]
    · rw [hint k.succ (Nat.succ_pos k.1) (lt_of_le_of_ne k.2 hkN)]
  simp only [discreteAugmentedLagrangian_def, augmentedLagrangian_def]; rw [hleft, hright]

end DiscreteAction

/-! ### Section 3: Partial Derivatives, Discrete Euler-Lagrange, and Hamilton's Principle -/
section DiscreteEulerLagrange
/-- Explicit gradient vector of `discreteAugmentedLagrangian` with respect to `q0`. -/
noncomputable def delGrad1 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((3 * stiffness) / h) • (discreteCurvPlus h q0 dq0 q1 dq1 - discreteCurvMinus h q0 dq0 q1 dq1)
theorem delGrad1_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    delGrad1 stiffness h q0 dq0 q1 dq1 = ((3 * stiffness) / h) •
      (discreteCurvPlus h q0 dq0 q1 dq1 - discreteCurvMinus h q0 dq0 q1 dq1) := by rfl
@[simp, grind =] theorem delGrad1_apply (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    delGrad1 stiffness h q0 dq0 q1 dq1 i = ((3 * stiffness) / h) *
      (discreteCurvPlus h q0 dq0 q1 dq1 i - discreteCurvMinus h q0 dq0 q1 dq1 i) := by rfl

/-- Explicit gradient vector of `discreteAugmentedLagrangian` with respect to `dq0`. -/
noncomputable def delGrad2 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  stiffness • (discreteCurvPlus h q0 dq0 q1 dq1 - (2 : ℝ) • discreteCurvMinus h q0 dq0 q1 dq1) +
    (h * lam0) • dq0
theorem delGrad2_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 : ℝ) :
    delGrad2 stiffness h q0 dq0 q1 dq1 lam0 = stiffness •
      (discreteCurvPlus h q0 dq0 q1 dq1 - (2 : ℝ) • discreteCurvMinus h q0 dq0 q1 dq1) +
      (h * lam0) • dq0 := by rfl
@[simp, grind =] theorem delGrad2_apply (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 : ℝ) (i : Fin 2) :
    delGrad2 stiffness h q0 dq0 q1 dq1 lam0 i = stiffness *
      (discreteCurvPlus h q0 dq0 q1 dq1 i - 2 * discreteCurvMinus h q0 dq0 q1 dq1 i) +
      (h * lam0) * dq0 i := by rfl

/-- Explicit gradient vector of `discreteAugmentedLagrangian` with respect to `q1`. -/
noncomputable def delGrad3 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((3 * stiffness) / h) • (discreteCurvMinus h q0 dq0 q1 dq1 - discreteCurvPlus h q0 dq0 q1 dq1)
theorem delGrad3_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    delGrad3 stiffness h q0 dq0 q1 dq1 = ((3 * stiffness) / h) •
      (discreteCurvMinus h q0 dq0 q1 dq1 - discreteCurvPlus h q0 dq0 q1 dq1) := by rfl
@[simp, grind =] theorem delGrad3_apply (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    delGrad3 stiffness h q0 dq0 q1 dq1 i = ((3 * stiffness) / h) *
      (discreteCurvMinus h q0 dq0 q1 dq1 i - discreteCurvPlus h q0 dq0 q1 dq1 i) := by rfl

/-- Explicit gradient vector of `discreteAugmentedLagrangian` with respect to `dq1`. -/
noncomputable def delGrad4 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam1 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  stiffness • ((2 : ℝ) • discreteCurvPlus h q0 dq0 q1 dq1 - discreteCurvMinus h q0 dq0 q1 dq1) +
    (h * lam1) • dq1
theorem delGrad4_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam1 : ℝ) :
    delGrad4 stiffness h q0 dq0 q1 dq1 lam1 = stiffness •
      ((2 : ℝ) • discreteCurvPlus h q0 dq0 q1 dq1 - discreteCurvMinus h q0 dq0 q1 dq1) +
      (h * lam1) • dq1 := by rfl
@[simp, grind =] theorem delGrad4_apply (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam1 : ℝ) (i : Fin 2) :
    delGrad4 stiffness h q0 dq0 q1 dq1 lam1 i = stiffness *
      (2 * discreteCurvPlus h q0 dq0 q1 dq1 i - discreteCurvMinus h q0 dq0 q1 dq1 i) +
      (h * lam1) * dq1 i := by rfl

/-- Partial Fréchet derivative `D_1 L̃_d` with respect to `q0`. -/
noncomputable def delD1 (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ discreteAugmentedLagrangian stiffness h x dq0 q1 dq1 lam0 lam1) q0
theorem delD1_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    delD1 stiffness h q0 dq0 q1 dq1 lam0 lam1 = fderiv ℝ
      (fun x ↦ discreteAugmentedLagrangian stiffness h x dq0 q1 dq1 lam0 lam1) q0 := by rfl

/-- Partial Fréchet derivative `D_2 L̃_d` with respect to `dq0`. -/
noncomputable def delD2 (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ discreteAugmentedLagrangian stiffness h q0 x q1 dq1 lam0 lam1) dq0
theorem delD2_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    delD2 stiffness h q0 dq0 q1 dq1 lam0 lam1 = fderiv ℝ
      (fun x ↦ discreteAugmentedLagrangian stiffness h q0 x q1 dq1 lam0 lam1) dq0 := by rfl

/-- Partial Fréchet derivative `D_3 L̃_d` with respect to `q1`. -/
noncomputable def delD3 (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 x dq1 lam0 lam1) q1
theorem delD3_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    delD3 stiffness h q0 dq0 q1 dq1 lam0 lam1 = fderiv ℝ
      (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 x dq1 lam0 lam1) q1 := by rfl

/-- Partial Fréchet derivative `D_4 L̃_d` with respect to `dq1`. -/
noncomputable def delD4 (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 x lam0 lam1) dq1
theorem delD4_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    delD4 stiffness h q0 dq0 q1 dq1 lam0 lam1 = fderiv ℝ
      (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 x lam0 lam1) dq1 := by rfl

/-- Partial Fréchet derivative `D_5 L̃_d` with respect to `lam0`. -/
noncomputable def delD5 (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : ℝ →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 x lam1) lam0
theorem delD5_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    delD5 stiffness h q0 dq0 q1 dq1 lam0 lam1 = fderiv ℝ
      (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 x lam1) lam0 := by rfl

/-- Partial Fréchet derivative `D_6 L̃_d` with respect to `lam1`. -/
noncomputable def delD6 (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : ℝ →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 x) lam1
theorem delD6_def (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    delD6 stiffness h q0 dq0 q1 dq1 lam0 lam1 = fderiv ℝ
      (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 x) lam1 := by rfl

private lemma innerSL_eq_toDual (v : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ v = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma hasFDerivAt_norm_sq_affine (a : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖a • y + c‖ ^ 2)
      (innerSL ℝ ((2 * a) • (a • x + c))) x := by
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a • y + c)
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    ((hasFDerivAt_id x).const_smul a).add_const c
  refine ((hasStrictFDerivAt_norm_sq (a • x + c)).hasFDerivAt.comp x hg).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right, nsmul_eq_mul]; ring

private lemma hasFDerivAt_discretePanel_linear
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (km kp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (aMinus aPlus : ℝ) (cMinus cPlus : EuclideanSpace ℝ (Fin 2))
    (bSq constTerm stiffness h : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hm : km = fun y ↦ aMinus • y + cMinus) (hp : kp = fun y ↦ aPlus • y + cPlus)
    (hf : f = fun y ↦ (h / 2) * ((1 / 2) * stiffness * ‖km y‖ ^ 2 +
      (1 / 2) * stiffness * ‖kp y‖ ^ 2 + bSq * (‖y‖ ^ 2 - 1) + constTerm)) :
    HasFDerivAt f
      (innerSL ℝ (((h / 2) * stiffness * aMinus) • km x +
        ((h / 2) * stiffness * aPlus) • kp x + (h * bSq) • x)) x := by
  subst hf; subst hm; subst hp
  have h1 := (hasFDerivAt_norm_sq_affine aMinus cMinus x).const_mul ((1 / 2) * stiffness)
  have h2 := (hasFDerivAt_norm_sq_affine aPlus cPlus x).const_mul ((1 / 2) * stiffness)
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1)
      (innerSL ℝ ((2 : ℝ) • x)) x := by
    simpa using (hasFDerivAt_norm_sq_affine 1 0 x).sub_const (1 : ℝ)
  refine ((((h1.add h2).add (hsq.const_mul bSq)).add_const constTerm).const_mul
    (h / 2)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    inner_add_left, smul_eq_mul]; ring

private lemma discreteAugmentedLagrangian_panel_eq (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 lam1 = (h / 2) *
      ((1 / 2) * stiffness * ‖discreteCurvMinus h q0 dq0 q1 dq1‖ ^ 2 +
        (1 / 2) * stiffness * ‖discreteCurvPlus h q0 dq0 q1 dq1‖ ^ 2 +
        lam0 * (‖dq0‖ ^ 2 - 1) + lam1 * (‖dq1‖ ^ 2 - 1)) := by
  simp only [discreteAugmentedLagrangian_def, augmentedLagrangian_def,
    unconstrainedLagrangian_def, inextensibilityConstraint_def]; ring

/-- Partial Fréchet derivative of `discreteAugmentedLagrangian` with respect to `q0`. -/
theorem hasFDerivAt_discreteAugmentedLagrangian_q0 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasFDerivAt (fun x ↦ discreteAugmentedLagrangian stiffness h x dq0 q1 dq1 lam0 lam1)
      (innerSL ℝ (delGrad1 stiffness h q0 dq0 q1 dq1)) q0 := by
  have hlin := hasFDerivAt_discretePanel_linear
    (fun x ↦ discreteAugmentedLagrangian stiffness h x dq0 q1 dq1 lam0 lam1)
    (fun x ↦ discreteCurvMinus h x dq0 q1 dq1) (fun x ↦ discreteCurvPlus h x dq0 q1 dq1)
    (-(6 / h ^ 2)) (6 / h ^ 2)
    ((1 / h ^ 2) • (h • ((-2 : ℝ) • dq1 - (4 : ℝ) • dq0) + (6 : ℝ) • q1))
    ((1 / h ^ 2) • (h • ((4 : ℝ) • dq1 + (2 : ℝ) • dq0) - (6 : ℝ) • q1))
    0 (lam0 * (‖dq0‖ ^ 2 - 1) + lam1 * (‖dq1‖ ^ 2 - 1)) stiffness h q0
    (by ext x i; simp [PiLp.sub_apply]; ring) (by ext x i; simp [PiLp.sub_apply]; ring)
    (by ext x; rw [discreteAugmentedLagrangian_panel_eq]; ring)
  refine hlin.congr_fderiv ?_; congr 1; ext i; simp only [delGrad1_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mul_zero, zero_smul, add_zero]
  by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)]

/-- Euclidean gradient of `discreteAugmentedLagrangian` with respect to `q0`. -/
theorem hasGradientAt_discreteAugmentedLagrangian_q0 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasGradientAt (fun x ↦ discreteAugmentedLagrangian stiffness h x dq0 q1 dq1 lam0 lam1)
      (delGrad1 stiffness h q0 dq0 q1 dq1) q0 := by
  rw [hasGradientAt_iff_hasFDerivAt, ← innerSL_eq_toDual]
  exact hasFDerivAt_discreteAugmentedLagrangian_q0 stiffness h q0 dq0 q1 dq1 lam0 lam1

/-- Riesz inner-product representation of `delD1` via `delGrad1`. -/
theorem delD1_eq_innerSL (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : delD1 stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      innerSL ℝ (delGrad1 stiffness h q0 dq0 q1 dq1) :=
  (hasFDerivAt_discreteAugmentedLagrangian_q0 stiffness h q0 dq0 q1 dq1 lam0 lam1).fderiv

/-- Partial Fréchet derivative of `discreteAugmentedLagrangian` with respect to `dq0`. -/
theorem hasFDerivAt_discreteAugmentedLagrangian_dq0 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasFDerivAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 x q1 dq1 lam0 lam1)
      (innerSL ℝ (delGrad2 stiffness h q0 dq0 q1 dq1 lam0)) dq0 := by
  have hlin := hasFDerivAt_discretePanel_linear
    (fun x ↦ discreteAugmentedLagrangian stiffness h q0 x q1 dq1 lam0 lam1)
    (fun x ↦ discreteCurvMinus h q0 x q1 dq1) (fun x ↦ discreteCurvPlus h q0 x q1 dq1)
    (-(4 / h)) (2 / h) ((1 / h ^ 2) • (h • ((-2 : ℝ) • dq1) + (6 : ℝ) • (q1 - q0)))
    ((1 / h ^ 2) • (h • ((4 : ℝ) • dq1) - (6 : ℝ) • (q1 - q0)))
    lam0 (lam1 * (‖dq1‖ ^ 2 - 1)) stiffness h dq0
    (by ext x i; simp only [discreteCurvMinus_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)])
    (by ext x i; simp only [discreteCurvPlus_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)])
    (by ext x; rw [discreteAugmentedLagrangian_panel_eq])
  refine hlin.congr_fderiv ?_; congr 1; ext i
  simp only [delGrad2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)]

/-- Euclidean gradient of `discreteAugmentedLagrangian` with respect to `dq0`. -/
theorem hasGradientAt_discreteAugmentedLagrangian_dq0 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasGradientAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 x q1 dq1 lam0 lam1)
      (delGrad2 stiffness h q0 dq0 q1 dq1 lam0) dq0 := by
  rw [hasGradientAt_iff_hasFDerivAt, ← innerSL_eq_toDual]
  exact hasFDerivAt_discreteAugmentedLagrangian_dq0 stiffness h q0 dq0 q1 dq1 lam0 lam1

/-- Riesz inner-product representation of `delD2` via `delGrad2`. -/
theorem delD2_eq_innerSL (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : delD2 stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      innerSL ℝ (delGrad2 stiffness h q0 dq0 q1 dq1 lam0) :=
  (hasFDerivAt_discreteAugmentedLagrangian_dq0 stiffness h q0 dq0 q1 dq1 lam0 lam1).fderiv

/-- Partial Fréchet derivative of `discreteAugmentedLagrangian` with respect to `q1`. -/
theorem hasFDerivAt_discreteAugmentedLagrangian_q1 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasFDerivAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 x dq1 lam0 lam1)
      (innerSL ℝ (delGrad3 stiffness h q0 dq0 q1 dq1)) q1 := by
  have hlin := hasFDerivAt_discretePanel_linear
    (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 x dq1 lam0 lam1)
    (fun x ↦ discreteCurvMinus h q0 dq0 x dq1) (fun x ↦ discreteCurvPlus h q0 dq0 x dq1)
    (6 / h ^ 2) (-(6 / h ^ 2))
    ((1 / h ^ 2) • (h • ((-2 : ℝ) • dq1 - (4 : ℝ) • dq0) - (6 : ℝ) • q0))
    ((1 / h ^ 2) • (h • ((4 : ℝ) • dq1 + (2 : ℝ) • dq0) + (6 : ℝ) • q0))
    0 (lam0 * (‖dq0‖ ^ 2 - 1) + lam1 * (‖dq1‖ ^ 2 - 1)) stiffness h q1
    (by ext x i; simp [PiLp.sub_apply]; ring) (by ext x i; simp; ring)
    (by ext x; rw [discreteAugmentedLagrangian_panel_eq]; ring)
  refine hlin.congr_fderiv ?_; congr 1; ext i; simp only [delGrad3_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mul_zero, zero_smul, add_zero]
  by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)]

/-- Euclidean gradient of `discreteAugmentedLagrangian` with respect to `q1`. -/
theorem hasGradientAt_discreteAugmentedLagrangian_q1 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasGradientAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 x dq1 lam0 lam1)
      (delGrad3 stiffness h q0 dq0 q1 dq1) q1 := by
  rw [hasGradientAt_iff_hasFDerivAt, ← innerSL_eq_toDual]
  exact hasFDerivAt_discreteAugmentedLagrangian_q1 stiffness h q0 dq0 q1 dq1 lam0 lam1

/-- Riesz inner-product representation of `delD3` via `delGrad3`. -/
theorem delD3_eq_innerSL (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : delD3 stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      innerSL ℝ (delGrad3 stiffness h q0 dq0 q1 dq1) :=
  (hasFDerivAt_discreteAugmentedLagrangian_q1 stiffness h q0 dq0 q1 dq1 lam0 lam1).fderiv

/-- Partial Fréchet derivative of `discreteAugmentedLagrangian` with respect to `dq1`. -/
theorem hasFDerivAt_discreteAugmentedLagrangian_dq1 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasFDerivAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 x lam0 lam1)
      (innerSL ℝ (delGrad4 stiffness h q0 dq0 q1 dq1 lam1)) dq1 := by
  have hlin := hasFDerivAt_discretePanel_linear
    (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 x lam0 lam1)
    (fun x ↦ discreteCurvMinus h q0 dq0 q1 x) (fun x ↦ discreteCurvPlus h q0 dq0 q1 x)
    (-(2 / h)) (4 / h) ((1 / h ^ 2) • (h • (-((4 : ℝ) • dq0)) + (6 : ℝ) • (q1 - q0)))
    ((1 / h ^ 2) • (h • ((2 : ℝ) • dq0) - (6 : ℝ) • (q1 - q0)))
    lam1 (lam0 * (‖dq0‖ ^ 2 - 1)) stiffness h dq1
    (by ext x i; simp only [discreteCurvMinus_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)])
    (by ext x i; simp only [discreteCurvPlus_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)])
    (by ext x; rw [discreteAugmentedLagrangian_panel_eq]; ring)
  refine hlin.congr_fderiv ?_; congr 1; ext i
  simp only [delGrad4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)]

/-- Euclidean gradient of `discreteAugmentedLagrangian` with respect to `dq1`. -/
theorem hasGradientAt_discreteAugmentedLagrangian_dq1 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasGradientAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 x lam0 lam1)
      (delGrad4 stiffness h q0 dq0 q1 dq1 lam1) dq1 := by
  rw [hasGradientAt_iff_hasFDerivAt, ← innerSL_eq_toDual]
  exact hasFDerivAt_discreteAugmentedLagrangian_dq1 stiffness h q0 dq0 q1 dq1 lam0 lam1

/-- Riesz inner-product representation of `delD4` via `delGrad4`. -/
theorem delD4_eq_innerSL (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : delD4 stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      innerSL ℝ (delGrad4 stiffness h q0 dq0 q1 dq1 lam1) :=
  (hasFDerivAt_discreteAugmentedLagrangian_dq1 stiffness h q0 dq0 q1 dq1 lam0 lam1).fderiv

/-- Partial Fréchet derivative of `discreteAugmentedLagrangian` with respect to `lam0`. -/
theorem hasFDerivAt_discreteAugmentedLagrangian_lam0 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasFDerivAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 x lam1)
      (((h / 2) * (‖dq0‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ) lam0 := by
  let c0 : ℝ := (h / 2) * (unconstrainedLagrangian stiffness q0 dq0
    (discreteCurvMinus h q0 dq0 q1 dq1) +
    augmentedLagrangian stiffness q1 dq1 (discreteCurvPlus h q0 dq0 q1 dq1) lam1)
  let d0 : ℝ := (h / 2) * (‖dq0‖ ^ 2 - 1)
  have hfn : (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 x lam1) =
      fun x ↦ c0 + d0 • x := by
    ext x; simp only [c0, d0, discreteAugmentedLagrangian_def, augmentedLagrangian_def,
      inextensibilityConstraint_def, smul_eq_mul]; ring
  rw [hfn]; exact ((hasFDerivAt_id (𝕜 := ℝ) lam0).const_smul d0).const_add c0
/-- Scalar linear-map formula `(h / 2) (‖dq0‖² - 1) • id` for `delD5`. -/
theorem delD5_eq_smul_id (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : delD5 stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      ((h / 2) * (‖dq0‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ :=
  (hasFDerivAt_discreteAugmentedLagrangian_lam0 stiffness h q0 dq0 q1 dq1 lam0 lam1).fderiv
/-- Partial Fréchet derivative of `discreteAugmentedLagrangian` with respect to `lam1`. -/
theorem hasFDerivAt_discreteAugmentedLagrangian_lam1 (stiffness h : ℝ)
    (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 : ℝ) :
    HasFDerivAt (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 x)
      (((h / 2) * (‖dq1‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ) lam1 := by
  let c0 : ℝ := (h / 2) * (augmentedLagrangian stiffness q0 dq0
    (discreteCurvMinus h q0 dq0 q1 dq1) lam0 +
    unconstrainedLagrangian stiffness q1 dq1 (discreteCurvPlus h q0 dq0 q1 dq1))
  let d1 : ℝ := (h / 2) * (‖dq1‖ ^ 2 - 1)
  have hfn : (fun x ↦ discreteAugmentedLagrangian stiffness h q0 dq0 q1 dq1 lam0 x) =
      fun x ↦ c0 + d1 • x := by
    ext x; simp only [c0, d1, discreteAugmentedLagrangian_def, augmentedLagrangian_def,
      inextensibilityConstraint_def, smul_eq_mul]; ring
  rw [hfn]; exact ((hasFDerivAt_id (𝕜 := ℝ) lam1).const_smul d1).const_add c0
/-- Scalar linear-map formula `(h / 2) (‖dq1‖² - 1) • id` for `delD6`. -/
theorem delD6_eq_smul_id (stiffness h : ℝ) (q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2))
    (lam0 lam1 : ℝ) : delD6 stiffness h q0 dq0 q1 dq1 lam0 lam1 =
      ((h / 2) * (‖dq1‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ :=
  (hasFDerivAt_discreteAugmentedLagrangian_lam1 stiffness h q0 dq0 q1 dq1 lam0 lam1).fderiv

/-- Discrete Euler-Lagrange equations (`D_3 + D_1 = 0`, `D_4 + D_2 = 0`, `D_6 + D_5 = 0`) at all
interior nodes `k.succ` (`k = 0, …, N - 2`). -/
def IsDiscreteBeamEL (stiffness L : ℝ) {N : ℕ}
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ) : Prop :=
  ∀ (k : Fin N) (hk : k.1 + 1 < N), let h := stepSize L N; let k1 : Fin N := ⟨k.1 + 1, hk⟩
    delD3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
      (lam k.succ) + delD1 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
      (lam k1.castSucc) (lam k1.succ) = 0 ∧ delD4 stiffness h (q k.castSucc) (dq k.castSucc)
      (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) + delD2 stiffness h (q k1.castSucc)
      (dq k1.castSucc) (q k1.succ) (dq k1.succ) (lam k1.castSucc) (lam k1.succ) = 0 ∧
    delD6 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
      (lam k.succ) + delD5 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
      (lam k1.castSucc) (lam k1.succ) = 0

theorem isDiscreteBeamEL_def (stiffness L : ℝ) {N : ℕ}
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ) :
    IsDiscreteBeamEL stiffness L q dq lam = ∀ (k : Fin N) (hk : k.1 + 1 < N),
      let h := stepSize L N; let k1 : Fin N := ⟨k.1 + 1, hk⟩
      delD3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
        (lam k.succ) + delD1 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
        (lam k1.castSucc) (lam k1.succ) = 0 ∧ delD4 stiffness h (q k.castSucc) (dq k.castSucc)
        (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) + delD2 stiffness h (q k1.castSucc)
        (dq k1.castSucc) (q k1.succ) (dq k1.succ) (lam k1.castSucc) (lam k1.succ) = 0 ∧
      delD6 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
        (lam k.succ) + delD5 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
        (lam k1.castSucc) (lam k1.succ) = 0 := by rfl

@[simp, grind =]
theorem isDiscreteBeamEL_iff (stiffness L : ℝ) {N : ℕ}
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ) :
    IsDiscreteBeamEL stiffness L q dq lam ↔ ∀ (k : Fin N) (hk : k.1 + 1 < N),
      let h := stepSize L N; let k1 : Fin N := ⟨k.1 + 1, hk⟩
      delD3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
        (lam k.succ) + delD1 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
        (lam k1.castSucc) (lam k1.succ) = 0 ∧ delD4 stiffness h (q k.castSucc) (dq k.castSucc)
        (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) + delD2 stiffness h (q k1.castSucc)
        (dq k1.castSucc) (q k1.succ) (dq k1.succ) (lam k1.castSucc) (lam k1.succ) = 0 ∧
      delD6 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
        (lam k.succ) + delD5 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
        (lam k1.castSucc) (lam k1.succ) = 0 := by rfl

/-- Explicit gradient reformulation of `IsDiscreteBeamEL` for `0 < L` and `0 < N`. -/
theorem isDiscreteBeamEL_iff_grad {stiffness L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ) :
    IsDiscreteBeamEL stiffness L q dq lam ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let h := stepSize L N; let k1 : Fin N := ⟨k.1 + 1, hk⟩
        delGrad3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) +
          delGrad1 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ) = 0 ∧
        delGrad4 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.succ) +
          delGrad2 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
            (lam k1.castSucc) = 0 ∧
        ‖dq k.succ‖ ^ 2 - 1 = 0 := by
  have hstep : stepSize L N ≠ 0 := (stepSize_pos hL hN).ne'
  rw [isDiscreteBeamEL_iff]; refine forall₂_congr fun k hk ↦ ?_; dsimp only
  have hcast : (⟨k.1 + 1, hk⟩ : Fin N).castSucc = k.succ := Fin.ext rfl
  rw [delD3_eq_innerSL, delD1_eq_innerSL, delD4_eq_innerSL, delD2_eq_innerSL,
    delD6_eq_smul_id, delD5_eq_smul_id, ← map_add, ← map_add, ← add_smul, hcast]
  have hiff : ∀ v : EuclideanSpace ℝ (Fin 2), innerSL ℝ v = 0 ↔ v = 0 := fun v ↦
    ⟨fun hv ↦ by
      have h0 := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ T v) hv
      simpa [innerSL_apply_apply, inner_self_eq_zero] using h0, fun hv ↦ by rw [hv, map_zero]⟩
  have heq3 : (stepSize L N / 2 * (‖dq k.succ‖ ^ 2 - 1) +
      stepSize L N / 2 * (‖dq k.succ‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ = 0 ↔
      ‖dq k.succ‖ ^ 2 - 1 = 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0]; simp⟩
    have h1 := congr_arg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h0
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, zero_apply] at h1
    exact (mul_eq_zero.mp (by linarith)).resolve_left hstep
  rw [hiff, hiff, heq3]

/-- **Interior unit-tangent inextensibility**: for `0 < L` and `0 < N`, every solution of
`IsDiscreteBeamEL` has `‖dq i‖ = 1` at all interior nodes `0 < i.1 < N`. -/
theorem IsDiscreteBeamEL.norm_dq_eq_one {stiffness L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} {lam : Fin (N + 1) → ℝ}
    (hel : IsDiscreteBeamEL stiffness L q dq lam) :
    ∀ i : Fin (N + 1), 0 < i.1 → i.1 < N → ‖dq i‖ = 1 := by
  intro i hi0 hiN; rw [isDiscreteBeamEL_iff_grad hL hN] at hel
  have hk_lt : i.1 - 1 < N := by omega
  have hsq := (hel ⟨i.1 - 1, hk_lt⟩ (by dsimp only; omega)).2.2
  have hsucc : (⟨i.1 - 1, hk_lt⟩ : Fin N).succ = i := Fin.ext (Nat.sub_add_cancel hi0)
  rw [hsucc, sub_eq_zero] at hsq; nlinarith [norm_nonneg (dq i)]

/-- Admissible interior variation `(δq, δdq, δlam)` vanishing at `0` and `Fin.last N`. -/
def IsInteriorVariation {N : ℕ} (δq δdq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (δlam : Fin (N + 1) → ℝ) : Prop :=
  δq 0 = 0 ∧ δq (Fin.last N) = 0 ∧ δdq 0 = 0 ∧ δdq (Fin.last N) = 0 ∧
    δlam 0 = 0 ∧ δlam (Fin.last N) = 0

theorem isInteriorVariation_def {N : ℕ} (δq δdq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (δlam : Fin (N + 1) → ℝ) :
    IsInteriorVariation δq δdq δlam =
      (δq 0 = 0 ∧ δq (Fin.last N) = 0 ∧ δdq 0 = 0 ∧ δdq (Fin.last N) = 0 ∧
        δlam 0 = 0 ∧ δlam (Fin.last N) = 0) := by rfl

@[simp, grind =]
theorem isInteriorVariation_iff {N : ℕ} (δq δdq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (δlam : Fin (N + 1) → ℝ) :
    IsInteriorVariation δq δdq δlam ↔
      δq 0 = 0 ∧ δq (Fin.last N) = 0 ∧ δdq 0 = 0 ∧ δdq (Fin.last N) = 0 ∧
        δlam 0 = 0 ∧ δlam (Fin.last N) = 0 := by rfl

private lemma inner_discreteCurvMinus_right (h : ℝ) (u q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, discreteCurvMinus h q0 dq0 q1 dq1⟫_ℝ = (1 / h ^ 2) *
      (h * (-2 * ⟪u, dq1⟫_ℝ - 4 * ⟪u, dq0⟫_ℝ) + 6 * (⟪u, q1⟫_ℝ - ⟪u, q0⟫_ℝ)) := by
  rw [discreteCurvMinus_def, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right]

private lemma inner_discreteCurvPlus_right (h : ℝ) (u q0 dq0 q1 dq1 : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, discreteCurvPlus h q0 dq0 q1 dq1⟫_ℝ = (1 / h ^ 2) *
      (h * (4 * ⟪u, dq1⟫_ℝ + 2 * ⟪u, dq0⟫_ℝ) - 6 * (⟪u, q1⟫_ℝ - ⟪u, q0⟫_ℝ)) := by
  rw [discreteCurvPlus_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right]

private lemma hasDerivAt_discreteAugmentedLagrangian_ray (stiffness h : ℝ)
    (q0 dq0 q1 dq1 δq0 δdq0 δq1 δdq1 : EuclideanSpace ℝ (Fin 2)) (lam0 lam1 δlam0 δlam1 : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ discreteAugmentedLagrangian stiffness h (q0 + ε • δq0)
      (dq0 + ε • δdq0) (q1 + ε • δq1) (dq1 + ε • δdq1) (lam0 + ε * δlam0) (lam1 + ε * δlam1))
      (delD1 stiffness h q0 dq0 q1 dq1 lam0 lam1 δq0 +
        delD2 stiffness h q0 dq0 q1 dq1 lam0 lam1 δdq0 + delD5 stiffness h q0 dq0 q1 dq1 lam0
        lam1 δlam0 + delD3 stiffness h q0 dq0 q1 dq1 lam0 lam1 δq1 + delD4 stiffness h q0 dq0 q1
        dq1 lam0 lam1 δdq1 + delD6 stiffness h q0 dq0 q1 dq1 lam0 lam1 δlam1) 0 := by
  let km := discreteCurvMinus h q0 dq0 q1 dq1; let dkm := discreteCurvMinus h δq0 δdq0 δq1 δdq1
  let kp := discreteCurvPlus h q0 dq0 q1 dq1; let dkp := discreteCurvPlus h δq0 δdq0 δq1 δdq1
  have hnorm : ∀ (u w : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      ‖u + ε • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * ε * ⟪u, w⟫_ℝ + ε ^ 2 * ‖w‖ ^ 2 := fun u w ε ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  let c0 := (h / 2) * ((1 / 2) * stiffness * (‖km‖ ^ 2 + ‖kp‖ ^ 2) +
    lam0 * (‖dq0‖ ^ 2 - 1) + lam1 * (‖dq1‖ ^ 2 - 1))
  let c1 := (h / 2) * (stiffness * (⟪km, dkm⟫_ℝ + ⟪kp, dkp⟫_ℝ) + 2 * lam0 * ⟪dq0, δdq0⟫_ℝ +
    δlam0 * (‖dq0‖ ^ 2 - 1) + 2 * lam1 * ⟪dq1, δdq1⟫_ℝ + δlam1 * (‖dq1‖ ^ 2 - 1))
  let c2 := (h / 2) * ((1 / 2) * stiffness * (‖dkm‖ ^ 2 + ‖dkp‖ ^ 2) + lam0 * ‖δdq0‖ ^ 2 +
    2 * δlam0 * ⟪dq0, δdq0⟫_ℝ + lam1 * ‖δdq1‖ ^ 2 + 2 * δlam1 * ⟪dq1, δdq1⟫_ℝ)
  let c3 := (h / 2) * (δlam0 * ‖δdq0‖ ^ 2 + δlam1 * ‖δdq1‖ ^ 2)
  rw [show (fun ε : ℝ ↦ discreteAugmentedLagrangian stiffness h (q0 + ε • δq0) (dq0 + ε • δdq0)
      (q1 + ε • δq1) (dq1 + ε • δdq1) (lam0 + ε * δlam0) (lam1 + ε * δlam1)) =
      fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 + ε ^ 3 * c3 from by
    ext ε; simp only [discreteAugmentedLagrangian_def, augmentedLagrangian_def,
      unconstrainedLagrangian_def, inextensibilityConstraint_def, discreteCurvMinus_add,
      discreteCurvMinus_smul, discreteCurvPlus_add, discreteCurvPlus_smul, hnorm]
    dsimp only [c0, c1, c2, c3, km, kp, dkm, dkp]; ring]
  have hc1_eq : c1 = delD1 stiffness h q0 dq0 q1 dq1 lam0 lam1 δq0 +
      delD2 stiffness h q0 dq0 q1 dq1 lam0 lam1 δdq0 + delD5 stiffness h q0 dq0 q1 dq1 lam0 lam1
      δlam0 + delD3 stiffness h q0 dq0 q1 dq1 lam0 lam1 δq1 + delD4 stiffness h q0 dq0 q1 dq1 lam0
      lam1 δdq1 + delD6 stiffness h q0 dq0 q1 dq1 lam0 lam1 δlam1 := by
    rw [delD1_eq_innerSL, delD2_eq_innerSL, delD3_eq_innerSL, delD4_eq_innerSL,
      delD5_eq_smul_id, delD6_eq_smul_id, delGrad1_def, delGrad2_def, delGrad3_def, delGrad4_def]
    simp only [innerSL_apply_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      inner_add_left, inner_sub_left, real_inner_smul_left]
    dsimp only [c1, km, kp, dkm, dkp]
    rw [inner_discreteCurvMinus_right, inner_discreteCurvPlus_right]
    by_cases hh : h = 0 <;> [simp [hh]; (field_simp [hh]; ring)]
  rw [← hc1_eq]
  exact ((((hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).mul_const c1)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const c3)).congr_deriv (by simp)

/-- **General discrete first variation formula** for arbitrary variations `(δq, δdq, δlam)`. -/
theorem hasDerivAt_discreteAction (stiffness L : ℝ) {N : ℕ}
    (q dq δq δdq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam δlam : Fin (N + 1) → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ discreteAction stiffness L (q + ε • δq) (dq + ε • δdq)
        (lam + ε • δlam))
      (∑ k : Fin N, (delD1 stiffness (stepSize L N) (q k.castSucc) (dq k.castSucc) (q k.succ)
          (dq k.succ) (lam k.castSucc) (lam k.succ) (δq k.castSucc) + delD2 stiffness (stepSize L N)
          (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ)
          (δdq k.castSucc) + delD5 stiffness (stepSize L N) (q k.castSucc) (dq k.castSucc)
          (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) (δlam k.castSucc) + delD3 stiffness
          (stepSize L N) (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
          (lam k.succ) (δq k.succ) + delD4 stiffness (stepSize L N) (q k.castSucc) (dq k.castSucc)
          (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) (δdq k.succ) + delD6 stiffness
          (stepSize L N) (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
          (lam k.succ) (δlam k.succ))) 0 := by
  have hfn : (fun ε : ℝ ↦ discreteAction stiffness L (q + ε • δq) (dq + ε • δdq) (lam + ε • δlam)) =
      fun ε : ℝ ↦ ∑ k : Fin N, discreteAugmentedLagrangian stiffness (stepSize L N)
        (q k.castSucc + ε • δq k.castSucc) (dq k.castSucc + ε • δdq k.castSucc)
        (q k.succ + ε • δq k.succ) (dq k.succ + ε • δdq k.succ)
        (lam k.castSucc + ε * δlam k.castSucc) (lam k.succ + ε * δlam k.succ) := by ext ε; rfl
  rw [hfn]; exact HasDerivAt.fun_sum fun k _ ↦
    hasDerivAt_discreteAugmentedLagrangian_ray stiffness (stepSize L N)
      (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (δq k.castSucc) (δdq k.castSucc)
      (δq k.succ) (δdq k.succ) (lam k.castSucc) (lam k.succ) (δlam k.castSucc) (δlam k.succ)

private lemma sum_by_parts_fin {N : ℕ} (A B : Fin N → ℝ) (hA0 : ∀ hN : 0 < N, A ⟨0, hN⟩ = 0)
    (hBN : ∀ m : ℕ, (hEq : N = m + 1) → B (hEq ▸ Fin.last m) = 0) :
    ∑ k : Fin N, (A k + B k) =
      ∑ k : Fin N, if hk : k.1 + 1 < N then B k + A ⟨k.1 + 1, hk⟩ else 0 := by
  cases N with
  | zero => simp
  | succ m =>
    have hA0' : A 0 = 0 := hA0 (Nat.succ_pos m); have hBN' : B (Fin.last m) = 0 := hBN m rfl
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, hA0', hBN',
      zero_add, add_zero, add_comm, ← Finset.sum_add_distrib]
    symm; rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dite_eq_left (by simp [Fin.val_castSucc])]
    rw [show (⟨k.castSucc.1 + 1, by simp [Fin.val_castSucc]⟩ : Fin (m + 1)) = k.succ from
      Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])]

/-- **Discrete first variation with summation by parts** for interior variations. -/
theorem hasDerivAt_discreteAction_of_isInteriorVariation (stiffness L : ℝ) {N : ℕ}
    (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (lam : Fin (N + 1) → ℝ)
    {δq δdq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} {δlam : Fin (N + 1) → ℝ}
    (hvar : IsInteriorVariation δq δdq δlam) :
    HasDerivAt
      (fun ε : ℝ ↦ discreteAction stiffness L (q + ε • δq) (dq + ε • δdq) (lam + ε • δlam))
      (∑ k : Fin N, if hk : k.1 + 1 < N then
        let h := stepSize L N; let k1 : Fin N := ⟨k.1 + 1, hk⟩
        (delD3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ)
            (lam k.castSucc) (lam k.succ) + delD1 stiffness h (q k1.castSucc) (dq k1.castSucc)
            (q k1.succ) (dq k1.succ) (lam k1.castSucc) (lam k1.succ)) (δq k.succ) +
        (delD4 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ)
            (lam k.castSucc) (lam k.succ) + delD2 stiffness h (q k1.castSucc) (dq k1.castSucc)
            (q k1.succ) (dq k1.succ) (lam k1.castSucc) (lam k1.succ)) (δdq k.succ) +
        (delD6 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ)
            (lam k.castSucc) (lam k.succ) + delD5 stiffness h (q k1.castSucc) (dq k1.castSucc)
            (q k1.succ) (dq k1.succ) (lam k1.castSucc) (lam k1.succ)) (δlam k.succ)
      else 0) 0 := by
  rcases hvar with ⟨hδq0, hδqN, hδdq0, hδdqN, hδlam0, hδlamN⟩
  let h := stepSize L N
  let A : Fin N → ℝ := fun k ↦ delD1 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ)
      (dq k.succ) (lam k.castSucc) (lam k.succ) (δq k.castSucc) + delD2 stiffness h (q k.castSucc)
      (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) (δdq k.castSucc) +
    delD5 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
      (lam k.succ) (δlam k.castSucc)
  let B : Fin N → ℝ := fun k ↦ delD3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ)
      (dq k.succ) (lam k.castSucc) (lam k.succ) (δq k.succ) + delD4 stiffness h (q k.castSucc)
      (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc) (lam k.succ) (δdq k.succ) +
    delD6 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) (lam k.castSucc)
      (lam k.succ) (δlam k.succ)
  have hA0 : ∀ hN : 0 < N, A ⟨0, hN⟩ = 0 := fun hN ↦ by
    dsimp only [A]; rw [show (⟨0, hN⟩ : Fin N).castSucc = 0 from Fin.ext rfl,
      hδq0, hδdq0, hδlam0, map_zero, map_zero, map_zero, add_zero, add_zero]
  have hBN : ∀ m : ℕ, (hEq : N = m + 1) → B (hEq ▸ Fin.last m) = 0 := fun m hEq ↦ by
    subst hEq; dsimp only [B]; rw [show (Fin.last m).succ = Fin.last (m + 1) from
      Fin.ext (by simp), hδqN, hδdqN, hδlamN, map_zero, map_zero, map_zero, add_zero, add_zero]
  refine (hasDerivAt_discreteAction stiffness L q dq δq δdq lam δlam).congr_deriv
    ((Finset.sum_congr rfl fun k _ ↦ ?_).trans
      ((sum_by_parts_fin A B hA0 hBN).trans (Finset.sum_congr rfl fun k _ ↦ ?_)))
  · dsimp only [A, B, h]; ring
  · split_ifs with hk
    · have hcast : (⟨k.1 + 1, hk⟩ : Fin N).castSucc = k.succ := Fin.ext rfl
      dsimp only [A, B, h]; rw [hcast, add_apply, add_apply, add_apply]; ring
    · rfl

private lemma single_node_sum_eq {N : ℕ} (k : Fin N) (hk : k.1 + 1 < N)
    (F : ∀ j : Fin N, j.1 + 1 < N → ℝ) (hzero : ∀ j (hj : j.1 + 1 < N), j ≠ k → F j hj = 0) :
    (∑ j : Fin N, if hj : j.1 + 1 < N then F j hj else 0) = F k hk := by
  rw [Finset.sum_eq_single k]
  · exact dite_eq_left hk
  · intro j _ hjk; split_ifs with hj <;> [exact hzero j hj hjk; rfl]
  · intro habs; exact False.elim (habs (Finset.mem_univ k))

/-- **Discrete Hamilton's principle of stationary action**: for `0 < L` and `0 < N`, stationarity
of `discreteAction` under all interior variations is equivalent to `IsDiscreteBeamEL`. -/
theorem stationary_discreteAction_iff_isDiscreteBeamEL (stiffness : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (lam : Fin (N + 1) → ℝ) :
    (∀ δq δdq δlam, IsInteriorVariation δq δdq δlam →
      deriv (fun ε : ℝ ↦
        discreteAction stiffness L (q + ε • δq) (dq + ε • δdq) (lam + ε • δlam)) 0 = 0) ↔
      IsDiscreteBeamEL stiffness L q dq lam := by
  constructor
  · intro hstat; rw [isDiscreteBeamEL_iff_grad hL hN]; intro k hk; dsimp only
    let h := stepSize L N; let k1 : Fin N := ⟨k.1 + 1, hk⟩
    have hi0 : k.succ ≠ 0 := fun h ↦ by have := congr_arg Fin.val h; simp at this
    have hiN : k.succ ≠ Fin.last N := fun h ↦ by
      have := congr_arg Fin.val h; simp only [Fin.val_succ, Fin.val_last] at this; omega
    have hcast : k1.castSucc = k.succ := Fin.ext rfl
    have hneq_succ : ∀ {j : Fin N}, j ≠ k → j.succ ≠ k.succ := fun hjk heq ↦
      hjk (Fin.ext (by have := congr_arg Fin.val heq; simpa [Fin.val_succ] using this))
    let r1 := delGrad3 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ) +
      delGrad1 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
    let r2 := delGrad4 stiffness h (q k.castSucc) (dq k.castSucc) (q k.succ) (dq k.succ)
        (lam k.succ) +
      delGrad2 stiffness h (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ)
        (lam k1.castSucc)
    have hq_res : r1 = 0 := by
      let δq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = k.succ then r1 else 0
      have hvar : IsInteriorVariation δq 0 0 :=
        ⟨ite_eq_right hi0.symm, ite_eq_right hiN.symm, rfl, rfl, rfl, rfl⟩
      have h0 := hstat δq 0 0 hvar
      rw [(hasDerivAt_discreteAction_of_isInteriorVariation stiffness L q dq lam hvar).deriv,
        single_node_sum_eq k hk _ (fun j hj hjk ↦ by simp [δq, hneq_succ hjk])] at h0
      dsimp only at h0; simp only [δq, ite_eq_left rfl, Pi.zero_apply, map_zero, add_zero,
        delD3_eq_innerSL, delD1_eq_innerSL, add_apply, innerSL_apply_apply] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [← real_inner_self_eq_norm_sq]; simpa only [r1, inner_add_left] using h0))
    have hdq_res : r2 = 0 := by
      let δdq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = k.succ then r2 else 0
      have hvar : IsInteriorVariation 0 δdq 0 :=
        ⟨rfl, rfl, ite_eq_right hi0.symm, ite_eq_right hiN.symm, rfl, rfl⟩
      have h0 := hstat 0 δdq 0 hvar
      rw [(hasDerivAt_discreteAction_of_isInteriorVariation stiffness L q dq lam hvar).deriv,
        single_node_sum_eq k hk _ (fun j hj hjk ↦ by simp [δdq, hneq_succ hjk])] at h0
      dsimp only at h0; simp only [δdq, ite_eq_left rfl, Pi.zero_apply, map_zero, zero_add,
        add_zero, delD4_eq_innerSL, delD2_eq_innerSL, add_apply, innerSL_apply_apply] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [← real_inner_self_eq_norm_sq]; simpa only [r2, inner_add_left] using h0))
    have hlam_res : ‖dq k.succ‖ ^ 2 - 1 = 0 := by
      let δlam : Fin (N + 1) → ℝ := fun i ↦ if i = k.succ then 1 else 0
      have hvar : IsInteriorVariation 0 0 δlam :=
        ⟨rfl, rfl, rfl, rfl, ite_eq_right hi0.symm, ite_eq_right hiN.symm⟩
      have h0 := hstat 0 0 δlam hvar
      rw [(hasDerivAt_discreteAction_of_isInteriorVariation stiffness L q dq lam hvar).deriv,
        single_node_sum_eq k hk _ (fun j hj hjk ↦ by simp [δlam, hneq_succ hjk])] at h0
      dsimp only at h0; simp only [δlam, ite_eq_left rfl, Pi.zero_apply, map_zero, zero_add,
        delD6_eq_smul_id, delD5_eq_smul_id, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one] at h0
      rw [hcast] at h0; exact (mul_eq_zero.mp (by linarith)).resolve_left (stepSize_pos hL hN).ne'
    exact ⟨hq_res, hdq_res, hlam_res⟩
  · intro hel δq δdq δlam hvar
    rw [(hasDerivAt_discreteAction_of_isInteriorVariation stiffness L q dq lam hvar).deriv,
      isDiscreteBeamEL_iff] at *
    refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with hk
    · rcases hel k hk with ⟨h1, h2, h3⟩; dsimp only
      rw [h1, h2, h3, zero_apply, zero_apply, zero_apply, add_zero, add_zero]
    · rfl

/-- When both boundary tangents have unit norm (`‖dq 0‖ = 1` and `‖dq (Fin.last N)‖ = 1`),
`IsDiscreteBeamEL` is equivalent to stationarity under interior `(δq, δdq)` and arbitrary
(unconstrained at endpoints) multiplier perturbations `δlam`. -/
theorem stationary_discreteAction_iff_isDiscreteBeamEL_of_unitBoundary (stiffness : ℝ)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} (h0 : ‖dq 0‖ = 1)
    (hlast : ‖dq (Fin.last N)‖ = 1) (lam : Fin (N + 1) → ℝ) :
    (∀ δq δdq δlam, δq 0 = 0 → δq (Fin.last N) = 0 → δdq 0 = 0 → δdq (Fin.last N) = 0 →
      deriv (fun ε : ℝ ↦
        discreteAction stiffness L (q + ε • δq) (dq + ε • δdq) (lam + ε • δlam)) 0 = 0) ↔
      IsDiscreteBeamEL stiffness L q dq lam := by
  rw [← stationary_discreteAction_iff_isDiscreteBeamEL stiffness hL hN q dq lam]
  refine ⟨fun h δq δdq δlam hv ↦ h δq δdq δlam hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1, ?_⟩
  intro hstat δq δdq δlam hδq0 hδqN hδdq0 hδdqN
  let δlam0 : Fin (N + 1) → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = N then 0 else δlam i
  have hvar : IsInteriorVariation δq δdq δlam0 :=
    ⟨hδq0, hδqN, hδdq0, hδdqN, by simp [δlam0], by simp [δlam0]⟩
  rw [show (fun ε : ℝ ↦ discreteAction stiffness L (q + ε • δq) (dq + ε • δdq) (lam + ε • δlam)) =
      fun ε : ℝ ↦ discreteAction stiffness L (q + ε • δq) (dq + ε • δdq) (lam + ε • δlam0) from by
    ext ε; refine discreteAction_eq_of_eq_interior_lam stiffness L (by simp [hδdq0, h0])
      (by simp [hδdqN, hlast]) fun i hi0 hiN ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δlam0]; rw [ite_eq_right (by omega)]]
  exact hstat δq δdq δlam0 hvar

/-- **Necessary condition for local action minimizers**: if `0 < L`, `0 < N`, and `(q, dq)` is a
local minimizer of `p ↦ discreteAction stiffness L p.1 p.2 lam` on the clamped affine subspace with
`‖dq i‖ = 1` at all interior nodes, then `(q, dq, lam)` satisfies `IsDiscreteBeamEL`. -/
theorem isDiscreteBeamEL_of_isLocalMinOn {stiffness L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {q dq : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} {lam : Fin (N + 1) → ℝ}
    (hmin : IsLocalMinOn (fun p ↦ discreteAction stiffness L p.1 p.2 lam)
      {p | p.1 0 = q 0 ∧ p.1 (Fin.last N) = q (Fin.last N) ∧
        p.2 0 = dq 0 ∧ p.2 (Fin.last N) = dq (Fin.last N)} (q, dq))
    (hunit : ∀ i : Fin (N + 1), 0 < i.1 → i.1 < N → ‖dq i‖ = 1) :
    IsDiscreteBeamEL stiffness L q dq lam := by
  rw [← stationary_discreteAction_iff_isDiscreteBeamEL stiffness hL hN q dq lam]
  intro δq δdq δlam ⟨hδq0, hδqN, hδdq0, hδdqN, hδlam0, hδlamN⟩
  let S : Set ((Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin 2))) := {p | p.1 0 = q 0 ∧
    p.1 (Fin.last N) = q (Fin.last N) ∧ p.2 0 = dq 0 ∧ p.2 (Fin.last N) = dq (Fin.last N)}
  let γ : ℝ → (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) := fun ε ↦ (q + ε • δq, dq + ε • δdq)
  have hγ_cont : Continuous γ := (continuous_const.add (continuous_id.smul continuous_const)).prodMk
    (continuous_const.add (continuous_id.smul continuous_const))
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[S] (q, dq)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
      (by simpa [γ] using (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto) (Eventually.of_forall
        fun ε ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [γ, hδq0, hδqN, hδdq0, hδdqN])
  have hloc : IsLocalMin (fun ε : ℝ ↦ discreteAction stiffness L (q + ε • δq) (dq + ε • δdq)
      (lam + ε • (0 : Fin (N + 1) → ℝ))) 0 := by
    simpa only [IsLocalMin, IsMinFilter, γ, zero_smul, smul_zero, add_zero] using
      htend.eventually hmin
  have hzero_lam0 := hloc.hasDerivAt_eq_zero (hasDerivAt_discreteAction_of_isInteriorVariation
    stiffness L q dq lam ⟨hδq0, hδqN, hδdq0, hδdqN, rfl, rfl⟩)
  rw [(hasDerivAt_discreteAction_of_isInteriorVariation stiffness L q dq lam
    ⟨hδq0, hδqN, hδdq0, hδdqN, hδlam0, hδlamN⟩).deriv]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hzero_lam0
  by_cases hk : k.1 + 1 < N
  · rw [dite_eq_left hk, dite_eq_left hk]; dsimp only
    let k1 : Fin N := ⟨k.1 + 1, hk⟩
    have hlam_zero : delD6 stiffness (stepSize L N) (q k.castSucc) (dq k.castSucc) (q k.succ)
          (dq k.succ) (lam k.castSucc) (lam k.succ) + delD5 stiffness (stepSize L N)
          (q k1.castSucc) (dq k1.castSucc) (q k1.succ) (dq k1.succ) (lam k1.castSucc)
          (lam k1.succ) = 0 := by
      rw [delD6_eq_smul_id, delD5_eq_smul_id, show k1.castSucc = k.succ from Fin.ext rfl,
        hunit k.succ (Nat.succ_pos k.1) hk, one_pow, sub_self, mul_zero, zero_smul, add_zero]
    rw [hlam_zero, zero_apply, zero_apply]
  · rw [dite_eq_right hk, dite_eq_right hk]

end DiscreteEulerLagrange

/-! ### Section 4: Concrete Discrete Straight-Line and Curved Non-Flat Equilibria -/

section DiscreteEquilibria

private lemma lineElastica_panel_diff (L : ℝ) (N : ℕ) (q0 : EuclideanSpace ℝ (Fin 2))
    (θ0 : ℝ) (k : Fin N) (i : Fin 2) :
    lineElastica q0 θ0 (gridNode L N k.succ.1) i -
        lineElastica q0 θ0 (gridNode L N k.castSucc.1) i = stepSize L N * unitDir θ0 i := by
  simp only [lineElastica_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsub : gridNode L N k.succ.1 - gridNode L N k.castSucc.1 = stepSize L N := by
    simpa [Fin.val_succ, Fin.val_castSucc] using gridNode_succ_sub L N k.1
  calc q0 i + gridNode L N k.succ.1 * unitDir θ0 i -
        (q0 i + gridNode L N k.castSucc.1 * unitDir θ0 i)
      = (gridNode L N k.succ.1 - gridNode L N k.castSucc.1) * unitDir θ0 i := by ring
    _ = stepSize L N * unitDir θ0 i := by rw [hsub]

/-- `discreteCurvMinus` vanishes identically along the uniform discretization of `lineElastica`. -/
theorem discreteCurvMinus_lineElastica (L : ℝ) (N : ℕ) (q0 : EuclideanSpace ℝ (Fin 2))
    (θ0 : ℝ) (k : Fin N) :
    discreteCurvMinus (stepSize L N) (lineElastica q0 θ0 (gridNode L N k.castSucc.1))
      (unitDir θ0) (lineElastica q0 θ0 (gridNode L N k.succ.1)) (unitDir θ0) = 0 := by
  ext i; simp only [discreteCurvMinus_apply, PiLp.zero_apply]
  rw [lineElastica_panel_diff L N q0 θ0 k i]; ring

/-- `discreteCurvPlus` vanishes identically along the uniform discretization of `lineElastica`. -/
theorem discreteCurvPlus_lineElastica (L : ℝ) (N : ℕ) (q0 : EuclideanSpace ℝ (Fin 2))
    (θ0 : ℝ) (k : Fin N) :
    discreteCurvPlus (stepSize L N) (lineElastica q0 θ0 (gridNode L N k.castSucc.1))
      (unitDir θ0) (lineElastica q0 θ0 (gridNode L N k.succ.1)) (unitDir θ0) = 0 := by
  ext i; simp only [discreteCurvPlus_apply, PiLp.zero_apply]
  rw [lineElastica_panel_diff L N q0 θ0 k i]; ring

/-- The discrete action vanishes identically along the uniform straight-line trajectory. -/
theorem discreteAction_lineElastica (stiffness L : ℝ) (N : ℕ)
    (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) (lam : Fin (N + 1) → ℝ) :
    discreteAction stiffness L (fun k : Fin (N + 1) ↦ lineElastica q0 θ0 (gridNode L N k.1))
      (fun _ ↦ unitDir θ0) lam = 0 := by
  rw [discreteAction_eq_of_norm_dq_eq_one stiffness L (fun _ ↦ norm_unitDir θ0) lam]
  simp_rw [discreteCurvMinus_lineElastica, discreteCurvPlus_lineElastica]; simp

/-- Every uniform discretization of `lineElastica q0 θ0` with constant unit tangent `unitDir θ0`
and zero Lagrange multiplier satisfies `IsDiscreteBeamEL`. -/
theorem isDiscreteBeamEL_lineElastica (stiffness L : ℝ) (N : ℕ)
    (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ) :
    IsDiscreteBeamEL stiffness L (fun k : Fin (N + 1) ↦ lineElastica q0 θ0 (gridNode L N k.1))
      (fun _ ↦ unitDir θ0) (0 : Fin (N + 1) → ℝ) := by
  rw [isDiscreteBeamEL_iff]; intro k hk; dsimp only
  simp only [delD1_eq_innerSL, delD2_eq_innerSL, delD3_eq_innerSL, delD4_eq_innerSL,
    delD5_eq_smul_id, delD6_eq_smul_id, delGrad1_def, delGrad2_def, delGrad3_def, delGrad4_def,
    discreteCurvMinus_lineElastica, discreteCurvPlus_lineElastica, Pi.zero_apply, norm_unitDir]
  simp

/-- For `0 ≤ L` and `0 ≤ stiffness`, the straight-line discrete equilibrium globally minimizes
`discreteAction` over all discrete unit-tangent trajectories. -/
theorem isMinOn_discreteAction_lineElastica {stiffness L : ℝ} (hstiff : 0 ≤ stiffness)
    (hL : 0 ≤ L) (N : ℕ) (q0 : EuclideanSpace ℝ (Fin 2)) (θ0 : ℝ)
    (lam : Fin (N + 1) → ℝ) :
    IsMinOn (fun p ↦ discreteAction stiffness L p.1 p.2 lam)
      {p | ∀ k : Fin (N + 1), ‖p.2 k‖ = 1}
      (fun k : Fin (N + 1) ↦ lineElastica q0 θ0 (gridNode L N k.1), fun _ ↦ unitDir θ0) := by
  intro p hp
  change discreteAction stiffness L (fun k : Fin (N + 1) ↦ lineElastica q0 θ0 (gridNode L N k.1))
    (fun _ ↦ unitDir θ0) lam ≤ discreteAction stiffness L p.1 p.2 lam
  rw [discreteAction_lineElastica]; exact discreteAction_nonneg_of_norm_dq_eq_one hstiff hL hp lam

/-- Symmetric 3-node (`N = 2`) curved discrete elastica positions with endpoints `(0, 0)`,
`(d, 0)` and midpoint `(d / 2, (stepSize L 2 * Real.sin θ0) / 2)`. -/
noncomputable def curvedTwoPanelQ (L d θ0 : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => WithLp.toLp 2 ![d / 2, (stepSize L 2 * Real.sin θ0) / 2]
  | ⟨2, _⟩ => d • EuclideanSpace.single 0 1
@[simp, grind =] theorem curvedTwoPanelQ_zero (L d θ0 : ℝ) :
    curvedTwoPanelQ L d θ0 0 = 0 := by rfl
@[simp, grind =] theorem curvedTwoPanelQ_one (L d θ0 : ℝ) :
    curvedTwoPanelQ L d θ0 1 = WithLp.toLp 2 ![d / 2, (stepSize L 2 * Real.sin θ0) / 2] := by rfl
@[simp, grind =] theorem curvedTwoPanelQ_two (L d θ0 : ℝ) :
    curvedTwoPanelQ L d θ0 2 = d • EuclideanSpace.single 0 1 := by rfl

/-- Symmetric 3-node (`N = 2`) unit-tangent profile `(unitDir θ0, unitDir 0, unitDir (-θ0))`. -/
noncomputable def curvedTwoPanelDQ (θ0 : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => unitDir θ0
  | ⟨1, _⟩ => unitDir 0
  | ⟨2, _⟩ => unitDir (-θ0)
@[simp, grind =] theorem curvedTwoPanelDQ_zero (θ0 : ℝ) :
    curvedTwoPanelDQ θ0 0 = unitDir θ0 := by rfl
@[simp, grind =] theorem curvedTwoPanelDQ_one (θ0 : ℝ) :
    curvedTwoPanelDQ θ0 1 = unitDir 0 := by rfl
@[simp, grind =] theorem curvedTwoPanelDQ_two (θ0 : ℝ) :
    curvedTwoPanelDQ θ0 2 = unitDir (-θ0) := by rfl

/-- Closed-form interior Lagrange multiplier profile `(0, λ₁, 0)` for `curvedTwoPanelQ`. -/
noncomputable def curvedTwoPanelLam (stiffness L d θ0 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -stiffness * ((10 + 8 * Real.cos θ0) * stepSize L 2 - 9 * d) / stepSize L 2 ^ 3
  | ⟨2, _⟩ => 0
@[simp, grind =] theorem curvedTwoPanelLam_zero (stiffness L d θ0 : ℝ) :
    curvedTwoPanelLam stiffness L d θ0 0 = 0 := by rfl
@[simp, grind =] theorem curvedTwoPanelLam_one (stiffness L d θ0 : ℝ) :
    curvedTwoPanelLam stiffness L d θ0 1 =
      -stiffness * ((10 + 8 * Real.cos θ0) * stepSize L 2 - 9 * d) / stepSize L 2 ^ 3 := by rfl
@[simp, grind =] theorem curvedTwoPanelLam_two (stiffness L d θ0 : ℝ) :
    curvedTwoPanelLam stiffness L d θ0 2 = 0 := by rfl

/-- Every node tangent of `curvedTwoPanelDQ θ0` has unit Euclidean norm. -/
theorem norm_curvedTwoPanelDQ (θ0 : ℝ) (k : Fin 3) : ‖curvedTwoPanelDQ θ0 k‖ = 1 := by
  fin_cases k <;> simp [curvedTwoPanelDQ]

/-- Whenever `0 < L` and `Real.sin θ0 ≠ 0`, `curvedTwoPanelQ L d θ0` is non-collinear. -/
theorem curvedTwoPanelQ_noncollinear {L : ℝ} (hL : 0 < L) (d : ℝ) {θ0 : ℝ}
    (hsin : Real.sin θ0 ≠ 0) :
    curvedTwoPanelQ L d θ0 1 ≠
      (1 / 2 : ℝ) • (curvedTwoPanelQ L d θ0 0 + curvedTwoPanelQ L d θ0 2) := by
  intro heq
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp only [curvedTwoPanelQ, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero, zero_add] at h1
  have hsingle : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
  rw [hsingle, mul_zero, mul_zero] at h1
  exact (div_ne_zero (mul_ne_zero (stepSize_pos hL (by norm_num)).ne' hsin) (by norm_num)) h1

/-- **Genuine non-flat curved discrete elastica equilibrium**: for any `stiffness : ℝ`, `0 < L`,
`d : ℝ`, and `θ0 : ℝ`, `(curvedTwoPanelQ, curvedTwoPanelDQ, curvedTwoPanelLam)` satisfies
`IsDiscreteBeamEL`. -/
theorem isDiscreteBeamEL_curvedTwoPanel (stiffness : ℝ) {L : ℝ} (hL : 0 < L) (d θ0 : ℝ) :
    IsDiscreteBeamEL stiffness L (curvedTwoPanelQ L d θ0) (curvedTwoPanelDQ θ0)
      (curvedTwoPanelLam stiffness L d θ0) := by
  rw [isDiscreteBeamEL_iff_grad hL (by norm_num)]; intro k hk
  obtain rfl : k = 0 := Fin.ext (by omega); dsimp only
  have hh : stepSize L 2 ≠ 0 := (stepSize_pos hL (by norm_num)).ne'
  rw [show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, show (0 : Fin 2).succ = (1 : Fin 3) from
    rfl, show (⟨(0 : Fin 2).1 + 1, hk⟩ : Fin 2) = 1 from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, show (1 : Fin 2).succ = (2 : Fin 3) from rfl]
  refine ⟨?_, ?_, by rw [norm_curvedTwoPanelDQ, one_pow, sub_self]⟩
  · ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.zero_apply, delGrad3_apply, delGrad1_apply,
        discreteCurvMinus_apply, discreteCurvPlus_apply]
      dsimp [curvedTwoPanelQ, curvedTwoPanelDQ]; simp; field_simp [hh]; ring
  · ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.zero_apply, delGrad4_apply, delGrad2_apply,
        discreteCurvMinus_apply, discreteCurvPlus_apply]
      dsimp [curvedTwoPanelQ, curvedTwoPanelDQ, curvedTwoPanelLam]; simp; field_simp [hh]; ring

/-- Strict positivity of `discreteAction` along `curvedTwoPanelQ` when `0 < stiffness`, `0 < L`,
and `Real.sin θ0 ≠ 0`. -/
theorem discreteAction_curvedTwoPanel_pos {stiffness L : ℝ} (hstiff : 0 < stiffness) (hL : 0 < L)
    (d : ℝ) {θ0 : ℝ} (hsin : Real.sin θ0 ≠ 0) :
    0 < discreteAction stiffness L (curvedTwoPanelQ L d θ0) (curvedTwoPanelDQ θ0)
      (curvedTwoPanelLam stiffness L d θ0) := by
  rw [discreteAction_eq_of_norm_dq_eq_one stiffness L (norm_curvedTwoPanelDQ θ0), Fin.sum_univ_two]
  have hstep_pos : 0 < stepSize L 2 := stepSize_pos hL (by norm_num)
  have h0_val : discreteCurvMinus (stepSize L 2) (curvedTwoPanelQ L d θ0 0)
      (curvedTwoPanelDQ θ0 0) (curvedTwoPanelQ L d θ0 1) (curvedTwoPanelDQ θ0 1) 1 =
      -(Real.sin θ0) / stepSize L 2 := by
    simp only [discreteCurvMinus_apply, curvedTwoPanelQ, curvedTwoPanelDQ, PiLp.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, unitDir_apply_one, Real.sin_zero]
    field_simp [hstep_pos.ne']; ring
  have hnorm0_pos : 0 < ‖discreteCurvMinus (stepSize L 2) (curvedTwoPanelQ L d θ0 0)
      (curvedTwoPanelDQ θ0 0) (curvedTwoPanelQ L d θ0 1) (curvedTwoPanelDQ θ0 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0_val]
    have hsq1 : 0 < ‖-(Real.sin θ0) / stepSize L 2‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr hsin) hstep_pos.ne')
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hsq1
  exact mul_pos (div_pos hstep_pos (by norm_num)) (add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (by norm_num) hstiff) (add_pos_of_pos_of_nonneg hnorm0_pos (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (by norm_num) hstiff.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))))

/-- General existence witness of a non-collinear unit-tangent curved discrete elastica
equilibrium (`N = 2`) for any `0 < stiffness`, `0 < L`, and endpoint distance `d : ℝ`. -/
theorem exists_curved_discrete_elastica {stiffness L : ℝ} (hstiff : 0 < stiffness) (hL : 0 < L)
    (d : ℝ) :
    ∃ (q dq : Fin 3 → EuclideanSpace ℝ (Fin 2)) (lam : Fin 3 → ℝ),
      q 0 = 0 ∧ q (Fin.last 2) = d • EuclideanSpace.single 0 1 ∧
      q 1 ≠ (1 / 2 : ℝ) • (q 0 + q (Fin.last 2)) ∧
      (∀ k : Fin 3, ‖dq k‖ = 1) ∧ IsDiscreteBeamEL stiffness L q dq lam ∧
      0 < discreteAction stiffness L q dq lam := by
  have hsin : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  refine ⟨curvedTwoPanelQ L d (Real.pi / 3), curvedTwoPanelDQ (Real.pi / 3),
    curvedTwoPanelLam stiffness L d (Real.pi / 3), rfl, rfl,
    curvedTwoPanelQ_noncollinear hL d hsin, norm_curvedTwoPanelDQ (Real.pi / 3),
    isDiscreteBeamEL_curvedTwoPanel stiffness hL d (Real.pi / 3),
    discreteAction_curvedTwoPanel_pos hstiff hL d hsin⟩

/-- Curved discrete elastica equilibrium witness under the paper's bending stiffness `EI = 10`,
arc length `L = 3.3 = 33 / 10`, and endpoint span `d = 3`. -/
theorem exists_curved_discrete_elastica_paper_params :
    ∃ (q dq : Fin 3 → EuclideanSpace ℝ (Fin 2)) (lam : Fin 3 → ℝ),
      q 0 = 0 ∧ q (Fin.last 2) = (3 : ℝ) • EuclideanSpace.single 0 1 ∧
      q 1 ≠ (1 / 2 : ℝ) • (q 0 + q (Fin.last 2)) ∧
      (∀ k : Fin 3, ‖dq k‖ = 1) ∧ IsDiscreteBeamEL 10 (33 / 10) q dq lam ∧
      0 < discreteAction 10 (33 / 10) q dq lam :=
  exists_curved_discrete_elastica (by norm_num) (by norm_num) 3
end DiscreteEquilibria
end Papers.arxiv_2312_00644
