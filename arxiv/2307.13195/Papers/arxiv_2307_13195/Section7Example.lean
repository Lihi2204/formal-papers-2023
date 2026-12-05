module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2307_13195.CascadeVolterra

/-!
# Section 7 Analytical Kernel Example and Non-Vacuity Witnesses (`arXiv:2307.13195v1`)

This module formalizes the analytically solvable ensemble PDE example of Section 7
(`\label{sec-simulations}`, eqs. `\eqref{osysuiota-toy}`–`\eqref{osysbc-toy}` and lines
1116–1125) of `arXiv:2307.13195v1`, together with joint non-vacuity witnesses confirming that
the model, kernel PDE, and closed-loop stabilization hypotheses are jointly satisfiable by
non-trivial $C^1$ ensemble solutions with non-zero initial spatial-$L^2_{x,y}$ norm.

## Main declarations

* `sec7Lam`, `sec7W`, `sec7Theta3`, `sec7Xi`, `sec7Q`, `sec7K`, `sec7KTilde`: exact
  coefficients and analytical backstepping kernels from Section 7.
* `integral_sec7_orthog`, `integral_sec7_cos`: exact orthogonality and trigonometric integral
  identities $\int_0^1 (y - 1/2) y (y - 1)\,dy = 0$ and
  $\int_0^1 \cos(2\pi y) y (y - 1)\,dy = 1/(2\pi^2)$.
* `sec7_isScalarKernelPDESolution`, `sec7_isKernelPDESolution`: verification that the Section 7
  kernels solve the scalar 3D prism kernel Goursat PDE and lift to `IsKernelPDESolution`.
* `sec7_feedback_eq`, `sec7_closedLoop_expStable`: specialization of Theorem 1 to the Section 7
  system under the exact feedback law of eq. (162) (line 1123).
* `sec7_nonvacuous_witness`: explicit $C^1$ non-trivial solution $(u \ne 0, v = 0)$ to the exact
  Section 7 closed-loop system with strictly positive initial norm.
* `full_nonzero_parameters_nonvacuous_witness`: explicit $C^1$ closed-loop witness with all
  eight model/kernel parameters non-zero and both $u(0) \ne 0$ and $v(0) \ne 0$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 7 (`\label{sec-simulations}`, lines 1095–1125).
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2307_13195

/-! ### 1. Section 7 Parameters, Analytical Kernels, and Orthogonal Integrals -/

/-- Uniform transport speed $\lambda(x, y) = 1$ in eq. `\eqref{osysuiota-toy}`. -/
def sec7Lam (_x _y : ℝ) : ℝ := 1

@[simp]
theorem sec7Lam_apply (x y : ℝ) : sec7Lam x y = 1 := by rw [sec7Lam]

/-- Spatial derivative $\lambda_x(x, y) = 0$ for $\lambda \equiv 1$. -/
def sec7LamX (_x _y : ℝ) : ℝ := 0

@[simp]
theorem sec7LamX_apply (x y : ℝ) : sec7LamX x y = 0 := by rw [sec7LamX]

/-- Counter-convecting transport speed $\mu(x) = 1$ in eq. `\eqref{osysvy-toy}`. -/
def sec7Mu (_x : ℝ) : ℝ := 1

@[simp]
theorem sec7Mu_apply (x : ℝ) : sec7Mu x = 1 := by rw [sec7Mu]

/-- Derivative $\mu'(x) = 0$ for $\mu \equiv 1$. -/
def sec7MuDeriv (_x : ℝ) : ℝ := 0

@[simp]
theorem sec7MuDeriv_apply (x : ℝ) : sec7MuDeriv x = 0 := by rw [sec7MuDeriv]

/-- Coupling profile $W(x, y) = x(x + 1)(y - 1/2) e^x$ in eq. `\eqref{osysuiota-toy}`. -/
noncomputable def sec7W (x y : ℝ) : ℝ := x * (x + 1) * (y - 1 / 2) * Real.exp x

theorem sec7W_apply (x y : ℝ) : sec7W x y = x * (x + 1) * (y - 1 / 2) * Real.exp x := by
  rw [sec7W]

/-- Integral coupling kernel $\theta(x, y, \eta) = x^3(x + 1)(y - 1/2)(\eta - 1/2)$ in
eq. `\eqref{osysuiota-toy}`. -/
noncomputable def sec7Theta3 (x y η : ℝ) : ℝ := x ^ 3 * (x + 1) * (y - 1 / 2) * (η - 1 / 2)

theorem sec7Theta3_apply (x y η : ℝ) :
    sec7Theta3 x y η = x ^ 3 * (x + 1) * (y - 1 / 2) * (η - 1 / 2) := by
  rw [sec7Theta3]

/-- In-domain coupling $\Xi(x, y) = -70 e^{35x / \pi^2} y(y - 1)$ in
eq. `\eqref{osysvy-toy}`. -/
noncomputable def sec7Xi (x y : ℝ) : ℝ :=
  -70 * Real.exp (35 * x / Real.pi ^ 2) * (y * (y - 1))

theorem sec7Xi_apply (x y : ℝ) :
    sec7Xi x y = -70 * Real.exp (35 * x / Real.pi ^ 2) * (y * (y - 1)) := by
  rw [sec7Xi]

/-- Boundary coupling $q(y) = \cos(2\pi y)$ in eq. `\eqref{osysbc-toy}`. -/
noncomputable def sec7Q (y : ℝ) : ℝ := Real.cos (2 * Real.pi * y)

theorem sec7Q_apply (y : ℝ) : sec7Q y = Real.cos (2 * Real.pi * y) := by rw [sec7Q]

/-- Analytical backstepping kernel $k(x, \xi, y) = 35 y(y - 1) e^{35\xi / \pi^2}$ from Section 7
(line 1117). -/
noncomputable def sec7K (_x ξ y : ℝ) : ℝ :=
  35 * (y * (y - 1)) * Real.exp (35 * ξ / Real.pi ^ 2)

theorem sec7K_apply (x ξ y : ℝ) :
    sec7K x ξ y = 35 * (y * (y - 1)) * Real.exp (35 * ξ / Real.pi ^ 2) := by
  rw [sec7K]

/-- Constant scalar backstepping kernel $\tilde{k}(x, \xi) = 35 / (2\pi^2)$ from Section 7
(line 1119). -/
noncomputable def sec7KTilde (_x _ξ : ℝ) : ℝ := 35 / (2 * Real.pi ^ 2)

theorem sec7KTilde_apply (x ξ : ℝ) : sec7KTilde x ξ = 35 / (2 * Real.pi ^ 2) := by
  rw [sec7KTilde]

/-- Orthogonality integral $\int_0^1 (y - 1/2) y (y - 1)\,dy = 0$. -/
theorem integral_sec7_orthog : (∫ y in (0 : ℝ)..1, (y - 1 / 2) * (y * (y - 1))) = 0 := by
  let F : ℝ → ℝ := fun y ↦ y ^ 4 / 4 - y ^ 3 / 2 + y ^ 2 / 4
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((y - 1 / 2) * (y * (y - 1))) y := fun y _ ↦ by
    have h4 := (hasDerivAt_pow 4 y).div_const 4
    have h3 := (hasDerivAt_pow 3 y).div_const 2
    have h2 := (hasDerivAt_pow 2 y).div_const 4
    exact ((h4.sub h3).add h2).congr_deriv (by ring)
  have hcont : Continuous (fun y : ℝ ↦ (y - 1 / 2) * (y * (y - 1))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  norm_num

/-- Trigonometric moment $\int_0^1 \cos(2\pi y) y (y - 1)\,dy = 1 / (2\pi^2)$. -/
theorem integral_sec7_cos :
    (∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * y) * (y * (y - 1))) = 1 / (2 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun y ↦
    y * (y - 1) * Real.sin (2 * Real.pi * y) / (2 * Real.pi) +
      (2 * y - 1) * Real.cos (2 * Real.pi * y) / (4 * Real.pi ^ 2) -
      2 * Real.sin (2 * Real.pi * y) / (8 * Real.pi ^ 3)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (2 * Real.pi * y) * (y * (y - 1))) y := fun y _ ↦ by
    have ha : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * τ) (2 * Real.pi) y :=
      ((hasDerivAt_id' y).const_mul (2 * Real.pi)).congr_deriv (by ring)
    have hs : HasDerivAt (fun τ ↦ Real.sin (2 * Real.pi * τ))
        (Real.cos (2 * Real.pi * y) * (2 * Real.pi)) y := (Real.hasDerivAt_sin _).comp y ha
    have hc : HasDerivAt (fun τ ↦ Real.cos (2 * Real.pi * τ))
        (-Real.sin (2 * Real.pi * y) * (2 * Real.pi)) y := (Real.hasDerivAt_cos _).comp y ha
    have hp1 : HasDerivAt (fun τ : ℝ ↦ τ * (τ - 1)) (2 * y - 1) y := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ - 1) 1 y :=
        ((hasDerivAt_id' y).sub (hasDerivAt_const y 1)).congr_deriv (sub_zero _)
      exact ((hasDerivAt_id' y).mul hlin).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ - 1) 2 y :=
      (((hasDerivAt_id' y).const_mul 2).sub (hasDerivAt_const y 1)).congr_deriv (by ring)
    have h1 := ((hp1.mul hs).div_const (2 * Real.pi))
    have h2 := ((hp2.mul hc).div_const (4 * Real.pi ^ 2))
    have h3 := ((hs.const_mul 2).div_const (8 * Real.pi ^ 3))
    refine ((h1.add h2).sub h3).congr_deriv ?_
    field_simp [hpi]
    ring
  have hcont : Continuous (fun y : ℝ ↦ Real.cos (2 * Real.pi * y) * (y * (y - 1))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hsin2 : Real.sin (2 * Real.pi * 1) = 0 := by
    rw [mul_one, Real.sin_two_pi]
  have hcos2 : Real.cos (2 * Real.pi * 1) = 1 := by
    rw [mul_one, Real.cos_two_pi]
  rw [hsin2, hcos2]
  simp only [mul_zero, zero_mul, zero_div, sub_self, sub_zero, mul_one, Real.sin_zero,
    Real.cos_zero]
  field_simp [hpi]
  ring

/-! ### 2. Verification of the Section 7 Kernels and Closed-Loop Stabilization -/

/-- The Section 7 analytical kernels $(k, \tilde{k})$ solve `IsScalarKernelPDESolution`
(eqs. (29)–(32)) for the plant data of eqs. `\eqref{osysuiota-toy}`–`\eqref{osysbc-toy}`. -/
theorem sec7_isScalarKernelPDESolution :
    IsScalarKernelPDESolution sec7Lam sec7LamX sec7W sec7Xi sec7Theta3
      sec7Mu sec7MuDeriv sec7Q sec7K sec7KTilde := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [isScalarKernelPDESolution_iff]
  refine ⟨fun p _ ↦ ?_, fun p _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ ↦ ?_⟩
  · refine ⟨0, 0, hasDerivAt_const p.1 _, hasDerivAt_const p.2 _, ?_⟩
    have hW_int : (∫ y in (0 : ℝ)..1, sec7W p.2 y * sec7K p.1 p.2 y) = 0 := by
      have heq : (fun y ↦ sec7W p.2 y * sec7K p.1 p.2 y) =
          fun y ↦ (p.2 * (p.2 + 1) * Real.exp p.2 * 35 * Real.exp (35 * p.2 / Real.pi ^ 2)) *
            ((y - 1 / 2) * (y * (y - 1))) := by
        ext y
        simp only [sec7W_apply, sec7K_apply]
        ring
      rw [heq, intervalIntegral.integral_const_mul, integral_sec7_orthog, mul_zero]
    simp [sec7Mu_apply, sec7MuDeriv_apply, sec7KTilde_apply, hW_int]
  · refine ⟨0, 35 * (y * (y - 1)) * (35 / Real.pi ^ 2 * Real.exp (35 * p.2 / Real.pi ^ 2)),
      hasDerivAt_const p.1 _, ?_, ?_⟩
    · have ha : HasDerivAt (fun s : ℝ ↦ 35 * s / Real.pi ^ 2) (35 / Real.pi ^ 2) p.2 :=
        (((hasDerivAt_id' p.2).const_mul (35 : ℝ)).div_const (Real.pi ^ 2)).congr_deriv (by ring)
      have hexp := (ha.exp).const_mul (35 * (y * (y - 1)))
      have hk_eq : (fun s ↦ sec7K p.1 s y) =
          fun s ↦ 35 * (y * (y - 1)) * Real.exp (35 * s / Real.pi ^ 2) := by
        ext s; rw [sec7K_apply]
      rw [hk_eq]
      exact hexp.congr_deriv (by ring)
    · have hθ_int : (∫ η in (0 : ℝ)..1, sec7Theta3 p.2 η y * sec7K p.1 p.2 η) = 0 := by
        have heq : (fun η ↦ sec7Theta3 p.2 η y * sec7K p.1 p.2 η) =
            fun η ↦ (p.2 ^ 3 * (p.2 + 1) * (y - 1 / 2) * 35 *
                Real.exp (35 * p.2 / Real.pi ^ 2)) *
              ((η - 1 / 2) * (η * (η - 1))) := by
          ext η
          simp only [sec7Theta3_apply, sec7K_apply]
          ring
        rw [heq, intervalIntegral.integral_const_mul, integral_sec7_orthog, mul_zero]
      rw [hθ_int]
      simp only [sec7Mu_apply, sec7Lam_apply, sec7LamX_apply, sec7Xi_apply, sec7KTilde_apply]
      field_simp [hpi]
      ring
  · simp only [sec7K_apply, sec7Xi_apply, sec7Lam_apply, sec7Mu_apply]
    ring
  · have heq : (fun y ↦ sec7Q y * sec7Lam 0 y * sec7K x 0 y) =
        fun y ↦ 35 * (Real.cos (2 * Real.pi * y) * (y * (y - 1))) := by
      ext y
      simp only [sec7Q_apply, sec7Lam_apply, sec7K_apply, mul_zero, zero_div, Real.exp_zero]
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_sec7_cos]
    simp only [sec7KTilde_apply, sec7Mu_apply]
    ring

/-- Continuity of the Section 7 scalar data on $[0, 1]^2$, $[0, 1]^3$, and $[0, 1]$. -/
theorem sec7_data_continuous :
    ContinuousOn (fun p : ℝ × ℝ ↦ sec7Lam p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ sec7LamX p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ sec7W p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ sec7Xi p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sec7Theta3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc) ∧
    ContinuousOn sec7Q unitIcc := by
  refine ⟨continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by simp only [sec7W_apply]; fun_prop)
  · exact Continuous.continuousOn (by simp only [sec7Xi_apply]; fun_prop)
  · exact Continuous.continuousOn (by simp only [sec7Theta3_apply]; fun_prop)
  · rw [show sec7Q = fun y ↦ Real.cos (2 * Real.pi * y) from funext sec7Q_apply]
    exact Continuous.continuousOn (by fun_prop)

/-- Lifting the Section 7 analytical kernel $(k, \tilde{k})$ to an $E = L^2([0, 1]; \mathbb{R})$
solution of `IsKernelPDESolution`. -/
theorem sec7_isKernelPDESolution :
    let hlam := sec7_data_continuous.1
    let hlamx := sec7_data_continuous.2.1
    let hθ3 := sec7_data_continuous.2.2.2.2.1
    let hq := sec7_data_continuous.2.2.2.2.2
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ triDomain ⊆ U ∧
      ContDiffOn ℝ 1 (Function.uncurry (liftScalarKernel sec7K)) U ∧
      IsKernelPDESolution (ensembleMultOp sec7Lam hlam) (ensembleMultOp sec7LamX hlamx)
        (ensembleIntegralOpTranspose sec7Theta3 hθ3)
        (liftScalarProfile sec7W) (liftScalarProfile sec7Xi)
        sec7Mu sec7MuDeriv (embedContinuousUnitIcc sec7Q hq)
        (liftScalarKernel sec7K) sec7KTilde := by
  have hk_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ sec7K q.1.1 q.1.2 q.2) := by
    simp only [sec7K_apply]; fun_prop
  exact isKernelPDESolution_of_isScalarKernelPDESolution isOpen_univ (subset_univ _)
    hk_cd.contDiffOn sec7_data_continuous.1 sec7_data_continuous.2.1
    sec7_data_continuous.2.2.1 sec7_data_continuous.2.2.2.1
    sec7_data_continuous.2.2.2.2.1 sec7_data_continuous.2.2.2.2.2
    (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) sec7_isScalarKernelPDESolution

/-- Equivalence between the generic scalar feedback law (eq. (33)) and the simplified Section 7
control law in eq. (162) (line 1123) of `arXiv:2307.13195v1`. -/
theorem sec7_feedback_eq (u : ℝ → ℝ → EnsembleL2) (v : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫ ξ in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1, sec7K 1 ξ y * u t ξ y) + sec7KTilde 1 ξ * v t ξ)) =
      35 * ∫ x in (0 : ℝ)..1,
        (Real.exp (35 * x / Real.pi ^ 2) * (∫ y in (0 : ℝ)..1, y * (y - 1) * u t x y) +
          (1 / (2 * Real.pi ^ 2)) * v t x) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have heq_y : (fun y ↦ sec7K 1 x y * u t x y) =
      fun y ↦ (35 * Real.exp (35 * x / Real.pi ^ 2)) * (y * (y - 1) * u t x y) := by
    ext y; simp only [sec7K_apply]; ring
  rw [heq_y, intervalIntegral.integral_const_mul]
  simp only [sec7KTilde_apply]
  ring

/-- Closed-loop exponential stabilization for the Section 7 analytical example under the
explicit feedback law of line 1123. -/
theorem sec7_closedLoop_expStable :
    ∃ C > 0, ∃ τ > 0,
      ∀ {u : ℝ → ℝ → EnsembleL2} {v : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)},
        IsOpen V → Ici (0 : ℝ) ×ˢ unitIcc ⊆ V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V →
        IsOriginalEnsembleSystem
          (ensembleMultOp sec7Lam sec7_data_continuous.1)
          (ensembleIntegralOp sec7Theta3 sec7_data_continuous.2.2.2.2.1)
          (liftScalarProfile sec7W) (liftScalarProfile sec7Xi)
          sec7Mu (embedContinuousUnitIcc sec7Q sec7_data_continuous.2.2.2.2.2)
          (fun t ↦ 35 * ∫ x in (0 : ℝ)..1,
            (Real.exp (35 * x / Real.pi ^ 2) * (∫ y in (0 : ℝ)..1, y * (y - 1) * u t x y) +
              (1 / (2 * Real.pi ^ 2)) * v t x))
          u v →
        ∀ t ≥ 0,
          jointSpatialNorm (u t) (v t) ≤
            C * jointSpatialNorm (u 0) (v 0) * Real.exp (-τ * t) := by
  have hk_cd : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ sec7K q.1.1 q.1.2 q.2) univ :=
    (by simp only [sec7K_apply]; fun_prop :
      ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ sec7K q.1.1 q.1.2 q.2)).contDiffOn
  have hkT_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ sec7KTilde p.1 p.2) univ := contDiffOn_const
  obtain ⟨C, hC, τ, hτ, hexp⟩ := ensembleL2ScalarBackstepping_expStable
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
    continuousOn_const continuousOn_const (fun _ _ ↦ one_pos)
    (fun p _ ↦ hasDerivAt_const p.1 _)
    sec7_data_continuous.2.2.2.2.1 sec7_data_continuous.2.2.1 sec7_data_continuous.2.2.2.1
    sec7_data_continuous.2.2.2.2.2 continuousOn_const (fun _ _ ↦ one_pos)
    (fun x _ ↦ hasDerivAt_const x _) hk_cd hkT_cd sec7_isScalarKernelPDESolution
  refine ⟨C, hC, τ, hτ, fun {u v V} hV hV_sub hu_c1 hv_c1 h_orig t ht ↦ ?_⟩
  have hfb :
      (fun t ↦ 35 * ∫ x in (0 : ℝ)..1,
        (Real.exp (35 * x / Real.pi ^ 2) * (∫ y in (0 : ℝ)..1, y * (y - 1) * u t x y) +
          (1 / (2 * Real.pi ^ 2)) * v t x)) =
      fun t ↦ ∫ ξ in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1, sec7K 1 ξ y * u t ξ y) + sec7KTilde 1 ξ * v t ξ) := by
    ext t; exact (sec7_feedback_eq u v t).symm
  rw [hfb] at h_orig
  exact hexp hV hV_sub hu_c1 hv_c1 h_orig t ht

/-! ### 3. Smooth Ramp Spline and Joint Non-Vacuity Witnesses -/

/-- Smooth $C^1$ quadratic spline $\varphi(s) = (\max(0, s))^2$ vanishing on $(-\infty, 0]$. -/
noncomputable def c1Ramp (s : ℝ) : ℝ := max 0 s ^ 2

theorem c1Ramp_apply (s : ℝ) : c1Ramp s = max 0 s ^ 2 := by rw [c1Ramp]

theorem c1Ramp_of_nonpos {s : ℝ} (hs : s ≤ 0) : c1Ramp s = 0 := by
  simp [c1Ramp, max_eq_left hs]

theorem c1Ramp_of_nonneg {s : ℝ} (hs : 0 ≤ s) : c1Ramp s = s ^ 2 := by
  simp [c1Ramp, max_eq_right hs]

/-- Exact derivative $\varphi'(s) = 2\max(0, s)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_c1Ramp (s : ℝ) : HasDerivAt c1Ramp (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : c1Ramp =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds hs) fun τ hτ ↦ c1Ramp_of_nonpos hτ.le
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max 0 s) s := by
      rw [max_eq_left hs.le, mul_zero]; exact hasDerivAt_const s 0
    exact h0.congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [zero_add, c1Ramp_of_nonpos le_rfl, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, c1Ramp_apply, abs_of_nonneg (sq_nonneg _)]
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hsq : max 0 h ^ 2 ≤ |h| ^ 2 := by nlinarith [le_max_left (0 : ℝ) h]
    have hch : |h| ^ 2 ≤ c * |h| := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    exact hsq.trans hch
  · have hev : c1Ramp =ᶠ[nhds s] fun τ ↦ τ ^ 2 :=
      Filter.Eventually.mono (Ioi_mem_nhds hs) fun τ hτ ↦ c1Ramp_of_nonneg hτ.le
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * max 0 s) s := by
      rw [max_eq_right hs.le]
      exact (hasDerivAt_pow 2 s).congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq hev

/-- Global $C^1$ regularity of `c1Ramp` on $\mathbb{R}$. -/
theorem contDiff_c1Ramp : ContDiff ℝ 1 c1Ramp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_c1Ramp s).differentiableAt, ?_⟩
  have heq : deriv c1Ramp = fun s ↦ 2 * max 0 s := by
    ext s; exact (hasDerivAt_c1Ramp s).deriv
  rw [heq]
  fun_prop

/-- Exact moment $\int_0^1 (y - 1/2)(1 + 5y(y - 1))\,dy = 0$. -/
private lemma integral_sec7_witness_orthog :
    (∫ y in (0 : ℝ)..1, (y - 1 / 2) * (1 + 5 * (y * (y - 1)))) = 0 := by
  let F : ℝ → ℝ := fun y ↦
    y ^ 2 / 2 - y / 2 + 5 * (y ^ 4 / 4 - y ^ 3 / 2 + y ^ 2 / 4)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((y - 1 / 2) * (1 + 5 * (y * (y - 1)))) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_id' y).div_const 2)
    have h2 := (((hasDerivAt_pow 4 y).div_const 4).sub
      ((hasDerivAt_pow 3 y).div_const 2)).add ((hasDerivAt_pow 2 y).div_const 4)
    exact (h1.add (h2.const_mul 5)).congr_deriv (by ring)
  have hcont : Continuous (fun y : ℝ ↦ (y - 1 / 2) * (1 + 5 * (y * (y - 1)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  norm_num

/-- Exact moment $\int_0^1 y(y - 1)(1 + 5y(y - 1))\,dy = 0$. -/
private lemma integral_sec7_witness_xi :
    (∫ y in (0 : ℝ)..1, (y * (y - 1)) * (1 + 5 * (y * (y - 1)))) = 0 := by
  let F : ℝ → ℝ := fun y ↦
    y ^ 3 / 3 - y ^ 2 / 2 + 5 * (y ^ 5 / 5 - y ^ 4 / 2 + y ^ 3 / 3)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((y * (y - 1)) * (1 + 5 * (y * (y - 1)))) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_pow 3 y).div_const 3).sub ((hasDerivAt_pow 2 y).div_const 2)
    have h2 := (((hasDerivAt_pow 5 y).div_const 5).sub
      ((hasDerivAt_pow 4 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 3)
    exact (h1.add (h2.const_mul 5)).congr_deriv (by ring)
  have hcont : Continuous (fun y : ℝ ↦ (y * (y - 1)) * (1 + 5 * (y * (y - 1)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  norm_num

/-- Exact $L^2([0, 1])$ squared norm $\int_0^1 (1 + 5y(y - 1))^2\,dy = 1/6$. -/
private lemma integral_sec7_witness_sq :
    (∫ y in (0 : ℝ)..1, (1 + 5 * (y * (y - 1))) ^ 2) = 1 / 6 := by
  let F : ℝ → ℝ := fun y ↦
    y + 10 * (y ^ 3 / 3 - y ^ 2 / 2) + 25 * (y ^ 5 / 5 - y ^ 4 / 2 + y ^ 3 / 3)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 + 5 * (y * (y - 1))) ^ 2) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_pow 3 y).div_const 3).sub ((hasDerivAt_pow 2 y).div_const 2)
    have h2 := (((hasDerivAt_pow 5 y).div_const 5).sub
      ((hasDerivAt_pow 4 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 3)
    exact (((hasDerivAt_id' y).add (h1.const_mul 10)).add (h2.const_mul 25)).congr_deriv (by ring)
  have hcont : Continuous (fun y : ℝ ↦ (1 + 5 * (y * (y - 1))) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  norm_num

/-- Joint non-vacuity witness for the exact Section 7 closed-loop system
(`\eqref{osysuiota-toy}`–`\eqref{osysbc-toy}` and line 1123): $u(t, x, y) = \varphi(x - t)
(1 + 5y(y - 1))$ and $v(t, x) = 0$ satisfy all regularity, PDE, boundary, and feedback
hypotheses simultaneously with $u(0) \ne 0$ and $\|(u(0), v(0))\|_{x,y} > 0$. -/
theorem sec7_nonvacuous_witness :
    ∃ (u : ℝ → ℝ → EnsembleL2) (v : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 1 (Function.uncurry u) univ ∧
      ContDiffOn ℝ 1 (Function.uncurry v) univ ∧
      IsOriginalEnsembleSystem
        (ensembleMultOp sec7Lam sec7_data_continuous.1)
        (ensembleIntegralOp sec7Theta3 sec7_data_continuous.2.2.2.2.1)
        (liftScalarProfile sec7W) (liftScalarProfile sec7Xi)
        sec7Mu (embedContinuousUnitIcc sec7Q sec7_data_continuous.2.2.2.2.2)
        (fun t ↦ 35 * ∫ x in (0 : ℝ)..1,
          (Real.exp (35 * x / Real.pi ^ 2) * (∫ y in (0 : ℝ)..1, y * (y - 1) * u t x y) +
            (1 / (2 * Real.pi ^ 2)) * v t x))
        u v ∧
      u 0 ≠ 0 ∧ 0 < jointSpatialNorm (u 0) (v 0) := by
  have hψ_cont : ContinuousOn (fun y : ℝ ↦ 1 + 5 * (y * (y - 1))) unitIcc :=
    (Continuous.continuousOn (by fun_prop))
  let ψ₀ : EnsembleL2 := embedContinuousUnitIcc (fun y : ℝ ↦ 1 + 5 * (y * (y - 1))) hψ_cont
  let u : ℝ → ℝ → EnsembleL2 := fun t x ↦ c1Ramp (x - t) • ψ₀
  let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  refine ⟨u, v, ?_, contDiffOn_const, ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 - p.1) := contDiff_snd.sub contDiff_fst
    exact ((contDiff_c1Ramp.comp hlin).smul contDiff_const).contDiffOn
  · rw [isOriginalEnsembleSystem_iff]
    refine ⟨fun t _ x hx ↦ ?_, fun t ht ↦ ?_⟩
    · refine ⟨-(2 * max 0 (x - t)) • ψ₀, (2 * max 0 (x - t)) • ψ₀, 0, 0, ?_, ?_,
        hasDerivAt_const t _, hasDerivAt_const x _, ?_, ?_⟩
      · have harg : HasDerivAt (fun τ ↦ x - τ) (-1) t :=
          ((hasDerivAt_const t x).sub (hasDerivAt_id' t)).congr_deriv (zero_sub _)
        exact (((hasDerivAt_c1Ramp (x - t)).comp t harg).smul_const ψ₀).congr_deriv
          (by rw [mul_neg_one, neg_smul])
      · have harg : HasDerivAt (fun ξ ↦ ξ - t) 1 x :=
          ((hasDerivAt_id' x).sub (hasDerivAt_const x t)).congr_deriv (sub_zero _)
        exact (((hasDerivAt_c1Ramp (x - t)).comp x harg).smul_const ψ₀).congr_deriv
          (by rw [mul_one])
      · have hmult : ensembleMultOp sec7Lam sec7_data_continuous.1 x ((2 * max 0 (x - t)) • ψ₀) =
            (2 * max 0 (x - t)) • ψ₀ := by
          ext1
          filter_upwards [coeFn_ensembleMultOp sec7Lam sec7_data_continuous.1 hx
            ((2 * max 0 (x - t)) • ψ₀)] with y hy
          rw [hy, sec7Lam_apply, one_mul]
        have htheta : ensembleIntegralOp sec7Theta3 sec7_data_continuous.2.2.2.2.1 x (u t x) =
            0 := by
          ext1
          filter_upwards [coeFn_ensembleIntegralOp sec7Theta3 sec7_data_continuous.2.2.2.2.1 hx
            (u t x), Lp.coeFn_zero (E := ℝ) (p := 2) (μ := unitIccMeasure)] with y hy hzero
          rw [hy, hzero, Pi.zero_apply]
          have hcoea : (fun η ↦ sec7Theta3 x y η * (u t x) η) =ᵐ[unitIccMeasure]
              fun η ↦ (x ^ 3 * (x + 1) * (y - 1 / 2) * c1Ramp (x - t)) *
                ((η - 1 / 2) * (1 + 5 * (η * (η - 1)))) := by
            filter_upwards [Lp.coeFn_smul (c1Ramp (x - t)) ψ₀,
              coeFn_embedContinuousUnitIcc _ hψ_cont] with η hs hψ
            rw [hs, Pi.smul_apply, smul_eq_mul, hψ]
            simp only [sec7Theta3_apply]
            ring
          rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
          rw [integral_congr_ae hcoea, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_const_mul, integral_sec7_witness_orthog, mul_zero]
        rw [hmult, htheta, neg_smul, neg_add_cancel, zero_smul, add_zero]
      · simp only [sec7Mu_apply, mul_zero, sub_self]
        have hXi_sl : ContinuousOn (sec7Xi x) unitIcc :=
          sec7_data_continuous.2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy ↦ ⟨hx, hy⟩
        rw [liftScalarProfile_eq_embed hXi_sl, inner_embedContinuousUnitIcc_left (sec7Xi x) hXi_sl]
        have hcoea : (fun y ↦ sec7Xi x y * (u t x) y) =ᵐ[unitIccMeasure]
            fun y ↦ (-70 * Real.exp (35 * x / Real.pi ^ 2) * c1Ramp (x - t)) *
              ((y * (y - 1)) * (1 + 5 * (y * (y - 1)))) := by
          filter_upwards [Lp.coeFn_smul (c1Ramp (x - t)) ψ₀,
            coeFn_embedContinuousUnitIcc _ hψ_cont] with y hs hψ
          rw [hs, Pi.smul_apply, smul_eq_mul, hψ]
          simp only [sec7Xi_apply]
          ring
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
          integral_congr_ae hcoea, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, integral_sec7_witness_xi, mul_zero]
    · constructor
      · dsimp [u, v]
        rw [zero_sub, c1Ramp_of_nonpos (neg_nonpos.2 ht), zero_smul, zero_smul]
      · dsimp [v]
        have hint0 : ∀ x : ℝ,
            Real.exp (35 * x / Real.pi ^ 2) * (∫ y in (0 : ℝ)..1, y * (y - 1) * (u t x) y) +
              1 / (2 * Real.pi ^ 2) * 0 = 0 := fun x ↦ by
          have hcoea : (fun y ↦ y * (y - 1) * (u t x) y) =ᵐ[unitIccMeasure]
              fun y ↦ c1Ramp (x - t) * ((y * (y - 1)) * (1 + 5 * (y * (y - 1)))) := by
            filter_upwards [Lp.coeFn_smul (c1Ramp (x - t)) ψ₀,
              coeFn_embedContinuousUnitIcc _ hψ_cont] with y hs hψ
            rw [hs, Pi.smul_apply, smul_eq_mul, hψ]
            ring
          rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
            integral_congr_ae hcoea, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_const_mul, integral_sec7_witness_xi, mul_zero,
            mul_zero, mul_zero, add_zero]
        simp_rw [hint0]
        simp
  · have hψ_sq : ‖ψ₀‖ ^ 2 = 1 / 6 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      rw [intervalIntegral.integral_congr fun y _ ↦ (sq _).symm, integral_sec7_witness_sq]
    intro hu0
    have h1 : u 0 1 = 0 := congrFun hu0 1
    dsimp [u] at h1
    rw [sub_zero, c1Ramp_of_nonneg zero_le_one, one_pow, one_smul] at h1
    rw [h1, norm_zero, zero_pow two_ne_zero] at hψ_sq
    norm_num at hψ_sq
  · have hψ_sq : ‖ψ₀‖ ^ 2 = 1 / 6 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      rw [intervalIntegral.integral_congr fun y _ ↦ (sq _).symm, integral_sec7_witness_sq]
    have hsq_pos : 0 < jointSpatialNorm (u 0) (v 0) ^ 2 := by
      rw [jointSpatialNorm_sq]
      have heq : (∫ x in (0 : ℝ)..1, (‖u 0 x‖ ^ 2 + v 0 x ^ 2)) =
          (1 / 6 : ℝ) * ∫ x in (0 : ℝ)..1, x ^ 4 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le zero_le_one] at hx
        dsimp [u, v]
        rw [sub_zero, c1Ramp_of_nonneg hx.1, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg x), mul_pow, hψ_sq]
        ring
      have hint_x4 : (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 5 := by
        rw [integral_pow]; norm_num
      rw [heq, hint_x4]
      norm_num
    rw [← Real.sqrt_sq (jointSpatialNorm_nonneg (u 0) (v 0))]
    exact Real.sqrt_pos.2 hsq_pos

/-! ### 4. Full $(u \ne 0, v \ne 0)$ Witness with All Eight Parameters Non-Zero -/

private lemma contDiff_one_of_partialDerivs
    {G Gt Gx : ℝ × ℝ → ℝ}
    (hGt_cont : Continuous Gt) (hGx_cont : Continuous Gx)
    (hGt_deriv : ∀ p : ℝ × ℝ, HasDerivAt (fun τ ↦ G (τ, p.2)) (Gt p) p.1)
    (hGx_deriv : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ G (p.1, y)) (Gx p) p.2) :
    ContDiff ℝ 1 G := by
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    Gt p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gx p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cont : Continuous L :=
    (hGt_cont.smul continuous_const).add (hGx_cont.smul continuous_const)
  have hL_deriv : ∀ p₀ : ℝ × ℝ, HasFDerivAt G (L p₀) p₀ := by
    intro p₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r₁, hr₁, hball₁⟩ :=
      Metric.continuousAt_iff.1 hGt_cont.continuousAt (c / 2) (half_pos hc)
    obtain ⟨r₂, hr₂, hball₂⟩ :=
      Metric.continuousAt_iff.1 hGx_cont.continuousAt (c / 2) (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hr₁ hr₂)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hh
    let φ₁ : ℝ → ℝ := fun τ ↦ G (τ, p₀.2 + h.2) - τ * Gt p₀
    have hφ₁_d : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1),
        HasDerivWithinAt φ₁ (Gt (τ, p₀.2 + h.2) - Gt p₀) (uIcc p₀.1 (p₀.1 + h.1)) τ :=
      fun τ _ ↦ ((hGt_deriv (τ, p₀.2 + h.2)).sub
        (((hasDerivAt_id' τ).mul_const (Gt p₀)).congr_deriv (by ring))).hasDerivWithinAt
    have hφ₁_b : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1), ‖Gt (τ, p₀.2 + h.2) - Gt p₀‖ ≤ c / 2 :=
      fun τ hτ ↦ by
        have hτ_le : |τ - p₀.1| ≤ |h.1| := by
          rcases mem_uIcc.1 hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.1]
          · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.1]
        have hdist : dist (τ, p₀.2 + h.2) p₀ < r₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, max_lt_iff]
          exact ⟨lt_of_le_of_lt hτ_le (hh.1.trans_le (min_le_left _ _)),
            hh.2.trans_le (min_le_left _ _)⟩
        exact (Real.dist_eq _ _ ▸ hball₁ hdist).le
    have hmvt₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ₁_d hφ₁_b
      (convex_uIcc p₀.1 (p₀.1 + h.1)) left_mem_uIcc right_mem_uIcc
    let φ₂ : ℝ → ℝ := fun y ↦ G (p₀.1, y) - y * Gx p₀
    have hφ₂_d : ∀ y ∈ uIcc p₀.2 (p₀.2 + h.2),
        HasDerivWithinAt φ₂ (Gx (p₀.1, y) - Gx p₀) (uIcc p₀.2 (p₀.2 + h.2)) y :=
      fun y _ ↦ ((hGx_deriv (p₀.1, y)).sub
        (((hasDerivAt_id' y).mul_const (Gx p₀)).congr_deriv (by ring))).hasDerivWithinAt
    have hφ₂_b : ∀ y ∈ uIcc p₀.2 (p₀.2 + h.2), ‖Gx (p₀.1, y) - Gx p₀‖ ≤ c / 2 :=
      fun y hy ↦ by
        have hy_le : |y - p₀.2| ≤ |h.2| := by
          rcases mem_uIcc.1 hy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.2]
          · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.2]
        have hdist : dist (p₀.1, y) p₀ < r₂ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
          exact ⟨hr₂, lt_of_le_of_lt hy_le (hh.2.trans_le (min_le_right _ _))⟩
        exact (Real.dist_eq _ _ ▸ hball₂ hdist).le
    have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ₂_d hφ₂_b
      (convex_uIcc p₀.2 (p₀.2 + h.2)) left_mem_uIcc right_mem_uIcc
    rw [add_sub_cancel_left] at hmvt₁ hmvt₂
    have hL_eq : G (p₀ + h) - G p₀ - L p₀ h =
        (φ₁ (p₀.1 + h.1) - φ₁ p₀.1) + (φ₂ (p₀.2 + h.2) - φ₂ p₀.2) := by
      dsimp [φ₁, φ₂, L]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      change G (p₀.1 + h.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - (Gt p₀ * h.1 + Gx p₀ * h.2) = _
      ring
    rw [hL_eq]
    calc ‖(φ₁ (p₀.1 + h.1) - φ₁ p₀.1) + (φ₂ (p₀.2 + h.2) - φ₂ p₀.2)‖
        ≤ ‖φ₁ (p₀.1 + h.1) - φ₁ p₀.1‖ + ‖φ₂ (p₀.2 + h.2) - φ₂ p₀.2‖ := norm_add_le _ _
      _ ≤ (c / 2) * ‖h.1‖ + (c / 2) * ‖h.2‖ := add_le_add hmvt₁ hmvt₂
      _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add
          (mul_le_mul_of_nonneg_left (norm_fst_le h) (half_pos hc).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le h) (half_pos hc).le)
      _ = c * ‖h‖ := by ring
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hL_deriv p).differentiableAt, ?_⟩
  have heq : fderiv ℝ G = L := funext fun p ↦ (hL_deriv p).fderiv
  rwa [heq]

private lemma hasDerivAt_param_integral {F Ft : ℝ → ℝ → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hFt_cont : Continuous (Function.uncurry Ft))
    (hdiff : ∀ t ξ : ℝ, HasDerivAt (fun τ ↦ F τ ξ) (Ft t ξ) t)
    (t₀ x : ℝ) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..x, F t ξ) (∫ ξ in (0 : ℝ)..x, Ft t₀ ξ) t₀ := by
  let K : Set (ℝ × ℝ) := Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc 0 x
  have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFt_cont.continuousOn
  have hs : Icc (t₀ - 1) (t₀ + 1) ∈ nhds t₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.mono hs fun t _ ↦
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hFt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ hξ t ht ↦
      hM (t, ξ) ⟨ht, Set.uIoc_subset_uIcc hξ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ _ t _ ↦ hdiff t ξ)).2

private lemma integral_halfMinus : (∫ y in (0 : ℝ)..1, (y - 1 / 2 : ℝ)) = 0 := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2 - τ / 2) (y - 1 / 2) y := fun y _ ↦
    (((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_id' y).div_const 2)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
  norm_num

private lemma integral_halfMinus_sq : (∫ y in (0 : ℝ)..1, (y - 1 / 2 : ℝ) ^ 2) = 1 / 12 := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ (τ - 1 / 2) ^ 3 / 3) ((y - 1 / 2) ^ 2) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ - 1 / 2) 1 y :=
      ((hasDerivAt_id' y).sub (hasDerivAt_const y (1 / 2 : ℝ))).congr_deriv (sub_zero _)
    exact ((hlin.pow 3).div_const 3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _)]
  norm_num

private lemma intervalIntegral_triangular_swap_unit {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..ξ, f ξ η) =
      ∫ η in (0 : ℝ)..1, ∫ ξ in η..1, f ξ η := by
  classical
  let H : ℝ → ℝ → ℝ := fun ξ η ↦ if η ≤ ξ then f ξ η else 0
  have hint_on : IntegrableOn (Function.uncurry f) (uIoc 0 1 ×ˢ uIoc 0 1) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioc_subset_Icc_self)
        (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioc_subset_Icc_self))
  have hH_meas : AEStronglyMeasurable (Function.uncurry H)
      (volume.restrict (uIoc 0 1 ×ˢ uIoc 0 1)) := by
    have h_eq : Function.uncurry H =
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry f) := by
      ext ⟨ξ, η⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  obtain ⟨B, hB⟩ := (isCompact_unitIcc.prod isCompact_unitIcc).exists_bound_of_continuousOn
    hf.continuousOn
  have hH_int : IntegrableOn (Function.uncurry H) (uIoc 0 1 ×ˢ uIoc 0 1) volume := by
    have hfin : volume (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨ξ, η⟩ hmem ↦ ?_
    rw [uIoc_of_le zero_le_one] at hmem
    dsimp [H, Function.uncurry]; split_ifs
    · exact (hB (ξ, η) ⟨Ioc_subset_Icc_self hmem.1, Ioc_subset_Icc_self hmem.2⟩).trans
        (le_max_left _ _)
    · simp
  have hL : (∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1, H ξ η) =
      ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..ξ, f ξ η := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ξ hξ ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hξ
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hξ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hξ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun η hη ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]; by_cases hle : η ≤ ξ <;> simp [hle, hη.1]
  have hR : (∫ η in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..1, H ξ η) =
      ∫ η in (0 : ℝ)..1, ∫ ξ in η..1, f ξ η := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hη
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hη.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hη.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (by simp : volume {ξ : ℝ | ¬ ξ ≠ η} = 0)] with ξ hξne hξ
    simp only [H, Set.indicator_apply, mem_Ioc]; by_cases hle : η ≤ ξ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hξne), hξ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  rw [← hL, ← hR, intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := 1) (c := 0)
    (d := 1) hH_int]

private noncomputable def nzBeta (t x : ℝ) : ℝ := c1Ramp (1 - t - x)

private noncomputable def nzA (t x : ℝ) : ℝ := Real.exp (2 * x) * c1Ramp (1 - t + x)

private noncomputable def nzAt (t x : ℝ) : ℝ :=
  Real.exp (2 * x) * (-(2 * max 0 (1 - t + x)))

private noncomputable def nzAx (t x : ℝ) : ℝ :=
  2 * Real.exp (2 * x) * c1Ramp (1 - t + x) + Real.exp (2 * x) * (2 * max 0 (1 - t + x))

private noncomputable def nzVInt (t x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, Real.exp (-ξ) * (nzBeta t ξ + nzA t ξ)

private noncomputable def nzV (t x : ℝ) : ℝ := nzBeta t x + Real.exp x * nzVInt t x

private noncomputable def nzVt (t x : ℝ) : ℝ :=
  -(2 * max 0 (1 - t - x)) +
    Real.exp x * ∫ ξ in (0 : ℝ)..x, Real.exp (-ξ) * (-(2 * max 0 (1 - t - ξ)) + nzAt t ξ)

private noncomputable def nzVx (t x : ℝ) : ℝ :=
  -(2 * max 0 (1 - t - x)) + Real.exp x * nzVInt t x + (nzBeta t x + nzA t x)

private noncomputable def nzBBase (τ x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, nzV (τ + s) s

private noncomputable def nzB (t x : ℝ) : ℝ := nzBBase (t - x) x

private lemma nzBeta_contDiff : ContDiff ℝ 1 (Function.uncurry nzBeta) :=
  contDiff_c1Ramp.comp ((contDiff_const.sub contDiff_fst).sub contDiff_snd)

private lemma nzA_contDiff : ContDiff ℝ 1 (Function.uncurry nzA) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
    (contDiff_c1Ramp.comp ((contDiff_const.sub contDiff_fst).add contDiff_snd))

private lemma nzBeta_hasDerivAt_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ nzBeta τ x) (-(2 * max 0 (1 - t - x))) t := by
  have harg : HasDerivAt (fun τ ↦ 1 - τ - x) (-1) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).sub
      (hasDerivAt_const t x)).congr_deriv (by ring)
  refine ((hasDerivAt_c1Ramp (1 - t - x)).comp t harg).congr_deriv ?_
  ring

private lemma nzBeta_hasDerivAt_x (t x : ℝ) :
    HasDerivAt (fun ξ ↦ nzBeta t ξ) (-(2 * max 0 (1 - t - x))) x := by
  have harg : HasDerivAt (fun ξ ↦ 1 - t - ξ) (-1) x :=
    ((hasDerivAt_const x (1 - t)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
  refine ((hasDerivAt_c1Ramp (1 - t - x)).comp x harg).congr_deriv ?_
  ring

private lemma nzA_hasDerivAt_t (t x : ℝ) : HasDerivAt (fun τ ↦ nzA τ x) (nzAt t x) t := by
  have harg : HasDerivAt (fun τ ↦ 1 - τ + x) (-1) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
      (hasDerivAt_const t x)).congr_deriv (by ring)
  refine (((hasDerivAt_c1Ramp (1 - t + x)).comp t harg).const_mul
    (Real.exp (2 * x))).congr_deriv ?_
  dsimp [nzAt]
  ring

private lemma nzA_hasDerivAt_x (t x : ℝ) : HasDerivAt (fun ξ ↦ nzA t ξ) (nzAx t x) x := by
  have h2x : HasDerivAt (fun ξ : ℝ ↦ 2 * ξ) 2 x :=
    ((hasDerivAt_id' x).const_mul 2).congr_deriv (mul_one _)
  have hexp : HasDerivAt (fun ξ ↦ Real.exp (2 * ξ)) (2 * Real.exp (2 * x)) x :=
    ((Real.hasDerivAt_exp (2 * x)).comp x h2x).congr_deriv (mul_comm _ _)
  have harg : HasDerivAt (fun ξ ↦ 1 - t + ξ) 1 x :=
    ((hasDerivAt_const x (1 - t)).add (hasDerivAt_id' x)).congr_deriv (zero_add _)
  have hr : HasDerivAt (fun ξ ↦ c1Ramp (1 - t + ξ)) (2 * max 0 (1 - t + x)) x :=
    ((hasDerivAt_c1Ramp (1 - t + x)).comp x harg).congr_deriv (mul_one _)
  exact hexp.mul hr

private lemma nzVInt_hasDerivAt_t (p : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ nzVInt τ p.2)
      (∫ ξ in (0 : ℝ)..p.2, Real.exp (-ξ) * (-(2 * max 0 (1 - p.1 - ξ)) + nzAt p.1 ξ)) p.1 := by
  refine hasDerivAt_param_integral
    (F := fun τ ξ ↦ Real.exp (-ξ) * (nzBeta τ ξ + nzA τ ξ))
    (Ft := fun τ ξ ↦ Real.exp (-ξ) * (-(2 * max 0 (1 - τ - ξ)) + nzAt τ ξ)) ?_ ?_
    (fun t ξ ↦ ((nzBeta_hasDerivAt_t t ξ).add (nzA_hasDerivAt_t t ξ)).const_mul (Real.exp (-ξ)))
    p.1 p.2
  · exact (Real.continuous_exp.comp continuous_snd.neg).mul
      (nzBeta_contDiff.continuous.add nzA_contDiff.continuous)
  · dsimp [Function.uncurry, nzAt]; fun_prop

private lemma nzVInt_hasDerivAt_x (p : ℝ × ℝ) :
    HasDerivAt (fun ξ ↦ nzVInt p.1 ξ) (Real.exp (-p.2) * (nzBeta p.1 p.2 + nzA p.1 p.2)) p.2 := by
  have hc : Continuous (fun ξ ↦ Real.exp (-ξ) * (nzBeta p.1 ξ + nzA p.1 ξ)) :=
    (Real.continuous_exp.comp continuous_neg).mul
      ((nzBeta_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).add
        (nzA_contDiff.continuous.comp (continuous_const.prodMk continuous_id)))
  exact (hc.integral_hasStrictDerivAt 0 p.2).hasDerivAt

private lemma nzVInt_contDiff : ContDiff ℝ 1 (Function.uncurry nzVInt) := by
  refine contDiff_one_of_partialDerivs ?_ ?_ nzVInt_hasDerivAt_t nzVInt_hasDerivAt_x
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd
    dsimp [Function.uncurry, nzAt]; fun_prop
  · exact (Real.continuous_exp.comp continuous_snd.neg).mul
      (nzBeta_contDiff.continuous.add nzA_contDiff.continuous)

private lemma nzV_contDiff : ContDiff ℝ 1 (Function.uncurry nzV) :=
  nzBeta_contDiff.add ((Real.contDiff_exp.comp contDiff_snd).mul nzVInt_contDiff)

private lemma nzV_hasDerivAt_t (t x : ℝ) : HasDerivAt (fun τ ↦ nzV τ x) (nzVt t x) t :=
  (nzBeta_hasDerivAt_t t x).add ((nzVInt_hasDerivAt_t (t, x)).const_mul (Real.exp x))

private lemma nzV_hasDerivAt_x (t x : ℝ) : HasDerivAt (fun ξ ↦ nzV t ξ) (nzVx t x) x := by
  have hmul := (Real.hasDerivAt_exp x).mul (nzVInt_hasDerivAt_x (t, x))
  refine ((nzBeta_hasDerivAt_x t x).add hmul).congr_deriv ?_
  dsimp [nzVx]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc -(2 * max 0 (1 - t - x)) +
        (Real.exp x * nzVInt t x + Real.exp x * (Real.exp (-x) * (nzBeta t x + nzA t x)))
      = -(2 * max 0 (1 - t - x)) + Real.exp x * nzVInt t x +
          (Real.exp x * Real.exp (-x)) * (nzBeta t x + nzA t x) := by ring
    _ = -(2 * max 0 (1 - t - x)) + Real.exp x * nzVInt t x + (nzBeta t x + nzA t x) := by
          rw [hexp, one_mul]

private lemma nzVt_continuous : Continuous (Function.uncurry nzVt) := by
  have hi : Continuous (fun p : ℝ × ℝ ↦
      ∫ ξ in (0 : ℝ)..p.2, Real.exp (-ξ) * (-(2 * max 0 (1 - p.1 - ξ)) + nzAt p.1 ξ)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd
    dsimp [Function.uncurry, nzAt]; fun_prop
  change Continuous (fun p : ℝ × ℝ ↦
    -(2 * max 0 (1 - p.1 - p.2)) + Real.exp p.2 *
      ∫ ξ in (0 : ℝ)..p.2, Real.exp (-ξ) * (-(2 * max 0 (1 - p.1 - ξ)) + nzAt p.1 ξ))
  have hbetat : Continuous (fun p : ℝ × ℝ ↦ -(2 * max 0 (1 - p.1 - p.2))) := by fun_prop
  exact hbetat.add ((Real.continuous_exp.comp continuous_snd).mul hi)

private lemma nzBBase_hasDerivAt_t (q : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ nzBBase τ q.2) (∫ s in (0 : ℝ)..q.2, nzVt (q.1 + s) s) q.1 :=
  hasDerivAt_param_integral
    (F := fun τ s ↦ nzV (τ + s) s) (Ft := fun τ s ↦ nzVt (τ + s) s)
    (nzV_contDiff.continuous.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd))
    (nzVt_continuous.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd))
    (fun τ s ↦ by
      have harg : HasDerivAt (fun r ↦ r + s) 1 τ :=
        ((hasDerivAt_id' τ).add (hasDerivAt_const τ s)).congr_deriv (add_zero _)
      exact ((nzV_hasDerivAt_t (τ + s) s).comp τ harg).congr_deriv (mul_one _)) q.1 q.2

private lemma nzBBase_hasDerivAt_x (q : ℝ × ℝ) :
    HasDerivAt (fun ξ ↦ nzBBase q.1 ξ) (nzV (q.1 + q.2) q.2) q.2 := by
  have hc : Continuous (fun s ↦ nzV (q.1 + s) s) :=
    nzV_contDiff.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_id)
  exact (hc.integral_hasStrictDerivAt 0 q.2).hasDerivAt

private lemma nzBBase_contDiff : ContDiff ℝ 1 (Function.uncurry nzBBase) := by
  refine contDiff_one_of_partialDerivs ?_ ?_ nzBBase_hasDerivAt_t nzBBase_hasDerivAt_x
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd
    exact nzVt_continuous.comp
      (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk continuous_snd)
  · exact nzV_contDiff.continuous.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd)

private lemma nzB_contDiff : ContDiff ℝ 1 (Function.uncurry nzB) :=
  nzBBase_contDiff.comp ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)

private lemma nzB_hasDerivAt_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ nzB τ x) (∫ s in (0 : ℝ)..x, nzVt (t - x + s) s) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ τ - x) 1 t :=
    ((hasDerivAt_id' t).sub (hasDerivAt_const t x)).congr_deriv (sub_zero _)
  exact ((nzBBase_hasDerivAt_t (t - x, x)).comp t harg).congr_deriv (mul_one _)

private lemma nzB_hasDerivAt_x (t x : ℝ) :
    HasDerivAt (fun ξ ↦ nzB t ξ) (-(∫ s in (0 : ℝ)..x, nzVt (t - x + s) s) + nzV t x) x := by
  have hfd := ((nzBBase_contDiff.differentiable one_ne_zero).differentiableAt
    (x := (t - x, x))).hasFDerivAt
  have hline1 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : ℝ)) (t - x) :=
    (hasDerivAt_id' (t - x)).prodMk (hasDerivAt_const (t - x) x)
  have hline2 : HasDerivAt (fun ξ : ℝ ↦ (t - x, ξ)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x (t - x)).prodMk (hasDerivAt_id' x)
  have hL1 := (nzBBase_hasDerivAt_t (t - x, x)).unique
    (by simpa [Function.comp_def] using hfd.comp_hasDerivAt (t - x) hline1)
  have hL2 := (nzBBase_hasDerivAt_x (t - x, x)).unique
    (by simpa [Function.comp_def] using hfd.comp_hasDerivAt x hline2)
  have hline : HasDerivAt (fun ξ : ℝ ↦ (t - ξ, ξ)) ((-1 : ℝ), (1 : ℝ)) x := by
    refine (((hasDerivAt_const x t).sub (hasDerivAt_id' x)).congr_deriv ?_).prodMk
      (hasDerivAt_id' x)
    ring
  have hcomp := hfd.comp_hasDerivAt (f := fun ξ ↦ (t - ξ, ξ)) x hline
  have hlin : fderiv ℝ (Function.uncurry nzBBase) (t - x, x) ((-1 : ℝ), (1 : ℝ)) =
      -(∫ s in (0 : ℝ)..x, nzVt (t - x + s) s) + nzV (t - x + x) x := by
    have hv1 : ((-1 : ℝ), (1 : ℝ)) = -(1, 0) + (0, 1) := by ext <;> norm_num
    rw [hv1, map_add, map_neg, ← hL1, ← hL2]
  rw [hlin] at hcomp
  simpa [nzB, Function.comp_def, sub_add_cancel] using hcomp

/-- Full non-vacuity witness with all eight parameters $(\lambda, \mu, q, W, \Xi, \theta, k,
\tilde{k})$ simultaneously non-zero and both $u(0) \ne 0$ and $v(0) \ne 0$. -/
theorem full_nonzero_parameters_nonvacuous_witness :
    ∃ (lam lam_x W Xi : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
      (mu mu_deriv q : ℝ → ℝ) (k : ℝ → ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ)
      (u : ℝ → ℝ → EnsembleL2) (v : ℝ → ℝ → ℝ)
      (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
      (hθ3_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
        (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
      (hq_cont : ContinuousOn q unitIcc),
      lam 0 0 ≠ 0 ∧ mu 0 ≠ 0 ∧ q 1 ≠ 0 ∧ W 0 0 ≠ 0 ∧
      Xi 0 1 ≠ 0 ∧ θ3 0 1 1 ≠ 0 ∧ k 0 0 1 ≠ 0 ∧ kTilde 0 0 ≠ 0 ∧
      IsScalarKernelPDESolution lam lam_x W Xi θ3 mu mu_deriv q k kTilde ∧
      ContDiffOn ℝ 1 (Function.uncurry u) univ ∧
      ContDiffOn ℝ 1 (Function.uncurry v) univ ∧
      IsOriginalEnsembleSystem
        (ensembleMultOp lam hlam_cont) (ensembleIntegralOp θ3 hθ3_cont)
        (liftScalarProfile W) (liftScalarProfile Xi) mu (embedContinuousUnitIcc q hq_cont)
        (backsteppingFeedback (liftScalarKernel k) kTilde u v) u v ∧
      u 0 ≠ 0 ∧ v 0 ≠ 0 ∧ 0 < jointSpatialNorm (u 0) (v 0) := by
  let lam : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let lam_x : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let mu : ℝ → ℝ := fun _ ↦ 1
  let mu_deriv : ℝ → ℝ := fun _ ↦ 0
  let q : ℝ → ℝ := fun y ↦ y - 1 / 2
  let W : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let Xi : ℝ → ℝ → ℝ := fun _ y ↦ -24 * (y - 1 / 2)
  let θ3 : ℝ → ℝ → ℝ → ℝ := fun _ y η ↦ 24 * (y - 1 / 2) * (η - 1 / 2)
  let k : ℝ → ℝ → ℝ → ℝ := fun _ _ y ↦ 12 * (y - 1 / 2)
  let kTilde : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hlam_c : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    continuousOn_const
  have hθ3_c : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc) :=
    (Continuous.continuousOn (by dsimp [θ3]; fun_prop))
  have hq_c : ContinuousOn q unitIcc := (Continuous.continuousOn (by dsimp [q]; fun_prop))
  have h1_c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) unitIcc := continuousOn_const
  let e1 : EnsembleL2 := embedContinuousUnitIcc (fun _ ↦ (1 : ℝ)) h1_c
  let eq_vec : EnsembleL2 := embedContinuousUnitIcc q hq_c
  have heq_sq : ‖eq_vec‖ ^ 2 = 1 / 12 := by
    rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
    have hsq : (fun y : ℝ ↦ q y * q y) = fun y ↦ (y - 1 / 2) ^ 2 := by ext y; dsimp [q]; ring
    rw [hsq, integral_halfMinus_sq]
  let u : ℝ → ℝ → EnsembleL2 := fun t x ↦ nzA t x • eq_vec + nzB t x • e1
  have hu_cd : ContDiff ℝ 1 (Function.uncurry u) :=
    (nzA_contDiff.smul contDiff_const).add (nzB_contDiff.smul contDiff_const)
  have hbeta_slice_cont : ∀ t : ℝ, Continuous (nzBeta t) := fun t ↦
    nzBeta_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have ha_slice_cont : ∀ t : ℝ, Continuous (nzA t) := fun t ↦
    nzA_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hat_slice_cont : ∀ t : ℝ, Continuous (nzAt t) := fun t ↦ by
    change Continuous (fun x ↦ Real.exp (2 * x) * (-(2 * max 0 (1 - t + x)))); fun_prop
  have hbetat_slice_cont : ∀ t : ℝ, Continuous (fun ξ : ℝ ↦ -(2 * max 0 (1 - t - ξ))) :=
    fun t ↦ by fun_prop
  refine ⟨lam, lam_x, W, Xi, θ3, mu, mu_deriv, q, k, kTilde, u, nzV, hlam_c, hθ3_c, hq_c,
    one_ne_zero, one_ne_zero, by norm_num [q], one_ne_zero, by norm_num [Xi],
    by norm_num [θ3], by norm_num [k], one_ne_zero, ?_, hu_cd.contDiffOn,
    nzV_contDiff.contDiffOn, ?_, ?_, ?_, ?_⟩
  · rw [isScalarKernelPDESolution_iff]
    refine ⟨fun p _ ↦ ?_, fun p _ y _ ↦ ?_, fun _ _ y _ ↦ ?_, fun x _ ↦ ?_⟩
    · refine ⟨0, 0, hasDerivAt_const p.1 _, hasDerivAt_const p.2 _, ?_⟩
      have heq : (fun y ↦ W p.2 y * k p.1 p.2 y) = fun y ↦ 12 * (y - 1 / 2) := by
        ext y; simp [W, k]
      rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus]
      simp [mu, mu_deriv]
    · refine ⟨0, 0, hasDerivAt_const p.1 _, hasDerivAt_const p.2 _, ?_⟩
      have heq : (fun η ↦ θ3 p.2 η y * k p.1 p.2 η) =
          fun η ↦ (288 * (y - 1 / 2)) * (η - 1 / 2) ^ 2 := by
        ext η; dsimp [θ3, k]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus_sq]
      dsimp [mu, lam, lam_x, Xi, kTilde]
      ring
    · dsimp [k, Xi, lam, mu]; ring
    · have heq : (fun y ↦ q y * lam 0 y * k x 0 y) = fun y ↦ 12 * (y - 1 / 2) ^ 2 := by
        ext y; dsimp [q, lam, k]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus_sq]
      dsimp [kTilde, mu]; norm_num
  · rw [isOriginalEnsembleSystem_iff]
    refine ⟨fun t _ x hx ↦ ?_, fun t ht ↦ ?_⟩
    · set Bτ : ℝ := ∫ s in (0 : ℝ)..x, nzVt (t - x + s) s
      refine ⟨nzAt t x • eq_vec + Bτ • e1,
        nzAx t x • eq_vec + (-Bτ + nzV t x) • e1, nzVt t x, nzVx t x, ?_, ?_,
        nzV_hasDerivAt_t t x, nzV_hasDerivAt_x t x, ?_, ?_⟩
      · exact ((nzA_hasDerivAt_t t x).smul_const eq_vec).add
          ((nzB_hasDerivAt_t t x).smul_const e1)
      · exact ((nzA_hasDerivAt_x t x).smul_const eq_vec).add
          ((nzB_hasDerivAt_x t x).smul_const e1)
      · have hmult : ensembleMultOp lam hlam_c x (nzAx t x • eq_vec + (-Bτ + nzV t x) • e1) =
            nzAx t x • eq_vec + (-Bτ + nzV t x) • e1 := by
          ext1
          filter_upwards [coeFn_ensembleMultOp lam hlam_c hx
            (nzAx t x • eq_vec + (-Bτ + nzV t x) • e1)] with y hy
          rw [hy]; dsimp [lam]; ring
        have htheta : ensembleIntegralOp θ3 hθ3_c x (u t x) = (2 * nzA t x) • eq_vec := by
          ext1
          filter_upwards [coeFn_ensembleIntegralOp θ3 hθ3_c hx (u t x),
            Lp.coeFn_smul (2 * nzA t x) eq_vec,
            coeFn_embedContinuousUnitIcc q hq_c] with y hy hs hqy
          rw [hy, hs, Pi.smul_apply, smul_eq_mul, hqy]
          have hcoea : (fun η ↦ θ3 x y η * (u t x) η) =ᵐ[unitIccMeasure]
              fun η ↦ (24 * (y - 1 / 2) * nzA t x) * (η - 1 / 2) ^ 2 +
                (24 * (y - 1 / 2) * nzB t x) * (η - 1 / 2) := by
            filter_upwards [Lp.coeFn_add (nzA t x • eq_vec) (nzB t x • e1),
              Lp.coeFn_smul (nzA t x) eq_vec, Lp.coeFn_smul (nzB t x) e1,
              coeFn_embedContinuousUnitIcc q hq_c,
              coeFn_embedContinuousUnitIcc (fun _ : ℝ ↦ (1 : ℝ)) h1_c] with η ha hs1 hs2 hqη h1η
            rw [ha, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply,
              smul_eq_mul, hqη, h1η]
            dsimp [θ3, q]; ring
          have hint_eq : (∫ η in (0 : ℝ)..1,
              ((24 * (y - 1 / 2) * nzA t x) * (η - 1 / 2) ^ 2 +
                (24 * (y - 1 / 2) * nzB t x) * (η - 1 / 2))) = 2 * nzA t x * q y := by
            have hi1 : IntervalIntegrable
                (fun η : ℝ ↦ (24 * (y - 1 / 2) * nzA t x) * (η - 1 / 2) ^ 2) volume 0 1 :=
              Continuous.intervalIntegrable (by fun_prop) _ _
            have hi2 : IntervalIntegrable
                (fun η : ℝ ↦ (24 * (y - 1 / 2) * nzB t x) * (η - 1 / 2)) volume 0 1 :=
              Continuous.intervalIntegrable (by fun_prop) _ _
            rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul, integral_halfMinus_sq, integral_halfMinus]
            dsimp [q]; ring
          rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
            integral_congr_ae hcoea, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le zero_le_one, hint_eq]
        have hW_eq : liftScalarProfile W x = e1 := liftScalarProfile_eq_embed h1_c
        have ha_tx : nzAt t x + nzAx t x = 2 * nzA t x := by
          dsimp [nzAt, nzAx, nzA]; ring
        rw [hmult, htheta, hW_eq]
        calc (nzAt t x • eq_vec + Bτ • e1) + (nzAx t x • eq_vec + (-Bτ + nzV t x) • e1)
            = (nzAt t x + nzAx t x) • eq_vec + (Bτ + (-Bτ + nzV t x)) • e1 := by module
          _ = (2 * nzA t x) • eq_vec + nzV t x • e1 := by rw [ha_tx]; ring_nf
      · have hftc : (∫ ξ in (0 : ℝ)..x, (Real.exp (-ξ) * (nzBeta t ξ + nzA t ξ) -
              Real.exp (-ξ) * (-(2 * max 0 (1 - t - ξ)) + nzAt t ξ))) =
            Real.exp (-x) * (-nzBeta t x + nzA t x) := by
          have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
              HasDerivAt (fun s ↦ Real.exp (-s) * (-nzBeta t s + nzA t s))
                (Real.exp (-ξ) * (nzBeta t ξ + nzA t ξ) -
                  Real.exp (-ξ) * (-(2 * max 0 (1 - t - ξ)) + nzAt t ξ)) ξ := fun ξ _ ↦ by
            have he := (Real.hasDerivAt_exp (-ξ)).comp ξ (hasDerivAt_id' ξ).neg
            have hf := (nzBeta_hasDerivAt_x t ξ).neg.add (nzA_hasDerivAt_x t ξ)
            refine (he.mul hf).congr_deriv ?_
            dsimp [nzBeta, nzA, nzAt, nzAx]; ring
          have hc : Continuous (fun ξ : ℝ ↦ Real.exp (-ξ) * (nzBeta t ξ + nzA t ξ) -
              Real.exp (-ξ) * (-(2 * max 0 (1 - t - ξ)) + nzAt t ξ)) :=
            ((Real.continuous_exp.comp continuous_neg).mul
              ((hbeta_slice_cont t).add (ha_slice_cont t))).sub
              ((Real.continuous_exp.comp continuous_neg).mul
                ((hbetat_slice_cont t).add (hat_slice_cont t)))
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
          have h0 : Real.exp (-0) * (-nzBeta t 0 + nzA t 0) = 0 := by
            dsimp [nzBeta, nzA]; simp
          rw [h0, sub_zero]
        have hi1 : IntervalIntegrable (fun ξ ↦ Real.exp (-ξ) * (nzBeta t ξ + nzA t ξ))
            volume 0 x :=
          ((Real.continuous_exp.comp continuous_neg).mul
            ((hbeta_slice_cont t).add (ha_slice_cont t))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun ξ ↦ Real.exp (-ξ) *
            (-(2 * max 0 (1 - t - ξ)) + nzAt t ξ)) volume 0 x :=
          ((Real.continuous_exp.comp continuous_neg).mul
            ((hbetat_slice_cont t).add (hat_slice_cont t))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2] at hftc
        have hlhs : nzVt t x - mu x * nzVx t x = -2 * nzA t x := by
          have hexp_mul : Real.exp x * (Real.exp (-x) * (-nzBeta t x + nzA t x)) =
              -nzBeta t x + nzA t x := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          have hdiff := congrArg (fun z ↦ Real.exp x * z) hftc
          rw [mul_sub, hexp_mul] at hdiff
          dsimp [nzVt, nzVx, mu, nzV, nzVInt]
          linarith
        have hXi_c : ContinuousOn (Xi x) unitIcc :=
          Continuous.continuousOn (by dsimp [Xi]; fun_prop)
        have hrhs : ⟪liftScalarProfile Xi x, u t x⟫_ℝ = -2 * nzA t x := by
          rw [liftScalarProfile_eq_embed hXi_c, inner_add_right, inner_smul_right, inner_smul_right,
            inner_embedContinuousUnitIcc, inner_embedContinuousUnitIcc]
          have h1 : (∫ y in (0 : ℝ)..1, Xi x y * q y) = -2 := by
            have heq : (fun y ↦ Xi x y * q y) = fun y ↦ -24 * (y - 1 / 2) ^ 2 := by
              ext y; dsimp [Xi, q]; ring
            rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus_sq]
            norm_num
          have h2 : (∫ y in (0 : ℝ)..1, Xi x y * 1) = 0 := by
            have heq : (fun y ↦ Xi x y * 1) = fun y ↦ -24 * (y - 1 / 2) := by
              ext y; dsimp [Xi]; ring
            rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus, mul_zero]
          rw [h1, h2]
          ring
        rw [hlhs, hrhs]
    · constructor
      · have hb0 : nzB t 0 = 0 := by dsimp [nzB, nzBBase]; simp
        have hv0 : nzV t 0 = c1Ramp (1 - t) := by dsimp [nzV, nzVInt, nzBeta]; simp
        have ha0 : nzA t 0 = c1Ramp (1 - t) := by dsimp [nzA]; simp
        dsimp [u]
        rw [hb0, zero_smul, add_zero, ha0, hv0]
      · rw [backsteppingFeedback_apply]
        have hfb_int : ∀ ξ : ℝ,
            ⟪liftScalarKernel k 1 ξ, u t ξ⟫_ℝ + kTilde 1 ξ * nzV t ξ =
              (nzBeta t ξ + nzA t ξ) +
                ∫ η in (0 : ℝ)..ξ, Real.exp (ξ - η) * (nzBeta t η + nzA t η) := fun ξ ↦ by
          have hk_c : ContinuousOn (k 1 ξ) unitIcc :=
            Continuous.continuousOn (by dsimp [k]; fun_prop)
          rw [liftScalarKernel_eq_embed hk_c, inner_add_right, inner_smul_right, inner_smul_right,
            inner_embedContinuousUnitIcc, inner_embedContinuousUnitIcc]
          have h1 : (∫ y in (0 : ℝ)..1, k 1 ξ y * q y) = 1 := by
            have heq : (fun y ↦ k 1 ξ y * q y) = fun y ↦ 12 * (y - 1 / 2) ^ 2 := by
              ext y; dsimp [k, q]; ring
            rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus_sq]; norm_num
          have h2 : (∫ y in (0 : ℝ)..1, k 1 ξ y * 1) = 0 := by
            have heq : (fun y ↦ k 1 ξ y * 1) = fun y ↦ 12 * (y - 1 / 2) := by
              ext y; dsimp [k]; ring
            rw [heq, intervalIntegral.integral_const_mul, integral_halfMinus, mul_zero]
          rw [h1, h2]
          simp only [mul_one, mul_zero, add_zero]
          dsimp [kTilde, nzV, nzVInt]
          rw [one_mul, ← intervalIntegral.integral_const_mul]
          have heq_e : (fun η ↦ Real.exp ξ * (Real.exp (-η) * (nzBeta t η + nzA t η))) =
              fun η ↦ Real.exp (ξ - η) * (nzBeta t η + nzA t η) := by
            ext η; rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
          rw [heq_e]
          ring
        simp_rw [hfb_int]
        have hi_f : IntervalIntegrable (fun ξ ↦ nzBeta t ξ + nzA t ξ) volume 0 1 :=
          ((hbeta_slice_cont t).add (ha_slice_cont t)).intervalIntegrable _ _
        have htri_cont : Continuous (fun q : ℝ × ℝ ↦
            Real.exp (q.1 - q.2) * (nzBeta t q.2 + nzA t q.2)) :=
          (Real.continuous_exp.comp (continuous_fst.sub continuous_snd)).mul
            (((hbeta_slice_cont t).comp continuous_snd).add
              ((ha_slice_cont t).comp continuous_snd))
        have hi_tri : IntervalIntegrable
            (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, Real.exp (ξ - η) * (nzBeta t η + nzA t η)) volume 0 1 :=
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            htri_cont continuous_id).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi_f hi_tri,
          intervalIntegral_triangular_swap_unit
            (f := fun ξ η ↦ Real.exp (ξ - η) * (nzBeta t η + nzA t η)) htri_cont]
        have hinner_eval :
            (∫ η in (0 : ℝ)..1, ∫ ξ in η..1, Real.exp (ξ - η) * (nzBeta t η + nzA t η)) =
              ∫ η in (0 : ℝ)..1, (Real.exp (1 - η) - 1) * (nzBeta t η + nzA t η) := by
          refine intervalIntegral.integral_congr fun η _ ↦ ?_
          rw [intervalIntegral.integral_mul_const]
          have hd : ∀ ξ ∈ Set.uIcc η 1,
              HasDerivAt (fun s ↦ Real.exp (s - η)) (Real.exp (ξ - η)) ξ :=
            fun ξ _ ↦ by
              have harg : HasDerivAt (fun s ↦ s - η) 1 ξ :=
                ((hasDerivAt_id' ξ).sub (hasDerivAt_const ξ η)).congr_deriv (sub_zero _)
              exact ((Real.hasDerivAt_exp (ξ - η)).comp ξ harg).congr_deriv (mul_one _)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, Real.exp_zero]
        rw [hinner_eval]
        have hi_e : IntervalIntegrable (fun η ↦ (Real.exp (1 - η) - 1) * (nzBeta t η + nzA t η))
            volume 0 1 :=
          (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).sub
            continuous_const).mul
            ((hbeta_slice_cont t).add (ha_slice_cont t))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hi_f hi_e]
        have hv1 : nzV t 1 = ∫ η in (0 : ℝ)..1, Real.exp (1 - η) * (nzBeta t η + nzA t η) := by
          have hb1 : nzBeta t 1 = 0 := by
            dsimp [nzBeta]
            exact c1Ramp_of_nonpos (by linarith)
          dsimp [nzV, nzVInt]
          rw [hb1, zero_add, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun η _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
        rw [hv1]
        refine intervalIntegral.integral_congr fun η _ ↦ by ring
  · intro hu0
    have h0 : u 0 0 = 0 := congrFun hu0 0
    have hb0 : nzB 0 0 = 0 := by dsimp [nzB, nzBBase]; simp
    have ha0 : nzA 0 0 = 1 := by dsimp [nzA]; simp [c1Ramp_of_nonneg zero_le_one]
    dsimp [u] at h0
    rw [hb0, zero_smul, add_zero, ha0, one_smul] at h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at heq_sq
    norm_num at heq_sq
  · intro hv0
    have h0 : nzV 0 0 = 0 := congrFun hv0 0
    have h1 : nzV 0 0 = 1 := by dsimp [nzV, nzVInt, nzBeta]; simp [c1Ramp_of_nonneg zero_le_one]
    linarith
  · have hv0_cont : Continuous (nzV 0) :=
      nzV_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
    have hv0_1 : nzV 0 0 = 1 := by
      dsimp [nzV, nzVInt, nzBeta]; simp [c1Ramp_of_nonneg zero_le_one]
    have hu0_cont : Continuous (u 0) :=
      (nzA_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).smul continuous_const
        |>.add ((nzB_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).smul
          continuous_const)
    have hpos_int : 0 < ∫ x in (0 : ℝ)..1, (‖u 0 x‖ ^ 2 + nzV 0 x ^ 2) := by
      refine intervalIntegral.integral_pos zero_lt_one
        ((hu0_cont.norm.pow 2).add (hv0_cont.pow 2)).continuousOn
        (fun x _ ↦ by positivity) ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, by rw [hv0_1]; positivity⟩
    rw [jointSpatialNorm_def]
    exact Real.sqrt_pos.2 hpos_int

end Papers.arxiv_2307_13195
