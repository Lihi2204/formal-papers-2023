module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Akter, M. M. Rizvi, M. Forkan, "A new
   mathematical model and algorithm for the optimal path to intercept a moving target",
   arXiv:2310.17856, https://arxiv.org/abs/2310.17856. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Filter.Extr

/-!
# Optimal Control Formulation and Pontryagin Maximum Principle for Moving-Target Interception

Formalization of the continuous-time Dubins pursuer and constant-velocity straight-line target
kinematics, arc-length and signed-curvature identities, and Pontryagin's Maximum Principle (PMP)
necessary optimality conditions for moving-target interception in `arXiv:2310.17856`.

## Main declarations

* `Papers.arxiv_2310_17856.planeVec`: canonical embedding of planar coordinates `(x, y)` into
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2310_17856.IsDubinsPursuerTrajectory`: continuous-time Dubins kinematic ODEs
  and bounded signed-curvature control constraint `|u(t)| ≤ a`.
* `Papers.arxiv_2310_17856.pursuerSpeedNorm_eq` and
  `Papers.arxiv_2310_17856.pursuerArcLength_eq`: constant-speed Euclidean norm identity and
  arc-length integral `vP * (tf - t₀)`.
* `Papers.arxiv_2310_17856.unitTangent` and `Papers.arxiv_2310_17856.pursuerCurvature_eq`:
  unit tangent vector `(cos θ, sin θ)` and curvature identity `‖Ṫ(t)‖ / ‖ż(t)‖ = |u(t)|`.
* `Papers.arxiv_2310_17856.IsTargetTrajectory` and
  `Papers.arxiv_2310_17856.targetTrajectory_eq`: constant-velocity target ODEs and closed-form
  linear trajectory.
* `Papers.arxiv_2310_17856.pmpHamiltonian`,
  `Papers.arxiv_2310_17856.pmpSwitchingFunction_conservation`,
  `Papers.arxiv_2310_17856.pmpHamiltonian_isMinOn_iff`, and
  `Papers.arxiv_2310_17856.pmpOptimalControl_bangBang`: Hamiltonian function, costate evolution,
  and bang-bang / singular control characterization.

## Source correspondence

* Section 2: planar Dubins pursuer kinematics, arc-length functional,
  unit tangent and signed curvature, and constant-velocity target equations of motion.
* Subsection 2.1: Pontryagin Hamiltonian, adjoint equations, switching-function
  dynamics, and pointwise Hamiltonian minimization law.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_17856

/-- Embeds planar Cartesian coordinates `(x, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ![x, y]

@[simp]
theorem planeVec_zero (x y : ℝ) : planeVec x y 0 = x := by
  simp [planeVec]

@[simp]
theorem planeVec_one (x y : ℝ) : planeVec x y 1 = y := by
  simp [planeVec]

/-- Linearity decomposition of `planeVec x y` along the standard basis vectors of `ℝ²`. -/
theorem planeVec_eq_smul_add_smul (x y : ℝ) :
    planeVec x y = x • planeVec 1 0 + y • planeVec 0 1 := by
  ext i
  fin_cases i <;> simp

/-- Squared Euclidean norm of `planeVec x y`. -/
theorem norm_sq_planeVec (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of `planeVec x y`. -/
theorem norm_planeVec (x y : ℝ) : ‖planeVec x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (planeVec x y)), norm_sq_planeVec]

/-- Standard Euclidean inner product of two planar vectors `planeVec x₁ y₁` and `planeVec x₂ y₂`. -/
theorem inner_planeVec (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (planeVec x₁ y₁) (planeVec x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

/-- Unit tangent vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` at heading angle `θ`. -/
@[expose] noncomputable def unitTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (Real.cos θ) (Real.sin θ)

/-- Definitional unfolding of `unitTangent`. -/
theorem unitTangent_def (θ : ℝ) :
    unitTangent θ = planeVec (Real.cos θ) (Real.sin θ) :=
  rfl

@[simp]
theorem unitTangent_zero (θ : ℝ) : unitTangent θ 0 = Real.cos θ := by
  simp [unitTangent]

@[simp]
theorem unitTangent_one (θ : ℝ) : unitTangent θ 1 = Real.sin θ := by
  simp [unitTangent]

/-- Every unit tangent vector has Euclidean norm `1`. -/
@[simp]
theorem norm_unitTangent (θ : ℝ) : ‖unitTangent θ‖ = 1 := by
  rw [unitTangent, norm_planeVec, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Planar curve `z(t) = (x(t), y(t))` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarCurve (x y : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (x t) (y t)

/-- Definitional unfolding of `planarCurve`. -/
theorem planarCurve_def (x y : ℝ → ℝ) (t : ℝ) :
    planarCurve x y t = planeVec (x t) (y t) :=
  rfl

/-- If a real function has derivative `0` at every point of `[t₀, tf]`, then it is constant on
`[t₀, tf]`. -/
theorem eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {t₀ tf t : ℝ}
    (hf : ∀ s ∈ Set.Icc t₀ tf, HasDerivAt f 0 s) (ht : t ∈ Set.Icc t₀ tf) :
    f t = f t₀ := by
  have hsub : (∫ _ in t₀..t, (0 : ℝ)) = f t - f t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) intervalIntegrable_const
    rw [Set.uIcc_of_le ht.1] at hs
    exact hf s ⟨hs.1, hs.2.trans ht.2⟩
  simp only [intervalIntegral.integral_zero] at hsub
  linarith

/-- Predicate stating that `(xP, yP, θP)` solves the Dubins pursuer kinematic ODEs on `[t₀, tf]`
with constant speed `vP`, maximum curvature bound `a`, initial state `(xP₀, yP₀, θP₀)`, and
signed-curvature control `u : ℝ → ℝ` satisfying `|u t| ≤ a`. -/
def IsDubinsPursuerTrajectory (vP a xP₀ yP₀ θP₀ t₀ tf : ℝ) (u xP yP θP : ℝ → ℝ) : Prop :=
  xP t₀ = xP₀ ∧ yP t₀ = yP₀ ∧ θP t₀ = θP₀ ∧
    ∀ t ∈ Set.Icc t₀ tf,
      HasDerivAt xP (vP * Real.cos (θP t)) t ∧
      HasDerivAt yP (vP * Real.sin (θP t)) t ∧
      HasDerivAt θP (u t * vP) t ∧
      |u t| ≤ a

/-- Unfolding characterization of `IsDubinsPursuerTrajectory`. -/
@[simp]
theorem isDubinsPursuerTrajectory_iff (vP a xP₀ yP₀ θP₀ t₀ tf : ℝ) (u xP yP θP : ℝ → ℝ) :
    IsDubinsPursuerTrajectory vP a xP₀ yP₀ θP₀ t₀ tf u xP yP θP ↔
      xP t₀ = xP₀ ∧ yP t₀ = yP₀ ∧ θP t₀ = θP₀ ∧
        ∀ t ∈ Set.Icc t₀ tf,
          HasDerivAt xP (vP * Real.cos (θP t)) t ∧
          HasDerivAt yP (vP * Real.sin (θP t)) t ∧
          HasDerivAt θP (u t * vP) t ∧
          |u t| ≤ a :=
  Iff.rfl

/-- Along a Dubins pursuer trajectory with non-negative speed `vP`, the Euclidean speed
`√(ẋ_P(t)^2 + ẏ_P(t)^2)` equals `vP` at every `t ∈ [t₀, tf]`. -/
theorem pursuerSpeedNorm_eq {vP a xP₀ yP₀ θP₀ t₀ tf : ℝ} {u xP yP θP : ℝ → ℝ}
    (hvP : 0 ≤ vP) (htraj : IsDubinsPursuerTrajectory vP a xP₀ yP₀ θP₀ t₀ tf u xP yP θP)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    √(deriv xP t ^ 2 + deriv yP t ^ 2) = vP := by
  obtain ⟨_, _, _, hode⟩ := htraj
  obtain ⟨hx, hy, _, _⟩ := hode t ht
  rw [hx.deriv, hy.deriv]
  have hsq : (vP * Real.cos (θP t)) ^ 2 + (vP * Real.sin (θP t)) ^ 2 = vP ^ 2 := by
    calc
      (vP * Real.cos (θP t)) ^ 2 + (vP * Real.sin (θP t)) ^ 2
        = vP ^ 2 * (Real.cos (θP t) ^ 2 + Real.sin (θP t) ^ 2) := by ring
      _ = vP ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = vP ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hvP]

/-- The arc-length functional `∫_{t₀}^{tf} √(ẋ_P(t)^2 + ẏ_P(t)^2) dt` along a Dubins pursuer
trajectory with `0 ≤ vP` and `t₀ ≤ tf` equals `vP * (tf - t₀)`. -/
theorem pursuerArcLength_eq {vP a xP₀ yP₀ θP₀ t₀ tf : ℝ} {u xP yP θP : ℝ → ℝ}
    (hvP : 0 ≤ vP) (ht₀tf : t₀ ≤ tf)
    (htraj : IsDubinsPursuerTrajectory vP a xP₀ yP₀ θP₀ t₀ tf u xP yP θP) :
    (∫ t in t₀..tf, √(deriv xP t ^ 2 + deriv yP t ^ 2)) = vP * (tf - t₀) := by
  have hcongr : Set.EqOn (fun t ↦ √(deriv xP t ^ 2 + deriv yP t ^ 2)) (fun _ ↦ vP)
      (Set.uIcc t₀ tf) := by
    intro t ht
    rw [Set.uIcc_of_le ht₀tf] at ht
    exact pursuerSpeedNorm_eq hvP htraj ht
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- Derivative of the unit tangent `t ↦ unitTangent (θP t)` along a Dubins pursuer trajectory. -/
theorem hasDerivAt_unitTangent_along {vP a xP₀ yP₀ θP₀ t₀ tf : ℝ} {u xP yP θP : ℝ → ℝ}
    (htraj : IsDubinsPursuerTrajectory vP a xP₀ yP₀ θP₀ t₀ tf u xP yP θP)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    HasDerivAt (fun s ↦ unitTangent (θP s))
      ((u t * vP) • planeVec (-Real.sin (θP t)) (Real.cos (θP t))) t := by
  obtain ⟨_, _, _, hode⟩ := htraj
  obtain ⟨_, _, hθ, _⟩ := hode t ht
  have hcos : HasDerivAt (fun s ↦ Real.cos (θP s)) (-Real.sin (θP t) * (u t * vP)) t :=
    (Real.hasDerivAt_cos (θP t)).comp t hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (θP s)) (Real.cos (θP t) * (u t * vP)) t :=
    (Real.hasDerivAt_sin (θP t)).comp t hθ
  have hfun : (fun s ↦ unitTangent (θP s)) =
      fun s ↦ Real.cos (θP s) • planeVec 1 0 + Real.sin (θP s) • planeVec 0 1 := by
    funext s
    exact planeVec_eq_smul_add_smul (Real.cos (θP s)) (Real.sin (θP s))
  rw [hfun]
  have hd := (hcos.smul_const (planeVec 1 0)).add (hsin.smul_const (planeVec 0 1))
  convert hd using 1
  ext i
  fin_cases i <;> simp [mul_comm]

/-- Along a Dubins pursuer trajectory with strictly positive speed `vP > 0`, the ratio
`‖Ṫ(t)‖ / √(ẋ_P(t)^2 + ẏ_P(t)^2)` equals `|u(t)|`, and is bounded above by `a`. -/
theorem pursuerCurvature_eq {vP a xP₀ yP₀ θP₀ t₀ tf : ℝ} {u xP yP θP : ℝ → ℝ}
    (hvP : 0 < vP) (htraj : IsDubinsPursuerTrajectory vP a xP₀ yP₀ θP₀ t₀ tf u xP yP θP)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    ‖deriv (fun s ↦ unitTangent (θP s)) t‖ / √(deriv xP t ^ 2 + deriv yP t ^ 2) = |u t| ∧
      |u t| ≤ a := by
  have hT := (hasDerivAt_unitTangent_along htraj ht).deriv
  have hspeed := pursuerSpeedNorm_eq hvP.le htraj ht
  obtain ⟨_, _, _, hode⟩ := htraj
  obtain ⟨_, _, _, hu⟩ := hode t ht
  rw [hT, hspeed, norm_smul, Real.norm_eq_abs, norm_planeVec]
  have hunit : √((-Real.sin (θP t)) ^ 2 + Real.cos (θP t) ^ 2) = 1 := by
    have : (-Real.sin (θP t)) ^ 2 + Real.cos (θP t) ^ 2 = 1 := by
      calc
        (-Real.sin (θP t)) ^ 2 + Real.cos (θP t) ^ 2
          = Real.cos (θP t) ^ 2 + Real.sin (θP t) ^ 2 := by ring
        _ = 1 := Real.cos_sq_add_sin_sq _
    rw [this, Real.sqrt_one]
  rw [hunit, mul_one, abs_mul, abs_of_pos hvP, mul_div_cancel_right₀ _ hvP.ne']
  exact ⟨rfl, hu⟩

/-- Predicate stating that `(xT, yT)` solves the constant-velocity straight-line target
kinematic ODEs on `[t₀, tf]` with speed `vT`, constant heading `θT`, and initial position
`(xT₀, yT₀)`. -/
def IsTargetTrajectory (vT θT xT₀ yT₀ t₀ tf : ℝ) (xT yT : ℝ → ℝ) : Prop :=
  xT t₀ = xT₀ ∧ yT t₀ = yT₀ ∧
    ∀ t ∈ Set.Icc t₀ tf,
      HasDerivAt xT (vT * Real.cos θT) t ∧
      HasDerivAt yT (vT * Real.sin θT) t

/-- Unfolding characterization of `IsTargetTrajectory`. -/
@[simp]
theorem isTargetTrajectory_iff (vT θT xT₀ yT₀ t₀ tf : ℝ) (xT yT : ℝ → ℝ) :
    IsTargetTrajectory vT θT xT₀ yT₀ t₀ tf xT yT ↔
      xT t₀ = xT₀ ∧ yT t₀ = yT₀ ∧
        ∀ t ∈ Set.Icc t₀ tf,
          HasDerivAt xT (vT * Real.cos θT) t ∧
          HasDerivAt yT (vT * Real.sin θT) t :=
  Iff.rfl

/-- Closed-form solution of the target equations of motion on `[t₀, tf]`. -/
theorem targetTrajectory_eq {vT θT xT₀ yT₀ t₀ tf : ℝ} {xT yT : ℝ → ℝ}
    (htraj : IsTargetTrajectory vT θT xT₀ yT₀ t₀ tf xT yT)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    xT t = xT₀ + vT * Real.cos θT * (t - t₀) ∧
      yT t = yT₀ + vT * Real.sin θT * (t - t₀) := by
  obtain ⟨hx₀, hy₀, hode⟩ := htraj
  have hdx : ∀ s ∈ Set.Icc t₀ tf, HasDerivAt (fun r ↦ xT r - vT * Real.cos θT * (r - t₀)) 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun r ↦ vT * Real.cos θT * (r - t₀)) (vT * Real.cos θT) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (vT * Real.cos θT)
    convert (hode s hs).1.sub hlin using 1
    ring
  have hdy : ∀ s ∈ Set.Icc t₀ tf, HasDerivAt (fun r ↦ yT r - vT * Real.sin θT * (r - t₀)) 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun r ↦ vT * Real.sin θT * (r - t₀)) (vT * Real.sin θT) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (vT * Real.sin θT)
    convert (hode s hs).2.sub hlin using 1
    ring
  have hcx := eq_of_hasDerivAt_zero_on_Icc hdx ht
  have hcy := eq_of_hasDerivAt_zero_on_Icc hdy ht
  simp only [sub_self, mul_zero, sub_zero, hx₀, hy₀] at hcx hcy
  exact ⟨by linarith, by linarith⟩

/-- Pontryagin Maximum Principle Hamiltonian `H(xP, yP, θP, μ₀, μ₁, μ₂, μ₃, u)` for the
Dubins pursuer optimal control problem. -/
@[expose] noncomputable def pmpHamiltonian (vP xP yP θP μ₀ μ₁ μ₂ μ₃ u : ℝ) : ℝ :=
  let _ := xP
  let _ := yP
  μ₀ * vP + μ₁ * vP * Real.cos θP + μ₂ * vP * Real.sin θP + μ₃ * u * vP

/-- Definitional unfolding of `pmpHamiltonian`. -/
theorem pmpHamiltonian_def (vP xP yP θP μ₀ μ₁ μ₂ μ₃ u : ℝ) :
    pmpHamiltonian vP xP yP θP μ₀ μ₁ μ₂ μ₃ u =
      μ₀ * vP + μ₁ * vP * Real.cos θP + μ₂ * vP * Real.sin θP + μ₃ * u * vP :=
  rfl

/-- Partial derivative of `pmpHamiltonian` with respect to `xP` is `0`. -/
theorem hasDerivAt_pmpHamiltonian_xP (vP xP yP θP μ₀ μ₁ μ₂ μ₃ u : ℝ) :
    HasDerivAt (fun x ↦ pmpHamiltonian vP x yP θP μ₀ μ₁ μ₂ μ₃ u) 0 xP :=
  hasDerivAt_const xP _

/-- Partial derivative of `pmpHamiltonian` with respect to `yP` is `0`. -/
theorem hasDerivAt_pmpHamiltonian_yP (vP xP yP θP μ₀ μ₁ μ₂ μ₃ u : ℝ) :
    HasDerivAt (fun y ↦ pmpHamiltonian vP xP y θP μ₀ μ₁ μ₂ μ₃ u) 0 yP :=
  hasDerivAt_const yP _

/-- Partial derivative of `pmpHamiltonian` with respect to heading angle `θP`. -/
theorem hasDerivAt_pmpHamiltonian_thetaP (vP xP yP θP μ₀ μ₁ μ₂ μ₃ u : ℝ) :
    HasDerivAt (fun θ ↦ pmpHamiltonian vP xP yP θ μ₀ μ₁ μ₂ μ₃ u)
      (-μ₁ * vP * Real.sin θP + μ₂ * vP * Real.cos θP) θP := by
  have h1 : HasDerivAt (fun θ ↦ μ₀ * vP + μ₁ * vP * Real.cos θ)
      (μ₁ * vP * -Real.sin θP) θP :=
    ((Real.hasDerivAt_cos θP).const_mul (μ₁ * vP)).const_add (μ₀ * vP)
  have h2 : HasDerivAt (fun θ ↦ μ₂ * vP * Real.sin θ) (μ₂ * vP * Real.cos θP) θP :=
    (Real.hasDerivAt_sin θP).const_mul (μ₂ * vP)
  simpa [pmpHamiltonian, add_assoc] using (h1.add h2).add_const (μ₃ * u * vP)

/-- Partial derivatives of `pmpHamiltonian` with respect to the costates `(μ₁, μ₂, μ₃)`
recover the state right-hand sides `(vP cos θP, vP sin θP, u vP)`. -/
theorem hasDerivAt_pmpHamiltonian_costates (vP xP yP θP μ₀ μ₁ μ₂ μ₃ u : ℝ) :
    HasDerivAt (fun m₁ ↦ pmpHamiltonian vP xP yP θP μ₀ m₁ μ₂ μ₃ u) (vP * Real.cos θP) μ₁ ∧
    HasDerivAt (fun m₂ ↦ pmpHamiltonian vP xP yP θP μ₀ μ₁ m₂ μ₃ u) (vP * Real.sin θP) μ₂ ∧
    HasDerivAt (fun m₃ ↦ pmpHamiltonian vP xP yP θP μ₀ μ₁ μ₂ m₃ u) (u * vP) μ₃ := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id μ₁).mul_const (vP * Real.cos θP)).const_add (μ₀ * vP)
    simpa [pmpHamiltonian, mul_assoc] using (h.add_const (μ₂ * vP * Real.sin θP)).add_const
      (μ₃ * u * vP)
  · have h := ((hasDerivAt_id μ₂).mul_const (vP * Real.sin θP)).const_add
      (μ₀ * vP + μ₁ * vP * Real.cos θP)
    simpa [pmpHamiltonian, mul_assoc, add_assoc] using h.add_const (μ₃ * u * vP)
  · have h := ((hasDerivAt_id μ₃).mul_const (u * vP)).const_add
      (μ₀ * vP + μ₁ * vP * Real.cos θP + μ₂ * vP * Real.sin θP)
    simpa [pmpHamiltonian, mul_assoc] using h

/-- Predicate for costate trajectories `(μ₁, μ₂, μ₃)` satisfying the Pontryagin adjoint ODEs
along `(xP, yP, θP)`. -/
def IsPmpAdjointTrajectory (vP t₀ tf : ℝ) (θP μ₁ μ₂ μ₃ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ tf,
    HasDerivAt μ₁ 0 t ∧
    HasDerivAt μ₂ 0 t ∧
    HasDerivAt μ₃ (μ₁ t * vP * Real.sin (θP t) - μ₂ t * vP * Real.cos (θP t)) t

/-- Unfolding characterization of `IsPmpAdjointTrajectory`. -/
@[simp]
theorem isPmpAdjointTrajectory_iff (vP t₀ tf : ℝ) (θP μ₁ μ₂ μ₃ : ℝ → ℝ) :
    IsPmpAdjointTrajectory vP t₀ tf θP μ₁ μ₂ μ₃ ↔
      ∀ t ∈ Set.Icc t₀ tf,
        HasDerivAt μ₁ 0 t ∧
        HasDerivAt μ₂ 0 t ∧
        HasDerivAt μ₃ (μ₁ t * vP * Real.sin (θP t) - μ₂ t * vP * Real.cos (θP t)) t :=
  Iff.rfl

/-- The first two costates `μ₁(t)` and `μ₂(t)` are constant along any Pontryagin adjoint
trajectory on `[t₀, tf]`, and the switching function `μ₃(t)` satisfies the conservation identity
`μ₃(t) - μ₃(t₀) = μ₁(t₀) * (yP(t) - yP(t₀)) - μ₂(t₀) * (xP(t) - xP(t₀))`. -/
theorem pmpSwitchingFunction_conservation {vP a xP₀ yP₀ θP₀ t₀ tf : ℝ}
    {u xP yP θP μ₁ μ₂ μ₃ : ℝ → ℝ}
    (htraj : IsDubinsPursuerTrajectory vP a xP₀ yP₀ θP₀ t₀ tf u xP yP θP)
    (hadj : IsPmpAdjointTrajectory vP t₀ tf θP μ₁ μ₂ μ₃)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    μ₁ t = μ₁ t₀ ∧ μ₂ t = μ₂ t₀ ∧
      μ₃ t - μ₃ t₀ = μ₁ t₀ * (yP t - yP t₀) - μ₂ t₀ * (xP t - xP t₀) := by
  have hμ₁ : ∀ s ∈ Set.Icc t₀ tf, μ₁ s = μ₁ t₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on_Icc (fun r hr ↦ (hadj r hr).1) hs
  have hμ₂ : ∀ s ∈ Set.Icc t₀ tf, μ₂ s = μ₂ t₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on_Icc (fun r hr ↦ (hadj r hr).2.1) hs
  obtain ⟨_, _, _, hode⟩ := htraj
  have hconst : ∀ s ∈ Set.Icc t₀ tf,
      HasDerivAt (fun r ↦ μ₃ r - μ₁ t₀ * yP r + μ₂ t₀ * xP r) 0 s := by
    intro s hs
    have hm3 := (hadj s hs).2.2
    rw [hμ₁ s hs, hμ₂ s hs] at hm3
    obtain ⟨hx, hy, _, _⟩ := hode s hs
    have hsub := hm3.sub (hy.const_mul (μ₁ t₀))
    have hadd := hsub.add (hx.const_mul (μ₂ t₀))
    convert hadd using 1
    ring
  have hμ₃ : μ₃ t - μ₁ t₀ * yP t + μ₂ t₀ * xP t = μ₃ t₀ - μ₁ t₀ * yP t₀ + μ₂ t₀ * xP t₀ :=
    eq_of_hasDerivAt_zero_on_Icc hconst ht
  refine ⟨hμ₁ t ht, hμ₂ t ht, ?_⟩
  linarith

/-- For strictly positive pursuer speed `vP > 0`, minimizing the Hamiltonian over `[-a, a]` is
equivalent to minimizing `w ↦ μ₃ * w` over `[-a, a]`. -/
theorem pmpHamiltonian_isMinOn_iff {vP xP yP θP μ₀ μ₁ μ₂ μ₃ a u : ℝ} (hvP : 0 < vP) :
    IsMinOn (fun w ↦ pmpHamiltonian vP xP yP θP μ₀ μ₁ μ₂ μ₃ w) (Set.Icc (-a) a) u ↔
      IsMinOn (fun w ↦ μ₃ * w) (Set.Icc (-a) a) u := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, pmpHamiltonian]
  constructor
  · intro h w hw
    have hle := h w hw
    have hmul : μ₃ * u * vP ≤ μ₃ * w * vP := by linarith
    exact le_of_mul_le_mul_right hmul hvP
  · intro h w hw
    have hle := h w hw
    have hmul : μ₃ * u * vP ≤ μ₃ * w * vP := mul_le_mul_of_nonneg_right hle hvP.le
    linarith

/-- Pontryagin optimal control law on `[-a, a]` for `a > 0` and `vP > 0`:
when `μ₃ < 0` the unique minimizer is `u = a`; when `μ₃ > 0` the unique minimizer is `u = -a`;
and when `μ₃ = 0` every admissible control `u ∈ [-a, a]` minimizes the Hamiltonian. -/
theorem pmpOptimalControl_bangBang {vP xP yP θP μ₀ μ₁ μ₂ μ₃ a : ℝ} (ha : 0 < a) (hvP : 0 < vP) :
    (μ₃ < 0 → ∀ u ∈ Set.Icc (-a) a,
      IsMinOn (fun w ↦ pmpHamiltonian vP xP yP θP μ₀ μ₁ μ₂ μ₃ w) (Set.Icc (-a) a) u ↔ u = a) ∧
    (0 < μ₃ → ∀ u ∈ Set.Icc (-a) a,
      IsMinOn (fun w ↦ pmpHamiltonian vP xP yP θP μ₀ μ₁ μ₂ μ₃ w) (Set.Icc (-a) a) u ↔ u = -a) ∧
    (μ₃ = 0 → ∀ u ∈ Set.Icc (-a) a,
      IsMinOn (fun w ↦ pmpHamiltonian vP xP yP θP μ₀ μ₁ μ₂ μ₃ w) (Set.Icc (-a) a) u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hμ u hu
    rw [pmpHamiltonian_isMinOn_iff hvP]
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_Icc]
    constructor
    · intro hmin
      have ha_mem : -a ≤ a ∧ a ≤ a := ⟨by linarith, le_rfl⟩
      have hle : μ₃ * u ≤ μ₃ * a := hmin a ha_mem
      have hge : a ≤ u := by nlinarith
      exact le_antisymm hu.2 hge
    · rintro rfl w hw
      exact mul_le_mul_of_nonpos_left hw.2 hμ.le
  · intro hμ u hu
    rw [pmpHamiltonian_isMinOn_iff hvP]
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_Icc]
    constructor
    · intro hmin
      have hna_mem : -a ≤ -a ∧ -a ≤ a := ⟨le_rfl, by linarith⟩
      have hle : μ₃ * u ≤ μ₃ * (-a) := hmin (-a) hna_mem
      have hle' : u ≤ -a := by nlinarith
      exact le_antisymm hle' hu.1
    · rintro rfl w hw
      exact mul_le_mul_of_nonneg_left hw.1 hμ.le
  · intro hμ u _
    rw [pmpHamiltonian_isMinOn_iff hvP, hμ]
    simp [IsMinOn, IsMinFilter]

end Papers.arxiv_2310_17856
