module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Timoteo
   Carletti, "Global synchronization on time-varying higher-order structures", arXiv:2307.04568
   (v1), https://arxiv.org/abs/2307.04568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2307_04568.HigherOrderLaplacian
public import Papers.arxiv_2307_04568.MasterStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Synchronization of Coupled Stuart-Landau Oscillators on Time-Varying Higher-Order Structures

Formalizes Section III (Eqs. (19)–(26)) and Appendix A.1 (Eqs. (A10)–(A12)) of
Anwar, Ghosh, and Carletti, *Global synchronization on time-varying higher-order structures*
(`arXiv:2307.04568v1`).

## Source correspondence

- `CarlettiEtAl.tex`, Section III (`sec:SL`), Subsections III.A–III.B, Eqs. (19)–(26), and
  Appendix A.1 (`ssec:noninvass`), Eqs. (A10)–(A12), in `arXiv:2307.04568v1`.
-/

namespace Papers.arxiv_2307_04568

open scoped Matrix

public section

private lemma normSq_exp_I_mul_ofReal (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  have hexp : Complex.exp (Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  rw [hexp, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq]

section IsolatedStuartLandau

/-- Vector field `dw/dt = σ w - β |w|^2 w` of the isolated Stuart-Landau oscillator
(Section III, line 195). -/
@[expose] def slVectorField (σ β w : ℂ) : ℂ :=
  σ * w - β * (Complex.normSq w : ℂ) * w

theorem slVectorField_def (σ β w : ℂ) :
    slVectorField σ β w = σ * w - β * (Complex.normSq w : ℂ) * w := rfl

/-- Limit-cycle amplitude `√(σ_Re / β_Re)` of the Stuart-Landau oscillator. -/
@[expose] noncomputable def slAmplitude (σ β : ℂ) : ℝ :=
  Real.sqrt (σ.re / β.re)

theorem slAmplitude_def (σ β : ℂ) : slAmplitude σ β = Real.sqrt (σ.re / β.re) := rfl

/-- Limit-cycle angular frequency `ω = σ_Im - β_Im (σ_Re / β_Re)`. -/
@[expose] noncomputable def slFreq (σ β : ℂ) : ℝ :=
  σ.im - β.im * (σ.re / β.re)

theorem slFreq_def (σ β : ℂ) : slFreq σ β = σ.im - β.im * (σ.re / β.re) := rfl

/-- Reference limit-cycle trajectory `w_{LC}(t) = √(σ_Re / β_Re) exp(i ω t)`. -/
@[expose] noncomputable def slLimitCycle (σ β : ℂ) (t : ℝ) : ℂ :=
  (slAmplitude σ β : ℂ) * Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ))

theorem slLimitCycle_def (σ β : ℂ) (t : ℝ) :
    slLimitCycle σ β t =
      (slAmplitude σ β : ℂ) * Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ)) := rfl

/-- Squared modulus `|w_{LC}(t)|^2 = σ_Re / β_Re` along the Stuart-Landau limit cycle. -/
theorem slLimitCycle_normSq {σ β : ℂ} (hσ : 0 ≤ σ.re) (hβ : 0 < β.re) (t : ℝ) :
    Complex.normSq (slLimitCycle σ β t) = σ.re / β.re := by
  have hexp : Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * ((slFreq σ β * t : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [slLimitCycle_def, Complex.normSq_mul, Complex.normSq_ofReal, hexp,
    normSq_exp_I_mul_ofReal, mul_one, slAmplitude_def, Real.mul_self_sqrt (div_nonneg hσ hβ.le)]

/-- Non-vanishing of the Stuart-Landau limit cycle for `σ_Re > 0` and `β_Re > 0`. -/
theorem slLimitCycle_ne_zero {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) :
    slLimitCycle σ β t ≠ 0 := by
  rw [slLimitCycle_def]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (div_pos hσ hβ)))

/-- Time derivative `dw_{LC}/dt = i ω w_{LC}(t)` of the Stuart-Landau limit cycle. -/
theorem slLimitCycle_hasDerivAt (σ β : ℂ) (t : ℝ) :
    HasDerivAt (slLimitCycle σ β) (Complex.I * (slFreq σ β : ℂ) * slLimitCycle σ β t) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (slFreq σ β : ℂ) * (τ : ℂ))
      (Complex.I * (slFreq σ β : ℂ) * 1) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (slFreq σ β : ℂ))
  have hexp := (Complex.hasDerivAt_exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ))).comp t hlin
  have hmul := hexp.const_mul (slAmplitude σ β : ℂ)
  have hfn : (fun y : ℝ ↦ (slAmplitude σ β : ℂ) *
      (Complex.exp ∘ fun τ : ℝ ↦ Complex.I * (slFreq σ β : ℂ) * (τ : ℂ)) y) =
      slLimitCycle σ β := by
    funext y; simp [slLimitCycle_def]
  rw [hfn] at hmul
  convert hmul using 1
  rw [slLimitCycle_def]; ring

/-- The limit cycle `w_{LC}(t)` solves the isolated Stuart-Landau ODE
`dw/dt = σ w - β |w|^2 w`. -/
theorem slLimitCycle_solves_ode {σ β : ℂ} (hσ : 0 ≤ σ.re) (hβ : 0 < β.re) (t : ℝ) :
    HasDerivAt (slLimitCycle σ β) (slVectorField σ β (slLimitCycle σ β t)) t := by
  convert slLimitCycle_hasDerivAt σ β t using 1
  rw [slVectorField_def, slLimitCycle_normSq hσ hβ t]
  apply Complex.ext
  · simp [slFreq_def, Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_ofReal]
    field_simp [hβ.ne']; ring
  · simp [slFreq_def, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_ofReal]
    field_simp [hβ.ne']; ring

end IsolatedStuartLandau

section PolarCoordinates

/-- Real `2 × 2` matrix representing multiplication by a complex number `z = z_Re + i z_Im`
on `(Re, Im)` coordinates. -/
def complexToMat2 (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then z.re
    else if i = 0 ∧ j = 1 then -z.im
    else if i = 1 ∧ j = 0 then z.im
    else z.re

@[simp] theorem complexToMat2_zero_zero (z : ℂ) : complexToMat2 z 0 0 = z.re := by
  simp [complexToMat2]
@[simp] theorem complexToMat2_zero_one (z : ℂ) : complexToMat2 z 0 1 = -z.im := by
  simp [complexToMat2]
@[simp] theorem complexToMat2_one_zero (z : ℂ) : complexToMat2 z 1 0 = z.im := by
  simp [complexToMat2]
@[simp] theorem complexToMat2_one_one (z : ℂ) : complexToMat2 z 1 1 = z.re := by
  simp [complexToMat2]

@[simp]
theorem complexToMat2_one : complexToMat2 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem complexToMat2_add (z₁ z₂ : ℂ) :
    complexToMat2 (z₁ + z₂) = complexToMat2 z₁ + complexToMat2 z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem complexToMat2_smul (r : ℝ) (z : ℂ) :
    complexToMat2 ((r : ℂ) * z) = r • complexToMat2 z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem complexToMat2_mul (z₁ z₂ : ℂ) :
    complexToMat2 (z₁ * z₂) = complexToMat2 z₁ * complexToMat2 z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

theorem complexToMat2_mulVec (z : ℂ) (v : Fin 2 → ℝ) :
    complexToMat2 z *ᵥ v =
      ![(z * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ))).re,
        (z * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ))).im] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Planar rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else Real.cos θ

@[simp] theorem rotMat2_zero_zero (θ : ℝ) : rotMat2 θ 0 0 = Real.cos θ := by simp [rotMat2]
@[simp] theorem rotMat2_zero_one (θ : ℝ) : rotMat2 θ 0 1 = -Real.sin θ := by simp [rotMat2]
@[simp] theorem rotMat2_one_zero (θ : ℝ) : rotMat2 θ 1 0 = Real.sin θ := by simp [rotMat2]
@[simp] theorem rotMat2_one_one (θ : ℝ) : rotMat2 θ 1 1 = Real.cos θ := by simp [rotMat2]

theorem rotMat2_eq_complexToMat2 (θ : ℝ) :
    rotMat2 θ = complexToMat2 (Complex.exp (Complex.I * (θ : ℂ))) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [mul_comm]
  rw [hexp, Complex.exp_ofReal_mul_I]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Reaction Jacobian matrix `[[-2 σ_Re, 0], [-2 β_Im (σ_Re / β_Re), 0]]` in polar
perturbation coordinates `(ρ, θ)` (Eqs. (21), (25), (A11)). -/
noncomputable def slReactionMatrix (σ β : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -2 * σ.re
    else if i = 1 ∧ j = 0 then -2 * β.im * (σ.re / β.re)
    else 0

@[simp] theorem slReactionMatrix_zero_zero (σ β : ℂ) :
    slReactionMatrix σ β 0 0 = -2 * σ.re := by simp [slReactionMatrix]
@[simp] theorem slReactionMatrix_zero_one (σ β : ℂ) :
    slReactionMatrix σ β 0 1 = 0 := by simp [slReactionMatrix]
@[simp] theorem slReactionMatrix_one_zero (σ β : ℂ) :
    slReactionMatrix σ β 1 0 = -2 * β.im * (σ.re / β.re) := by simp [slReactionMatrix]
@[simp] theorem slReactionMatrix_one_one (σ β : ℂ) :
    slReactionMatrix σ β 1 1 = 0 := by simp [slReactionMatrix]

/-- Continuous `ℝ`-linear map on `Fin 2 → ℝ` induced by a `2 × 2` real matrix. -/
noncomputable def mat2CLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    (M i 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (M i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

@[simp]
theorem mat2CLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    mat2CLM M v = M *ᵥ v := by
  ext i; fin_cases i <;> simp [mat2CLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Nonlinear polar perturbation `w_j = w_{LC}(t)(1 + ρ_j) exp(i θ_j)` around the
Stuart-Landau limit cycle (Section III, lines 220 & 311). -/
noncomputable def polarPerturb (σ β : ℂ) (t : ℝ) (p : Fin 2 → ℝ) : ℂ :=
  slLimitCycle σ β t * ((1 + p 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (p 1 : ℂ))

@[simp]
theorem polarPerturb_zero (σ β : ℂ) (t : ℝ) : polarPerturb σ β t 0 = slLimitCycle σ β t := by
  simp [polarPerturb]

/-- Linearized rotating polar frame map `(ρ, θ) ↦ w_{LC}(t)(ρ + i θ)` at time `t`. -/
noncomputable def polarFrame (σ β : ℂ) (t : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  (slLimitCycle σ β t) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
      (Complex.I • Complex.ofRealCLM).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))

@[simp]
theorem polarFrame_apply (σ β : ℂ) (t : ℝ) (v : Fin 2 → ℝ) :
    polarFrame σ β t v = slLimitCycle σ β t * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by
  simp [polarFrame, smul_eq_mul, mul_add]

/-- Inverse rotating polar frame map `z ↦ (Re(z / w_{LC}(t)), Im(z / w_{LC}(t)))`. -/
noncomputable def polarFrameInv (σ β : ℂ) (t : ℝ) : ℂ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    match i with
    | 0 => Complex.reCLM.comp ((slLimitCycle σ β t)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
    | 1 => Complex.imCLM.comp ((slLimitCycle σ β t)⁻¹ • ContinuousLinearMap.id ℝ ℂ)

@[simp]
theorem polarFrameInv_apply_zero (σ β : ℂ) (t : ℝ) (z : ℂ) :
    polarFrameInv σ β t z 0 = (z / slLimitCycle σ β t).re := by
  simp [polarFrameInv, div_eq_inv_mul, smul_eq_mul]

@[simp]
theorem polarFrameInv_apply_one (σ β : ℂ) (t : ℝ) (z : ℂ) :
    polarFrameInv σ β t z 1 = (z / slLimitCycle σ β t).im := by
  simp [polarFrameInv, div_eq_inv_mul, smul_eq_mul]

theorem polarFrame_polarFrameInv {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ) (z : ℂ) :
    polarFrame σ β t (polarFrameInv σ β t z) = z := by
  have hw := slLimitCycle_ne_zero hσ hβ t
  simp only [polarFrame_apply, polarFrameInv_apply_zero, polarFrameInv_apply_one]
  have hreim :
      ((z / slLimitCycle σ β t).re : ℂ) + Complex.I * ((z / slLimitCycle σ β t).im : ℂ) =
        z / slLimitCycle σ β t := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  rw [hreim, mul_div_cancel₀ _ hw]

theorem polarFrameInv_polarFrame {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ)
    (v : Fin 2 → ℝ) :
    polarFrameInv σ β t (polarFrame σ β t v) = v := by
  have hw := slLimitCycle_ne_zero hσ hβ t
  ext i; fin_cases i <;> simp [polarFrame_apply, mul_div_cancel_left₀ _ hw]

theorem polarFrameInv_mul_polarFrame {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re) (t : ℝ)
    (z : ℂ) (v : Fin 2 → ℝ) :
    polarFrameInv σ β t (z * polarFrame σ β t v) = complexToMat2 z *ᵥ v := by
  have hw := slLimitCycle_ne_zero hσ hβ t
  have hdiv : z * polarFrame σ β t v / slLimitCycle σ β t =
      z * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by
    rw [polarFrame_apply]
    calc
      z * (slLimitCycle σ β t * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ))) / slLimitCycle σ β t
        = (slLimitCycle σ β t * (z * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)))) /
            slLimitCycle σ β t := by ring
      _ = z * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := mul_div_cancel_left₀ _ hw
  ext i
  fin_cases i
  · simp only [Fin.zero_eta]; rw [polarFrameInv_apply_zero, hdiv]; simp [complexToMat2_mulVec]
  · simp only [Fin.mk_one]; rw [polarFrameInv_apply_one, hdiv]; simp [complexToMat2_mulVec]

/-- Fréchet derivative of `polarPerturb σ β t` at `0` equals `polarFrame σ β t`. -/
theorem polarPerturb_hasFDerivAt (σ β : ℂ) (t : ℝ) :
    HasFDerivAt (polarPerturb σ β t) (polarFrame σ β t) 0 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hf1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ ((1 + v 0 : ℝ) : ℂ)) p0 0 := by
    convert (hasFDerivAt_const (1 : ℂ) (0 : Fin 2 → ℝ)).add p0.hasFDerivAt using 1
    · funext v; simp [p0]
    · ext v; simp
  have hf2 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (v 1 : ℂ))) p1 0 := by
    have hexpR : HasFDerivAt Complex.exp
        ((Complex.exp (0 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) 0 := by
      convert ((Complex.hasDerivAt_exp (0 : ℂ)).hasFDerivAt).restrictScalars ℝ using 1
      ext z; simp
    have h0 : p1 0 = 0 := by simp [p1]
    rw [← h0] at hexpR
    convert hexpR.comp (0 : Fin 2 → ℝ) p1.hasFDerivAt using 1
    · funext v; simp [p1, smul_eq_mul]
    · ext v; simp [p1]
  convert (hf1.mul hf2).const_mul (slLimitCycle σ β t) using 1
  · funext v; simp [polarPerturb, mul_assoc]
  · ext v; simp [polarFrame, p0, p1, smul_eq_mul]; ring

end PolarCoordinates

section NonlinearPolarPullback

/-- Pulled-back polar vector field for coupled Stuart-Landau oscillators with time-dependent
coupling term `coupling : ℝ → (Fin n → ℂ) → Fin n → ℂ` (Section III, lines 220 & 311). -/
noncomputable def slPolarPullback {n : ℕ} (σ β : ℂ)
    (coupling : ℝ → (Fin n → ℂ) → Fin n → ℂ)
    (t : ℝ) (p : Fin n → Fin 2 → ℝ) (j : Fin n) : Fin 2 → ℝ :=
  let r := p j 0
  let θ := p j 1
  let z := coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)) j /
    (slLimitCycle σ β t * Complex.exp (Complex.I * (θ : ℂ)))
  ![-σ.re * (1 + r) * (2 * r + r ^ 2) + z.re,
    -β.im * (σ.re / β.re) * (2 * r + r ^ 2) + (1 / (1 + r)) * z.im]

/-- **Exact nonlinear polar-complex ODE equivalence** (Eq. (19)): if `(ρ_j(t), θ_j(t))`
solves the pulled-back polar ODE with `1 + ρ_j(t) ≠ 0`, then
`w_j(t) = w_{LC}(t)(1 + ρ_j(t)) exp(i θ_j(t))` solves the coupled complex Stuart-Landau ODE. -/
theorem slPolarPullback_solves_coupledODE {n : ℕ} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (coupling : ℝ → (Fin n → ℂ) → Fin n → ℂ)
    (p p' : ℝ → Fin n → Fin 2 → ℝ) {t : ℝ}
    (hp : ∀ (τ : ℝ) (j : Fin n), HasDerivAt (fun s ↦ p s j) (p' τ j) τ)
    (hr : ∀ j : Fin n, 1 + p t j 0 ≠ 0)
    (hode : p' t = slPolarPullback σ β coupling t (p t)) (j : Fin n) :
    HasDerivAt (fun τ ↦ polarPerturb σ β τ (p τ j))
      (slVectorField σ β (polarPerturb σ β t (p t j)) +
        coupling t (fun ℓ ↦ polarPerturb σ β t (p t ℓ)) j) t := by
  have hp0 : HasDerivAt (fun τ ↦ p τ j 0) (p' t j 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
      t (hp t j)
  have hp1 : HasDerivAt (fun τ ↦ p τ j 1) (p' t j 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
      t (hp t j)
  have h1r : HasDerivAt (fun τ ↦ ((1 + p τ j 0 : ℝ) : ℂ)) ((p' t j 0 : ℝ) : ℂ) t :=
    (Complex.ofRealCLM.hasFDerivAt (x := 1 + p t j 0)).comp_hasDerivAt t (hp0.const_add 1)
  have hexp1 : HasDerivAt (fun τ ↦ Complex.exp (Complex.I * (p τ j 1 : ℂ)))
      (Complex.exp (Complex.I * (p t j 1 : ℂ)) * (Complex.I * (p' t j 1 : ℂ))) t := by
    have hd1 : HasDerivAt (fun τ ↦ (p τ j 1 : ℂ)) ((p' t j 1 : ℝ) : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt (x := p t j 1)).comp_hasDerivAt t hp1
    exact (Complex.hasDerivAt_exp _).comp t (hd1.const_mul Complex.I)
  have hprod : HasDerivAt (fun τ ↦ polarPerturb σ β τ (p τ j))
      ((slLimitCycle σ β t * Complex.I * (slFreq σ β : ℂ) * ((1 + p t j 0 : ℝ) : ℂ) +
        slLimitCycle σ β t * ((p' t j 0 : ℝ) : ℂ)) * Complex.exp (Complex.I * (p t j 1 : ℂ)) +
        slLimitCycle σ β t * ((1 + p t j 0 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (p t j 1 : ℂ)) * (Complex.I * (p' t j 1 : ℝ) : ℂ))) t := by
    convert ((slLimitCycle_hasDerivAt σ β t).mul h1r).mul hexp1 using 1
    · funext τ; simp [polarPerturb, mul_assoc]
    · simp only [Pi.mul_apply]; ring
  refine hprod.congr_deriv ?_
  set r := p t j 0
  set θ := p t j 1
  set E := slLimitCycle σ β t * Complex.exp (Complex.I * (θ : ℂ))
  set c := coupling t (fun ℓ ↦ polarPerturb σ β t (p t ℓ)) j
  set z := c / E
  have hE_ne : E ≠ 0 := mul_ne_zero (slLimitCycle_ne_zero hσ hβ t) (Complex.exp_ne_zero _)
  have hr' : p' t j 0 = -σ.re * (1 + r) * (2 * r + r ^ 2) + z.re := by
    simpa [slPolarPullback, r, θ, E, c, z] using congr_fun (congr_fun hode j) 0
  have hθ' : p' t j 1 = -β.im * (σ.re / β.re) * (2 * r + r ^ 2) + (1 / (1 + r)) * z.im := by
    simpa [slPolarPullback, r, θ, E, c, z] using congr_fun (congr_fun hode j) 1
  have hnorm : Complex.normSq (polarPerturb σ β t (p t j)) = (σ.re / β.re) * (1 + r) ^ 2 := by
    rw [polarPerturb, Complex.normSq_mul, Complex.normSq_mul,
      slLimitCycle_normSq hσ.le hβ t, Complex.normSq_ofReal, normSq_exp_I_mul_ofReal]; ring
  have hc : E * ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = c := by
    have hreim : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im z
    rw [hreim]; exact mul_div_cancel₀ c hE_ne
  have hinner :
      (1 + (r : ℂ)) * (Complex.I * (slFreq σ β : ℂ) + Complex.I * (p' t j 1 : ℂ)) +
        (p' t j 0 : ℂ) =
      (1 + (r : ℂ)) * (σ - β * ((σ.re / β.re : ℝ) * (1 + r) ^ 2 : ℝ)) +
        ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
    rw [hr', hθ', slFreq_def, sq (1 + r)]
    have h1r' : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast hr j
    have hβre : (β.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast
    field_simp [h1r', hβre]
    rw [sq (1 + (r : ℂ))]
    apply Complex.ext
    · simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  calc
    (slLimitCycle σ β t * Complex.I * (slFreq σ β : ℂ) * ((1 + r : ℝ) : ℂ) +
        slLimitCycle σ β t * ((p' t j 0 : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) +
      slLimitCycle σ β t * ((1 + r : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * (p' t j 1 : ℝ) : ℂ))
      = E * ((1 + (r : ℂ)) * (Complex.I * (slFreq σ β : ℂ) + Complex.I * (p' t j 1 : ℂ)) +
          (p' t j 0 : ℂ)) := by dsimp only [E]; push_cast; ring
    _ = E * ((1 + (r : ℂ)) * (σ - β * ((σ.re / β.re : ℝ) * (1 + r) ^ 2 : ℝ)) +
          ((z.re : ℂ) + Complex.I * (z.im : ℂ))) := by rw [hinner]
    _ = E * ((1 + (r : ℂ)) * (σ - β * ((σ.re / β.re : ℝ) * (1 + r) ^ 2 : ℝ))) + c := by
          rw [mul_add, hc]
    _ = slVectorField σ β (polarPerturb σ β t (p t j)) + c := by
          rw [slVectorField_def, hnorm]; dsimp only [polarPerturb, E]; push_cast; ring

/-- **General polar linearization theorem**: for any non-invasive coupling term vanishing
along the synchronous limit cycle with Fréchet derivative `dC` at `fun _ ↦ w_{LC}(t)`,
the Fréchet derivative of `slPolarPullback σ β coupling t` at `0` maps `δp` at node `j` to
`slReactionMatrix σ β *ᵥ δp j + polarFrameInv σ β t (dC (fun ℓ ↦ polarFrame σ β t (δp ℓ)) j)`. -/
theorem slPolarPullback_hasFDerivAt {n : ℕ} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    {coupling : ℝ → (Fin n → ℂ) → Fin n → ℂ} {t : ℝ}
    (hsync : coupling t (fun _ ↦ slLimitCycle σ β t) = 0)
    {dC : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hdC : HasFDerivAt (coupling t) dC (fun _ ↦ slLimitCycle σ β t)) :
    HasFDerivAt (slPolarPullback σ β coupling t)
      (ContinuousLinearMap.pi fun j : Fin n ↦
        (mat2CLM (slReactionMatrix σ β)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) j) +
        (polarFrameInv σ β t).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
            (dC.comp (ContinuousLinearMap.pi fun ℓ : Fin n ↦
              (polarFrame σ β t).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) ℓ)))))
      0 := by
  have hw := slLimitCycle_ne_zero hσ hβ t
  let liftFrame : (Fin n → Fin 2 → ℝ) →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun ℓ : Fin n ↦
      (polarFrame σ β t).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) ℓ)
  have hpert : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ fun ℓ ↦ polarPerturb σ β t (p ℓ))
      liftFrame 0 := by
    refine hasFDerivAt_pi.mpr fun ℓ ↦ ?_
    convert (polarPerturb_hasFDerivAt σ β t).comp (0 : Fin n → Fin 2 → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) ℓ).hasFDerivAt using 1
    rfl
  have hcoup : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦ coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)))
      (dC.comp liftFrame) 0 := by
    have h0 : (fun ℓ : Fin n ↦ polarPerturb σ β t ((0 : Fin n → Fin 2 → ℝ) ℓ)) =
        fun _ ↦ slLimitCycle σ β t := by funext ℓ; exact polarPerturb_zero σ β t
    exact (h0 ▸ hdC).comp (0 : Fin n → Fin 2 → ℝ) hpert
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  let pj : (Fin n → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) j
  let pj0 : (Fin n → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp pj
  let pj1 : (Fin n → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp pj
  let dCj : (Fin n → Fin 2 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp (dC.comp liftFrame)
  have hcoupj : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦ coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)) j) dCj 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).hasFDerivAt.comp
      (0 : Fin n → Fin 2 → ℝ) hcoup
  have hcoupj0 : coupling t (fun ℓ ↦ polarPerturb σ β t ((0 : Fin n → Fin 2 → ℝ) ℓ)) j = 0 := by
    have h0 : (fun ℓ : Fin n ↦ polarPerturb σ β t ((0 : Fin n → Fin 2 → ℝ) ℓ)) =
        fun _ ↦ slLimitCycle σ β t := by funext ℓ; exact polarPerturb_zero σ β t
    rw [h0, hsync, Pi.zero_apply]
  have hden_deriv : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦ slLimitCycle σ β t * Complex.exp (Complex.I * (pj1 p : ℂ)))
      ((slLimitCycle σ β t * Complex.I) • (Complex.ofRealCLM.comp pj1)) 0 := by
    let g1 : (Fin n → Fin 2 → ℝ) →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp pj1
    have hexpR : HasFDerivAt Complex.exp
        ((Complex.exp (0 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) 0 := by
      convert ((Complex.hasDerivAt_exp (0 : ℂ)).hasFDerivAt).restrictScalars ℝ using 1
      ext z; simp
    have h0 : g1 0 = 0 := by simp [g1]
    rw [← h0] at hexpR
    have hexp : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ Complex.exp (Complex.I * (pj1 p : ℂ)))
        g1 0 := by
      convert hexpR.comp (0 : Fin n → Fin 2 → ℝ) g1.hasFDerivAt using 1
      · funext p; simp [g1, smul_eq_mul]
      · ext v; simp [g1]
    convert hexp.const_mul (slLimitCycle σ β t) using 1
    ext v; simp [g1, smul_eq_mul]; ring
  have h0_den :
      slLimitCycle σ β t * Complex.exp (Complex.I * (pj1 0 : ℂ)) = slLimitCycle σ β t := by
    simp [pj1]
  have hinv_raw := (hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ
  rw [← h0_den] at hinv_raw
  have hinv_den := hinv_raw.comp (0 : Fin n → Fin 2 → ℝ) hden_deriv
  have hz : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦
        coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)) j /
          (slLimitCycle σ β t * Complex.exp (Complex.I * (pj1 p : ℂ))))
      ((slLimitCycle σ β t)⁻¹ • dCj) 0 := by
    convert hcoupj.mul hinv_den using 1
    · funext p; simp [div_eq_mul_inv]
    · ext v
      simp only [add_apply, smul_apply]
      rw [hcoupj0]
      simp [pj1]
  have hpj0 : HasFDerivAt pj0 pj0 0 := pj0.hasFDerivAt
  have hmul : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ pj0 p * pj0 p)
      (pj0 0 • pj0 + pj0 0 • pj0) 0 := hpj0.mul hpj0
  have hx2 : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ (pj0 p) ^ 2)
      (0 : (Fin n → Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    convert hmul using 1
    · funext p; ring
    · ext v; simp [pj0]
  have hx3 : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ (pj0 p) ^ 3)
      (0 : (Fin n → Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    convert hx2.mul hpj0 using 1
    · funext p; simp only [Pi.mul_apply]; ring
    · ext v; simp [pj0]
  have hpoly0 : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦ -σ.re * (1 + pj0 p) * (2 * pj0 p + (pj0 p) ^ 2))
      ((-2 * σ.re) • pj0) 0 := by
    convert (((hpj0.const_smul (2 : ℝ)).add
      (hx2.const_smul (3 : ℝ))).add hx3).const_smul (-σ.re) using 1
    · funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · ext v; simp [pj0]; ring
  have hpoly1 : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦ -β.im * (σ.re / β.re) * (2 * pj0 p + (pj0 p) ^ 2))
      ((-2 * β.im * (σ.re / β.re)) • pj0) 0 := by
    convert ((hpj0.const_smul (2 : ℝ)).add hx2).const_smul
      (-β.im * (σ.re / β.re)) using 1
    ext v; simp [pj0]; ring
  have h1r_inv : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ 1 / (1 + pj0 p)) (-pj0) 0 := by
    have h1r : HasFDerivAt (fun p : Fin n → Fin 2 → ℝ ↦ 1 + pj0 p) pj0 0 := by
      convert (hasFDerivAt_const (1 : ℝ) (0 : Fin n → Fin 2 → ℝ)).add hpj0 using 1
      ext v; simp
    have hinv := (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).hasFDerivAt
    have h0 : (1 : ℝ) + pj0 0 = 1 := by simp [pj0]
    rw [← h0] at hinv
    convert hinv.comp (0 : Fin n → Fin 2 → ℝ) h1r using 1
    · funext p; simp [one_div]
    · ext v; simp [pj0]
  have hzim : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦
        (coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)) j /
          (slLimitCycle σ β t * Complex.exp (Complex.I * (pj1 p : ℂ)))).im)
      (Complex.imCLM.comp ((slLimitCycle σ β t)⁻¹ • dCj)) 0 :=
    Complex.imCLM.hasFDerivAt.comp (0 : Fin n → Fin 2 → ℝ) hz
  have hzre : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦
        (coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)) j /
          (slLimitCycle σ β t * Complex.exp (Complex.I * (pj1 p : ℂ)))).re)
      (Complex.reCLM.comp ((slLimitCycle σ β t)⁻¹ • dCj)) 0 :=
    Complex.reCLM.hasFDerivAt.comp (0 : Fin n → Fin 2 → ℝ) hz
  have hzim_prod : HasFDerivAt
      (fun p : Fin n → Fin 2 → ℝ ↦
        (1 / (1 + pj0 p)) *
          (coupling t (fun ℓ ↦ polarPerturb σ β t (p ℓ)) j /
            (slLimitCycle σ β t * Complex.exp (Complex.I * (pj1 p : ℂ)))).im)
      (Complex.imCLM.comp ((slLimitCycle σ β t)⁻¹ • dCj)) 0 := by
    convert h1r_inv.mul hzim using 1
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
    rw [hcoupj0]
    simp [pj0]
  let dk : Fin 2 → (Fin n → Fin 2 → ℝ) →L[ℝ] ℝ :=
    ![((-2 * σ.re) • pj0) + Complex.reCLM.comp ((slLimitCycle σ β t)⁻¹ • dCj),
      ((-2 * β.im * (σ.re / β.re)) • pj0) + Complex.imCLM.comp ((slLimitCycle σ β t)⁻¹ • dCj)]
  have hpi : HasFDerivAt (fun x ↦ slPolarPullback σ β coupling t x j)
      (ContinuousLinearMap.pi dk) 0 := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hpoly0.add hzre
    · exact hpoly1.add hzim_prod
  convert hpi using 1
  ext v k
  fin_cases k
  · simp [dk, dCj, liftFrame, mat2CLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pj, pj0,
      polarFrameInv_apply_zero, div_eq_inv_mul]
  · simp [dk, dCj, liftFrame, mat2CLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pj, pj0,
      polarFrameInv_apply_one, div_eq_inv_mul]

end NonlinearPolarPullback

section RegularTopologySL

/-- Pairwise coupling kernel `h^{(1)}(w) = w` for Subsection III.A (Eq. (20)). -/
def slRegH1 (w : Fin 1 → ℂ) : ℂ := w 0

/-- Three-body coupling kernel `h^{(2)}(w₁, w₂) = w₁ w₂` for Subsection III.A (Eq. (20)). -/
def slRegH2 (w : Fin 2 → ℂ) : ℂ := w 0 * w 1

/-- Diffusive-like coupling kernel family `(h^{(1)}, h^{(2)})` for Subsection III.A (Eq. (20)). -/
def slRegH : ∀ d : Fin 2, (Fin (d.1 + 1) → ℂ) → ℂ
  | ⟨0, _⟩ => slRegH1
  | ⟨1, _⟩ => slRegH2

/-- The kernels `h^{(1)}(w) = w` and `h^{(2)}(w₁, w₂) = w₁ w₂` do not satisfy the natural
coupling condition `h^{(1)}(w) = h^{(2)}(w, w)` (Section III.A, line 218). -/
theorem slRegH_not_naturalCoupling :
    ¬ ∃ h₁ : ℂ → ℂ, IsNaturalCoupling slRegH h₁ := by
  rintro ⟨h₁, hnat⟩
  have h0 : (2 : ℂ) = h₁ 2 := (isNaturalCoupling_iff slRegH h₁).mp hnat 0 2
  have h1 : (2 : ℂ) * 2 = h₁ 2 := (isNaturalCoupling_iff slRegH h₁).mp hnat 1 2
  rw [← h0] at h1
  norm_num at h1

/-- Coupled Stuart-Landau vector field with complex coupling strengths `q₁, q₂ ∈ ℂ` and
diffusive-like kernels `h^{(1)}(w) = w`, `h^{(2)}(w₁, w₂) = w₁ w₂` (Eqs. (19)–(20)). -/
noncomputable def slRegCoupledVectorField {n : ℕ} (σ β : ℂ) (q : Fin 2 → ℂ)
    (A : ∀ d : Fin 2, SymmetricHigherOrderTensor n (d.1 + 1))
    (w : Fin n → ℂ) (j : Fin n) : ℂ :=
  coupledVectorField (slVectorField σ β) (fun _ : Fin 2 ↦ (1 : ℝ)) A
    (fun d u ↦ q d * diffusiveCoupling (slRegH d) u) w j

/-- Effective `2 × 2` polar coupling matrix
`complexToMat2 q₁ + 2 α₂ √(σ_Re / β_Re) rotMat2 (ω t) * complexToMat2 q₂`
appearing in Eq. (21) (`eq:lindifflk`). -/
noncomputable def slRegCouplingMatrix (σ β : ℂ) (α₂ : ℝ) (q₁ q₂ : ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  complexToMat2 q₁ +
    (2 * α₂ * slAmplitude σ β) • (rotMat2 (slFreq σ β * t) * complexToMat2 q₂)

/-- **Subsection III.A polar linearization** (Eq. (21), `eq:lindifflk`). -/
theorem slRegTopology_polar_hasFDerivAt {n : ℕ} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (q₁ q₂ : ℂ) (α₂ : ℝ)
    (A : ℝ → ∀ d : Fin 2, SymmetricHigherOrderTensor n (d.1 + 1))
    (L₁ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hreg : ∀ t : ℝ, IsRegularTopology (A t) (L₁ t) ![1, α₂]) (t : ℝ) :
    HasFDerivAt
      (slPolarPullback σ β
        (fun τ w j ↦ ∑ d : Fin 2,
          ∑ u : Fin (d.1 + 1) → Fin n,
            (A τ d (Fin.cons j u)) •
              (![q₁, q₂] d * diffusiveCoupling (slRegH d)
                (fun r ↦ w (Fin.cons (α := fun _ ↦ Fin n) j u r)))) t)
      (ContinuousLinearMap.pi fun j : Fin n ↦
        (mat2CLM (slReactionMatrix σ β)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) j) +
        ∑ ℓ : Fin n, (L₁ t j ℓ) •
          (mat2CLM (slRegCouplingMatrix σ β α₂ q₁ q₂ t)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) ℓ))
      0 := by
  let q : Fin 2 → ℂ := ![q₁, q₂]
  let g : ∀ d : Fin 2, (Fin (d.1 + 2) → ℂ) → ℂ :=
    fun d u ↦ q d * diffusiveCoupling (slRegH d) u
  have hg_noninv : ∀ d : Fin 2, IsNonInvasive (g d) := fun d ↦
    (isNonInvasive_iff (g d)).mpr fun w ↦ by
      have hd0 := (isNonInvasive_iff _).mp (diffusiveCoupling_isNonInvasive (slRegH d)) w
      simp [g, hd0]
  let s := slLimitCycle σ β t
  let dh1 : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  let p20 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let p21 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  let dh2 : (Fin 2 → ℂ) →L[ℝ] ℂ := s • p21 + s • p20
  let dg : ∀ d : Fin 2, (Fin (d.1 + 2) → ℂ) →L[ℝ] ℂ
    | ⟨0, _⟩ => (q 0) • dh1.comp (ContinuousLinearMap.pi fun ℓ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) ℓ.succ -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
    | ⟨1, _⟩ => (q 1) • dh2.comp (ContinuousLinearMap.pi fun ℓ : Fin 2 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) ℓ.succ -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0)
  have hdg : ∀ d : Fin 2, HasFDerivAt (g d) (dg d) (fun _ ↦ s) := by
    intro d
    rcases d with ⟨_ | _ | k, hk⟩
    · let tail1 : (Fin 2 → ℂ) →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun ℓ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) ℓ.succ
      let diag1 : (Fin 2 → ℂ) →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0
      convert ((dh1.hasFDerivAt.comp (fun _ ↦ s) tail1.hasFDerivAt).sub
        (dh1.hasFDerivAt.comp (fun _ ↦ s) diag1.hasFDerivAt)).const_mul (q 0) using 1
      · funext u; rfl
      · ext v; simp [dg, dh1, tail1, diag1]
    · have h2 : HasFDerivAt slRegH2 dh2 (fun _ : Fin 2 ↦ s) := by
        convert p20.hasFDerivAt.mul p21.hasFDerivAt using 1
        · funext u; simp [slRegH2, p20, p21]
        · ext v; simp [dh2, p20, p21]
      let tail2 : (Fin 3 → ℂ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun ℓ : Fin 2 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) ℓ.succ
      let diag2 : (Fin 3 → ℂ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun _ : Fin 2 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0
      convert ((h2.comp (fun _ ↦ s) tail2.hasFDerivAt).sub
        (h2.comp (fun _ ↦ s) diag2.hasFDerivAt)).const_mul (q 1) using 1
      · funext u
        have htail : tail2 u = Fin.tail u := rfl
        have hdiag : diag2 u = fun _ : Fin 2 ↦ u 0 := rfl
        simp [g, slRegH, slRegH2, diffusiveCoupling_apply, htail, hdiag, mul_sub]
      · ext v; simp [dg, dh2, p20, p21, tail2, diag2, smul_eq_mul]; ring
    · omega
  have hfull := nonInvasive_hasFDerivAt (f := fun _ : ℂ ↦ (0 : ℂ)) (q := fun _ : Fin 2 ↦ (1 : ℝ))
    (A t) hg_noninv (hasFDerivAt_const (0 : ℂ) s) hdg
  let coup : ℝ → (Fin n → ℂ) → Fin n → ℂ := fun τ w j ↦
    ∑ d : Fin 2, ∑ u : Fin (d.1 + 1) → Fin n,
      (A τ d (Fin.cons j u)) •
        (![q₁, q₂] d * diffusiveCoupling (slRegH d)
          (fun r ↦ w (Fin.cons (α := fun _ ↦ Fin n) j u r)))
  have hsync : coup t (fun _ ↦ s) = 0 := by
    funext j
    have hd0 : ∀ d : Fin 2, diffusiveCoupling (slRegH d) (fun _ : Fin (d.1 + 2) ↦ s) = 0 :=
      fun d ↦ (isNonInvasive_iff _).mp (diffusiveCoupling_isNonInvasive (slRegH d)) s
    dsimp only [coup]
    simp only [Fin.sum_univ_two]
    rw [hd0 0, hd0 1]
    simp
  have hcoup_eq : coup t =
      coupledVectorField (fun _ : ℂ ↦ (0 : ℂ)) (fun _ : Fin 2 ↦ (1 : ℝ)) (A t) g := by
    funext w j; simp [coup, coupledVectorField_apply, q, g]
  have hdC := hcoup_eq.symm ▸ hfull
  convert slPolarPullback_hasFDerivAt hσ hβ hsync hdC using 1
  ext δp j : 2
  simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, zero_apply,
    zero_add, one_smul, mat2CLM_apply]
  congr 1
  have hL0 : laplacian (A t 0) = L₁ t := by
    simpa using (isRegularTopology_iff _ _ _).mp (hreg t) 0
  have hL1 : laplacian (A t 1) = α₂ • L₁ t := by
    simpa using (isRegularTopology_iff _ _ _).mp (hreg t) 1
  have hexp : Complex.exp (Complex.I * ((slFreq σ β * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ)) := by congr 1; push_cast; ring
  have hs_split :
      s = (slAmplitude σ β : ℂ) * Complex.exp (Complex.I * ((slFreq σ β * t : ℝ) : ℂ)) := by
    rw [hexp]; rfl
  have hmat : ∀ ℓ : Fin n,
      polarFrameInv σ β t
        (L₁ t j ℓ • (q₁ * polarFrame σ β t (δp ℓ)) +
          (α₂ * L₁ t j ℓ) • (q₂ * (2 * s * polarFrame σ β t (δp ℓ)))) =
      L₁ t j ℓ • (slRegCouplingMatrix σ β α₂ q₁ q₂ t *ᵥ δp ℓ) := by
    intro ℓ
    have hlin : L₁ t j ℓ • (q₁ * polarFrame σ β t (δp ℓ)) +
        (α₂ * L₁ t j ℓ) • (q₂ * (2 * s * polarFrame σ β t (δp ℓ))) =
        ((L₁ t j ℓ : ℝ) : ℂ) *
          ((q₁ + ((2 * α₂ * slAmplitude σ β : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((slFreq σ β * t : ℝ) : ℂ)) * q₂)) *
            polarFrame σ β t (δp ℓ)) := by
      rw [hs_split]; simp only [Complex.real_smul]; push_cast; ring
    rw [hlin, ← mul_assoc, polarFrameInv_mul_polarFrame hσ hβ t, complexToMat2_smul,
      complexToMat2_add, complexToMat2_smul, complexToMat2_mul, ← rotMat2_eq_complexToMat2]
    simp only [slRegCouplingMatrix, Matrix.smul_mulVec]
  simp_rw [← hmat]
  rw [← map_sum]
  congr 1
  simp only [Fin.sum_univ_two, hL0, hL1, Matrix.smul_apply, smul_eq_mul, dg,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, dh1, dh2, p20,
    p21, add_apply, Pi.single_apply, q]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [Fin.sum_univ_two]
  ring

/-- **Subsection III.A modal polar projection** (Eq. (22), `eq:lindifflkproj`). -/
theorem slRegTopology_polar_master_stability_iff {n : ℕ} (σ β : ℂ) (α₂ : ℝ) (q₁ q₂ : ℂ)
    (B : TimeVaryingEigenbasis n) (pHat pHat' : ℝ → Fin (n + 1) → (Fin 2 → ℝ))
    (hpHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ pHat τ α) (pHat' t α) t)
    (t : ℝ) :
    (∀ j : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (pHat τ) j)
        (slReactionMatrix σ β *ᵥ basisExpand B t (pHat t) j +
          ∑ ℓ : Fin (n + 1), (B.L t j ℓ) •
            (slRegCouplingMatrix σ β α₂ q₁ q₂ t *ᵥ basisExpand B t (pHat t) ℓ)) t) ↔
    (∀ γ : Fin (n + 1),
      pHat' t γ = ∑ α : Fin (n + 1), (connectionMatrix B t γ α) • pHat t α +
        (slReactionMatrix σ β *ᵥ pHat t γ +
          (B.eigenvalues t γ) • (slRegCouplingMatrix σ β α₂ q₁ q₂ t *ᵥ pHat t γ))) := by
  have h := generalized_master_stability_iff B
    (mat2CLM (slReactionMatrix σ β))
    (mat2CLM (slRegCouplingMatrix σ β α₂ q₁ q₂ t))
    pHat pHat' hpHat t
  simpa only [mat2CLM_apply] using h

/-- Constant `3 × 3` skew-symmetric eigenvector projection matrix `b(Ω)` for the `3`-node
rotating higher-order structure (Subsection III.A, Eq. (23), `eq:bmatrixOmega`). -/
def slConnectionMatrix (Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 2 then Ω
    else if i = 2 ∧ j = 1 then -Ω
    else 0

@[simp] theorem slConnectionMatrix_apply_12 (Ω : ℝ) : slConnectionMatrix Ω 1 2 = Ω := by
  simp [slConnectionMatrix]

@[simp] theorem slConnectionMatrix_apply_21 (Ω : ℝ) : slConnectionMatrix Ω 2 1 = -Ω := by
  simp [slConnectionMatrix]

theorem slConnectionMatrix_skewSymmetric (Ω : ℝ) (i j : Fin 3) :
    slConnectionMatrix Ω i j + slConnectionMatrix Ω j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [slConnectionMatrix]

theorem slConnectionMatrix_zero_row (Ω : ℝ) (j : Fin 3) : slConnectionMatrix Ω 0 j = 0 := by
  fin_cases j <;> simp [slConnectionMatrix]

theorem slConnectionMatrix_zero_col (Ω : ℝ) (i : Fin 3) : slConnectionMatrix Ω i 0 = 0 := by
  fin_cases i <;> simp [slConnectionMatrix]

/-- Static decoupling: at `Ω = 0`, `slConnectionMatrix 0 = 0` so transverse modes decouple. -/
theorem slConnectionMatrix_zero_eq_zero : slConnectionMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slConnectionMatrix]

/-- Transverse `4 × 4` Floquet coefficient matrix for the `3`-node regular-topology
Stuart-Landau system (Eqs. (22)–(23)) on `(ρ₁, θ₁, ρ₂, θ₂) ∈ Fin 4 → ℝ`. -/
noncomputable def slRegTransverseFloquetMatrix (σ β : ℂ) (α₂ : ℝ) (q₁ q₂ : ℂ)
    (Λ₂ Λ₃ Ω t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let M₂ := slReactionMatrix σ β + Λ₂ • slRegCouplingMatrix σ β α₂ q₁ q₂ t
  let M₃ := slReactionMatrix σ β + Λ₃ • slRegCouplingMatrix σ β α₂ q₁ q₂ t
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => M₂ 0 0 | 0, 1 => M₂ 0 1 | 0, 2 => Ω | 0, 3 => 0
    | 1, 0 => M₂ 1 0 | 1, 1 => M₂ 1 1 | 1, 2 => 0 | 1, 3 => Ω
    | 2, 0 => -Ω | 2, 1 => 0 | 2, 2 => M₃ 0 0 | 2, 3 => M₃ 0 1
    | 3, 0 => 0 | 3, 1 => -Ω | 3, 2 => M₃ 1 0 | 3, 3 => M₃ 1 1

theorem slRegTransverseFloquetMatrix_continuous (σ β : ℂ) (α₂ : ℝ) (q₁ q₂ : ℂ)
    (Λ₂ Λ₃ Ω : ℝ) :
    Continuous (slRegTransverseFloquetMatrix σ β α₂ q₁ q₂ Λ₂ Λ₃ Ω) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [slRegTransverseFloquetMatrix, Matrix.of_apply, slRegCouplingMatrix,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rotMat2_zero_zero, rotMat2_zero_one, rotMat2_one_zero, rotMat2_one_one, smul_eq_mul] <;>
    fun_prop

theorem slRegTransverseFloquetMatrix_periodic {σ β : ℂ} (hω : slFreq σ β ≠ 0)
    (α₂ : ℝ) (q₁ q₂ : ℂ) (Λ₂ Λ₃ Ω : ℝ) :
    Function.Periodic (slRegTransverseFloquetMatrix σ β α₂ q₁ q₂ Λ₂ Λ₃ Ω)
      (2 * Real.pi / slFreq σ β) := by
  intro t
  have harg : slFreq σ β * (t + 2 * Real.pi / slFreq σ β) =
      slFreq σ β * t + 2 * Real.pi := by field_simp [hω]
  have hrot : rotMat2 (slFreq σ β * (t + 2 * Real.pi / slFreq σ β)) =
      rotMat2 (slFreq σ β * t) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp only [slRegTransverseFloquetMatrix, slRegCouplingMatrix, hrot]

end RegularTopologySL

section NaturalCouplingSL

/-- Pairwise natural coupling kernel `h^{(1)}(w) = w^3` for Subsection III.B (Eq. (24)). -/
def slNatH1 (w : Fin 1 → ℂ) : ℂ := (w 0) ^ 3

/-- Three-body natural coupling kernel `h^{(2)}(w₁, w₂) = w₁ w₂^2` for Subsection III.B
(Eq. (24)). -/
def slNatH2 (w : Fin 2 → ℂ) : ℂ := w 0 * (w 1) ^ 2

/-- Diffusive-like natural coupling kernel family `(h^{(1)}, h^{(2)})` for Subsection III.B
(Eq. (24)). -/
def slNatH : ∀ d : Fin 2, (Fin (d.1 + 1) → ℂ) → ℂ
  | ⟨0, _⟩ => slNatH1
  | ⟨1, _⟩ => slNatH2

/-- Verification that `(h^{(1)}, h^{(2)})` satisfies `h^{(d)}(w, ..., w) = w^3` (Eq. (24)). -/
theorem slNatH_isNaturalCoupling :
    IsNaturalCoupling slNatH (fun w : ℂ ↦ w ^ 3) :=
  (isNaturalCoupling_iff slNatH (fun w : ℂ ↦ w ^ 3)).mpr fun d w ↦ by
    rcases d with ⟨_ | _ | k, hk⟩
    · simp [slNatH, slNatH1]
    · simp [slNatH, slNatH2]; ring
    · omega

/-- Effective `2 × 2` polar coupling matrix `(3 σ_Re / β_Re) rotMat2 (2 ω t)` appearing in
Eq. (25) (`eq:lindifflknatc`). -/
noncomputable def slNatCouplingMatrix (σ β : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 * (σ.re / β.re)) • rotMat2 (2 * slFreq σ β * t)

/-- **Subsection III.B polar linearization** (Eq. (25), `eq:lindifflknatc`). -/
theorem slNatCoupling_polar_hasFDerivAt {n : ℕ} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (q : Fin 2 → ℝ) (A : ℝ → ∀ d : Fin 2, SymmetricHigherOrderTensor n (d.1 + 1)) (t : ℝ) :
    HasFDerivAt
      (slPolarPullback σ β
        (fun τ w j ↦ ∑ d : Fin 2, q d •
          ∑ u : Fin (d.1 + 1) → Fin n,
            (A τ d (Fin.cons j u)) •
              diffusiveCoupling (slNatH d)
                (fun r ↦ w (Fin.cons (α := fun _ ↦ Fin n) j u r))) t)
      (ContinuousLinearMap.pi fun j : Fin n ↦
        (mat2CLM (slReactionMatrix σ β)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) j) +
        ∑ ℓ : Fin n, (effectiveNaturalLaplacian q (A t) j ℓ) •
          (mat2CLM (slNatCouplingMatrix σ β t)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) ℓ))
      0 := by
  let s := slLimitCycle σ β t
  let dh₁ : ℂ →L[ℝ] ℂ := (3 * s ^ 2) • ContinuousLinearMap.id ℝ ℂ
  have hdh₁ : HasFDerivAt (fun w : ℂ ↦ w ^ 3) dh₁ s := by
    convert ((hasFDerivAt_id s).mul (hasFDerivAt_id s)).mul (hasFDerivAt_id s) using 1
    · funext w; simp; ring
    · ext v; simp [dh₁]; ring
  let dh1 : (Fin 1 → ℂ) →L[ℝ] ℂ :=
    dh₁.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0)
  let p20 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let p21 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  let dh2 : (Fin 2 → ℂ) →L[ℝ] ℂ := (s ^ 2) • p20 + (2 * s ^ 2) • p21
  let dh : ∀ d : Fin 2, (Fin (d.1 + 1) → ℂ) →L[ℝ] ℂ
    | ⟨0, _⟩ => dh1
    | ⟨1, _⟩ => dh2
  have hdh : ∀ d : Fin 2, HasFDerivAt (slNatH d) (dh d) (fun _ ↦ s) := by
    intro d
    rcases d with ⟨_ | _ | k, hk⟩
    · exact hdh₁.comp (fun _ : Fin 1 ↦ s)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt
    · convert p20.hasFDerivAt.mul (p21.hasFDerivAt.mul p21.hasFDerivAt) using 1
      · funext u; simp [slNatH, slNatH2, p20, p21, sq]
      · ext v; simp [dh, dh2, p20, p21]; ring
    · omega
  have hnat := naturalCoupling_linearized_eq (f := fun _ : ℂ ↦ (0 : ℂ)) (q := q) (A t)
    slNatH_isNaturalCoupling (hasFDerivAt_const (0 : ℂ) s) hdh hdh₁
  let coup : ℝ → (Fin n → ℂ) → Fin n → ℂ := fun τ w j ↦
    ∑ d : Fin 2, q d • ∑ u : Fin (d.1 + 1) → Fin n,
      (A τ d (Fin.cons j u)) •
        diffusiveCoupling (slNatH d) (fun r ↦ w (Fin.cons (α := fun _ ↦ Fin n) j u r))
  have hsync : coup t (fun _ ↦ s) = 0 := by
    funext j
    have hd0 : ∀ d : Fin 2, diffusiveCoupling (slNatH d) (fun _ : Fin (d.1 + 2) ↦ s) = 0 :=
      fun d ↦ (isNonInvasive_iff _).mp (diffusiveCoupling_isNonInvasive (slNatH d)) s
    dsimp only [coup]
    simp only [Fin.sum_univ_two]
    rw [hd0 0, hd0 1]
    simp
  have hcoup_eq : coup t = coupledVectorField
      (fun _ : ℂ ↦ (0 : ℂ)) q (A t) (fun d ↦ diffusiveCoupling (slNatH d)) := by
    funext w j; simp [coup, coupledVectorField_apply]
  have hdC := hcoup_eq.symm ▸ hnat
  convert slPolarPullback_hasFDerivAt hσ hβ hsync hdC using 1
  ext δp j : 2
  simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, zero_apply,
    zero_add, mat2CLM_apply]
  congr 1
  have h3s2 : 3 * s ^ 2 =
      ((3 * (σ.re / β.re) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * slFreq σ β * t : ℝ) : ℂ)) := by
    have hamp : ((slAmplitude σ β : ℂ)) ^ 2 = ((σ.re / β.re : ℝ) : ℂ) := by
      rw [slAmplitude_def, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hσ.le hβ.le)]
    have hexp2 : (Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ))) ^ 2 =
        Complex.exp (Complex.I * ((2 * slFreq σ β * t : ℝ) : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      3 * s ^ 2 = 3 * ((slAmplitude σ β : ℂ) ^ 2 *
          (Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t : ℂ))) ^ 2) := by
        dsimp only [s, slLimitCycle]; ring
      _ = ((3 * (σ.re / β.re) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * slFreq σ β * t : ℝ) : ℂ)) := by
        rw [hamp, hexp2]; push_cast; ring
  have hmat : ∀ ℓ : Fin n,
      polarFrameInv σ β t (effectiveNaturalLaplacian q (A t) j ℓ •
        (dh₁ (polarFrame σ β t (δp ℓ)))) =
      effectiveNaturalLaplacian q (A t) j ℓ • (slNatCouplingMatrix σ β t *ᵥ δp ℓ) := by
    intro ℓ
    have hlin : effectiveNaturalLaplacian q (A t) j ℓ • dh₁ (polarFrame σ β t (δp ℓ)) =
        ((effectiveNaturalLaplacian q (A t) j ℓ : ℝ) : ℂ) *
          ((3 * s ^ 2) * polarFrame σ β t (δp ℓ)) := by
      simp [dh₁, Complex.real_smul]
    rw [hlin, ← mul_assoc, polarFrameInv_mul_polarFrame hσ hβ t, complexToMat2_smul, h3s2,
      complexToMat2_smul, ← rotMat2_eq_complexToMat2]
    simp [slNatCouplingMatrix, Matrix.smul_mulVec]
  simp_rw [← hmat]
  rw [← map_sum]

/-- **Subsection III.B modal polar projection** (Eq. (26), `eq:lindifflkprojnatc`). -/
theorem slNatCoupling_polar_master_stability_iff {n : ℕ} (σ β : ℂ)
    (B : TimeVaryingEigenbasis n) (pHat pHat' : ℝ → Fin (n + 1) → (Fin 2 → ℝ))
    (hpHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ pHat τ α) (pHat' t α) t)
    (t : ℝ) :
    (∀ j : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (pHat τ) j)
        (slReactionMatrix σ β *ᵥ basisExpand B t (pHat t) j +
          ∑ ℓ : Fin (n + 1), (B.L t j ℓ) •
            (slNatCouplingMatrix σ β t *ᵥ basisExpand B t (pHat t) ℓ)) t) ↔
    (∀ γ : Fin (n + 1),
      pHat' t γ = ∑ α : Fin (n + 1), (connectionMatrix B t γ α) • pHat t α +
        (slReactionMatrix σ β *ᵥ pHat t γ +
          (B.eigenvalues t γ) • (slNatCouplingMatrix σ β t *ᵥ pHat t γ))) := by
  have h := generalized_master_stability_iff B
    (mat2CLM (slReactionMatrix σ β))
    (mat2CLM (slNatCouplingMatrix σ β t))
    pHat pHat' hpHat t
  simpa only [mat2CLM_apply] using h

/-- Transverse `4 × 4` Floquet coefficient matrix for the `3`-node natural-coupling
Stuart-Landau system (Eq. (26)) on `(ρ₁, θ₁, ρ₂, θ₂) ∈ Fin 4 → ℝ`. -/
noncomputable def slNatTransverseFloquetMatrix (σ β : ℂ) (μ₂ μ₃ Ω t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let M₂ := slReactionMatrix σ β + μ₂ • slNatCouplingMatrix σ β t
  let M₃ := slReactionMatrix σ β + μ₃ • slNatCouplingMatrix σ β t
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => M₂ 0 0 | 0, 1 => M₂ 0 1 | 0, 2 => Ω | 0, 3 => 0
    | 1, 0 => M₂ 1 0 | 1, 1 => M₂ 1 1 | 1, 2 => 0 | 1, 3 => Ω
    | 2, 0 => -Ω | 2, 1 => 0 | 2, 2 => M₃ 0 0 | 2, 3 => M₃ 0 1
    | 3, 0 => 0 | 3, 1 => -Ω | 3, 2 => M₃ 1 0 | 3, 3 => M₃ 1 1

theorem slNatTransverseFloquetMatrix_continuous (σ β : ℂ) (μ₂ μ₃ Ω : ℝ) :
    Continuous (slNatTransverseFloquetMatrix σ β μ₂ μ₃ Ω) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [slNatTransverseFloquetMatrix, Matrix.of_apply, slNatCouplingMatrix,
      Matrix.add_apply, Matrix.smul_apply, rotMat2_zero_zero, rotMat2_zero_one,
      rotMat2_one_zero, rotMat2_one_one, smul_eq_mul] <;>
    fun_prop

theorem slNatTransverseFloquetMatrix_periodic {σ β : ℂ} (hω : slFreq σ β ≠ 0)
    (μ₂ μ₃ Ω : ℝ) :
    Function.Periodic (slNatTransverseFloquetMatrix σ β μ₂ μ₃ Ω)
      (2 * Real.pi / slFreq σ β) := by
  intro t
  have harg : 2 * slFreq σ β * (t + 2 * Real.pi / slFreq σ β) =
      (2 * slFreq σ β * t + 2 * Real.pi) + 2 * Real.pi := by field_simp [hω]; ring
  have hrot : rotMat2 (2 * slFreq σ β * (t + 2 * Real.pi / slFreq σ β)) =
      rotMat2 (2 * slFreq σ β * t) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp only [slNatTransverseFloquetMatrix, slNatCouplingMatrix, hrot]

end NaturalCouplingSL

section AppendixA1AndErrata

/-- **Repaired Appendix A.1 polar linearization** (repaired Eq. (A11)): for
`g^{(1)}(w₁, w₂) = φ(w₁ - w₂)` and `g^{(2)}(w₁, w₂, w₃) = φ(w₁ - w₂) + φ(w₁ - w₃)` with
`φ 0 = 0` and `Dφ(0) = φ' • id`, the polar linearization at `0` has coupling term
`- ∑ ℓ, (φ' * (q₁ L^{(1)}_{jℓ} + 2 q₂ L^{(2)}_{jℓ})) • δp ℓ` (repairing the sign, missing
factor of `2`, and `diag(1, -1)` matrix in printed Eq. (A11)). -/
theorem slAdditiveDifference_polar_hasFDerivAt {n : ℕ} {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    {φ : ℂ → ℂ} (hφ0 : φ 0 = 0) {φ' : ℝ}
    (hdφ : HasFDerivAt φ (φ' • ContinuousLinearMap.id ℝ ℂ) 0)
    (q₁ q₂ : ℝ) (A : ℝ → ∀ d : Fin 2, SymmetricHigherOrderTensor n (d.1 + 1)) (t : ℝ) :
    HasFDerivAt
      (slPolarPullback σ β
        (fun τ w j ↦ ∑ d : Fin 2, ![q₁, q₂] d •
          ∑ u : Fin (d.1 + 1) → Fin n,
            (A τ d (Fin.cons j u)) •
              additiveDifferenceCoupling φ
                (fun r ↦ w (Fin.cons (α := fun _ ↦ Fin n) j u r))) t)
      (ContinuousLinearMap.pi fun j : Fin n ↦
        (mat2CLM (slReactionMatrix σ β)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) j) -
        ∑ ℓ : Fin n, (φ' * effectiveAdditiveLaplacian ![q₁, q₂] (A t) j ℓ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 2 → ℝ) ℓ)
      0 := by
  let s := slLimitCycle σ β t
  let q : Fin 2 → ℝ := ![q₁, q₂]
  have hadd := additiveDifference_hasFDerivAt (f := fun _ : ℂ ↦ (0 : ℂ)) (q := q) (A t)
    hφ0 (hasFDerivAt_const (0 : ℂ) s) hdφ
  let coup : ℝ → (Fin n → ℂ) → Fin n → ℂ := fun τ w j ↦
    ∑ d : Fin 2, ![q₁, q₂] d • ∑ u : Fin (d.1 + 1) → Fin n,
      (A τ d (Fin.cons j u)) •
        additiveDifferenceCoupling φ (fun r ↦ w (Fin.cons (α := fun _ ↦ Fin n) j u r))
  have hsync : coup t (fun _ ↦ s) = 0 := by
    funext j
    have h0 : ∀ d : Fin 2, additiveDifferenceCoupling φ (fun _ : Fin (d.1 + 2) ↦ s) = 0 :=
      fun d ↦ (isNonInvasive_iff _).mp (additiveDifferenceCoupling_isNonInvasive hφ0) s
    dsimp only [coup]
    simp only [Fin.sum_univ_two]
    rw [h0 0, h0 1]
    simp
  have hcoup_eq : coup t = coupledVectorField
      (fun _ : ℂ ↦ (0 : ℂ)) q (A t) (fun _ ↦ additiveDifferenceCoupling φ) := by
    funext w j; simp [coup, coupledVectorField_apply, q]
  have hdC := hcoup_eq.symm ▸ hadd
  convert slPolarPullback_hasFDerivAt hσ hβ hsync hdC using 1
  ext δp j : 2
  simp only [ContinuousLinearMap.pi_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, zero_apply,
    zero_sub, mat2CLM_apply, ContinuousLinearMap.id_apply, map_neg, map_sum, map_smul,
    polarFrameInv_polarFrame hσ hβ t, q]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [smul_smul]; congr 1; ring

/-- **Repaired Appendix A.1 modal polar projection** (repaired Eq. (A12)). -/
theorem slAdditiveDifference_polar_master_stability_iff {n : ℕ} (σ β : ℂ) (φ' : ℝ)
    (B : TimeVaryingEigenbasis n) (pHat pHat' : ℝ → Fin (n + 1) → (Fin 2 → ℝ))
    (hpHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ pHat τ α) (pHat' t α) t)
    (t : ℝ) :
    (∀ j : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (pHat τ) j)
        (slReactionMatrix σ β *ᵥ basisExpand B t (pHat t) j -
          ∑ ℓ : Fin (n + 1), (φ' * B.L t j ℓ) • basisExpand B t (pHat t) ℓ) t) ↔
    (∀ γ : Fin (n + 1),
      pHat' t γ = ∑ α : Fin (n + 1), (connectionMatrix B t γ α) • pHat t α +
        (slReactionMatrix σ β *ᵥ pHat t γ - (φ' * B.eigenvalues t γ) • pHat t γ)) := by
  have h := generalized_master_stability_iff B
    (mat2CLM (slReactionMatrix σ β))
    (-φ' • ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
    pHat pHat' hpHat t
  convert h using 2
  · refine iff_of_eq (congr_arg (fun y ↦ HasDerivAt _ y t) ?_)
    simp only [mat2CLM_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg, smul_smul]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← neg_smul]; congr 1; ring
  · refine iff_of_eq (congr_arg (fun y ↦ pHat' t _ = y) ?_)
    simp only [mat2CLM_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg, smul_smul]
    congr 1
    rw [← neg_smul]; congr 1; ring

private lemma laplacian_K2_apply (i j : Fin 2) :
    laplacian (SymmetricHigherOrderTensor.completeUniform 2 1 1) i j =
      if i = j then -1 else 1 := by
  let K₂ := SymmetricHigherOrderTensor.completeUniform 2 1 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [laplacian_diag]
    have hsplit : (∑ w : Fin 1 → Fin 2, K₂.val (Fin.cons i w)) =
        ∑ a : Fin 2, K₂.val (Fin.cons i (fun _ : Fin 1 ↦ a)) := by
      refine Finset.sum_bij (fun w _ ↦ w 0) (fun _ _ ↦ Finset.mem_univ _)
        (fun w₁ _ w₂ _ h ↦ by ext x; fin_cases x; exact congr_arg Fin.val h)
        (fun a _ ↦ ⟨fun _ ↦ a, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by congr 1; ext x; fin_cases x <;> simp)
    rw [hsplit, Fin.sum_univ_two]
    fin_cases i
    · have h0 : ¬ Function.Injective (Fin.cons (α := fun _ ↦ Fin 2) 0 (fun _ : Fin 1 ↦ 0)) :=
        fun h ↦ Fin.zero_ne_one (h (by simp))
      have h1 : Function.Injective (Fin.cons (α := fun _ ↦ Fin 2) 0 (fun _ : Fin 1 ↦ 1)) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
      simp [K₂, SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ h0,
        SymmetricHigherOrderTensor.completeUniform_apply _ h1]
    · have h0 : Function.Injective (Fin.cons (α := fun _ ↦ Fin 2) 1 (fun _ : Fin 1 ↦ 0)) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
      have h1 : ¬ Function.Injective (Fin.cons (α := fun _ ↦ Fin 2) 1 (fun _ : Fin 1 ↦ 1)) :=
        fun h ↦ Fin.zero_ne_one (h (by simp))
      simp [K₂, SymmetricHigherOrderTensor.completeUniform_apply _ h0,
        SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ h1]
  · simp only [hij, ↓reduceIte]
    rw [laplacian_offDiag K₂ hij, Fintype.sum_unique]
    exact SymmetricHigherOrderTensor.completeUniform_apply 1 (by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hij | exact absurd hab (Ne.symm hij))

private lemma laplacian_K2_fin1_apply (d : Fin 1) (i j : Fin 2) :
    laplacian (SymmetricHigherOrderTensor.completeUniform 2 (d.1 + 1) 1) i j =
      if i = j then -1 else 1 := by
  fin_cases d; exact laplacian_K2_apply i j

/-- **Counterexample refuting printed Eq. (A5) sign** (`CarlettiEtAl.tex`, line 435). -/
theorem erratum_eq_A5_sign_counterexample :
    let A : ∀ d : Fin 1, SymmetricHigherOrderTensor 2 (d.1 + 1) :=
      fun d ↦ SymmetricHigherOrderTensor.completeUniform 2 (d.1 + 1) 1
    let dg : Fin 1 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
      fun _ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let δx : Fin 2 → ℝ := ![1, 0]
    let trueDeriv0 : ℝ :=
      ∑ d : Fin 1, (1 : ℝ) • ∑ j : Fin 2, (laplacian (A d) 0 j) •
        ∑ ℓ : Fin (d.1 + 1), dg d (Pi.single ⟨ℓ.1 + 1, by omega⟩ (δx j))
    let printedEqA5_0 : ℝ := -trueDeriv0
    trueDeriv0 = -1 ∧ printedEqA5_0 = 1 ∧ trueDeriv0 ≠ printedEqA5_0 := by
  intro A dg δx trueDeriv0 printedEqA5_0
  have htrue : trueDeriv0 = -1 := by
    simp only [trueDeriv0, Fin.sum_univ_one, Fin.sum_univ_two, A, laplacian_K2_fin1_apply,
      dg, δx, smul_eq_mul, sub_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one]
    norm_num
  have hprint : printedEqA5_0 = 1 := by simp [printedEqA5_0, htrue]
  exact ⟨htrue, hprint, by rw [htrue, hprint]; norm_num⟩

/-- **Counterexample refuting printed Eq. (A7) sign** (`CarlettiEtAl.tex`, line 450). -/
theorem erratum_eq_A7_sign_counterexample :
    let A : ∀ d : Fin 1, SymmetricHigherOrderTensor 2 (d.1 + 1) :=
      fun d ↦ SymmetricHigherOrderTensor.completeUniform 2 (d.1 + 1) 1
    let δx : Fin 2 → ℝ := ![1, 0]
    let trueDeriv0 : ℝ := -∑ j : Fin 2, effectiveAdditiveLaplacian ![1] A 0 j * δx j
    let printedEqA7_0 : ℝ := ∑ j : Fin 2, effectiveAdditiveLaplacian ![1] A 0 j * δx j
    trueDeriv0 = 1 ∧ printedEqA7_0 = -1 ∧ trueDeriv0 ≠ printedEqA7_0 := by
  intro A δx trueDeriv0 printedEqA7_0
  have htrue : trueDeriv0 = 1 := by
    simp only [trueDeriv0, effectiveAdditiveLaplacian_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      A, laplacian_K2_fin1_apply, δx, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, zero_ne_one]
    norm_num
  have hprint : printedEqA7_0 = -1 := by
    have : printedEqA7_0 = -trueDeriv0 := by simp [trueDeriv0, printedEqA7_0]
    rw [this, htrue]
  exact ⟨htrue, hprint, by rw [htrue, hprint]; norm_num⟩

/-- **Counterexample refuting printed Eq. (A11)** (`CarlettiEtAl.tex`, lines 487–493). -/
theorem erratum_eq_A12_counterexample :
    let A : ∀ d : Fin 2, SymmetricHigherOrderTensor 3 (d.1 + 1) :=
      fun d ↦ SymmetricHigherOrderTensor.completeUniform 3 (d.1 + 1) 1
    let diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let δp : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![0, 0], ![0, 0]]
    let trueCoupling0 : Fin 2 → ℝ :=
      -∑ ℓ : Fin 3, ((1 : ℝ) * effectiveAdditiveLaplacian ![1, 1] A 0 ℓ) • δp ℓ
    let printedEqA12Coupling0 : Fin 2 → ℝ :=
      (1 : ℝ) • ∑ ℓ : Fin 3,
        ((1 : ℝ) * laplacian (A 0) 0 ℓ + (1 : ℝ) * laplacian (A 1) 0 ℓ) •
          (diagOneNegOne *ᵥ δp ℓ)
    trueCoupling0 = ![0, 6] ∧ printedEqA12Coupling0 = ![0, 4] ∧
      trueCoupling0 ≠ printedEqA12Coupling0 := by
  intro A diagOneNegOne δp trueCoupling0 printedEqA12Coupling0
  have hL1_00 : laplacian (A 0) 0 0 = -2 := by
    rw [laplacian_diag]
    have hsplit : (∑ w : Fin 1 → Fin 3, (A 0).val (Fin.cons 0 w)) =
        ∑ a : Fin 3, (A 0).val (Fin.cons 0 (fun _ : Fin 1 ↦ a)) := by
      refine Finset.sum_bij (fun w _ ↦ w 0) (fun _ _ ↦ Finset.mem_univ _)
        (fun w₁ _ w₂ _ h ↦ by ext x; fin_cases x; exact congr_arg Fin.val h)
        (fun a _ ↦ ⟨fun _ ↦ a, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by congr 1; ext x; fin_cases x <;> simp)
    congr 1
    change (∑ w : Fin 1 → Fin 3, (A 0).val (Fin.cons 0 w)) = 2
    rw [hsplit, Fin.sum_univ_three]
    have h0 : ¬ Function.Injective (Fin.cons (α := fun _ ↦ Fin 3) 0 (fun _ : Fin 1 ↦ 0)) :=
      fun h ↦ absurd (h (show Fin.cons (α := fun _ ↦ Fin 3) 0 (fun _ : Fin 1 ↦ 0) 0 =
        Fin.cons (α := fun _ ↦ Fin 3) 0 (fun _ : Fin 1 ↦ 0) 1 from rfl)) (by decide)
    have h1 : Function.Injective (Fin.cons (α := fun _ ↦ Fin 3) 0 (fun _ : Fin 1 ↦ 1)) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    have h2 : Function.Injective (Fin.cons (α := fun _ ↦ Fin 3) 0 (fun _ : Fin 1 ↦ 2)) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    simp [A, SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ h0,
      SymmetricHigherOrderTensor.completeUniform_apply _ h1,
      SymmetricHigherOrderTensor.completeUniform_apply _ h2]
    norm_num
  have hL2_00 : laplacian (A 1) 0 0 = -2 := by
    rw [laplacian_diag]
    have hsplit : (∑ w : Fin 2 → Fin 3, (A 1).val (Fin.cons 0 w)) =
        ∑ a : Fin 3, ∑ b : Fin 3, (A 1).val (Fin.cons 0 ![a, b]) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun w _ ↦ (w 0, w 1)) (fun _ _ ↦ Finset.mem_univ _)
        (fun w₁ _ w₂ _ h ↦ by
          ext i; fin_cases i
          · exact congr_arg Fin.val (congr_arg Prod.fst h)
          · exact congr_arg Fin.val (congr_arg Prod.snd h))
        (fun p _ ↦ ⟨![p.1, p.2], Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by
          congr 1; ext i; fin_cases i <;> rfl)
    congr 1
    change (∑ w : Fin 2 → Fin 3, (A 1).val (Fin.cons 0 w)) = 2
    dsimp only [Fin.val_one]
    rw [hsplit]
    simp only [Fin.sum_univ_three, A, Fin.val_one]
    have hnot : ∀ a b : Fin 3, (a = 0 ∨ b = 0 ∨ a = b) →
        ¬ Function.Injective (Fin.cons (α := fun _ ↦ Fin 3) 0 ![a, b]) := by
      intro a b hab hinj
      rcases hab with rfl | rfl | rfl
      · exact absurd (hinj (show Fin.cons (α := fun _ ↦ Fin 3) 0 ![0, b] 0 =
          Fin.cons (α := fun _ ↦ Fin 3) 0 ![0, b] 1 from rfl)) (by decide)
      · exact absurd (hinj (show Fin.cons (α := fun _ ↦ Fin 3) 0 ![a, 0] 0 =
          Fin.cons (α := fun _ ↦ Fin 3) 0 ![a, 0] 2 from rfl)) (by decide)
      · exact absurd (hinj (show Fin.cons (α := fun _ ↦ Fin 3) 0 ![a, a] 1 =
          Fin.cons (α := fun _ ↦ Fin 3) 0 ![a, a] 2 from rfl)) (by decide)
    have hinj12 : Function.Injective (Fin.cons (α := fun _ ↦ Fin 3) 0 ![1, 2]) := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)
    have hinj21 : Function.Injective (Fin.cons (α := fun _ ↦ Fin 3) 0 ![2, 1]) := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)
    rw [SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 0 0 (by simp)),
      SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 0 1 (by simp)),
      SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 0 2 (by simp)),
      SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 1 0 (by simp)),
      SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 1 1 (by simp)),
      SymmetricHigherOrderTensor.completeUniform_apply _ hinj12,
      SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 2 0 (by simp)),
      SymmetricHigherOrderTensor.completeUniform_apply _ hinj21,
      SymmetricHigherOrderTensor.completeUniform_apply_of_not_injective _ (hnot 2 2 (by simp))]
    norm_num
  have htrue : trueCoupling0 = ![0, 6] := by
    dsimp only [trueCoupling0]
    ext i; fin_cases i <;>
      (simp only [effectiveAdditiveLaplacian_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        hL1_00, hL2_00, δp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one]; norm_num)
  have hprint : printedEqA12Coupling0 = ![0, 4] := by
    dsimp only [printedEqA12Coupling0]
    ext i; fin_cases i
    · simp only [Fin.sum_univ_three, hL1_00, hL2_00, δp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
      simp [diagOneNegOne, Matrix.mulVec, dotProduct]
    · simp only [Fin.sum_univ_three, hL1_00, hL2_00, δp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
      simp [diagOneNegOne, Matrix.mulVec, dotProduct]
      norm_num
  exact ⟨htrue, hprint, fun heq ↦ by
    have h1 := congr_fun heq 1
    rw [htrue, hprint] at h1
    norm_num at h1⟩

/-- **Counterexample refuting printed Eq. (A12)** (`CarlettiEtAl.tex`, lines 497–504). -/
theorem erratum_eq_A13_counterexample :
    let σ : ℂ := ⟨1, 43 / 10⟩
    let β : ℂ := ⟨1, 11 / 10⟩
    let diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let v : Fin 2 → ℝ := ![1, 0]
    let repairedModal : Fin 2 → ℝ := slReactionMatrix σ β *ᵥ v - ((1 : ℝ) * (-2 : ℝ)) • v
    let printedEqA13Modal : Fin 2 → ℝ :=
      slReactionMatrix σ β *ᵥ v + ((1 : ℝ) * (-2 : ℝ)) • (diagOneNegOne *ᵥ v)
    repairedModal = ![0, -11 / 5] ∧ printedEqA13Modal = ![-4, -11 / 5] ∧
      repairedModal ≠ printedEqA13Modal := by
  intro σ β diagOneNegOne v repairedModal printedEqA13Modal
  have hrep : repairedModal = ![0, -11 / 5] := by
    ext i; fin_cases i
    · simp only [repairedModal, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Fin.zero_eta]
      simp [slReactionMatrix, σ, β, Matrix.mulVec, dotProduct]
    · simp only [repairedModal, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      simp [slReactionMatrix, σ, β, Matrix.mulVec, dotProduct]
      norm_num
  have hprint : printedEqA13Modal = ![-4, -11 / 5] := by
    ext i; fin_cases i
    · simp only [printedEqA13Modal, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Fin.zero_eta]
      simp [slReactionMatrix, diagOneNegOne, σ, β, Matrix.mulVec, dotProduct]
      norm_num
    · simp only [printedEqA13Modal, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      simp [slReactionMatrix, diagOneNegOne, σ, β, Matrix.mulVec, dotProduct]
      norm_num
  exact ⟨hrep, hprint, fun heq ↦ by
    have h0 := congr_fun heq 0
    rw [hrep, hprint] at h0
    norm_num at h0⟩

/-- **Structural impossibility for `diag(1, -1)` in rotating polar coordinates**: whenever
`σ_Re > 0`, `β_Re > 0`, `ω = slFreq σ β ≠ 0`, and `φ' ≠ 0`, no time-independent `ℝ`-linear
operator `dφ : ℂ →L[ℝ] ℂ` conjugates under `polarFrame σ β t` to `φ' • diag(1, -1)`
for all `t`. -/
theorem erratum_no_linear_deriv_gives_diag_one_neg_one {σ β : ℂ} (hσ : 0 < σ.re) (hβ : 0 < β.re)
    (hω : slFreq σ β ≠ 0) {φ' : ℝ} (hφ' : φ' ≠ 0) :
    ¬ ∃ dφ : ℂ →L[ℝ] ℂ, ∀ (t : ℝ) (v : Fin 2 → ℝ),
      polarFrameInv σ β t (-dφ (polarFrame σ β t v)) = ![φ' * v 0, -φ' * v 1] := by
  rintro ⟨dφ, hconj⟩
  have hlin : ∀ (t : ℝ) (v : Fin 2 → ℝ),
      -dφ (polarFrame σ β t v) = polarFrame σ β t ![φ' * v 0, -φ' * v 1] := fun t v ↦ by
    have hc := congr_arg (polarFrame σ β t) (hconj t v)
    rwa [polarFrame_polarFrameInv hσ hβ t] at hc
  let r := slAmplitude σ β
  have hr_ne : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (div_pos hσ hβ)))
  have h0_I : -dφ ((r : ℂ) * Complex.I) = -(φ' : ℂ) * ((r : ℂ) * Complex.I) := by
    have h := hlin 0 ![0, 1]
    have hL : polarFrame σ β 0 ![0, 1] = (r : ℂ) * Complex.I := by
      simp [polarFrame_apply, slLimitCycle_def, r]
    have hR : polarFrame σ β 0 ![φ' * 0, -φ' * 1] = -(φ' : ℂ) * ((r : ℂ) * Complex.I) := by
      simp [polarFrame_apply, slLimitCycle_def, r]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hL, hR] at h
    exact h
  let t₁ := Real.pi / (2 * slFreq σ β)
  have hexp_t₁ : Complex.exp (Complex.I * (slFreq σ β : ℂ) * (t₁ : ℂ)) = Complex.I := by
    have harg : Complex.I * (slFreq σ β : ℂ) * (t₁ : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [t₁]; push_cast
      have hωc : (slFreq σ β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      field_simp [hωc]
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have ht₁_0 : -dφ ((r : ℂ) * Complex.I) = (φ' : ℂ) * ((r : ℂ) * Complex.I) := by
    have h := hlin t₁ ![1, 0]
    have hL : polarFrame σ β t₁ ![1, 0] = (r : ℂ) * Complex.I := by
      simp [polarFrame_apply, slLimitCycle_def, r, hexp_t₁]
    have hR : polarFrame σ β t₁ ![φ' * 1, -φ' * 0] = (φ' : ℂ) * ((r : ℂ) * Complex.I) := by
      simp [polarFrame_apply, slLimitCycle_def, r, hexp_t₁]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hL, hR] at h
    exact h
  rw [h0_I] at ht₁_0
  have hzero : 2 * (φ' : ℂ) * (r : ℂ) * Complex.I = 0 := by linear_combination -ht₁_0
  have hφ'c : (φ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hφ'c) hr_ne) Complex.I_ne_zero hzero

end AppendixA1AndErrata

end

end Papers.arxiv_2307_04568
