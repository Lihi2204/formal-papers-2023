module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerEquations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_02662.EulerAngles

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Normal-Vector Evolution, Precession, Nutation Bounds, and Fair Region

Formalization of Section 3.2 and the fair-region geometry of Section 5 of Shilun Li, *"Dynamics
and Probability in the Toss of a Coin with Symmetric Inhomogeneous Density"* (`arXiv:2310.02662v1`),
under standard Lean axioms.

## Mathematical overview

1. **Normal-vector evolution and heads-up criterion**: `normalVecRef` (`coinAttitude *ᵥ e₃`),
   explicit formula `normal_evolution`, vertical projection `normalVecRef_dot_e2`, and
   `heads_up_iff`.
2. **Precession speed bounds**: constant rate $\|\bm{L}\| I_x^{-1}$ for uniform coins, global
   bounds $\|\bm{L}\| I_y^{-1} \le \dot{\psi}_t \le \|\bm{L}\| I_x^{-1}$ for non-uniform coins,
   and sharp attainment of both endpoints when $c_1 > 0$.
3. **Nutation extrema and repaired regime partition**: `nutationC1`, `nutationC2`, `thetaMin`,
   `thetaMax`, global invariants `nutation_energy_identities`, trajectory containment
   `coinTheta_mem_Icc`, sharp attainment across oscillatory regimes ($c_1 > 0$ and $c_1 < 0$),
   and counterexample `literal_remark_nutation_false` for the overlapping $c_2 \ge 0$ condition in
   Remark `\label{remark::nutation}`.
4. **Fair region geometry**: `fairRegion` $S_F$ for non-uniform coins, equivalence with
   $c_1 < 0$ and supplementary extrema $\theta_m + \theta_M = \pi$, positive 2D Lebesgue measure
   of $S_F$, and measure-zero uniform fair line $\theta_0 = \frac{\pi}{2}$.

## Main declarations

- `normalVecRef`, `normal_evolution`, `normalVecRef_dot_e2`, `heads_up_iff`, `heads_up_cot_iff`.
- `IsEulerAngleSolution.hasDerivAt_psi_of_isUniform`,
  `IsEulerAngleSolution.deriv_psi_bounds_of_isNonUniform`, `deriv_coinPsi_attains_bounds`.
- `nutationC1`, `nutationC2`, `thetaMin`, `thetaMax`, `nutation_energy_identities`,
  `coinTheta_mem_Icc`, `coinTheta_attains_extrema`, `literal_remark_nutation_false`.
- `fairRegion`, `mem_fairRegion_iff_nutationC1_neg`, `fairRegion_volume_pos`,
  `uniform_fairLine_volume_zero`.

## Source correspondence

- Section 3.2 (`\label{sec::normal vec}`):
  - Theorem `\label{normal evolution}`: `normalVecRef`, `normal_evolution`,
    `normalVecRef_coinAngles_rigidBody`.
  - Corollary `\label{col::criteria}` (Eq. (11)): `normalVecRef_dot_e2`, `heads_up_iff`,
    `heads_up_cot_iff`.
  - Remark `\label{remark::precession}`: `IsEulerAngleSolution.hasDerivAt_psi_of_isUniform`,
    `IsEulerAngleSolution.deriv_psi_bounds_of_isNonUniform`, `deriv_coinPsi_attains_bounds`.
  - Remark `\label{remark::nutation}` (Eqs. (12)–(16)): `nutationC1`, `nutationC2`, `thetaMin`,
    `thetaMax`, `coinTheta_mem_Icc`, `coinTheta_attains_extrema`, `literal_remark_nutation_false`.
  - Eq. (17) (`\label{SF}`) & Section 5 line 582: `fairRegion`,
    `mem_fairRegion_iff_nutationC1_neg`, `fairRegion_volume_pos`, `uniform_fairLine_volume_zero`.

## Formalization notes

- **Section 3.2, Remark `\label{remark::nutation}` (line 325)**: the second branch of the
  piecewise $(\theta_m, \theta_M)$ formula states `if c_2 \ge 0 and \theta_0 \in [0, \pi/2]`
  instead of `if c_1 \ge 0 and \theta_0 \in [0, \pi/2]`. Because $c_2 \ge 0$ holds unconditionally
  (`nutationC1_le_nutationC2`), line 325 overlaps with line 324 whenever $c_1 < 0$ and
  $\theta_0 \in (0, \frac{\pi}{2})$, predicting an invalid upper bound $\arccos(\sqrt{c_1})$
  (which evaluates to $\frac{\pi}{2}$ under real square-root totalization and is non-real in
  ordinary arithmetic) even though $\theta_t$ enters $(\frac{\pi}{2}, \pi)$
  (`literal_remark_nutation_false`). Replacing $c_2 \ge 0$ with $c_1 \ge 0$ makes the partition
  exhaustive, disjoint, and universally valid (`coinTheta_mem_Icc`).
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

open Matrix MeasureTheory
open scoped Matrix

/-! ### 1. Evolution of the Unit Normal Vector and Heads-Up Criterion -/

/-- Reference-frame unit normal vector $\bm{n}^r = A_1(\alpha,\beta)\,A_2(\varphi,\theta,\psi)\,
(0, 0, 1)^\top$ to the heads face of the coin. -/
noncomputable def normalVecRef (α β φ θ ψ : ℝ) : Fin 3 → ℝ :=
  coinAttitude α β φ θ ψ *ᵥ ![0, 0, 1]

theorem normalVecRef_def (α β φ θ ψ : ℝ) :
    normalVecRef α β φ θ ψ = coinAttitude α β φ θ ψ *ᵥ ![0, 0, 1] := rfl

/-- Explicit closed-form formula for the reference-frame unit normal vector $\bm{n}^r$
(Theorem `\label{normal evolution}`). -/
@[simp, grind =]
theorem normal_evolution (α β φ θ ψ : ℝ) :
    normalVecRef α β φ θ ψ =
      ![-Real.cos α * Real.cos β * Real.cos ψ * Real.sin θ +
          Real.sin α * Real.sin ψ * Real.sin θ + Real.cos α * Real.sin β * Real.cos θ,
        -Real.sin α * Real.cos β * Real.cos ψ * Real.sin θ -
          Real.cos α * Real.sin ψ * Real.sin θ + Real.sin α * Real.sin β * Real.cos θ,
        Real.sin β * Real.cos ψ * Real.sin θ + Real.cos β * Real.cos θ] := by
  ext i
  fin_cases i <;>
    simp [normalVecRef_def, coinAttitude_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, rotMatrixA1_apply, rotMatrixA2_apply] <;>
    ring

/-- `normalVecRef` has unit Euclidean norm. -/
theorem normalVecRef_dot_self (α β φ θ ψ : ℝ) :
    normalVecRef α β φ θ ψ ⬝ᵥ normalVecRef α β φ θ ψ = 1 := by
  have hO := (coinAttitude_mem_specialOrthogonalGroup α β φ θ ψ).1
  rw [normalVecRef_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hO, Matrix.one_mulVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- Along the global Euler-angle trajectory `(coinPhi, coinTheta, coinPsi)`, `normalVecRef` is
the third column of the torque-free $\mathrm{SO}(3)$ attitude curve `R t` solving
`Dynamics.IsMatrixEulerSolution c.diagMat` and conserving `angMomRef normL α β`. -/
theorem normalVecRef_coinAngles_rigidBody {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL α β φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ : ℝ) :
    let φ := coinPhi c normL φ₀ θ₀
    let θ := coinTheta c normL φ₀ θ₀
    let ψ := coinPsi c normL φ₀ θ₀ ψ₀
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ coinAttitude α β (φ t) (θ t) (ψ t)
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ Dynamics.bodyAngularVel (R t) (Dynamics.matrixEntryDeriv R t)
    (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t, R t *ᵥ ![0, 0, 1] = normalVecRef α β (φ t) (θ t) (ψ t)) ∧
      (∀ t, R t *ᵥ (c.diagMat *ᵥ Ω t) = angMomRef normL α β) ∧
      Dynamics.IsMatrixEulerSolution c.diagMat Ω := by
  have hphys : c.IsPhysical := hc.elim CoinInertia.IsUniform.isPhysical
    CoinInertia.IsNonUniform.isPhysical
  obtain ⟨hSO, _, hsp, hEu⟩ :=
    (isEulerAngleSolution_coinAngles hc normL φ₀ hθ₀ ψ₀).1.attitude_rigidBody_motion
      (α := α) (β := β) hphys
  exact ⟨hSO, fun _ ↦ rfl, hsp, hEu⟩

/-- Vertical projection $\bm{n}^r(t) \cdot \bm{k} = \cos\beta\cos\theta +
\sin\beta\sin\theta\cos\psi$ (Corollary `\label{col::criteria}`, Eq. (11)). -/
theorem normalVecRef_dot_e2 (α β φ θ ψ : ℝ) :
    normalVecRef α β φ θ ψ ⬝ᵥ ![0, 0, 1] =
      Real.cos β * Real.cos θ + Real.sin β * Real.sin θ * Real.cos ψ := by
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- Heads-up criterion: $n_z^r > 0$ iff $\sin\beta\sin\theta\cos\psi > -\cos\beta\cos\theta$. -/
theorem heads_up_iff (α β φ θ ψ : ℝ) :
    0 < normalVecRef α β φ θ ψ 2 ↔
      -(Real.cos β * Real.cos θ) < Real.sin β * Real.sin θ * Real.cos ψ := by
  rw [normal_evolution, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  constructor <;> intro h <;> linarith

/-- Cotangent form of the heads-up criterion when $\sin\beta > 0$ and $\sin\theta > 0$:
$n_z^r > 0 \iff \cos\psi > -\cot\beta\cot\theta$. -/
theorem heads_up_cot_iff (α : ℝ) {β : ℝ} (hβ : 0 < Real.sin β) (φ : ℝ) {θ : ℝ}
    (hθ : 0 < Real.sin θ) (ψ : ℝ) :
    0 < normalVecRef α β φ θ ψ 2 ↔ -(Real.cot β * Real.cot θ) < Real.cos ψ := by
  rw [heads_up_iff, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hmul : 0 < Real.sin β * Real.sin θ := mul_pos hβ hθ
  constructor <;> intro h
  · have := div_lt_div_of_pos_right h hmul
    field_simp [hβ.ne', hθ.ne'] at this ⊢
    linarith
  · have := mul_lt_mul_of_pos_left h hmul
    field_simp [hβ.ne', hθ.ne'] at this ⊢
    linarith

/-! ### 2. Precession Speed Bounds -/

/-- For a uniform coin ($0 < I_x = I_y < I_z$), precession $\psi_t$ has constant speed
$\|\bm{L}\| I_x^{-1}$. -/
theorem IsEulerAngleSolution.hasDerivAt_psi_of_isUniform {c : CoinInertia} (hc : c.IsUniform)
    {normL : ℝ} {φ θ ψ : ℝ → ℝ} (h : IsEulerAngleSolution c normL φ θ ψ) (t : ℝ) :
    HasDerivAt ψ (normL * c.Ix⁻¹) t := by
  refine (h.1 t).congr_deriv ?_
  rw [← hc.2.1, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/-- For a non-uniform coin ($0 < I_x < I_y < I_z$) with $0 \le \|\bm{L}\|$, every precession speed
lies in $[\|\bm{L}\| I_y^{-1}, \|\bm{L}\| I_x^{-1}]$. -/
theorem IsEulerAngleSolution.deriv_psi_bounds_of_isNonUniform {c : CoinInertia}
    (hc : c.IsNonUniform) {normL : ℝ} (hL : 0 ≤ normL) {φ θ ψ : ℝ → ℝ}
    (h : IsEulerAngleSolution c normL φ θ ψ) (t : ℝ) :
    normL * c.Iy⁻¹ ≤ deriv ψ t ∧ deriv ψ t ≤ normL * c.Ix⁻¹ := by
  rw [(h.1 t).deriv]
  have hsc : Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ t)
  have hlt : c.Iy⁻¹ < c.Ix⁻¹ := hc.inv_iy_lt_inv_ix
  have h1 : c.Iy⁻¹ ≤ Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc c.Iy⁻¹ = (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * c.Iy⁻¹ := by rw [hsc, one_mul]
      _ ≤ Real.cos (φ t) ^ 2 * c.Ix⁻¹ + Real.sin (φ t) ^ 2 * c.Iy⁻¹ := by
          nlinarith [sq_nonneg (Real.cos (φ t)), hlt]
  have h2 : Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy ≤ c.Ix⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc Real.cos (φ t) ^ 2 * c.Ix⁻¹ + Real.sin (φ t) ^ 2 * c.Iy⁻¹
        ≤ (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * c.Ix⁻¹ := by
          nlinarith [sq_nonneg (Real.sin (φ t)), hlt]
      _ = c.Ix⁻¹ := by rw [hsc, one_mul]
  exact ⟨mul_le_mul_of_nonneg_left h1 hL, mul_le_mul_of_nonneg_left h2 hL⟩

/-! ### 3. Nutation Extrema $c_1, c_2$, Regime Partition, and Sharp Attainment -/

/-- First nutation threshold
$c_1 = \cos^2\theta_0 - \frac{I_x^{-1} - I_y^{-1}}{I_y^{-1} - I_z^{-1}}\cos^2\varphi_0
\sin^2\theta_0$. -/
noncomputable def nutationC1 (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  Real.cos θ₀ ^ 2 -
    ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹)) * Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2

theorem nutationC1_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    nutationC1 c φ₀ θ₀ = Real.cos θ₀ ^ 2 -
      ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹)) * Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2 := rfl

/-- Second nutation threshold
$c_2 = \cos^2\theta_0 + \frac{I_x^{-1} - I_y^{-1}}{I_x^{-1} - I_z^{-1}}\sin^2\varphi_0
\sin^2\theta_0$. -/
noncomputable def nutationC2 (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  Real.cos θ₀ ^ 2 +
    ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) * Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2

theorem nutationC2_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    nutationC2 c φ₀ θ₀ = Real.cos θ₀ ^ 2 +
      ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) * Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2 := rfl

/-- Minimum nutation angle $\theta_m(\varphi_0, \theta_0)$ under the repaired partition
($c_1 < 0$; $0 \le c_1$ and $\theta_0 \le \frac{\pi}{2}$;
$0 \le c_1$ and $\theta_0 > \frac{\pi}{2}$). -/
noncomputable def thetaMin (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  if nutationC1 c φ₀ θ₀ < 0 then Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))
  else if θ₀ ≤ Real.pi / 2 then Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))
  else Real.pi - Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀))

/-- Maximum nutation angle $\theta_M(\varphi_0, \theta_0)$ under the repaired partition. -/
noncomputable def thetaMax (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  if nutationC1 c φ₀ θ₀ < 0 then Real.pi - Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))
  else if θ₀ ≤ Real.pi / 2 then Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀))
  else Real.pi - Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))

theorem thetaMin_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    thetaMin c φ₀ θ₀ =
      if nutationC1 c φ₀ θ₀ < 0 then Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))
      else if θ₀ ≤ Real.pi / 2 then Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))
      else Real.pi - Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀)) := rfl

theorem thetaMax_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    thetaMax c φ₀ θ₀ =
      if nutationC1 c φ₀ θ₀ < 0 then Real.pi - Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀))
      else if θ₀ ≤ Real.pi / 2 then Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀))
      else Real.pi - Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀)) := rfl

/-- Unconditional bounds $0 \le c_2 \le 1$ and $c_1 \le \cos^2\theta_0 \le c_2$ for any
non-uniform coin. -/
theorem nutationC1_le_nutationC2 {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ θ₀ : ℝ) :
    nutationC1 c φ₀ θ₀ ≤ Real.cos θ₀ ^ 2 ∧
      Real.cos θ₀ ^ 2 ≤ nutationC2 c φ₀ θ₀ ∧
      0 ≤ nutationC2 c φ₀ θ₀ ∧ nutationC2 c φ₀ θ₀ ≤ 1 := by
  have hxy := hc.inv_ix_sub_inv_iy_pos
  have hyz := hc.inv_iy_sub_inv_iz_pos
  have hxz := hc.inv_ix_sub_inv_iz_pos
  have hc1_le : nutationC1 c φ₀ θ₀ ≤ Real.cos θ₀ ^ 2 := by
    rw [nutationC1_def, sub_le_self_iff]
    exact mul_nonneg (mul_nonneg (div_nonneg hxy.le hyz.le) (sq_nonneg _)) (sq_nonneg _)
  have hle_c2 : Real.cos θ₀ ^ 2 ≤ nutationC2 c φ₀ θ₀ := by
    rw [nutationC2_def, le_add_iff_nonneg_right]
    exact mul_nonneg (mul_nonneg (div_nonneg hxy.le hxz.le) (sq_nonneg _)) (sq_nonneg _)
  have hc2_le1 : nutationC2 c φ₀ θ₀ ≤ 1 := by
    have hdiv : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) ≤ 1 :=
      (div_le_one hxz).mpr (by linarith [hc.inv_iz_lt_inv_iy])
    rw [nutationC2_def]
    calc Real.cos θ₀ ^ 2 +
          ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) * Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2
        ≤ Real.cos θ₀ ^ 2 + 1 * 1 * Real.sin θ₀ ^ 2 := by
          gcongr
          exact Real.sin_sq_le_one φ₀
      _ = 1 := by rw [one_mul, one_mul, Real.cos_sq_add_sin_sq]
  exact ⟨hc1_le, hle_c2, (sq_nonneg _).trans hle_c2, hc2_le1⟩

/-- For a uniform coin, $c_1 = c_2 = \cos^2\theta_0$ and $\theta_m = \theta_M = \theta_0$. -/
theorem thetaMin_eq_thetaMax_of_isUniform {c : CoinInertia} (hc : c.IsUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc 0 Real.pi) :
    nutationC1 c φ₀ θ₀ = Real.cos θ₀ ^ 2 ∧
      nutationC2 c φ₀ θ₀ = Real.cos θ₀ ^ 2 ∧
      thetaMin c φ₀ θ₀ = θ₀ ∧ thetaMax c φ₀ θ₀ = θ₀ := by
  have hc1 : nutationC1 c φ₀ θ₀ = Real.cos θ₀ ^ 2 := by simp [nutationC1_def, hc.2.1]
  have hc2 : nutationC2 c φ₀ θ₀ = Real.cos θ₀ ^ 2 := by simp [nutationC2_def, hc.2.1]
  have hn : ¬ nutationC1 c φ₀ θ₀ < 0 := by rw [hc1]; exact not_lt.mpr (sq_nonneg _)
  have hpi2 : θ₀ ≤ Real.pi + Real.pi / 2 := hθ₀.2.trans (by linarith [Real.pi_pos])
  refine ⟨hc1, hc2, ?_, ?_⟩
  · rw [thetaMin_def]
    simp only [hn, ↓reduceIte]
    split_ifs with hle
    · have hc0 : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₀.1], hle⟩
      rw [hc2, Real.sqrt_sq hc0, Real.arccos_cos hθ₀.1 hθ₀.2]
    · have hc0 : Real.cos θ₀ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hle).le hpi2
      rw [hc1, Real.sqrt_sq_eq_abs, abs_of_nonpos hc0, Real.arccos_neg, Real.arccos_cos hθ₀.1 hθ₀.2]
      ring
  · rw [thetaMax_def]
    simp only [hn, ↓reduceIte]
    split_ifs with hle
    · have hc0 : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₀.1], hle⟩
      rw [hc1, Real.sqrt_sq hc0, Real.arccos_cos hθ₀.1 hθ₀.2]
    · have hc0 : Real.cos θ₀ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hle).le hpi2
      rw [hc2, Real.sqrt_sq_eq_abs, abs_of_nonpos hc0, Real.arccos_neg, Real.arccos_cos hθ₀.1 hθ₀.2]
      ring

/-- Exact quadratic conservation identities connecting $l_z^b(t)^2$, $c_1$, and $c_2$ along any
unit vector $\bm{l}$ with the same rotational energy as `unitAngMomBody φ₀ θ₀`. -/
theorem nutation_energy_identities {c : CoinInertia} (hc : c.IsNonUniform) {φ₀ θ₀ : ℝ}
    {l : Fin 3 → ℝ} (hl_unit : l ⬝ᵥ l = 1)
    (hl_energy : rotEnergy c l = rotEnergy c (unitAngMomBody φ₀ θ₀)) :
    (c.Iy⁻¹ - c.Iz⁻¹) * (l 2 ^ 2 - nutationC1 c φ₀ θ₀) = (c.Ix⁻¹ - c.Iy⁻¹) * l 0 ^ 2 ∧
      (c.Ix⁻¹ - c.Iz⁻¹) * (nutationC2 c φ₀ θ₀ - l 2 ^ 2) = (c.Ix⁻¹ - c.Iy⁻¹) * l 1 ^ 2 := by
  have hyz := hc.inv_iy_sub_inv_iz_pos.ne'
  have hxz := hc.inv_ix_sub_inv_iz_pos.ne'
  have hS : l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hl_unit
  have hS0 : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₀
  have hSθ : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
  simp only [rotEnergy_apply, unitAngMomBody_zero, unitAngMomBody_one, unitAngMomBody_two,
    div_eq_mul_inv] at hl_energy
  constructor
  · have hmul : (c.Iy⁻¹ - c.Iz⁻¹) * (l 2 ^ 2 - nutationC1 c φ₀ θ₀) =
        (c.Iy⁻¹ - c.Iz⁻¹) * (l 2 ^ 2 - Real.cos θ₀ ^ 2) +
          (c.Ix⁻¹ - c.Iy⁻¹) * Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2 := by
      rw [nutationC1_def]; field_simp [hyz]; ring
    rw [hmul]
    linear_combination -2 * hl_energy + c.Iy⁻¹ * hS - c.Iy⁻¹ * hSθ -
      c.Iy⁻¹ * Real.sin θ₀ ^ 2 * hS0
  · have hmul : (c.Ix⁻¹ - c.Iz⁻¹) * (nutationC2 c φ₀ θ₀ - l 2 ^ 2) =
        (c.Ix⁻¹ - c.Iz⁻¹) * (Real.cos θ₀ ^ 2 - l 2 ^ 2) +
          (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2 := by
      rw [nutationC2_def]; field_simp [hxz]; ring
    rw [hmul]
    linear_combination 2 * hl_energy - c.Ix⁻¹ * hS + c.Ix⁻¹ * hSθ +
      c.Ix⁻¹ * Real.sin θ₀ ^ 2 * hS0

private lemma nutation_twoK_identities {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ θ₀ : ℝ) :
    let twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
    1 - c.Iy * twoK = c.Iy * (c.Iy⁻¹ - c.Iz⁻¹) * nutationC1 c φ₀ θ₀ ∧
      1 - c.Ix * twoK = c.Ix * (c.Ix⁻¹ - c.Iz⁻¹) * nutationC2 c φ₀ θ₀ := by
  intro twoK
  obtain ⟨hx, hy, _⟩ := hc.isPhysical
  have hS0 : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₀
  have hSθ : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
  have h2K : twoK = Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2 * c.Ix⁻¹ +
      Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2 * c.Iy⁻¹ + Real.cos θ₀ ^ 2 * c.Iz⁻¹ := by
    simp only [twoK, rotEnergy_apply, unitAngMomBody_zero, unitAngMomBody_one, unitAngMomBody_two,
      div_eq_mul_inv]
    ring
  have hc1_mul : (c.Iy⁻¹ - c.Iz⁻¹) * nutationC1 c φ₀ θ₀ =
      (c.Iy⁻¹ - c.Iz⁻¹) * Real.cos θ₀ ^ 2 -
        (c.Ix⁻¹ - c.Iy⁻¹) * Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2 := by
    rw [nutationC1_def, mul_sub, show (c.Iy⁻¹ - c.Iz⁻¹) * ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹) *
        Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2) =
        ((c.Iy⁻¹ - c.Iz⁻¹) * ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹))) *
          (Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2) by ring,
      mul_div_cancel₀ _ hc.inv_iy_sub_inv_iz_pos.ne']
    ring
  have hc2_mul : (c.Ix⁻¹ - c.Iz⁻¹) * nutationC2 c φ₀ θ₀ =
      (c.Ix⁻¹ - c.Iz⁻¹) * Real.cos θ₀ ^ 2 +
        (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2 := by
    rw [nutationC2_def, mul_add, show (c.Ix⁻¹ - c.Iz⁻¹) * ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) *
        Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2) =
        ((c.Ix⁻¹ - c.Iz⁻¹) * ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹))) *
          (Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2) by ring,
      mul_div_cancel₀ _ hc.inv_ix_sub_inv_iz_pos.ne']
    ring
  have h1 : Real.cos φ₀ ^ 2 * Real.sin θ₀ ^ 2 + Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2 +
      Real.cos θ₀ ^ 2 = 1 := by
    linear_combination Real.sin θ₀ ^ 2 * hS0 + hSθ
  constructor
  · rw [mul_assoc, hc1_mul, h2K, show (1 : ℝ) = c.Iy * c.Iy⁻¹ from (mul_inv_cancel₀ hy.ne').symm]
    linear_combination -c.Iy * c.Iy⁻¹ * h1
  · rw [mul_assoc, hc2_mul, h2K, show (1 : ℝ) = c.Ix * c.Ix⁻¹ from (mul_inv_cancel₀ hx.ne').symm]
    linear_combination -c.Ix * c.Ix⁻¹ * h1

/-- Along any `coinAngMomUnit` trajectory of a non-uniform coin, $c_1 \le l_z^b(t)^2 \le c_2$. -/
theorem nutationC1_le_sq_le_nutationC2 {c : CoinInertia} (hc : c.IsNonUniform)
    (normL φ₀ θ₀ t : ℝ) :
    nutationC1 c φ₀ θ₀ ≤ coinAngMomUnit c normL φ₀ θ₀ t 2 ^ 2 ∧
      coinAngMomUnit c normL φ₀ θ₀ t 2 ^ 2 ≤ nutationC2 c φ₀ θ₀ := by
  let l₁ := coinAngMomUnit c 1 φ₀ θ₀
  obtain ⟨hl₁_sol, _, hl₁_unit⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 φ₀ θ₀
  have hl₁_sol' : IsBodyAngMomSolution c l₁ := by simpa [l₁, one_smul] using hl₁_sol
  have hE : rotEnergy c (l₁ (normL * t)) = rotEnergy c (unitAngMomBody φ₀ θ₀) := by
    simpa [l₁, coinAngMomUnit_zero] using hl₁_sol'.rotEnergy_const (normL * t) 0
  obtain ⟨h1, h2⟩ := nutation_energy_identities hc (hl₁_unit (normL * t)) hE
  have hxy := hc.inv_ix_sub_inv_iy_pos
  have hyz := hc.inv_iy_sub_inv_iz_pos
  have hxz := hc.inv_ix_sub_inv_iz_pos
  rw [coinAngMomUnit_eq_one_mul]
  constructor
  · have hm : 0 ≤ (c.Iy⁻¹ - c.Iz⁻¹) * (l₁ (normL * t) 2 ^ 2 - nutationC1 c φ₀ θ₀) := by
      rw [h1]; exact mul_nonneg hxy.le (sq_nonneg _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm hyz)
  · have hm : 0 ≤ (c.Ix⁻¹ - c.Iz⁻¹) * (nutationC2 c φ₀ θ₀ - l₁ (normL * t) 2 ^ 2) := by
      rw [h2]; exact mul_nonneg hxy.le (sq_nonneg _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm hxz)

/-- **Global nutation containment**: for every non-uniform coin, initial angles $\varphi_0 \in
\mathbb{R}$, $\theta_0 \in (0, \pi)$, and $t \in \mathbb{R}$, $\theta_t \in [\theta_m, \theta_M]$
and $0 < \theta_m \le \theta_M < \pi$. -/
theorem coinTheta_mem_Icc {c : CoinInertia} (hc : c.IsNonUniform) (normL φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    coinTheta c normL φ₀ θ₀ t ∈ Set.Icc (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) ∧
      0 < thetaMin c φ₀ θ₀ ∧ thetaMin c φ₀ θ₀ ≤ thetaMax c φ₀ θ₀ ∧
      thetaMax c φ₀ θ₀ < Real.pi := by
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
  have hc2_lt1 : nutationC2 c φ₀ θ₀ < 1 := by
    have hxy := hc.inv_ix_sub_inv_iy_pos
    have hxz := hc.inv_ix_sub_inv_iz_pos
    have hyz := hc.inv_iy_sub_inv_iz_pos
    have hdiv : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) < 1 :=
      (div_lt_one hxz).mpr (by linarith)
    rw [nutationC2_def]
    calc Real.cos θ₀ ^ 2 +
          ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) * Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2
        ≤ Real.cos θ₀ ^ 2 +
          ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) * 1 * Real.sin θ₀ ^ 2 := by
          gcongr; exact Real.sin_sq_le_one φ₀
      _ < Real.cos θ₀ ^ 2 + 1 * 1 * Real.sin θ₀ ^ 2 := by
          have hsq_pos : 0 < Real.sin θ₀ ^ 2 := sq_pos_of_pos hsin_pos
          linarith [mul_lt_mul_of_pos_right hdiv hsq_pos]
      _ = 1 := by rw [one_mul, one_mul, Real.cos_sq_add_sin_sq]
  have hc2_nonneg : 0 ≤ nutationC2 c φ₀ θ₀ := (nutationC1_le_nutationC2 hc φ₀ θ₀).2.2.1
  have hrc2_lt1 : Real.sqrt (nutationC2 c φ₀ θ₀) < 1 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hc2_lt1)
  have harc_c2_pos : 0 < Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀)) :=
    Real.arccos_pos.mpr hrc2_lt1
  have harc_c2_le : Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀)) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
  obtain ⟨hlb_sq, hub_sq⟩ := nutationC1_le_sq_le_nutationC2 hc normL φ₀ θ₀ t
  set z := coinAngMomUnit c normL φ₀ θ₀ t 2
  have hz_abs_le : |z| ≤ Real.sqrt (nutationC2 c φ₀ θ₀) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hub_sq
  have htheta_eq : coinTheta c normL φ₀ θ₀ t = Real.arccos z := rfl
  by_cases hc1_neg : nutationC1 c φ₀ θ₀ < 0
  · rw [thetaMin_def, thetaMax_def]
    simp only [hc1_neg, ↓reduceIte, htheta_eq]
    obtain ⟨hz_ge, hz_le⟩ := abs_le.mp hz_abs_le
    refine ⟨⟨Real.arccos_le_arccos hz_le, ?_⟩, harc_c2_pos, ?_, by linarith⟩
    · have h1 := Real.arccos_le_arccos hz_ge
      rwa [Real.arccos_neg] at h1
    · linarith
  · have hc1_nn : 0 ≤ nutationC1 c φ₀ θ₀ := not_lt.mp hc1_neg
    have hc1_le_c2 : nutationC1 c φ₀ θ₀ ≤ nutationC2 c φ₀ θ₀ :=
      (nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1
    have hrc1_le_rc2 : Real.sqrt (nutationC1 c φ₀ θ₀) ≤ Real.sqrt (nutationC2 c φ₀ θ₀) :=
      Real.sqrt_le_sqrt hc1_le_c2
    have hrc1_lt1 : Real.sqrt (nutationC1 c φ₀ θ₀) < 1 := hrc1_le_rc2.trans_lt hrc2_lt1
    have harc_c1_le_pi2 : Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀)) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have hc2_le_c1_arc :
        Real.arccos (Real.sqrt (nutationC2 c φ₀ θ₀)) ≤
          Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀)) :=
      Real.arccos_le_arccos hrc1_le_rc2
    have hsign_pres : ∀ s, (0 < Real.cos θ₀ → 0 < coinAngMomUnit c normL φ₀ θ₀ s 2) ∧
        (Real.cos θ₀ < 0 → coinAngMomUnit c normL φ₀ θ₀ s 2 < 0) := by
      let l₁ := coinAngMomUnit c 1 φ₀ θ₀
      obtain ⟨hl₁_sol, hl₁_d, hl₁_unit⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc)
        1 φ₀ θ₀
      have hl₁_sol' : IsBodyAngMomSolution c l₁ := by simpa [l₁, one_smul] using hl₁_sol
      have hl₁_cont : Continuous (fun r ↦ l₁ r 2) :=
        continuous_iff_continuousAt.mpr fun r ↦ (hl₁_d r).2.2.continuousAt
      have hne_zero : Real.cos θ₀ ≠ 0 → ∀ r, l₁ r 2 ≠ 0 := fun hcos r hr0 ↦ by
        have hE : rotEnergy c (l₁ r) = rotEnergy c (unitAngMomBody φ₀ θ₀) := by
          simpa [l₁, coinAngMomUnit_zero] using hl₁_sol'.rotEnergy_const r 0
        have hl0_zero : l₁ r 0 = 0 := by
          have h1 := (nutation_energy_identities hc (hl₁_unit r) hE).1
          change (c.Iy⁻¹ - c.Iz⁻¹) * (l₁ r 2 ^ 2 - nutationC1 c φ₀ θ₀) =
            (c.Ix⁻¹ - c.Iy⁻¹) * l₁ r 0 ^ 2 at h1
          rw [hr0, zero_pow two_ne_zero, zero_sub] at h1
          have hlhs : (c.Iy⁻¹ - c.Iz⁻¹) * -nutationC1 c φ₀ θ₀ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hc.inv_iy_sub_inv_iz_pos.le (neg_nonpos.mpr hc1_nn)
          have hrhs : 0 ≤ (c.Ix⁻¹ - c.Iy⁻¹) * l₁ r 0 ^ 2 :=
            mul_nonneg hc.inv_ix_sub_inv_iy_pos.le (sq_nonneg _)
          have hzero : (c.Ix⁻¹ - c.Iy⁻¹) * l₁ r 0 ^ 2 = 0 := le_antisymm (h1 ▸ hlhs) hrhs
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hc.inv_ix_sub_inv_iy_pos.ne')
        have hconst_sol : IsBodyAngMomSolution c (fun _ ↦ l₁ r) := fun t ↦
          ⟨by simpa [hr0] using hasDerivAt_const t (l₁ r 0),
            by simpa [hl0_zero, hr0] using hasDerivAt_const t (l₁ r 1),
            by simpa [hl0_zero] using hasDerivAt_const t (l₁ r 2)⟩
        have hl_const : ∀ u, l₁ u = l₁ r := fun u ↦
          eq_of_isBodyAngMomSolution_eq_at hc.isPhysical hl₁_sol' hconst_sol (t₀ := r) rfl u
        have h0eq : l₁ 0 2 = unitAngMomBody φ₀ θ₀ 2 := congrFun (coinAngMomUnit_zero c 1 φ₀ θ₀) 2
        rw [hl_const 0, hr0, unitAngMomBody_two] at h0eq
        exact hcos h0eq.symm
      intro s
      rw [coinAngMomUnit_eq_one_mul]
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · by_contra hle; push Not at hle
        have h0_pos : 0 < l₁ 0 2 := by simpa [l₁, coinAngMomUnit_zero] using hpos
        rcases le_total 0 (normL * s) with hge | hle0
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc' hge hl₁_cont.continuousOn ⟨hle, h0_pos.le⟩
          exact hne_zero hpos.ne' r hr0
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc hle0 hl₁_cont.continuousOn ⟨hle, h0_pos.le⟩
          exact hne_zero hpos.ne' r hr0
      · by_contra hge; push Not at hge
        have h0_neg : l₁ 0 2 < 0 := by simpa [l₁, coinAngMomUnit_zero] using hneg
        rcases le_total 0 (normL * s) with hge0 | hle0
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc hge0 hl₁_cont.continuousOn ⟨h0_neg.le, hge⟩
          exact hne_zero hneg.ne r hr0
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc' hle0 hl₁_cont.continuousOn ⟨h0_neg.le, hge⟩
          exact hne_zero hneg.ne r hr0
    rw [thetaMin_def, thetaMax_def]
    simp only [hc1_neg, ↓reduceIte, htheta_eq]
    split_ifs with hle_pi2
    · have hc0_nn : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₀.1], hle_pi2⟩
      have hz_nn : 0 ≤ z := by
        rcases hc0_nn.eq_or_lt with h0 | hpos
        · have hc1_0 : nutationC1 c φ₀ θ₀ = 0 := by
            have hle := (nutationC1_le_nutationC2 hc φ₀ θ₀).1
            rw [← h0, zero_pow two_ne_zero] at hle
            exact le_antisymm hle hc1_nn
          have hcφ : Real.cos φ₀ = 0 := by
            rw [nutationC1_def, ← h0, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hc1_0
            have hs0 : Real.sin θ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
            have hrat : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹) ≠ 0 :=
              div_ne_zero hc.inv_ix_sub_inv_iy_pos.ne' hc.inv_iy_sub_inv_iz_pos.ne'
            have hmul0 := (mul_eq_zero.mp hc1_0).resolve_right hs0
            exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hrat)
          have hl_eq : coinAngMomUnit c normL φ₀ θ₀ t = unitAngMomBody φ₀ θ₀ := by
            rw [coinAngMomUnit_eq_one_mul]
            let l₁ := coinAngMomUnit c 1 φ₀ θ₀
            obtain ⟨hl₁_sol, _, _⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 φ₀ θ₀
            have hl₁_sol' : IsBodyAngMomSolution c l₁ := by simpa [l₁, one_smul] using hl₁_sol
            have hconst_sol : IsBodyAngMomSolution c (fun _ ↦ unitAngMomBody φ₀ θ₀) := fun s ↦
              ⟨by simpa [← h0] using hasDerivAt_const s (unitAngMomBody φ₀ θ₀ 0),
                by simpa [← h0, hcφ] using hasDerivAt_const s (unitAngMomBody φ₀ θ₀ 1),
                by simpa [hcφ] using hasDerivAt_const s (unitAngMomBody φ₀ θ₀ 2)⟩
            exact eq_of_isBodyAngMomSolution_eq_at hc.isPhysical hl₁_sol' hconst_sol
              (t₀ := 0) (coinAngMomUnit_zero c 1 φ₀ θ₀) (normL * t)
          have hz0 : z = 0 := by
            change coinAngMomUnit c normL φ₀ θ₀ t 2 = 0
            rw [hl_eq, unitAngMomBody_two, ← h0]
          exact hz0.ge
        · exact (hsign_pres t).1 hpos |>.le
      have hrc1_le_z : Real.sqrt (nutationC1 c φ₀ θ₀) ≤ z := by
        rw [← Real.sqrt_sq hz_nn]; exact Real.sqrt_le_sqrt hlb_sq
      have hz_le_rc2 : z ≤ Real.sqrt (nutationC2 c φ₀ θ₀) := (abs_le.mp hz_abs_le).2
      refine ⟨⟨Real.arccos_le_arccos hz_le_rc2,
        Real.arccos_le_arccos hrc1_le_z⟩, harc_c2_pos, hc2_le_c1_arc, ?_⟩
      exact harc_c1_le_pi2.trans_lt (by linarith [Real.pi_pos])
    · have hgt_pi2 : Real.pi / 2 < θ₀ := not_le.mp hle_pi2
      have hcos_neg : Real.cos θ₀ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt_pi2 (hθ₀.2.trans (by linarith [Real.pi_pos]))
      have hz_neg : z < 0 := (hsign_pres t).2 hcos_neg
      have hz_le_neg_rc1 : z ≤ -Real.sqrt (nutationC1 c φ₀ θ₀) := by
        have hsqrt : Real.sqrt (nutationC1 c φ₀ θ₀) ≤ -z := by
          rw [← Real.sqrt_sq (neg_pos.mpr hz_neg).le, neg_sq]; exact Real.sqrt_le_sqrt hlb_sq
        linarith
      have hneg_rc2_le_z : -Real.sqrt (nutationC2 c φ₀ θ₀) ≤ z := (abs_le.mp hz_abs_le).1
      refine ⟨⟨?_, ?_⟩, ?_, by linarith, by linarith⟩
      · have h1 := Real.arccos_le_arccos hz_le_neg_rc1
        rwa [Real.arccos_neg] at h1
      · have h1 := Real.arccos_le_arccos hneg_rc2_le_z
        rwa [Real.arccos_neg] at h1
      · linarith [Real.arccos_pos.mpr hrc1_lt1]

/-- For a non-uniform coin, `nutationC1 c φ₀ θ₀ ≠ 0` and `0 < nutationC2 c φ₀ θ₀` imply that
the scaled trajectory `Ω t i = coinAngMomUnit c normL φ₀ θ₀ t i / c.vec i` is matched globally by
`Dynamics.eulerJacobiCurve` with $k^2 \neq 1$. -/
theorem coinAngMomUnit_eulerJacobiCurve {c : CoinInertia} (hc : c.IsNonUniform)
    (φ₀ θ₀ : ℝ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1_ne : nutationC1 c φ₀ θ₀ ≠ 0) (hc2_pos : 0 < nutationC2 c φ₀ θ₀) :
    let l₁ := coinAngMomUnit c 1 φ₀ θ₀
    let Ω : ℝ → Fin 3 → ℝ := fun t i ↦ l₁ t i / c.vec i
    let twoK := Dynamics.rotKineticEnergyTwo c.vec (Ω 0)
    ∃ sx sz u₀ : ℝ, sx ^ 2 = 1 ∧ sz ^ 2 = 1 ∧
      c.vec 0 * twoK < 1 ∧ 1 < c.vec 2 * twoK ∧
      Dynamics.ellipticModulus c.vec twoK 1 ^ 2 ≠ 1 ∧
      (0 < nutationC1 c φ₀ θ₀ ↔ Dynamics.ellipticModulus c.vec twoK 1 ^ 2 < 1) ∧
      (nutationC1 c φ₀ θ₀ < 0 ↔ 1 < Dynamics.ellipticModulus c.vec twoK 1 ^ 2) ∧
      ∀ t, Ω t = Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ t := by
  intro l₁ Ω twoK
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  obtain ⟨hsol1, _, hl1_unit⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 φ₀ θ₀
  have hsol' : IsBodyAngMomSolution c l₁ := by simpa [l₁, one_smul] using hsol1
  have hΩ_sol : Dynamics.IsPrincipalEulerSolution c.vec Ω :=
    (isBodyAngMomSolution_iff_isPrincipalEulerSolution hc.isPhysical l₁).mp hsol'
  have h0 : l₁ 0 = unitAngMomBody φ₀ θ₀ := coinAngMomUnit_zero c 1 φ₀ θ₀
  have hC : Dynamics.angularMomentumNormSq c.vec (Ω 0) = 1 := by
    have hdot := hl1_unit 0
    simp only [Dynamics.angularMomentumNormSq_apply, Ω, CoinInertia.vec_zero, CoinInertia.vec_one,
      CoinInertia.vec_two]
    simp only [dotProduct, Fin.sum_univ_three] at hdot
    field_simp [hx.ne', hy.ne', hz.ne']; linarith
  have htwoK_eq : twoK = 2 * rotEnergy c (unitAngMomBody φ₀ θ₀) := by
    simp only [twoK, Dynamics.rotKineticEnergyTwo_apply, Ω, h0, rotEnergy_apply,
      CoinInertia.vec_zero, CoinInertia.vec_one, CoinInertia.vec_two, div_eq_mul_inv]
    field_simp [hx.ne', hy.ne', hz.ne']
  obtain ⟨h1_c1, h1_c2⟩ := nutation_twoK_identities hc φ₀ θ₀
  rw [← htwoK_eq] at h1_c1 h1_c2
  have hlow : c.vec 0 * twoK < 1 := by
    rw [CoinInertia.vec_zero]; linarith [mul_pos (mul_pos hx hc.inv_ix_sub_inv_iz_pos) hc2_pos]
  have hhigh : 1 < c.vec 2 * twoK := by
    rw [CoinInertia.vec_two]
    have hbds := Dynamics.kineticEnergy_mul_le_normSq_angularMomentum (I := c.vec) (Ω := Ω 0)
      hx.le hc.2.1.le hc.2.2.le
    change c.Ix * twoK ≤ Dynamics.angularMomentumNormSq c.vec (Ω 0) ∧
      Dynamics.angularMomentumNormSq c.vec (Ω 0) ≤ c.Iz * twoK at hbds
    rw [hC] at hbds
    refine lt_of_le_of_ne hbds.2 fun heq ↦ ?_
    have hz' := Dynamics.eq_zero_of_normSq_angularMomentum_eq_mul_two (I := c.vec) (Ω := Ω 0)
      hx hc.2.1 hc.2.2 (by
        simpa only [twoK, Dynamics.angularMomentumNormSq_apply, Dynamics.rotKineticEnergyTwo_apply,
          CoinInertia.vec_two] using hC.trans heq)
    have h00 : l₁ 0 0 = 0 := (div_eq_zero_iff.mp hz'.1).resolve_right hx.ne'
    have h01 : l₁ 0 1 = 0 := (div_eq_zero_iff.mp hz'.2).resolve_right hy.ne'
    have hdot := hl1_unit 0
    simp only [dotProduct, Fin.sum_univ_three] at hdot
    have h02 : l₁ 0 2 = Real.cos θ₀ := by rw [h0, unitAngMomBody_two]
    change l₁ 0 0 * l₁ 0 0 + l₁ 0 1 * l₁ 0 1 + l₁ 0 2 * l₁ 0 2 = 1 at hdot
    rw [h00, h01, h02] at hdot
    have hsin0 : Real.sin θ₀ ^ 2 = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ₀]
    exact (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2).ne' (sq_eq_zero_iff.mp hsin0)
  have hne_mid : c.vec 1 * Ω 0 1 ^ 2 ≠ twoK := fun heq ↦ hc1_ne (by
    have h0z : Ω 0 0 = 0 ∧ Ω 0 2 = 0 :=
      Dynamics.eq_zero_of_kineticEnergy_eq_mid (I := c.vec) (Ω := Ω 0) hx hz
        (by simpa only [twoK, Dynamics.rotKineticEnergyTwo_apply] using heq.symm)
    have hl0 : l₁ 0 0 = 0 := (div_eq_zero_iff.mp h0z.1).resolve_right hx.ne'
    have hl2 : l₁ 0 2 = 0 := (div_eq_zero_iff.mp h0z.2).resolve_right hz.ne'
    have hl1 : l₁ 0 1 ^ 2 = 1 := by
      have hd := hl1_unit 0
      simp only [dotProduct, Fin.sum_univ_three] at hd
      change l₁ 0 0 * l₁ 0 0 + l₁ 0 1 * l₁ 0 1 + l₁ 0 2 * l₁ 0 2 = 1 at hd
      rw [hl0, hl2] at hd; linarith
    have htwoK1 : twoK = c.Iy⁻¹ := by
      have hz0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [htwoK_eq, rotEnergy_apply, ← h0, hl0, hl2, hz0]
      ring_nf; rw [hl1]; ring
    rw [htwoK1, mul_inv_cancel₀ hy.ne', sub_self] at h1_c1
    exact ((mul_eq_zero.mp h1_c1.symm).resolve_left
      (mul_ne_zero hy.ne' hc.inv_iy_sub_inv_iz_pos.ne')))
  obtain ⟨sx, sz, u₀, hsx, hsz, hcurve⟩ :=
    Dynamics.exists_eulerJacobiCurve_eq_of_isPrincipalEulerSolution hΩ_sol
      hx hc.2.1 hc.2.2 (by simpa only [twoK, hC] using hlow)
      (by simpa only [twoK, hC] using hhigh) hne_mid
  change ∀ t, Ω t = Dynamics.eulerJacobiCurve c.vec twoK
    (Dynamics.angularMomentumNormSq c.vec (Ω 0)) sx sz u₀ t at hcurve
  rw [hC] at hcurve
  have hk_sq : Dynamics.ellipticModulus c.vec twoK 1 ^ 2 =
      Dynamics.ellipticModulusSq c.vec twoK 1 :=
    Dynamics.ellipticModulus_sq hc.2.1 hc.2.2 hlow hhigh
  have hk_lt : 0 < nutationC1 c φ₀ θ₀ ↔ Dynamics.ellipticModulus c.vec twoK 1 ^ 2 < 1 := by
    rw [hk_sq, Dynamics.ellipticModulusSq_lt_one_iff hc.2.1 hc.2.2 hlow, CoinInertia.vec_one,
      show (c.Iy * twoK < 1) ↔ (0 < 1 - c.Iy * twoK) from sub_pos.symm, h1_c1,
      mul_pos_iff_of_pos_left (mul_pos hy hc.inv_iy_sub_inv_iz_pos)]
  have hk_gt : nutationC1 c φ₀ θ₀ < 0 ↔ 1 < Dynamics.ellipticModulus c.vec twoK 1 ^ 2 := by
    rw [hk_sq, Dynamics.one_lt_ellipticModulusSq_iff hc.2.1 hc.2.2 hlow, CoinInertia.vec_one]
    have hcpos : 0 < c.Iy * (c.Iy⁻¹ - c.Iz⁻¹) := mul_pos hy hc.inv_iy_sub_inv_iz_pos
    constructor <;> intro h <;> nlinarith [h1_c1]
  have hk_ne : Dynamics.ellipticModulus c.vec twoK 1 ^ 2 ≠ 1 := by
    rcases lt_or_gt_of_ne hc1_ne with hlt | hgt
    · exact (hk_gt.mp hlt).ne'
    · exact (hk_lt.mp hgt).ne
  exact ⟨sx, sz, u₀, hsx, hsz, hlow, hhigh, hk_ne, hk_lt, hk_gt, hcurve⟩

/-- **Sharp attainment of precession speed bounds**: when $0 < c_1$ for a non-uniform coin with
$0 < \|\bm{L}\|$ and $\theta_0 \in (0, \pi)$, the precession speed $\dot{\psi}_t$ attains both
$\|\bm{L}\| I_y^{-1}$ and $\|\bm{L}\| I_x^{-1}$ along the exact trajectory. -/
theorem deriv_coinPsi_attains_bounds {c : CoinInertia} (hc : c.IsNonUniform) {normL : ℝ}
    (hL : 0 < normL) (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : 0 < nutationC1 c φ₀ θ₀) (ψ₀ : ℝ) :
    (∃ t_y, deriv (coinPsi c normL φ₀ θ₀ ψ₀) t_y = normL * c.Iy⁻¹) ∧
      (∃ t_x, deriv (coinPsi c normL φ₀ θ₀ ψ₀) t_x = normL * c.Ix⁻¹) := by
  have hc2 : 0 < nutationC2 c φ₀ θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans
      (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1)
  obtain ⟨sx, sz, u₀, hsx, hsz, hlow, _, _, hk_lt, _, hcurve⟩ :=
    coinAngMomUnit_eulerJacobiCurve hc φ₀ θ₀ hθ₀ hc1.ne' hc2
  set l₁ := coinAngMomUnit c 1 φ₀ θ₀
  set twoK := Dynamics.rotKineticEnergyTwo c.vec (fun i ↦ l₁ 0 i / c.vec i)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  have hk2_lt : k ^ 2 < 1 := hk_lt.mp hc1
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  have hα_pos : 0 < α₀ := Dynamics.eulerRate_pos hx hc.2.1 hc.2.2 hlow
  have hsx_ne : sx ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsx; norm_num at hsx
  have hsz_ne : sz ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsz; norm_num at hsz
  have hl_jac : ∀ t i, coinAngMomUnit c normL φ₀ θ₀ t i =
      c.vec i * Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ (normL * t) i := fun t i ↦ by
    rw [coinAngMomUnit_eq_one_mul]
    have h := congrFun (hcurve (normL * t)) i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      CoinInertia.vec_zero, CoinInertia.vec_one, CoinInertia.vec_two] at h ⊢
    · change l₁ (normL * t) 0 = _; rw [(div_eq_iff hx.ne').mp h, mul_comm]
    · change l₁ (normL * t) 1 = _; rw [(div_eq_iff hy.ne').mp h, mul_comm]
    · change l₁ (normL * t) 2 = _; rw [(div_eq_iff hz.ne').mp h, mul_comm]
  obtain ⟨hsol, hθ_mem, hrecon⟩ :=
    isEulerAngleSolution_coinAngles (Or.inr hc) normL φ₀ hθ₀ ψ₀
  have hderiv_ψ : ∀ t, deriv (coinPsi c normL φ₀ θ₀ ψ₀) t =
      normL * (Real.cos (coinPhi c normL φ₀ θ₀ t) ^ 2 / c.Ix +
        Real.sin (coinPhi c normL φ₀ θ₀ t) ^ 2 / c.Iy) := fun t ↦ (hsol.1 t).deriv
  have hden : ∀ t, Real.sin (coinTheta c normL φ₀ θ₀ t) ≠ 0 := fun t ↦
    (Real.sin_pos_of_pos_of_lt_pi (hθ_mem t).1 (hθ_mem t).2).ne'
  refine ⟨⟨(TauCeti.Real.legendreK k - u₀) / (sx * sz * α₀ * normL), ?_⟩,
    ⟨(-u₀) / (sx * sz * α₀ * normL), ?_⟩⟩
  · set ty := (TauCeti.Real.legendreK k - u₀) / (sx * sz * α₀ * normL)
    have harg : sx * sz * α₀ * (normL * ty) + u₀ = TauCeti.Real.legendreK k := by
      have hne : sx * sz * α₀ * normL ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hsx_ne hsz_ne)
        hα_pos.ne') hL.ne'
      dsimp only [ty]; field_simp [hne]; ring
    have hl0 : coinAngMomUnit c normL φ₀ θ₀ ty 0 = 0 := by
      rw [hl_jac ty 0, Dynamics.eulerJacobiCurve_apply_zero, harg,
        TauCeti.Real.jacobiCnExt_of_sq_lt_one hk2_lt, TauCeti.Real.jacobiCn_legendreK hk2_lt,
        mul_zero, mul_zero]
    have hcos0 : Real.cos (coinPhi c normL φ₀ θ₀ ty) = 0 := by
      have h0e := congrFun (hrecon ty) 0
      rw [unitAngMomBody_zero, hl0] at h0e
      exact (mul_eq_zero.mp h0e).resolve_right (hden ty)
    have hsin2 : Real.sin (coinPhi c normL φ₀ θ₀ ty) ^ 2 = 1 := by
      have hsc := Real.cos_sq_add_sin_sq (coinPhi c normL φ₀ θ₀ ty)
      rw [hcos0, zero_pow two_ne_zero, zero_add] at hsc; exact hsc
    rw [hderiv_ψ ty, hcos0, zero_pow two_ne_zero, zero_div, zero_add, hsin2, one_div]
  · set tx := (-u₀) / (sx * sz * α₀ * normL)
    have harg : sx * sz * α₀ * (normL * tx) + u₀ = 0 := by
      have hne : sx * sz * α₀ * normL ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hsx_ne hsz_ne)
        hα_pos.ne') hL.ne'
      dsimp only [tx]; field_simp [hne]; ring
    have hl1' : coinAngMomUnit c normL φ₀ θ₀ tx 1 = 0 := by
      rw [hl_jac tx 1, Dynamics.eulerJacobiCurve_apply_one, harg,
        TauCeti.Real.jacobiSnExt_zero, mul_zero, mul_zero]
    have hsin0 : Real.sin (coinPhi c normL φ₀ θ₀ tx) = 0 := by
      have h1e := congrFun (hrecon tx) 1
      rw [unitAngMomBody_one, hl1'] at h1e
      exact (mul_eq_zero.mp h1e).resolve_right (hden tx)
    have hcos2 : Real.cos (coinPhi c normL φ₀ θ₀ tx) ^ 2 = 1 := by
      have hsc := Real.cos_sq_add_sin_sq (coinPhi c normL φ₀ θ₀ tx)
      rw [hsin0, zero_pow two_ne_zero, add_zero] at hsc; exact hsc
    rw [hderiv_ψ tx, hsin0, zero_pow two_ne_zero, zero_div, add_zero, hcos2, one_div]

/-- **Sharp attainment of nutation extrema $\theta_m, \theta_M$**: for any non-uniform coin with
$0 < \|\bm{L}\|$, $\theta_0 \in (0, \pi)$, and $c_1 \neq 0$ (both non-separatrix regimes),
`coinTheta` attains both `thetaMin c φ₀ θ₀` and `thetaMax c φ₀ θ₀`. -/
theorem coinTheta_attains_extrema {c : CoinInertia} (hc : c.IsNonUniform) {normL : ℝ}
    (hL : 0 < normL) (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1_ne : nutationC1 c φ₀ θ₀ ≠ 0) :
    (∃ t_m, coinTheta c normL φ₀ θ₀ t_m = thetaMin c φ₀ θ₀) ∧
      (∃ t_M, coinTheta c normL φ₀ θ₀ t_M = thetaMax c φ₀ θ₀) := by
  by_cases hc2_0 : nutationC2 c φ₀ θ₀ = 0
  · have hc_cos : Real.cos θ₀ ^ 2 = 0 := by
      have hle := (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1
      rw [hc2_0] at hle; exact le_antisymm hle (sq_nonneg _)
    have hc1_neg : nutationC1 c φ₀ θ₀ < 0 := by
      have hle := (nutationC1_le_nutationC2 hc φ₀ θ₀).1
      rw [hc_cos] at hle; exact lt_of_le_of_ne hle hc1_ne
    refine ⟨⟨0, by simp [coinTheta_def, coinAngMomUnit_zero, unitAngMomBody_two, thetaMin_def,
        hc1_neg, hc2_0, sq_eq_zero_iff.mp hc_cos]⟩,
      ⟨0, by simp [coinTheta_def, coinAngMomUnit_zero, unitAngMomBody_two, thetaMax_def,
        hc1_neg, hc2_0, sq_eq_zero_iff.mp hc_cos]; ring⟩⟩
  · have hc2_pos : 0 < nutationC2 c φ₀ θ₀ :=
      lt_of_le_of_ne (nutationC1_le_nutationC2 hc φ₀ θ₀).2.2.1 (Ne.symm hc2_0)
    obtain ⟨sx, sz, u₀, hsx, hsz, hlow, hhigh, _, hk_lt, hk_gt, hcurve⟩ :=
      coinAngMomUnit_eulerJacobiCurve hc φ₀ θ₀ hθ₀ hc1_ne hc2_pos
    set l₁ := coinAngMomUnit c 1 φ₀ θ₀
    set twoK := Dynamics.rotKineticEnergyTwo c.vec (fun i ↦ l₁ 0 i / c.vec i)
    set k := Dynamics.ellipticModulus c.vec twoK 1
    set α₀ := Dynamics.eulerRate c.vec twoK 1
    obtain ⟨hx, hy, hz⟩ := hc.isPhysical
    have hα_pos : 0 < α₀ := Dynamics.eulerRate_pos hx hc.2.1 hc.2.2 hlow
    have hsx_ne : sx ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsx; norm_num at hsx
    have hsz_ne : sz ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsz; norm_num at hsz
    have hden_ne : sx * sz * α₀ * normL ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hsx_ne hsz_ne) hα_pos.ne') hL.ne'
    have hl2_jac : ∀ t, coinAngMomUnit c normL φ₀ θ₀ t 2 =
        c.Iz * (sz * Dynamics.eulerAmp₂ c.vec twoK 1 *
          TauCeti.Real.jacobiDnExt k (sx * sz * α₀ * (normL * t) + u₀)) := fun t ↦ by
      rw [coinAngMomUnit_eq_one_mul]
      have h := congrFun (hcurve (normL * t)) 2
      simp only [Dynamics.eulerJacobiCurve_apply_two, CoinInertia.vec_two] at h
      change l₁ (normL * t) 2 = _
      rw [(div_eq_iff hz.ne').mp h, mul_comm]
    have htwoK_eq : twoK = 2 * rotEnergy c (unitAngMomBody φ₀ θ₀) := by
      have h0 : l₁ 0 = unitAngMomBody φ₀ θ₀ := coinAngMomUnit_zero c 1 φ₀ θ₀
      simp only [twoK, Dynamics.rotKineticEnergyTwo_apply, CoinInertia.vec_zero,
        CoinInertia.vec_one, CoinInertia.vec_two, rotEnergy_apply, div_eq_mul_inv]
      rw [h0]
      field_simp [hx.ne', hy.ne', hz.ne']
    obtain ⟨h1_c1, h1_c2⟩ := nutation_twoK_identities hc φ₀ θ₀
    rw [← htwoK_eq] at h1_c1 h1_c2
    have hA2_eq : c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 = Real.sqrt (nutationC2 c φ₀ θ₀) := by
      have hA2_pos := Dynamics.eulerAmp₂_pos (I := c.vec) hx hc.2.1 hc.2.2 hlow
      rw [← Real.sqrt_sq (mul_pos hz hA2_pos).le]
      congr 1
      rw [mul_pow, Dynamics.eulerAmp₂_apply, CoinInertia.vec_zero, CoinInertia.vec_two,
        Real.sq_sqrt (div_nonneg (sub_pos.mpr (by simpa [CoinInertia.vec_zero] using hlow)).le
          (mul_nonneg hz.le (sub_pos.mpr (hc.2.1.trans hc.2.2)).le)), h1_c2]
      field_simp [hx.ne', hz.ne', (sub_pos.mpr (hc.2.1.trans hc.2.2)).ne']
    rcases lt_or_gt_of_ne hc1_ne with hc1_neg | hc1_pos
    · have hk_gt1 : 1 < k ^ 2 := hk_gt.mp hc1_neg
      have hkinv_lt : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk_gt1
      have hk_ne0 : k ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hk_gt1; norm_num at hk_gt1
      have hid_dn : ∀ u, TauCeti.Real.jacobiDnExt k u =
          TauCeti.Real.jacobiCn k⁻¹ (k * u) :=
        TauCeti.Real.jacobiDnExt_of_one_lt_sq hk_gt1
      let t_pos := ((if sz = 1 then 0 else 2 * TauCeti.Real.legendreK k⁻¹) / k - u₀) /
        (sx * sz * α₀ * normL)
      let t_neg := ((if sz = 1 then 2 * TauCeti.Real.legendreK k⁻¹ else 0) / k - u₀) /
        (sx * sz * α₀ * normL)
      have hsz_val : sz = 1 ∨ sz = -1 := sq_eq_one_iff.mp hsz
      have hanti : TauCeti.Real.jacobiCn k⁻¹ (2 * TauCeti.Real.legendreK k⁻¹) = -1 := by
        have h := TauCeti.Real.jacobiCn_antiperiodic hkinv_lt 0
        rwa [zero_add, TauCeti.Real.jacobiCn_zero] at h
      have hval_pos : coinAngMomUnit c normL φ₀ θ₀ t_pos 2 = Real.sqrt (nutationC2 c φ₀ θ₀) := by
        have harg : sx * sz * α₀ * (normL * t_pos) + u₀ =
            (if sz = 1 then 0 else 2 * TauCeti.Real.legendreK k⁻¹) / k := by
          dsimp only [t_pos]; field_simp [hden_ne]; ring
        rw [hl2_jac t_pos, harg, hid_dn, mul_div_cancel₀ _ hk_ne0]
        rcases hsz_val with rfl | rfl
        · simp only [↓reduceIte, TauCeti.Real.jacobiCn_zero, mul_one, one_mul, hA2_eq]
        · have hm : ((-1 : ℝ) = 1) = False := by norm_num
          simp only [hm, ↓reduceIte, hanti]
          calc c.Iz * (-1 * Dynamics.eulerAmp₂ c.vec twoK 1 * -1)
              = c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 := by ring
            _ = Real.sqrt (nutationC2 c φ₀ θ₀) := hA2_eq
      have hval_neg : coinAngMomUnit c normL φ₀ θ₀ t_neg 2 = -Real.sqrt (nutationC2 c φ₀ θ₀) := by
        have harg : sx * sz * α₀ * (normL * t_neg) + u₀ =
            (if sz = 1 then 2 * TauCeti.Real.legendreK k⁻¹ else 0) / k := by
          dsimp only [t_neg]; field_simp [hden_ne]; ring
        rw [hl2_jac t_neg, harg, hid_dn, mul_div_cancel₀ _ hk_ne0]
        rcases hsz_val with rfl | rfl
        · simp only [↓reduceIte, hanti]
          calc c.Iz * (1 * Dynamics.eulerAmp₂ c.vec twoK 1 * -1)
              = -(c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1) := by ring
            _ = -Real.sqrt (nutationC2 c φ₀ θ₀) := by rw [hA2_eq]
        · have hm : ((-1 : ℝ) = 1) = False := by norm_num
          simp only [hm, ↓reduceIte, TauCeti.Real.jacobiCn_zero]
          calc c.Iz * (-1 * Dynamics.eulerAmp₂ c.vec twoK 1 * 1)
              = -(c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1) := by ring
            _ = -Real.sqrt (nutationC2 c φ₀ θ₀) := by rw [hA2_eq]
      refine ⟨⟨t_pos, ?_⟩, ⟨t_neg, ?_⟩⟩
      · rw [coinTheta_def, hval_pos, thetaMin_def]; simp [hc1_neg]
      · rw [coinTheta_def, hval_neg, Real.arccos_neg, thetaMax_def]; simp [hc1_neg]
    · have hk2_lt1 : k ^ 2 < 1 := hk_lt.mp hc1_pos
      have hsz_val : sz = 1 ∨ sz = -1 := sq_eq_one_iff.mp hsz
      have hdn_k : c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 * Real.sqrt (1 - k ^ 2) =
          Real.sqrt (nutationC1 c φ₀ θ₀) := by
        have h1mk : 1 - k ^ 2 =
            ((c.Iz - c.Ix) * (1 - c.Iy * twoK)) / ((c.Iz - c.Iy) * (1 - c.Ix * twoK)) := by
          have h1 := Dynamics.one_sub_ellipticModulusSq (I := c.vec) (twoK := twoK) (normSqC := 1)
            hc.2.2 hlow
          rw [Dynamics.ellipticModulus_sq hc.2.1 hc.2.2 hlow hhigh]
          simpa [CoinInertia.vec_zero, CoinInertia.vec_one, CoinInertia.vec_two] using h1
        rw [hA2_eq, ← Real.sqrt_mul hc2_pos.le, h1mk, h1_c1, h1_c2]
        congr 1
        have hid_alg : (c.Iz - c.Ix) * (c.Iy * (c.Iy⁻¹ - c.Iz⁻¹)) =
            (c.Iz - c.Iy) * (c.Ix * (c.Ix⁻¹ - c.Iz⁻¹)) := by
          field_simp [hx.ne', hy.ne', hz.ne']
        have hden_a : (c.Iz - c.Iy) * (c.Ix * (c.Ix⁻¹ - c.Iz⁻¹)) ≠ 0 :=
          mul_ne_zero (sub_pos.mpr hc.2.2).ne' (mul_ne_zero hx.ne' hc.inv_ix_sub_inv_iz_pos.ne')
        have hnum : (c.Iz - c.Ix) * (c.Iy * (c.Iy⁻¹ - c.Iz⁻¹) * nutationC1 c φ₀ θ₀) =
            ((c.Iz - c.Iy) * (c.Ix * (c.Ix⁻¹ - c.Iz⁻¹))) * nutationC1 c φ₀ θ₀ := by
          rw [← mul_assoc, hid_alg]
        have hden : (c.Iz - c.Iy) * (c.Ix * (c.Ix⁻¹ - c.Iz⁻¹) * nutationC2 c φ₀ θ₀) =
            ((c.Iz - c.Iy) * (c.Ix * (c.Ix⁻¹ - c.Iz⁻¹))) * nutationC2 c φ₀ θ₀ := by ring
        rw [hnum, hden, mul_div_mul_left _ _ hden_a, mul_div_cancel₀ _ hc2_pos.ne']
      have h0_val : coinAngMomUnit c normL φ₀ θ₀ ((-u₀) / (sx * sz * α₀ * normL)) 2 =
          sz * Real.sqrt (nutationC2 c φ₀ θ₀) := by
        rw [hl2_jac, show sx * sz * α₀ * (normL * ((-u₀) / (sx * sz * α₀ * normL))) + u₀ = 0 by
          field_simp [hden_ne]; ring, TauCeti.Real.jacobiDnExt_zero, mul_one,
          show c.Iz * (sz * Dynamics.eulerAmp₂ c.vec twoK 1) =
            sz * (c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1) by ring, hA2_eq]
      have hK_val : coinAngMomUnit c normL φ₀ θ₀
          ((TauCeti.Real.legendreK k - u₀) / (sx * sz * α₀ * normL)) 2 =
          sz * Real.sqrt (nutationC1 c φ₀ θ₀) := by
        rw [hl2_jac, show sx * sz * α₀ * (normL * ((TauCeti.Real.legendreK k - u₀) /
          (sx * sz * α₀ * normL))) + u₀ = TauCeti.Real.legendreK k by field_simp [hden_ne]; ring,
          TauCeti.Real.jacobiDnExt_of_sq_lt_one hk2_lt1, TauCeti.Real.jacobiDn_legendreK hk2_lt1]
        calc c.Iz * (sz * Dynamics.eulerAmp₂ c.vec twoK 1 * Real.sqrt (1 - k ^ 2))
            = sz * (c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 * Real.sqrt (1 - k ^ 2)) := by ring
          _ = sz * Real.sqrt (nutationC1 c φ₀ θ₀) := by rw [hdn_k]
      have hsz_sign : (θ₀ ≤ Real.pi / 2 → sz = 1) ∧ (¬ θ₀ ≤ Real.pi / 2 → sz = -1) := by
        have h0_eq : coinAngMomUnit c normL φ₀ θ₀ 0 2 = Real.cos θ₀ := by
          rw [coinAngMomUnit_zero, unitAngMomBody_two]
        have h0_j : coinAngMomUnit c normL φ₀ θ₀ 0 2 =
            sz * (c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 * TauCeti.Real.jacobiDnExt k u₀) := by
          rw [hl2_jac 0, mul_zero, mul_zero, zero_add]; ring
        have hpos_f : 0 < c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 *
            TauCeti.Real.jacobiDnExt k u₀ :=
          mul_pos (mul_pos hz (Dynamics.eulerAmp₂_pos hx hc.2.1 hc.2.2 hlow))
            (TauCeti.Real.jacobiDnExt_pos_of_sq_le_one hk2_lt1.le u₀)
        constructor <;> intro hle
        · have hcos_nn : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₀.1], hle⟩
          rcases hsz_val with rfl | rfl
          · rfl
          · exfalso; linarith [h0_eq, h0_j, hpos_f, hcos_nn]
        · have hcos_neg : Real.cos θ₀ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.mp hle)
            (hθ₀.2.trans (by linarith [Real.pi_pos]))
          rcases hsz_val with rfl | rfl
          · exfalso; linarith [h0_eq, h0_j, hpos_f, hcos_neg]
          · rfl
      by_cases hle : θ₀ ≤ Real.pi / 2
      · have hsz1 := hsz_sign.1 hle
        refine ⟨⟨(-u₀) / (sx * sz * α₀ * normL), ?_⟩,
          ⟨(TauCeti.Real.legendreK k - u₀) / (sx * sz * α₀ * normL), ?_⟩⟩
        · rw [coinTheta_def, h0_val, hsz1, one_mul, thetaMin_def]
          simp [hc1_pos.not_gt, hle]
        · rw [coinTheta_def, hK_val, hsz1, one_mul, thetaMax_def]
          simp [hc1_pos.not_gt, hle]
      · have hszm := hsz_sign.2 hle
        refine ⟨⟨(TauCeti.Real.legendreK k - u₀) / (sx * sz * α₀ * normL), ?_⟩,
          ⟨(-u₀) / (sx * sz * α₀ * normL), ?_⟩⟩
        · rw [coinTheta_def, hK_val, hszm, neg_one_mul, Real.arccos_neg, thetaMin_def]
          simp [hc1_pos.not_gt, hle]
        · rw [coinTheta_def, h0_val, hszm, neg_one_mul, Real.arccos_neg, thetaMax_def]
          simp [hc1_pos.not_gt, hle]

/-- **Counterexample to literal Remark `\label{remark::nutation}` line 325**:
on `americanHalfDollar` with $\varphi_0 = 0$ and $\theta_0 = \arccos(1/4) \in (0, \pi/2)$,
$c_1 < 0$ yet $c_2 \ge 0$ and $\theta_0 \in [0, \pi/2]$ both hold, and `coinTheta` attains
$\pi - \arccos(\sqrt{c_2}) > \frac{\pi}{2}$, strictly exceeding the literal line-325 formula
$\arccos(\sqrt{c_1})$. -/
theorem literal_remark_nutation_false :
    let c := americanHalfDollar
    let φ₀ := (0 : ℝ)
    let θ₀ := Real.arccos (1 / 4 : ℝ)
    c.IsNonUniform ∧
      θ₀ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      nutationC1 c φ₀ θ₀ < 0 ∧
      0 ≤ nutationC2 c φ₀ θ₀ ∧
      Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀)) = Real.pi / 2 ∧
      ∃ t, Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀)) < coinTheta c 1 φ₀ θ₀ t := by
  intro c φ₀ θ₀
  have hc : c.IsNonUniform := isNonUniform_americanHalfDollar
  have hθ₀_mem : θ₀ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr (by norm_num),
      (Real.arccos_lt_pi_div_two).mpr (by norm_num)⟩
  have hθ₀_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀_mem.1, hθ₀_mem.2.trans (by linarith [Real.pi_pos])⟩
  have hcos : Real.cos θ₀ = 1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin2 : Real.sin θ₀ ^ 2 = 15 / 16 := by
    have h := Real.cos_sq_add_sin_sq θ₀; rw [hcos] at h; linarith
  have hc1_neg : nutationC1 c φ₀ θ₀ < 0 := by
    rw [nutationC1_def, hcos, hsin2]
    simp only [φ₀, Real.cos_zero, one_pow, mul_one, c, americanHalfDollar_ix, americanHalfDollar_iy,
      americanHalfDollar_iz]
    norm_num
  have hc2_nn : 0 ≤ nutationC2 c φ₀ θ₀ := (nutationC1_le_nutationC2 hc φ₀ θ₀).2.2.1
  have harc_c1 : Real.arccos (Real.sqrt (nutationC1 c φ₀ θ₀)) = Real.pi / 2 := by
    rw [Real.sqrt_eq_zero_of_nonpos hc1_neg.le, Real.arccos_zero]
  obtain ⟨_, ⟨t_M, ht_M⟩⟩ := coinTheta_attains_extrema hc one_pos φ₀ hθ₀_pi hc1_neg.ne
  have hc2_eq : nutationC2 c φ₀ θ₀ = 1 / 16 := by
    rw [nutationC2_def, hcos, hsin2]
    simp [φ₀]
    norm_num
  have hM_gt : Real.pi / 2 < thetaMax c φ₀ θ₀ := by
    rw [thetaMax_def]; simp [hc1_neg, hc2_eq]
    have hlt : Real.arccos ((Real.sqrt 16)⁻¹) < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    linarith
  exact ⟨hc, hθ₀_mem, hc1_neg, hc2_nn, harc_c1, t_M, by rw [ht_M, harc_c1]; exact hM_gt⟩

/-! ### 4. Fair Region Geometry (Section 3.2 Eq. (17) and Section 5) -/

/-- Fair region $S_F$ of initial parameters $(\varphi_0, \theta_0)$ with $\theta_0 \in (0, \pi)$ for
a non-uniform coin (`\label{SF}`, Eq. (17)):
$\cot^2\theta_0 < \frac{I_x^{-1} - I_y^{-1}}{I_y^{-1} - I_z^{-1}} \cos^2\varphi_0$. -/
def fairRegion (c : CoinInertia) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ioo 0 Real.pi ∧
    Real.cot p.2 ^ 2 < ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹)) * Real.cos p.1 ^ 2}

theorem fairRegion_def (c : CoinInertia) :
    fairRegion c =
      {p | p.2 ∈ Set.Ioo 0 Real.pi ∧
        Real.cot p.2 ^ 2 < ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹)) * Real.cos p.1 ^ 2} := rfl

/-- For $\theta_0 \in (0, \pi)$, $(\varphi_0, \theta_0) \in S_F$ iff $c_1(\varphi_0, \theta_0) < 0$
(equivalently, $\theta_m + \theta_M = \pi$ when $c.IsNonUniform$). -/
theorem mem_fairRegion_iff_nutationC1_neg (c : CoinInertia) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    (φ₀, θ₀) ∈ fairRegion c ↔ nutationC1 c φ₀ θ₀ < 0 := by
  have hsin2_pos : 0 < Real.sin θ₀ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)
  rw [fairRegion_def, Set.mem_ofPred_eq, nutationC1_def, sub_neg, Real.cot_eq_cos_div_sin, div_pow,
    and_iff_right hθ₀, div_lt_iff₀ hsin2_pos]

/-- Inside `fairRegion c`, $\theta_m$ and $\theta_M$ are supplementary:
$\theta_m + \theta_M = \pi$. -/
theorem thetaMin_add_thetaMax_of_mem_fairRegion {c : CoinInertia} (p : ℝ × ℝ)
    (hp : p ∈ fairRegion c) : thetaMin c p.1 p.2 + thetaMax c p.1 p.2 = Real.pi := by
  have hc1 := (mem_fairRegion_iff_nutationC1_neg c p.1 hp.1).mp hp
  rw [thetaMin_def, thetaMax_def]; simp [hc1]

/-- For every non-uniform coin, the fair region $S_F$ restricted to $[0, 2\pi) \times (0, \pi)$ is
an open nonempty set of strictly positive 2D Lebesgue measure (Section 5 line 582). -/
theorem fairRegion_volume_pos {c : CoinInertia} (hc : c.IsNonUniform) :
    0 < (volume : Measure (ℝ × ℝ))
      (fairRegion c ∩ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi)) := by
  let U : Set (ℝ × ℝ) := fairRegion c ∩ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi)
  have hsub : U = (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi) ∩
      {p : ℝ × ℝ | Real.cos p.2 ^ 2 <
        ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹)) * Real.cos p.1 ^ 2 * Real.sin p.2 ^ 2} := by
    ext p
    simp only [U, Set.mem_inter_iff, fairRegion_def, Set.mem_ofPred_eq, Set.mem_prod]
    constructor
    · rintro ⟨⟨hp2, hcot⟩, hp12⟩
      have hs2 : 0 < Real.sin p.2 ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hp2.1 hp2.2)
      rw [Real.cot_eq_cos_div_sin, div_pow, div_lt_iff₀ hs2] at hcot
      exact ⟨hp12, hcot⟩
    · rintro ⟨hp12, hlt⟩
      have hs2 : 0 < Real.sin p.2 ^ 2 :=
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hp12.2.1 hp12.2.2)
      refine ⟨⟨hp12.2, ?_⟩, hp12⟩
      rw [Real.cot_eq_cos_div_sin, div_pow, div_lt_iff₀ hs2]
      exact hlt
  have hopen : IsOpen U := by
    rw [hsub]
    refine (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt
      ((Real.continuous_cos.comp continuous_snd).pow 2)
      ((continuous_const.mul ((Real.continuous_cos.comp continuous_fst).pow 2)).mul
        ((Real.continuous_sin.comp continuous_snd).pow 2)))
  refine hopen.measure_pos (volume : Measure (ℝ × ℝ)) ⟨(Real.pi, Real.pi / 2), ?_⟩
  have hpi := Real.pi_pos
  have hcot_pi2 : Real.cot (Real.pi / 2) = 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ⟨hpi, by linarith⟩, by linarith, by linarith⟩
  rw [hcot_pi2, zero_pow two_ne_zero, Real.cos_pi]
  simp only [neg_sq, one_pow, mul_one]
  exact div_pos hc.inv_ix_sub_inv_iy_pos hc.inv_iy_sub_inv_iz_pos

/-- For a uniform coin ($I_x = I_y$), `fairRegion c` is empty, while the uniform fair line
$\{(\varphi_0, \frac{\pi}{2})\}$ has 2D Lebesgue measure zero (Section 5 line 582). -/
theorem uniform_fairLine_volume_zero {c : CoinInertia} (hc : c.IsUniform) :
    fairRegion c = ∅ ∧
      (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = Real.pi / 2} = 0 := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_, ?_⟩
  · have h := hp.2
    simp only [hc.2.1, sub_self, zero_div, zero_mul] at h
    exact (sq_nonneg _).not_gt h
  · have hset : ({p : ℝ × ℝ | p.2 = Real.pi / 2} : Set (ℝ × ℝ)) = Set.univ ×ˢ {Real.pi / 2} := by
      ext p; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

end Papers.arxiv_2310_02662
