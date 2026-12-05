module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04839.Defs
public import Papers.arxiv_2309_04839.JointSpaceBLF
public import Papers.arxiv_2309_04839.JointSpaceCBF
public import Papers.arxiv_2309_04839.TaskSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section V Two-Link Planar Manipulator Dynamics and Non-Vacuity Witnesses

Concrete two-link planar manipulator (`m₁ = m₂ = 1`, `l = 1`), standing bounds, disturbance and
noise witnesses, and joint-space / task-space non-vacuity certificates (`arXiv:2309.04839v1`,
Section V, `main.tex` lines 673–751):

1. `twoLinkDynamics g`: `IsUniformlyPosDefInertia` with `(7/108, 5)` and `IsBoundedCoriolisGravity`
   with `(1, 3 * g)` for `0 < g`.
2. `twoLinkDisturbance`, `twoLinkVelocityNoise`: `D₀ = 10`, `D₁ = 1/5`, `D₂ = 2/5` (noting why
   `(0.2 sin(2t), 0.2 sin(2t))` in `main.tex:702` has Euclidean `2`-norm `0.2√2 > 0.2`).
3. Section V-A (`twoLinkJointBarrier1`–`4`): `C²` barriers, unit gradients, `Λ/L² = 1/3 < 1`
   (noting `main.tex:702` prints `k₁ = 0.1 < 1/3`), and joint satisfiability at `q₀ = (1, 1)`,
   `μ₀ = 0`.
4. Section V-B (`twoLinkForwardKinematics`, `twoLinkJacobianMatrix`, `twoLinkTaskCase1`–`3`):
   `C²`, `det J(q) = sin(q₁)`, right inverse away from `sin(q₁) = 0`, `Λ/L² = 12 < 13` (noting
   `main.tex:736` prints `k₁ = 3 < 12`), and joint satisfiability at `q₀ = (0, π/2)`, `p₀ = (1, 1)`,
   `η₀ = 0`.

## Axioms

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Matrix Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2309_04839

/-! ### 1. Two-Link Planar Manipulator Dynamics and Structural Bounds -/

/-- Inertia matrix `M(q)` of the two-link planar manipulator (`m₁ = m₂ = 1`, `l = 1`). -/
noncomputable def twoLinkInertia (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 5 / 3 + Real.cos (q 1) | 0, 1 => 1 / 3 + (1 / 2) * Real.cos (q 1)
    | 1, 0 => 1 / 3 + (1 / 2) * Real.cos (q 1) | 1, 1 => 1 / 3

@[simp, grind =] theorem twoLinkInertia_apply (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    twoLinkInertia q i j = match i, j with
      | 0, 0 => 5 / 3 + Real.cos (q 1) | 0, 1 => 1 / 3 + (1 / 2) * Real.cos (q 1)
      | 1, 0 => 1 / 3 + (1 / 2) * Real.cos (q 1) | 1, 1 => 1 / 3 := by rfl

/-- Coriolis/centripetal matrix `C(q, ω)` of the two-link manipulator (`m₁ = m₂ = 1`, `l = 1`). -/
noncomputable def twoLinkCoriolis (q ω : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => -(1 / 2 : ℝ) * ω 1 * Real.sin (q 1)
    | 0, 1 => -(1 / 2 : ℝ) * (ω 0 + ω 1) * Real.sin (q 1)
    | 1, 0 => (1 / 2 : ℝ) * ω 0 * Real.sin (q 1) | 1, 1 => 0

@[simp, grind =] theorem twoLinkCoriolis_apply (q ω : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    twoLinkCoriolis q ω i j = match i, j with
      | 0, 0 => -(1 / 2 : ℝ) * ω 1 * Real.sin (q 1)
      | 0, 1 => -(1 / 2 : ℝ) * (ω 0 + ω 1) * Real.sin (q 1)
      | 1, 0 => (1 / 2 : ℝ) * ω 0 * Real.sin (q 1) | 1, 1 => 0 := by rfl

/-- Gravitational torque vector `G(q)` (`m₁ = m₂ = 1`, `l = 1`, gravity `g`). -/
noncomputable def twoLinkGravity (g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(3 / 2 : ℝ) * g * Real.cos (q 0) + (1 / 2 : ℝ) * g * Real.cos (q 0 + q 1),
    (1 / 2 : ℝ) * g * Real.cos (q 0 + q 1)]

@[simp, grind =] theorem twoLinkGravity_apply_zero (g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkGravity g q 0 =
      (3 / 2 : ℝ) * g * Real.cos (q 0) + (1 / 2 : ℝ) * g * Real.cos (q 0 + q 1) := by rfl

@[simp, grind =] theorem twoLinkGravity_apply_one (g : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkGravity g q 1 = (1 / 2 : ℝ) * g * Real.cos (q 0 + q 1) := by rfl

/-- Concrete `EulerLagrangeDynamics 2` model of the Section V two-link planar manipulator. -/
noncomputable def twoLinkDynamics (g : ℝ) : EulerLagrangeDynamics 2 where
  inertia := twoLinkInertia
  coriolis := twoLinkCoriolis
  gravity := twoLinkGravity g

@[simp, grind =] theorem twoLinkDynamics_inertia (g : ℝ) :
    (twoLinkDynamics g).inertia = twoLinkInertia := by rfl
@[simp, grind =] theorem twoLinkDynamics_coriolis (g : ℝ) :
    (twoLinkDynamics g).coriolis = twoLinkCoriolis := by rfl
@[simp, grind =] theorem twoLinkDynamics_gravity (g : ℝ) :
    (twoLinkDynamics g).gravity = twoLinkGravity g := by rfl

private lemma finTwo_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma finTwo_inner (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma twoLinkInertia_rayleigh_bounds (q v : EuclideanSpace ℝ (Fin 2)) :
    (7 / 108 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM (𝕜 := ℝ) (twoLinkInertia q) v⟫ ∧
      ⟪v, toEuclideanCLM (𝕜 := ℝ) (twoLinkInertia q) v⟫ ≤ 5 * ‖v‖ ^ 2 := by
  have hcos_lo := Real.neg_one_le_cos (q 1); have hcos_hi := Real.cos_le_one (q 1)
  have hinner : ⟪v, toEuclideanCLM (𝕜 := ℝ) (twoLinkInertia q) v⟫ =
      (5 / 3 + Real.cos (q 1)) * v 0 ^ 2 + (2 / 3 + Real.cos (q 1)) * v 0 * v 1 +
        (1 / 3 : ℝ) * v 1 ^ 2 := by
    rw [finTwo_inner]; simp only [toEuclideanCLM_apply_apply, Fin.sum_univ_two,
      twoLinkInertia_apply]; ring
  rw [hinner, finTwo_norm_sq]
  constructor
  · let u : ℝ := 2 + 3 * Real.cos (q 1)
    have hu1 : 0 ≤ u + 1 := by dsimp [u]; linarith
    have hu2 : 0 ≤ 5 - u := by dsimp [u]; linarith
    have hid : 9396 * ((5 / 3 + Real.cos (q 1)) * v 0 ^ 2 + (2 / 3 + Real.cos (q 1)) * v 0 * v 1
        + (1 / 3 : ℝ) * v 1 ^ 2 - (7 / 108 : ℝ) * (v 0 ^ 2 + v 1 ^ 2)) =
        3 * (29 * v 1 + 18 * u * v 0) ^ 2 +
          3 * (324 * (u + 1) * (5 - u) + 252 * (5 - u) + 49) * v 0 ^ 2 := by dsimp [u]; ring
    linarith [show 0 ≤ 3 * (29 * v 1 + 18 * u * v 0) ^ 2 +
      3 * (324 * (u + 1) * (5 - u) + 252 * (5 - u) + 49) * v 0 ^ 2 by positivity]
  · have h1 : 0 ≤ 1 - Real.cos (q 1) := by linarith
    have h2 : 0 ≤ 7 / 6 + Real.cos (q 1) / 2 := by linarith
    have h3 : 0 ≤ 5 / 2 - Real.cos (q 1) := by linarith
    have hid : 5 * (v 0 ^ 2 + v 1 ^ 2) - ((5 / 3 + Real.cos (q 1)) * v 0 ^ 2 +
        (2 / 3 + Real.cos (q 1)) * v 0 * v 1 + (1 / 3 : ℝ) * v 1 ^ 2) =
        ((1 - Real.cos (q 1)) / 4) * (v 0 + v 1) ^ 2 +
          ((7 / 6 + Real.cos (q 1) / 2) / 2) * (v 0 - v 1) ^ 2 +
          (5 / 2 - Real.cos (q 1)) * v 0 ^ 2 + (23 / 6 : ℝ) * v 1 ^ 2 := by ring
    linarith [show 0 ≤ ((1 - Real.cos (q 1)) / 4) * (v 0 + v 1) ^ 2 +
      ((7 / 6 + Real.cos (q 1) / 2) / 2) * (v 0 - v 1) ^ 2 +
      (5 / 2 - Real.cos (q 1)) * v 0 ^ 2 + (23 / 6 : ℝ) * v 1 ^ 2 by positivity]

/-- Symmetry of `twoLinkInertia q`. -/
theorem twoLinkInertia_isSymm (q : EuclideanSpace ℝ (Fin 2)) : (twoLinkInertia q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoLinkInertia_apply]

/-- Positive definiteness of `twoLinkInertia q`. -/
theorem twoLinkInertia_posDef (q : EuclideanSpace ℝ (Fin 2)) : (twoLinkInertia q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨twoLinkInertia_isSymm q, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx (by
    ext i; exact congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w : Fin 2 → ℝ)) hv0) i)
  have hv_pos : 0 < (7 / 108 : ℝ) * ‖v‖ ^ 2 := by positivity [norm_pos_iff.mpr hv_ne]
  have hlow := (twoLinkInertia_rayleigh_bounds q v).1
  have hinner : star x ⬝ᵥ (twoLinkInertia q *ᵥ x) =
      ⟪v, toEuclideanCLM (𝕜 := ℝ) (twoLinkInertia q) v⟫ := by
    rw [finTwo_inner]
    simp only [toEuclideanCLM_apply_apply, dotProduct, mulVec, Fin.sum_univ_two, star_trivial]
    have h0 : v 0 = x 0 := rfl; have h1 : v 1 = x 1 := rfl; rw [h0, h1]
  linarith

/-- Property 1: `twoLinkInertia` satisfies `IsUniformlyPosDefInertia` with `(7 / 108, 5)`. -/
theorem twoLink_isUniformlyPosDefInertia (g : ℝ) :
    IsUniformlyPosDefInertia (twoLinkDynamics g).inertia (7 / 108) 5 := by
  rw [isUniformlyPosDefInertia_iff, twoLinkDynamics_inertia]
  exact ⟨by norm_num, by norm_num, fun q ↦
    ⟨twoLinkInertia_isSymm q, twoLinkInertia_posDef q, twoLinkInertia_rayleigh_bounds q⟩⟩

/-- Property 2: for `0 < g`, `twoLinkCoriolis` and `twoLinkGravity g` satisfy
`IsBoundedCoriolisGravity` with `(ζc, ζg) = (1, 3 * g)`. -/
theorem twoLink_isBoundedCoriolisGravity {g : ℝ} (hg : 0 < g) :
    IsBoundedCoriolisGravity (twoLinkDynamics g).coriolis
      (twoLinkDynamics g).gravity 1 (3 * g) := by
  rw [isBoundedCoriolisGravity_iff, twoLinkDynamics_coriolis, twoLinkDynamics_gravity]
  refine ⟨one_pos, by positivity, fun q ω ↦ ?_, fun q ↦ ?_⟩
  · refine (toEuclideanCLM (𝕜 := ℝ) (twoLinkCoriolis q ω)).opNorm_le_bound (by positivity)
      fun v ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [finTwo_norm_sq, mul_pow, finTwo_norm_sq, finTwo_norm_sq]
    simp only [toEuclideanCLM_apply_apply, Fin.sum_univ_two, twoLinkCoriolis_apply]
    have hsin := Real.sin_sq_le_one (q 1)
    have hcs1 : (ω 1 * v 0 + (ω 0 + ω 1) * v 1) ^ 2 ≤
        (ω 1 ^ 2 + (ω 0 + ω 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (ω 1 * v 1 - (ω 0 + ω 1) * v 0)]
    have hcs2 : (ω 0 * v 0) ^ 2 ≤ ω 0 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (ω 0 * v 1)]
    have hω : ω 1 ^ 2 + (ω 0 + ω 1) ^ 2 + ω 0 ^ 2 ≤ 4 * (ω 0 ^ 2 + ω 1 ^ 2) := by
      nlinarith [sq_nonneg (ω 0 - ω 1)]
    have hquad : (ω 1 * v 0 + (ω 0 + ω 1) * v 1) ^ 2 + (ω 0 * v 0) ^ 2 ≤
        4 * (ω 0 ^ 2 + ω 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hfac : (-(1 / 2 : ℝ) * ω 1 * Real.sin (q 1) * v 0 +
          -(1 / 2 : ℝ) * (ω 0 + ω 1) * Real.sin (q 1) * v 1) ^ 2 +
          ((1 / 2 : ℝ) * ω 0 * Real.sin (q 1) * v 0 + 0 * v 1) ^ 2 =
        (1 / 4 : ℝ) * Real.sin (q 1) ^ 2 *
          ((ω 1 * v 0 + (ω 0 + ω 1) * v 1) ^ 2 + (ω 0 * v 0) ^ 2) := by ring
    rw [hfac]
    nlinarith [show 0 ≤ (ω 1 * v 0 + (ω 0 + ω 1) * v 1) ^ 2 + (ω 0 * v 0) ^ 2 by positivity]
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [finTwo_norm_sq, twoLinkGravity_apply_zero, twoLinkGravity_apply_one]
    have hc0 := Real.cos_sq_le_one (q 0); have hc1 := Real.cos_sq_le_one (q 0 + q 1)
    have h0l := Real.neg_one_le_cos (q 0); have h0h := Real.cos_le_one (q 0)
    have h1l := Real.neg_one_le_cos (q 0 + q 1); have h1h := Real.cos_le_one (q 0 + q 1)
    have ht : ((3 / 2 : ℝ) * Real.cos (q 0) + (1 / 2 : ℝ) * Real.cos (q 0 + q 1)) ^ 2 ≤ 4 := by
      nlinarith
    have hfac : ((3 / 2 : ℝ) * g * Real.cos (q 0) + (1 / 2 : ℝ) * g * Real.cos (q 0 + q 1)) ^ 2
          + ((1 / 2 : ℝ) * g * Real.cos (q 0 + q 1)) ^ 2 =
        g ^ 2 * (((3 / 2 : ℝ) * Real.cos (q 0) + (1 / 2 : ℝ) * Real.cos (q 0 + q 1)) ^ 2 +
          (1 / 4 : ℝ) * Real.cos (q 0 + q 1) ^ 2) := by ring
    rw [hfac]; nlinarith [sq_nonneg g]

/-! ### 2. Concrete Disturbance and Velocity-Noise Witnesses -/

/-- Bounded external torque disturbance `τ_d(t) = (10 sin t, 0)` (`main.tex:702`). -/
noncomputable def twoLinkDisturbance (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10 * Real.sin t, 0]

@[simp, grind =] theorem twoLinkDisturbance_apply_zero (t : ℝ) :
    twoLinkDisturbance t 0 = 10 * Real.sin t := by rfl
@[simp, grind =] theorem twoLinkDisturbance_apply_one (t : ℝ) :
    twoLinkDisturbance t 1 = 0 := by rfl

/-- Assumption 1 holds for `twoLinkDisturbance` with `D₀ = 10`. -/
theorem twoLink_isBoundedDisturbance : IsBoundedDisturbance twoLinkDisturbance 10 := by
  rw [isBoundedDisturbance_iff]
  refine ⟨by norm_num, fun t _ ↦ (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_⟩
  rw [finTwo_norm_sq, twoLinkDisturbance_apply_zero, twoLinkDisturbance_apply_one]
  nlinarith [Real.sin_sq_le_one t]

/-- Bounded velocity noise `ξ(t) = (0.1 sin(2t), 0.1 sin(2t))` satisfying `D₁ = 1 / 5`. Note
`main.tex:702` prints `(0.2 sin(2t), 0.2 sin(2t))`, whose Euclidean `2`-norm at `π / 4` exceeds
`0.2`. -/
noncomputable def twoLinkVelocityNoise (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.sin (2 * t), (1 / 10 : ℝ) * Real.sin (2 * t)]

/-- Derivative `ξ̇(t) = (0.2 cos(2t), 0.2 cos(2t))` of `twoLinkVelocityNoise`. -/
noncomputable def twoLinkVelocityNoiseDeriv (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 5 : ℝ) * Real.cos (2 * t), (1 / 5 : ℝ) * Real.cos (2 * t)]

theorem twoLinkVelocityNoise_def (t : ℝ) : twoLinkVelocityNoise t =
    WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.sin (2 * t), (1 / 10 : ℝ) * Real.sin (2 * t)] := by rfl
@[simp, grind =] theorem twoLinkVelocityNoise_apply_zero (t : ℝ) :
    twoLinkVelocityNoise t 0 = (1 / 10 : ℝ) * Real.sin (2 * t) := by rfl
@[simp, grind =] theorem twoLinkVelocityNoise_apply_one (t : ℝ) :
    twoLinkVelocityNoise t 1 = (1 / 10 : ℝ) * Real.sin (2 * t) := by rfl
@[simp, grind =] theorem twoLinkVelocityNoiseDeriv_apply_zero (t : ℝ) :
    twoLinkVelocityNoiseDeriv t 0 = (1 / 5 : ℝ) * Real.cos (2 * t) := by rfl
@[simp, grind =] theorem twoLinkVelocityNoiseDeriv_apply_one (t : ℝ) :
    twoLinkVelocityNoiseDeriv t 1 = (1 / 5 : ℝ) * Real.cos (2 * t) := by rfl

private lemma toLp_finTwo_eq_smul_add_smul (a b : ℝ) : WithLp.toLp 2 ![a, b] =
    a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Assumption 2 holds for `twoLinkVelocityNoise` and `twoLinkVelocityNoiseDeriv` with
`D₁ = 1 / 5` and `D₂ = 2 / 5`. -/
theorem twoLink_isBoundedVelocityNoise :
    IsBoundedVelocityNoise twoLinkVelocityNoise twoLinkVelocityNoiseDeriv (1 / 5) (2 / 5) := by
  rw [isBoundedVelocityNoise_iff]
  refine ⟨by norm_num, by norm_num, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hs : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * Real.sin (2 * s))
        ((1 / 5 : ℝ) * Real.cos (2 * t)) t :=
      ((Real.hasDerivAt_sin (2 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))).const_mul (1 / 10 : ℝ)
        |>.congr_deriv (by ring)
    have hcomb := (hs.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hs.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    exact ((hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        rw [twoLinkVelocityNoise_def, toLp_finTwo_eq_smul_add_smul]; rfl)).congr_deriv (by
        simp only [twoLinkVelocityNoiseDeriv, toLp_finTwo_eq_smul_add_smul])).hasDerivWithinAt
  · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [finTwo_norm_sq, twoLinkVelocityNoise_apply_zero, twoLinkVelocityNoise_apply_one]
    nlinarith [Real.sin_sq_le_one (2 * t)]
  · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [finTwo_norm_sq, twoLinkVelocityNoiseDeriv_apply_zero, twoLinkVelocityNoiseDeriv_apply_one]
    nlinarith [Real.cos_sq_le_one (2 * t)]

/-- Documented note for `main.tex:702`: `(0.2 sin(2t), 0.2 sin(2t))` exceeds `D₁ = 0.2` in
Euclidean `2`-norm at `t = π / 4`. -/
theorem twoLink_paper_noise_exceeds_bound :
    (1 / 5 : ℝ) < ‖(WithLp.toLp 2 ![(1 / 5 : ℝ) * Real.sin (2 * (Real.pi / 4)),
      (1 / 5 : ℝ) * Real.sin (2 * (Real.pi / 4))] : EuclideanSpace ℝ (Fin 2))‖ := by
  refine (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
  rw [finTwo_norm_sq, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp

/-! ### 3. Joint-Space Section V-A Barriers and Joint Satisfiability -/

/-- Joint-space CBF `h₁(q) = 2.5 - q₀` (`main.tex:702`). -/
noncomputable def twoLinkJointBarrier1 (q : EuclideanSpace ℝ (Fin 2)) : ℝ := (5 / 2 : ℝ) - q 0
/-- Joint-space CBF `h₂(q) = q₀ + 2.5` (`main.tex:702`). -/
noncomputable def twoLinkJointBarrier2 (q : EuclideanSpace ℝ (Fin 2)) : ℝ := q 0 + (5 / 2 : ℝ)
/-- Joint-space CBF `h₃(q) = 2 - q₁` (`main.tex:702`). -/
noncomputable def twoLinkJointBarrier3 (q : EuclideanSpace ℝ (Fin 2)) : ℝ := (2 : ℝ) - q 1
/-- Joint-space CBF `h₄(q) = q₁ + 1` (`main.tex:702`). -/
noncomputable def twoLinkJointBarrier4 (q : EuclideanSpace ℝ (Fin 2)) : ℝ := q 1 + (1 : ℝ)

@[simp, grind =] theorem twoLinkJointBarrier1_apply (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkJointBarrier1 q = (5 / 2 : ℝ) - q 0 := by rfl
@[simp, grind =] theorem twoLinkJointBarrier2_apply (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkJointBarrier2 q = q 0 + (5 / 2 : ℝ) := by rfl
@[simp, grind =] theorem twoLinkJointBarrier3_apply (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkJointBarrier3 q = (2 : ℝ) - q 1 := by rfl
@[simp, grind =] theorem twoLinkJointBarrier4_apply (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkJointBarrier4 q = q 1 + (1 : ℝ) := by rfl

private lemma contDiff_proj (i : Fin 2) : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma gradient_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {x g : E}
    {L : E →L[ℝ] ℝ} (hf : HasFDerivAt h L x) (hL : ∀ v, L v = ⟪g, v⟫) : ∇ h x = g := by
  have hdual : L = InnerProductSpace.toDual ℝ E g := by
    ext v; rw [hL v, InnerProductSpace.toDual_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hf)).gradient

theorem twoLinkJointBarrier1_contDiff : ContDiff ℝ 2 twoLinkJointBarrier1 :=
  contDiff_const.sub (contDiff_proj 0)
theorem twoLinkJointBarrier2_contDiff : ContDiff ℝ 2 twoLinkJointBarrier2 :=
  (contDiff_proj 0).add contDiff_const
theorem twoLinkJointBarrier3_contDiff : ContDiff ℝ 2 twoLinkJointBarrier3 :=
  contDiff_const.sub (contDiff_proj 1)
theorem twoLinkJointBarrier4_contDiff : ContDiff ℝ 2 twoLinkJointBarrier4 :=
  (contDiff_proj 1).add contDiff_const

theorem twoLinkJointBarrier1_gradient (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkJointBarrier1 q = -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  gradient_eq_of_hasFDerivAt
    ((hasFDerivAt_const (5 / 2 : ℝ) q).sub (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt)
    fun _ ↦ by simp [EuclideanSpace.inner_single_left]

theorem twoLinkJointBarrier2_gradient (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkJointBarrier2 q = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  gradient_eq_of_hasFDerivAt
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.add (hasFDerivAt_const (5 / 2 : ℝ) q))
    fun _ ↦ by simp [EuclideanSpace.inner_single_left]

theorem twoLinkJointBarrier3_gradient (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkJointBarrier3 q = -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
  gradient_eq_of_hasFDerivAt
    ((hasFDerivAt_const (2 : ℝ) q).sub (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt)
    fun _ ↦ by simp [EuclideanSpace.inner_single_left]

theorem twoLinkJointBarrier4_gradient (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkJointBarrier4 q = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
  gradient_eq_of_hasFDerivAt
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) q))
    fun _ ↦ by simp [EuclideanSpace.inner_single_left]

/-- BLF gain condition in Section V-A: `Λ / L² = 1 / 3 < 1 = k₁` (`main.tex:702` prints
`k₁ = 0.1 < 1 / 3`). -/
theorem twoLinkJoint_blf_gain_condition :
    blfDampingSum (1 / 100) (1 / 100) (1 / 100) / (3 / 10 : ℝ) ^ 2 < 1 := by
  rw [blfDampingSum_apply]; norm_num

private lemma jointCbfAdmissibleSet_nonempty_of_grad_ne_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {D₁ L β lam γ : ℝ}
    {q μ : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ h q ≠ 0) :
    (jointCbfAdmissibleSet h D₁ L β lam γ q μ).Nonempty := by
  have hpsi : jointCbfPsi1 h q ≠ 0 := by rwa [jointCbfPsi1_apply]
  refine ⟨(-jointCbfPsi0 h D₁ L β lam γ q μ / ‖jointCbfPsi1 h q‖ ^ 2) • jointCbfPsi1 h q, ?_⟩
  rw [mem_jointCbfAdmissibleSet_iff, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hpsi))]
  linarith

private lemma single_ne_zero (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) ≠ 0 :=
  ne_of_apply_ne (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) (by simp)

/-- Condition `(i)` of Theorem 2 and strict positivity of `h₁..h₄` at `q₀ = (1, 1)`, `μ₀ = 0`. -/
theorem twoLinkJoint_initial_pos_and_cond1 :
    let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    (0 < twoLinkJointBarrier1 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier1 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (0 < twoLinkJointBarrier2 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier2 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (0 < twoLinkJointBarrier3 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier3 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (0 < twoLinkJointBarrier4 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier4 (1 / 5) (3 / 10) 2 16 q₀ μ₀) := by
  intro q₀ μ₀
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hnorm2 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  simp only [jointAuxBarrier_apply, twoLinkJointBarrier1_gradient, twoLinkJointBarrier2_gradient,
    twoLinkJointBarrier3_gradient, twoLinkJointBarrier4_gradient, norm_neg, hnorm1, hnorm2,
    inner_zero_right, twoLinkJointBarrier1_apply, twoLinkJointBarrier2_apply,
    twoLinkJointBarrier3_apply, twoLinkJointBarrier4_apply, q₀, μ₀]
  norm_num

/-- Condition `(ii)` of Theorem 2 holds globally on `ℝ² × ℝ²` for `h₁..h₄`. -/
theorem twoLinkJoint_cond2_nonempty (D₁ L β lam γ : ℝ) (q μ : EuclideanSpace ℝ (Fin 2)) :
    (jointCbfAdmissibleSet twoLinkJointBarrier1 D₁ L β lam γ q μ).Nonempty ∧
    (jointCbfAdmissibleSet twoLinkJointBarrier2 D₁ L β lam γ q μ).Nonempty ∧
    (jointCbfAdmissibleSet twoLinkJointBarrier3 D₁ L β lam γ q μ).Nonempty ∧
    (jointCbfAdmissibleSet twoLinkJointBarrier4 D₁ L β lam γ q μ).Nonempty :=
  ⟨jointCbfAdmissibleSet_nonempty_of_grad_ne_zero (by
      rw [twoLinkJointBarrier1_gradient, neg_ne_zero]; exact single_ne_zero 0),
    jointCbfAdmissibleSet_nonempty_of_grad_ne_zero (by
      rw [twoLinkJointBarrier2_gradient]; exact single_ne_zero 0),
    jointCbfAdmissibleSet_nonempty_of_grad_ne_zero (by
      rw [twoLinkJointBarrier3_gradient, neg_ne_zero]; exact single_ne_zero 1),
    jointCbfAdmissibleSet_nonempty_of_grad_ne_zero (by
      rw [twoLinkJointBarrier4_gradient]; exact single_ne_zero 1)⟩

/-- Joint satisfiability of Theorems 1 and 2 for Section V-A (`0 < g`, `k₁ = 1`, `L = 3 / 10`,
`D₁ = 1 / 5`, `D₂ = 2 / 5`, `D₀ = 10`, `β = 2`, `lam = 16`, `γ = 10`, `q₀ = (1, 1)`, `μ₀ = 0`). -/
theorem twoLinkJoint_joint_satisfiability {g : ℝ} (hg : 0 < g) :
    let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    (0 < (3 / 10 : ℝ) ∧ 0 < (1 / 100 : ℝ) ∧ 0 < (1 : ℝ) ∧
      blfDampingSum (1 / 100) (1 / 100) (1 / 100) / (3 / 10 : ℝ) ^ 2 < 1 ∧
      0 < (16 : ℝ) ∧ 0 < (10 : ℝ) ∧ 0 < (2 : ℝ)) ∧
    IsUniformlyPosDefInertia (twoLinkDynamics g).inertia (7 / 108) 5 ∧
    IsBoundedCoriolisGravity (twoLinkDynamics g).coriolis (twoLinkDynamics g).gravity 1 (3 * g) ∧
    IsBoundedDisturbance twoLinkDisturbance 10 ∧
    IsBoundedVelocityNoise twoLinkVelocityNoise twoLinkVelocityNoiseDeriv (1 / 5) (2 / 5) ∧
    (ContDiff ℝ 2 twoLinkJointBarrier1 ∧ ContDiff ℝ 2 twoLinkJointBarrier2 ∧
      ContDiff ℝ 2 twoLinkJointBarrier3 ∧ ContDiff ℝ 2 twoLinkJointBarrier4) ∧
    (0 < twoLinkJointBarrier1 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier1 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (0 < twoLinkJointBarrier2 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier2 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (0 < twoLinkJointBarrier3 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier3 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (0 < twoLinkJointBarrier4 q₀ ∧
      0 < jointAuxBarrier twoLinkJointBarrier4 (1 / 5) (3 / 10) 2 16 q₀ μ₀) ∧
    (∀ q μ : EuclideanSpace ℝ (Fin 2),
      (jointCbfAdmissibleSet twoLinkJointBarrier1 (1 / 5) (3 / 10) 2 16 10 q μ).Nonempty ∧
      (jointCbfAdmissibleSet twoLinkJointBarrier2 (1 / 5) (3 / 10) 2 16 10 q μ).Nonempty ∧
      (jointCbfAdmissibleSet twoLinkJointBarrier3 (1 / 5) (3 / 10) 2 16 10 q μ).Nonempty ∧
      (jointCbfAdmissibleSet twoLinkJointBarrier4 (1 / 5) (3 / 10) 2 16 10 q μ).Nonempty) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, twoLinkJoint_blf_gain_condition,
      by norm_num, by norm_num, by norm_num⟩,
    twoLink_isUniformlyPosDefInertia g, twoLink_isBoundedCoriolisGravity hg,
    twoLink_isBoundedDisturbance, twoLink_isBoundedVelocityNoise,
    ⟨twoLinkJointBarrier1_contDiff, twoLinkJointBarrier2_contDiff,
      twoLinkJointBarrier3_contDiff, twoLinkJointBarrier4_contDiff⟩,
    twoLinkJoint_initial_pos_and_cond1.1, twoLinkJoint_initial_pos_and_cond1.2.1,
    twoLinkJoint_initial_pos_and_cond1.2.2.1, twoLinkJoint_initial_pos_and_cond1.2.2.2,
    fun q μ ↦ twoLinkJoint_cond2_nonempty (1 / 5) (3 / 10) 2 16 10 q μ⟩

/-! ### 4. Task-Space Kinematics, Jacobian, and Section V-B Cases 1–3 -/

/-- Forward kinematics `f(q) = (cos q₀ + cos(q₀ + q₁), sin q₀ + sin(q₀ + q₁))` (`l₁ = l₂ = 1`). -/
noncomputable def twoLinkForwardKinematics (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (q 0) + Real.cos (q 0 + q 1), Real.sin (q 0) + Real.sin (q 0 + q 1)]

theorem twoLinkForwardKinematics_def (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkForwardKinematics q = WithLp.toLp 2
      ![Real.cos (q 0) + Real.cos (q 0 + q 1), Real.sin (q 0) + Real.sin (q 0 + q 1)] := by rfl

@[simp, grind =] theorem twoLinkForwardKinematics_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkForwardKinematics q 0 = Real.cos (q 0) + Real.cos (q 0 + q 1) := by rfl
@[simp, grind =] theorem twoLinkForwardKinematics_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    twoLinkForwardKinematics q 1 = Real.sin (q 0) + Real.sin (q 0 + q 1) := by rfl

/-- Analytic Jacobian matrix `J(q)` of `twoLinkForwardKinematics` (`main.tex:728–731`). -/
noncomputable def twoLinkJacobianMatrix (q : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => -Real.sin (q 0) - Real.sin (q 0 + q 1) | 0, 1 => -Real.sin (q 0 + q 1)
    | 1, 0 => Real.cos (q 0) + Real.cos (q 0 + q 1) | 1, 1 => Real.cos (q 0 + q 1)

@[simp, grind =]
theorem twoLinkJacobianMatrix_apply (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    twoLinkJacobianMatrix q i j = match i, j with
      | 0, 0 => -Real.sin (q 0) - Real.sin (q 0 + q 1) | 0, 1 => -Real.sin (q 0 + q 1)
      | 1, 0 => Real.cos (q 0) + Real.cos (q 0 + q 1) | 1, 1 => Real.cos (q 0 + q 1) := by rfl

/-- Fréchet differentiability of `twoLinkForwardKinematics` with Jacobian
`twoLinkJacobianMatrix q`. -/
theorem twoLinkForwardKinematics_hasFDerivAt (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt twoLinkForwardKinematics
      (toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let p01 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := p0 + p1
  have hc0 := (Real.hasDerivAt_cos (p0 q)).comp_hasFDerivAt q p0.hasFDerivAt
  have hc01 := (Real.hasDerivAt_cos (p01 q)).comp_hasFDerivAt q p01.hasFDerivAt
  have hs0 := (Real.hasDerivAt_sin (p0 q)).comp_hasFDerivAt q p0.hasFDerivAt
  have hs01 := (Real.hasDerivAt_sin (p01 q)).comp_hasFDerivAt q p01.hasFDerivAt
  have hcomb := ((hc0.add hc01).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((hs0.add hs01).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (hcomb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · ext i; fin_cases i <;>
      simp [p0, p1, p01, toEuclideanCLM_apply, mulVec, dotProduct, Fin.sum_univ_two,
        twoLinkJacobianMatrix_apply] <;> ring
  · rw [twoLinkForwardKinematics_def, toLp_finTwo_eq_smul_add_smul]; rfl

/-- Exact formula `taskJacobian twoLinkForwardKinematics q = toEuclideanCLM (J q)`. -/
theorem twoLinkForwardKinematics_taskJacobian (q : EuclideanSpace ℝ (Fin 2)) :
    taskJacobian twoLinkForwardKinematics q =
      toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q) := by
  rw [taskJacobian_apply, (twoLinkForwardKinematics_hasFDerivAt q).fderiv]

/-- Forward kinematics `twoLinkForwardKinematics` is `C²` on `ℝ²`. -/
theorem twoLinkForwardKinematics_contDiff : ContDiff ℝ 2 twoLinkForwardKinematics := by
  have hc0 := (Real.contDiff_cos.comp (contDiff_proj 0)).add
    (Real.contDiff_cos.comp ((contDiff_proj 0).add (contDiff_proj 1)))
  have hc1 := (Real.contDiff_sin.comp (contDiff_proj 0)).add
    (Real.contDiff_sin.comp ((contDiff_proj 0).add (contDiff_proj 1)))
  have hsum := (hc0.smul (contDiff_const (c := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).add
    (hc1.smul (contDiff_const (c := EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
  rw [contDiff_iff_contDiffAt]
  exact fun q ↦ hsum.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    rw [twoLinkForwardKinematics_def, toLp_finTwo_eq_smul_add_smul]; rfl)

/-- Determinant of the manipulator Jacobian: `det J(q) = sin(q₁)`. -/
theorem twoLinkJacobianMatrix_det (q : EuclideanSpace ℝ (Fin 2)) :
    (twoLinkJacobianMatrix q).det = Real.sin (q 1) := by
  rw [Matrix.det_fin_two]; simp only [twoLinkJacobianMatrix_apply]
  have hsub := (Real.sin_sub (q 0 + q 1) (q 0)).symm
  rw [show (q 0 + q 1) - q 0 = q 1 by ring] at hsub; linarith

/-- Whenever `sin(q₁) ≠ 0`, `J(q)` has explicit right inverse `toEuclideanCLM (J q)⁻¹`. -/
theorem twoLink_jacobian_right_inverse {q : EuclideanSpace ℝ (Fin 2)} (hq : Real.sin (q 1) ≠ 0) :
    (taskJacobian twoLinkForwardKinematics q).comp
        (toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)⁻¹) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hdet : (twoLinkJacobianMatrix q).det ≠ 0 := by rwa [twoLinkJacobianMatrix_det]
  ext v
  rw [ContinuousLinearMap.comp_apply, twoLinkForwardKinematics_taskJacobian,
    toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet, ContinuousLinearMap.id_apply]

/-- Whenever `sin(q₁) ≠ 0`, `taskJacobian twoLinkForwardKinematics q` is surjective (full rank). -/
theorem twoLink_jacobian_surjective {q : EuclideanSpace ℝ (Fin 2)} (hq : Real.sin (q 1) ≠ 0) :
    Function.Surjective (taskJacobian twoLinkForwardKinematics q) := fun w ↦
  ⟨toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)⁻¹ w, by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (twoLink_jacobian_right_inverse hq) w⟩

/-- Uniform bound `‖J(q)‖² ≤ 5` for the two-link forward kinematics. -/
theorem twoLink_jacobian_opNorm_sq_le (q : EuclideanSpace ℝ (Fin 2)) :
    ‖taskJacobian twoLinkForwardKinematics q‖ ^ 2 ≤ 5 := by
  rw [twoLinkForwardKinematics_taskJacobian]
  have hle : ‖toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)‖ ≤ Real.sqrt 5 := by
    refine (toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)).opNorm_le_bound
      (Real.sqrt_nonneg 5) fun v ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg v))).mp ?_
    rw [finTwo_norm_sq, mul_pow, Real.sq_sqrt (by norm_num), finTwo_norm_sq]
    simp only [toEuclideanCLM_apply_apply, Fin.sum_univ_two, twoLinkJacobianMatrix_apply]
    let j00 := -Real.sin (q 0) - Real.sin (q 0 + q 1); let j01 := -Real.sin (q 0 + q 1)
    let j10 := Real.cos (q 0) + Real.cos (q 0 + q 1); let j11 := Real.cos (q 0 + q 1)
    have hcs0 : (j00 * v 0 + j01 * v 1) ^ 2 ≤ (j00 ^ 2 + j01 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (j00 * v 1 - j01 * v 0)]
    have hcs1 : (j10 * v 0 + j11 * v 1) ^ 2 ≤ (j10 ^ 2 + j11 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (j10 * v 1 - j11 * v 0)]
    have h1 := Real.sin_sq_add_cos_sq (q 0); have h2 := Real.sin_sq_add_cos_sq (q 0 + q 1)
    have hcos : Real.cos (q 0) * Real.cos (q 0 + q 1) +
        Real.sin (q 0) * Real.sin (q 0 + q 1) = Real.cos (q 1) := by
      rw [← Real.cos_sub (q 0) (q 0 + q 1), show q 0 - (q 0 + q 1) = -q 1 by ring, Real.cos_neg]
    have hfrob : j00 ^ 2 + j01 ^ 2 + (j10 ^ 2 + j11 ^ 2) ≤ 5 := by
      have hid : j00 ^ 2 + j01 ^ 2 + (j10 ^ 2 + j11 ^ 2) = 3 + 2 * Real.cos (q 1) := by
        dsimp [j00, j01, j10, j11]; linarith [hcos, h1, h2]
      rw [hid]; linarith [Real.cos_le_one (q 1)]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  calc ‖toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)‖ ^ 2
      ≤ (Real.sqrt 5) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mpr hle
    _ = 5 := Real.sq_sqrt (by norm_num)

/-- Task-space Case 1 barrier `h(p) = ‖p‖² - 1 / 4` (`main.tex:736`). -/
noncomputable def twoLinkTaskCase1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖p‖ ^ 2 - (1 / 4 : ℝ)
/-- Task-space Case 2 barrier `h(p) = 1 + p₀ - p₁²` (`main.tex:737`). -/
noncomputable def twoLinkTaskCase2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + p 0 - p 1 ^ 2
/-- Task-space Case 3 barrier `h(p) = 1 + p₀ + p₁` (`main.tex:738`). -/
noncomputable def twoLinkTaskCase3 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + p 0 + p 1

@[simp, grind =] theorem twoLinkTaskCase1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    twoLinkTaskCase1 p = ‖p‖ ^ 2 - (1 / 4 : ℝ) := by rfl
@[simp, grind =] theorem twoLinkTaskCase2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    twoLinkTaskCase2 p = 1 + p 0 - p 1 ^ 2 := by rfl
@[simp, grind =] theorem twoLinkTaskCase3_apply (p : EuclideanSpace ℝ (Fin 2)) :
    twoLinkTaskCase3 p = 1 + p 0 + p 1 := by rfl

theorem twoLinkTaskCase1_contDiff : ContDiff ℝ 2 twoLinkTaskCase1 :=
  (contDiff_norm_sq ℝ).sub contDiff_const
theorem twoLinkTaskCase2_contDiff : ContDiff ℝ 2 twoLinkTaskCase2 :=
  (contDiff_const.add (contDiff_proj 0)).sub ((contDiff_proj 1).pow 2)
theorem twoLinkTaskCase3_contDiff : ContDiff ℝ 2 twoLinkTaskCase3 :=
  (contDiff_const.add (contDiff_proj 0)).add (contDiff_proj 1)

theorem twoLinkTaskCase1_gradient (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkTaskCase1 p = (2 : ℝ) • p :=
  gradient_eq_of_hasFDerivAt
    (((hasFDerivAt_id p).norm_sq).sub (hasFDerivAt_const (1 / 4 : ℝ) p)) fun _ ↦ by
      simp [innerSL_apply_apply, inner_smul_left]

theorem twoLinkTaskCase2_gradient (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkTaskCase2 p = WithLp.toLp 2 ![1, -2 * p 1] := by
  refine gradient_eq_of_hasFDerivAt
    (((hasFDerivAt_const (1 : ℝ) p).add (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).pow 2)) fun v ↦ ?_
  rw [finTwo_inner]; simp [sub_apply, smul_apply, smul_eq_mul]; ring

theorem twoLinkTaskCase3_gradient (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ twoLinkTaskCase3 p = WithLp.toLp 2 ![1, 1] := by
  refine gradient_eq_of_hasFDerivAt
    (((hasFDerivAt_const (1 : ℝ) p).add (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).add
      (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt) fun v ↦ ?_
  rw [finTwo_inner]; simp

/-- BLF gain condition in Section V-B: `Λ / L² = 12 < 13 = k₁` (`main.tex:736` prints
`k₁ = 3 < 12`). -/
theorem twoLinkTask_blf_gain_condition :
    blfDampingSum (1 / 100) (1 / 100) (1 / 100) / (1 / 20 : ℝ) ^ 2 < 13 := by
  rw [blfDampingSum_apply]; norm_num

/-- Task-space forward kinematics evaluates `q₀ = (0, π / 2)` to `p₀ = (1, 1)`. -/
theorem twoLinkForwardKinematics_init :
    twoLinkForwardKinematics (WithLp.toLp 2 ![0, Real.pi / 2]) = WithLp.toLp 2 ![1, 1] := by
  ext i; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Strict positivity and Condition `(i)` of Theorem 3 at `q₀ = (0, π / 2)` (`p₀ = (1, 1)`),
`η₀ = 0`, `β = 2`, `lam = 100`, `D₁ = 1 / 5`, `L = 1 / 20` for Cases 1–3. -/
theorem twoLinkTask_cond1_init :
    let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi / 2]
    let p₀ := twoLinkForwardKinematics q₀
    let η₀ : EuclideanSpace ℝ (Fin 2) := 0
    (0 < twoLinkTaskCase1 p₀ ∧ 0 < taskAuxBarrier twoLinkTaskCase1
      twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100 p₀ q₀ η₀) ∧
    (0 < twoLinkTaskCase2 p₀ ∧ 0 < taskAuxBarrier twoLinkTaskCase2
      twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100 p₀ q₀ η₀) ∧
    (0 < twoLinkTaskCase3 p₀ ∧ 0 < taskAuxBarrier twoLinkTaskCase3
      twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100 p₀ q₀ η₀) := by
  intro q₀ p₀ η₀
  have hp₀ : p₀ = WithLp.toLp 2 ![1, 1] := twoLinkForwardKinematics_init
  have hpb_norm : ∀ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (g0 g1 : ℝ),
      ∇ h p₀ = WithLp.toLp 2 ![g0, g1] →
      ‖taskPullbackGrad h twoLinkForwardKinematics p₀ q₀‖ ^ 2 =
        (-g0 + g1) ^ 2 + (-g0) ^ 2 := fun h g0 g1 hg ↦ by
    have hpb : taskPullbackGrad h twoLinkForwardKinematics p₀ q₀ =
        WithLp.toLp 2 ![-g0 + g1, -g0] := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [← inner_gradient_fderiv_eq_inner_taskPullbackGrad, hg,
        (twoLinkForwardKinematics_hasFDerivAt q₀).fderiv, finTwo_inner, finTwo_inner]
      simp only [toEuclideanCLM_apply_apply, Fin.sum_univ_two, twoLinkJacobianMatrix_apply]
      have hq0 : q₀ 0 = 0 := rfl; have hq1 : q₀ 1 = Real.pi / 2 := rfl
      rw [hq0, hq1, zero_add, Real.sin_zero, Real.sin_pi_div_two, Real.cos_zero,
        Real.cos_pi_div_two]
      simp; ring
    rw [hpb, finTwo_norm_sq]; simp
  have hpb1 : ‖taskPullbackGrad twoLinkTaskCase1 twoLinkForwardKinematics p₀ q₀‖ ^ 2 = 4 := by
    rw [hpb_norm twoLinkTaskCase1 2 2 (by
      rw [twoLinkTaskCase1_gradient, hp₀]; ext i; fin_cases i <;> simp)]; norm_num
  have hpb2 : ‖taskPullbackGrad twoLinkTaskCase2 twoLinkForwardKinematics p₀ q₀‖ ^ 2 = 10 := by
    rw [hpb_norm twoLinkTaskCase2 1 (-2) (by
      rw [twoLinkTaskCase2_gradient, hp₀]; ext i; fin_cases i <;> simp)]; norm_num
  have hpb3 : ‖taskPullbackGrad twoLinkTaskCase3 twoLinkForwardKinematics p₀ q₀‖ ^ 2 = 1 := by
    rw [hpb_norm twoLinkTaskCase3 1 1 (by rw [twoLinkTaskCase3_gradient])]; norm_num
  have hnorm_p₀ : ‖p₀‖ ^ 2 = 2 := by rw [hp₀, finTwo_norm_sq]; norm_num
  simp only [taskAuxBarrier_apply, map_zero, inner_zero_right, zero_sub, η₀]
  rw [hpb1, hpb2, hpb3, twoLinkTaskCase1_apply, twoLinkTaskCase2_apply, twoLinkTaskCase3_apply,
    hnorm_p₀, hp₀]
  norm_num

private lemma twoLink_pullbackGrad_ne_zero_of_grad_ne_zero
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hq : Real.sin (q 1) ≠ 0) (hgrad : ∇ h p ≠ 0) :
    taskPullbackGrad h twoLinkForwardKinematics p q ≠ 0 := by
  let v := toEuclideanCLM (𝕜 := ℝ) (twoLinkJacobianMatrix q)⁻¹ (∇ h p)
  have hJv : fderiv ℝ twoLinkForwardKinematics q v = ∇ h p := by
    simpa [ContinuousLinearMap.comp_apply, taskJacobian_apply, v] using
      DFunLike.congr_fun (twoLink_jacobian_right_inverse hq) (∇ h p)
  intro hpb0
  have h0 : ⟪taskPullbackGrad h twoLinkForwardKinematics p q, v⟫ = 0 := by
    rw [hpb0, inner_zero_left]
  rw [← inner_gradient_fderiv_eq_inner_taskPullbackGrad, hJv, real_inner_self_eq_norm_sq] at h0
  exact hgrad (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

private lemma taskCbfAdmissibleSet_nonempty_of_pullbackGrad_ne_zero {n k : ℕ}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {D₁ L β lam γ : ℝ} {p : EuclideanSpace ℝ (Fin k)} {q η ωHat : EuclideanSpace ℝ (Fin n)}
    (hpb : taskPullbackGrad h f p q ≠ 0) :
    (taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat).Nonempty := by
  have hphi1 : taskCbfPhi1 h f p q ≠ 0 := by rwa [taskCbfPhi1_apply]
  refine ⟨(-taskCbfPhi0 h f D₁ L β lam γ p q η ωHat / ‖taskCbfPhi1 h f p q‖ ^ 2) •
      taskCbfPhi1 h f p q, ?_⟩
  rw [mem_taskCbfAdmissibleSet_iff, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hphi1))]
  linarith

/-- Condition `(ii)` of Theorem 3 holds for Case 1 whenever `sin(q₁) ≠ 0` and `f(q) ≠ 0`. -/
theorem twoLinkTaskCase1_cond2_nonempty {q : EuclideanSpace ℝ (Fin 2)}
    (hfq : twoLinkForwardKinematics q ≠ 0) (hq : Real.sin (q 1) ≠ 0)
    (η ωHat : EuclideanSpace ℝ (Fin 2)) (D₁ L β lam γ : ℝ) :
    (taskCbfAdmissibleSet twoLinkTaskCase1 twoLinkForwardKinematics D₁ L β lam γ
      (twoLinkForwardKinematics q) q η ωHat).Nonempty :=
  taskCbfAdmissibleSet_nonempty_of_pullbackGrad_ne_zero
    (twoLink_pullbackGrad_ne_zero_of_grad_ne_zero hq (by
      rw [twoLinkTaskCase1_gradient]; exact smul_ne_zero two_ne_zero hfq))

/-- Condition `(ii)` of Theorem 3 holds for Case 2 at every non-singular `sin(q₁) ≠ 0`. -/
theorem twoLinkTaskCase2_cond2_nonempty {q : EuclideanSpace ℝ (Fin 2)}
    (hq : Real.sin (q 1) ≠ 0) (η ωHat : EuclideanSpace ℝ (Fin 2)) (D₁ L β lam γ : ℝ) :
    (taskCbfAdmissibleSet twoLinkTaskCase2 twoLinkForwardKinematics D₁ L β lam γ
      (twoLinkForwardKinematics q) q η ωHat).Nonempty :=
  taskCbfAdmissibleSet_nonempty_of_pullbackGrad_ne_zero
    (twoLink_pullbackGrad_ne_zero_of_grad_ne_zero hq fun h0 ↦ by
      have hv := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w : Fin 2 → ℝ)) h0) 0
      rw [twoLinkTaskCase2_gradient] at hv; simp at hv)

/-- Condition `(ii)` of Theorem 3 holds for Case 3 at every non-singular `sin(q₁) ≠ 0`. -/
theorem twoLinkTaskCase3_cond2_nonempty {q : EuclideanSpace ℝ (Fin 2)}
    (hq : Real.sin (q 1) ≠ 0) (η ωHat : EuclideanSpace ℝ (Fin 2)) (D₁ L β lam γ : ℝ) :
    (taskCbfAdmissibleSet twoLinkTaskCase3 twoLinkForwardKinematics D₁ L β lam γ
      (twoLinkForwardKinematics q) q η ωHat).Nonempty :=
  taskCbfAdmissibleSet_nonempty_of_pullbackGrad_ne_zero
    (twoLink_pullbackGrad_ne_zero_of_grad_ne_zero hq fun h0 ↦ by
      have hv := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w : Fin 2 → ℝ)) h0) 0
      rw [twoLinkTaskCase3_gradient] at hv; simp at hv)

/-- Joint satisfiability of Theorems 1 and 3 for Section V-B (`0 < g`, `k₁ = 13`, `L = 1 / 20`,
`D₁ = 1 / 5`, `D₂ = 2 / 5`, `D₀ = 10`, `β = 2`, `lam = 100`, `γ ∈ {1000, 300, 500}`,
`q₀ = (0, π / 2)`, `p₀ = (1, 1)`, `η₀ = 0`). -/
theorem twoLinkTask_joint_satisfiability {g : ℝ} (hg : 0 < g) :
    let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi / 2]
    let p₀ := twoLinkForwardKinematics q₀
    let η₀ : EuclideanSpace ℝ (Fin 2) := 0
    (0 < (1 / 20 : ℝ) ∧ 0 < (1 / 100 : ℝ) ∧ 0 < (1 : ℝ) ∧
      blfDampingSum (1 / 100) (1 / 100) (1 / 100) / (1 / 20 : ℝ) ^ 2 < 13 ∧
      0 < (100 : ℝ) ∧ 0 < (1000 : ℝ) ∧ 0 < (300 : ℝ) ∧ 0 < (500 : ℝ) ∧ 0 < (2 : ℝ)) ∧
    IsUniformlyPosDefInertia (twoLinkDynamics g).inertia (7 / 108) 5 ∧
    IsBoundedCoriolisGravity (twoLinkDynamics g).coriolis (twoLinkDynamics g).gravity 1 (3 * g) ∧
    IsBoundedDisturbance twoLinkDisturbance 10 ∧
    IsBoundedVelocityNoise twoLinkVelocityNoise twoLinkVelocityNoiseDeriv (1 / 5) (2 / 5) ∧
    ContDiff ℝ 2 twoLinkForwardKinematics ∧
    (ContDiff ℝ 2 twoLinkTaskCase1 ∧ ContDiff ℝ 2 twoLinkTaskCase2 ∧
      ContDiff ℝ 2 twoLinkTaskCase3) ∧
    p₀ = WithLp.toLp 2 ![1, 1] ∧ Real.sin (q₀ 1) ≠ 0 ∧
    (0 < twoLinkTaskCase1 p₀ ∧ 0 < taskAuxBarrier twoLinkTaskCase1
      twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100 p₀ q₀ η₀) ∧
    (0 < twoLinkTaskCase2 p₀ ∧ 0 < taskAuxBarrier twoLinkTaskCase2
      twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100 p₀ q₀ η₀) ∧
    (0 < twoLinkTaskCase3 p₀ ∧ 0 < taskAuxBarrier twoLinkTaskCase3
      twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100 p₀ q₀ η₀) ∧
    (∀ q η ωHat : EuclideanSpace ℝ (Fin 2), Real.sin (q 1) ≠ 0 →
      (twoLinkForwardKinematics q ≠ 0 →
        (taskCbfAdmissibleSet twoLinkTaskCase1 twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100
          1000 (twoLinkForwardKinematics q) q η ωHat).Nonempty) ∧
      (taskCbfAdmissibleSet twoLinkTaskCase2 twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100
        300 (twoLinkForwardKinematics q) q η ωHat).Nonempty ∧
      (taskCbfAdmissibleSet twoLinkTaskCase3 twoLinkForwardKinematics (1 / 5) (1 / 20) 2 100
        500 (twoLinkForwardKinematics q) q η ωHat).Nonempty) := by
  intro q₀ p₀ η₀
  have hsin_init : Real.sin (q₀ 1) ≠ 0 := by simp [q₀, Real.sin_pi_div_two]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, twoLinkTask_blf_gain_condition,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    twoLink_isUniformlyPosDefInertia g, twoLink_isBoundedCoriolisGravity hg,
    twoLink_isBoundedDisturbance, twoLink_isBoundedVelocityNoise,
    twoLinkForwardKinematics_contDiff,
    ⟨twoLinkTaskCase1_contDiff, twoLinkTaskCase2_contDiff, twoLinkTaskCase3_contDiff⟩,
    twoLinkForwardKinematics_init, hsin_init,
    twoLinkTask_cond1_init.1, twoLinkTask_cond1_init.2.1, twoLinkTask_cond1_init.2.2,
    fun q η ωHat hq ↦ ⟨fun hfq ↦ twoLinkTaskCase1_cond2_nonempty hfq hq η ωHat _ _ _ _ _,
      twoLinkTaskCase2_cond2_nonempty hq η ωHat _ _ _ _ _,
      twoLinkTaskCase3_cond2_nonempty hq η ωHat _ _ _ _ _⟩⟩

end Papers.arxiv_2309_04839
