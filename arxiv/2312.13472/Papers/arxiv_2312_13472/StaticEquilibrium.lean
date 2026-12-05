module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Zheng, "Task Planning for Multiple
   Item Insertion using ADMM", arXiv:2312.13472 (v1, 2023-12-20),
   https://arxiv.org/abs/2312.13472. Original paper copyright (c) 2023 Gavin Zheng, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2312_13472.AdmmSplitting
public import Papers.arxiv_2312_13472.ItemGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Static Equilibrium, Upright Robustness, and Weighted Pose Objectives

This module formalizes under standard Lean axioms the planar rigid-body static force and moment
equilibrium constraints, the upright orientation robustness implication and its exact mixed-binary
Big-$M$ linearization, and the metric-weighted translational and rotational pose-tracking objective
for multi-item shelf insertion presented in Gavin Zheng, *Task Planning for Multiple Item Insertion
using ADMM*, `arXiv:2312.13472v1`.

## Main declarations

* `Papers.arxiv_2312_13472.planarCross`, `Papers.arxiv_2312_13472.planarCrossBilin`:
  2D scalar cross product (planar torque about the item centroid), bilinearity, Cauchy–Schwarz and
  Lagrange norm identities, collinearity characterization, determinant scaling
  `planarCross_toEuclideanCLM`, and `SO(2)` invariance
  (`IsProperRotation.planarCross_toEuclideanCLM`, `planarCross_rotMat`).
* `Papers.arxiv_2312_13472.itemTotalForce`, `Papers.arxiv_2312_13472.itemTotalMoment`,
  `Papers.arxiv_2312_13472.IsItemStaticEquilibrium`,
  `Papers.arxiv_2312_13472.IsShelfStaticEquilibrium`,
  `Papers.arxiv_2312_13472.IsSingleEnvEquilibrium`,
  `Papers.arxiv_2312_13472.IsActionReaction`:
  per-item and multi-item force and moment equilibrium with directed pairwise contact forces and
  multi-point or single-point ground/wall contacts, linearity and convexity of force balance,
  bilinearity and joint non-convexity of moment balance (`not_convex_planarCross_eq_zero_set`),
  Newton action–reaction cancellation (`sum_envForce_eq_sum_grav_of_actionReaction`), and upright
  floor-supported equilibrium (`isSingleEnvEquilibrium_upright_floor`).
* `Papers.arxiv_2312_13472.contactActivitySum`, `Papers.arxiv_2312_13472.IsUprightRobust`,
  `Papers.arxiv_2312_13472.IsUprightRobustLinear`:
  upright orientation robustness implication, binary zero-or-one-lower-bound dichotomy, exact
  Big-$M$ MILP equivalence (`isUprightRobust_iff_isUprightRobustLinear`), joint convexity of the
  linearized constraints (`convexOn_uprightRobustUpper`, `convexOn_uprightRobustLower`), and an
  explicit precarious tilted-square equilibrium witness (`precarious_tilted_square_witness`)
  excluded by `IsUprightRobust`.
* `Papers.arxiv_2312_13472.matrixWeightedNormSq`,
  `Papers.arxiv_2312_13472.itemStepPoseCost`,
  `Papers.arxiv_2312_13472.stepPrevPose`,
  `Papers.arxiv_2312_13472.totalInsertionCost`:
  trace-weighted rotational Frobenius seminorm, column decomposition into `metricNormSq`,
  positive-semidefinite nonnegativity, positive-definite zero characterization, exact `SO(2)`
  trigonometric trace identities (`rotMat_sub_mul_transpose_self`,
  `matrixWeightedNormSq_rotMat_sub`, `matrixWeightedNormSq_rotMat_sub_eq_sin_sq`), joint convexity
  of single-step and multi-step pose objectives, and zero-disturbance characterization
  (`totalInsertionCost_eq_zero_iff`).

## Source correspondence

* Section III-B (`sect_task_planning.tex`, lines 38–50), Equation (6): planar moment operator
  (`planarCross`, `planarCross_toEuclideanCLM`, `planarCross_rotMat`) and static force and moment
  equilibrium (`IsItemStaticEquilibrium`, `IsShelfStaticEquilibrium`, `IsSingleEnvEquilibrium`,
  `sum_envForce_eq_sum_grav_of_actionReaction`, `isSingleEnvEquilibrium_upright_floor`).
* Section III-B (`sect_task_planning.tex`, lines 51–57), Equation (7): upright robustness
  implication (`contactActivitySum`, `IsUprightRobust`), exact Big-$M$ MILP linearization over
  upright angles `[-(π / 2), π / 2]` (`IsUprightRobustLinear`,
  `isUprightRobust_iff_isUprightRobustLinear`), and exclusion of precarious single-corner tilted
  balance (`precarious_tilted_square_witness`).
* Section III-C (`sect_task_planning.tex`, lines 59–62): weighted translational and rotational pose
  penalties (`matrixWeightedNormSq`, `matrixWeightedNormSq_rotMat_sub`, `itemStepPoseCost`,
  `totalInsertionCost`, `totalInsertionCost_nonneg`, `totalInsertionCost_eq_zero_iff`,
  `convexOn_totalInsertionCost`) and non-convexity of the bilinear torque constraint
  (`not_convex_planarCross_eq_zero_set`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13472

open Matrix
open scoped InnerProductSpace

/-! ### Section 1: Planar Scalar Cross Product and `SO(2)` Moment Invariance -/

/-- Planar scalar cross product `r 0 * f 1 - r 1 * f 0` representing the 2D moment (torque)
generated by force vector `f` acting at lever-arm offset `r` from the item center of mass. -/
def planarCross (r f : EuclideanSpace ℝ (Fin 2)) : ℝ := r 0 * f 1 - r 1 * f 0
theorem planarCross_def (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross r f = r 0 * f 1 - r 1 * f 0 := rfl

@[simp, grind =] theorem planarCross_planarVec (rx ry fx fy : ℝ) :
    planarCross (planarVec rx ry) (planarVec fx fy) = rx * fy - ry * fx := by
  rw [planarCross_def, planarVec_apply_zero, planarVec_apply_one, planarVec_apply_zero,
    planarVec_apply_one]
@[simp, grind =] theorem planarCross_zero_left (f : EuclideanSpace ℝ (Fin 2)) :
    planarCross 0 f = 0 := by simp [planarCross_def]
@[simp, grind =] theorem planarCross_zero_right (r : EuclideanSpace ℝ (Fin 2)) :
    planarCross r 0 = 0 := by simp [planarCross_def]
@[simp, grind =] theorem planarCross_self (v : EuclideanSpace ℝ (Fin 2)) :
    planarCross v v = 0 := by rw [planarCross_def]; ring

/-- Skew-symmetry (anticommutativity) of the planar scalar cross product. -/
theorem planarCross_anticomm (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross f r = -planarCross r f := by rw [planarCross_def, planarCross_def]; ring

@[simp, grind =] theorem planarCross_neg_left (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (-r) f = -planarCross r f := by simp only [planarCross_def, PiLp.neg_apply]; ring
@[simp, grind =] theorem planarCross_neg_right (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross r (-f) = -planarCross r f := by simp only [planarCross_def, PiLp.neg_apply]; ring

theorem planarCross_add_left (r₁ r₂ f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (r₁ + r₂) f = planarCross r₁ f + planarCross r₂ f := by
  simp only [planarCross_def, PiLp.add_apply]; ring
theorem planarCross_add_right (r f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross r (f₁ + f₂) = planarCross r f₁ + planarCross r f₂ := by
  simp only [planarCross_def, PiLp.add_apply]; ring
theorem planarCross_sub_left (r₁ r₂ f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (r₁ - r₂) f = planarCross r₁ f - planarCross r₂ f := by
  simp only [planarCross_def, PiLp.sub_apply]; ring
theorem planarCross_sub_right (r f₁ f₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross r (f₁ - f₂) = planarCross r f₁ - planarCross r f₂ := by
  simp only [planarCross_def, PiLp.sub_apply]; ring

@[simp, grind =] theorem planarCross_smul_left (c : ℝ) (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (c • r) f = c * planarCross r f := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem planarCross_smul_right (c : ℝ) (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross r (c • f) = c * planarCross r f := by
  simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Collinear left scalar multiple produces zero planar torque. -/
theorem planarCross_smul_self_left (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (c • v) v = 0 := by rw [planarCross_smul_left, planarCross_self, mul_zero]

/-- Collinear right scalar multiple produces zero planar torque. -/
theorem planarCross_smul_self_right (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarCross v (c • v) = 0 := by rw [planarCross_smul_right, planarCross_self, mul_zero]

/-- Bundled `ℝ`-bilinear map representation of `planarCross`. -/
noncomputable def planarCrossBilin :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun r :=
    { toFun := fun f ↦ planarCross r f
      map_add' := planarCross_add_right r
      map_smul' := fun c f ↦ by simp }
  map_add' r₁ r₂ := by ext f; exact planarCross_add_left r₁ r₂ f
  map_smul' c r := by ext f; simp
theorem planarCrossBilin_def (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCrossBilin r f = planarCross r f := rfl
@[simp, grind =] theorem planarCrossBilin_apply (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCrossBilin r f = planarCross r f := rfl

theorem planarCross_sum_left {ι : Type*} (s : Finset ι) (r : ι → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (∑ k ∈ s, r k) f = ∑ k ∈ s, planarCross (r k) f :=
  map_sum (planarCrossBilin.flip f) r s

theorem planarCross_sum_right {ι : Type*} (s : Finset ι) (r : EuclideanSpace ℝ (Fin 2))
    (f : ι → EuclideanSpace ℝ (Fin 2)) :
    planarCross r (∑ k ∈ s, f k) = ∑ k ∈ s, planarCross r (f k) :=
  map_sum (planarCrossBilin r) f s

/-- Geometric representation of `planarCross r f` as the inner product of `r` rotated by `π / 2`
with `f`. -/
theorem planarCross_eq_inner_rotMat_pi_div_two (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross r f =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat (Real.pi / 2)) r, f⟫_ℝ := by
  conv_lhs => rw [eq_planarVec r, eq_planarVec f]
  conv_rhs => rw [eq_planarVec r, eq_planarVec f]
  rw [toEuclideanCLM_planarVec, inner_planarVec, planarCross_planarVec, rotMat_zero_zero,
    rotMat_zero_one, rotMat_one_zero, rotMat_one_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Sharp Cauchy–Schwarz bound `|planarCross r f| ≤ ‖r‖ * ‖f‖` for planar torque. -/
theorem abs_planarCross_le_norm_mul_norm (r f : EuclideanSpace ℝ (Fin 2)) :
    |planarCross r f| ≤ ‖r‖ * ‖f‖ := by
  rw [planarCross_eq_inner_rotMat_pi_div_two]
  calc
    |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat (Real.pi / 2)) r, f⟫_ℝ| ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat (Real.pi / 2)) r‖ * ‖f‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖r‖ * ‖f‖ := by rw [norm_toEuclideanCLM_rotMat]

/-- Planar Lagrange identity `⟪r, f⟫_ℝ ^ 2 + planarCross r f ^ 2 = ‖r‖ ^ 2 * ‖f‖ ^ 2`. -/
theorem inner_sq_add_planarCross_sq (r f : EuclideanSpace ℝ (Fin 2)) :
    ⟪r, f⟫_ℝ ^ 2 + planarCross r f ^ 2 = ‖r‖ ^ 2 * ‖f‖ ^ 2 := by
  conv_lhs => rw [eq_planarVec r, eq_planarVec f]
  conv_rhs => rw [eq_planarVec r, eq_planarVec f]
  rw [inner_planarVec, planarCross_planarVec, norm_sq_planarVec, norm_sq_planarVec]
  ring

/-- For a nonzero lever-arm vector `r`, the planar torque `planarCross r f` vanishes if and only if
`f` is a scalar multiple of `r` (the line of action passes through the center of mass). -/
theorem planarCross_eq_zero_iff_exists_smul_of_ne_zero {r f : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) : planarCross r f = 0 ↔ ∃ c : ℝ, f = c • r := by
  refine ⟨fun hcross ↦ ?_, ?_⟩
  · rw [planarCross_def] at hcross
    by_cases hr0 : r 0 ≠ 0
    · refine ⟨f 0 / r 0, ?_⟩
      rw [eq_planarVec f, eq_planarVec r, planarVec_smul, planarVec_inj]
      refine ⟨(div_mul_cancel₀ (f 0) hr0).symm, ?_⟩
      apply mul_left_cancel₀ hr0
      calc
        r 0 * f 1 = r 1 * f 0 := sub_eq_zero.mp hcross
        _ = r 0 * (f 0 / r 0 * r 1) := by field_simp [hr0]
    · push Not at hr0
      have hr1 : r 1 ≠ 0 := fun hr1 ↦ hr (by rw [eq_planarVec r, hr0, hr1, planarVec_zero_zero])
      rw [hr0, zero_mul, zero_sub, neg_eq_zero] at hcross
      have hf0 : f 0 = 0 := (mul_eq_zero.mp hcross).resolve_left hr1
      refine ⟨f 1 / r 1, ?_⟩
      rw [eq_planarVec f, eq_planarVec r, planarVec_smul, planarVec_inj]
      exact ⟨by simp [hr0, hf0], (div_mul_cancel₀ (f 1) hr1).symm⟩
  · rintro ⟨c, rfl⟩
    exact planarCross_smul_self_right c r

/-- **Determinant scaling law for 2D torque**: applying any `2 × 2` linear transformation `A` to
both lever arm `r` and force `f` scales `planarCross r f` by `A.det`. -/
theorem planarCross_toEuclideanCLM (A : Matrix (Fin 2) (Fin 2) ℝ)
    (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (Matrix.toEuclideanCLM (𝕜 := ℝ) A r)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A f) = A.det * planarCross r f := by
  conv_lhs => rw [eq_planarVec r, eq_planarVec f]
  rw [toEuclideanCLM_planarVec, toEuclideanCLM_planarVec, planarCross_planarVec,
    Matrix.det_fin_two, planarCross_def]
  ring

/-- **Exact `SO(2)` invariance of planar torque**: every proper rotation `R` (`IsProperRotation R`)
preserves `planarCross`. -/
theorem IsProperRotation.planarCross_toEuclideanCLM {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : IsProperRotation R) (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (Matrix.toEuclideanCLM (𝕜 := ℝ) R r)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) R f) = planarCross r f := by
  rw [Papers.arxiv_2312_13472.planarCross_toEuclideanCLM, (isProperRotation_iff.mp hR).2,
    one_mul]

/-- Rotating both the lever arm and force vector by `rotMat θ` leaves the planar torque unchanged.
-/
theorem planarCross_rotMat (θ : ℝ) (r f : EuclideanSpace ℝ (Fin 2)) :
    planarCross (Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat θ) r)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat θ) f) = planarCross r f :=
  (isProperRotation_rotMat θ).planarCross_toEuclideanCLM r f

/-- World-to-body torque equivalence: for a contact point `itemVertex x R rBody` on an item with
centroid `x` and proper rotation `R`, the world-frame moment about `x` equals the body-frame moment
`planarCross rBody (Rᵀ fWorld)`. -/
theorem IsProperRotation.planarCross_itemVertex_sub {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : IsProperRotation R) (x rBody fWorld : EuclideanSpace ℝ (Fin 2)) :
    planarCross (itemVertex x R rBody - x) fWorld =
      planarCross rBody (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ fWorld) := by
  rw [itemVertex_def, add_sub_cancel_left]
  have hinv : Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) R rBody) = rBody := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ * Matrix.toEuclideanCLM (𝕜 := ℝ) R) rBody = rBody
    rw [← map_mul, (isProperRotation_iff.mp hR).1, map_one]; rfl
  conv_rhs => rw [← hinv]
  exact (hR.transpose.planarCross_toEuclideanCLM _ _).symm

/-! ### Section 2: Static Force and Moment Equilibrium -/

/-- Total external contact force acting on item `i`, summing directed pairwise inter-item contact
forces `fOut i j + fIn i j` over `j : Fin N` and environment (ground/wall) contact forces
`fEnv i g` over `g : Fin m_g`. -/
def itemTotalForce {N m_g : ℕ} (fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  (∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g
theorem itemTotalForce_def {N m_g : ℕ} (fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    itemTotalForce fOut fIn fEnv i =
      (∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g := rfl

/-- Total planar moment (torque) about the center of mass of item `i`, summing moments from
outgoing-indexed pairwise contacts, incoming-indexed pairwise contacts, and environment contacts. -/
def itemTotalMoment {N m_g : ℕ} (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N) : ℝ :=
  (∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
    (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
    (∑ g : Fin m_g, planarCross (rEnv i g) (fEnv i g))
theorem itemTotalMoment_def {N m_g : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    itemTotalMoment rOut fOut rIn fIn rEnv fEnv i =
      (∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
        (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
        (∑ g : Fin m_g, planarCross (rEnv i g) (fEnv i g)) := rfl

/-- Static force and moment equilibrium for a single item `i : Fin N` with pairwise contact forces
`fOut`, `fIn` at lever arms `rOut`, `rIn`, multi-point ground/wall contact forces `fEnv` at lever
arms `rEnv`, and item gravity balance target `grav i`. -/
def IsItemStaticEquilibrium {N m_g : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))
    (grav : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) : Prop :=
  ((∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g = grav i) ∧
    ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
      (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
      (∑ g : Fin m_g, planarCross (rEnv i g) (fEnv i g)) = 0)
theorem isItemStaticEquilibrium_def {N m_g : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))
    (grav : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i =
      (((∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g = grav i) ∧
        ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
          (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
          (∑ g : Fin m_g, planarCross (rEnv i g) (fEnv i g)) = 0)) := rfl
@[simp, grind =] theorem isItemStaticEquilibrium_iff {N m_g : ℕ}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)}
    {grav : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} :
    IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i ↔
      ((∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g = grav i) ∧
        ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
          (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
          (∑ g : Fin m_g, planarCross (rEnv i g) (fEnv i g)) = 0) := Iff.rfl

theorem isItemStaticEquilibrium_iff_totalForce_totalMoment {N m_g : ℕ}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)}
    {grav : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} :
    IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i ↔
      itemTotalForce fOut fIn fEnv i = grav i ∧
        itemTotalMoment rOut fOut rIn fIn rEnv fEnv i = 0 := Iff.rfl

/-- Multi-item static equilibrium requiring `IsItemStaticEquilibrium` for every item `i : Fin N`. -/
def IsShelfStaticEquilibrium {N m_g : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))
    (grav : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin N, IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i
theorem isShelfStaticEquilibrium_def {N m_g : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))
    (grav : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsShelfStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav =
      ∀ i : Fin N, IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i := rfl
@[simp, grind =] theorem isShelfStaticEquilibrium_iff {N m_g : ℕ}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)}
    {grav : Fin N → EuclideanSpace ℝ (Fin 2)} :
    IsShelfStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav ↔
      ∀ i : Fin N, IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i := Iff.rfl

/-- Single-environment-contact static equilibrium (`m_g = 1`), where each item `i` experiences a
single net ground/wall contact force `fGround i` at moment arm `rGround i`. -/
def IsSingleEnvEquilibrium {N : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rGround fGround grav : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin N,
    ((∑ j : Fin N, (fOut i j + fIn i j)) + fGround i = grav i) ∧
      ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
        (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
        planarCross (rGround i) (fGround i) = 0)
theorem isSingleEnvEquilibrium_def {N : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rGround fGround grav : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsSingleEnvEquilibrium rOut fOut rIn fIn rGround fGround grav =
      ∀ i : Fin N,
        ((∑ j : Fin N, (fOut i j + fIn i j)) + fGround i = grav i) ∧
          ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
            (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
            planarCross (rGround i) (fGround i) = 0) := rfl
@[simp, grind =] theorem isSingleEnvEquilibrium_iff {N : ℕ}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rGround fGround grav : Fin N → EuclideanSpace ℝ (Fin 2)} :
    IsSingleEnvEquilibrium rOut fOut rIn fIn rGround fGround grav ↔
      ∀ i : Fin N,
        ((∑ j : Fin N, (fOut i j + fIn i j)) + fGround i = grav i) ∧
          ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
            (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
            planarCross (rGround i) (fGround i) = 0) := Iff.rfl

/-- Equivalence between `IsSingleEnvEquilibrium` and `IsShelfStaticEquilibrium` at `m_g = 1`. -/
theorem isSingleEnvEquilibrium_iff_isShelfStaticEquilibrium {N : ℕ}
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rGround fGround grav : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsSingleEnvEquilibrium rOut fOut rIn fIn rGround fGround grav ↔
      IsShelfStaticEquilibrium (m_g := 1) rOut fOut rIn fIn
        (fun i _ ↦ rGround i) (fun i _ ↦ fGround i) grav := by
  simp [isSingleEnvEquilibrium_iff, isShelfStaticEquilibrium_iff]

/-- Bundled `ℝ`-linear map sending `(fOut, fIn, fEnv)` to `itemTotalForce fOut fIn fEnv i`,
certifying that translational force equilibrium belongs to the linear/convex constraint block. -/
noncomputable def itemTotalForceLinearMap (N m_g : ℕ) (i : Fin N) :
    ((Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := itemTotalForce p.1 p.2.1 p.2.2 i
  map_add' p q := by
    simp only [itemTotalForce_def, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    simp_rw [Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [itemTotalForce_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    simp_rw [← smul_add, ← Finset.smul_sum]
    rw [← smul_add]

theorem itemTotalForceLinearMap_def (N m_g : ℕ) (i : Fin N)
    (p : (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) :
    itemTotalForceLinearMap N m_g i p = itemTotalForce p.1 p.2.1 p.2.2 i := rfl

@[simp, grind =]
theorem itemTotalForceLinearMap_apply (N m_g : ℕ) (i : Fin N)
    (p : (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) :
    itemTotalForceLinearMap N m_g i p = itemTotalForce p.1 p.2.1 p.2.2 i := rfl

/-- The set of contact force assignments `(fOut, fIn, fEnv)` satisfying force equilibrium across all
items is convex. -/
theorem convex_forceEquilibriumSet {N m_g : ℕ} (grav : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ
      {p : (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
          (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
          (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) |
        ∀ i : Fin N, itemTotalForce p.1 p.2.1 p.2.2 i = grav i} := by
  intro p hp q hq a b ha hb hab i
  have hlin := (itemTotalForceLinearMap N m_g i).map_add (a • p) (b • q)
  rw [map_smul, map_smul, itemTotalForceLinearMap_apply, itemTotalForceLinearMap_apply] at hlin
  simpa [hp i, hq i, ← add_smul, hab] using hlin

/-- For fixed lever arms `(rOut, rIn, rEnv)`, the total planar moment on item `i` is `ℝ`-linear in
the contact forces `(fOut, fIn, fEnv)`. -/
noncomputable def itemTotalMomentLinearInForce {N m_g : ℕ}
    (rOut rIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    ((Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ] ℝ where
  toFun p := itemTotalMoment rOut p.1 rIn p.2.1 rEnv p.2.2 i
  map_add' p q := by
    simp only [itemTotalMoment_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      planarCross_add_right, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    simp only [itemTotalMoment_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      planarCross_smul_right, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem itemTotalMomentLinearInForce_def {N m_g : ℕ}
    (rOut rIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N)
    (p : (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) :
    itemTotalMomentLinearInForce rOut rIn rEnv i p =
      itemTotalMoment rOut p.1 rIn p.2.1 rEnv p.2.2 i := rfl

/-- For fixed contact forces `(fOut, fIn, fEnv)`, the total planar moment on item `i` is `ℝ`-linear
in the lever arms `(rOut, rIn, rEnv)`. -/
noncomputable def itemTotalMomentLinearInArm {N m_g : ℕ}
    (fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    ((Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ] ℝ where
  toFun p := itemTotalMoment p.1 fOut p.2.1 fIn p.2.2 fEnv i
  map_add' p q := by
    simp only [itemTotalMoment_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      planarCross_add_left, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    simp only [itemTotalMoment_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      planarCross_smul_left, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem itemTotalMomentLinearInArm_def {N m_g : ℕ}
    (fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)) (i : Fin N)
    (p : (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) ×
      (Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))) :
    itemTotalMomentLinearInArm fOut fIn fEnv i p =
      itemTotalMoment p.1 fOut p.2.1 fIn p.2.2 fEnv i := rfl

/-- **Joint non-convexity of bilinear moment balance**: the zero-torque locus
`{(r, f) | planarCross r f = 0}` is not convex, certifying that simultaneous optimization over
contact lever arms and contact forces introduces genuine non-convexity. -/
theorem not_convex_planarCross_eq_zero_set :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      planarCross p.1 p.2 = 0} := by
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (planarVec 1 0, planarVec 1 0)
  let p₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (planarVec 0 1, planarVec 0 (-1))
  have hp₁ : p₁ ∈ {p | planarCross p.1 p.2 = 0} := by simp [p₁]
  have hp₂ : p₂ ∈ {p | planarCross p.1 p.2 = 0} := by simp [p₂]
  have hmid := hconv hp₁ hp₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, p₁, p₂, Prod.smul_mk, Prod.mk_add_mk, planarVec_smul,
    planarVec_add, planarCross_planarVec] at hmid
  norm_num at hmid

/-- `SO(2)` frame invariance of `IsItemStaticEquilibrium` under simultaneous rotation of all forces,
moment arms, and gravity vectors by `R` (`IsProperRotation R`). -/
theorem IsProperRotation.isItemStaticEquilibrium_iff {N m_g : ℕ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsProperRotation R)
    (rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2))
    (rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2))
    (grav : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    IsItemStaticEquilibrium
      (fun a b ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (rOut a b))
      (fun a b ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (fOut a b))
      (fun a b ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (rIn a b))
      (fun a b ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (fIn a b))
      (fun a g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (rEnv a g))
      (fun a g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (fEnv a g))
      (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) R (grav a)) i ↔
      IsItemStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav i := by
  rw [Papers.arxiv_2312_13472.isItemStaticEquilibrium_iff,
    Papers.arxiv_2312_13472.isItemStaticEquilibrium_iff]
  simp_rw [hR.planarCross_toEuclideanCLM, ← map_add, ← map_sum, ← map_add]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h ↦ ?_, fun h ↦ congr_arg (Matrix.toEuclideanCLM (𝕜 := ℝ) R) h⟩
  have hTR := congr_arg (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ) h
  have hcancel : ∀ v : EuclideanSpace ℝ (Fin 2),
      Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) R v) = v := fun v ↦ by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ * Matrix.toEuclideanCLM (𝕜 := ℝ) R) v = v
    rw [← map_mul, (isProperRotation_iff.mp hR).1, map_one]; rfl
  simpa only [hcancel] using hTR

/-- Pairwise Newton action–reaction predicate `∀ i j, fOut i j + fIn j i = 0` for directed
inter-item contact forces. -/
def IsActionReaction {N : ℕ} (fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin N, fOut i j + fIn j i = 0

theorem isActionReaction_def {N : ℕ} (fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsActionReaction fOut fIn = ∀ i j : Fin N, fOut i j + fIn j i = 0 := rfl

@[simp, grind =]
theorem isActionReaction_iff {N : ℕ} {fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)} :
    IsActionReaction fOut fIn ↔ ∀ i j : Fin N, fOut i j + fIn j i = 0 := Iff.rfl

/-- **Pairwise inter-item force cancellation**: if inter-item contact forces satisfy action–reaction
`∀ i j, fOut i j + fIn j i = 0`, their sum across all items and pairs vanishes identically. -/
theorem sum_interItemForces_eq_zero_of_actionReaction {N : ℕ}
    {fOut fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    (hAR : ∀ i j : Fin N, fOut i j + fIn j i = 0) :
    ∑ i : Fin N, ∑ j : Fin N, (fOut i j + fIn i j) = 0 := by
  calc
    ∑ i : Fin N, ∑ j : Fin N, (fOut i j + fIn i j)
      = (∑ i : Fin N, ∑ j : Fin N, fOut i j) + ∑ i : Fin N, ∑ j : Fin N, fIn i j := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin N, ∑ j : Fin N, fOut i j) + ∑ i : Fin N, ∑ j : Fin N, fIn j i := by
          rw [Finset.sum_comm (f := fun i j ↦ fIn i j)]
    _ = ∑ i : Fin N, ∑ j : Fin N, (fOut i j + fIn j i) := by simp_rw [← Finset.sum_add_distrib]
    _ = 0 := by simp [hAR]

/-- **Global support force balance**: under pairwise action–reaction `∀ i j, fOut i j + fIn j i = 0`
and multi-item static equilibrium `IsShelfStaticEquilibrium`, total environment (ground/wall)
reaction forces equal the sum of all item gravity targets. -/
theorem sum_envForce_eq_sum_grav_of_actionReaction {N m_g : ℕ}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)}
    {grav : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hAR : ∀ i j : Fin N, fOut i j + fIn j i = 0)
    (hEq : IsShelfStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav) :
    ∑ i : Fin N, ∑ g : Fin m_g, fEnv i g = ∑ i : Fin N, grav i := by
  calc
    ∑ i : Fin N, ∑ g : Fin m_g, fEnv i g
      = (∑ i : Fin N, ∑ j : Fin N, (fOut i j + fIn i j)) +
          ∑ i : Fin N, ∑ g : Fin m_g, fEnv i g := by
          rw [sum_interItemForces_eq_zero_of_actionReaction hAR, zero_add]
    _ = ∑ i : Fin N, ((∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ i : Fin N, grav i := Finset.sum_congr rfl fun i _ ↦ (hEq i).1

/-- Single-ground-contact specialization of global support force balance under action–reaction. -/
theorem sum_groundForce_eq_sum_grav_of_actionReaction {N : ℕ}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rGround fGround grav : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hAR : ∀ i j : Fin N, fOut i j + fIn j i = 0)
    (hEq : IsSingleEnvEquilibrium rOut fOut rIn fIn rGround fGround grav) :
    ∑ i : Fin N, fGround i = ∑ i : Fin N, grav i := by
  have hShelf := (isSingleEnvEquilibrium_iff_isShelfStaticEquilibrium
    rOut fOut rIn fIn rGround fGround grav).mp hEq
  simpa using sum_envForce_eq_sum_grav_of_actionReaction hAR hShelf

/-- **Global external moment balance about the world origin**: when inter-item contacts obey
action–reaction `fOut i j + fIn j i = 0` at shared world contact points
`x i + rOut i j = x j + rIn j i`, `IsShelfStaticEquilibrium` implies that total world-origin moment
of all environment forces equals total world-origin gravitational moment. -/
theorem sum_worldOriginMoment_eq_of_actionReaction {N m_g : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin 2)}
    {rOut fOut rIn fIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)}
    {rEnv fEnv : Fin N → Fin m_g → EuclideanSpace ℝ (Fin 2)}
    {grav : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hAR : ∀ i j : Fin N, fOut i j + fIn j i = 0)
    (hPt : ∀ i j : Fin N, x i + rOut i j = x j + rIn j i)
    (hEq : IsShelfStaticEquilibrium rOut fOut rIn fIn rEnv fEnv grav) :
    ∑ i : Fin N, ∑ g : Fin m_g, planarCross (x i + rEnv i g) (fEnv i g) =
      ∑ i : Fin N, planarCross (x i) (grav i) := by
  have hPairWorld :
      ∑ i : Fin N, ∑ j : Fin N,
        (planarCross (x i + rOut i j) (fOut i j) +
          planarCross (x i + rIn i j) (fIn i j)) = 0 := by
    calc
      ∑ i : Fin N, ∑ j : Fin N,
          (planarCross (x i + rOut i j) (fOut i j) + planarCross (x i + rIn i j) (fIn i j))
        = (∑ i : Fin N, ∑ j : Fin N, planarCross (x i + rOut i j) (fOut i j)) +
            ∑ i : Fin N, ∑ j : Fin N, planarCross (x j + rIn j i) (fIn j i) := by
            simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_comm (f := fun i j ↦ planarCross (x i + rIn i j) (fIn i j))]
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (planarCross (x i + rOut i j) (fOut i j) + planarCross (x j + rIn j i) (fIn j i)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N, planarCross (x i + rOut i j) (fOut i j + fIn j i) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hPt i j, ← planarCross_add_right]
      _ = 0 := by simp [hAR]
  have hItem : ∀ i : Fin N,
      (∑ j : Fin N, (planarCross (x i + rOut i j) (fOut i j) +
        planarCross (x i + rIn i j) (fIn i j))) +
        ∑ g : Fin m_g, planarCross (x i + rEnv i g) (fEnv i g) =
        planarCross (x i) (grav i) := fun i ↦ by
    obtain ⟨hF, hM⟩ := hEq i
    have hsplit :
        (∑ j : Fin N, (planarCross (x i + rOut i j) (fOut i j) +
            planarCross (x i + rIn i j) (fIn i j))) +
          ∑ g : Fin m_g, planarCross (x i + rEnv i g) (fEnv i g) =
        planarCross (x i) ((∑ j : Fin N, (fOut i j + fIn i j)) + ∑ g : Fin m_g, fEnv i g) +
          ((∑ j : Fin N, planarCross (rOut i j) (fOut i j)) +
            (∑ j : Fin N, planarCross (rIn i j) (fIn i j)) +
            (∑ g : Fin m_g, planarCross (rEnv i g) (fEnv i g))) := by
      rw [planarCross_add_right, planarCross_sum_right, planarCross_sum_right]
      simp_rw [planarCross_add_left, planarCross_add_right, Finset.sum_add_distrib]
      ring
    rw [hsplit, hF, hM, add_zero]
  calc
    ∑ i : Fin N, ∑ g : Fin m_g, planarCross (x i + rEnv i g) (fEnv i g)
      = (∑ i : Fin N, ∑ j : Fin N,
          (planarCross (x i + rOut i j) (fOut i j) + planarCross (x i + rIn i j) (fIn i j))) +
          ∑ i : Fin N, ∑ g : Fin m_g, planarCross (x i + rEnv i g) (fEnv i g) := by
          rw [hPairWorld, zero_add]
    _ = ∑ i : Fin N,
          ((∑ j : Fin N, (planarCross (x i + rOut i j) (fOut i j) +
            planarCross (x i + rIn i j) (fIn i j))) +
            ∑ g : Fin m_g, planarCross (x i + rEnv i g) (fEnv i g)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ i : Fin N, planarCross (x i) (grav i) := Finset.sum_congr rfl fun i _ ↦ hItem i

/-- **Upright floor-supported equilibrium**: items with zero inter-item forces (`fOut = 0`,
`fIn = 0`) and vertical gravity target `grav i = planarVec 0 (-(mg i))` supported at their bottom
midpoint `rGround i = planarVec 0 (-(h i / 2))` by `fGround i = planarVec 0 (-(mg i))` satisfy
`IsSingleEnvEquilibrium` unconditionally. -/
theorem isSingleEnvEquilibrium_upright_floor {N : ℕ}
    (rOut rIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) (h mg : Fin N → ℝ) :
    IsSingleEnvEquilibrium rOut 0 rIn 0
      (fun i ↦ planarVec 0 (-(h i / 2)))
      (fun i ↦ planarVec 0 (-(mg i)))
      (fun i ↦ planarVec 0 (-(mg i))) := fun _ ↦ by simp

/-- Two-corner distributed floor-support equilibrium (`m_g = 2`): an upright rectangular item of
width `w i` and height `h i` supported equally at its two bottom corners `rectOffset (w i) (h i) 0`
and `rectOffset (w i) (h i) 1` satisfies `IsShelfStaticEquilibrium`. -/
theorem isShelfStaticEquilibrium_two_corner_floor {N : ℕ}
    (rOut rIn : Fin N → Fin N → EuclideanSpace ℝ (Fin 2)) (w h mg : Fin N → ℝ) :
    IsShelfStaticEquilibrium (m_g := 2) rOut 0 rIn 0
      (fun i ↦ ![rectOffset (w i) (h i) 0, rectOffset (w i) (h i) 1])
      (fun i ↦ ![planarVec 0 (-(mg i / 2)), planarVec 0 (-(mg i / 2))])
      (fun i ↦ planarVec 0 (-(mg i))) := by
  intro i
  rw [isItemStaticEquilibrium_iff]
  simp only [Pi.zero_apply, add_zero, Finset.sum_const_zero, zero_add, planarCross_zero_right,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, rectOffset_zero, rectOffset_one,
    planarVec_add, planarCross_planarVec]
  exact ⟨planarVec_inj.mpr ⟨by ring, by ring⟩, by ring⟩

/-! ### Section 3: Upright Robustness Constraint and Exact Big-$M$ MILP Linearization -/

/-- Total binary contact-activity indicator sum `(∑ j, (zPair i j + zPair j i)) + zGround i`
counting active pairwise and ground contacts incident on item `i`. -/
def contactActivitySum {N : ℕ} (zPair : Fin N → Fin N → ℝ) (zGround : Fin N → ℝ) (i : Fin N) :
    ℝ :=
  (∑ j : Fin N, (zPair i j + zPair j i)) + zGround i
theorem contactActivitySum_def {N : ℕ} (zPair : Fin N → Fin N → ℝ) (zGround : Fin N → ℝ)
    (i : Fin N) :
    contactActivitySum zPair zGround i = (∑ j : Fin N, (zPair i j + zPair j i)) + zGround i := rfl
@[simp, grind =] theorem contactActivitySum_zero {N : ℕ} (i : Fin N) :
    contactActivitySum (0 : Fin N → Fin N → ℝ) 0 i = 0 := by simp [contactActivitySum_def]

/-- Bundled `ℝ`-linear map sending `(zPair, zGround)` to `contactActivitySum zPair zGround i`. -/
def contactActivitySumLinearMap (N : ℕ) (i : Fin N) :
    ((Fin N → Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := contactActivitySum p.1 p.2 i
  map_add' p q := by
    simp only [contactActivitySum_def, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    simp_rw [add_add_add_comm, Finset.sum_add_distrib]; ring
  map_smul' c p := by
    simp only [contactActivitySum_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    simp_rw [← mul_add, ← Finset.mul_sum]; ring
theorem contactActivitySumLinearMap_def (N : ℕ) (i : Fin N)
    (p : (Fin N → Fin N → ℝ) × (Fin N → ℝ)) :
    contactActivitySumLinearMap N i p = contactActivitySum p.1 p.2 i := rfl
@[simp, grind =] theorem contactActivitySumLinearMap_apply (N : ℕ) (i : Fin N)
    (p : (Fin N → Fin N → ℝ) × (Fin N → ℝ)) :
    contactActivitySumLinearMap N i p = contactActivitySum p.1 p.2 i := rfl

/-- Nonnegativity of `contactActivitySum` when all pairwise and ground indicators are nonnegative.
-/
theorem contactActivitySum_nonneg {N : ℕ} {zPair : Fin N → Fin N → ℝ} {zGround : Fin N → ℝ}
    (hzPair : ∀ i j : Fin N, 0 ≤ zPair i j) (hzGround : ∀ i : Fin N, 0 ≤ zGround i) (i : Fin N) :
    0 ≤ contactActivitySum zPair zGround i := by
  rw [contactActivitySum_def]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg (hzPair i j) (hzPair j i)) (hzGround i)

/-- For nonnegative contact indicators, `contactActivitySum zPair zGround i = 0` holds if and only
if every incident pairwise indicator `zPair i j`, `zPair j i` and ground indicator `zGround i`
equals zero. -/
theorem contactActivitySum_eq_zero_iff_of_nonneg {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround : Fin N → ℝ} (hzPair : ∀ i j : Fin N, 0 ≤ zPair i j)
    (hzGround : ∀ i : Fin N, 0 ≤ zGround i) (i : Fin N) :
    contactActivitySum zPair zGround i = 0 ↔
      (∀ j : Fin N, zPair i j = 0 ∧ zPair j i = 0) ∧ zGround i = 0 := by
  rw [contactActivitySum_def]
  have hsum_nn : 0 ≤ ∑ j : Fin N, (zPair i j + zPair j i) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg (hzPair i j) (hzPair j i)
  have hg_nn : 0 ≤ zGround i := hzGround i
  constructor
  · intro h0
    have hsum0 : ∑ j : Fin N, (zPair i j + zPair j i) = 0 := by linarith
    have hg0 : zGround i = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ add_nonneg (hzPair i j) (hzPair j i))).mp hsum0
    refine ⟨fun j ↦ ?_, hg0⟩
    have hj := hall j (Finset.mem_univ j)
    exact ⟨by linarith [hzPair i j, hzPair j i], by linarith [hzPair i j, hzPair j i]⟩
  · rintro ⟨hp0, hg0⟩; simp [hp0, hg0]

/-- **Binary contact-activity dichotomy**: when all `zPair` and `zGround` indicators are binary,
`contactActivitySum zPair zGround i` is either `0` or at least `1`. -/
theorem contactActivitySum_eq_zero_or_one_le_of_isBinary {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround : Fin N → ℝ} (hzPair : ∀ i j : Fin N, Optimization.IsBinary (zPair i j))
    (hzGround : ∀ i : Fin N, Optimization.IsBinary (zGround i)) (i : Fin N) :
    contactActivitySum zPair zGround i = 0 ∨ 1 ≤ contactActivitySum zPair zGround i := by
  have hnnP : ∀ a b : Fin N, 0 ≤ zPair a b := fun a b ↦ (hzPair a b).nonneg
  have hnnG : ∀ a : Fin N, 0 ≤ zGround a := fun a ↦ (hzGround a).nonneg
  by_cases hzero : contactActivitySum zPair zGround i = 0
  · exact Or.inl hzero
  · right
    have hnot := mt (contactActivitySum_eq_zero_iff_of_nonneg hnnP hnnG i).mpr hzero
    rw [not_and_or] at hnot
    rcases hnot with hp | hg
    · push Not at hp
      obtain ⟨j₀, hj₀⟩ := hp
      have hterm1 : 1 ≤ zPair i j₀ + zPair j₀ i := by
        rcases Optimization.isBinary_iff _ |>.mp (hzPair i j₀) with hi0 | hi1
        · have hji_ne : zPair j₀ i ≠ 0 := hj₀ hi0
          rcases Optimization.isBinary_iff _ |>.mp (hzPair j₀ i) with hji0 | hji1
          · exact False.elim (hji_ne hji0)
          · linarith
        · linarith [hnnP j₀ i]
      have hle_sum : zPair i j₀ + zPair j₀ i ≤ ∑ j : Fin N, (zPair i j + zPair j i) :=
        Finset.single_le_sum (fun j _ ↦ add_nonneg (hnnP i j) (hnnP j i)) (Finset.mem_univ j₀)
      rw [contactActivitySum_def]; linarith [hnnG i]
    · rcases Optimization.isBinary_iff _ |>.mp (hzGround i) with hg0 | hg1
      · exact False.elim (hg hg0)
      · rw [contactActivitySum_def]
        have hsum_nn : 0 ≤ ∑ j : Fin N, (zPair i j + zPair j i) :=
          Finset.sum_nonneg fun j _ ↦ add_nonneg (hnnP i j) (hnnP j i)
        linarith

/-- Upright orientation robustness constraint requiring item angle `θ i = 0` whenever item `i` has
zero active incident contact flags (`contactActivitySum zPair zGround i = 0`). -/
def IsUprightRobust {N : ℕ} (zPair : Fin N → Fin N → ℝ) (zGround : Fin N → ℝ)
    (θ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, contactActivitySum zPair zGround i = 0 → θ i = 0
theorem isUprightRobust_def {N : ℕ} (zPair : Fin N → Fin N → ℝ) (zGround : Fin N → ℝ)
    (θ : Fin N → ℝ) :
    IsUprightRobust zPair zGround θ =
      ∀ i : Fin N, contactActivitySum zPair zGround i = 0 → θ i = 0 := rfl
@[simp, grind =] theorem isUprightRobust_iff {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround : Fin N → ℝ} {θ : Fin N → ℝ} :
    IsUprightRobust zPair zGround θ ↔
      ∀ i : Fin N, contactActivitySum zPair zGround i = 0 → θ i = 0 := Iff.rfl

/-- Under `IsUprightRobust`, any item with zero contact activity has identity rotation matrix
`rotMat (θ i) = 1`. -/
theorem IsUprightRobust.rotMat_eq_one {N : ℕ} {zPair : Fin N → Fin N → ℝ} {zGround θ : Fin N → ℝ}
    (hRob : IsUprightRobust zPair zGround θ) {i : Fin N}
    (hsum : contactActivitySum zPair zGround i = 0) : rotMat (θ i) = 1 := by
  rw [hRob i hsum, rotMat_zero]

/-- Big-$M$ linear inequality encoding of `IsUprightRobust` with upright angle bound `M = π / 2`:
`-(π / 2) * contactActivitySum ≤ θ i ≤ (π / 2) * contactActivitySum`. -/
noncomputable def IsUprightRobustLinear {N : ℕ} (zPair : Fin N → Fin N → ℝ)
    (zGround θ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N,
    -((Real.pi / 2) * contactActivitySum zPair zGround i) ≤ θ i ∧
      θ i ≤ (Real.pi / 2) * contactActivitySum zPair zGround i
theorem isUprightRobustLinear_def {N : ℕ} (zPair : Fin N → Fin N → ℝ) (zGround θ : Fin N → ℝ) :
    IsUprightRobustLinear zPair zGround θ =
      ∀ i : Fin N,
        -((Real.pi / 2) * contactActivitySum zPair zGround i) ≤ θ i ∧
          θ i ≤ (Real.pi / 2) * contactActivitySum zPair zGround i := rfl
@[simp, grind =] theorem isUprightRobustLinear_iff {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround θ : Fin N → ℝ} :
    IsUprightRobustLinear zPair zGround θ ↔
      ∀ i : Fin N,
        -((Real.pi / 2) * contactActivitySum zPair zGround i) ≤ θ i ∧
          θ i ≤ (Real.pi / 2) * contactActivitySum zPair zGround i := Iff.rfl

theorem isUprightRobustLinear_iff_abs_le {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround θ : Fin N → ℝ} :
    IsUprightRobustLinear zPair zGround θ ↔
      ∀ i : Fin N, |θ i| ≤ (Real.pi / 2) * contactActivitySum zPair zGround i := by
  rw [isUprightRobustLinear_iff]; exact forall_congr' fun _ ↦ abs_le.symm

/-- `IsUprightRobustLinear` implies `IsUprightRobust` unconditionally for arbitrary real arguments.
-/
theorem IsUprightRobustLinear.isUprightRobust {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround θ : Fin N → ℝ} (hLin : IsUprightRobustLinear zPair zGround θ) :
    IsUprightRobust zPair zGround θ := by
  intro i hsum
  obtain ⟨hlo, hhi⟩ := hLin i
  rw [hsum, mul_zero, neg_zero] at hlo
  rw [hsum, mul_zero] at hhi
  linarith

/-- **Exact Big-$M$ MILP linearization of upright robustness**: when item angles lie in the
right-side-up interval `[-(π / 2), π / 2]` and contact indicators `(zPair, zGround)` are binary,
the logical implication `IsUprightRobust` is equivalent to the two linear inequalities
`IsUprightRobustLinear`. -/
theorem isUprightRobust_iff_isUprightRobustLinear {N : ℕ} {zPair : Fin N → Fin N → ℝ}
    {zGround θ : Fin N → ℝ} (hθ : ∀ i : Fin N, θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hzPair : ∀ i j : Fin N, Optimization.IsBinary (zPair i j))
    (hzGround : ∀ i : Fin N, Optimization.IsBinary (zGround i)) :
    IsUprightRobust zPair zGround θ ↔ IsUprightRobustLinear zPair zGround θ := by
  refine ⟨fun hRob i ↦ ?_, IsUprightRobustLinear.isUprightRobust⟩
  rcases contactActivitySum_eq_zero_or_one_le_of_isBinary hzPair hzGround i with h0 | h1
  · rw [hRob i h0, h0, mul_zero, neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hθ_lo, hθ_hi⟩ := Set.mem_Icc.mp (hθ i)
    have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hbound : Real.pi / 2 ≤ (Real.pi / 2) * contactActivitySum zPair zGround i := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Joint convexity of the upper Big-$M$ robustness constraint function
`(θ, zPair, zGround) ↦ θ i - (π / 2) * contactActivitySum zPair zGround i`, placing it in the
mixed-integer convex (`fConv`) ADMM block. -/
theorem convexOn_uprightRobustUpper (N : ℕ) (i : Fin N) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × (Fin N → Fin N → ℝ) × (Fin N → ℝ) ↦
        p.1 i - (Real.pi / 2) * contactActivitySum p.2.1 p.2.2 i) := by
  let L : ((Fin N → ℝ) × (Fin N → Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.1 i - (Real.pi / 2) * contactActivitySum p.2.1 p.2.2 i
      map_add' := fun p q ↦ by
        have h := (contactActivitySumLinearMap N i).map_add p.2 q.2
        simp only [contactActivitySumLinearMap_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply] at *
        rw [h]; ring
      map_smul' := fun c p ↦ by
        have h := (contactActivitySumLinearMap N i).map_smul c p.2
        simp only [contactActivitySumLinearMap_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul] at *
        rw [h]; ring }
  exact L.convexOn convex_univ

/-- Joint convexity of the lower Big-$M$ robustness constraint function
`(θ, zPair, zGround) ↦ -θ i - (π / 2) * contactActivitySum zPair zGround i`, placing it in the
mixed-integer convex (`fConv`) ADMM block. -/
theorem convexOn_uprightRobustLower (N : ℕ) (i : Fin N) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × (Fin N → Fin N → ℝ) × (Fin N → ℝ) ↦
        -p.1 i - (Real.pi / 2) * contactActivitySum p.2.1 p.2.2 i) := by
  let L : ((Fin N → ℝ) × (Fin N → Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ -p.1 i - (Real.pi / 2) * contactActivitySum p.2.1 p.2.2 i
      map_add' := fun p q ↦ by
        have h := (contactActivitySumLinearMap N i).map_add p.2 q.2
        simp only [contactActivitySumLinearMap_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply] at *
        rw [h]; ring
      map_smul' := fun c p ↦ by
        have h := (contactActivitySumLinearMap N i).map_smul c p.2
        simp only [contactActivitySumLinearMap_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul] at *
        rw [h]; ring }
  exact L.convexOn convex_univ

/-- **Precarious tilted-balance exclusion witness**: a unit square item (`w = 1, h = 1`, `N = 1`)
tilted at `θ = π / 4 ∈ [-(π / 2), π / 2]` with `θ ≠ 0` satisfies `IsProperRotation`,
`IsRightSideUp`, shelf vertex containment inside `bookShelf 2 2`, and `IsSingleEnvEquilibrium` with
its rotated bottom corner `R (rectOffset 1 1 0) = planarVec 0 (-(√2 / 2))` located directly beneath
its center of mass under vertical gravity `planarVec 0 (-1)` and zero binary contact indicators,
yet violates `IsUprightRobust`. -/
theorem precarious_tilted_square_witness :
    let θ₀ : ℝ := Real.pi / 4
    let R : Matrix (Fin 2) (Fin 2) ℝ := rotMat θ₀
    let rCorner : EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) R (rectOffset 1 1 0)
    let zPair : Fin 1 → Fin 1 → ℝ := 0
    let zGround : Fin 1 → ℝ := 0
    θ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      θ₀ ≠ 0 ∧
      IsProperRotation R ∧
      IsRightSideUp R ∧
      VerticesInShelf 2 2 (rectVertex (planarVec 1 (Real.sqrt 2 / 2)) R 1 1) ∧
      rCorner = planarVec 0 (-(Real.sqrt 2 / 2)) ∧
      IsSingleEnvEquilibrium (N := 1) 0 0 0 0 (fun _ ↦ rCorner)
        (fun _ ↦ planarVec 0 (-1)) (fun _ ↦ planarVec 0 (-1)) ∧
      (∀ i j, Optimization.IsBinary (zPair i j)) ∧
      (∀ i, Optimization.IsBinary (zGround i)) ∧
      ¬ IsUprightRobust zPair zGround (fun _ ↦ θ₀) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_mem : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hθ_ne : Real.pi / 4 ≠ 0 := by linarith
  have hCorner :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat (Real.pi / 4)) (rectOffset 1 1 0) =
        planarVec 0 (-(Real.sqrt 2 / 2)) := by
    rw [rectOffset_zero, toEuclideanCLM_planarVec, rotMat_zero_zero, rotMat_zero_one,
      rotMat_one_zero, rotMat_one_one, Real.cos_pi_div_four, Real.sin_pi_div_four, planarVec_inj]
    exact ⟨by ring, by ring⟩
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt_le : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hShelf :
      VerticesInShelf 2 2
        (rectVertex (planarVec 1 (Real.sqrt 2 / 2)) (rotMat (Real.pi / 4)) 1 1) := by
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    rw [verticesInShelf_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hs2, rectVertex_def, rectOffset_zero, rectOffset_one,
      rectOffset_two, rectOffset_three, itemVertex_def, toEuclideanCLM_planarVec, rotMat_zero_zero,
      rotMat_zero_one, rotMat_one_zero, rotMat_one_one, Real.cos_pi_div_four,
      Real.sin_pi_div_four, planarVec_add, mem_bookShelf_iff, planarVec_apply_zero,
      planarVec_apply_one, Set.mem_Icc]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  refine ⟨hθ_mem, hθ_ne, isProperRotation_rotMat _,
    isRightSideUp_rotMat_iff.mpr (Real.cos_nonneg_of_mem_Icc hθ_mem), hShelf, hCorner, ?_,
    fun _ _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero, ?_⟩
  · intro i; rw [hCorner]; simp
  · intro hRob; exact hθ_ne (hRob 0 (contactActivitySum_zero 0))

/-! ### Section 4: Weighted Pose Tracking Objective and `SO(2)` Trigonometric Trace Identity -/

/-- Weighted quadratic matrix norm `‖ΔR‖_{Wθ}^2 = (ΔRᵀ * Wθ * ΔR).trace` measuring orientation
matrix deviation under weight matrix `Wθ`. -/
def matrixWeightedNormSq (Wθ ΔR : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (ΔRᵀ * Wθ * ΔR).trace
theorem matrixWeightedNormSq_def (Wθ ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq Wθ ΔR = (ΔRᵀ * Wθ * ΔR).trace := rfl

@[simp, grind =] theorem matrixWeightedNormSq_zero (Wθ : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq Wθ 0 = 0 := by simp [matrixWeightedNormSq_def]
@[simp, grind =] theorem matrixWeightedNormSq_zero_weight (ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq 0 ΔR = 0 := by simp [matrixWeightedNormSq_def]
@[simp, grind =] theorem matrixWeightedNormSq_neg (Wθ ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq Wθ (-ΔR) = matrixWeightedNormSq Wθ ΔR := by simp [matrixWeightedNormSq_def]

theorem matrixWeightedNormSq_sub_comm (Wθ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq Wθ (R₁ - R₂) = matrixWeightedNormSq Wθ (R₂ - R₁) := by
  rw [← neg_sub R₁ R₂, matrixWeightedNormSq_neg]
theorem matrixWeightedNormSq_smul_left (c : ℝ) (Wθ ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq (c • Wθ) ΔR = c * matrixWeightedNormSq Wθ ΔR := by
  simp [matrixWeightedNormSq_def]
theorem matrixWeightedNormSq_smul_right (Wθ : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq Wθ (c • ΔR) = c ^ 2 * matrixWeightedNormSq Wθ ΔR := by
  rw [matrixWeightedNormSq_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul, sq, matrixWeightedNormSq_def]

/-- Exact column-wise quadratic-form decomposition of `matrixWeightedNormSq Wθ ΔR` as the sum of
`metricNormSq Wθ` on the two columns of `ΔR`. -/
theorem matrixWeightedNormSq_eq_metricNormSq_cols (Wθ ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixWeightedNormSq Wθ ΔR =
      metricNormSq Wθ (planarVec (ΔR 0 0) (ΔR 1 0)) +
        metricNormSq Wθ (planarVec (ΔR 0 1) (ΔR 1 1)) := by
  rw [matrixWeightedNormSq_def, metricNormSq_def, metricNormSq_def, toEuclideanCLM_planarVec,
    toEuclideanCLM_planarVec, inner_planarVec, inner_planarVec]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  ring

/-- Nonnegativity of `matrixWeightedNormSq Wθ ΔR` for positive semidefinite `Wθ`. -/
theorem matrixWeightedNormSq_nonneg_of_posSemidef {Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : Wθ.PosSemidef) (ΔR : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ matrixWeightedNormSq Wθ ΔR := by
  rw [matrixWeightedNormSq_eq_metricNormSq_cols]
  exact add_nonneg (metricNormSq_nonneg_of_posSemidef hW _)
    (metricNormSq_nonneg_of_posSemidef hW _)

/-- Strict zero characterization `matrixWeightedNormSq Wθ ΔR = 0 ↔ ΔR = 0` for positive definite
`Wθ`. -/
theorem matrixWeightedNormSq_eq_zero_iff_of_posDef {Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : Wθ.PosDef) {ΔR : Matrix (Fin 2) (Fin 2) ℝ} :
    matrixWeightedNormSq Wθ ΔR = 0 ↔ ΔR = 0 := by
  rw [matrixWeightedNormSq_eq_metricNormSq_cols]
  have h0_nn := metricNormSq_nonneg_of_posSemidef hW.posSemidef (planarVec (ΔR 0 0) (ΔR 1 0))
  have h1_nn := metricNormSq_nonneg_of_posSemidef hW.posSemidef (planarVec (ΔR 0 1) (ΔR 1 1))
  constructor
  · intro hsum
    have hc0 : planarVec (ΔR 0 0) (ΔR 1 0) = 0 :=
      (metricNormSq_eq_zero_iff_of_posDef hW).mp (by linarith)
    have hc1 : planarVec (ΔR 0 1) (ΔR 1 1) = 0 :=
      (metricNormSq_eq_zero_iff_of_posDef hW).mp (by linarith)
    rw [← planarVec_zero_zero, planarVec_inj] at hc0 hc1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc0.1, hc0.2, hc1.1, hc1.2]
  · rintro rfl; simp

private theorem convex_quad_identity {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : G.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    a * metricNormSq G u + b * metricNormSq G v - metricNormSq G (a • u + b • v) =
      a * b * metricNormSq G (u - v) := by
  have h1 := metricNormSq_add_of_isSymm hSymm (a • u) (b • v)
  have h2 : metricNormSq G (u - v) =
      metricNormSq G u - 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G v, u⟫_ℝ + metricNormSq G v := by
    simpa [sub_eq_add_neg, map_neg, inner_neg_left, metricNormSq_neg] using
      metricNormSq_add_of_isSymm hSymm u (-v)
  rw [h1, h2, metricNormSq_smul_right, metricNormSq_smul_right, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  calc
    a * metricNormSq G u + b * metricNormSq G v -
        (a ^ 2 * metricNormSq G u +
          2 * (b * (a * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G v, u⟫_ℝ)) +
          b ^ 2 * metricNormSq G v)
      = a * (a + b) * metricNormSq G u + b * (a + b) * metricNormSq G v -
          (a ^ 2 * metricNormSq G u +
            2 * (b * (a * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G v, u⟫_ℝ)) +
            b ^ 2 * metricNormSq G v) := by rw [hab, mul_one, mul_one]
    _ = a * b *
          (metricNormSq G u - 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) G v, u⟫_ℝ +
            metricNormSq G v) := by ring

/-- Joint convexity of `u ↦ metricNormSq G u` on `EuclideanSpace ℝ (Fin n)` for positive
semidefinite `G`. -/
theorem convexOn_metricNormSq {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) :
    ConvexOn ℝ Set.univ (metricNormSq G) := by
  have hSymm : G.IsSymm := by simpa using hG.isHermitian
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := convex_quad_identity hSymm u v hab
  have hnn : 0 ≤ a * b * metricNormSq G (u - v) :=
    mul_nonneg (mul_nonneg ha hb) (metricNormSq_nonneg_of_posSemidef hG (u - v))
  linarith

/-- Convexity of the shifted translational quadratic penalty `x ↦ metricNormSq G (x - xRef)` for
positive semidefinite `G`. -/
theorem convexOn_metricNormSq_sub {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    (xRef : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ metricNormSq G (x - xRef)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have haff : a • x + b • y - xRef = a • (x - xRef) + b • (y - xRef) := by
    calc
      a • x + b • y - xRef = (a • x + b • y) - (a + b) • xRef := by rw [hab, one_smul]
      _ = a • (x - xRef) + b • (y - xRef) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [haff]
  exact (convexOn_metricNormSq hG).2 trivial trivial ha hb hab

/-- Joint convexity of `ΔR ↦ matrixWeightedNormSq Wθ ΔR` on `Matrix (Fin 2) (Fin 2) ℝ` for positive
semidefinite `Wθ`. -/
theorem convexOn_matrixWeightedNormSq {Wθ : Matrix (Fin 2) (Fin 2) ℝ} (hW : Wθ.PosSemidef) :
    ConvexOn ℝ Set.univ (matrixWeightedNormSq Wθ) := by
  refine ⟨convex_univ, fun R₁ _ R₂ _ a b ha hb hab ↦ ?_⟩
  simp only [matrixWeightedNormSq_eq_metricNormSq_cols, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hc0 : planarVec (a * R₁ 0 0 + b * R₂ 0 0) (a * R₁ 1 0 + b * R₂ 1 0) =
      a • planarVec (R₁ 0 0) (R₁ 1 0) + b • planarVec (R₂ 0 0) (R₂ 1 0) := by simp
  have hc1 : planarVec (a * R₁ 0 1 + b * R₂ 0 1) (a * R₁ 1 1 + b * R₂ 1 1) =
      a • planarVec (R₁ 0 1) (R₁ 1 1) + b • planarVec (R₂ 0 1) (R₂ 1 1) := by simp
  rw [hc0, hc1]
  have h0 := (convexOn_metricNormSq hW).2
    (x := planarVec (R₁ 0 0) (R₁ 1 0)) (y := planarVec (R₂ 0 0) (R₂ 1 0)) trivial trivial ha hb hab
  have h1 := (convexOn_metricNormSq hW).2
    (x := planarVec (R₁ 0 1) (R₁ 1 1)) (y := planarVec (R₂ 0 1) (R₂ 1 1)) trivial trivial ha hb hab
  simp only [smul_eq_mul] at h0 h1
  linarith

/-- Joint convexity of the shifted rotational quadratic penalty
`R ↦ matrixWeightedNormSq Wθ (R - RRef)` on `Matrix (Fin 2) (Fin 2) ℝ` for positive semidefinite
`Wθ`. -/
theorem convexOn_matrixWeightedNormSq_sub {Wθ : Matrix (Fin 2) (Fin 2) ℝ} (hW : Wθ.PosSemidef)
    (RRef : Matrix (Fin 2) (Fin 2) ℝ) :
    ConvexOn ℝ Set.univ
      (fun R : Matrix (Fin 2) (Fin 2) ℝ ↦ matrixWeightedNormSq Wθ (R - RRef)) := by
  refine ⟨convex_univ, fun R₁ _ R₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have haff : a • R₁ + b • R₂ - RRef = a • (R₁ - RRef) + b • (R₂ - RRef) := by
    calc
      a • R₁ + b • R₂ - RRef = (a • R₁ + b • R₂) - (a + b) • RRef := by rw [hab, one_smul]
      _ = a • (R₁ - RRef) + b • (R₂ - RRef) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [haff]
  exact (convexOn_matrixWeightedNormSq hW).2 trivial trivial ha hb hab

/-- Symmetrized planar rotation identity `rotMat φ + (rotMat φ)ᵀ = (2 * cos φ) • 1`. -/
theorem rotMat_add_transpose (φ : ℝ) :
    rotMat φ + (rotMat φ)ᵀ = (2 * Real.cos φ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Exact `SO(2)` chord Gram identity**: for any two angles `θ₁, θ₂ : ℝ`,
`(rotMat θ₁ - rotMat θ₂) * (rotMat θ₁ - rotMat θ₂)ᵀ = (2 * (1 - cos (θ₁ - θ₂))) • 1`. -/
theorem rotMat_sub_mul_transpose_self (θ₁ θ₂ : ℝ) :
    (rotMat θ₁ - rotMat θ₂) * (rotMat θ₁ - rotMat θ₂)ᵀ =
      (2 * (1 - Real.cos (θ₁ - θ₂))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h12 : rotMat θ₁ * (rotMat θ₂)ᵀ = rotMat (θ₁ - θ₂) := by
    rw [rotMat_transpose, ← rotMat_add, sub_eq_add_neg]
  have h21 : rotMat θ₂ * (rotMat θ₁)ᵀ = (rotMat (θ₁ - θ₂))ᵀ := by
    rw [rotMat_transpose, rotMat_transpose, ← rotMat_add]; congr 1; ring
  calc
    (rotMat θ₁ - rotMat θ₂) * (rotMat θ₁ - rotMat θ₂)ᵀ
      = rotMat θ₁ * (rotMat θ₁)ᵀ + rotMat θ₂ * (rotMat θ₂)ᵀ -
          (rotMat θ₁ * (rotMat θ₂)ᵀ + rotMat θ₂ * (rotMat θ₁)ᵀ) := by
          rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]; abel
    _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 -
          (rotMat (θ₁ - θ₂) + (rotMat (θ₁ - θ₂))ᵀ) := by
          rw [rotMat_mul_transpose_self, rotMat_mul_transpose_self, h12, h21]
    _ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (2 * Real.cos (θ₁ - θ₂)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [rotMat_add_transpose, two_smul]
    _ = (2 * (1 - Real.cos (θ₁ - θ₂))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [← sub_smul]; ring_nf

/-- **Exact `SO(2)` trigonometric trace identity**: for **every** `2 × 2` real weight matrix `Wθ`
(without any symmetry or diagonal restriction),
`matrixWeightedNormSq Wθ (rotMat θ₁ - rotMat θ₂) = 2 * (1 - cos (θ₁ - θ₂)) * Wθ.trace`. -/
theorem matrixWeightedNormSq_rotMat_sub (Wθ : Matrix (Fin 2) (Fin 2) ℝ) (θ₁ θ₂ : ℝ) :
    matrixWeightedNormSq Wθ (rotMat θ₁ - rotMat θ₂) =
      2 * (1 - Real.cos (θ₁ - θ₂)) * Wθ.trace := by
  rw [matrixWeightedNormSq_def, Matrix.trace_mul_comm ((rotMat θ₁ - rotMat θ₂)ᵀ * Wθ),
    ← Matrix.mul_assoc, rotMat_sub_mul_transpose_self, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- Half-angle sine-squared form of `matrixWeightedNormSq Wθ (rotMat θ₁ - rotMat θ₂)`:
`4 * sin ((θ₁ - θ₂) / 2) ^ 2 * Wθ.trace`. -/
theorem matrixWeightedNormSq_rotMat_sub_eq_sin_sq (Wθ : Matrix (Fin 2) (Fin 2) ℝ) (θ₁ θ₂ : ℝ) :
    matrixWeightedNormSq Wθ (rotMat θ₁ - rotMat θ₂) =
      4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Wθ.trace := by
  rw [matrixWeightedNormSq_rotMat_sub]
  have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have htwo : θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) := by ring
    conv_lhs => rw [htwo, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
  rw [hhalf]; ring

/-- Single-item single-step pose displacement cost penalizing both deviation from the initial stored
pose `(x₀, R₀)` and step-to-step movement from `(xPrev, RPrev)` under weights `(Wx, Wθ)`. -/
noncomputable def itemStepPoseCost (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (xPrev : EuclideanSpace ℝ (Fin 2)) (RPrev : Matrix (Fin 2) (Fin 2) ℝ)
    (xCur : EuclideanSpace ℝ (Fin 2)) (RCur : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  metricNormSq Wx (xCur - x₀) + matrixWeightedNormSq Wθ (RCur - R₀) +
    metricNormSq Wx (xCur - xPrev) + matrixWeightedNormSq Wθ (RCur - RPrev)
theorem itemStepPoseCost_def (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (xPrev : EuclideanSpace ℝ (Fin 2)) (RPrev : Matrix (Fin 2) (Fin 2) ℝ)
    (xCur : EuclideanSpace ℝ (Fin 2)) (RCur : Matrix (Fin 2) (Fin 2) ℝ) :
    itemStepPoseCost Wx Wθ x₀ R₀ xPrev RPrev xCur RCur =
      metricNormSq Wx (xCur - x₀) + matrixWeightedNormSq Wθ (RCur - R₀) +
        metricNormSq Wx (xCur - xPrev) + matrixWeightedNormSq Wθ (RCur - RPrev) := rfl
@[simp, grind =] theorem itemStepPoseCost_self (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    itemStepPoseCost Wx Wθ x₀ R₀ x₀ R₀ x₀ R₀ = 0 := by simp [itemStepPoseCost_def]

/-- Nonnegativity of `itemStepPoseCost` under positive semidefinite weights `Wx` and `Wθ`. -/
theorem itemStepPoseCost_nonneg {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosSemidef) (hWθ : Wθ.PosSemidef)
    (x₀ xPrev xCur : EuclideanSpace ℝ (Fin 2)) (R₀ RPrev RCur : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ itemStepPoseCost Wx Wθ x₀ R₀ xPrev RPrev xCur RCur := by
  rw [itemStepPoseCost_def]
  have h1 := metricNormSq_nonneg_of_posSemidef hWx (xCur - x₀)
  have h2 := matrixWeightedNormSq_nonneg_of_posSemidef hWθ (RCur - R₀)
  have h3 := metricNormSq_nonneg_of_posSemidef hWx (xCur - xPrev)
  have h4 := matrixWeightedNormSq_nonneg_of_posSemidef hWθ (RCur - RPrev)
  linarith

/-- Zero characterization of `itemStepPoseCost` under positive definite weights `Wx` and `Wθ`. -/
theorem itemStepPoseCost_eq_zero_iff {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosDef) (hWθ : Wθ.PosDef)
    {x₀ xPrev xCur : EuclideanSpace ℝ (Fin 2)} {R₀ RPrev RCur : Matrix (Fin 2) (Fin 2) ℝ} :
    itemStepPoseCost Wx Wθ x₀ R₀ xPrev RPrev xCur RCur = 0 ↔
      xCur = x₀ ∧ RCur = R₀ ∧ xCur = xPrev ∧ RCur = RPrev := by
  rw [itemStepPoseCost_def]
  have h1 := metricNormSq_nonneg_of_posSemidef hWx.posSemidef (xCur - x₀)
  have h2 := matrixWeightedNormSq_nonneg_of_posSemidef hWθ.posSemidef (RCur - R₀)
  have h3 := metricNormSq_nonneg_of_posSemidef hWx.posSemidef (xCur - xPrev)
  have h4 := matrixWeightedNormSq_nonneg_of_posSemidef hWθ.posSemidef (RCur - RPrev)
  constructor
  · intro h0
    exact ⟨sub_eq_zero.mp ((metricNormSq_eq_zero_iff_of_posDef hWx).mp (by linarith)),
      sub_eq_zero.mp ((matrixWeightedNormSq_eq_zero_iff_of_posDef hWθ).mp (by linarith)),
      sub_eq_zero.mp ((metricNormSq_eq_zero_iff_of_posDef hWx).mp (by linarith)),
      sub_eq_zero.mp ((matrixWeightedNormSq_eq_zero_iff_of_posDef hWθ).mp (by linarith))⟩
  · rintro ⟨rfl, rfl, hxp, hRp⟩; rw [← hxp, ← hRp]; simp

/-- Closed-form trigonometric expression for `itemStepPoseCost` when all three orientation matrices
lie in `SO(2)` as `rotMat θ₀`, `rotMat θPrev`, and `rotMat θCur`. -/
theorem itemStepPoseCost_rotMat (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ xPrev xCur : EuclideanSpace ℝ (Fin 2)) (θ₀ θPrev θCur : ℝ) :
    itemStepPoseCost Wx Wθ x₀ (rotMat θ₀) xPrev (rotMat θPrev) xCur (rotMat θCur) =
      metricNormSq Wx (xCur - x₀) + 2 * (1 - Real.cos (θCur - θ₀)) * Wθ.trace +
        metricNormSq Wx (xCur - xPrev) + 2 * (1 - Real.cos (θCur - θPrev)) * Wθ.trace := by
  rw [itemStepPoseCost_def, matrixWeightedNormSq_rotMat_sub, matrixWeightedNormSq_rotMat_sub]

/-- Joint convexity of `itemStepPoseCost` in `((xPrev, RPrev), (xCur, RCur))` for positive
semidefinite weight matrices `Wx` and `Wθ`. -/
theorem convexOn_itemStepPoseCost {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosSemidef) (hWθ : Wθ.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ConvexOn ℝ Set.univ
      (fun p : (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) ×
          (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) ↦
        itemStepPoseCost Wx Wθ x₀ R₀ p.1.1 p.1.2 p.2.1 p.2.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [itemStepPoseCost_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have h1 := (convexOn_metricNormSq_sub hWx x₀).2 (x := p.2.1) (y := q.2.1)
    trivial trivial ha hb hab
  have h2 := (convexOn_matrixWeightedNormSq_sub hWθ R₀).2 (x := p.2.2) (y := q.2.2)
    trivial trivial ha hb hab
  have hxDiff : a • p.2.1 + b • q.2.1 - (a • p.1.1 + b • q.1.1) =
      a • (p.2.1 - p.1.1) + b • (q.2.1 - q.1.1) := by rw [smul_sub, smul_sub]; abel
  have hRDiff : a • p.2.2 + b • q.2.2 - (a • p.1.2 + b • q.1.2) =
      a • (p.2.2 - p.1.2) + b • (q.2.2 - q.1.2) := by rw [smul_sub, smul_sub]; abel
  have h3 := (convexOn_metricNormSq hWx).2 (x := p.2.1 - p.1.1) (y := q.2.1 - q.1.1)
    trivial trivial ha hb hab
  have h4 := (convexOn_matrixWeightedNormSq hWθ).2 (x := p.2.2 - p.1.2) (y := q.2.2 - q.1.2)
    trivial trivial ha hb hab
  dsimp only at h1 h2 h3 h4
  simp only [smul_eq_mul] at h1 h2 h3 h4
  rw [hxDiff, hRDiff]
  linarith

/-- Predecessor pose lookup at trajectory step `t : Fin T` for item `i : Fin N`, returning the
initial stored value `p₀ i` when `t.val = 0` and `pTraj ⟨t.val - 1, _⟩ i` when `0 < t.val`. -/
def stepPrevPose {α : Type*} {N T : ℕ} (p₀ : Fin N → α) (pTraj : Fin T → Fin N → α)
    (t : Fin T) (i : Fin N) : α :=
  if h : t.val = 0 then p₀ i
  else pTraj ⟨t.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans t.isLt⟩ i
theorem stepPrevPose_def {α : Type*} {N T : ℕ} (p₀ : Fin N → α) (pTraj : Fin T → Fin N → α)
    (t : Fin T) (i : Fin N) :
    stepPrevPose p₀ pTraj t i =
      if h : t.val = 0 then p₀ i
      else pTraj ⟨t.val - 1,
        (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans t.isLt⟩ i := rfl

@[simp, grind =]
theorem stepPrevPose_zero {α : Type*} {N T : ℕ} (p₀ : Fin N → α)
    (pTraj : Fin (T + 1) → Fin N → α) (i : Fin N) :
    stepPrevPose p₀ pTraj 0 i = p₀ i := rfl

@[simp, grind =]
theorem stepPrevPose_succ {α : Type*} {N T : ℕ} (p₀ : Fin N → α)
    (pTraj : Fin (T + 1) → Fin N → α) (t : Fin T) (i : Fin N) :
    stepPrevPose p₀ pTraj t.succ i = pTraj t.castSucc i := by
  simp only [stepPrevPose_def, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  rfl

/-- Multi-step multi-item insertion objective summing `itemStepPoseCost` across all steps
`t : Fin T` and stored items `i : Fin N`, using initial pose `(x₀ i, R₀ i)` as the predecessor at
`t.val = 0`. -/
noncomputable def totalInsertionCost {N T : ℕ} (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (xTraj : Fin T → Fin N → EuclideanSpace ℝ (Fin 2))
    (RTraj : Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : Fin N,
    itemStepPoseCost Wx Wθ (x₀ i) (R₀ i)
      (stepPrevPose x₀ xTraj t i) (stepPrevPose R₀ RTraj t i)
      (xTraj t i) (RTraj t i)

theorem totalInsertionCost_def {N T : ℕ} (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (xTraj : Fin T → Fin N → EuclideanSpace ℝ (Fin 2))
    (RTraj : Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    totalInsertionCost Wx Wθ x₀ R₀ xTraj RTraj =
      ∑ t : Fin T, ∑ i : Fin N,
        itemStepPoseCost Wx Wθ (x₀ i) (R₀ i)
          (stepPrevPose x₀ xTraj t i) (stepPrevPose R₀ RTraj t i)
          (xTraj t i) (RTraj t i) := rfl

/-- Zero disturbance to all stored items across all steps yields zero `totalInsertionCost`. -/
theorem totalInsertionCost_const_initial {N : ℕ} (T : ℕ) (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    totalInsertionCost Wx Wθ x₀ R₀ (fun _ : Fin T ↦ x₀) (fun _ : Fin T ↦ R₀) = 0 := by
  rw [totalInsertionCost_def]
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have hx : stepPrevPose x₀ (fun _ : Fin T ↦ x₀) t i = x₀ i := by
    rw [stepPrevPose_def]; split_ifs <;> rfl
  have hR : stepPrevPose R₀ (fun _ : Fin T ↦ R₀) t i = R₀ i := by
    rw [stepPrevPose_def]; split_ifs <;> rfl
  rw [hx, hR, itemStepPoseCost_self]

/-- Nonnegativity of `totalInsertionCost` under positive semidefinite weights `Wx` and `Wθ`. -/
theorem totalInsertionCost_nonneg {N T : ℕ} {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosSemidef) (hWθ : Wθ.PosSemidef)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (xTraj : Fin T → Fin N → EuclideanSpace ℝ (Fin 2))
    (RTraj : Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ totalInsertionCost Wx Wθ x₀ R₀ xTraj RTraj := by
  rw [totalInsertionCost_def]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
    itemStepPoseCost_nonneg hWx hWθ _ _ _ _ _ _

/-- **Zero-disturbance characterization of `totalInsertionCost`**: under positive definite weights
`Wx` and `Wθ`, `totalInsertionCost` vanishes if and only if every item maintains its initial stored
pose `(x₀ i, R₀ i)` at every step `t : Fin T`. -/
theorem totalInsertionCost_eq_zero_iff {N T : ℕ} {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosDef) (hWθ : Wθ.PosDef)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin 2)} {R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ}
    {xTraj : Fin T → Fin N → EuclideanSpace ℝ (Fin 2)}
    {RTraj : Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ} :
    totalInsertionCost Wx Wθ x₀ R₀ xTraj RTraj = 0 ↔
      ∀ (t : Fin T) (i : Fin N), xTraj t i = x₀ i ∧ RTraj t i = R₀ i := by
  constructor
  · intro hzero
    rw [totalInsertionCost_def] at hzero
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      Finset.sum_nonneg fun i _ ↦
        itemStepPoseCost_nonneg hWx.posSemidef hWθ.posSemidef _ _ _ _ _ _).mp hzero
    intro t i
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      itemStepPoseCost_nonneg hWx.posSemidef hWθ.posSemidef _ _ _ _ _ _).mp
        (houter t (Finset.mem_univ t)) i (Finset.mem_univ i)
    obtain ⟨hx, hR, -, -⟩ := (itemStepPoseCost_eq_zero_iff hWx hWθ).mp hinner
    exact ⟨hx, hR⟩
  · intro hall
    have hxEq : xTraj = fun _ ↦ x₀ := by ext t i; rw [(hall t i).1]
    have hREq : RTraj = fun _ ↦ R₀ := by ext t i; rw [(hall t i).2]
    rw [hxEq, hREq, totalInsertionCost_const_initial T]

private theorem stepPrevPose_affine_comb {α : Type*} [AddCommGroup α] [Module ℝ α] {N T : ℕ}
    (p₀ : Fin N → α) (u v : Fin T → Fin N → α) {a b : ℝ} (hab : a + b = 1)
    (t : Fin T) (i : Fin N) :
    stepPrevPose p₀ (a • u + b • v) t i =
      a • stepPrevPose p₀ u t i + b • stepPrevPose p₀ v t i := by
  rw [stepPrevPose_def, stepPrevPose_def, stepPrevPose_def]
  split_ifs with h0
  · rw [← add_smul, hab, one_smul]
  · rfl

/-- **Joint convexity of `totalInsertionCost`** in `(xTraj, RTraj)` across all time steps and items
under positive semidefinite weights `Wx` and `Wθ`. -/
theorem convexOn_totalInsertionCost {N T : ℕ} {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosSemidef) (hWθ : Wθ.PosSemidef)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    ConvexOn ℝ Set.univ
      (fun traj : (Fin T → Fin N → EuclideanSpace ℝ (Fin 2)) ×
          (Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ) ↦
        totalInsertionCost Wx Wθ x₀ R₀ traj.1 traj.2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [totalInsertionCost_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [stepPrevPose_affine_comb x₀ u.1 v.1 hab t i, stepPrevPose_affine_comb R₀ u.2 v.2 hab t i]
  have hstep := (convexOn_itemStepPoseCost hWx hWθ (x₀ i) (R₀ i)).2
    (x := ((stepPrevPose x₀ u.1 t i, stepPrevPose R₀ u.2 t i), (u.1 t i, u.2 t i)))
    (y := ((stepPrevPose x₀ v.1 t i, stepPrevPose R₀ v.2 t i), (v.1 t i, v.2 t i)))
    trivial trivial ha hb hab
  simpa only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hstep

/-- The undisturbed constant trajectory `(fun _ ↦ x₀, fun _ ↦ R₀)` is a global minimizer of
`totalInsertionCost Wx Wθ x₀ R₀` for positive semidefinite weights `Wx` and `Wθ`. -/
theorem isMinOn_totalInsertionCost_const_initial {N T : ℕ} {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hWx : Wx.PosSemidef) (hWθ : Wθ.PosSemidef)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    IsMinOn
      (fun traj : (Fin T → Fin N → EuclideanSpace ℝ (Fin 2)) ×
          (Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ) ↦
        totalInsertionCost Wx Wθ x₀ R₀ traj.1 traj.2)
      Set.univ (fun _ ↦ x₀, fun _ ↦ R₀) := by
  rw [isMinOn_iff]
  intro traj _
  dsimp only
  rw [totalInsertionCost_const_initial T]
  exact totalInsertionCost_nonneg hWx hWθ x₀ R₀ traj.1 traj.2

/-! ### Section 5: Multi-Item Coupled Shelf Equilibrium Benchmark -/

/-- **Two-item coupled shelf equilibrium benchmark (`N = 2`)**: two upright books of width `1` and
height `2` placed side-by-side inside `bookShelf 4 3` at centroids `(1, 1)` and `(2, 1)`, pressing
against each other at `(3 / 2, 0)` with equal-and-opposite normal forces `planarVec (-1) 0` and
`planarVec 1 0` while balanced by floor reactions at `(1, 0)` and `(2, 0)`, jointly satisfy
`VerticesInShelf`, `IsActionReaction`, `IsSingleEnvEquilibrium`, `IsUprightRobust`, and
`IsUprightRobustLinear`. -/
theorem two_item_coupled_equilibrium_witness :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarVec 1 1, planarVec 2 1]
    let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rotMat 0
    let rOut : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ if i = 0 ∧ j = 1 then planarVec (1 / 2) (-1) else 0
    let fOut : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ if i = 0 ∧ j = 1 then planarVec (-1) 0 else 0
    let rIn : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ if i = 1 ∧ j = 0 then planarVec (-(1 / 2)) (-1) else 0
    let fIn : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ if i = 1 ∧ j = 0 then planarVec 1 0 else 0
    let rGround : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarVec 0 (-1)
    let fGround : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarVec 1 (-2), planarVec (-1) (-2)]
    let grav : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarVec 0 (-2)
    let zPair : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let zGround : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    (∀ i, VerticesInShelf 4 3 (rectVertex (x i) (R i) 1 2)) ∧
      IsActionReaction fOut fIn ∧
      x 0 + rOut 0 1 = x 1 + rIn 1 0 ∧
      IsSingleEnvEquilibrium rOut fOut rIn fIn rGround fGround grav ∧
      ∑ i : Fin 2, fGround i = ∑ i : Fin 2, grav i ∧
      IsUprightRobust zPair zGround θ ∧
      IsUprightRobustLinear zPair zGround θ := by
  dsimp only
  have hShelf : ∀ i : Fin 2,
      VerticesInShelf 4 3 (rectVertex (![planarVec 1 1, planarVec 2 1] i) (rotMat 0) 1 2) := by
    intro i
    rw [rotMat_zero, verticesInShelf_one_iff (by norm_num) (by norm_num)]
    fin_cases i <;> simp <;> norm_num
  have hAR : IsActionReaction
      (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then planarVec (-1) 0 else 0)
      (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then planarVec 1 0 else 0) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp
  have hSharedPt :
      (![planarVec 1 1, planarVec 2 1] : Fin 2 → _) 0 + planarVec (1 / 2) (-1) =
        (![planarVec 1 1, planarVec 2 1] : Fin 2 → _) 1 + planarVec (-(1 / 2)) (-1) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, planarVec_add, planarVec_inj]
    norm_num
  have hEq : IsSingleEnvEquilibrium
      (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then planarVec (1 / 2) (-1) else 0)
      (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then planarVec (-1) 0 else 0)
      (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then planarVec (-(1 / 2)) (-1) else 0)
      (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then planarVec 1 0 else 0)
      (fun _ : Fin 2 ↦ planarVec 0 (-1))
      ![planarVec 1 (-2), planarVec (-1) (-2)]
      (fun _ : Fin 2 ↦ planarVec 0 (-2)) := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_two]
  refine ⟨hShelf, hAR, by simpa using hSharedPt, hEq,
    sum_groundForce_eq_sum_grav_of_actionReaction hAR hEq, fun _ _ ↦ rfl, ?_⟩
  intro i
  fin_cases i <;>
    simp only [contactActivitySum_def, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, and_self, and_false, false_and, ↓reduceIte] <;>
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

end Papers.arxiv_2312_13472
