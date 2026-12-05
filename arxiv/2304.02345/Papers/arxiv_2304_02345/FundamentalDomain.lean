module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2304_02345.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Fundamental Domain, Prism Integration, and Four-Ball Decomposition

This module formalizes the fundamental domain prism `P` over the parallelogram `C` for
`ℝ³ / (2π ℤ)³`, the linear isometry between `EuclideanSpace ℝ (Fin 2)` and the zero-sum hyperplane
`H`, Fubini integration formulas on `P` and its shifted counterpart `P'`, the four-ball
decomposition of `(Λ + B_ε(0)) ∩ C'`, separation of the weight `a(θ)` between `B₁` and
`B₂, B₃, B₄`, and polar-coordinate integration on `B_ε(0)` for Lars Becker, *Sharp Fourier
extension for functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Parallelogram `C`, shifted parallelogram `C'`, and prism `P`**:
  - `Papers.arxiv_2304_02345.vertexC1`–`Papers.arxiv_2304_02345.vertexC4`,
    `Papers.arxiv_2304_02345.domainC`, `Papers.arxiv_2304_02345.domainC_eq_parallelogram`:
    vertices
    and closed convex hull `C` in `H`.
  - `Papers.arxiv_2304_02345.domainCHalfOpen`, `Papers.arxiv_2304_02345.domainCShift`,
    `Papers.arxiv_2304_02345.prismP`, `Papers.arxiv_2304_02345.prismPShift`,
    `Papers.arxiv_2304_02345.twoPiLattice3`, `Papers.arxiv_2304_02345.prismP_height`: half-open
    parallelograms `C, C'`, prisms `P, P'` of height `2π √3`, and lattice `(2π ℤ)³`.
  - `Papers.arxiv_2304_02345.prismP_bijective_mod_twoPi`,
    `Papers.arxiv_2304_02345.prismPShift_bijective_mod_twoPi`,
    `Papers.arxiv_2304_02345.isAddFundamentalDomain_prismP`,
    `Papers.arxiv_2304_02345.isAddFundamentalDomain_prismPShift`: unique representation modulo
    `(2π ℤ)³` and `MeasureTheory.IsAddFundamentalDomain` proofs.
  - `Papers.arxiv_2304_02345.lintegral_cube_eq_lintegral_prismP`,
    `Papers.arxiv_2304_02345.lintegral_prismP_eq_lintegral_prismPShift`,
    `Papers.arxiv_2304_02345.integral_cube_eq_integral_prismP`,
    `Papers.arxiv_2304_02345.integral_prismP_eq_integral_prismPShift`: integral identities for
    coordinatewise `2π`-periodic functions.
- **Hyperplane linear isometry, Hausdorff measure, and Fubini on `P` and `P'`**:
  - `Papers.arxiv_2304_02345.hyperplaneMap`, `Papers.arxiv_2304_02345.hyperplaneEquiv`,
    `Papers.arxiv_2304_02345.prismCoordMap`, `Papers.arxiv_2304_02345.domainC2`,
    `Papers.arxiv_2304_02345.domainCShift2`: linear isometry `ℝ² → H`, prism coordinates
    `ℝ² × ℝ → ℝ³`, and preimage parallelograms.
  - `Papers.arxiv_2304_02345.lintegral_prismP_eq`,
    `Papers.arxiv_2304_02345.lintegral_prismPShift_eq`,
    `Papers.arxiv_2304_02345.integral_prismP_eq`,
    `Papers.arxiv_2304_02345.integral_prismPShift_eq`,
    `Papers.arxiv_2304_02345.map_hyperplaneMap_volume_eq_hausdorff`,
    `Papers.arxiv_2304_02345.setLIntegral_hyperplaneMap_eq_hausdorff`,
    `Papers.arxiv_2304_02345.setIntegral_hyperplaneMap_eq_hausdorff`: Fubini identities with
    Jacobian `√3` and `μHE[2]` pushforward formulas.
- **Four-ball decomposition, `a(θ)` separation, and polar integration**:
  - `Papers.arxiv_2304_02345.center4Shift`, `Papers.arxiv_2304_02345.ballCenter2D`,
    `Papers.arxiv_2304_02345.ball_ballCenter2D_subset_domainCShift2`,
    `Papers.arxiv_2304_02345.pairwise_disjoint_ball_ballCenter2D`,
    `Papers.arxiv_2304_02345.domainCShift2_inter_periodicBall`: 2D ball centers, inclusion in
    `C'`,
    pairwise disjointness, and exact 4-ball decomposition of `(Λ + B_ε(0)) ∩ C'`.
  - `Papers.arxiv_2304_02345.weightA_ge_six_of_norm_lt`,
    `Papers.arxiv_2304_02345.weightA_center2_add_le_three`,
    `Papers.arxiv_2304_02345.weightA_center3_add_le_three`,
    `Papers.arxiv_2304_02345.weightA_center4_add_le_three`,
    `Papers.arxiv_2304_02345.weightA_center4Shift_add_le_three`,
    `Papers.arxiv_2304_02345.weightA_dist_center_le_three`: separation of `weightA` between `B₁`
    (`≥ 6`) and `B₂, B₃, B₄` (`≤ 3`).
  - `Papers.arxiv_2304_02345.lintegral_ball_zero_polar`,
    `Papers.arxiv_2304_02345.lintegral_fourBalls_eq_sum_ball_zero`: polar coordinate integration
    on `B_ε(0)` and four-ball translation-sum decomposition.

## Source correspondence

- Lemma `\label{FundamentalDomain}` (lines 199–231): `domainC`, `domainC_eq_parallelogram`,
  `domainCHalfOpen`, `prismP`, `prismP_height`, `prismP_bijective_mod_twoPi`,
  `isAddFundamentalDomain_prismP`, `lintegral_cube_eq_lintegral_prismP`,
  `integral_cube_eq_integral_prismP`, `lintegral_prismP_eq`,
  `setLIntegral_hyperplaneMap_eq_hausdorff`.
- Lemma `\label{ReducedLemma}` reduction (lines 288–305): `domainCShift`, `prismPShift`,
  `isAddFundamentalDomain_prismPShift`, `center4Shift`, `ballCenter2D`,
  `ball_ballCenter2D_subset_domainCShift2`, `pairwise_disjoint_ball_ballCenter2D`,
  `domainCShift2_inter_periodicBall`, `weightA_ge_six_of_norm_lt`,
  `weightA_center2_add_le_three`, `weightA_center3_add_le_three`,
  `weightA_center4_add_le_three`, `weightA_center4Shift_add_le_three`,
  `weightA_dist_center_le_three`, `lintegral_ball_zero_polar`,
  `lintegral_fourBalls_eq_sum_ball_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal Pointwise MeasureTheory
open MeasureTheory Set

namespace Papers.arxiv_2304_02345

/-! ### 1. Parallelogram `C`, Shifted Parallelogram `C'`, and Prism `P` -/

/-- First vertex `v₁ = (π, -π, 0) = latticeV1 - latticeV2` of the parallelogram `C`. -/
noncomputable def vertexC1 : EuclideanSpace ℝ (Fin 3) := latticeV1 - latticeV2

/-- Second vertex `v₂ = (-π / 3, -π / 3, 2π / 3) = -latticeV1 - latticeV2` of `C`. -/
noncomputable def vertexC2 : EuclideanSpace ℝ (Fin 3) := -latticeV1 - latticeV2

/-- Third vertex `v₃ = (-π, π, 0) = -latticeV1 + latticeV2` of `C`. -/
noncomputable def vertexC3 : EuclideanSpace ℝ (Fin 3) := -latticeV1 + latticeV2

/-- Fourth vertex `v₄ = (π / 3, π / 3, -2π / 3) = latticeV1 + latticeV2` of `C`. -/
noncomputable def vertexC4 : EuclideanSpace ℝ (Fin 3) := latticeV1 + latticeV2

theorem vertexC1_def : vertexC1 = latticeV1 - latticeV2 := rfl
theorem vertexC2_def : vertexC2 = -latticeV1 - latticeV2 := rfl
theorem vertexC3_def : vertexC3 = -latticeV1 + latticeV2 := rfl
theorem vertexC4_def : vertexC4 = latticeV1 + latticeV2 := rfl

/-- Explicit coordinates `(π, -π, 0)` of `vertexC1`. -/
theorem vertexC1_eq_coords : vertexC1 = WithLp.toLp 2 ![Real.pi, -Real.pi, 0] := by
  ext i; fin_cases i
  · change latticeV1 0 - latticeV2 0 = Real.pi; simp; ring
  · change latticeV1 1 - latticeV2 1 = -Real.pi; simp; ring
  · change latticeV1 2 - latticeV2 2 = 0; simp

/-- Explicit coordinates `(-π / 3, -π / 3, 2π / 3)` of `vertexC2`. -/
theorem vertexC2_eq_coords :
    vertexC2 = WithLp.toLp 2 ![-(Real.pi / 3), -(Real.pi / 3), 2 * Real.pi / 3] := by
  ext i; fin_cases i
  · change -latticeV1 0 - latticeV2 0 = -(Real.pi / 3); simp; ring
  · change -latticeV1 1 - latticeV2 1 = -(Real.pi / 3); simp; ring
  · change -latticeV1 2 - latticeV2 2 = 2 * Real.pi / 3; simp; ring

/-- Explicit coordinates `(-π, π, 0)` of `vertexC3`. -/
theorem vertexC3_eq_coords : vertexC3 = WithLp.toLp 2 ![-Real.pi, Real.pi, 0] := by
  ext i; fin_cases i
  · change -latticeV1 0 + latticeV2 0 = -Real.pi; simp; ring
  · change -latticeV1 1 + latticeV2 1 = Real.pi; simp; ring
  · change -latticeV1 2 + latticeV2 2 = 0; simp

/-- Explicit coordinates `(π / 3, π / 3, -2π / 3)` of `vertexC4`. -/
theorem vertexC4_eq_coords :
    vertexC4 = WithLp.toLp 2 ![Real.pi / 3, Real.pi / 3, -(2 * Real.pi / 3)] := by
  ext i; fin_cases i
  · change latticeV1 0 + latticeV2 0 = Real.pi / 3; simp; ring
  · change latticeV1 1 + latticeV2 1 = Real.pi / 3; simp; ring
  · change latticeV1 2 + latticeV2 2 = -(2 * Real.pi / 3); simp; ring

/-- Closed parallelogram `C = convexHull ℝ {v₁, v₂, v₃, v₄}` in `hyperplaneH`. -/
noncomputable def domainC : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ {vertexC1, vertexC2, vertexC3, vertexC4}

theorem domainC_def : domainC = convexHull ℝ {vertexC1, vertexC2, vertexC3, vertexC4} := rfl

/-- Exact parallelogram characterization of the convex hull `domainC`:
`C = {a • (2 v₁) + b • (2 v₂) | a, b ∈ [-1/2, 1/2]}`. -/
theorem domainC_eq_parallelogram :
    domainC = {x | ∃ a b : ℝ, a ∈ Icc (-1 / 2) (1 / 2) ∧ b ∈ Icc (-1 / 2) (1 / 2) ∧
      x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2)} := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∃ a b : ℝ, a ∈ Icc (-1 / 2) (1 / 2) ∧ b ∈ Icc (-1 / 2) (1 / 2) ∧
      x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2)}
  have hconv : Convex ℝ S := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩ p q hp hq hpq
    exact ⟨p * a₁ + q * a₂, p * b₁ + q * b₂,
      convex_Icc (-1 / 2) (1 / 2) ha₁ ha₂ hp hq hpq,
      convex_Icc (-1 / 2) (1 / 2) hb₁ hb₂ hp hq hpq, by module⟩
  apply Subset.antisymm
  · refine convexHull_min ?_ hconv
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨1 / 2, -1 / 2, by norm_num, by norm_num, by rw [vertexC1_def]; module⟩
    · exact ⟨-1 / 2, -1 / 2, by norm_num, by norm_num, by rw [vertexC2_def]; module⟩
    · exact ⟨-1 / 2, 1 / 2, by norm_num, by norm_num, by rw [vertexC3_def]; module⟩
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by rw [vertexC4_def]; module⟩
  · rintro _ ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩
    have hp₁ : (1 / 2 - a) • vertexC3 + (a + 1 / 2) • vertexC4 ∈ domainC :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (by linarith) (by ring)
    have hp₂ : (1 / 2 - a) • vertexC2 + (a + 1 / 2) • vertexC1 ∈ domainC :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (by linarith) (by ring)
    have hcomb : (1 / 2 - b) • ((1 / 2 - a) • vertexC2 + (a + 1 / 2) • vertexC1) +
        (b + 1 / 2) • ((1 / 2 - a) • vertexC3 + (a + 1 / 2) • vertexC4) ∈ domainC :=
      convex_convexHull ℝ _ hp₂ hp₁ (by linarith) (by linarith) (by ring)
    rwa [show a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2) =
        (1 / 2 - b) • ((1 / 2 - a) • vertexC2 + (a + 1 / 2) • vertexC1) +
          (b + 1 / 2) • ((1 / 2 - a) • vertexC3 + (a + 1 / 2) • vertexC4) by
      rw [vertexC1_def, vertexC2_def, vertexC3_def, vertexC4_def]; module]

/-- Every point of `domainC` lies in the zero-sum hyperplane `hyperplaneH`. -/
theorem domainC_subset_H : domainC ⊆ (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [domainC_eq_parallelogram]; rintro _ ⟨a, b, _, _, rfl⟩
  exact hyperplaneH.add_mem (hyperplaneH.smul_mem _ (hyperplaneH.smul_mem _ latticeV1_mem_H))
    (hyperplaneH.smul_mem _ (hyperplaneH.smul_mem _ latticeV2_mem_H))

/-- Half-open parallelogram `C = {a • (2 v₁) + b • (2 v₂) | a, b ∈ [-1/2, 1/2)}` in `H`. -/
noncomputable def domainCHalfOpen : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ a b : ℝ, a ∈ Ico (-1 / 2) (1 / 2) ∧ b ∈ Ico (-1 / 2) (1 / 2) ∧
    x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2)}

theorem domainCHalfOpen_def :
    domainCHalfOpen = {x | ∃ a b : ℝ, a ∈ Ico (-1 / 2) (1 / 2) ∧ b ∈ Ico (-1 / 2) (1 / 2) ∧
      x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2)} := rfl

/-- Shifted half-open parallelogram `C' = {a • (2 v₁) + b • (2 v₂) | a, b ∈ [-1/4, 3/4)}` in `H`. -/
noncomputable def domainCShift : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ a b : ℝ, a ∈ Ico (-1 / 4) (3 / 4) ∧ b ∈ Ico (-1 / 4) (3 / 4) ∧
    x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2)}

theorem domainCShift_def :
    domainCShift = {x | ∃ a b : ℝ, a ∈ Ico (-1 / 4) (3 / 4) ∧ b ∈ Ico (-1 / 4) (3 / 4) ∧
      x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2)} := rfl

/-- Every point of `domainCHalfOpen` lies in `domainC`. -/
theorem domainCHalfOpen_subset_domainC : domainCHalfOpen ⊆ domainC := by
  rw [domainC_eq_parallelogram]; rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, Ico_subset_Icc_self ha, Ico_subset_Icc_self hb, rfl⟩

/-- Every point of `domainCHalfOpen` lies in `hyperplaneH`. -/
theorem domainCHalfOpen_subset_H :
    domainCHalfOpen ⊆ (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) :=
  domainCHalfOpen_subset_domainC.trans domainC_subset_H

/-- Every point of `domainCShift` lies in `hyperplaneH`. -/
theorem domainCShift_subset_H :
    domainCShift ⊆ (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro _ ⟨a, b, _, _, rfl⟩
  exact hyperplaneH.add_mem (hyperplaneH.smul_mem _ (hyperplaneH.smul_mem _ latticeV1_mem_H))
    (hyperplaneH.smul_mem _ (hyperplaneH.smul_mem _ latticeV2_mem_H))

/-- Prism `P = {θ + t (1, 1, 1) | θ ∈ domainCHalfOpen, t ∈ [0, 2π)}` over `C`. -/
noncomputable def prismP : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ θ ∈ domainCHalfOpen, ∃ t ∈ Ico 0 (2 * Real.pi), x = θ + t • diagVec3}

theorem prismP_def :
    prismP = {x | ∃ θ ∈ domainCHalfOpen, ∃ t ∈ Ico 0 (2 * Real.pi), x = θ + t • diagVec3} := rfl

/-- Shifted prism `P' = {θ + t (1, 1, 1) | θ ∈ domainCShift, t ∈ [0, 2π)}` over `C'`. -/
noncomputable def prismPShift : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ θ ∈ domainCShift, ∃ t ∈ Ico 0 (2 * Real.pi), x = θ + t • diagVec3}

theorem prismPShift_def :
    prismPShift = {x | ∃ θ ∈ domainCShift, ∃ t ∈ Ico 0 (2 * Real.pi), x = θ + t • diagVec3} := rfl

@[simp, grind =]
theorem norm_diagVec3 : ‖diagVec3‖ = Real.sqrt 3 := by
  have hsq : ‖diagVec3‖ ^ 2 = 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [diagVec3_apply]; norm_num
  nlinarith [norm_nonneg diagVec3, Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Euclidean height `‖(2π) • (1, 1, 1)‖ = 2π √3` of the prism `P`. -/
theorem prismP_height : ‖(2 * Real.pi) • diagVec3‖ = 2 * Real.pi * Real.sqrt 3 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos, norm_diagVec3]

/-- Additive subgroup `(2π ℤ)³` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def twoPiLattice3 : AddSubgroup (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | ∀ i : Fin 3, ∃ k : ℤ, x i = (k : ℝ) * (2 * Real.pi)}
  add_mem' {x y} hx hy i := by
    rcases hx i with ⟨kx, hkx⟩; rcases hy i with ⟨ky, hky⟩
    exact ⟨kx + ky, by simp only [PiLp.add_apply, hkx, hky]; push_cast; ring⟩
  zero_mem' i := ⟨0, by simp⟩
  neg_mem' {x} hx i := by
    rcases hx i with ⟨k, hk⟩
    exact ⟨-k, by simp only [PiLp.neg_apply, hk]; push_cast; ring⟩

@[simp, grind =]
theorem mem_twoPiLattice3_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ twoPiLattice3 ↔ ∀ i : Fin 3, ∃ k : ℤ, x i = (k : ℝ) * (2 * Real.pi) := Iff.rfl

private noncomputable def twoPiLatticeEquiv : (Fin 3 → ℤ) ≃ twoPiLattice3 where
  toFun k := ⟨WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi), fun i ↦ ⟨k i, rfl⟩⟩
  invFun z i := Classical.choose (z.2 i)
  left_inv k := by
    ext i
    have h := Classical.choose_spec ((⟨WithLp.toLp 2 fun j ↦ (k j : ℝ) * (2 * Real.pi),
      fun j ↦ ⟨k j, rfl⟩⟩ : twoPiLattice3).2 i)
    exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' h.symm)
  right_inv z := by ext i; exact (Classical.choose_spec (z.2 i)).symm

instance instCountableTwoPiLattice3 : Countable twoPiLattice3 :=
  Countable.of_equiv (Fin 3 → ℤ) twoPiLatticeEquiv

private def prismGeneral (α₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ a ∈ Ico α₀ (α₀ + 1), ∃ b ∈ Ico α₀ (α₀ + 1), ∃ t ∈ Ico 0 (2 * Real.pi),
    x = a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2) + t • diagVec3}

private lemma prismP_eq_prismGeneral : prismP = prismGeneral (-1 / 2) := by
  ext x; simp only [prismP, domainCHalfOpen, prismGeneral, mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, t, ht, rfl⟩
    exact ⟨a, by convert ha using 2; norm_num, b, by convert hb using 2; norm_num, t, ht, rfl⟩
  · rintro ⟨a, ha, b, hb, t, ht, rfl⟩
    exact ⟨_, ⟨a, b, by convert ha using 2; norm_num, by convert hb using 2; norm_num, rfl⟩,
      t, ht, rfl⟩

private lemma prismPShift_eq_prismGeneral : prismPShift = prismGeneral (-1 / 4) := by
  ext x; simp only [prismPShift, domainCShift, prismGeneral, mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, t, ht, rfl⟩
    exact ⟨a, by convert ha using 2; norm_num, b, by convert hb using 2; norm_num, t, ht, rfl⟩
  · rintro ⟨a, ha, b, hb, t, ht, rfl⟩
    exact ⟨_, ⟨a, b, by convert ha using 2; norm_num, by convert hb using 2; norm_num, rfl⟩,
      t, ht, rfl⟩

private noncomputable def prismCoordInv (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![(x 0 - x 2) / (2 * Real.pi), (x 1 - x 2) / (2 * Real.pi), (x 0 + x 1 + x 2) / 3]

private lemma measurableSet_prismGeneral (α₀ : ℝ) : MeasurableSet (prismGeneral α₀) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hcont : Continuous prismCoordInv := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 0 - x 2) / (2 * Real.pi); fun_prop
    · change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 1 - x 2) / (2 * Real.pi); fun_prop
    · change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 0 + x 1 + x 2) / 3; fun_prop
  have heq : prismGeneral α₀ = prismCoordInv ⁻¹'
      pi univ ![Ico α₀ (α₀ + 1), Ico α₀ (α₀ + 1), Ico 0 (2 * Real.pi)] := by
    ext x; simp only [prismGeneral, mem_ofPred_eq, mem_preimage, mem_univ_pi]; constructor
    · rintro ⟨a, ha, b, hb, t, ht, rfl⟩ i
      have hcomb : prismCoordInv
          (a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2) + t • diagVec3) = ![a, b, t] := by
        ext j; fin_cases j
        · change ((a * (2 * (2 * Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1) -
            (a * (2 * -(Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1)) / (2 * Real.pi) = a
          field_simp; ring
        · change ((a * (2 * -(Real.pi / 3)) + b * (2 * (2 * Real.pi / 3)) + t * 1) -
            (a * (2 * -(Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1)) / (2 * Real.pi) = b
          field_simp; ring
        · change ((a * (2 * (2 * Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1) +
            (a * (2 * -(Real.pi / 3)) + b * (2 * (2 * Real.pi / 3)) + t * 1) +
            (a * (2 * -(Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1)) / 3 = t
          ring
      rw [hcomb]; fin_cases i <;> assumption
    · intro hx
      refine ⟨prismCoordInv x 0, hx 0, prismCoordInv x 1, hx 1, prismCoordInv x 2, hx 2, ?_⟩
      ext i; fin_cases i
      · change x 0 = ((x 0 - x 2) / (2 * Real.pi)) * (2 * (2 * Real.pi / 3)) +
          ((x 1 - x 2) / (2 * Real.pi)) * (2 * -(Real.pi / 3)) + ((x 0 + x 1 + x 2) / 3) * 1
        field_simp; ring
      · change x 1 = ((x 0 - x 2) / (2 * Real.pi)) * (2 * -(Real.pi / 3)) +
          ((x 1 - x 2) / (2 * Real.pi)) * (2 * (2 * Real.pi / 3)) + ((x 0 + x 1 + x 2) / 3) * 1
        field_simp; ring
      · change x 2 = ((x 0 - x 2) / (2 * Real.pi)) * (2 * -(Real.pi / 3)) +
          ((x 1 - x 2) / (2 * Real.pi)) * (2 * -(Real.pi / 3)) + ((x 0 + x 1 + x 2) / 3) * 1
        field_simp; ring
  rw [heq]
  exact hcont.measurable (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ico)

/-- Measurability of the fundamental prism `prismP`. -/
theorem measurableSet_prismP : MeasurableSet prismP :=
  prismP_eq_prismGeneral ▸ measurableSet_prismGeneral _

/-- Measurability of the shifted fundamental prism `prismPShift`. -/
theorem measurableSet_prismPShift : MeasurableSet prismPShift :=
  prismPShift_eq_prismGeneral ▸ measurableSet_prismGeneral _

private lemma existsUnique_shift_int (α₀ u : ℝ) : ∃! m : ℤ, u - (m : ℝ) ∈ Ico α₀ (α₀ + 1) := by
  refine ⟨⌊u - α₀⌋, ?_, fun m ⟨hm₁, hm₂⟩ ↦
    (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm⟩
  have h1 : (⌊u - α₀⌋ : ℝ) ≤ u - α₀ := Int.floor_le (u - α₀)
  have h2 : u - α₀ - 1 < (⌊u - α₀⌋ : ℝ) := Int.sub_one_lt_floor (u - α₀)
  exact ⟨by linarith, by linarith⟩

private lemma prismGeneral_bijective_mod_twoPi (α₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃! pz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      pz.1 ∈ prismGeneral α₀ ∧ pz.2 ∈ twoPiLattice3 ∧ x = pz.1 + pz.2 := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  obtain ⟨m, hm, hm_uniq⟩ := existsUnique_shift_int α₀ ((x 0 - x 2) / (2 * Real.pi))
  obtain ⟨n, hn, hn_uniq⟩ := existsUnique_shift_int α₀ ((x 1 - x 2) / (2 * Real.pi))
  let a : ℝ := (x 0 - x 2) / (2 * Real.pi) - m
  let b : ℝ := (x 1 - x 2) / (2 * Real.pi) - n
  let s : ℝ := (x 0 + x 1 + x 2) / (2 * Real.pi) - m - n
  obtain ⟨q, hq, hq_uniq⟩ := existsUnique_shift_int 0 (s / 3)
  let t : ℝ := 2 * Real.pi * (s / 3 - q)
  have ht : t ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hpi_pos.le hq.1, by simpa using mul_lt_mul_of_pos_left hq.2 hpi_pos⟩
  let p := a • ((2 : ℝ) • latticeV1) + b • ((2 : ℝ) • latticeV2) + t • diagVec3
  let z : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i ↦ (![m + q, n + q, q] i : ℝ) * (2 * Real.pi)
  have hxpz : x = p + z := by
    ext i; fin_cases i
    · change x 0 = a * (2 * (2 * Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1 +
        ((m + q : ℤ) : ℝ) * (2 * Real.pi)
      simp only [a, b, t, s]; push_cast; field_simp; ring
    · change x 1 = a * (2 * -(Real.pi / 3)) + b * (2 * (2 * Real.pi / 3)) + t * 1 +
        ((n + q : ℤ) : ℝ) * (2 * Real.pi)
      simp only [a, b, t, s]; push_cast; field_simp; ring
    · change x 2 = a * (2 * -(Real.pi / 3)) + b * (2 * -(Real.pi / 3)) + t * 1 +
        (q : ℝ) * (2 * Real.pi)
      simp only [a, b, t, s]; field_simp; ring
  refine ⟨(p, z), ⟨⟨a, hm, b, hn, t, ht, rfl⟩, fun i ↦ ⟨![m + q, n + q, q] i, rfl⟩, hxpz⟩, ?_⟩
  rintro ⟨p', z'⟩ ⟨⟨a', ha', b', hb', t', ht', rfl⟩, hz', hxpz'⟩
  dsimp only at hz' hxpz'
  rcases hz' 0 with ⟨k₀', hk₀'⟩; rcases hz' 1 with ⟨k₁', hk₁'⟩; rcases hz' 2 with ⟨k₂', hk₂'⟩
  have hx0 : x 0 = a' * (2 * (2 * Real.pi / 3)) + b' * (2 * -(Real.pi / 3)) + t' * 1 +
      (k₀' : ℝ) * (2 * Real.pi) := by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hxpz'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeV1_apply_zero,
      latticeV2_apply_zero, diagVec3_apply] at h0; rwa [hk₀'] at h0
  have hx1 : x 1 = a' * (2 * -(Real.pi / 3)) + b' * (2 * (2 * Real.pi / 3)) + t' * 1 +
      (k₁' : ℝ) * (2 * Real.pi) := by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hxpz'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeV1_apply_one,
      latticeV2_apply_one, diagVec3_apply] at h1; rwa [hk₁'] at h1
  have hx2 : x 2 = a' * (2 * -(Real.pi / 3)) + b' * (2 * -(Real.pi / 3)) + t' * 1 +
      (k₂' : ℝ) * (2 * Real.pi) := by
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hxpz'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeV1_apply_two,
      latticeV2_apply_two, diagVec3_apply] at h2; rwa [hk₂'] at h2
  have ha'_eq : a' = (x 0 - x 2) / (2 * Real.pi) - ((k₀' - k₂' : ℤ) : ℝ) := by
    push_cast; rw [hx0, hx2]; field_simp; ring
  have hb'_eq : b' = (x 1 - x 2) / (2 * Real.pi) - ((k₁' - k₂' : ℤ) : ℝ) := by
    push_cast; rw [hx1, hx2]; field_simp; ring
  have hm_eq : k₀' - k₂' = m := hm_uniq (k₀' - k₂') (by dsimp only; rwa [← ha'_eq])
  have hn_eq : k₁' - k₂' = n := hn_uniq (k₁' - k₂') (by dsimp only; rwa [← hb'_eq])
  have ht'_eq : t' / (2 * Real.pi) = s / 3 - (k₂' : ℝ) := by
    have hm_r : (m : ℝ) = (k₀' : ℝ) - (k₂' : ℝ) := by exact_mod_cast hm_eq.symm
    have hn_r : (n : ℝ) = (k₁' : ℝ) - (k₂' : ℝ) := by exact_mod_cast hn_eq.symm
    simp only [s, hm_r, hn_r]; rw [hx0, hx1, hx2]; field_simp; ring
  have hq_eq : k₂' = q := hq_uniq k₂' <| by
    dsimp only; rw [← ht'_eq]
    exact ⟨div_nonneg ht'.1 hpi_pos.le, by rw [zero_add, div_lt_one hpi_pos]; exact ht'.2⟩
  have hz_eq : z' = z := by
    ext i; fin_cases i
    · change z' 0 = ((m + q : ℤ) : ℝ) * (2 * Real.pi); rw [hk₀']; congr 2; omega
    · change z' 1 = ((n + q : ℤ) : ℝ) * (2 * Real.pi); rw [hk₁']; congr 2; omega
    · change z' 2 = (q : ℝ) * (2 * Real.pi); rw [hk₂', hq_eq]
  refine Prod.ext (add_right_cancel (b := z) ?_) hz_eq
  rw [← hz_eq, ← hxpz', hxpz, hz_eq]

/-- Every `x ∈ ℝ³` admits a unique decomposition `x = p + z` with `p ∈ prismP` and
`z ∈ (2π ℤ)³`. -/
theorem prismP_bijective_mod_twoPi (x : EuclideanSpace ℝ (Fin 3)) :
    ∃! pz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      pz.1 ∈ prismP ∧ pz.2 ∈ twoPiLattice3 ∧ x = pz.1 + pz.2 :=
  prismP_eq_prismGeneral ▸ prismGeneral_bijective_mod_twoPi (-1 / 2) x

/-- Every `x ∈ ℝ³` admits a unique decomposition `x = p + z` with `p ∈ prismPShift` and
`z ∈ (2π ℤ)³`. -/
theorem prismPShift_bijective_mod_twoPi (x : EuclideanSpace ℝ (Fin 3)) :
    ∃! pz : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      pz.1 ∈ prismPShift ∧ pz.2 ∈ twoPiLattice3 ∧ x = pz.1 + pz.2 :=
  prismPShift_eq_prismGeneral ▸ prismGeneral_bijective_mod_twoPi (-1 / 4) x

private lemma isAddFundamentalDomain_prismGeneral (α₀ : ℝ) :
    IsAddFundamentalDomain twoPiLattice3 (prismGeneral α₀) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_prismGeneral α₀).nullMeasurableSet fun x ↦ ?_
  obtain ⟨⟨p, z⟩, ⟨hp, hz, hxpz⟩, huniq⟩ := prismGeneral_bijective_mod_twoPi α₀ x
  refine ⟨⟨-z, twoPiLattice3.neg_mem hz⟩, ?_, ?_⟩
  · change (-z) + x ∈ prismGeneral α₀; rwa [show -z + x = p by rw [hxpz]; module]
  · rintro ⟨g, hg⟩ (hgx : g + x ∈ prismGeneral α₀)
    have hneg : -g = z :=
      congr_arg Prod.snd (huniq (g + x, -g) ⟨hgx, twoPiLattice3.neg_mem hg, by module⟩)
    exact Subtype.ext (show g = -z by rw [← hneg, neg_neg])

/-- The prism `prismP` is a fundamental domain for `twoPiLattice3` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isAddFundamentalDomain_prismP :
    IsAddFundamentalDomain twoPiLattice3 prismP volume :=
  prismP_eq_prismGeneral ▸ isAddFundamentalDomain_prismGeneral (-1 / 2)

/-- The shifted prism `prismPShift` is a fundamental domain for `twoPiLattice3` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isAddFundamentalDomain_prismPShift :
    IsAddFundamentalDomain twoPiLattice3 prismPShift volume :=
  prismPShift_eq_prismGeneral ▸ isAddFundamentalDomain_prismGeneral (-1 / 4)

/-- The half-open cube `[0, 2π)³` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def twoPiCube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Ico 0 (2 * Real.pi)}

theorem twoPiCube3_def : twoPiCube3 = {x | ∀ i : Fin 3, x i ∈ Ico 0 (2 * Real.pi)} := rfl

/-- Measurability of `twoPiCube3`. -/
theorem measurableSet_twoPiCube3 : MeasurableSet twoPiCube3 := by
  rw [show twoPiCube3 = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      pi univ (fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi)) by ext x; simp [twoPiCube3]]
  exact (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

/-- The cube `[0, 2π)³` is a fundamental domain for `twoPiLattice3` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isAddFundamentalDomain_twoPiCube3 :
    IsAddFundamentalDomain twoPiLattice3 twoPiCube3 volume := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine IsAddFundamentalDomain.mk' measurableSet_twoPiCube3.nullMeasurableSet fun x ↦ ?_
  have hex : ∀ i : Fin 3, ∃! k : ℤ, (k : ℝ) * (2 * Real.pi) + x i ∈ Ico 0 (2 * Real.pi) := by
    intro i
    obtain ⟨m, ⟨hm₁, hm₂⟩, hm_uniq⟩ := existsUnique_shift_int 0 (x i / (2 * Real.pi))
    refine ⟨-m, ?_, ?_⟩
    · have h1 : 0 ≤ (x i / (2 * Real.pi) - m) * (2 * Real.pi) := mul_nonneg hm₁ hpi.le
      have h2 : (x i / (2 * Real.pi) - m) * (2 * Real.pi) < 1 * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right (by linarith) hpi
      have heq : (-m : ℤ) * (2 * Real.pi) + x i = (x i / (2 * Real.pi) - m) * (2 * Real.pi) := by
        push_cast; field_simp; ring
      exact ⟨by linarith, by linarith⟩
    · intro k ⟨hk₁, hk₂⟩
      have hkm : -k = m := hm_uniq (-k) <| by
        dsimp only
        rw [show x i / (2 * Real.pi) - ((-k : ℤ) : ℝ) =
            ((k : ℝ) * (2 * Real.pi) + x i) / (2 * Real.pi) by push_cast; field_simp; ring]
        exact ⟨div_nonneg hk₁ hpi.le, by rw [zero_add, div_lt_one hpi]; exact hk₂⟩
      omega
  choose k hk hk_uniq using hex
  refine ⟨⟨WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi), fun i ↦ ⟨k i, rfl⟩⟩, hk, ?_⟩
  rintro ⟨g, hg⟩ hgx; refine Subtype.ext ?_; ext i
  rcases hg i with ⟨m, hm⟩
  rw [hm, hk_uniq i m (by simpa [hm] using hgx i)]

private lemma periodic_vadd_of_update {α : Type*} {F : (Fin 3 → ℝ) → α}
    (hF : ∀ θ i, F (Function.update θ i (θ i + 2 * Real.pi)) = F θ) :
    ∀ (g : twoPiLattice3) (x : EuclideanSpace ℝ (Fin 3)),
      F ((g +ᵥ x : EuclideanSpace ℝ (Fin 3))) = F x := by
  have hint : ∀ (θ : Fin 3 → ℝ) (i : Fin 3) (k : ℤ),
      F (Function.update θ i (θ i + (k : ℝ) * (2 * Real.pi))) = F θ := by
    intro θ i k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show Function.update θ i (θ i + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update θ i (θ i + ((n : ℤ) : ℝ) * (2 * Real.pi))) i
            (Function.update θ i (θ i + ((n : ℤ) : ℝ) * (2 * Real.pi)) i + 2 * Real.pi) by
        rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring, hF, ih]
    | pred n ih =>
      have hstep := hF (Function.update θ i (θ i + ((- (n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) i
      rw [show Function.update
          (Function.update θ i (θ i + ((- (n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) i
          (Function.update θ i (θ i + ((- (n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) i + 2 * Real.pi) =
          Function.update θ i (θ i + ((- (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) by
        rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring] at hstep
      exact hstep.symm.trans ih
  intro ⟨g, hg⟩ x
  rcases hg 0 with ⟨k₀, hk₀⟩; rcases hg 1 with ⟨k₁, hk₁⟩; rcases hg 2 with ⟨k₂, hk₂⟩
  let θ : Fin 3 → ℝ := x
  let θ₀ := Function.update θ 0 (θ 0 + (k₀ : ℝ) * (2 * Real.pi))
  let θ₁ := Function.update θ₀ 1 (θ₀ 1 + (k₁ : ℝ) * (2 * Real.pi))
  let θ₂ := Function.update θ₁ 2 (θ₁ 2 + (k₂ : ℝ) * (2 * Real.pi))
  change F ((g + x : EuclideanSpace ℝ (Fin 3))) = F θ
  rw [show ((g + x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) = θ₂ by
    ext i; fin_cases i <;> simp [θ₂, θ₁, θ₀, θ, hk₀, hk₁, hk₂, add_comm]]
  exact (hint θ₁ 2 k₂).trans ((hint θ₀ 1 k₁).trans (hint θ 0 k₀))

/-- Lebesgue integral over `[0, 2π)³ ⊂ (Fin 3 → ℝ)` equals the integral over `prismP` for any
coordinatewise `2π`-periodic function `F : (Fin 3 → ℝ) → ℝ≥0∞`. -/
theorem lintegral_cube_eq_lintegral_prismP {F : (Fin 3 → ℝ) → ℝ≥0∞}
    (hF_per : ∀ θ i, F (Function.update θ i (θ i + 2 * Real.pi)) = F θ) :
    ∫⁻ θ in pi univ (fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi)), F θ =
      ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismP, F θ := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have hcube := hmp.setLIntegral_comp_preimage_emb hemb F
    (pi univ fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi))
  rw [show (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      pi univ (fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi)) = twoPiCube3 by ext x; simp [twoPiCube3]]
    at hcube
  rw [← hcube]
  exact isAddFundamentalDomain_twoPiCube3.setLIntegral_eq isAddFundamentalDomain_prismP
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ F x) (periodic_vadd_of_update hF_per)

/-- Lebesgue integral over `prismP` equals the integral over `prismPShift` for any coordinatewise
`2π`-periodic function `F : (Fin 3 → ℝ) → ℝ≥0∞`. -/
theorem lintegral_prismP_eq_lintegral_prismPShift {F : (Fin 3 → ℝ) → ℝ≥0∞}
    (hF_per : ∀ θ i, F (Function.update θ i (θ i + 2 * Real.pi)) = F θ) :
    ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismP, F θ =
      ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismPShift, F θ :=
  isAddFundamentalDomain_prismP.setLIntegral_eq isAddFundamentalDomain_prismPShift
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ F x) (periodic_vadd_of_update hF_per)

/-- Bochner integral over `[0, 2π)³ ⊂ (Fin 3 → ℝ)` equals the integral over `prismP` for any
coordinatewise `2π`-periodic function `F : (Fin 3 → ℝ) → ℂ`. -/
theorem integral_cube_eq_integral_prismP {F : (Fin 3 → ℝ) → ℂ}
    (hF_per : ∀ θ i, F (Function.update θ i (θ i + 2 * Real.pi)) = F θ) :
    ∫ θ in pi univ (fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi)), F θ =
      ∫ θ : EuclideanSpace ℝ (Fin 3) in prismP, F θ := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  rw [← show (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) '' twoPiCube3 =
      pi univ (fun _ : Fin 3 ↦ Ico 0 (2 * Real.pi)) by
    ext y; simp only [mem_image, twoPiCube3, mem_ofPred_eq, mem_univ_pi]
    exact ⟨fun ⟨x, hx, hxy⟩ i ↦ hxy ▸ hx i, fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩⟩,
    hmp.setIntegral_image_emb hemb]
  exact isAddFundamentalDomain_twoPiCube3.setIntegral_eq isAddFundamentalDomain_prismP
    (periodic_vadd_of_update hF_per)

/-- Bochner integral over `prismP` equals the integral over `prismPShift` for any coordinatewise
`2π`-periodic function `F : (Fin 3 → ℝ) → ℂ`. -/
theorem integral_prismP_eq_integral_prismPShift {F : (Fin 3 → ℝ) → ℂ}
    (hF_per : ∀ θ i, F (Function.update θ i (θ i + 2 * Real.pi)) = F θ) :
    ∫ θ : EuclideanSpace ℝ (Fin 3) in prismP, F θ =
      ∫ θ : EuclideanSpace ℝ (Fin 3) in prismPShift, F θ :=
  isAddFundamentalDomain_prismP.setIntegral_eq isAddFundamentalDomain_prismPShift
    (periodic_vadd_of_update hF_per)

/-! ### 2. Hyperplane Linear Isometry, Hausdorff Measure, and Fubini on `prismP` / `prismPShift` -/

/-- Orthonormal coordinate map `u ↦ u₀ e₁ + u₁ e₂` from `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 3)` (whose image is `hyperplaneH`). -/
noncomputable def hyperplaneMap (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (u 0) • polarBasisE1 + (u 1) • polarBasisE2

theorem hyperplaneMap_def (u : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneMap u = (u 0) • polarBasisE1 + (u 1) • polarBasisE2 := rfl

/-- Every value of `hyperplaneMap` belongs to `hyperplaneH`. -/
theorem hyperplaneMap_mem_H (u : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneMap u ∈ hyperplaneH :=
  hyperplaneH.add_mem (hyperplaneH.smul_mem _ polarBasisE1_mem_H)
    (hyperplaneH.smul_mem _ polarBasisE2_mem_H)

@[simp, grind =]
theorem hyperplaneMap_zero : hyperplaneMap 0 = 0 := by simp [hyperplaneMap]

@[simp, grind =]
theorem hyperplaneMap_add (u v : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneMap (u + v) = hyperplaneMap u + hyperplaneMap v := by
  simp only [hyperplaneMap, PiLp.add_apply]; module

@[simp, grind =]
theorem hyperplaneMap_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneMap (u - v) = hyperplaneMap u - hyperplaneMap v := by
  simp only [hyperplaneMap, PiLp.sub_apply]; module

@[simp, grind =]
theorem hyperplaneMap_neg (u : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneMap (-u) = -hyperplaneMap u := by
  simp only [hyperplaneMap, PiLp.neg_apply]; module

@[simp, grind =]
theorem hyperplaneMap_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneMap (c • u) = c • hyperplaneMap u := by
  simp only [hyperplaneMap, PiLp.smul_apply, smul_eq_mul]; module

@[simp, grind =]
theorem norm_hyperplaneMap (u : EuclideanSpace ℝ (Fin 2)) : ‖hyperplaneMap u‖ = ‖u‖ := by
  have hsq : ‖hyperplaneMap u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [hyperplaneMap, @norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, norm_polarBasisE1, norm_polarBasisE2, mul_one,
      inner_smul_left, inner_smul_right, conj_trivial, inner_polarBasisE1_E2, mul_zero, add_zero,
      sq_abs]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg (hyperplaneMap u), norm_nonneg u]

/-- `hyperplaneMap` is an isometry into `EuclideanSpace ℝ (Fin 3)`. -/
theorem isometry_hyperplaneMap : Isometry hyperplaneMap :=
  AddMonoidHomClass.isometry_of_norm
    (AddMonoidHom.mk' hyperplaneMap hyperplaneMap_add) norm_hyperplaneMap

/-- Continuity of `hyperplaneMap`. -/
@[fun_prop]
theorem continuous_hyperplaneMap : Continuous hyperplaneMap := isometry_hyperplaneMap.continuous

/-- Measurability of `hyperplaneMap`. -/
@[fun_prop]
theorem measurable_hyperplaneMap : Measurable hyperplaneMap := continuous_hyperplaneMap.measurable

/-- Compatibility of `hyperplaneMap` with polar coordinates `polarTheta`. -/
@[simp]
theorem hyperplaneMap_polar (s α : ℝ) :
    hyperplaneMap (WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α]) = polarTheta s α := rfl

private lemma inner_hyperplaneMap_diagVec3 (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪hyperplaneMap u, diagVec3⟫_ℝ = 0 := by
  have h1 : ⟪polarBasisE1, diagVec3⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, polarBasisE1_apply_zero, polarBasisE1_apply_one,
      polarBasisE1_apply_two, diagVec3_apply]; ring
  have h2 : ⟪polarBasisE2, diagVec3⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, polarBasisE2_apply_zero, polarBasisE2_apply_one,
      polarBasisE2_apply_two, diagVec3_apply]; ring
  rw [hyperplaneMap, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; ring

/-- Linear isometry equivalence between `EuclideanSpace ℝ (Fin 2)` and the zero-sum hyperplane
`hyperplaneH`. -/
noncomputable def hyperplaneEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] hyperplaneH where
  toFun u := ⟨hyperplaneMap u, hyperplaneMap_mem_H u⟩
  invFun θ := WithLp.toLp 2 ![⟪(θ : EuclideanSpace ℝ (Fin 3)), polarBasisE1⟫_ℝ,
    ⟪(θ : EuclideanSpace ℝ (Fin 3)), polarBasisE2⟫_ℝ]
  map_add' u v := Subtype.ext (hyperplaneMap_add u v)
  map_smul' c u := Subtype.ext (hyperplaneMap_smul c u)
  left_inv u := by
    ext i; fin_cases i
    · change ⟪(u 0) • polarBasisE1 + (u 1) • polarBasisE2, polarBasisE1⟫_ℝ = u 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_polarBasisE1, inner_polarBasisE2_E1]; ring
    · change ⟪(u 0) • polarBasisE1 + (u 1) • polarBasisE2, polarBasisE2⟫_ℝ = u 1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_polarBasisE2, inner_polarBasisE1_E2]; ring
  right_inv θ := by
    rcases θ with ⟨x, hx⟩; rw [mem_hyperplaneH_iff] at hx; refine Subtype.ext ?_
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := by positivity
    have hne6 : Real.sqrt 6 ≠ 0 := by positivity
    have hi1 : ⟪x, polarBasisE1⟫_ℝ = (x 0 - x 1) / Real.sqrt 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, polarBasisE1_apply_zero, polarBasisE1_apply_one,
        polarBasisE1_apply_two]; ring
    have hi2 : ⟪x, polarBasisE2⟫_ℝ = (x 0 + x 1 - 2 * x 2) / Real.sqrt 6 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, polarBasisE2_apply_zero, polarBasisE2_apply_one,
        polarBasisE2_apply_two]; ring
    ext i; fin_cases i
    · change ⟪x, polarBasisE1⟫_ℝ * polarBasisE1 0 + ⟪x, polarBasisE2⟫_ℝ * polarBasisE2 0 = x 0
      rw [hi1, hi2, polarBasisE1_apply_zero, polarBasisE2_apply_zero]; field_simp; rw [h2, h6]
      linarith
    · change ⟪x, polarBasisE1⟫_ℝ * polarBasisE1 1 + ⟪x, polarBasisE2⟫_ℝ * polarBasisE2 1 = x 1
      rw [hi1, hi2, polarBasisE1_apply_one, polarBasisE2_apply_one]; field_simp; rw [h2, h6]
      linarith
    · change ⟪x, polarBasisE1⟫_ℝ * polarBasisE1 2 + ⟪x, polarBasisE2⟫_ℝ * polarBasisE2 2 = x 2
      rw [hi1, hi2, polarBasisE1_apply_two, polarBasisE2_apply_two, mul_zero, zero_add]
      field_simp; rw [h6]; linarith
  norm_map' u := norm_hyperplaneMap u

@[simp, grind =]
theorem coe_hyperplaneEquiv (u : EuclideanSpace ℝ (Fin 2)) :
    (hyperplaneEquiv u : EuclideanSpace ℝ (Fin 3)) = hyperplaneMap u := rfl

/-- The range of `hyperplaneMap` is the zero-sum hyperplane `hyperplaneH`. -/
theorem range_hyperplaneMap :
    range hyperplaneMap = (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ hyperplaneMap_mem_H u, fun hx ↦
    ⟨hyperplaneEquiv.symm ⟨x, hx⟩, congr_arg Subtype.val (hyperplaneEquiv.apply_symm_apply _)⟩⟩

/-- Pushforward of 2D Lebesgue measure under `hyperplaneMap` equals the 2-dimensional Euclidean
Hausdorff measure `μHE[2]` restricted to `hyperplaneH`. -/
theorem map_hyperplaneMap_volume_eq_hausdorff :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).map hyperplaneMap =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict hyperplaneH := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    isometry_hyperplaneMap.map_euclideanHausdorffMeasure, range_hyperplaneMap]

/-- For any set `S ⊆ EuclideanSpace ℝ (Fin 2)`, `μHE[2] (hyperplaneMap '' S) = volume S`. -/
theorem euclideanHausdorffMeasure_image_hyperplaneMap (S : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] (hyperplaneMap '' S) = volume S := by
  rw [isometry_hyperplaneMap.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]

/-- Lebesgue integral over a measurable set `S ⊆ EuclideanSpace ℝ (Fin 2)` equals the
`μHE[2]`-integral over `hyperplaneMap '' S` in `hyperplaneH`. -/
theorem setLIntegral_hyperplaneMap_eq_hausdorff {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ u in S, G (hyperplaneMap u) = ∫⁻ θ in hyperplaneMap '' S, G θ ∂μHE[2] := by
  have hemb := isometry_hyperplaneMap.isClosedEmbedding.measurableEmbedding
  have hsub : hyperplaneMap '' S ⊆ (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← range_hyperplaneMap]; exact image_subset_range _ _
  calc
    ∫⁻ u in S, G (hyperplaneMap u)
      = ∫⁻ u in hyperplaneMap ⁻¹' (hyperplaneMap '' S), G (hyperplaneMap u) := by
          rw [preimage_image_eq S isometry_hyperplaneMap.injective]
    _ = ∫⁻ θ in hyperplaneMap '' S, G θ ∂(volume.map hyperplaneMap) := by
          rw [hemb.restrict_map, hemb.lintegral_map]
    _ = ∫⁻ θ in hyperplaneMap '' S, G θ ∂μHE[2] := by
          rw [map_hyperplaneMap_volume_eq_hausdorff,
            Measure.restrict_restrict (hemb.measurableSet_image.mpr hS), inter_eq_left.mpr hsub]

/-- Bochner integral over a measurable set `S ⊆ EuclideanSpace ℝ (Fin 2)` equals the
`μHE[2]`-integral over `hyperplaneMap '' S` in `hyperplaneH`. -/
theorem setIntegral_hyperplaneMap_eq_hausdorff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (G : EuclideanSpace ℝ (Fin 3) → E) :
    ∫ u in S, G (hyperplaneMap u) = ∫ θ in hyperplaneMap '' S, G θ ∂μHE[2] := by
  have hemb := isometry_hyperplaneMap.isClosedEmbedding.measurableEmbedding
  have hsub : hyperplaneMap '' S ⊆ (hyperplaneH : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← range_hyperplaneMap]; exact image_subset_range _ _
  have hmap := hemb.setIntegral_map (μ := volume) G (hyperplaneMap '' S)
  rw [map_hyperplaneMap_volume_eq_hausdorff,
    Measure.restrict_restrict (hemb.measurableSet_image.mpr hS), inter_eq_left.mpr hsub,
    preimage_image_eq S isometry_hyperplaneMap.injective] at hmap
  exact hmap.symm

/-- Orthogonal prism coordinate map `(u, t) ↦ hyperplaneMap u + t • (1, 1, 1)`. -/
noncomputable def prismCoordMap (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  hyperplaneMap p.1 + p.2 • diagVec3

theorem prismCoordMap_def (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    prismCoordMap p = hyperplaneMap p.1 + p.2 • diagVec3 := rfl

@[simp, grind =]
theorem prismCoordMap_apply (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    prismCoordMap (u, t) = hyperplaneMap u + t • diagVec3 := rfl

/-- Preimage half-open parallelogram `C₂ = hyperplaneMap ⁻¹' domainCHalfOpen` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def domainC2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  hyperplaneMap ⁻¹' domainCHalfOpen

theorem domainC2_def : domainC2 = hyperplaneMap ⁻¹' domainCHalfOpen := rfl

/-- Preimage shifted parallelogram `C₂' = hyperplaneMap ⁻¹' domainCShift` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def domainCShift2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  hyperplaneMap ⁻¹' domainCShift

theorem domainCShift2_def : domainCShift2 = hyperplaneMap ⁻¹' domainCShift := rfl

/-- Image of `domainC2` under `hyperplaneMap` is `domainCHalfOpen`. -/
theorem image_hyperplaneMap_domainC2 : hyperplaneMap '' domainC2 = domainCHalfOpen := by
  rw [domainC2, image_preimage_eq_inter_range, range_hyperplaneMap,
    inter_eq_left.mpr domainCHalfOpen_subset_H]

/-- Image of `domainCShift2` under `hyperplaneMap` is `domainCShift`. -/
theorem image_hyperplaneMap_domainCShift2 : hyperplaneMap '' domainCShift2 = domainCShift := by
  rw [domainCShift2, image_preimage_eq_inter_range, range_hyperplaneMap,
    inter_eq_left.mpr domainCShift_subset_H]

private noncomputable def prismIsoEquiv :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := hyperplaneMap p.ofLp.1 + (p.ofLp.2 / Real.sqrt 3) • diagVec3
  invFun x := WithLp.toLp 2
    (hyperplaneEquiv.symm ⟨projH x, projH_mem_hyperplaneH x⟩, (x 0 + x 1 + x 2) / Real.sqrt 3)
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, hyperplaneMap_add]
    rw [add_div, add_smul]; abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, hyperplaneMap_smul,
      RingHom.id_apply, smul_eq_mul]
    rw [mul_div_assoc, ← smul_smul, smul_add]
  left_inv p := by
    apply WithLp.ofLp_injective 2; rcases p with ⟨u, s⟩; ext
    · change (hyperplaneEquiv.symm
        ⟨projH (hyperplaneMap u + (s / Real.sqrt 3) • diagVec3), _⟩) _ = _
      have hproj : projH (hyperplaneMap u + (s / Real.sqrt 3) • diagVec3) = hyperplaneMap u := by
        rw [projH_add_diagVec3, projH_of_mem_hyperplaneH (hyperplaneMap_mem_H u)]
      rw [show (⟨projH (hyperplaneMap u + (s / Real.sqrt 3) • diagVec3),
          projH_mem_hyperplaneH _⟩ : hyperplaneH) = hyperplaneEquiv u from Subtype.ext hproj,
        hyperplaneEquiv.symm_apply_apply]
    · dsimp only
      have hsumH := (mem_hyperplaneH_iff _).mp (hyperplaneMap_mem_H u)
      have hne3 : Real.sqrt 3 ≠ 0 := by positivity
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagVec3_apply, mul_one]
      rw [show (hyperplaneMap u 0 + s / Real.sqrt 3) + (hyperplaneMap u 1 + s / Real.sqrt 3) +
          (hyperplaneMap u 2 + s / Real.sqrt 3) = 3 * (s / Real.sqrt 3) by linarith]
      field_simp; rw [h3]; ring
  right_inv x := by
    have hproj : hyperplaneMap (hyperplaneEquiv.symm ⟨projH x, projH_mem_hyperplaneH x⟩) =
        projH x :=
      congr_arg Subtype.val (hyperplaneEquiv.apply_symm_apply ⟨projH x, projH_mem_hyperplaneH x⟩)
    dsimp only; rw [hproj, projH_def, div_div, ← sq, Real.sq_sqrt (by norm_num), sub_add_cancel]
  norm_map' p := by
    rcases p with ⟨u, s⟩
    change ‖hyperplaneMap u + (s / Real.sqrt 3) • diagVec3‖ =
      ‖(WithLp.toLp 2 (u, s) : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))‖
    have hsq : ‖hyperplaneMap u + (s / Real.sqrt 3) • diagVec3‖ ^ 2 =
        ‖(WithLp.toLp 2 (u, s) : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))‖ ^ 2 := by
      rw [@norm_add_sq_real, inner_smul_right, inner_hyperplaneMap_diagVec3, mul_zero, mul_zero,
        add_zero, norm_hyperplaneMap, norm_smul, norm_diagVec3, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3), div_mul_cancel₀ _ (by positivity),
        sq_abs, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (hyperplaneMap u + (s / Real.sqrt 3) • diagVec3),
      norm_nonneg (WithLp.toLp 2 (u, s) : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))]

private noncomputable def prismScaleEquiv :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 2)))
    (Homeomorph.mulLeft₀ (Real.sqrt 3) (by positivity)).toMeasurableEquiv).trans
    ((MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).trans
      prismIsoEquiv.toHomeomorph.toMeasurableEquiv)

private lemma prismScaleEquiv_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    prismScaleEquiv p = prismCoordMap p := by
  change hyperplaneMap p.1 + ((Real.sqrt 3 * p.2) / Real.sqrt 3) • diagVec3 =
    hyperplaneMap p.1 + p.2 • diagVec3
  rw [mul_div_cancel_left₀ p.2 (by positivity)]

private lemma measurableEmbedding_prismCoordMap : MeasurableEmbedding prismCoordMap := by
  rw [show (prismCoordMap : EuclideanSpace ℝ (Fin 2) × ℝ → _) = prismScaleEquiv from
    funext fun p ↦ (prismScaleEquiv_apply p).symm]
  exact prismScaleEquiv.measurableEmbedding

private lemma volume_eq_sqrt3_map_prismCoordMap :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ENNReal.ofReal (Real.sqrt 3) •
        (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)).map prismCoordMap := by
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)).map prismCoordMap =
      ENNReal.ofReal (1 / Real.sqrt 3) • volume := by
    rw [show (prismCoordMap : EuclideanSpace ℝ (Fin 2) × ℝ → _) = prismScaleEquiv from
      funext fun p ↦ (prismScaleEquiv_apply p).symm]
    let e1 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 2)))
      (Homeomorph.mulLeft₀ (Real.sqrt 3) (by positivity)).toMeasurableEquiv
    let e2 := (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).trans
      prismIsoEquiv.toHomeomorph.toMeasurableEquiv
    have hmp2 : MeasurePreserving e2 volume volume :=
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ).trans
        prismIsoEquiv.measurePreserving
    change ((volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)).map (e2 ∘ e1)) = _
    rw [← Measure.map_map e2.measurable e1.measurable]
    have he1 : (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)).map e1 =
        ENNReal.ofReal (1 / Real.sqrt 3) • volume := by
      rw [Measure.volume_eq_prod]
      change (Measure.prod volume volume).map (Prod.map id (Real.sqrt 3 * ·)) = _
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul _), Measure.map_id,
        Real.map_volume_mul_left (by positivity : Real.sqrt 3 ≠ 0), Measure.prod_smul_right,
        abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < Real.sqrt 3)), one_div]
    rw [he1, Measure.map_smul _ e2.measurable.aemeasurable, hmp2.map_eq]
  rw [hmap, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    mul_one_div_cancel (by positivity : Real.sqrt 3 ≠ 0), ENNReal.ofReal_one, one_smul]

private lemma image_prismCoordMap (S : Set (EuclideanSpace ℝ (Fin 2))) (T : Set ℝ) :
    prismCoordMap '' (S ×ˢ T) = {x | ∃ θ ∈ hyperplaneMap '' S, ∃ t ∈ T, x = θ + t • diagVec3} := by
  ext x; simp only [mem_image, mem_prod, Prod.exists, prismCoordMap_apply, mem_ofPred_eq]
  exact ⟨fun ⟨u, t, ⟨hu, ht⟩, h⟩ ↦ ⟨hyperplaneMap u, ⟨u, hu, rfl⟩, t, ht, h.symm⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, t, ht, h⟩ ↦ ⟨u, t, ⟨hu, ht⟩, h.symm⟩⟩

/-- Fubini-Tonelli formula for `∫⁻` on any prism over `S ⊆ EuclideanSpace ℝ (Fin 2)` with
Jacobian factor `√3`. -/
theorem setLIntegral_prismCoordMap (S : Set (EuclideanSpace ℝ (Fin 2))) (T : Set ℝ)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in prismCoordMap '' (S ×ˢ T), F x =
      ENNReal.ofReal (Real.sqrt 3) *
        ∫⁻ u in S, ∫⁻ t in T, F (hyperplaneMap u + t • diagVec3) := by
  have hemb := measurableEmbedding_prismCoordMap
  conv_lhs => rw [volume_eq_sqrt3_map_prismCoordMap]
  rw [Measure.restrict_smul, lintegral_smul_measure, hemb.restrict_map,
    preimage_image_eq _ hemb.injective, hemb.lintegral_map, Measure.volume_eq_prod,
    setLIntegral_prod (fun p ↦ F (prismCoordMap p)) (hF.comp hemb.measurable).aemeasurable]
  rfl

/-- Fubini-Tonelli formula for `∫⁻` on `prismP` with Jacobian factor `√3`. -/
theorem lintegral_prismP_eq {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in prismP, F x =
      ENNReal.ofReal (Real.sqrt 3) *
        ∫⁻ u in domainC2, ∫⁻ t in Ico 0 (2 * Real.pi), F (hyperplaneMap u + t • diagVec3) := by
  rw [← show prismCoordMap '' (domainC2 ×ˢ Ico 0 (2 * Real.pi)) = prismP by
    rw [image_prismCoordMap, image_hyperplaneMap_domainC2, prismP_def]]
  exact setLIntegral_prismCoordMap domainC2 (Ico 0 (2 * Real.pi)) hF

/-- Fubini-Tonelli formula for `∫⁻` on `prismPShift` with Jacobian factor `√3`. -/
theorem lintegral_prismPShift_eq {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in prismPShift, F x =
      ENNReal.ofReal (Real.sqrt 3) *
        ∫⁻ u in domainCShift2,
          ∫⁻ t in Ico 0 (2 * Real.pi), F (hyperplaneMap u + t • diagVec3) := by
  rw [← show prismCoordMap '' (domainCShift2 ×ˢ Ico 0 (2 * Real.pi)) = prismPShift by
    rw [image_prismCoordMap, image_hyperplaneMap_domainCShift2, prismPShift_def]]
  exact setLIntegral_prismCoordMap domainCShift2 (Ico 0 (2 * Real.pi)) hF

/-- Fubini formula for Bochner integrals on any prism `prismCoordMap '' (S ×ˢ T)` with Jacobian
factor `√3`. -/
theorem setIntegral_prismCoordMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (EuclideanSpace ℝ (Fin 2))) (T : Set ℝ) {F : EuclideanSpace ℝ (Fin 3) → E}
    (hF : IntegrableOn F (prismCoordMap '' (S ×ˢ T)) volume) :
    ∫ x in prismCoordMap '' (S ×ˢ T), F x =
      Real.sqrt 3 • ∫ u in S, ∫ t in T, F (hyperplaneMap u + t • diagVec3) := by
  have hemb := measurableEmbedding_prismCoordMap
  have hpre : prismCoordMap ⁻¹' (prismCoordMap '' (S ×ˢ T)) = S ×ˢ T :=
    preimage_image_eq _ hemb.injective
  have hint_prod : IntegrableOn (fun p ↦ F (prismCoordMap p)) (S ×ˢ T) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    rw [IntegrableOn, volume_eq_sqrt3_map_prismCoordMap, Measure.restrict_smul,
      integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
        ENNReal.ofReal_ne_top, hemb.restrict_map, hpre, hemb.integrable_map_iff] at hF
    exact hF
  conv_lhs => rw [volume_eq_sqrt3_map_prismCoordMap]
  rw [Measure.restrict_smul, integral_smul_measure, hemb.setIntegral_map F, hpre,
    Measure.volume_eq_prod, setIntegral_prod _ hint_prod, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Fubini formula for Bochner integrals on `prismP` with Jacobian factor `√3`. -/
theorem integral_prismP_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 3) → E} (hF : IntegrableOn F prismP volume) :
    ∫ x in prismP, F x =
      Real.sqrt 3 • ∫ u in domainC2, ∫ t in Ico 0 (2 * Real.pi),
        F (hyperplaneMap u + t • diagVec3) := by
  have himg : prismCoordMap '' (domainC2 ×ˢ Ico 0 (2 * Real.pi)) = prismP := by
    rw [image_prismCoordMap, image_hyperplaneMap_domainC2, prismP_def]
  rw [← himg] at hF ⊢
  exact setIntegral_prismCoordMap domainC2 (Ico 0 (2 * Real.pi)) hF

/-- Fubini formula for Bochner integrals on `prismPShift` with Jacobian factor `√3`. -/
theorem integral_prismPShift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 3) → E} (hF : IntegrableOn F prismPShift volume) :
    ∫ x in prismPShift, F x =
      Real.sqrt 3 • ∫ u in domainCShift2, ∫ t in Ico 0 (2 * Real.pi),
        F (hyperplaneMap u + t • diagVec3) := by
  have himg : prismCoordMap '' (domainCShift2 ×ˢ Ico 0 (2 * Real.pi)) = prismPShift := by
    rw [image_prismCoordMap, image_hyperplaneMap_domainCShift2, prismPShift_def]
  rw [← himg] at hF ⊢
  exact setIntegral_prismCoordMap domainCShift2 (Ico 0 (2 * Real.pi)) hF

/-! ### 3. Four-Ball Decomposition, `weightA` Separation, and Polar Integration -/

/-- Shifted fourth center `c₄' = v₁ + v₂ = (π / 3, π / 3, -2π / 3)` in `hyperplaneH`, congruent
to `center4` modulo `2Λ`. -/
noncomputable def center4Shift : EuclideanSpace ℝ (Fin 3) := latticeV1 + latticeV2

theorem center4Shift_def : center4Shift = latticeV1 + latticeV2 := rfl

/-- Membership of `center4Shift` in `hyperplaneH`. -/
theorem center4Shift_mem_H : center4Shift ∈ hyperplaneH :=
  hyperplaneH.add_mem latticeV1_mem_H latticeV2_mem_H

/-- Identity `center4Shift = center4 + 2 • latticeV1 + 2 • latticeV2` modulo `2Λ`. -/
theorem center4Shift_eq_center4_add_two_lattice :
    center4Shift = center4 + (2 : ℝ) • latticeV1 + (2 : ℝ) • latticeV2 := by
  rw [center4Shift_def, center4_eq_neg_add]; module

/-- Exact agreement `weightA (center4Shift + θ) = weightA (center4 + θ)` by `2Λ`-periodicity. -/
theorem weightA_center4Shift_add (θ : EuclideanSpace ℝ (Fin 3)) :
    weightA ((center4Shift + θ : EuclideanSpace ℝ (Fin 3))) =
      weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))) := by
  rw [show center4Shift + θ = (center4 + θ + (2 : ℝ) • latticeV1) + (2 : ℝ) • latticeV2 by
    rw [center4Shift_eq_center4_add_two_lattice]; abel,
    weightA_add_two_latticeV2, weightA_add_two_latticeV1]

/-- Preimage vector `v₁` in `EuclideanSpace ℝ (Fin 2)` under `hyperplaneMap`. -/
noncomputable def latticeU1 : EuclideanSpace ℝ (Fin 2) :=
  hyperplaneEquiv.symm ⟨latticeV1, latticeV1_mem_H⟩

/-- Preimage vector `v₂` in `EuclideanSpace ℝ (Fin 2)` under `hyperplaneMap`. -/
noncomputable def latticeU2 : EuclideanSpace ℝ (Fin 2) :=
  hyperplaneEquiv.symm ⟨latticeV2, latticeV2_mem_H⟩

theorem latticeU1_def : latticeU1 = hyperplaneEquiv.symm ⟨latticeV1, latticeV1_mem_H⟩ := rfl
theorem latticeU2_def : latticeU2 = hyperplaneEquiv.symm ⟨latticeV2, latticeV2_mem_H⟩ := rfl

@[simp, grind =]
theorem hyperplaneMap_latticeU1 : hyperplaneMap latticeU1 = latticeV1 :=
  congr_arg Subtype.val (hyperplaneEquiv.apply_symm_apply ⟨latticeV1, latticeV1_mem_H⟩)

@[simp, grind =]
theorem hyperplaneMap_latticeU2 : hyperplaneMap latticeU2 = latticeV2 :=
  congr_arg Subtype.val (hyperplaneEquiv.apply_symm_apply ⟨latticeV2, latticeV2_mem_H⟩)

/-- The four 2D ball centers `u₀ = 0`, `u₁ = u(v₁)`, `u₂ = u(v₂)`, `u₃ = u(v₁ + v₂)` in
`EuclideanSpace ℝ (Fin 2)` corresponding to `center1`, `center2`, `center3`, `center4Shift`. -/
noncomputable def ballCenter2D : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => latticeU1
  | 2 => latticeU2
  | 3 => latticeU1 + latticeU2

@[simp, grind =] theorem ballCenter2D_zero : ballCenter2D 0 = 0 := rfl
@[simp, grind =] theorem ballCenter2D_one : ballCenter2D 1 = latticeU1 := rfl
@[simp, grind =] theorem ballCenter2D_two : ballCenter2D 2 = latticeU2 := rfl
@[simp, grind =] theorem ballCenter2D_three : ballCenter2D 3 = latticeU1 + latticeU2 := rfl

theorem hyperplaneMap_ballCenter2D_zero : hyperplaneMap (ballCenter2D 0) = center1 := by
  simp [center1_def]

theorem hyperplaneMap_ballCenter2D_one : hyperplaneMap (ballCenter2D 1) = center2 := by
  simp [center2_def]

theorem hyperplaneMap_ballCenter2D_two : hyperplaneMap (ballCenter2D 2) = center3 := by
  simp [center3_def]

theorem hyperplaneMap_ballCenter2D_three : hyperplaneMap (ballCenter2D 3) = center4Shift := by
  simp [center4Shift_def]

private lemma norm_sq_comb_latticeV (c d : ℝ) :
    ‖c • latticeV1 + d • latticeV2‖ ^ 2 = (2 * Real.pi ^ 2 / 3) * (c ^ 2 - c * d + d ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeV1_apply_zero,
    latticeV1_apply_one, latticeV1_apply_two, latticeV2_apply_zero, latticeV2_apply_one,
    latticeV2_apply_two]; ring

private lemma abs_lt_half_of_norm_comb_latticeV_lt {c d ε : ℝ} (hε : ε ≤ 1 / 20)
    (h : ‖c • latticeV1 + d • latticeV2‖ < ε) : |c| < 1 / 2 ∧ |d| < 1 / 2 := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg _) h
  have hsq : ‖c • latticeV1 + d • latticeV2‖ ^ 2 ≤ ε ^ 2 := by
    nlinarith [norm_nonneg (c • latticeV1 + d • latticeV2)]
  rw [norm_sq_comb_latticeV] at hsq
  have hpi3 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have heps2 : ε ^ 2 ≤ (1 / 400 : ℝ) := by nlinarith
  have hc_quad : (3 / 4) * c ^ 2 ≤ c ^ 2 - c * d + d ^ 2 := by nlinarith [sq_nonneg (c / 2 - d)]
  have hd_quad : (3 / 4) * d ^ 2 ≤ c ^ 2 - c * d + d ^ 2 := by nlinarith [sq_nonneg (d / 2 - c)]
  have hcsq : c ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg c]
  have hdsq : d ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg d]
  exact ⟨by rw [← sq_abs] at hcsq; nlinarith [abs_nonneg c],
    by rw [← sq_abs] at hdsq; nlinarith [abs_nonneg d]⟩

/-- Characterization of `domainCShift2` in the lattice basis `(2 latticeU1, 2 latticeU2)`. -/
theorem mem_domainCShift2_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ domainCShift2 ↔
      ∃ a b : ℝ, a ∈ Ico (-1 / 4) (3 / 4) ∧ b ∈ Ico (-1 / 4) (3 / 4) ∧
        u = a • ((2 : ℝ) • latticeU1) + b • ((2 : ℝ) • latticeU2) := by
  simp only [domainCShift2, mem_preimage, domainCShift, mem_ofPred_eq]
  exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha, hb, isometry_hyperplaneMap.injective (by simp [h])⟩,
    fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ha, hb, by simp [h]⟩⟩

private lemma exists_comb_latticeU (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ c d : ℝ, u = c • latticeU1 + d • latticeU2 := by
  let x := hyperplaneMap u
  have hx : x 0 + x 1 + x 2 = 0 := (mem_hyperplaneH_iff x).mp (hyperplaneMap_mem_H u)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨(x 0 - x 2) / Real.pi, (x 1 - x 2) / Real.pi, isometry_hyperplaneMap.injective ?_⟩
  simp only [hyperplaneMap_add, hyperplaneMap_smul, hyperplaneMap_latticeU1,
    hyperplaneMap_latticeU2]
  change x = ((x 0 - x 2) / Real.pi) • latticeV1 + ((x 1 - x 2) / Real.pi) • latticeV2
  ext i; fin_cases i
  · change x 0 = (x 0 - x 2) / Real.pi * (2 * Real.pi / 3) + (x 1 - x 2) / Real.pi * -(Real.pi / 3)
    field_simp; linarith
  · change x 1 = (x 0 - x 2) / Real.pi * -(Real.pi / 3) + (x 1 - x 2) / Real.pi * (2 * Real.pi / 3)
    field_simp; linarith
  · change x 2 = (x 0 - x 2) / Real.pi * -(Real.pi / 3) + (x 1 - x 2) / Real.pi * -(Real.pi / 3)
    field_simp; linarith

/-- Measurability of `domainC2`. -/
theorem measurableSet_domainC2 : MeasurableSet domainC2 := by
  have heq : domainC2 = (fun u ↦ prismCoordMap (u, 0)) ⁻¹' prismP := by
    ext u
    simp only [domainC2, mem_preimage, prismCoordMap_apply, zero_smul, add_zero, prismP,
      mem_ofPred_eq]
    refine ⟨fun hu ↦ ⟨hyperplaneMap u, hu, 0, ⟨le_rfl, Real.two_pi_pos⟩, by simp⟩, ?_⟩
    rintro ⟨θ, hθ, t, _, h⟩
    have hproj := congr_arg projH h
    rw [projH_add_diagVec3, projH_of_mem_hyperplaneH (hyperplaneMap_mem_H u),
      projH_of_mem_hyperplaneH (domainCHalfOpen_subset_H hθ)] at hproj
    rwa [hproj]
  rw [heq]; exact (by unfold prismCoordMap; fun_prop : Measurable _) measurableSet_prismP

/-- Measurability of `domainCShift2`. -/
theorem measurableSet_domainCShift2 : MeasurableSet domainCShift2 := by
  have heq : domainCShift2 = (fun u ↦ prismCoordMap (u, 0)) ⁻¹' prismPShift := by
    ext u
    simp only [domainCShift2, mem_preimage, prismCoordMap_apply, zero_smul, add_zero, prismPShift,
      mem_ofPred_eq]
    refine ⟨fun hu ↦ ⟨hyperplaneMap u, hu, 0, ⟨le_rfl, Real.two_pi_pos⟩, by simp⟩, ?_⟩
    rintro ⟨θ, hθ, t, _, h⟩
    have hproj := congr_arg projH h
    rw [projH_add_diagVec3, projH_of_mem_hyperplaneH (hyperplaneMap_mem_H u),
      projH_of_mem_hyperplaneH (domainCShift_subset_H hθ)] at hproj
    rwa [hproj]
  rw [heq]; exact (by unfold prismCoordMap; fun_prop : Measurable _) measurableSet_prismPShift

/-- For `ε ≤ 1 / 20` and every `j : Fin 4`, the ball `B_ε(u_j)` is contained in `domainCShift2`. -/
theorem ball_ballCenter2D_subset_domainCShift2 {ε : ℝ} (hε : ε ≤ 1 / 20) (j : Fin 4) :
    Metric.ball (ballCenter2D j) ε ⊆ domainCShift2 := by
  intro u hu; rw [Metric.mem_ball, dist_eq_norm] at hu
  obtain ⟨c, d, hcd⟩ := exists_comb_latticeU (u - ballCenter2D j)
  have hnorm : ‖c • latticeV1 + d • latticeV2‖ < ε := by
    rw [← show hyperplaneMap (u - ballCenter2D j) = c • latticeV1 + d • latticeV2 by
      rw [hcd]; simp, norm_hyperplaneMap]; exact hu
  obtain ⟨hc_lt, hd_lt⟩ := abs_lt_half_of_norm_comb_latticeV_lt hε hnorm
  rcases abs_lt.mp hc_lt with ⟨hc₁, hc₂⟩; rcases abs_lt.mp hd_lt with ⟨hd₁, hd₂⟩
  rw [mem_domainCShift2_iff, show u = ballCenter2D j + (c • latticeU1 + d • latticeU2) by
    rw [← hcd, add_sub_cancel]]
  fin_cases j
  · exact ⟨c / 2, d / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by simp only [Fin.zero_eta, Fin.isValue, ballCenter2D_zero]; module⟩
  · exact ⟨(c + 1) / 2, d / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by simp only [Fin.mk_one, Fin.isValue, ballCenter2D_one]; module⟩
  · exact ⟨c / 2, (d + 1) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by simp only [Fin.reduceFinMk, ballCenter2D_two]; module⟩
  · exact ⟨(c + 1) / 2, (d + 1) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by simp only [Fin.reduceFinMk, ballCenter2D_three]; module⟩

private lemma ballCenter2D_eq_comb (j : Fin 4) :
    ∃ p q : ℤ, p ∈ ({0, 1} : Set ℤ) ∧ q ∈ ({0, 1} : Set ℤ) ∧
      ballCenter2D j = (p : ℝ) • latticeU1 + (q : ℝ) • latticeU2 := by
  fin_cases j
  · exact ⟨0, 0, by simp, by simp, by simp⟩
  · exact ⟨1, 0, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩
  · exact ⟨1, 1, by simp, by simp, by simp⟩

/-- For `ε ≤ 1 / 20`, the four balls `Metric.ball (ballCenter2D j) ε` are pairwise disjoint. -/
theorem pairwise_disjoint_ball_ballCenter2D {ε : ℝ} (hε : ε ≤ 1 / 20) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (Metric.ball (ballCenter2D i) ε) (Metric.ball (ballCenter2D j) ε) := by
  intro i j hij; rw [Set.disjoint_left]; intro u hui huj
  rw [Metric.mem_ball, dist_eq_norm] at hui huj
  have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg _) hui
  have hdiff_lt : ‖ballCenter2D i - ballCenter2D j‖ < 2 * ε :=
    calc
      ‖ballCenter2D i - ballCenter2D j‖ = ‖(ballCenter2D i - u) + (u - ballCenter2D j)‖ := by
        abel_nf
      _ ≤ ‖ballCenter2D i - u‖ + ‖u - ballCenter2D j‖ := norm_add_le _ _
      _ = ‖u - ballCenter2D i‖ + ‖u - ballCenter2D j‖ := by rw [norm_sub_rev]
      _ < ε + ε := add_lt_add hui huj
      _ = 2 * ε := by ring
  obtain ⟨pi, qi, hpi_set, hqi_set, hi_eq⟩ := ballCenter2D_eq_comb i
  obtain ⟨pj, qj, hpj_set, hqj_set, hj_eq⟩ := ballCenter2D_eq_comb j
  have hpq_ne : pi ≠ pj ∨ qi ≠ qj := by
    by_contra! h; apply hij
    have hmap := congr_arg hyperplaneMap (show ballCenter2D i = ballCenter2D j by
      rw [hi_eq, hj_eq, h.1, h.2])
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hmap
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hmap
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals
      exfalso
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        hyperplaneMap_ballCenter2D_zero, hyperplaneMap_ballCenter2D_one,
        hyperplaneMap_ballCenter2D_two, hyperplaneMap_ballCenter2D_three,
        center1_def, center2_def, center3_def, center4Shift_def,
        PiLp.zero_apply, PiLp.add_apply, latticeV1_apply_zero, latticeV1_apply_one,
        latticeV2_apply_zero, latticeV2_apply_one] at h0 h1
      linarith [Real.pi_pos]
  have hquad_ge : (1 : ℝ) ≤
      ((pi - pj : ℤ) : ℝ) ^ 2 - ((pi - pj : ℤ) : ℝ) * ((qi - qj : ℤ) : ℝ) +
        ((qi - qj : ℤ) : ℝ) ^ 2 := by
    have hq_int : 1 ≤ (pi - pj) ^ 2 - (pi - pj) * (qi - qj) + (qi - qj) ^ 2 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hpi_set hqi_set hpj_set hqj_set
      rcases hpi_set with rfl | rfl <;> rcases hqi_set with rfl | rfl <;>
        rcases hpj_set with rfl | rfl <;> rcases hqj_set with rfl | rfl
      all_goals omega
    exact_mod_cast hq_int
  have hsq_lt : ‖hyperplaneMap (ballCenter2D i - ballCenter2D j)‖ ^ 2 < (2 * ε) ^ 2 := by
    rw [norm_hyperplaneMap]; nlinarith [norm_nonneg (ballCenter2D i - ballCenter2D j)]
  rw [show hyperplaneMap (ballCenter2D i - ballCenter2D j) =
      ((pi - pj : ℤ) : ℝ) • latticeV1 + ((qi - qj : ℤ) : ℝ) • latticeV2 by
    rw [hi_eq, hj_eq]; simp; module, norm_sq_comb_latticeV] at hsq_lt
  have hpi3 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2eps : (2 * ε) ^ 2 ≤ (1 / 100 : ℝ) := by nlinarith
  nlinarith

/-- Exact four-ball characterization of `(Λ + B_ε(0)) ∩ C'` for `u ∈ domainCShift2` and
`ε ≤ 1 / 20`. -/
theorem domainCShift2_inter_periodicBall {ε : ℝ} (hε : ε ≤ 1 / 20)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ domainCShift2) :
    (∃ v ∈ latticeLambda, ‖hyperplaneMap u - v‖ < ε) ↔
      u ∈ Metric.ball (ballCenter2D 0) ε ∪ Metric.ball (ballCenter2D 1) ε ∪
        Metric.ball (ballCenter2D 2) ε ∪ Metric.ball (ballCenter2D 3) ε := by
  constructor
  · rintro ⟨v, ⟨m, n, rfl⟩, hv⟩
    rw [mem_domainCShift2_iff] at hu
    rcases hu with ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩
    rw [show hyperplaneMap (a • ((2 : ℝ) • latticeU1) + b • ((2 : ℝ) • latticeU2)) -
        ((m : ℝ) • latticeV1 + (n : ℝ) • latticeV2) =
        (2 * a - m) • latticeV1 + (2 * b - n) • latticeV2 by simp; module] at hv
    obtain ⟨hc_lt, hd_lt⟩ := abs_lt_half_of_norm_comb_latticeV_lt hε hv
    rcases abs_lt.mp hc_lt with ⟨hc₁, hc₂⟩; rcases abs_lt.mp hd_lt with ⟨hd₁, hd₂⟩
    have hm01 : m = 0 ∨ m = 1 := by
      have h1 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      have h2 : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
      omega
    have hn01 : n = 0 ∨ n = 1 := by
      have h1 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
      have h2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
      omega
    rcases hm01 with rfl | rfl <;> rcases hn01 with rfl | rfl
    · left; left; left
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero, ← norm_hyperplaneMap]
      convert hv using 2; simp; module
    · left; right
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_two, ← norm_hyperplaneMap]
      convert hv using 2; simp; module
    · left; left; right
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_one, ← norm_hyperplaneMap]
      convert hv using 2; simp; module
    · right
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_three, ← norm_hyperplaneMap]
      convert hv using 2; simp; module
  · rintro (((h0 | h1) | h2) | h3)
    · rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero] at h0
      exact ⟨0, zero_mem_latticeLambda, by simpa using h0⟩
    · rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_one] at h1
      exact ⟨latticeV1, ⟨1, 0, by simp⟩, by simpa [← norm_hyperplaneMap] using h1⟩
    · rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_two] at h2
      exact ⟨latticeV2, ⟨0, 1, by simp⟩, by simpa [← norm_hyperplaneMap] using h2⟩
    · rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_three] at h3
      exact ⟨latticeV1 + latticeV2, ⟨1, 1, by simp⟩, by simpa [← norm_hyperplaneMap] using h3⟩

private lemma cos_coord_diff_ge_half_of_norm_lt {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : ‖θ‖ < Real.pi / 6) (i j : Fin 3) : (1 / 2 : ℝ) ≤ Real.cos (θ i - θ j) := by
  have habs_norm : |θ i - θ j| ≤ Real.sqrt 2 * ‖θ‖ := by
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg θ)]
    · have hpair : (θ i) ^ 2 + (θ j) ^ 2 ≤ ‖θ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          (θ i) ^ 2 + (θ j) ^ 2 = ∑ k ∈ ({i, j} : Finset (Fin 3)), (θ k) ^ 2 := by
            rw [Finset.sum_pair hij]
          _ ≤ ∑ k : Fin 3, (θ k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      have habs2 : |θ i - θ j| ^ 2 ≤ (Real.sqrt 2 * ‖θ‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (θ i + θ j)]
      nlinarith [abs_nonneg (θ i - θ j), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg θ)]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have habs : |θ i - θ j| ≤ Real.pi / 3 := by
    linarith [show Real.sqrt 2 * ‖θ‖ ≤ 2 * (Real.pi / 6) by
      nlinarith [norm_nonneg θ, Real.sqrt_nonneg 2, Real.pi_pos]]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ habs

/-- Lower bound `6 ≤ weightA θ` for all `θ` with `‖θ‖ < π / 6` (in particular on `B₁`). -/
theorem weightA_ge_six_of_norm_lt {θ : EuclideanSpace ℝ (Fin 3)} (hθ : ‖θ‖ < Real.pi / 6) :
    6 ≤ weightA θ := by
  rw [weightA_eq_cos]
  linarith [cos_coord_diff_ge_half_of_norm_lt hθ 0 1, cos_coord_diff_ge_half_of_norm_lt hθ 1 2,
    cos_coord_diff_ge_half_of_norm_lt hθ 2 0]

/-- Upper bound `weightA (center4 + θ) ≤ 3` for all `θ` with `‖θ‖ < π / 6`. -/
theorem weightA_center4_add_le_three {θ : EuclideanSpace ℝ (Fin 3)} (hθ : ‖θ‖ < Real.pi / 6) :
    weightA ((center4 + θ : EuclideanSpace ℝ (Fin 3))) ≤ 3 := by
  rw [weightA_center4_add]
  linarith [Real.cos_le_one (θ 0 - θ 1), cos_coord_diff_ge_half_of_norm_lt hθ 0 2,
    cos_coord_diff_ge_half_of_norm_lt hθ 1 2]

/-- Upper bound `weightA (center2 + θ) ≤ 3` for all `θ` with `‖θ‖ < π / 6`. -/
theorem weightA_center2_add_le_three {θ : EuclideanSpace ℝ (Fin 3)} (hθ : ‖θ‖ < Real.pi / 6) :
    weightA ((center2 + θ : EuclideanSpace ℝ (Fin 3))) ≤ 3 := by
  let φ := cyclicShift3 (cyclicShift3 θ)
  rw [← show cyclicShift3 (center4 + φ) = center2 + θ by
    rw [map_add, cyclicShift3_center4]; congr 1; ext i; fin_cases i <;> rfl, weightA_cyclicShift3]
  exact weightA_center4_add_le_three (by simpa [φ] using hθ)

/-- Upper bound `weightA (center3 + θ) ≤ 3` for all `θ` with `‖θ‖ < π / 6`. -/
theorem weightA_center3_add_le_three {θ : EuclideanSpace ℝ (Fin 3)} (hθ : ‖θ‖ < Real.pi / 6) :
    weightA ((center3 + θ : EuclideanSpace ℝ (Fin 3))) ≤ 3 := by
  let φ := cyclicShift3 θ
  rw [← show cyclicShift3 (cyclicShift3 (center4 + φ)) = center3 + θ by
    rw [map_add, map_add, cyclicShift3_center4, cyclicShift3_center2]
    congr 1; ext i; fin_cases i <;> rfl, weightA_cyclicShift3, weightA_cyclicShift3]
  exact weightA_center4_add_le_three (by simpa [φ] using hθ)

/-- Upper bound `weightA (center4Shift + θ) ≤ 3` for all `θ` with `‖θ‖ < π / 6`. -/
theorem weightA_center4Shift_add_le_three {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : ‖θ‖ < Real.pi / 6) :
    weightA ((center4Shift + θ : EuclideanSpace ℝ (Fin 3))) ≤ 3 := by
  rw [weightA_center4Shift_add]; exact weightA_center4_add_le_three hθ

/-- Uniform upper bound `weightA (hyperplaneMap u) ≤ 3` on each of the three non-origin balls
`j ∈ {1, 2, 3}` when `‖u - ballCenter2D j‖ < π / 6`. -/
theorem weightA_dist_center_le_three {j : Fin 4} (hj : j ≠ 0) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u - ballCenter2D j‖ < Real.pi / 6) : weightA (hyperplaneMap u) ≤ 3 := by
  have hθ : ‖hyperplaneMap (u - ballCenter2D j)‖ < Real.pi / 6 := by rwa [norm_hyperplaneMap]
  have heq : hyperplaneMap u =
      hyperplaneMap (ballCenter2D j) + hyperplaneMap (u - ballCenter2D j) := by
    rw [← hyperplaneMap_add, add_sub_cancel]
  rw [heq]
  fin_cases j
  · exact (hj rfl).elim
  · rw [Fin.mk_one, hyperplaneMap_ballCenter2D_one]; exact weightA_center2_add_le_three hθ
  · change weightA (hyperplaneMap (ballCenter2D 2) + _) ≤ 3
    rw [hyperplaneMap_ballCenter2D_two]; exact weightA_center3_add_le_three hθ
  · change weightA (hyperplaneMap (ballCenter2D 3) + _) ≤ 3
    rw [hyperplaneMap_ballCenter2D_three]; exact weightA_center4Shift_add_le_three hθ

private lemma lintegral_Ioo_neg_pi_pi_eq_zero_two_pi {h : ℝ → ℝ≥0∞}
    (hh_per : ∀ α, h (α + 2 * Real.pi) = h α) :
    ∫⁻ α in Ioo (-Real.pi) Real.pi, h α = ∫⁻ α in Ioo 0 (2 * Real.pi), h α := by
  rw [setLIntegral_congr (Ioo_ae_eq_Ico (a := -Real.pi) (b := Real.pi)),
    setLIntegral_congr (Ioo_ae_eq_Ico (a := 0) (b := 2 * Real.pi)),
    ← Ico_union_Ico_eq_Ico (a := -Real.pi) (b := 0) (c := Real.pi) (by linarith [Real.pi_pos])
      Real.pi_pos.le,
    ← Ico_union_Ico_eq_Ico (a := 0) (b := Real.pi) (c := 2 * Real.pi) Real.pi_pos.le
      (by linarith [Real.pi_pos]),
    lintegral_union measurableSet_Ico
      (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]),
    lintegral_union measurableSet_Ico
      (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1])]
  have hshift : ∫⁻ α in Ico (-Real.pi) 0, h α = ∫⁻ α in Ico Real.pi (2 * Real.pi), h α := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi)
    have hemb := (Homeomorph.addRight (2 * Real.pi)).measurableEmbedding
    rw [← show (· + 2 * Real.pi) '' Ico (-Real.pi) 0 = Ico Real.pi (2 * Real.pi) by
      ext y; simp only [mem_image, mem_Ico]
      exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨y - 2 * Real.pi, ⟨by linarith, by linarith⟩, by ring⟩⟩,
      ← hmp.setLIntegral_comp_emb hemb h]
    exact lintegral_congr fun α ↦ (hh_per α).symm
  rw [hshift, add_comm]

/-- Polar coordinate integration formula on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε` in
`ℝ≥0∞`. -/
theorem lintegral_ball_zero_polar (ε : ℝ)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε, G u =
      ∫⁻ α in Ioo 0 (2 * Real.pi),
        ∫⁻ s in Ioo 0 ε,
          G (WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α]) * ENNReal.ofReal s := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have he_symm : ∀ x y : ℝ, e.symm (x, y) = WithLp.toLp 2 ![x, y] := fun x y ↦ by
    ext i; fin_cases i <;> rfl
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 ε
  let F : ℝ × ℝ → ℝ≥0∞ := fun q ↦ B.indicator G (e.symm q)
  have hF_meas : Measurable F := (hG.indicator measurableSet_ball).comp e.symm.measurable
  have hstep1 : ∫⁻ u in B, G u = ∫⁻ q : ℝ × ℝ, F q := by
    rw [← lintegral_indicator measurableSet_ball]
    exact (hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding (B.indicator G)).symm
  rw [hstep1, ← lintegral_comp_polarCoord_symm F]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 • F (polarCoord.symm p) = _
  have hpolar_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • F (polarCoord.symm p) := by
    simp only [smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hF_meas.comp continuous_polarCoord_symm.measurable)
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hpolar_meas.aemeasurable]
  have hinner : ∀ α : ℝ,
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s • F (polarCoord.symm (s, α)) =
        ∫⁻ s in Ioo 0 ε,
          G (WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α]) * ENNReal.ofReal s := by
    intro α
    have hind : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal s • F (polarCoord.symm (s, α)) =
          (Ioo 0 ε).indicator
            (fun r ↦ G (WithLp.toLp 2 ![r * Real.cos α, r * Real.sin α]) * ENNReal.ofReal r) s := by
      intro s (hs_pos : 0 < s)
      simp only [smul_eq_mul, F, polarCoord_symm_apply, he_symm]
      have hnorm : ‖(WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] :
          EuclideanSpace ℝ (Fin 2))‖ = s := by
        rw [← norm_hyperplaneMap, hyperplaneMap_polar, norm_polarTheta hs_pos.le]
      by_cases hsε : s < ε
      · have hmemB : WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] ∈ B := by simp [B, hnorm, hsε]
        have hmemI : s ∈ Ioo 0 ε := ⟨hs_pos, hsε⟩
        rw [indicator_of_mem hmemB, indicator_of_mem hmemI, mul_comm]
      · have hnotB : WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] ∉ B := by simp [B, hnorm, hsε]
        have hnotI : s ∉ Ioo 0 ε := fun h ↦ hsε h.2
        rw [indicator_of_notMem hnotB, indicator_of_notMem hnotI, mul_zero]
    have hsub : Ioo (0 : ℝ) ε ⊆ Ioi 0 := fun s hs ↦ hs.1
    rw [setLIntegral_congr_fun measurableSet_Ioi hind,
      setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub]
  simp_rw [hinner]
  refine lintegral_Ioo_neg_pi_pi_eq_zero_two_pi fun α ↦ ?_
  congr with s; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Translation invariance of `∫⁻` on the four disjoint balls `Metric.ball (ballCenter2D j) ε`:
the integral over their union equals the sum over `j : Fin 4` of the integral over `B_ε(0)`
of `G (ballCenter2D j + ·)`. -/
theorem lintegral_fourBalls_eq_sum_ball_zero {ε : ℝ} (hε : ε ≤ 1 / 20)
    (G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    ∫⁻ u in Metric.ball (ballCenter2D 0) ε ∪ Metric.ball (ballCenter2D 1) ε ∪
        Metric.ball (ballCenter2D 2) ε ∪ Metric.ball (ballCenter2D 3) ε, G u =
      ∑ j : Fin 4,
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε, G (ballCenter2D j + u) := by
  have hdisj := pairwise_disjoint_ball_ballCenter2D hε
  have hunion :
      Metric.ball (ballCenter2D 0) ε ∪ Metric.ball (ballCenter2D 1) ε ∪
          Metric.ball (ballCenter2D 2) ε ∪ Metric.ball (ballCenter2D 3) ε =
        ⋃ j ∈ (Finset.univ : Finset (Fin 4)), Metric.ball (ballCenter2D j) ε := by
    ext u; simp [Fin.exists_fin_succ, or_assoc]
  rw [hunion, lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
    (fun _ _ ↦ measurableSet_ball)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (ballCenter2D j)
  have hemb := (Homeomorph.addLeft (ballCenter2D j)).measurableEmbedding
  have himg : (ballCenter2D j + ·) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε =
      Metric.ball (ballCenter2D j) ε := by
    ext u; simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ by simpa [← hvu],
      fun hu ↦ ⟨u - ballCenter2D j, by simpa using hu, add_sub_cancel _ _⟩⟩
  rw [← himg, ← hmp.setLIntegral_comp_emb hemb G]

end Papers.arxiv_2304_02345
