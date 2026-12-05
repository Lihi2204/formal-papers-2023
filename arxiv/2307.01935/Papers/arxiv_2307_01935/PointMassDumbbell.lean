module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2307_01935.AmendedPotential
public import Papers.arxiv_2307_01935.PerpendicularBisector

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Planar Dumbbell and Point-Mass Problem: Set-up, Equations of Motion, and Linearization

Formalization of Chapter 4, Sections 4.1–4.3 (lines 408–548) of Jodin Morey, *Relative Equilibria
of Dumbbells Orbiting in a Planar Newtonian Gravitational System* (`arXiv:2307.01935v1`), proved
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2307_01935

open Filter Set Matrix Polynomial
open scoped Topology InnerProductSpace

/-! ### 1. Nontrivial Planar Point-Mass & Dumbbell Object -/

/-- Normalized mass object of a planar point mass `M₁ > 0` and massless-rod dumbbell of total mass
`M₂ > 0` (`M₁ + M₂ = 1`) with positive endpoint mass ratios `x₁, x₂ > 0` (`x₁ + x₂ = 1`) and unit
rod length (`\label{RE1DB}`, Section 4.1, lines 408–417). -/
@[ext] structure PointMassDumbbell where
  /-- Mass $M_1$ of the point-mass body. -/
  M₁ : ℝ
  /-- Total mass $M_2$ of the dumbbell. -/
  M₂ : ℝ
  /-- Endpoint mass fraction $x_1$ of the first dumbbell mass. -/
  x₁ : ℝ
  /-- Endpoint mass fraction $x_2$ of the second dumbbell mass. -/
  x₂ : ℝ
  hM₁ : 0 < M₁
  hM₂ : 0 < M₂
  hM_sum : M₁ + M₂ = 1
  hx₁ : 0 < x₁
  hx₂ : 0 < x₂
  hx_sum : x₁ + x₂ = 1

namespace PointMassDumbbell
/-- Construct a `PointMassDumbbell` from `M₁, x₁ ∈ (0, 1)` with `M₂ = 1 - M₁` and `x₂ = 1 - x₁`. -/
def ofRatios (M₁ x₁ : ℝ) (hM₁ : 0 < M₁) (hM₁_lt : M₁ < 1) (hx₁ : 0 < x₁) (hx₁_lt : x₁ < 1) :
    PointMassDumbbell := ⟨M₁, 1 - M₁, x₁, 1 - x₁, hM₁, sub_pos.mpr hM₁_lt, add_sub_cancel M₁ 1,
      hx₁, sub_pos.mpr hx₁_lt, add_sub_cancel x₁ 1⟩
section Ratios
variable {M₁ x₁ : ℝ} (h1 : 0 < M₁) (h2 : M₁ < 1) (h3 : 0 < x₁) (h4 : x₁ < 1)
@[simp] theorem ofRatios_M₁ : (ofRatios M₁ x₁ h1 h2 h3 h4).M₁ = M₁ := rfl
@[simp] theorem ofRatios_M₂ : (ofRatios M₁ x₁ h1 h2 h3 h4).M₂ = 1 - M₁ := rfl
@[simp] theorem ofRatios_x₁ : (ofRatios M₁ x₁ h1 h2 h3 h4).x₁ = x₁ := rfl
@[simp] theorem ofRatios_x₂ : (ofRatios M₁ x₁ h1 h2 h3 h4).x₂ = 1 - x₁ := rfl
end Ratios
variable (P : PointMassDumbbell)
theorem M₁_lt_one : P.M₁ < 1 := by linarith [P.hM₂, P.hM_sum]
theorem M₂_lt_one : P.M₂ < 1 := by linarith [P.hM₁, P.hM_sum]
theorem x₁_lt_one : P.x₁ < 1 := by linarith [P.hx₂, P.hx_sum]
theorem x₂_lt_one : P.x₂ < 1 := by linarith [P.hx₁, P.hx_sum]
theorem M₁_mul_M₂_pos : 0 < P.M₁ * P.M₂ := mul_pos P.hM₁ P.hM₂
theorem x₁_mul_x₂_pos : 0 < P.x₁ * P.x₂ := mul_pos P.hx₁ P.hx₂
/-- Scaled dumbbell moment of inertia `B = x₁ * x₂ / M₁` (`\label{eq:1DB_MOI}`, line 432). -/
noncomputable def moi : ℝ := P.x₁ * P.x₂ / P.M₁
theorem moi_def : P.moi = P.x₁ * P.x₂ / P.M₁ := rfl
theorem moi_pos : 0 < P.moi := div_pos P.x₁_mul_x₂_pos P.hM₁
theorem moi_ne_zero : P.moi ≠ 0 := P.moi_pos.ne'
theorem M₁_mul_moi : P.M₁ * P.moi = P.x₁ * P.x₂ := mul_div_cancel₀ _ P.hM₁.ne'
theorem rotInertia_pos (r : ℝ) : 0 < r ^ 2 + P.moi := by linarith [sq_nonneg r, P.moi_pos]
end PointMassDumbbell

/-! ### 2. Planar Positions, Center of Mass, Rod Length, Distances & `Dumbbell` Bridge -/

/-- Planar unit direction vector `(\cos α, \sin α)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnit (α : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos α, Real.sin α]
@[simp] theorem planarUnit_apply_zero (α : ℝ) : planarUnit α 0 = Real.cos α := rfl
@[simp] theorem planarUnit_apply_one (α : ℝ) : planarUnit α 1 = Real.sin α := rfl
@[simp] theorem norm_planarUnit (α : ℝ) : ‖planarUnit α‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]
theorem inner_planarUnit (α β : ℝ) : ⟪planarUnit α, planarUnit β⟫_ℝ = Real.cos (α - β) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [planarUnit_apply_zero, planarUnit_apply_one, RCLike.inner_apply, conj_trivial]; ring
theorem inner_planarUnit_self (α : ℝ) : ⟪planarUnit α, planarUnit α⟫_ℝ = 1 := by
  rw [inner_planarUnit, sub_self, Real.cos_zero]
/-- Time derivative of `planarUnit (α t)` equals `dα • perpRot (planarUnit (α t))`. -/
theorem hasDerivAt_planarUnit {α : ℝ → ℝ} {dα t : ℝ} (hα : HasDerivAt α dα t) :
    HasDerivAt (fun s ↦ planarUnit (α s)) (dα • perpRot (planarUnit (α t))) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.cos (α s), Real.sin (α s)])
      (fun i : Fin 2 ↦ (dα • perpRot (planarUnit (α t))) i) t := by
    rw [hasDerivAt_iff_hasFDerivAt, show ContinuousLinearMap.toSpanSingleton ℝ _ =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
        ((dα • perpRot (planarUnit (α t))) i) by ext x; simp, hasFDerivAt_pi]
    intro i; rw [← hasDerivAt_iff_hasFDerivAt]; fin_cases i <;>
      [exact ((Real.hasDerivAt_cos (α t)).comp t hα).congr_deriv (by simp [mul_comm]);
       exact ((Real.hasDerivAt_sin (α t)).comp t hα).congr_deriv (by simp [mul_comm])]
  exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv (by ext i; rfl)
private lemma norm_smul_planarUnit_add (a b φ θ : ℝ) :
    ‖a • planarUnit φ + b • planarUnit (φ + θ)‖ ^ 2 = a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hcos : Real.cos (φ + θ) * Real.cos φ + Real.sin (φ + θ) * Real.sin φ = Real.cos θ := by
    rw [← Real.cos_sub, add_sub_cancel_left]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnit_apply_zero,
    planarUnit_apply_one]
  linear_combination a ^ 2 * Real.cos_sq_add_sin_sq φ +
    b ^ 2 * Real.cos_sq_add_sin_sq (φ + θ) + 2 * a * b * hcos
private lemma sum_sq_eq_zero_iff {a b : ℝ} : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; ring⟩
private lemma mul_unit_eq_pos_iff {r a c s : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hcs : c ^ 2 + s ^ 2 = 1) : r * c = a ∧ r * s = 0 ↔ r = a ∧ c = 1 := by
  refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun ⟨hra, hc1⟩ ↦ ⟨by rw [hra, hc1, mul_one], ?_⟩⟩
  · have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_left hr.ne'
    have hc_pos : 0 < c := pos_of_mul_pos_right (hc.symm ▸ ha) hr.le
    have hc1 : c = 1 := by nlinarith [show c ^ 2 = 1 by linear_combination hcs - s * hs0]
    exact ⟨by linarith [hc1 ▸ hc], hc1⟩
  · rw [sq_eq_zero_iff.mp (show s ^ 2 = 0 by rw [hc1] at hcs; linarith), mul_zero]

namespace PointMassDumbbell
variable (P : PointMassDumbbell)
/-- Position vector $\vec{r}_p = -M_2 r (\cos\varphi, \sin\varphi)$ of the point-mass body. -/
noncomputable def pointPos (r φ : ℝ) : EuclideanSpace ℝ (Fin 2) := -(P.M₂ * r) • planarUnit φ
/-- Position vector $\vec{r}_1$ of the first dumbbell endpoint (line 413). -/
noncomputable def dumbbellPos₁ (r φ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (P.M₁ * r) • planarUnit φ - P.x₂ • planarUnit (φ + θ)
/-- Position vector $\vec{r}_2$ of the second dumbbell endpoint (line 413). -/
noncomputable def dumbbellPos₂ (r φ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (P.M₁ * r) • planarUnit φ + P.x₁ • planarUnit (φ + θ)
theorem dumbbellPos₁_sub_pointPos (r φ θ : ℝ) :
    P.dumbbellPos₁ r φ θ - P.pointPos r φ = r • planarUnit φ - P.x₂ • planarUnit (φ + θ) := by
  ext i; simp only [dumbbellPos₁, pointPos, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination r * planarUnit φ i * P.hM_sum
theorem dumbbellPos₂_sub_pointPos (r φ θ : ℝ) :
    P.dumbbellPos₂ r φ θ - P.pointPos r φ = r • planarUnit φ + P.x₁ • planarUnit (φ + θ) := by
  ext i; simp only [dumbbellPos₂, pointPos, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; linear_combination r * planarUnit φ i * P.hM_sum
@[simp] theorem dumbbellPos₂_sub_dumbbellPos₁ (r φ θ : ℝ) :
    P.dumbbellPos₂ r φ θ - P.dumbbellPos₁ r φ θ = planarUnit (φ + θ) := by
  ext i; simp only [dumbbellPos₂, dumbbellPos₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; linear_combination planarUnit (φ + θ) i * P.hx_sum
theorem norm_dumbbellPos₂_sub_dumbbellPos₁ (r φ θ : ℝ) :
    ‖P.dumbbellPos₂ r φ θ - P.dumbbellPos₁ r φ θ‖ = 1 := by simp
theorem dumbbellPos₁_ne_dumbbellPos₂ (r φ θ : ℝ) : P.dumbbellPos₁ r φ θ ≠ P.dumbbellPos₂ r φ θ :=
  fun h ↦ by have hn := P.norm_dumbbellPos₂_sub_dumbbellPos₁ r φ θ; simp [h] at hn
theorem dumbbell_centerOfMass (r φ θ : ℝ) :
    P.x₁ • P.dumbbellPos₁ r φ θ + P.x₂ • P.dumbbellPos₂ r φ θ = (P.M₁ * r) • planarUnit φ := by
  ext i; simp only [dumbbellPos₁, dumbbellPos₂, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]; linear_combination P.M₁ * r * planarUnit φ i * P.hx_sum
/-- Total center of mass vanishes at the origin: `M₁ • r_p + (M₂ x₁) • r₁ + (M₂ x₂) • r₂ = 0`. -/
theorem total_centerOfMass_eq_zero (r φ θ : ℝ) :
    P.M₁ • P.pointPos r φ + (P.M₂ * P.x₁) • P.dumbbellPos₁ r φ θ +
      (P.M₂ * P.x₂) • P.dumbbellPos₂ r φ θ = 0 := by
  ext i; simp only [pointPos, dumbbellPos₁, dumbbellPos₂, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  linear_combination P.M₂ * P.M₁ * r * planarUnit φ i * P.hx_sum
/-- Bridge to `Dumbbell` in `PerpendicularBisector.lean` with total dumbbell mass `P.M₂`. -/
noncomputable def toDumbbell (r φ θ : ℝ) : Dumbbell := ⟨P.dumbbellPos₁ r φ θ, P.dumbbellPos₂ r φ θ,
  P.dumbbellPos₁_ne_dumbbellPos₂ r φ θ, P.M₂, P.x₁, P.x₂, P.hM₂, P.hx₁, P.hx₂, P.hx_sum⟩
@[simp] theorem toDumbbell_r₁ (r φ θ : ℝ) : (P.toDumbbell r φ θ).r₁ = P.dumbbellPos₁ r φ θ := rfl
@[simp] theorem toDumbbell_r₂ (r φ θ : ℝ) : (P.toDumbbell r φ θ).r₂ = P.dumbbellPos₂ r φ θ := rfl
@[simp] theorem toDumbbell_M₁ (r φ θ : ℝ) : (P.toDumbbell r φ θ).M₁ = P.M₂ := rfl
@[simp] theorem toDumbbell_x₁ (r φ θ : ℝ) : (P.toDumbbell r φ θ).x₁ = P.x₁ := rfl
@[simp] theorem toDumbbell_x₂ (r φ θ : ℝ) : (P.toDumbbell r φ θ).x₂ = P.x₂ := rfl
/-- Squared distance $d_1^2(r,\theta) = r^2 - 2 x_2 r \cos\theta + x_2^2$. -/
noncomputable def distSq₁ (r θ : ℝ) : ℝ := r ^ 2 - 2 * P.x₂ * r * Real.cos θ + P.x₂ ^ 2
/-- Squared distance $d_2^2(r,\theta) = r^2 + 2 x_1 r \cos\theta + x_1^2$. -/
noncomputable def distSq₂ (r θ : ℝ) : ℝ := r ^ 2 + 2 * P.x₁ * r * Real.cos θ + P.x₁ ^ 2
/-- Distance $d_1(r,\theta)$ (`\label{eq:1DB_Distances}`, line 415). -/
noncomputable def dist₁ (r θ : ℝ) : ℝ := Real.sqrt (P.distSq₁ r θ)
/-- Distance $d_2(r,\theta)$ (`\label{eq:1DB_Distances}`, line 415). -/
noncomputable def dist₂ (r θ : ℝ) : ℝ := Real.sqrt (P.distSq₂ r θ)
theorem distSq₁_eq_add_sq (r θ : ℝ) :
    P.distSq₁ r θ = (r - P.x₂ * Real.cos θ) ^ 2 + (P.x₂ * Real.sin θ) ^ 2 := by
  rw [distSq₁]; linear_combination -(P.x₂ ^ 2) * Real.cos_sq_add_sin_sq θ
theorem distSq₂_eq_add_sq (r θ : ℝ) :
    P.distSq₂ r θ = (r + P.x₁ * Real.cos θ) ^ 2 + (P.x₁ * Real.sin θ) ^ 2 := by
  rw [distSq₂]; linear_combination -(P.x₁ ^ 2) * Real.cos_sq_add_sin_sq θ
theorem distSq₁_nonneg (r θ : ℝ) : 0 ≤ P.distSq₁ r θ := by rw [distSq₁_eq_add_sq]; positivity
theorem distSq₂_nonneg (r θ : ℝ) : 0 ≤ P.distSq₂ r θ := by rw [distSq₂_eq_add_sq]; positivity
theorem dist₁_nonneg (r θ : ℝ) : 0 ≤ P.dist₁ r θ := Real.sqrt_nonneg _
theorem dist₂_nonneg (r θ : ℝ) : 0 ≤ P.dist₂ r θ := Real.sqrt_nonneg _
@[simp] theorem sq_dist₁ (r θ : ℝ) : (P.dist₁ r θ) ^ 2 = P.distSq₁ r θ :=
  Real.sq_sqrt (P.distSq₁_nonneg r θ)
@[simp] theorem sq_dist₂ (r θ : ℝ) : (P.dist₂ r θ) ^ 2 = P.distSq₂ r θ :=
  Real.sq_sqrt (P.distSq₂_nonneg r θ)
@[simp] theorem norm_dumbbellPos₁_sub_pointPos (r φ θ : ℝ) :
    ‖P.dumbbellPos₁ r φ θ - P.pointPos r φ‖ = P.dist₁ r θ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (P.dist₁_nonneg r θ), sq_dist₁, dumbbellPos₁_sub_pointPos,
    sub_eq_add_neg, ← neg_smul, norm_smul_planarUnit_add, distSq₁]; ring
@[simp] theorem norm_dumbbellPos₂_sub_pointPos (r φ θ : ℝ) :
    ‖P.dumbbellPos₂ r φ θ - P.pointPos r φ‖ = P.dist₂ r θ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (P.dist₂_nonneg r θ), sq_dist₂, dumbbellPos₂_sub_pointPos,
    norm_smul_planarUnit_add, distSq₂]; ring
theorem mem_rodLine_toDumbbell_iff (r φ θ : ℝ) :
    P.pointPos r φ ∈ rodLine (P.toDumbbell r φ θ).r₁ (P.toDumbbell r φ θ).r₂ ↔
      r * Real.sin θ = 0 := by
  rw [mem_rodLine_iff_inner_perpRot_eq_zero (P.toDumbbell r φ θ).hr,
    ← inner_sub_left_perpRot_eq_midpoint,
    show P.pointPos r φ - (P.toDumbbell r φ θ).r₁ = -(P.dumbbellPos₁ r φ θ - P.pointPos r φ) by
      simp, toDumbbell_r₂, toDumbbell_r₁, dumbbellPos₂_sub_dumbbellPos₁,
    dumbbellPos₁_sub_pointPos, inner_perpRot_right]
  have hsin : Real.sin (φ + θ) * Real.cos φ - Real.cos (φ + θ) * Real.sin φ = Real.sin θ :=
    (Real.sin_sub (φ + θ) φ).symm.trans (congr_arg Real.sin (by ring))
  exact Eq.congr_left (by
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planarUnit_apply_zero,
      planarUnit_apply_one]; linear_combination r * hsin)
theorem mem_perpBisector_toDumbbell_iff (r φ θ : ℝ) :
    P.pointPos r φ ∈ AffineSubspace.perpBisector (P.toDumbbell r φ θ).r₁ (P.toDumbbell r φ θ).r₂ ↔
      P.dist₁ r θ = P.dist₂ r θ := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm (P.pointPos r φ),
    dist_comm (P.pointPos r φ), dist_eq_norm, dist_eq_norm, toDumbbell_r₁, toDumbbell_r₂,
    norm_dumbbellPos₁_sub_pointPos, norm_dumbbellPos₂_sub_pointPos]
/-- Collision characterizations (`dist₁ = 0` and `dist₂ = 0`). -/
theorem dist₁_eq_zero_iff (r θ : ℝ) :
    P.dist₁ r θ = 0 ↔ r * Real.cos θ = P.x₂ ∧ r * Real.sin θ = 0 := by
  rw [dist₁, Real.sqrt_eq_zero (P.distSq₁_nonneg r θ), show P.distSq₁ r θ =
    (r * Real.cos θ - P.x₂) ^ 2 + (r * Real.sin θ) ^ 2 by
      rw [distSq₁]; linear_combination -(r ^ 2) * Real.cos_sq_add_sin_sq θ,
    sum_sq_eq_zero_iff, sub_eq_zero]
theorem dist₁_eq_zero_iff_of_pos {r θ : ℝ} (hr : 0 < r) :
    P.dist₁ r θ = 0 ↔ r = P.x₂ ∧ Real.cos θ = 1 :=
  (P.dist₁_eq_zero_iff r θ).trans (mul_unit_eq_pos_iff hr P.hx₂ (Real.cos_sq_add_sin_sq θ))
theorem dist₂_eq_zero_iff (r θ : ℝ) :
    P.dist₂ r θ = 0 ↔ r * Real.cos θ = -P.x₁ ∧ r * Real.sin θ = 0 := by
  rw [dist₂, Real.sqrt_eq_zero (P.distSq₂_nonneg r θ), show P.distSq₂ r θ =
    (r * Real.cos θ + P.x₁) ^ 2 + (r * Real.sin θ) ^ 2 by
      rw [distSq₂]; linear_combination -(r ^ 2) * Real.cos_sq_add_sin_sq θ,
    sum_sq_eq_zero_iff, add_eq_zero_iff_eq_neg]
theorem dist₂_eq_zero_iff_of_pos {r θ : ℝ} (hr : 0 < r) :
    P.dist₂ r θ = 0 ↔ r = P.x₁ ∧ Real.cos θ = -1 := by
  have hu := mul_unit_eq_pos_iff hr P.hx₁ (c := -Real.cos θ) (s := Real.sin θ)
    (by linear_combination Real.cos_sq_add_sin_sq θ)
  rw [P.dist₂_eq_zero_iff, show (r * Real.cos θ = -P.x₁) ↔ (r * -Real.cos θ = P.x₁) by
    constructor <;> intro h <;> linarith, hu, neg_eq_iff_eq_neg]
theorem dist₂_pos_of_cos_nonneg {r θ : ℝ} (hr : 0 ≤ r) (hcos : 0 ≤ Real.cos θ) :
    0 < P.dist₂ r θ := by
  rw [dist₂, Real.sqrt_pos, distSq₂]
  nlinarith [mul_nonneg (mul_nonneg P.hx₁.le hr) hcos, sq_nonneg r, sq_pos_of_pos P.hx₁]

/-! ### 3. Unreduced Kinetic Energy, Scaled Potential, `CyclicLagrangian 2` & Smoothness -/

theorem hasDerivAt_pointPos {r φ : ℝ → ℝ} {dr dφ t : ℝ} (hr : HasDerivAt r dr t)
    (hφ : HasDerivAt φ dφ t) : HasDerivAt (fun s ↦ P.pointPos (r s) (φ s))
      (-(P.M₂ * dr) • planarUnit (φ t) - (P.M₂ * r t * dφ) • perpRot (planarUnit (φ t))) t :=
  ((hr.const_mul P.M₂).neg.smul (hasDerivAt_planarUnit hφ)).congr_deriv
    (by ext i; simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
theorem hasDerivAt_dumbbellPos₁ {r φ θ : ℝ → ℝ} {dr dφ dθ t : ℝ} (hr : HasDerivAt r dr t)
    (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun s ↦ P.dumbbellPos₁ (r s) (φ s) (θ s)) ((P.M₁ * dr) • planarUnit (φ t) +
      (P.M₁ * r t * dφ) • perpRot (planarUnit (φ t)) -
        (P.x₂ * (dφ + dθ)) • perpRot (planarUnit (φ t + θ t))) t :=
  (((hr.const_mul P.M₁).smul (hasDerivAt_planarUnit hφ)).fun_sub
    ((hasDerivAt_planarUnit (hφ.fun_add hθ)).const_smul P.x₂)).congr_deriv
    (by ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
theorem hasDerivAt_dumbbellPos₂ {r φ θ : ℝ → ℝ} {dr dφ dθ t : ℝ} (hr : HasDerivAt r dr t)
    (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun s ↦ P.dumbbellPos₂ (r s) (φ s) (θ s)) ((P.M₁ * dr) • planarUnit (φ t) +
      (P.M₁ * r t * dφ) • perpRot (planarUnit (φ t)) +
        (P.x₁ * (dφ + dθ)) • perpRot (planarUnit (φ t + θ t))) t :=
  (((hr.const_mul P.M₁).smul (hasDerivAt_planarUnit hφ)).fun_add
    ((hasDerivAt_planarUnit (hφ.fun_add hθ)).const_smul P.x₁)).congr_deriv
    (by ext i; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
/-- Unreduced planar kinetic energy identity (`\label{eq:1DB_Lagrangian}`, lines 419–432). -/
theorem unreducedKinetic_eq {r φ θ : ℝ → ℝ} {vp v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    {dr dφ dθ t : ℝ} (hr : HasDerivAt r dr t) (hφ : HasDerivAt φ dφ t) (hθ : HasDerivAt θ dθ t)
    (hvp : HasDerivAt (fun s ↦ P.pointPos (r s) (φ s)) vp t)
    (hv₁ : HasDerivAt (fun s ↦ P.dumbbellPos₁ (r s) (φ s) (θ s)) v₁ t)
    (hv₂ : HasDerivAt (fun s ↦ P.dumbbellPos₂ (r s) (φ s) (θ s)) v₂ t) :
    (1 / 2) * P.M₁ * ‖vp‖ ^ 2 + (1 / 2) * (P.M₂ * P.x₁ * ‖v₁‖ ^ 2 + P.M₂ * P.x₂ * ‖v₂‖ ^ 2) =
      P.M₁ * P.M₂ * ((1 / 2) * (dr ^ 2 + (r t) ^ 2 * dφ ^ 2) +
        (1 / 2) * P.moi * (dθ + dφ) ^ 2) := by
  rw [hvp.unique (P.hasDerivAt_pointPos hr hφ), hv₁.unique (P.hasDerivAt_dumbbellPos₁ hr hφ hθ),
    hv₂.unique (P.hasDerivAt_dumbbellPos₂ hr hφ hθ)]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, perpRot_apply_zero, perpRot_apply_one, planarUnit_apply_zero,
    planarUnit_apply_one]
  linear_combination
    (1 / 2) * P.M₁ * P.M₂ ^ 2 * (dr ^ 2 + (r t) ^ 2 * dφ ^ 2) * Real.cos_sq_add_sin_sq (φ t) +
    (1 / 2) * P.M₂ * P.M₁ ^ 2 * (dr ^ 2 + (r t) ^ 2 * dφ ^ 2) *
      ((P.x₁ + P.x₂) * Real.cos_sq_add_sin_sq (φ t) + P.hx_sum) +
    (1 / 2) * P.M₁ * P.M₂ * (dr ^ 2 + (r t) ^ 2 * dφ ^ 2) * P.hM_sum +
    (1 / 2) * P.M₂ * P.x₁ * P.x₂ * (dθ + dφ) ^ 2 *
      ((P.x₁ + P.x₂) * Real.cos_sq_add_sin_sq (φ t + θ t) + P.hx_sum) -
    (1 / 2) * P.M₂ * (dθ + dφ) ^ 2 * P.M₁_mul_moi
/-- Scaled Newtonian gravitational potential `U(r, θ) = -x₁ / dist₁ - x₂ / dist₂` (line 421). -/
noncomputable def potential1DB (r θ : ℝ) : ℝ := -P.x₁ / P.dist₁ r θ - P.x₂ / P.dist₂ r θ
theorem potential1DB_def (r θ : ℝ) :
    P.potential1DB r θ = -P.x₁ / P.dist₁ r θ - P.x₂ / P.dist₂ r θ := rfl
/-- Scaled amended potential $V(r,\theta)$ (`\label{eq:1DB_AmendedPot}`, line 456). -/
noncomputable def amendedPotential1DB (L r θ : ℝ) : ℝ :=
  L ^ 2 / (2 * (r ^ 2 + P.moi)) - P.x₁ / P.dist₁ r θ - P.x₂ / P.dist₂ r θ
theorem amendedPotential1DB_def (L r θ : ℝ) : P.amendedPotential1DB L r θ =
    L ^ 2 / (2 * (r ^ 2 + P.moi)) - P.x₁ / P.dist₁ r θ - P.x₂ / P.dist₂ r θ := rfl
theorem amendedPotential1DB_eq_add_potential1DB (L r θ : ℝ) :
    P.amendedPotential1DB L r θ = L ^ 2 / (2 * (r ^ 2 + P.moi)) + P.potential1DB r θ := by
  rw [amendedPotential1DB_def, potential1DB_def]; ring
/-- Planar point-mass/dumbbell mechanics packaged as `CyclicLagrangian 2` in `q = ![r, θ]`. -/
noncomputable def cyclicLagrangian1DB : CyclicLagrangian 2 where
  massMat _ := Matrix.of ![![1, 0], ![0, P.moi]]
  gyroVec _ := ![0, P.moi]
  rotInertia q := (q 0) ^ 2 + P.moi
  potential q := P.potential1DB (q 0) (q 1)
@[simp] theorem cyclicLagrangian1DB_rotInertia (q : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.rotInertia q = (q 0) ^ 2 + P.moi := rfl
@[simp] theorem cyclicLagrangian1DB_potential (q : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.potential q = P.potential1DB (q 0) (q 1) := rfl
@[simp] theorem cyclicLagrangian1DB_lagrangian (q dq : Fin 2 → ℝ) (dφ : ℝ) :
    P.cyclicLagrangian1DB.lagrangian q dq dφ =
      (1 / 2) * ((dq 0) ^ 2 + (q 0) ^ 2 * dφ ^ 2) + (1 / 2) * P.moi * (dq 1 + dφ) ^ 2 -
        P.potential1DB (q 0) (q 1) := by
  simp [CyclicLagrangian.lagrangian_def, cyclicLagrangian1DB, Fin.sum_univ_two, dotProduct, mulVec]
  ring
@[simp] theorem cyclicLagrangian1DB_hamiltonian (q dq : Fin 2 → ℝ) (dφ : ℝ) :
    P.cyclicLagrangian1DB.hamiltonian q dq dφ =
      (1 / 2) * ((dq 0) ^ 2 + (q 0) ^ 2 * dφ ^ 2) + (1 / 2) * P.moi * (dq 1 + dφ) ^ 2 +
        P.potential1DB (q 0) (q 1) := by
  simp [CyclicLagrangian.hamiltonian_def, cyclicLagrangian1DB, Fin.sum_univ_two, dotProduct, mulVec]
  ring
@[simp] theorem cyclicLagrangian1DB_angularMomentum (q dq : Fin 2 → ℝ) (dφ : ℝ) :
    P.cyclicLagrangian1DB.angularMomentum q dq dφ = (q 0) ^ 2 * dφ + P.moi * (dq 1 + dφ) := by
  simp [CyclicLagrangian.angularMomentum_def, cyclicLagrangian1DB, Fin.sum_univ_two, dotProduct]
  ring
@[simp] theorem cyclicLagrangian1DB_rotationSpeed (L : ℝ) (q dq : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.rotationSpeed L q dq = (L - P.moi * dq 1) / ((q 0) ^ 2 + P.moi) := by
  simp [CyclicLagrangian.rotationSpeed_def, cyclicLagrangian1DB, Fin.sum_univ_two, dotProduct]
theorem cyclicLagrangian1DB_rotationSpeed_zero (L : ℝ) (q : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.rotationSpeed L q 0 = L / ((q 0) ^ 2 + P.moi) := by simp
@[simp] theorem cyclicLagrangian1DB_amendedPotential (L : ℝ) (q : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.amendedPotential L q = P.amendedPotential1DB L (q 0) (q 1) := by
  rw [CyclicLagrangian.amendedPotential_def, cyclicLagrangian1DB_rotInertia,
    cyclicLagrangian1DB_potential, amendedPotential1DB_eq_add_potential1DB]
@[simp] theorem cyclicLagrangian1DB_reducedKinetic (q dq : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.reducedKinetic q dq =
      (1 / 2) * ((dq 0) ^ 2 + P.moi * (q 0) ^ 2 / ((q 0) ^ 2 + P.moi) * (dq 1) ^ 2) := by
  have hI := (P.rotInertia_pos (q 0)).ne'; rw [CyclicLagrangian.reducedKinetic_def]
  simp only [cyclicLagrangian1DB, Fin.sum_univ_two, dotProduct, mulVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hI]; ring
/-- Positive definiteness of `reducedKinetic` for `0 < q 0` and `dq ≠ 0`. -/
theorem reducedKinetic_pos {q dq : Fin 2 → ℝ} (hr : 0 < q 0) (hdq : dq ≠ 0) :
    0 < P.cyclicLagrangian1DB.reducedKinetic q dq := by
  rw [P.cyclicLagrangian1DB_reducedKinetic]
  have hc := div_pos (mul_pos P.moi_pos (sq_pos_of_pos hr)) (P.rotInertia_pos (q 0))
  by_cases h0 : dq 0 = 0
  · have h1 : dq 1 ≠ 0 := fun h1 ↦ hdq (by ext i; fin_cases i <;> assumption)
    rw [h0]; positivity
  · nlinarith [sq_pos_of_ne_zero h0, mul_nonneg hc.le (sq_nonneg (dq 1))]
@[simp] theorem cyclicLagrangian1DB_reducedLagrangian (L : ℝ) (q dq : Fin 2 → ℝ) :
    P.cyclicLagrangian1DB.reducedLagrangian L q dq =
      (1 / 2) * ((dq 0) ^ 2 + P.moi * (q 0) ^ 2 / ((q 0) ^ 2 + P.moi) * (dq 1) ^ 2) +
        P.moi * L / ((q 0) ^ 2 + P.moi) * dq 1 - P.amendedPotential1DB L (q 0) (q 1) := by
  rw [CyclicLagrangian.reducedLagrangian_def, cyclicLagrangian1DB_reducedKinetic,
    cyclicLagrangian1DB_amendedPotential]
  simp only [cyclicLagrangian1DB, Fin.sum_univ_two, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
/-- Collision-free open configuration domain `{q | 0 < q 0 ∧ 0 < dist₁ ∧ 0 < dist₂}`. -/
def collisionFreeSet1DB : Set (Fin 2 → ℝ) :=
  {q | 0 < q 0 ∧ 0 < P.dist₁ (q 0) (q 1) ∧ 0 < P.dist₂ (q 0) (q 1)}
@[simp] theorem mem_collisionFreeSet1DB_iff (q : Fin 2 → ℝ) : q ∈ P.collisionFreeSet1DB ↔
    0 < q 0 ∧ 0 < P.dist₁ (q 0) (q 1) ∧ 0 < P.dist₂ (q 0) (q 1) := Iff.rfl
private lemma contDiff_distSq₁ {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : Fin 2 → ℝ ↦ P.distSq₁ (q 0) (q 1)) :=
  (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).sub ((contDiff_const.mul
    (contDiff_apply ℝ _ 0)).mul (Real.contDiff_cos.comp (contDiff_apply ℝ _ 1)))).add contDiff_const
private lemma contDiff_distSq₂ {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : Fin 2 → ℝ ↦ P.distSq₂ (q 0) (q 1)) :=
  (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add ((contDiff_const.mul
    (contDiff_apply ℝ _ 0)).mul (Real.contDiff_cos.comp (contDiff_apply ℝ _ 1)))).add contDiff_const
theorem isOpen_collisionFreeSet1DB : IsOpen P.collisionFreeSet1DB :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt continuous_const (P.contDiff_distSq₁ (n := 0)).continuous.sqrt).inter
      (isOpen_lt continuous_const (P.contDiff_distSq₂ (n := 0)).continuous.sqrt)
theorem contDiffOn_potential1DB {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun q : Fin 2 → ℝ ↦ P.potential1DB (q 0) (q 1)) P.collisionFreeSet1DB :=
  (contDiffOn_const.div (P.contDiff_distSq₁.contDiffOn.sqrt fun _ (hq : _ ∈ P.collisionFreeSet1DB) ↦
      (Real.sqrt_pos.mp hq.2.1).ne') fun _ hq ↦ hq.2.1.ne').sub
    (contDiffOn_const.div (P.contDiff_distSq₂.contDiffOn.sqrt
      fun _ (hq : _ ∈ P.collisionFreeSet1DB) ↦ (Real.sqrt_pos.mp hq.2.2).ne') fun _ hq ↦ hq.2.2.ne')
theorem contDiffOn_amendedPotential1DB (L : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB := by
  have hI : ContDiff ℝ n (fun q : Fin 2 → ℝ ↦ 2 * ((q 0) ^ 2 + P.moi)) :=
    contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add contDiff_const)
  exact (((contDiffOn_const (c := L ^ 2)).div hI.contDiffOn fun q _ ↦
    mul_ne_zero two_ne_zero (P.rotInertia_pos (q 0)).ne').add P.contDiffOn_potential1DB).congr
    fun q _ ↦ by
      rw [P.cyclicLagrangian1DB_amendedPotential, amendedPotential1DB_eq_add_potential1DB]; rfl
theorem contDiffAt_amendedPotential1DB (L : ℝ) {n : WithTop ℕ∞} {q : Fin 2 → ℝ}
    (hq : q ∈ P.collisionFreeSet1DB) :
    ContDiffAt ℝ n (P.cyclicLagrangian1DB.amendedPotential L) q :=
  (P.contDiffOn_amendedPotential1DB L).contDiffAt (P.isOpen_collisionFreeSet1DB.mem_nhds hq)

/-! ### 4. First & Second Partial Derivatives of `amendedPotential1DB` & RE Classification -/

private lemma hasDerivAt_const_div_sqrt {f : ℝ → ℝ} {df x₀ : ℝ} (c : ℝ) (hf : HasDerivAt f df x₀)
    (hf_pos : 0 < f x₀) :
    HasDerivAt (fun x ↦ c / Real.sqrt (f x)) (-c * df / (2 * (Real.sqrt (f x₀)) ^ 3)) x₀ := by
  have hs := Real.sqrt_pos.mpr hf_pos
  exact ((((hf.sqrt hf_pos.ne').inv hs.ne').const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)).congr_deriv (by field_simp [hs.ne'])
private lemma hasDerivAt_inv_sqrt_cube {f : ℝ → ℝ} {df x₀ : ℝ} (hf : HasDerivAt f df x₀)
    (hf_pos : 0 < f x₀) :
    HasDerivAt (fun x ↦ 1 / (Real.sqrt (f x)) ^ 3) (-3 * df / (2 * (Real.sqrt (f x₀)) ^ 5)) x₀ := by
  have hs := Real.sqrt_pos.mpr hf_pos
  have hp : HasDerivAt (fun x ↦ (Real.sqrt (f x)) ^ 3)
      (3 * (Real.sqrt (f x₀)) ^ 2 * (df / (2 * Real.sqrt (f x₀)))) x₀ := by
    simpa using (hf.sqrt hf_pos.ne').fun_pow 3
  exact ((hp.inv (pow_ne_zero 3 hs.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by field_simp [hs.ne'])
private lemma hasDerivAt_distSq₁_θ (r θ : ℝ) :
    HasDerivAt (fun θ' ↦ P.distSq₁ r θ') (2 * P.x₂ * r * Real.sin θ) θ :=
  (((hasDerivAt_const θ (r ^ 2)).fun_sub ((Real.hasDerivAt_cos θ).const_mul
    (2 * P.x₂ * r))).add_const (P.x₂ ^ 2)).congr_deriv (by ring)
private lemma hasDerivAt_distSq₂_θ (r θ : ℝ) :
    HasDerivAt (fun θ' ↦ P.distSq₂ r θ') (-(2 * P.x₁ * r * Real.sin θ)) θ :=
  (((hasDerivAt_const θ (r ^ 2)).fun_add ((Real.hasDerivAt_cos θ).const_mul
    (2 * P.x₁ * r))).add_const (P.x₁ ^ 2)).congr_deriv (by ring)
private lemma hasDerivAt_distSq₁_r (r θ : ℝ) :
    HasDerivAt (fun r' ↦ P.distSq₁ r' θ) (2 * (r - P.x₂ * Real.cos θ)) r :=
  (((hasDerivAt_pow 2 r).fun_sub (((hasDerivAt_id' r).const_mul (2 * P.x₂)).mul_const
    (Real.cos θ))).add_const (P.x₂ ^ 2)).congr_deriv (by ring)
private lemma hasDerivAt_distSq₂_r (r θ : ℝ) :
    HasDerivAt (fun r' ↦ P.distSq₂ r' θ) (2 * (r + P.x₁ * Real.cos θ)) r :=
  (((hasDerivAt_pow 2 r).fun_add (((hasDerivAt_id' r).const_mul (2 * P.x₁)).mul_const
    (Real.cos θ))).add_const (P.x₁ ^ 2)).congr_deriv (by ring)
theorem hasDerivAt_potential1DB_θ {r θ : ℝ} (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    HasDerivAt (fun θ' ↦ P.potential1DB r θ')
      (P.x₁ * P.x₂ * r * Real.sin θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3)) θ := by
  refine ((hasDerivAt_const_div_sqrt (-P.x₁) (P.hasDerivAt_distSq₁_θ r θ)
      (Real.sqrt_pos.mp hd₁)).fun_sub (hasDerivAt_const_div_sqrt P.x₂
      (P.hasDerivAt_distSq₂_θ r θ) (Real.sqrt_pos.mp hd₂))).congr_deriv ?_
  simp only [dist₁, dist₂] at hd₁ hd₂ ⊢; field_simp [hd₁.ne', hd₂.ne']
theorem hasDerivAt_amendedPotential1DB_θ (L : ℝ) {r θ : ℝ} (hd₁ : 0 < P.dist₁ r θ)
    (hd₂ : 0 < P.dist₂ r θ) : HasDerivAt (fun θ' ↦ P.amendedPotential1DB L r θ')
      (P.x₁ * P.x₂ * r * Real.sin θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3)) θ :=
  ((P.hasDerivAt_potential1DB_θ hd₁ hd₂).const_add
    (L ^ 2 / (2 * (r ^ 2 + P.moi)))).congr_of_eventuallyEq
    (Eventually.of_forall fun θ' ↦ P.amendedPotential1DB_eq_add_potential1DB L r θ')
/-- Angular partial derivative of `amendedPotential1DB L r` (`\label{eq:1DB_Angular_REQ}`). -/
theorem deriv_amendedPotential1DB_θ (L : ℝ) {r θ : ℝ} (hd₁ : 0 < P.dist₁ r θ)
    (hd₂ : 0 < P.dist₂ r θ) : deriv (fun θ' ↦ P.amendedPotential1DB L r θ') θ =
      P.x₁ * P.x₂ * r * Real.sin θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3) :=
  (P.hasDerivAt_amendedPotential1DB_θ L hd₁ hd₂).deriv
theorem hasDerivAt_potential1DB_r {r θ : ℝ} (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    HasDerivAt (fun r' ↦ P.potential1DB r' θ)
      (P.x₁ * (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 3 +
        P.x₂ * (r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 3) r := by
  refine ((hasDerivAt_const_div_sqrt (-P.x₁) (P.hasDerivAt_distSq₁_r r θ)
      (Real.sqrt_pos.mp hd₁)).fun_sub (hasDerivAt_const_div_sqrt P.x₂
      (P.hasDerivAt_distSq₂_r r θ) (Real.sqrt_pos.mp hd₂))).congr_deriv ?_
  simp only [dist₁, dist₂] at hd₁ hd₂ ⊢; field_simp [hd₁.ne', hd₂.ne']; ring
theorem hasDerivAt_amendedPotential1DB_r (L : ℝ) {r θ : ℝ} (hd₁ : 0 < P.dist₁ r θ)
    (hd₂ : 0 < P.dist₂ r θ) : HasDerivAt (fun r' ↦ P.amendedPotential1DB L r' θ)
      (P.x₁ * (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 3 +
        P.x₂ * (r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 3 -
        L ^ 2 * r / (r ^ 2 + P.moi) ^ 2) r := by
  have hI := (P.rotInertia_pos r).ne'
  have hcent : HasDerivAt (fun r' : ℝ ↦ L ^ 2 / (2 * (r' ^ 2 + P.moi)))
      (-(L ^ 2 * r / (r ^ 2 + P.moi) ^ 2)) r :=
    (((((hasDerivAt_pow 2 r).add_const P.moi).inv hI).const_mul (L ^ 2 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun r' ↦ by
        have hI' := (P.rotInertia_pos r').ne'; dsimp; field_simp [hI'])).congr_deriv
      (by field_simp [hI]; norm_num)
  exact ((hcent.fun_add (P.hasDerivAt_potential1DB_r hd₁ hd₂)).congr_of_eventuallyEq
    (Eventually.of_forall fun r' ↦ P.amendedPotential1DB_eq_add_potential1DB L r' θ)).congr_deriv
    (by ring)
/-- Radial partial derivative of `amendedPotential1DB L · θ` (`\label{eq:1DB_Radial_REQ}`). -/
theorem deriv_amendedPotential1DB_r (L : ℝ) {r θ : ℝ} (hd₁ : 0 < P.dist₁ r θ)
    (hd₂ : 0 < P.dist₂ r θ) : deriv (fun r' ↦ P.amendedPotential1DB L r' θ) r =
      P.x₁ * (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 3 +
        P.x₂ * (r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 3 - L ^ 2 * r / (r ^ 2 + P.moi) ^ 2 :=
  (P.hasDerivAt_amendedPotential1DB_r L hd₁ hd₂).deriv
/-- **RE Dichotomy Theorem** (line 471): `∂_θ V = 0` iff collinear (`sin θ = 0`) or isosceles. -/
theorem deriv_amendedPotential1DB_θ_eq_zero_iff (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    deriv (fun θ' ↦ P.amendedPotential1DB L r θ') θ = 0 ↔
      Real.sin θ = 0 ∨ P.dist₁ r θ = P.dist₂ r θ := by
  rw [P.deriv_amendedPotential1DB_θ L hd₁ hd₂, mul_assoc (P.x₁ * P.x₂ * r),
    mul_eq_zero_iff_left (mul_pos P.x₁_mul_x₂_pos hr).ne', mul_eq_zero, sub_eq_zero, one_div,
    one_div, _root_.inv_inj, pow_left_inj₀ hd₁.le hd₂.le (by norm_num : 3 ≠ 0)]
theorem sin_eq_zero_iff_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) :
    Real.sin θ = 0 ↔ θ = 0 :=
  ⟨fun hs ↦ hθ.1.eq_or_lt.elim Eq.symm fun hpos ↦
      absurd hs (Real.sin_pos_of_pos_of_lt_pi hpos hθ.2).ne', fun h0 ↦ h0 ▸ Real.sin_zero⟩
/-- Squared angular momentum function $g(r,\theta)$ solving $\partial_r V = 0$ (line 491). -/
noncomputable def angMomSq1DB (r θ : ℝ) : ℝ :=
  ((r ^ 2 + P.moi) ^ 2 / r) * (P.x₁ * (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 3 +
    P.x₂ * (r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 3)
theorem angMomSq1DB_def (r θ : ℝ) : P.angMomSq1DB r θ =
    ((r ^ 2 + P.moi) ^ 2 / r) * (P.x₁ * (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 3 +
      P.x₂ * (r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 3) := rfl
theorem deriv_amendedPotential1DB_r_eq_angMomSq1DB (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    deriv (fun r' ↦ P.amendedPotential1DB L r' θ) r =
      (P.angMomSq1DB r θ - L ^ 2) * r / (r ^ 2 + P.moi) ^ 2 := by
  rw [P.deriv_amendedPotential1DB_r L hd₁ hd₂, angMomSq1DB_def]
  field_simp [hr.ne', (P.rotInertia_pos r).ne']
theorem deriv_amendedPotential1DB_r_eq_zero_iff (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    deriv (fun r' ↦ P.amendedPotential1DB L r' θ) r = 0 ↔ L ^ 2 = P.angMomSq1DB r θ := by
  rw [P.deriv_amendedPotential1DB_r_eq_angMomSq1DB L hr hd₁ hd₂, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 (P.rotInertia_pos r).ne'), mul_eq_zero, or_iff_left hr.ne',
    sub_eq_zero, eq_comm]
private lemma update_fin2_zero (r θ s : ℝ) : Function.update ![r, θ] 0 s = ![s, θ] := by
  ext i; fin_cases i <;> rfl
private lemma update_fin2_one (r θ s : ℝ) : Function.update ![r, θ] 1 s = ![r, s] := by
  ext i; fin_cases i <;> rfl
/-- Complete characterization of `IsRelativeEquilibrium` on `collisionFreeSet1DB`. -/
theorem isRelativeEquilibrium_1DB_iff (L r θ ω : ℝ) :
    P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r, θ] ω ↔
      0 < r ∧ 0 < P.dist₁ r θ ∧ 0 < P.dist₂ r θ ∧ ω = L / (r ^ 2 + P.moi) ∧
        (Real.sin θ = 0 ∨ P.dist₁ r θ = P.dist₂ r θ) ∧ L ^ 2 = P.angMomSq1DB r θ := by
  by_cases hmem : ![r, θ] ∈ P.collisionFreeSet1DB
  · obtain ⟨hr, hd₁, hd₂⟩ : 0 < r ∧ 0 < P.dist₁ r θ ∧ 0 < P.dist₂ r θ := by
      simpa [collisionFreeSet1DB] using hmem
    have hI : DifferentiableAt ℝ P.cyclicLagrangian1DB.rotInertia ![r, θ] :=
      ((differentiableAt_apply 0 ![r, θ]).pow 2).add (differentiableAt_const P.moi)
    have hU := (P.contDiffOn_potential1DB (n := 1).contDiffAt
      (P.isOpen_collisionFreeSet1DB.mem_nhds hmem)).differentiableAt one_ne_zero
    rw [P.cyclicLagrangian1DB.isRelativeEquilibrium_iff_deriv_amendedPotential_eq_zero
      L hI hU (P.rotInertia_pos r).ne', Fin.forall_fin_two]
    simp only [hmem, cyclicLagrangian1DB_rotInertia, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, update_fin2_zero, update_fin2_one,
      cyclicLagrangian1DB_amendedPotential]
    rw [P.deriv_amendedPotential1DB_r_eq_zero_iff L hr hd₁ hd₂,
      P.deriv_amendedPotential1DB_θ_eq_zero_iff L hr hd₁ hd₂]
    exact ⟨fun ⟨_, hω, h1, h2⟩ ↦ ⟨hr, hd₁, hd₂, hω, h2, h1⟩,
      fun ⟨_, _, _, hω, h2, h1⟩ ↦ ⟨trivial, hω, h1, h2⟩⟩
  · rw [CyclicLagrangian.isRelativeEquilibrium_iff]; simp only [hmem, false_and, false_iff]
    rintro ⟨hr, hd₁, hd₂, -⟩; exact hmem ⟨hr, hd₁, hd₂⟩
theorem differentiableAt_angMomSq1DB_r {r θ : ℝ} (hr : 0 < r) (hd₁ : 0 < P.dist₁ r θ)
    (hd₂ : 0 < P.dist₂ r θ) : DifferentiableAt ℝ (fun r' ↦ P.angMomSq1DB r' θ) r := by
  have hd₁_d := (P.hasDerivAt_distSq₁_r r θ).differentiableAt.sqrt (Real.sqrt_pos.mp hd₁).ne'
  have hd₂_d := (P.hasDerivAt_distSq₂_r r θ).differentiableAt.sqrt (Real.sqrt_pos.mp hd₂).ne'
  exact ((((differentiableAt_id.pow 2).add (differentiableAt_const P.moi)).pow 2).div
    differentiableAt_id hr.ne').mul
    ((((differentiableAt_id.sub (differentiableAt_const _)).const_mul P.x₁).div (hd₁_d.pow 3)
      (pow_ne_zero 3 hd₁.ne')).add (((differentiableAt_id.add (differentiableAt_const _)).const_mul
      P.x₂).div (hd₂_d.pow 3) (pow_ne_zero 3 hd₂.ne')))
private lemma eventually_collisionFree_r {r θ : ℝ} (hq : ![r, θ] ∈ P.collisionFreeSet1DB) :
    ∀ᶠ r' in 𝓝 r, 0 < r' ∧ 0 < P.dist₁ r' θ ∧ 0 < P.dist₂ r' θ :=
  (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const] :
    Continuous fun r' : ℝ ↦ (![r', θ] : Fin 2 → ℝ)).continuousAt.eventually
    (P.isOpen_collisionFreeSet1DB.mem_nhds hq)
/-- General `(0, 0)` radial entry `∂_r^2 V` of `coordHessian` (line 491). -/
theorem coordHessian_amendedPotential1DB_zero_zero (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 0 =
      r / (r ^ 2 + P.moi) ^ 2 * deriv (fun r' ↦ P.angMomSq1DB r' θ) r +
        (P.angMomSq1DB r θ - L ^ 2) * (1 - 4 * r ^ 2 / (P.moi + r ^ 2)) *
          (1 / (r ^ 2 + P.moi) ^ 2) := by
  have hq : ![r, θ] ∈ P.collisionFreeSet1DB := ⟨hr, hd₁, hd₂⟩
  rw [coordHessian_diag_eq_deriv_deriv (P.contDiffAt_amendedPotential1DB L hq) 0,
    Matrix.cons_val_zero, show (fun u ↦ P.cyclicLagrangian1DB.amendedPotential L
      (Function.update ![r, θ] 0 u)) = fun r' ↦ P.amendedPotential1DB L r' θ by
      ext u; simp [update_fin2_zero]]
  have hev : deriv (fun r' ↦ P.amendedPotential1DB L r' θ) =ᶠ[𝓝 r]
      fun r' ↦ (P.angMomSq1DB r' θ - L ^ 2) * (r' / (r' ^ 2 + P.moi) ^ 2) :=
    (P.eventually_collisionFree_r hq).mono fun r' ⟨hr', hd₁', hd₂'⟩ ↦ by
      dsimp only; rw [P.deriv_amendedPotential1DB_r_eq_angMomSq1DB L hr' hd₁' hd₂', mul_div_assoc]
  rw [hev.deriv_eq]
  have hg := (P.differentiableAt_angMomSq1DB_r hr hd₁ hd₂).hasDerivAt.sub_const (L ^ 2)
  have hI := (P.rotInertia_pos r).ne'
  have hI' : P.moi + r ^ 2 ≠ 0 := by linarith [P.rotInertia_pos r]
  have hrat : HasDerivAt (fun r' : ℝ ↦ r' / (r' ^ 2 + P.moi) ^ 2)
      ((1 - 4 * r ^ 2 / (P.moi + r ^ 2)) * (1 / (r ^ 2 + P.moi) ^ 2)) r :=
    ((hasDerivAt_id' r).div (((hasDerivAt_pow 2 r).add_const P.moi).fun_pow 2)
      (pow_ne_zero 2 hI)).congr_deriv (by field_simp [hI, hI']; norm_num; ring)
  exact ((hg.fun_mul hrat).congr_deriv (by ring)).deriv
/-- Radial `(0, 0)` Hessian entry at radial RE (`\label{eq:1DB_PartialV_AtRE}`, line 493). -/
theorem coordHessian_amendedPotential1DB_zero_zero_of_radial_re (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) (hre : L ^ 2 = P.angMomSq1DB r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 0 =
      r / (r ^ 2 + P.moi) ^ 2 * deriv (fun r' ↦ P.angMomSq1DB r' θ) r := by
  rw [P.coordHessian_amendedPotential1DB_zero_zero L hr hd₁ hd₂, hre, sub_self]; ring
/-- Angular `(1, 1)` entry `∂_θ^2 V` of `coordHessian` (`\label{eq:1DB_SecondThetaPartialofV}`). -/
theorem coordHessian_amendedPotential1DB_one_one (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 1 1 =
      P.x₁ * P.x₂ * r * Real.cos θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3) -
        3 * P.x₁ * P.x₂ * r ^ 2 * (Real.sin θ) ^ 2 *
          (P.x₂ / (P.dist₁ r θ) ^ 5 + P.x₁ / (P.dist₂ r θ) ^ 5) := by
  have hq : ![r, θ] ∈ P.collisionFreeSet1DB := ⟨hr, hd₁, hd₂⟩
  rw [coordHessian_diag_eq_deriv_deriv (P.contDiffAt_amendedPotential1DB L hq) 1,
    Matrix.cons_val_one, Matrix.cons_val_zero,
    show (fun u ↦ P.cyclicLagrangian1DB.amendedPotential L (Function.update ![r, θ] 1 u)) =
      fun θ' ↦ P.amendedPotential1DB L r θ' by ext u; simp [update_fin2_one]]
  have hnhds : ∀ᶠ θ' in 𝓝 θ, 0 < r ∧ 0 < P.dist₁ r θ' ∧ 0 < P.dist₂ r θ' :=
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id] :
      Continuous fun θ' : ℝ ↦ (![r, θ'] : Fin 2 → ℝ)).continuousAt.eventually
      (P.isOpen_collisionFreeSet1DB.mem_nhds hq)
  have hev : deriv (fun θ' ↦ P.amendedPotential1DB L r θ') =ᶠ[𝓝 θ] fun θ' ↦
      P.x₁ * P.x₂ * r * Real.sin θ' * (1 / (P.dist₁ r θ') ^ 3 - 1 / (P.dist₂ r θ') ^ 3) :=
    hnhds.mono fun θ' ⟨_, hd₁', hd₂'⟩ ↦ P.deriv_amendedPotential1DB_θ L hd₁' hd₂'
  rw [hev.deriv_eq]
  have hd_diff := (hasDerivAt_inv_sqrt_cube (P.hasDerivAt_distSq₁_θ r θ)
      (Real.sqrt_pos.mp hd₁)).fun_sub
    (hasDerivAt_inv_sqrt_cube (P.hasDerivAt_distSq₂_θ r θ) (Real.sqrt_pos.mp hd₂))
  refine (((Real.hasDerivAt_sin θ).const_mul (P.x₁ * P.x₂ * r)).fun_mul hd_diff |>.congr_deriv
    ?_).deriv; simp only [dist₁, dist₂] at hd₁ hd₂ ⊢; field_simp [hd₁.ne', hd₂.ne']; ring
/-- Mixed `(0, 1)` entry `∂_{r, θ}^2 V` of `coordHessian` (line 501). -/
theorem coordHessian_amendedPotential1DB_zero_one (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 1 =
      P.x₁ * P.x₂ * Real.sin θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3) +
        3 * P.x₁ * P.x₂ * r * Real.sin θ * ((r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 5 -
          (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 5) := by
  have hq : ![r, θ] ∈ P.collisionFreeSet1DB := ⟨hr, hd₁, hd₂⟩
  rw [coordHessian_eq_iterated_partial (P.contDiffAt_amendedPotential1DB L hq) 0 1,
    Matrix.cons_val_zero, show (fun s ↦ deriv (fun u ↦ P.cyclicLagrangian1DB.amendedPotential L
      (Function.update (Function.update ![r, θ] 0 s) 1 u)) (Function.update ![r, θ] 0 s 1)) =
      fun r' ↦ deriv (fun θ' ↦ P.amendedPotential1DB L r' θ') θ by
      ext r'; simp [update_fin2_zero, update_fin2_one]]
  have hev : (fun r' ↦ deriv (fun θ' ↦ P.amendedPotential1DB L r' θ') θ) =ᶠ[𝓝 r] fun r' ↦
      (P.x₁ * P.x₂ * Real.sin θ * r') * (1 / (P.dist₁ r' θ) ^ 3 - 1 / (P.dist₂ r' θ) ^ 3) :=
    (P.eventually_collisionFree_r hq).mono fun r' ⟨_, hd₁', hd₂'⟩ ↦ by
      dsimp only; rw [P.deriv_amendedPotential1DB_θ L hd₁' hd₂']; ring
  rw [hev.deriv_eq]
  have hd_diff := (hasDerivAt_inv_sqrt_cube (P.hasDerivAt_distSq₁_r r θ)
      (Real.sqrt_pos.mp hd₁)).fun_sub
    (hasDerivAt_inv_sqrt_cube (P.hasDerivAt_distSq₂_r r θ) (Real.sqrt_pos.mp hd₂))
  have hlin : HasDerivAt (fun r' ↦ P.x₁ * P.x₂ * Real.sin θ * r') (P.x₁ * P.x₂ * Real.sin θ) r :=
    by simpa using (hasDerivAt_id' r).const_mul (P.x₁ * P.x₂ * Real.sin θ)
  refine ((hlin.fun_mul hd_diff).congr_deriv ?_).deriv
  simp only [dist₁, dist₂] at hd₁ hd₂ ⊢; field_simp [hd₁.ne', hd₂.ne']; ring
theorem coordHessian_amendedPotential1DB_one_zero (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 1 0 =
      coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 1 :=
  congr_fun (congr_fun (coordHessian_isSymm
    (P.contDiffAt_amendedPotential1DB L ⟨hr, hd₁, hd₂⟩)) 0) 1
/-- Simplified mixed `(0, 1)` Hessian entry at angular RE (`\label{eq:1DB_Mixed_PartialV_AtRE}`). -/
theorem coordHessian_amendedPotential1DB_zero_one_of_angular_re (L : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ)
    (hang : Real.sin θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3) = 0) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, θ] 0 1 =
      3 * P.x₁ * P.x₂ * r * Real.sin θ * ((r + P.x₁ * Real.cos θ) / (P.dist₂ r θ) ^ 5 -
        (r - P.x₂ * Real.cos θ) / (P.dist₁ r θ) ^ 5) := by
  rw [P.coordHessian_amendedPotential1DB_zero_one L hr hd₁ hd₂]
  linear_combination P.x₁ * P.x₂ * hang

/-! ### 5. Reduced Equations of Motion, `linearizedMatrix1DB` & Spectral Stability -/

theorem eulerLagrange_cyclic_ddφ_iff {L r dr dθ ddθ dφ ddφ : ℝ}
    (hdφ : dφ = (L - P.moi * dθ) / (r ^ 2 + P.moi)) :
    r ^ 2 * ddφ + 2 * dr * dφ * r + P.moi * (ddθ + ddφ) = 0 ↔
      ddφ = -(2 * r * dr * (L - P.moi * dθ) + P.moi * ddθ * (r ^ 2 + P.moi)) /
        (r ^ 2 + P.moi) ^ 2 := by
  have hI := (P.rotInertia_pos r).ne'
  rw [show r ^ 2 * ddφ + 2 * dr * dφ * r + P.moi * (ddθ + ddφ) = (r ^ 2 + P.moi) * (ddφ -
      -(2 * r * dr * (L - P.moi * dθ) + P.moi * ddθ * (r ^ 2 + P.moi)) / (r ^ 2 + P.moi) ^ 2) by
    rw [hdφ]; field_simp [hI]; ring, mul_eq_zero, or_iff_right hI, sub_eq_zero]
/-- Reduced radial EOM equivalence (`\label{eq:1DBLinearizedEOMsA}`, line 517). -/
theorem reduced_eom_radial_iff {L r θ dθ dφ ddr : ℝ} (hd₁ : 0 < P.dist₁ r θ)
    (hd₂ : 0 < P.dist₂ r θ) (hdφ : dφ = (L - P.moi * dθ) / (r ^ 2 + P.moi)) :
    ddr - r * dφ ^ 2 + deriv (fun r' ↦ P.potential1DB r' θ) r = 0 ↔
      ddr = P.moi * r * dθ * (P.moi * dθ - 2 * L) / (r ^ 2 + P.moi) ^ 2 -
        deriv (fun r' ↦ P.amendedPotential1DB L r' θ) r := by
  have hI := (P.rotInertia_pos r).ne'
  rw [show ddr - r * dφ ^ 2 + deriv (fun r' ↦ P.potential1DB r' θ) r =
      ddr - (P.moi * r * dθ * (P.moi * dθ - 2 * L) / (r ^ 2 + P.moi) ^ 2 -
        deriv (fun r' ↦ P.amendedPotential1DB L r' θ) r) by
    rw [(P.hasDerivAt_potential1DB_r hd₁ hd₂).deriv, P.deriv_amendedPotential1DB_r L hd₁ hd₂, hdφ]
    field_simp [hI]; ring, sub_eq_zero]
/-- Repaired reduced angular EOM equivalence (`\label{eq:1DBLinearizedEOMsB}`, line 520). -/
theorem reduced_eom_angular_iff {L r θ dr dθ ddθ ddφ : ℝ} (hr : 0 < r)
    (hd₁ : 0 < P.dist₁ r θ) (hd₂ : 0 < P.dist₂ r θ)
    (hddφ : ddφ = -(2 * r * dr * (L - P.moi * dθ) + P.moi * ddθ * (r ^ 2 + P.moi)) /
      (r ^ 2 + P.moi) ^ 2) :
    P.moi * (ddθ + ddφ) + deriv (fun θ' ↦ P.potential1DB r θ') θ = 0 ↔
      ddθ = 2 * (L - P.moi * dθ) / (r * (r ^ 2 + P.moi)) * dr -
        (r ^ 2 + P.moi) / (P.moi * r ^ 2) * deriv (fun θ' ↦ P.amendedPotential1DB L r θ') θ := by
  have hI := (P.rotInertia_pos r).ne'; have hB := P.moi_ne_zero; have hr0 := hr.ne'
  rw [(P.hasDerivAt_potential1DB_θ hd₁ hd₂).deriv, P.deriv_amendedPotential1DB_θ L hd₁ hd₂, hddφ]
  set dV := P.x₁ * P.x₂ * r * Real.sin θ * (1 / (P.dist₁ r θ) ^ 3 - 1 / (P.dist₂ r θ) ^ 3)
  rw [show P.moi * (ddθ + -(2 * r * dr * (L - P.moi * dθ) + P.moi * ddθ * (r ^ 2 + P.moi)) /
        (r ^ 2 + P.moi) ^ 2) + dV = (P.moi * r ^ 2 / (r ^ 2 + P.moi)) *
        (ddθ - (2 * (L - P.moi * dθ) / (r * (r ^ 2 + P.moi)) * dr -
          (r ^ 2 + P.moi) / (P.moi * r ^ 2) * dV)) by field_simp [hI, hB, hr0]; ring,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hr0)) hI), sub_eq_zero]
end PointMassDumbbell

private lemma charpoly_phaseBlock4 (a b c d α β : ℝ) :
    (Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![a, b, 0, α], ![c, d, β, 0]]).charpoly =
      X ^ 4 - C (a + d + α * β) * X ^ 2 - C (b * β + c * α) * X + C (a * d - b * c) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.charmatrix, Matrix.submatrix_apply, Matrix.det_fin_three, Matrix.sub_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.lt_def]; norm_num [Matrix.diagonal_apply, C_add, C_sub, C_mul, C_neg]; ring
private lemma coeff_two_phaseBlock4 (a b c d α β : ℝ) :
    (Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![a, b, 0, α], ![c, d, β, 0]]).charpoly.coeff 2 =
      -(a + d + α * β) := by
  rw [charpoly_phaseBlock4]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X,
    coeff_C]; norm_num
/-- Linearized `4 × 4` phase-space matrix $A_{RE}$ with true Coriolis entry `2*L/(r*(r^2+B))`. -/
noncomputable def linearizedMatrix1DB (B r L Vrr Vrθ Vθθ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-Vrr, -Vrθ, 0, -2 * B * L * r / (r ^ 2 + B) ^ 2],
    ![-(r ^ 2 + B) / (B * r ^ 2) * Vrθ, -(r ^ 2 + B) / (B * r ^ 2) * Vθθ,
      2 * L / (r * (r ^ 2 + B)), 0]]
/-- Quadratic coefficient $c_1$ of `(linearizedMatrix1DB ...).charpoly` (line 541). -/
noncomputable def charPolyC1_1DB (B r L Vrr Vθθ : ℝ) : ℝ :=
  Vrr + 4 * B * L ^ 2 / (r ^ 2 + B) ^ 3 + (r ^ 2 + B) / (B * r ^ 2) * Vθθ
/-- Constant coefficient $c_0$ of `(linearizedMatrix1DB ...).charpoly` (line 541). -/
noncomputable def charPolyC0_1DB (B r Vrr Vrθ Vθθ : ℝ) : ℝ :=
  (r ^ 2 + B) / (B * r ^ 2) * (Vθθ * Vrr - Vrθ ^ 2)
/-- Characteristic polynomial `(linearizedMatrix1DB ...).charpoly = X^4 + C c₁ * X^2 + C c₀`. -/
theorem charpoly_linearizedMatrix1DB {B r : ℝ} (L Vrr Vrθ Vθθ : ℝ) (hB : B ≠ 0) (hr : r ≠ 0)
    (hI : r ^ 2 + B ≠ 0) :
    (linearizedMatrix1DB B r L Vrr Vrθ Vθθ).charpoly =
      X ^ 4 + C (charPolyC1_1DB B r L Vrr Vθθ) * X ^ 2 + C (charPolyC0_1DB B r Vrr Vrθ Vθθ) := by
  rw [linearizedMatrix1DB, charpoly_phaseBlock4,
    show -Vrr + -(r ^ 2 + B) / (B * r ^ 2) * Vθθ + -2 * B * L * r / (r ^ 2 + B) ^ 2 *
      (2 * L / (r * (r ^ 2 + B))) = -charPolyC1_1DB B r L Vrr Vθθ by
        rw [charPolyC1_1DB]; field_simp [hB, hr, hI]; ring,
    show -Vrθ * (2 * L / (r * (r ^ 2 + B))) + -(r ^ 2 + B) / (B * r ^ 2) * Vrθ *
      (-2 * B * L * r / (r ^ 2 + B) ^ 2) = 0 by field_simp [hB, hr, hI]; ring,
    show -Vrr * (-(r ^ 2 + B) / (B * r ^ 2) * Vθθ) - -Vrθ * (-(r ^ 2 + B) / (B * r ^ 2) * Vrθ) =
      charPolyC0_1DB B r Vrr Vrθ Vθθ by rw [charPolyC0_1DB]; ring, C_neg, map_zero]; ring
/-- Counterexample on `PointMassDumbbell` (`M₁ = M₂ = x₁ = x₂ = 1/2`) at its collinear RE
`(r, θ) = (2, 0)`: replacing `r * (r^2 + B)` by `r * (r + B^2)` alters `charpoly.coeff 2`. -/
theorem coriolis_paper_typo_counterexample :
    ∃ (P : PointMassDumbbell) (L : ℝ), 0 < L ∧
      P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![2, 0]
        (L / (2 ^ 2 + P.moi)) ∧
      let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![2, 0]
      let A_printed : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1],
        ![-H 0 0, -H 0 1, 0, -2 * P.moi * L * 2 / (2 ^ 2 + P.moi) ^ 2],
        ![-(2 ^ 2 + P.moi) / (P.moi * 2 ^ 2) * H 0 1,
          -(2 ^ 2 + P.moi) / (P.moi * 2 ^ 2) * H 1 1, 2 * L / (2 * (2 + P.moi ^ 2)), 0]]
      A_printed.charpoly.coeff 2 ≠ charPolyC1_1DB P.moi 2 L (H 0 0) (H 1 1) := by
  let P := PointMassDumbbell.ofRatios (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hB : P.moi = 1 / 2 := by norm_num [P, PointMassDumbbell.moi]
  have hd₁ : P.dist₁ 2 0 = 3 / 2 := by
    rw [← sq_eq_sq₀ (P.dist₁_nonneg 2 0) (by norm_num), P.sq_dist₁, PointMassDumbbell.distSq₁,
      Real.cos_zero]; norm_num [P]
  have hd₂ : P.dist₂ 2 0 = 5 / 2 := by
    rw [← sq_eq_sq₀ (P.dist₂_nonneg 2 0) (by norm_num), P.sq_dist₂, PointMassDumbbell.distSq₂,
      Real.cos_zero]; norm_num [P]
  have hg : P.angMomSq1DB 2 0 = 153 / 50 := by
    rw [PointMassDumbbell.angMomSq1DB, hd₁, hd₂, hB, Real.cos_zero]; norm_num [P]
  let L := Real.sqrt (153 / 50); have hLsq : L ^ 2 = 153 / 50 := Real.sq_sqrt (by norm_num)
  refine ⟨P, L, Real.sqrt_pos.mpr (by norm_num), (P.isRelativeEquilibrium_1DB_iff L 2 0 _).2
    ⟨by norm_num, by linarith, by linarith, rfl, .inl Real.sin_zero, hLsq.trans hg.symm⟩, ?_⟩
  intro H A_printed heq; dsimp only [A_printed] at heq
  rw [coeff_two_phaseBlock4, charPolyC1_1DB, hB] at heq
  linarith [hLsq, show -(-H 0 0 + -(2 ^ 2 + (1 / 2 : ℝ)) / ((1 / 2) * 2 ^ 2) * H 1 1 +
      -2 * (1 / 2) * L * 2 / (2 ^ 2 + 1 / 2) ^ 2 * (2 * L / (2 * (2 + (1 / 2) ^ 2)))) -
    (H 0 0 + 4 * (1 / 2) * L ^ 2 / (2 ^ 2 + 1 / 2) ^ 3 +
      (2 ^ 2 + 1 / 2) / ((1 / 2) * 2 ^ 2) * H 1 1) = (16 / 729 : ℝ) * L ^ 2 by ring]
private lemma exists_complex_sq_of_im_pos {a b : ℝ} (hb : 0 < b) :
    ∃ z : ℂ, z ^ 2 = ⟨a, b⟩ ∧ 0 < z.re := by
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr_gt : |a| < r := by
    rw [← sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _), sq_abs, hr_sq]; linarith [sq_pos_of_pos hb]
  have hpa : 0 < (r + a) / 2 := by linarith [(abs_lt.mp hr_gt).1]
  have hma : 0 ≤ (r - a) / 2 := by linarith [(abs_lt.mp hr_gt).2]
  refine ⟨⟨Real.sqrt ((r + a) / 2), Real.sqrt ((r - a) / 2)⟩, Complex.ext ?_ ?_,
    Real.sqrt_pos.mpr hpa⟩
  · simp only [sq, Complex.mul_re, Real.mul_self_sqrt hpa.le, Real.mul_self_sqrt hma]; ring
  · have hprod : Real.sqrt ((r + a) / 2) * Real.sqrt ((r - a) / 2) = b / 2 := by
      rw [← Real.sqrt_mul hpa.le, show (r + a) / 2 * ((r - a) / 2) = (b / 2) ^ 2 by
        linear_combination (1 / 4) * hr_sq, Real.sqrt_sq (by linarith)]
    simp only [sq, Complex.mul_im]; linarith
/-- **Biquadratic Linear Stability Criterion** (`\label{eq:1DB_Linear_Stability_Criteria}`,
line 546): all roots of $z^4 + c_1 z^2 + c_0 = 0$ have `z.re = 0` iff `4*c₀ ≤ c₁^2 ∧ 0 ≤ c₁, c₀`. -/
theorem biquadratic_purelyImaginary_roots_iff (c₁ c₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 → z.re = 0) ↔
      4 * c₀ ≤ c₁ ^ 2 ∧ 0 ≤ c₁ ∧ 0 ≤ c₀ := by
  constructor
  · intro hall
    have hdisc : 4 * c₀ ≤ c₁ ^ 2 := by
      by_contra! hlt
      let d := Real.sqrt (4 * c₀ - c₁ ^ 2); have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
      have hd_sq : d ^ 2 = 4 * c₀ - c₁ ^ 2 := Real.sq_sqrt (by linarith)
      obtain ⟨z, hz_sq, hz_re⟩ := exists_complex_sq_of_im_pos (a := -c₁ / 2) (half_pos hd_pos)
      have hroot : z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 := by
        rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz_sq]
        exact Complex.ext (by simp [sq]; linear_combination -(1 / 4) * hd_sq) (by simp [sq]; ring)
      linarith [hall z hroot]
    let d := Real.sqrt (c₁ ^ 2 - 4 * c₀)
    have hd_sq : d ^ 2 = c₁ ^ 2 - 4 * c₀ := Real.sq_sqrt (by linarith)
    have hw_nonpos : ∀ w : ℝ, w ^ 2 + c₁ * w + c₀ = 0 → w ≤ 0 := fun w hw ↦ by
      by_contra! hw_pos; let z : ℂ := (Real.sqrt w : ℂ)
      have hz2 : z ^ 2 = (w : ℂ) := by simp [z, ← Complex.ofReal_pow, Real.sq_sqrt hw_pos.le]
      have hroot : z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 := by
        rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2]; exact_mod_cast hw
      linarith [show Real.sqrt w = 0 by simpa [z] using hall z hroot, Real.sqrt_pos.mpr hw_pos]
    have hw₁ : (-c₁ + d) / 2 ≤ 0 := hw_nonpos _ (by linear_combination (1 / 4) * hd_sq)
    have hw₂ : (-c₁ - d) / 2 ≤ 0 := hw_nonpos _ (by linear_combination (1 / 4) * hd_sq)
    exact ⟨hdisc, by linarith, by
      nlinarith [show (-c₁ + d) / 2 * ((-c₁ - d) / 2) = c₀ by linear_combination -(1 / 4) * hd_sq]⟩
  · rintro ⟨hdisc, hc1, _⟩ z hz
    let d := Real.sqrt (c₁ ^ 2 - 4 * c₀); have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    have hd_sq : d ^ 2 = c₁ ^ 2 - 4 * c₀ := Real.sq_sqrt (by linarith)
    have hd_le : d ≤ c₁ := by rw [← sq_le_sq₀ hd_nn hc1, hd_sq]; linarith
    have hfac : (z ^ 2 + (((c₁ - d) / 2 : ℝ) : ℂ)) * (z ^ 2 + (((c₁ + d) / 2 : ℝ) : ℂ)) = 0 := by
      rw [← hz, show (((c₁ ^ 2 - d ^ 2) / 4 : ℝ) : ℂ) = (c₀ : ℂ) by rw [hd_sq]; push_cast; ring
        |>.symm]; push_cast; ring
    obtain ⟨u, hu, hzu⟩ : ∃ u : ℝ, 0 ≤ u ∧ z ^ 2 = -(u : ℂ) :=
      (mul_eq_zero.mp hfac).elim
        (fun h1 ↦ ⟨(c₁ - d) / 2, by linarith, eq_neg_of_add_eq_zero_left h1⟩)
        fun h2 ↦ ⟨(c₁ + d) / 2, by linarith, eq_neg_of_add_eq_zero_left h2⟩
    have him := congr_arg Complex.im hzu; have hre := congr_arg Complex.re hzu
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_im, Complex.ofReal_re] at him hre
    rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h0 | h0
    · linarith
    · rw [h0] at hre; nlinarith [sq_nonneg z.re]
/-- **Strict Distinct Imaginary Eigenvalues Criterion**: $z^4 + c_1 z^2 + c_0 = 0$ has four
distinct nonzero purely imaginary roots `±i ω₁, ±i ω₂` (`0 < ω₁ < ω₂`) iff
`4 * c₀ < c₁ ^ 2 ∧ 0 < c₁ ∧ 0 < c₀`. -/
theorem biquadratic_distinct_imaginary_roots_iff (c₁ c₀ : ℝ) :
    (∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ ω₁ < ω₂ ∧
      ∀ z : ℂ, z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 ↔
        z = Complex.I * ω₁ ∨ z = -(Complex.I * ω₁) ∨
          z = Complex.I * ω₂ ∨ z = -(Complex.I * ω₂)) ↔
      4 * c₀ < c₁ ^ 2 ∧ 0 < c₁ ∧ 0 < c₀ := by
  constructor
  · rintro ⟨ω₁, ω₂, hω₁, hω_lt, hiff⟩
    have hall : ∀ z : ℂ, z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 → z.re = 0 := fun z hz ↦ by
      rcases (hiff z).mp hz with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨hdisc, _, hc0⟩ := (biquadratic_purelyImaginary_roots_iff c₁ c₀).mp hall
    have hc0_ne : c₀ ≠ 0 := fun h0 ↦ by
      rcases (hiff 0).mp (by simp [h0]) with h | h | h | h <;>
        { have := congr_arg Complex.im h; simp at this; linarith }
    have hdisc_ne : 4 * c₀ ≠ c₁ ^ 2 := fun heq ↦ by
      have him_eval : ∀ ω : ℝ, (Complex.I * (ω : ℂ)) ^ 4 + (c₁ : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
          (c₀ : ℂ) = ((ω ^ 4 - c₁ * ω ^ 2 + c₀ : ℝ) : ℂ) := fun ω ↦ by
        push_cast; rw [mul_pow, mul_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
          Complex.I_sq]; ring
      have hr1 : ω₁ ^ 4 - c₁ * ω₁ ^ 2 + c₀ = 0 := by
        exact_mod_cast (him_eval ω₁).symm.trans ((hiff (Complex.I * ω₁)).mpr (.inl rfl))
      have hr2 : ω₂ ^ 4 - c₁ * ω₂ ^ 2 + c₀ = 0 := by
        exact_mod_cast (him_eval ω₂).symm.trans
          ((hiff (Complex.I * ω₂)).mpr (.inr (.inr (.inl rfl))))
      have h1 : (ω₁ ^ 2 - c₁ / 2) ^ 2 = 0 := by linear_combination hr1 - (1 / 4) * heq
      have h2 : (ω₂ ^ 2 - c₁ / 2) ^ 2 = 0 := by linear_combination hr2 - (1 / 4) * heq
      nlinarith [sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2, hω₁.trans hω_lt]
    have hc0_pos : 0 < c₀ := lt_of_le_of_ne hc0 hc0_ne.symm
    exact ⟨lt_of_le_of_ne hdisc hdisc_ne, by nlinarith, hc0_pos⟩
  · rintro ⟨hdisc, hc1, hc0⟩
    let d := Real.sqrt (c₁ ^ 2 - 4 * c₀); have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hd_sq : d ^ 2 = c₁ ^ 2 - 4 * c₀ := Real.sq_sqrt (by linarith)
    have hd_lt : d < c₁ := by rw [← sq_lt_sq₀ hd_pos.le hc1.le, hd_sq]; linarith
    let u₁ := (c₁ - d) / 2; let u₂ := (c₁ + d) / 2
    have hu₁ : 0 < u₁ := by dsimp [u₁]; linarith
    have hu_lt : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    refine ⟨Real.sqrt u₁, Real.sqrt u₂, Real.sqrt_pos.mpr hu₁,
      Real.sqrt_lt_sqrt hu₁.le hu_lt, fun z ↦ ?_⟩
    have hs1 : ((Real.sqrt u₁ : ℂ)) ^ 2 = u₁ := by exact_mod_cast Real.sq_sqrt hu₁.le
    have hs2 : ((Real.sqrt u₂ : ℂ)) ^ 2 = u₂ := by exact_mod_cast Real.sq_sqrt (hu₁.trans hu_lt).le
    have hfac : z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) =
        (z - Complex.I * Real.sqrt u₁) * (z + Complex.I * Real.sqrt u₁) *
          ((z - Complex.I * Real.sqrt u₂) * (z + Complex.I * Real.sqrt u₂)) := by
      have hc0_eq : (c₁ ^ 2 - d ^ 2) / 4 = c₀ := by linarith
      calc z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ)
          = (z ^ 2 + (u₁ : ℂ)) * (z ^ 2 + (u₂ : ℂ)) := by
              dsimp [u₁, u₂]; rw [← hc0_eq]; push_cast; ring
        _ = (z ^ 2 - (Complex.I * Real.sqrt u₁) ^ 2) *
              (z ^ 2 - (Complex.I * Real.sqrt u₂) ^ 2) := by
              rw [mul_pow, mul_pow, Complex.I_sq, hs1, hs2]; ring
        _ = _ := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]; tauto
/-- Spectral linear stability equivalence directly on `(linearizedMatrix1DB ...).charpoly`. -/
theorem linearizedMatrix1DB_purelyImaginary_eigenvalues_iff {B r : ℝ} (L Vrr Vrθ Vθθ : ℝ)
    (hB : B ≠ 0) (hr : r ≠ 0) (hI : r ^ 2 + B ≠ 0) :
    (∀ z : ℂ, aeval z (linearizedMatrix1DB B r L Vrr Vrθ Vθθ).charpoly = 0 → z.re = 0) ↔
      4 * charPolyC0_1DB B r Vrr Vrθ Vθθ ≤ (charPolyC1_1DB B r L Vrr Vθθ) ^ 2 ∧
        0 ≤ charPolyC1_1DB B r L Vrr Vθθ ∧ 0 ≤ charPolyC0_1DB B r Vrr Vrθ Vθθ := by
  rw [charpoly_linearizedMatrix1DB L Vrr Vrθ Vθθ hB hr hI,
    ← biquadratic_purelyImaginary_roots_iff]
  exact forall_congr' fun z ↦ by simp [aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
/-- Negative-definite coordinate Hessian test for local maxima on `Fin n → ℝ`. -/
theorem isLocalMaxOn_of_neg_posDef_coordHessian {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} {q₀ : Fin n → ℝ} (hq₀ : q₀ ∈ Ω) (hV : ContDiffAt ℝ 2 V q₀)
    (hcrit : fderiv ℝ V q₀ = 0) (hpd : (-coordHessian V q₀).PosDef) :
    Optimization.IsStrictLocalMinOn (-V) Ω q₀ ∧ IsLocalMaxOn V Ω q₀ := by
  have hfn : fderiv ℝ (-V) = -fderiv ℝ V := funext fun y ↦ fderiv_neg
  have hH : coordHessian (-V) q₀ = -coordHessian V q₀ := by
    ext i j; simp only [coordHessian_apply, Matrix.neg_apply, hfn]; rw [fderiv_neg]; rfl
  have hcrit' : fderiv ℝ (-V) q₀ = 0 := by rw [hfn, Pi.neg_apply, hcrit, neg_zero]
  have hmin := isStrictLocalMinOn_of_posDef_coordHessian hq₀ hV.neg hcrit' (hH ▸ hpd)
  exact ⟨hmin, Filter.Eventually.mono hmin.isLocalMinOn fun _ hx ↦ neg_le_neg_iff.mp hx⟩

end Papers.arxiv_2307_01935
