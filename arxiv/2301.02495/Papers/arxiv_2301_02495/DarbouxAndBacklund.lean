module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.LaxAndReciprocal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Darboux Transformation, 1- and 2-Bäcklund Transformations, and Bianchi Permutability

This module formalizes Section 2 (second half) and Section 3 (first half) of Wu and Li
(`arXiv:2301.02495v1`):

1. **Darboux transformation of the aGX system** (`gxDarbouxT`, `gxDarbouxC`,
   `prop1_agx_darboux_spatial_covariance`, `prop1_agx_darboux_temporal_covariance`):
   covariance of the aGX Lax pair `ψ_y = F ψ`, `ψ_τ = G ψ` under `ψ_{[1]} = T(λ₁, a₁, b₁) ψ`
   where `c₁ = √|a₁^2 - 1|` and `(a₁, b₁)` satisfies the spectral Riccati system at `λ = λ₁`,
   together with the reciprocal differential identities
   `1 / q_{[1]} = 1 / q + a_{1,y} / (a₁^2 - 1)` and `u_{[1]} v_{[1]} = u v + a_{1,τ} / (a₁^2 - 1)`.
2. **1-Bäcklund transformation of the GX system** (`gxBtX`, `gxBtU`, `gxBtV`, `gx_backlund_x_deriv`,
   `gx_backlund_t_deriv`, `prop2_gx_backlund`): transformation `(x, t, u, v) ↦ (x_{[1]}, t_{[1]},
   u_{[1]}, v_{[1]})` with `x_{[1]} = x - (1/2) ln |(a₁ + 1)/(a₁ - 1)|` and the second-order
   Riccati PDE system controlling `a₁`.
3. **Bianchi permutability and 2-Bäcklund transformation** (`bianchiA12`, `bianchiB12`,
   `bianchi_matrix_commutativity`, `prop3_gx_two_backlund`): matrix commutativity
   `T(λ₂, a₁₂, b₁₂) T(λ₁, a₁, b₁) = T(λ₁, a₂₁, b₂₁) T(λ₂, a₂, b₂)` and the explicit 2-step
   Bäcklund transformation `(x_{[12]}, t_{[12]}, u_{[12]}, v_{[12]})`.

## Main declarations

* `gxDarbouxC`, `gxDarbouxT`, `agxDtP`, `agxDtQ`, `agxDtU`, `agxDtV`: Darboux gauge matrix and
  transformed aGX potentials (`\eqref{DTgx}`).
* `prop1_agx_darboux_spatial_covariance`, `prop1_agx_darboux_temporal_covariance`,
  `agx_darboux_reciprocal_laws`: Proposition 1 and Eq. `\eqref{q1}`.
* `gxBtX`, `gxBtU`, `gxBtV`, `gx_backlund_x_deriv`, `gx_backlund_t_deriv`, `prop2_gx_backlund`:
  1-Bäcklund transformation and Riccati PDE system (Proposition 2).
* `bianchiA12`, `bianchiB12`, `bianchiC21`, `bianchi_matrix_commutativity`,
  `prop3_gx_two_backlund`: Bianchi permutability and 2-Bäcklund transformation (Proposition 3).

## Source correspondence

* Section 2, Proposition 1, Eq. `\eqref{DTgx}`: `gxDarbouxT`,
  `prop1_agx_darboux_spatial_covariance`, `prop1_agx_darboux_temporal_covariance`.
* Section 2, Eqs. `\eqref{q1}`–`\eqref{x1}`: `agx_darboux_reciprocal_laws`, `gxBtX`,
  `gx_backlund_x_deriv`, `gx_backlund_t_deriv`.
* Section 2, Proposition 2: `gxBtU`, `gxBtV`, `prop2_gx_backlund`.
* Section 3, Figure `\ref{gxBianchi}`, Eq. `\eqref{ab12}`: `bianchiA12`, `bianchiB12`,
  `bianchiC21`, `bianchi_matrix_commutativity`.
* Section 3, Proposition 3: `gxTwoBtX`, `gxTwoBtU`, `gxTwoBtV`, `prop3_gx_two_backlund`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Darboux transformation for the aGX Lax pair (Proposition 1) -/

noncomputable section DarbouxAGX

/-- Normalization factor `c₁ = √|a₁^2 - 1|` in the GX/aGX Darboux transformation (`\eqref{DTgx}`).
-/
def gxDarbouxC (a1 : ℝ) : ℝ :=
  Real.sqrt |a1 ^ 2 - 1|

theorem gxDarbouxC_def (a1 : ℝ) : gxDarbouxC a1 = Real.sqrt |a1 ^ 2 - 1| := rfl

/-- Whenever `a₁^2 ≠ 1`, `gxDarbouxC a1` is strictly positive and nonzero. -/
theorem gxDarbouxC_ne_zero {a1 : ℝ} (ha : a1 ^ 2 - 1 ≠ 0) : gxDarbouxC a1 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr ha))

/-- Square of `gxDarbouxC a1` is `|a₁^2 - 1|`. -/
theorem gxDarbouxC_sq (a1 : ℝ) : gxDarbouxC a1 ^ 2 = |a1 ^ 2 - 1| :=
  Real.sq_sqrt (abs_nonneg _)

/-- In both regimes `a₁^2 > 1` and `a₁^2 < 1`, if `c₁^2 = |a₁^2 - 1|` and
`2 c₁ c₁_y = ± 2 a₁ a₁_y` accordingly, then `c₁_y / c₁ = a₁ a₁_y / (a₁^2 - 1)`. -/
theorem darbouxc_log_deriv {a1 a1y c1 c1y : ℝ} (ha : a1 ^ 2 - 1 ≠ 0)
    (hc : c1 ^ 2 = |a1 ^ 2 - 1|)
    (hcy : (0 < a1 ^ 2 - 1 → c1 * c1y = a1 * a1y) ∧
      (a1 ^ 2 - 1 < 0 → c1 * c1y = -(a1 * a1y))) :
    c1y / c1 = a1 * a1y / (a1 ^ 2 - 1) := by
  have hc0 : c1 ≠ 0 := by
    intro h0; rw [h0, sq, zero_mul] at hc; exact ha (abs_eq_zero.mp hc.symm)
  rcases lt_trichotomy (a1 ^ 2 - 1) 0 with hneg | hzero | hpos
  · have hc2 : c1 ^ 2 = -(a1 ^ 2 - 1) := by rw [hc, abs_of_neg hneg]
    have h1 := hcy.2 hneg
    field_simp [hc0, ha]
    calc
      c1y * (a1 ^ 2 - 1) = -(c1y * -(a1 ^ 2 - 1)) := by ring
      _ = -(c1y * c1 ^ 2) := by rw [← hc2]
      _ = -(c1 * (c1 * c1y)) := by ring
      _ = -(c1 * -(a1 * a1y)) := by rw [h1]
      _ = a1 * a1y * c1 := by ring
    ring
  · exact absurd hzero ha
  · have hc2 : c1 ^ 2 = a1 ^ 2 - 1 := by rw [hc, abs_of_pos hpos]
    have h1 := hcy.1 hpos
    field_simp [hc0, ha]
    calc
      c1y * (a1 ^ 2 - 1) = c1y * c1 ^ 2 := by rw [hc2]
      _ = c1 * (c1 * c1y) := by ring
      _ = c1 * (a1 * a1y) := by rw [h1]
      _ = a1 * a1y * c1 := by ring
    ring

/-- Darboux gauge matrix `T(λ₁, a₁, b₁)` (`\eqref{DTgx}`). -/
def gxDarbouxT (lam lam1 a1 b1 c1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(a1 / c1)
    | 0, 1 => lam * (a1 ^ 2 - 1) / (lam1 * b1 * c1)
    | 0, 2 => 1 / c1
    | 1, 0 => 0
    | 1, 1 => -1
    | 1, 2 => lam * b1 / lam1
    | 2, 0 => 1 / c1
    | 2, 1 => 0
    | 2, 2 => -(a1 / c1)
    | _, _ => 0

/-- Derivative `T_y` (or `T_τ`) of the Darboux gauge matrix `T(λ₁, a₁, b₁)`. -/
def gxDarbouxTd (lam lam1 a1 a1d b1 b1d c1 c1d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -((a1d * c1 - a1 * c1d) / c1 ^ 2)
    | 0, 1 => (lam / lam1) *
        ((2 * a1 * a1d * (b1 * c1) - (a1 ^ 2 - 1) * (b1d * c1 + b1 * c1d)) / (b1 * c1) ^ 2)
    | 0, 2 => -(c1d / c1 ^ 2)
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => lam * b1d / lam1
    | 2, 0 => -(c1d / c1 ^ 2)
    | 2, 1 => 0
    | 2, 2 => -((a1d * c1 - a1 * c1d) / c1 ^ 2)
    | _, _ => 0

/-- Darboux-transformed potential `p_{[1]}` (`\eqref{DTgx}`). -/
def agxDtP (p q a1 b1 c1 : ℝ) : ℝ :=
  q * (a1 ^ 2 - 1) / (p * b1 ^ 2 * c1)

/-- Darboux-transformed potential `q_{[1]}` (`\eqref{DTgx}`). -/
def agxDtQ (lam1 p a1 b1 : ℝ) : ℝ :=
  (a1 ^ 2 - 1) / (lam1 * p * b1)

/-- Darboux-transformed potential `u_{[1]}` (`\eqref{DTgx}`). -/
def agxDtU (u uy q a1 c1 : ℝ) : ℝ :=
  (1 / c1) * (u * a1 - uy * q)

/-- Darboux-transformed potential `v_{[1]}` (`\eqref{DTgx}`). -/
def agxDtV (v vy q lam1 a1 b1 c1 : ℝ) : ℝ :=
  (c1 / (a1 ^ 2 - 1)) * (v * a1 - vy * q - b1 / lam1)

/-- Riccati equations satisfied by `a₁ = φ₁ / φ₃`, `b₁ = φ₂ / φ₃` when `(φ₁, φ₂, φ₃)^T` solves
the aGX Lax pair at `λ = λ₁`. -/
def IsAGXDarbouxRiccati (lam1 p q u uy v vy a1 a1y a1τ b1 b1y b1τ : ℝ) : Prop :=
  a1y = lam1 * p * b1 - (a1 ^ 2 - 1) / q ∧
    b1y = lam1 * (q / p) - a1 * b1 / q ∧
    a1τ = -(uy * v * q * a1) + (uy * q / lam1) * b1 + u * v + uy * vy * q ^ 2 -
      a1 * ((u / lam1) * b1 + u * vy * q) ∧
    b1τ = (v / lam1) * a1 + (uy * v * q - u * vy * q - 1 / lam1 ^ 2) * b1 - vy * q / lam1 -
      b1 * ((u / lam1) * b1 + u * vy * q)

/-- Derivation of `IsAGXDarbouxRiccati` from a special solution `φ = (φ₁, φ₂, φ₃)^T` of the aGX
Lax pair `φ_y = F(λ₁) φ`, `φ_τ = G(λ₁) φ` (`φ₃ ≠ 0`). -/
theorem agx_lax_solution_to_riccati
    {lam1 p q u uy v vy φ1 φ1y φ1τ φ2 φ2y φ2τ φ3 φ3y φ3τ : ℝ}
    (hφ3 : φ3 ≠ 0)
    (hφy : (fun i ↦ match i.1 with | 0 => φ1y | 1 => φ2y | _ => φ3y) =
      agxLaxF lam1 p q *ᵥ (fun i ↦ match i.1 with | 0 => φ1 | 1 => φ2 | _ => φ3))
    (hφτ : (fun i ↦ match i.1 with | 0 => φ1τ | 1 => φ2τ | _ => φ3τ) =
      agxLaxG lam1 u uy v vy q *ᵥ (fun i ↦ match i.1 with | 0 => φ1 | 1 => φ2 | _ => φ3)) :
    let a1 := φ1 / φ3
    let b1 := φ2 / φ3
    let a1y := (φ1y * φ3 - φ1 * φ3y) / φ3 ^ 2
    let b1y := (φ2y * φ3 - φ2 * φ3y) / φ3 ^ 2
    let a1τ := (φ1τ * φ3 - φ1 * φ3τ) / φ3 ^ 2
    let b1τ := (φ2τ * φ3 - φ2 * φ3τ) / φ3 ^ 2
    IsAGXDarbouxRiccati lam1 p q u uy v vy a1 a1y a1τ b1 b1y b1τ := by
  have hy0 := congrFun hφy 0
  have hy1 := congrFun hφy 1
  have hy2 := congrFun hφy 2
  have hτ0 := congrFun hφτ 0
  have hτ1 := congrFun hφτ 1
  have hτ2 := congrFun hφτ 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, agxLaxF_apply, agxLaxG_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hy0 hy1 hy2 hτ0 hτ1 hτ2
  dsimp only [IsAGXDarbouxRiccati]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy0, hy2]; field_simp [hφ3]; ring
  · rw [hy1, hy2]; simp only [zero_mul, zero_add, add_zero]; field_simp [hφ3]
  · rw [hτ0, hτ2]; field_simp [hφ3]; ring
  · rw [hτ1, hτ2]; field_simp [hφ3]; ring

/-- **Proposition 1 (Spatial Lax covariance under Darboux transformation)**: if `(a₁, b₁)`
satisfies the spatial Riccati equations at `λ = λ₁` and `c₁_y / c₁ = a₁ a₁_y / (a₁^2 - 1)`,
then `T_y + T F(λ) = F_{[1]}(λ) T` for all `λ`. -/
theorem prop1_agx_darboux_spatial_covariance
    {lam lam1 p q a1 a1y b1 b1y c1 c1y : ℝ}
    (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : a1 ^ 2 - 1 ≠ 0) (hb1 : b1 ≠ 0) (hc1 : c1 ≠ 0)
    (hcy : c1y / c1 = a1 * a1y / (a1 ^ 2 - 1))
    (ha1y : a1y = lam1 * p * b1 - (a1 ^ 2 - 1) / q)
    (hb1y : b1y = lam1 * (q / p) - a1 * b1 / q) :
    gxDarbouxTd lam lam1 a1 a1y b1 b1y c1 c1y +
        gxDarbouxT lam lam1 a1 b1 c1 * agxLaxF lam p q =
      agxLaxF lam (agxDtP p q a1 b1 c1) (agxDtQ lam1 p a1 b1) *
        gxDarbouxT lam lam1 a1 b1 c1 := by
  have hc1y : c1y = c1 * a1 * a1y / (a1 ^ 2 - 1) := by
    field_simp [hc1, ha] at hcy ⊢; linear_combination hcy
  have hp1 : q * a1 ^ 2 * c1⁻¹ * b1⁻¹ ^ 2 * p⁻¹ - q * c1⁻¹ * b1⁻¹ ^ 2 * p⁻¹ ≠ 0 := by
    have hne : q * (a1 ^ 2 - 1) / (p * b1 ^ 2 * c1) ≠ 0 :=
      div_ne_zero (mul_ne_zero hq ha) (mul_ne_zero (mul_ne_zero hp (pow_ne_zero 2 hb1)) hc1)
    convert hne using 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, gxDarbouxTd, gxDarbouxT,
      agxLaxF_apply, agxDtP, agxDtQ, of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [hc1y, ha1y]; field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring
  · rw [hc1y, ha1y, hb1y]; field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring
  · rw [hc1y, ha1y]; field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring
  · field_simp [hlam1, hp, hq, ha, hb1, hc1, hp1]; ring
  · ring
  · rw [hb1y]; field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring
  · rw [hc1y, ha1y]; field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring
  · field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring
  · rw [hc1y, ha1y]; field_simp [hlam1, hp, hq, ha, hb1, hc1]; ring

/-- **Proposition 1 (Temporal Lax covariance under Darboux transformation)**: if `(a₁, b₁)`
satisfies the Riccati equations at `λ = λ₁`, `c₁_τ / c₁ = a₁ a₁_τ / (a₁^2 - 1)`, and
`(u, v, p, q)` satisfies the static aGX equations `u_{yy} q^2 + u_y q q_y + p q - u = 0` and
`v_{yy} q^2 + q q_y v_y + p⁻¹ q^2 - v = 0`, then `T_τ + T G(λ) = G_{[1]}(λ) T` for all `λ`. -/
theorem prop1_agx_darboux_temporal_covariance
    {lam lam1 p q qy u uy uyy v vy vyy a1 a1y a1τ b1 b1y b1τ c1 c1τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : a1 ^ 2 - 1 ≠ 0) (hb1 : b1 ≠ 0) (hc1 : c1 ≠ 0)
    (hcτ : c1τ / c1 = a1 * a1τ / (a1 ^ 2 - 1))
    (hric : IsAGXDarbouxRiccati lam1 p q u uy v vy a1 a1y a1τ b1 b1y b1τ)
    (hu : uyy * q ^ 2 + uy * q * qy + p * q - u = 0)
    (hv : vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v = 0) :
    let u1 := agxDtU u uy q a1 c1
    let u1y := (1 / c1) * (-(a1 * a1y / (a1 ^ 2 - 1)) * (u * a1 - uy * q) +
      (uy * a1 + u * a1y - uyy * q - uy * qy))
    let v1 := agxDtV v vy q lam1 a1 b1 c1
    let v1y := (c1 / (a1 ^ 2 - 1)) *
      (-(a1 * a1y / (a1 ^ 2 - 1)) * (v * a1 - vy * q - b1 / lam1) +
        (vy * a1 + v * a1y - vyy * q - vy * qy - b1y / lam1))
    gxDarbouxTd lam lam1 a1 a1τ b1 b1τ c1 c1τ +
        gxDarbouxT lam lam1 a1 b1 c1 * agxLaxG lam u uy v vy q =
      agxLaxG lam u1 u1y v1 v1y (agxDtQ lam1 p a1 b1) *
        gxDarbouxT lam lam1 a1 b1 c1 := by
  obtain ⟨ha1y, hb1y, ha1τ, hb1τ⟩ := hric
  have hc1τ : c1τ = c1 * a1 * a1τ / (a1 ^ 2 - 1) := by
    field_simp [hc1, ha] at hcτ ⊢; linear_combination hcτ
  have hu1y_chain :
      (1 / c1) * (-(a1 * a1y / (a1 ^ 2 - 1)) * (u * a1 - uy * q) +
        (uy * a1 + u * a1y - uyy * q - uy * qy)) =
      (lam1 * p * b1 / (c1 * (a1 ^ 2 - 1))) *
        (uy * q * a1 - u + (a1 ^ 2 - 1) / (lam1 * b1)) := by
    rw [ha1y]
    field_simp [hlam1, hq, ha, hb1, hc1]
    linear_combination (-(a1 ^ 2 - 1)) * hu
  have hv1y_chain :
      (c1 / (a1 ^ 2 - 1)) *
        (-(a1 * a1y / (a1 ^ 2 - 1)) * (v * a1 - vy * q - b1 / lam1) +
          (vy * a1 + v * a1y - vyy * q - vy * qy - b1y / lam1)) =
      (c1 * lam1 * p * b1 / (a1 ^ 2 - 1) ^ 2) * (vy * q * a1 - v + (b1 / lam1) * a1) := by
    have hv' : p * (vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v) = 0 := by rw [hv, mul_zero]
    field_simp [hp] at hv'
    rw [ha1y, hb1y]
    field_simp [hlam1, hp, hq, ha, hc1]
    linear_combination -(a1 ^ 2 - 1) * lam1 * hv'
  dsimp only
  rw [hu1y_chain, hv1y_chain]
  dsimp only [agxDtU, agxDtV, agxDtQ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, gxDarbouxTd, gxDarbouxT,
      agxLaxG_apply, of_apply, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    (try rw [hc1τ]) <;>
    (try rw [ha1τ]) <;>
    (try rw [hb1τ]) <;>
    field_simp [hlam, hlam1, hp, hq, ha, hb1, hc1] <;>
    ring

/-- **Reciprocal differential identities (`\eqref{q1}`)**: under the Darboux transformation of
Proposition 1, `1 / q_{[1]} = 1 / q + a_{1,y} / (a₁^2 - 1)` and
`u_{[1]} v_{[1]} = u v + a_{1,τ} / (a₁^2 - 1)`. -/
theorem agx_darboux_reciprocal_laws
    {lam1 p q u uy v vy a1 a1y a1τ b1 b1y b1τ c1 : ℝ}
    (hlam1 : lam1 ≠ 0) (hq : q ≠ 0)
    (ha : a1 ^ 2 - 1 ≠ 0) (hc1 : c1 ≠ 0)
    (hric : IsAGXDarbouxRiccati lam1 p q u uy v vy a1 a1y a1τ b1 b1y b1τ) :
    1 / agxDtQ lam1 p a1 b1 = 1 / q + a1y / (a1 ^ 2 - 1) ∧
      agxDtU u uy q a1 c1 * agxDtV v vy q lam1 a1 b1 c1 = u * v + a1τ / (a1 ^ 2 - 1) := by
  obtain ⟨ha1y, _, ha1τ, _⟩ := hric
  constructor
  · simp only [agxDtQ]
    rw [ha1y]
    field_simp [hlam1, hq, ha]
    ring
  · simp only [agxDtU, agxDtV]
    rw [ha1τ]
    field_simp [hlam1, hq, ha, hc1]
    ring

end DarbouxAGX

/-! ### 2. 1-Bäcklund transformation of the GX system (Proposition 2) -/

noncomputable section OneBacklundGX

private theorem hasDerivAt_log_abs {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun s ↦ Real.log |f s|) (f' / f x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun s ↦ Real.log |f s|) =ᶠ[nhds x] (fun s ↦ Real.log (-f s)) := by
      filter_upwards [hf.continuousAt.eventually (Iio_mem_nhds hneg)] with s hs
      rw [abs_of_neg hs]
    convert (hf.neg.log (neg_ne_zero.mpr hx)).congr_of_eventuallyEq hev using 1
    simp only [Pi.neg_apply]
    field_simp
  · have hev : (fun s ↦ Real.log |f s|) =ᶠ[nhds x] (fun s ↦ Real.log (f s)) := by
      filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
      rw [abs_of_pos hs]
    exact (hf.log hx).congr_of_eventuallyEq hev

/-- Spatial coordinate transformation `x_{[1]} = x - (1/2) ln |(a₁ + 1)/(a₁ - 1)|`
(`\eqref{x1}`). -/
def gxBtX (x a1 : ℝ) : ℝ :=
  x - (1 / 2) * Real.log |(a1 + 1) / (a1 - 1)|

theorem gxBtX_def (x a1 : ℝ) :
    gxBtX x a1 = x - (1 / 2) * Real.log |(a1 + 1) / (a1 - 1)| := rfl

/-- Derivative of `f(s) = s - (1/2) ln |(a₁(s) + 1)/(a₁(s) - 1)|` with respect to `s`:
`x_{[1],x} = 1 + a_{1,x} / (a₁^2 - 1)`. -/
theorem gx_backlund_x_deriv {a1 : ℝ → ℝ} {x a1x : ℝ}
    (ha_plus : a1 x + 1 ≠ 0) (ha_minus : a1 x - 1 ≠ 0)
    (ha1 : HasDerivAt a1 a1x x) :
    HasDerivAt (fun s ↦ gxBtX s (a1 s)) (1 + a1x / (a1 x ^ 2 - 1)) x := by
  have ha_sq : a1 x ^ 2 - 1 ≠ 0 := by
    have hmul : (a1 x + 1) * (a1 x - 1) ≠ 0 := mul_ne_zero ha_plus ha_minus
    convert hmul using 1; ring
  have hq_ne : (a1 x + 1) / (a1 x - 1) ≠ 0 := div_ne_zero ha_plus ha_minus
  have hquot : HasDerivAt (fun s ↦ (a1 s + 1) / (a1 s - 1))
      ((a1x * (a1 x - 1) - (a1 x + 1) * a1x) / (a1 x - 1) ^ 2) x :=
    (ha1.add_const 1).div (ha1.sub_const 1) ha_minus
  have hlog : HasDerivAt (fun s ↦ Real.log |(a1 s + 1) / (a1 s - 1)|)
      (((a1x * (a1 x - 1) - (a1 x + 1) * a1x) / (a1 x - 1) ^ 2) /
        ((a1 x + 1) / (a1 x - 1))) x :=
    hasDerivAt_log_abs hquot hq_ne
  have hfull : HasDerivAt (fun s ↦ s - (1 / 2) * Real.log |(a1 s + 1) / (a1 s - 1)|)
      (1 - (1 / 2) * (((a1x * (a1 x - 1) - (a1 x + 1) * a1x) / (a1 x - 1) ^ 2) /
        ((a1 x + 1) / (a1 x - 1)))) x :=
    (hasDerivAt_id x).sub (hlog.const_mul (1 / 2))
  change HasDerivAt (fun s ↦ s - (1 / 2) * Real.log |(a1 s + 1) / (a1 s - 1)|) _ x
  convert hfull using 1
  field_simp
  ring

/-- Derivative of `t ↦ x - (1/2) ln |(a₁(t) + 1)/(a₁(t) - 1)|` with respect to `t`:
`x_{[1],t} = a_{1,t} / (a₁^2 - 1)`. -/
theorem gx_backlund_t_deriv {x : ℝ} {a1 : ℝ → ℝ} {t a1t : ℝ}
    (ha_plus : a1 t + 1 ≠ 0) (ha_minus : a1 t - 1 ≠ 0)
    (ha1 : HasDerivAt a1 a1t t) :
    HasDerivAt (fun s ↦ gxBtX x (a1 s)) (a1t / (a1 t ^ 2 - 1)) t := by
  have ha_sq : a1 t ^ 2 - 1 ≠ 0 := by
    have hmul : (a1 t + 1) * (a1 t - 1) ≠ 0 := mul_ne_zero ha_plus ha_minus
    convert hmul using 1; ring
  have hq_ne : (a1 t + 1) / (a1 t - 1) ≠ 0 := div_ne_zero ha_plus ha_minus
  have hquot : HasDerivAt (fun s ↦ (a1 s + 1) / (a1 s - 1))
      ((a1t * (a1 t - 1) - (a1 t + 1) * a1t) / (a1 t - 1) ^ 2) t :=
    (ha1.add_const 1).div (ha1.sub_const 1) ha_minus
  have hlog : HasDerivAt (fun s ↦ Real.log |(a1 s + 1) / (a1 s - 1)|)
      (((a1t * (a1 t - 1) - (a1 t + 1) * a1t) / (a1 t - 1) ^ 2) /
        ((a1 t + 1) / (a1 t - 1))) t :=
    hasDerivAt_log_abs hquot hq_ne
  have hfull : HasDerivAt (fun s ↦ x - (1 / 2) * Real.log |(a1 s + 1) / (a1 s - 1)|)
      (0 - (1 / 2) * (((a1t * (a1 t - 1) - (a1 t + 1) * a1t) / (a1 t - 1) ^ 2) /
        ((a1 t + 1) / (a1 t - 1)))) t :=
    (hasDerivAt_const t x).sub (hlog.const_mul (1 / 2))
  change HasDerivAt (fun s ↦ x - (1 / 2) * Real.log |(a1 s + 1) / (a1 s - 1)|) _ t
  convert hfull using 1
  field_simp
  ring

/-- 1-Bäcklund-transformed field `u_{[1]}` of Proposition 2 (`\eqref{189}`). -/
def gxBtU (u ux a1 c1 : ℝ) : ℝ :=
  (1 / c1) * (u * a1 - ux)

theorem gxBtU_def (u ux a1 c1 : ℝ) : gxBtU u ux a1 c1 = (1 / c1) * (u * a1 - ux) := rfl

/-- 1-Bäcklund-transformed field `v_{[1]}` of Proposition 2 (`\eqref{190}`). -/
def gxBtV (v vx m lam1 a1 a1x c1 : ℝ) : ℝ :=
  (c1 / (a1 ^ 2 - 1)) * (v * a1 - vx - (a1x + a1 ^ 2 - 1) / (lam1 ^ 2 * m))

theorem gxBtV_def (v vx m lam1 a1 a1x c1 : ℝ) :
    gxBtV v vx m lam1 a1 a1x c1 =
      (c1 / (a1 ^ 2 - 1)) * (v * a1 - vx - (a1x + a1 ^ 2 - 1) / (lam1 ^ 2 * m)) := rfl

/-- Riccati PDE system controlling `a₁` in Proposition 2 (`\eqref{194}`–`\eqref{195}`). -/
def IsGXBacklundRiccati (lam1 u ux v vx m mx n a1 a1x a1xx a1t : ℝ) : Prop :=
  a1xx = (mx / m - a1) * (a1x + a1 ^ 2 - 1) - 2 * a1 * a1x + lam1 ^ 2 * m * n ∧
    a1t = ((ux - u * a1) / (lam1 ^ 2 * m)) * (a1x + a1 ^ 2 - 1) -
      (ux * v * a1 + u * vx * a1 + u * v * a1x) + u * v + ux * vx

/-- Derivation of `b₁ = (a_{1,x} + a₁^2 - 1)/(λ₁ m)` and the GX Lax Riccati equations from a
special solution `φ = (φ₁, φ₂, φ₃)^T` of the GX Lax pair `φ_x = U(λ₁) φ`, `φ_t = V(λ₁) φ`
(`λ₁ ≠ 0`, `m ≠ 0`, `φ₃ ≠ 0`). -/
theorem gx_lax_solution_to_backlund_riccati
    {lam1 u ux v vx m n φ1 φ1x φ1t φ2 φ2x φ2t φ3 φ3x φ3t : ℝ}
    (hlam1 : lam1 ≠ 0) (hm : m ≠ 0) (hφ3 : φ3 ≠ 0)
    (hφx : (fun i ↦ match i.1 with | 0 => φ1x | 1 => φ2x | _ => φ3x) =
      gxLaxU lam1 m n *ᵥ (fun i ↦ match i.1 with | 0 => φ1 | 1 => φ2 | _ => φ3))
    (hφt : (fun i ↦ match i.1 with | 0 => φ1t | 1 => φ2t | _ => φ3t) =
      gxLaxV lam1 u ux v vx m n *ᵥ (fun i ↦ match i.1 with | 0 => φ1 | 1 => φ2 | _ => φ3)) :
    let a1 := φ1 / φ3
    let b1 := φ2 / φ3
    let a1x := (φ1x * φ3 - φ1 * φ3x) / φ3 ^ 2
    let b1x := (φ2x * φ3 - φ2 * φ3x) / φ3 ^ 2
    let a1t := (φ1t * φ3 - φ1 * φ3t) / φ3 ^ 2
    b1 = (a1x + a1 ^ 2 - 1) / (lam1 * m) ∧
      b1x = lam1 * n - a1 * b1 ∧
      a1t = -(ux * v * a1) + (ux / lam1 - lam1 * u * v * m) * b1 + ux * vx -
        a1 * (-(u * v * a1) + (u / lam1) * b1 + u * vx) := by
  have hx0 := congrFun hφx 0
  have hx1 := congrFun hφx 1
  have hx2 := congrFun hφx 2
  have ht0 := congrFun hφt 0
  have ht1 := congrFun hφt 1
  have ht2 := congrFun hφt 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, gxLaxU_apply, gxLaxV_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hx0 hx1 hx2 ht0 ht1 ht2
  refine ⟨?_, ?_, ?_⟩
  · rw [hx0, hx2]; field_simp [hlam1, hm, hφ3]; ring
  · rw [hx1, hx2]; simp only [zero_mul, zero_add, add_zero]; field_simp [hφ3]
  · rw [ht0, ht2]; field_simp [hlam1, hφ3]

/-- **Proposition 2 (Derivation of the GX Bäcklund transformation and Riccati PDEs)**:
if `b₁ = (a_{1,x} + a₁^2 - 1) / (λ₁ m)` solves the GX Lax Riccati equations at `λ = λ₁`,
then:
1. `gxBtU` and `gxBtV` agree with `agxDtU` and `agxDtV` (`u_x = q u_y`, `v_x = q v_y`);
2. `a₁` satisfies the second-order Riccati PDE system `IsGXBacklundRiccati`. -/
theorem prop2_gx_backlund
    {lam1 u ux uy v vx m mx n q a1 a1x a1xx a1t b1 b1x c1 : ℝ}
    (hlam1 : lam1 ≠ 0) (hm : m ≠ 0) (hq : q ≠ 0)
    (ha : a1 ^ 2 - 1 ≠ 0) (hc1 : c1 ≠ 0)
    (hux : ux = q * uy)
    (hb1 : b1 = (a1x + a1 ^ 2 - 1) / (lam1 * m))
    (ha1xx : a1xx + 2 * a1 * a1x = lam1 * mx * b1 + lam1 * m * b1x)
    (hb1x : b1x = lam1 * n - a1 * b1)
    (ha1t : a1t = -(ux * v * a1) + (ux / lam1 - lam1 * u * v * m) * b1 + ux * vx -
      a1 * (-(u * v * a1) + (u / lam1) * b1 + u * vx)) :
    gxBtU u ux a1 c1 = agxDtU u uy q a1 c1 ∧
      gxBtV v vx m lam1 a1 a1x c1 = agxDtV v (vx / q) q lam1 a1 b1 c1 ∧
      IsGXBacklundRiccati lam1 u ux v vx m mx n a1 a1x a1xx a1t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gxBtU, agxDtU, hux]; ring
  · simp only [gxBtV, agxDtV]
    rw [hb1]
    field_simp [hlam1, hm, hq, ha, hc1]
  · rw [hb1x, hb1] at ha1xx
    field_simp [hlam1, hm] at ha1xx ⊢
    linear_combination ha1xx
  · rw [hb1] at ha1t
    field_simp [hlam1, hm] at ha1t ⊢
    linear_combination ha1t

end OneBacklundGX

/-! ### 3. Bianchi permutability and 2-Bäcklund transformation (Proposition 3) -/

noncomputable section BianchiAndTwoBT

/-- Bianchi permutability update `a₁₂` (`\eqref{ab12}`). -/
def bianchiA12 (lam1 lam2 a1 b1 a2 b2 : ℝ) : ℝ :=
  (lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1))

theorem bianchiA12_def (lam1 lam2 a1 b1 a2 b2 : ℝ) :
    bianchiA12 lam1 lam2 a1 b1 a2 b2 =
      (lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1)) := rfl

/-- Bianchi permutability update `b₁₂` (`\eqref{ab12}`). -/
def bianchiB12 (lam1 lam2 a1 b1 a2 b2 c1 : ℝ) : ℝ :=
  (lam2 * b1 - lam1 * b2) * c1 / (lam1 * (a2 - a1))

theorem bianchiB12_def (lam1 lam2 a1 b1 a2 b2 c1 : ℝ) :
    bianchiB12 lam1 lam2 a1 b1 a2 b2 c1 = (lam2 * b1 - lam1 * b2) * c1 / (lam1 * (a2 - a1)) :=
  rfl

/-- Bianchi permutability normalization `c₂₁` (`\eqref{ab12}`). -/
def bianchiC21 (lam1 lam2 a1 b1 c1 a2 b2 c2 c12 : ℝ) : ℝ :=
  (a2 ^ 2 - 1) * lam1 * b1 * c1 / ((a1 ^ 2 - 1) * lam2 * b2 * c2) * c12

theorem bianchiC21_def (lam1 lam2 a1 b1 c1 a2 b2 c2 c12 : ℝ) :
    bianchiC21 lam1 lam2 a1 b1 c1 a2 b2 c2 c12 =
      (a2 ^ 2 - 1) * lam1 * b1 * c1 / ((a1 ^ 2 - 1) * lam2 * b2 * c2) * c12 := rfl

/-- **Bianchi permutability matrix commutativity (`\eqref{224}`)**:
`T(λ₂, a₁₂, b₁₂) T(λ₁, a₁, b₁) = T(λ₁, a₂₁, b₂₁) T(λ₂, a₂, b₂)` holds identically in `λ`
for `a₁₂ = bianchiA12 lam1 lam2 a1 b1 a2 b2`, `a₂₁ = bianchiA12 lam2 lam1 a2 b2 a1 b1`,
`b₁₂ = bianchiB12 lam1 lam2 a1 b1 a2 b2 c1`, `b₂₁ = bianchiB12 lam2 lam1 a2 b2 a1 b1 c2`, and
`c₂₁ = bianchiC21 lam1 lam2 a1 b1 c1 a2 b2 c2 c12`. -/
theorem bianchi_matrix_commutativity
    {lam lam1 lam2 a1 b1 c1 a2 b2 c2 c12 : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (ha1 : a1 ^ 2 - 1 ≠ 0) (ha2 : a2 ^ 2 - 1 ≠ 0)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc12 : c12 ≠ 0)
    (ha12_diff : a2 - a1 ≠ 0) (hb12_ne : lam2 * b1 - lam1 * b2 ≠ 0) :
    let a12 := bianchiA12 lam1 lam2 a1 b1 a2 b2
    let b12 := bianchiB12 lam1 lam2 a1 b1 a2 b2 c1
    let a21 := bianchiA12 lam2 lam1 a2 b2 a1 b1
    let b21 := bianchiB12 lam2 lam1 a2 b2 a1 b1 c2
    let c21 := bianchiC21 lam1 lam2 a1 b1 c1 a2 b2 c2 c12
    gxDarbouxT lam lam2 a12 b12 c12 * gxDarbouxT lam lam1 a1 b1 c1 =
      gxDarbouxT lam lam1 a21 b21 c21 * gxDarbouxT lam lam2 a2 b2 c2 := by
  intro a12 b12 a21 b21 c21
  have hb12_0 : b12 ≠ 0 := div_ne_zero (mul_ne_zero hb12_ne hc1) (mul_ne_zero hlam1 ha12_diff)
  have hb21_0 : b21 ≠ 0 := by
    apply div_ne_zero (mul_ne_zero _ hc2) (mul_ne_zero hlam2 _)
    · intro h; apply hb12_ne; linear_combination -h
    · intro h; apply ha12_diff; linear_combination -h
  have hc21_0 : c21 ≠ 0 := by
    apply mul_ne_zero (div_ne_zero _ _) hc12
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha2 hlam1) hb1) hc1
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hlam2) hb2) hc2
  dsimp only [a12, a21, bianchiA12]
  have hneg_a : a1 - a2 = -(a2 - a1) := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, gxDarbouxT, of_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two] <;>
    (try rw [hneg_a]) <;>
    field_simp [hlam1, hlam2, hb1, hb2, hc1, hc2, hc12, ha12_diff, hb12_0, hb21_0, hc21_0] <;>
    dsimp only [b12, b21, c21, bianchiB12, bianchiC21] <;>
    (try rw [hneg_a]) <;>
    field_simp [hlam1, hlam2, ha1, ha2, hb1, hb2, hc1, hc2, hc12, ha12_diff] <;>
    ring

/-- 2-Bäcklund coordinate `x_{[12]}` of Proposition 3 (`\eqref{237}`). -/
def gxTwoBtX (x a1 a12 : ℝ) : ℝ :=
  x - (1 / 2) * Real.log |((a1 + 1) * (a12 + 1)) / ((a1 - 1) * (a12 - 1))|

theorem gxTwoBtX_def (x a1 a12 : ℝ) :
    gxTwoBtX x a1 a12 = x - (1 / 2) * Real.log |((a1 + 1) * (a12 + 1)) / ((a1 - 1) * (a12 - 1))| :=
  rfl

/-- 2-Bäcklund potential `u_{[12]}` of Proposition 3 (`\eqref{238}`). -/
def gxTwoBtU (lam1 u ux a1 b1 c1 a12 c12 : ℝ) : ℝ :=
  (1 / (c1 * c12)) * (u * (a1 * a12 + 1) - ux * (a1 + a12) - (a1 ^ 2 - 1) / (lam1 * b1))

theorem gxTwoBtU_def (lam1 u ux a1 b1 c1 a12 c12 : ℝ) :
    gxTwoBtU lam1 u ux a1 b1 c1 a12 c12 =
      (1 / (c1 * c12)) * (u * (a1 * a12 + 1) - ux * (a1 + a12) - (a1 ^ 2 - 1) / (lam1 * b1)) := rfl

/-- 2-Bäcklund potential `v_{[12]}` of Proposition 3 (`\eqref{239}`–`\eqref{240}`). -/
def gxTwoBtV (lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 : ℝ) : ℝ :=
  (c1 * c12 / ((a1 ^ 2 - 1) * (a12 ^ 2 - 1))) *
      (v * (a1 * a12 + 1) - (vx + b1 / lam1) * (a1 + a12)) -
    (c1 * c12 / ((a2 - a1) * (a12 ^ 2 - 1))) * (b1 / lam1 - b2 / lam2)

theorem gxTwoBtV_def (lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 : ℝ) :
    gxTwoBtV lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 =
      (c1 * c12 / ((a1 ^ 2 - 1) * (a12 ^ 2 - 1))) *
          (v * (a1 * a12 + 1) - (vx + b1 / lam1) * (a1 + a12)) -
        (c1 * c12 / ((a2 - a1) * (a12 ^ 2 - 1))) * (b1 / lam1 - b2 / lam2) := rfl

/-- **Bianchi permutability of 2-Bäcklund fields (Figure 1, `\ref{gxBianchi}`)**:
under the permutability update `(a₁₂, b₁₂, a₂₁, b₂₁, c₂₁)` of `\eqref{ab12}`,
`(x_{[12]}, u_{[12]}, v_{[12]}) = (x_{[21]}, u_{[21]}, v_{[21]})` and `c₂₁² = |a₂₁² - 1|`. -/
theorem bianchi_gx_field_symmetry
    {lam1 lam2 x u ux v vx a1 b1 c1 a2 b2 c2 c12 : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (ha1 : a1 ^ 2 - 1 ≠ 0) (ha2 : a2 ^ 2 - 1 ≠ 0)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc12 : c12 ≠ 0)
    (ha12_diff : a2 - a1 ≠ 0)
    (hfac1 : lam2 * b2 * (a1 - 1) - lam1 * b1 * (a2 - 1) ≠ 0)
    (hfac2 : lam2 * b2 * (a1 + 1) - lam1 * b1 * (a2 + 1) ≠ 0)
    (hc1_sq : c1 ^ 2 = |a1 ^ 2 - 1|) (hc2_sq : c2 ^ 2 = |a2 ^ 2 - 1|)
    (hc12_sq : c12 ^ 2 = |bianchiA12 lam1 lam2 a1 b1 a2 b2 ^ 2 - 1|) :
    let a12 := bianchiA12 lam1 lam2 a1 b1 a2 b2
    let a21 := bianchiA12 lam2 lam1 a2 b2 a1 b1
    let c21 := bianchiC21 lam1 lam2 a1 b1 c1 a2 b2 c2 c12
    c21 ^ 2 = |a21 ^ 2 - 1| ∧
      gxTwoBtX x a1 a12 = gxTwoBtX x a2 a21 ∧
      gxTwoBtU lam1 u ux a1 b1 c1 a12 c12 = gxTwoBtU lam2 u ux a2 b2 c2 a21 c21 ∧
      gxTwoBtV lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 =
        gxTwoBtV lam2 lam1 v vx a2 b2 c2 a1 b1 a21 c21 := by
  dsimp only [bianchiA12] at hc12_sq
  dsimp only [bianchiA12, bianchiC21, gxTwoBtX, gxTwoBtU, gxTwoBtV]
  have ha1m : a1 - 1 ≠ 0 := by intro h; apply ha1; linear_combination (a1 + 1) * h
  have ha1p : a1 + 1 ≠ 0 := by intro h; apply ha1; linear_combination (a1 - 1) * h
  have ha2m : a2 - 1 ≠ 0 := by intro h; apply ha2; linear_combination (a2 + 1) * h
  have ha2p : a2 + 1 ≠ 0 := by intro h; apply ha2; linear_combination (a2 - 1) * h
  have hneg_a : a1 - a2 = -(a2 - a1) := by ring
  have hneg_f1 :
      lam1 * b1 * (a2 - 1) - lam2 * b2 * (a1 - 1) =
        -(lam2 * b2 * (a1 - 1) - lam1 * b1 * (a2 - 1)) := by ring
  have hneg_f2 :
      lam1 * b1 * (a2 + 1) - lam2 * b2 * (a1 + 1) =
        -(lam2 * b2 * (a1 + 1) - lam1 * b1 * (a2 + 1)) := by ring
  have ha12_sq :
      ((lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1))) ^ 2 -
        1 =
      (a1 ^ 2 - 1) * (lam2 * b2 * (a1 - 1) - lam1 * b1 * (a2 - 1)) *
        (lam2 * b2 * (a1 + 1) - lam1 * b1 * (a2 + 1)) / (lam1 * b1 * (a2 - a1)) ^ 2 := by
    field_simp; ring
  have ha21_sq :
      ((lam1 * b1 * (a2 ^ 2 - 1) + lam2 * b2 * (1 - a2 * a1)) / (lam2 * b2 * (a1 - a2))) ^ 2 -
        1 =
      ((a2 ^ 2 - 1) / (a1 ^ 2 - 1)) * (lam1 * b1 / (lam2 * b2)) ^ 2 *
        (((lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) /
          (lam1 * b1 * (a2 - a1))) ^ 2 - 1) := by
    rw [ha12_sq, hneg_a]
    field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc1_4 : c1 ^ 4 = (a1 ^ 2 - 1) ^ 2 := by
      calc c1 ^ 4 = (c1 ^ 2) ^ 2 := by ring
        _ = |a1 ^ 2 - 1| ^ 2 := by rw [hc1_sq]
        _ = (a1 ^ 2 - 1) ^ 2 := sq_abs _
    have hc2_4 : c2 ^ 4 = (a2 ^ 2 - 1) ^ 2 := by
      calc c2 ^ 4 = (c2 ^ 2) ^ 2 := by ring
        _ = |a2 ^ 2 - 1| ^ 2 := by rw [hc2_sq]
        _ = (a2 ^ 2 - 1) ^ 2 := sq_abs _
    rw [ha21_sq, abs_mul, abs_mul, abs_div, abs_sq, ← hc12_sq, ← hc1_sq, ← hc2_sq]
    field_simp
    rw [hc1_4, hc2_4]
    ring
  · congr 2
    have hratio :
        ((a1 + 1) * ((lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) /
          (lam1 * b1 * (a2 - a1)) + 1)) /
        ((a1 - 1) * ((lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) /
          (lam1 * b1 * (a2 - a1)) - 1)) =
        ((a2 + 1) * ((lam1 * b1 * (a2 ^ 2 - 1) + lam2 * b2 * (1 - a2 * a1)) /
          (lam2 * b2 * (a1 - a2)) + 1)) /
        ((a2 - 1) * ((lam1 * b1 * (a2 ^ 2 - 1) + lam2 * b2 * (1 - a2 * a1)) /
          (lam2 * b2 * (a1 - a2)) - 1)) := by
      have hnum1 :
          (lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1)) + 1 =
          (a1 - 1) * (lam2 * b2 * (a1 + 1) - lam1 * b1 * (a2 + 1)) / (lam1 * b1 * (a2 - a1)) := by
        field_simp; ring
      have hden1 :
          (lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1)) - 1 =
          (a1 + 1) * (lam2 * b2 * (a1 - 1) - lam1 * b1 * (a2 - 1)) / (lam1 * b1 * (a2 - a1)) := by
        field_simp; ring
      have hnum2 :
          (lam1 * b1 * (a2 ^ 2 - 1) + lam2 * b2 * (1 - a2 * a1)) / (lam2 * b2 * (a1 - a2)) + 1 =
          (a2 - 1) * (lam1 * b1 * (a2 + 1) - lam2 * b2 * (a1 + 1)) / (lam2 * b2 * (a1 - a2)) := by
        rw [hneg_a]; field_simp; ring
      have hden2 :
          (lam1 * b1 * (a2 ^ 2 - 1) + lam2 * b2 * (1 - a2 * a1)) / (lam2 * b2 * (a1 - a2)) - 1 =
          (a2 + 1) * (lam1 * b1 * (a2 - 1) - lam2 * b2 * (a1 - 1)) / (lam2 * b2 * (a1 - a2)) := by
        rw [hneg_a]; field_simp; ring
      rw [hnum1, hden1, hnum2, hden2, hneg_a, hneg_f1, hneg_f2]
      field_simp
    rw [hratio]
  · rw [hneg_a]
    field_simp; ring
  · rw [ha21_sq, ha12_sq, hneg_a]
    field_simp; ring

/-- **Proposition 3 (2-Bäcklund transformation of the GX system)**: iterating two Darboux/Bäcklund
steps `(λ₁, a₁, b₁)` and `(λ₂, a₁₂, b₁₂)` with `b₁₂ = bianchiB12 lam1 lam2 a1 b1 a2 b2 c1`
produces `(x_{[12]}, u_{[12]}, v_{[12]})` matching `gxTwoBtX`, `gxTwoBtU`, and `gxTwoBtV`. -/
theorem prop3_gx_two_backlund
    {lam1 lam2 x u ux v vx q a1 b1 c1 a2 b2 a12 b12 c12 : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hq : q ≠ 0)
    (ha1 : a1 ^ 2 - 1 ≠ 0) (ha12 : a12 ^ 2 - 1 ≠ 0) (ha12_diff : a2 - a1 ≠ 0)
    (hb1 : b1 ≠ 0) (hc1 : c1 ≠ 0) (hc12 : c12 ≠ 0)
    (hb12 : b12 = bianchiB12 lam1 lam2 a1 b1 a2 b2 c1) :
    let u1 := gxBtU u ux a1 c1
    let u1y_q := (1 / c1) * (ux * a1 - u + (a1 ^ 2 - 1) / (lam1 * b1))
    let v1 := agxDtV v (vx / q) q lam1 a1 b1 c1
    let v1y_q := (c1 / (a1 ^ 2 - 1)) * (vx * a1 - v + (b1 / lam1) * a1)
    gxBtX (gxBtX x a1) a12 = gxTwoBtX x a1 a12 ∧
      agxDtU u1 (u1y_q / q) q a12 c12 = gxTwoBtU lam1 u ux a1 b1 c1 a12 c12 ∧
      agxDtV v1 (v1y_q / q) q lam2 a12 b12 c12 =
        gxTwoBtV lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 := by
  have ha1p : a1 + 1 ≠ 0 := by intro h; apply ha1; linear_combination (a1 - 1) * h
  have ha1m : a1 - 1 ≠ 0 := by intro h; apply ha1; linear_combination (a1 + 1) * h
  have ha12p : a12 + 1 ≠ 0 := by intro h; apply ha12; linear_combination (a12 - 1) * h
  have ha12m : a12 - 1 ≠ 0 := by intro h; apply ha12; linear_combination (a12 + 1) * h
  dsimp only [gxBtX, gxTwoBtX, gxBtU, agxDtU, agxDtV, gxTwoBtU, gxTwoBtV]
  rw [hb12]
  dsimp only [bianchiB12]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_mul_comm, abs_mul,
      Real.log_mul (abs_ne_zero.mpr (div_ne_zero ha1p ha1m))
        (abs_ne_zero.mpr (div_ne_zero ha12p ha12m))]
    ring
  · field_simp [hlam1, hq, hb1, hc1, hc12]; ring
  · field_simp [hlam1, hlam2, hq, ha1, ha12, ha12_diff, hc1, hc12]; ring

end BianchiAndTwoBT

end Papers.arxiv_2301_02495
