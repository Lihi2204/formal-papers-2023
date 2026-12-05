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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Geng–Xue System, Lax Pair, Reciprocal Transformation, and Boussinesq Reduction

This module formalizes Sections 1 and 2 (first half) of Wu and Li (`arXiv:2301.02495v1`):

1. **The Geng–Xue (GX) system** (`IsGXJet`, `IsGXSolution`): the coupled Camassa–Holm-type PDE
   system `m_t + 3 u_x v m + u v m_x = 0`, `n_t + 3 v_x u n + u v n_x = 0` with `m = u - u_{xx}`
   and `n = v - v_{xx}`.
2. **GX Lax representation and zero-curvature equivalence** (`gxLaxU`, `gxLaxV`,
   `gxZeroCurvature_iff`): equivalence between `U_t - V_x + [U, V] = 0` (for all `λ ≠ 0`) and
   the Geng–Xue system.
3. **Conservation law and reciprocal transformation** (`gx_conservation_law`, `agxLaxF`,
   `agxLaxG`, `IsAGXJet`, `agxZeroCurvature_iff`, `gx_to_agx_solution`): the conservation law
   `q_t = (-u v q)_x` for `q^3 = m n`, the reciprocal coordinate transformation
   `dy = q dx - u v q dt`, `dτ = dt` proved via `HasDerivAt`/`HasFDerivAt`, the matrix gauge
   relations `U = q • F` and `V = G - (u v q) • F`, and the associated Geng–Xue (aGX) system.
4. **Scalar Boussinesq spectral reduction** (`boussinesqR`, `boussinesqS`,
   `boussinesq_gauge_reduction`): elimination of `ψ₁, ψ₂` from `ψ_y = F ψ` and gauge
   transformation `ψ₃ = g φ` (`g_y / g = p_y / (3 p) - 2 q_y / (3 q)`, realizing `p^{1/3} q^{-2/3}`)
   to the third-order Boussinesq spectral operator
   `(∂_y - r)(∂_y - s)(∂_y + r + s) φ = λ^2 φ`.

## Main declarations

* `IsGXJet`, `IsGXSolution`: pointwise jet and analytic `HasDerivAt` formulations of the GX system.
* `gxLaxU`, `gxLaxV`, `gxZeroCurvature_iff`: `3 × 3` Lax matrices and zero-curvature equivalence.
* `gx_conservation_law`, `IsReciprocalCoords`, `reciprocal_chain_rule_x`,
  `reciprocal_chain_rule_t`: conservation law and analytic reciprocal coordinate change.
* `agxLaxF`, `agxLaxG`, `IsAGXJet`, `agxZeroCurvature_iff`, `gx_to_agx_solution`: associated
  Geng–Xue Lax pair and system.
* `boussinesqR`, `boussinesqS`, `boussinesq_gauge_reduction`: third-order Boussinesq factorization.

## Source correspondence

* Section 1, Eq. `\eqref{2novikov}`: `IsGXJet`, `IsGXSolution`.
* Section 2, Eq. `\eqref{gxlax}`: `gxLaxU`, `gxLaxV`, `gxZeroCurvature_iff`.
* Section 2, Eq. `\eqref{gxre}`: `gx_conservation_law`, `IsReciprocalCoords`,
  `reciprocal_chain_rule_x`, `reciprocal_chain_rule_t`.
* Section 2, Eqs. `\eqref{agxlax}`–`\eqref{agxsystem}`: `agxLaxF`, `agxLaxG`, `IsAGXJet`,
  `agxZeroCurvature_iff`, `gx_to_agx_solution`.
* Section 2, Eqs. `\eqref{Boussinesq}`–`\eqref{gxpo}`: `boussinesqR`, `boussinesqS`,
  `boussinesq_gauge_reduction`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Pointwise and analytic partial-derivative predicates -/

section CalculusHelpers

/-- Pointwise first-order partial derivatives `(fx, ft)` of a scalar field `f : ℝ → ℝ → ℝ` at
`(x, t)` via `HasDerivAt`. -/
def HasPartials1 (f fx ft : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ f s t) (fx x t) x ∧ HasDerivAt (fun s ↦ f x s) (ft x t) t

/-- Pointwise partial derivatives up to second order in `x` and first order in `t` of
`f : ℝ → ℝ → ℝ` at `(x, t)` via `HasDerivAt`. -/
def HasPartials2x1t (f fx fxx ft : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ f s t) (fx x t) x ∧
    HasDerivAt (fun s ↦ fx s t) (fxx x t) x ∧
    HasDerivAt (fun s ↦ f x s) (ft x t) t

/-- Pointwise partial derivatives up to third order in `x` and first order in `t` of
`f : ℝ → ℝ → ℝ` at `(x, t)` via `HasDerivAt`. -/
def HasPartials3x1t (f fx fxx fxxx ft : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ f s t) (fx x t) x ∧
    HasDerivAt (fun s ↦ fx s t) (fxx x t) x ∧
    HasDerivAt (fun s ↦ fxx s t) (fxxx x t) x ∧
    HasDerivAt (fun s ↦ f x s) (ft x t) t

end CalculusHelpers

/-! ### 2. The Geng–Xue system and its Lax pair -/

noncomputable section GengXueSystem

/-- Pointwise algebraic relations of the Geng–Xue (GX) system (`\eqref{2novikov}`):
`m = u - u_{xx}`, `n = v - v_{xx}`, `m_t + 3 u_x v m + u v m_x = 0`, and
`n_t + 3 v_x u n + u v n_x = 0`. -/
def IsGXJet (u ux uxx v vx vxx m mx mt n nx nt : ℝ) : Prop :=
  m = u - uxx ∧
    n = v - vxx ∧
    mt + 3 * ux * v * m + u * v * mx = 0 ∧
    nt + 3 * vx * u * n + u * v * nx = 0

/-- Analytic solution of the Geng–Xue system on a domain `Ω : Set (ℝ × ℝ)` with certified
`HasDerivAt` partial derivatives. -/
def IsGXSolution (Ω : Set (ℝ × ℝ))
    (u ux uxx ut v vx vxx vt m mx mt n nx nt : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    HasPartials2x1t u ux uxx ut x t ∧
      HasPartials2x1t v vx vxx vt x t ∧
      HasPartials1 m mx mt x t ∧
      HasPartials1 n nx nt x t ∧
      IsGXJet (u x t) (ux x t) (uxx x t) (v x t) (vx x t) (vxx x t)
        (m x t) (mx x t) (mt x t) (n x t) (nx x t) (nt x t)

/-- Spatial Lax matrix `U(λ)` of the Geng–Xue system (`\eqref{gxlax}`). -/
def gxLaxU (lam m n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => lam * m
    | 0, 2 => 1
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => lam * n
    | 2, 0 => 1
    | 2, 1 => 0
    | 2, 2 => 0
    | _, _ => 0

/-- Entrywise evaluation of `gxLaxU`. -/
@[simp]
theorem gxLaxU_apply (lam m n : ℝ) (i j : Fin 3) :
    gxLaxU lam m n i j =
      match i.1, j.1 with
      | 0, 0 => 0
      | 0, 1 => lam * m
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => 0
      | 1, 2 => lam * n
      | 2, 0 => 1
      | 2, 1 => 0
      | 2, 2 => 0
      | _, _ => 0 := rfl

/-- Temporal Lax matrix `V(λ)` of the Geng–Xue system (`\eqref{gxlax}`). -/
def gxLaxV (lam u ux v vx m n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(ux * v)
    | 0, 1 => ux / lam - lam * u * v * m
    | 0, 2 => ux * vx
    | 1, 0 => v / lam
    | 1, 1 => -(1 / lam ^ 2) + ux * v - u * vx
    | 1, 2 => -(lam * u * v * n) - vx / lam
    | 2, 0 => -(u * v)
    | 2, 1 => u / lam
    | 2, 2 => u * vx
    | _, _ => 0

/-- Entrywise evaluation of `gxLaxV`. -/
@[simp]
theorem gxLaxV_apply (lam u ux v vx m n : ℝ) (i j : Fin 3) :
    gxLaxV lam u ux v vx m n i j =
      match i.1, j.1 with
      | 0, 0 => -(ux * v)
      | 0, 1 => ux / lam - lam * u * v * m
      | 0, 2 => ux * vx
      | 1, 0 => v / lam
      | 1, 1 => -(1 / lam ^ 2) + ux * v - u * vx
      | 1, 2 => -(lam * u * v * n) - vx / lam
      | 2, 0 => -(u * v)
      | 2, 1 => u / lam
      | 2, 2 => u * vx
      | _, _ => 0 := rfl

/-- Time derivative `U_t` of the spatial GX Lax matrix. -/
def gxLaxUt (lam mt nt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => lam * mt
    | 1, 2 => lam * nt
    | _, _ => 0

/-- Spatial derivative `V_x` of the temporal GX Lax matrix. -/
def gxLaxVx (lam u ux uxx v vx vxx m mx n nx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(uxx * v + ux * vx)
    | 0, 1 => uxx / lam - lam * (ux * v * m + u * vx * m + u * v * mx)
    | 0, 2 => uxx * vx + ux * vxx
    | 1, 0 => vx / lam
    | 1, 1 => uxx * v - u * vxx
    | 1, 2 => -(lam * (ux * v * n + u * vx * n + u * v * nx)) - vxx / lam
    | 2, 0 => -(ux * v + u * vx)
    | 2, 1 => ux / lam
    | 2, 2 => ux * vx + u * vxx
    | _, _ => 0

/-- **Zero-curvature characterization of the Geng–Xue system**: the zero-curvature equation
`U_t - V_x + U V - V U = 0` holds for all `λ ≠ 0` if and only if `(u, v, m, n)` satisfies the
Geng–Xue system (`\eqref{2novikov}`). -/
theorem gxZeroCurvature_iff {u ux uxx v vx vxx m mx mt n nx nt : ℝ} :
    (∀ lam : ℝ, lam ≠ 0 →
      gxLaxUt lam mt nt - gxLaxVx lam u ux uxx v vx vxx m mx n nx +
        (gxLaxU lam m n * gxLaxV lam u ux v vx m n -
          gxLaxV lam u ux v vx m n * gxLaxU lam m n) = 0) ↔
      IsGXJet u ux uxx v vx vxx m mx mt n nx nt := by
  constructor
  · intro hzc
    have h1 := hzc 1 one_ne_zero
    have h2 := hzc 2 (by norm_num)
    have h1_01 : (gxLaxUt 1 mt nt - gxLaxVx 1 u ux uxx v vx vxx m mx n nx +
        (gxLaxU 1 m n * gxLaxV 1 u ux v vx m n -
          gxLaxV 1 u ux v vx m n * gxLaxU 1 m n)) 0 1 = 0 := by rw [h1]; rfl
    have h2_01 : (gxLaxUt 2 mt nt - gxLaxVx 2 u ux uxx v vx vxx m mx n nx +
        (gxLaxU 2 m n * gxLaxV 2 u ux v vx m n -
          gxLaxV 2 u ux v vx m n * gxLaxU 2 m n)) 0 1 = 0 := by rw [h2]; rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      gxLaxUt, gxLaxVx, gxLaxU, gxLaxV, of_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h1_01 h2_01
    have hm : m = u - uxx := by linear_combination (2 / 3) * h2_01 - (4 / 3) * h1_01
    have hgx1 : mt + 3 * ux * v * m + u * v * mx = 0 := by
      linear_combination (2 / 3) * h2_01 - (1 / 3) * h1_01
    have h1_12 : (gxLaxUt 1 mt nt - gxLaxVx 1 u ux uxx v vx vxx m mx n nx +
        (gxLaxU 1 m n * gxLaxV 1 u ux v vx m n -
          gxLaxV 1 u ux v vx m n * gxLaxU 1 m n)) 1 2 = 0 := by rw [h1]; rfl
    have h2_12 : (gxLaxUt 2 mt nt - gxLaxVx 2 u ux uxx v vx vxx m mx n nx +
        (gxLaxU 2 m n * gxLaxV 2 u ux v vx m n -
          gxLaxV 2 u ux v vx m n * gxLaxU 2 m n)) 1 2 = 0 := by rw [h2]; rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      gxLaxUt, gxLaxVx, gxLaxU, gxLaxV, of_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h1_12 h2_12
    have hn : n = v - vxx := by linear_combination -(2 / 3) * h2_12 + (4 / 3) * h1_12
    have hgx2 : nt + 3 * vx * u * n + u * v * nx = 0 := by
      linear_combination (2 / 3) * h2_12 - (1 / 3) * h1_12
    exact ⟨hm, hn, hgx1, hgx2⟩
  · rintro ⟨hm, hn, hgx1, hgx2⟩ lam hlam
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
        gxLaxUt, gxLaxVx, gxLaxU, gxLaxV, of_apply, Matrix.zero_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two] <;>
      field_simp [hlam]
    · rw [hm]; ring
    · linear_combination lam ^ 2 * hgx1 - hm
    · rw [hm, hn]; ring
    · ring
    · rw [hm, hn]; ring
    · linear_combination lam ^ 2 * hgx2 + hn
    · ring
    · ring
    · rw [hn]; ring

/-- **Conservation law of the Geng–Xue system**: if `(u, v, m, n)` satisfies `IsGXJet` and
`q^3 = m n` with `q ≠ 0`, `(q^3)_t = 3 q^2 q_t`, and `(q^3)_x = 3 q^2 q_x`, then
`q_t + (u v q)_x = 0` (`q_t = (-u v q)_x`). -/
theorem gx_conservation_law {u ux uxx v vx vxx m mx mt n nx nt q qx qt : ℝ}
    (hgx : IsGXJet u ux uxx v vx vxx m mx mt n nx nt)
    (hq3 : q ^ 3 = m * n) (hq : q ≠ 0)
    (hqt : 3 * q ^ 2 * qt = mt * n + m * nt)
    (hqx : 3 * q ^ 2 * qx = mx * n + m * nx) :
    qt + (ux * v * q + u * vx * q + u * v * qx) = 0 := by
  obtain ⟨_, _, hgx1, hgx2⟩ := hgx
  have hq2 : 3 * q ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)
  have hmain : 3 * q ^ 2 * (qt + (ux * v * q + u * vx * q + u * v * qx)) = 0 := by
    calc
      3 * q ^ 2 * (qt + (ux * v * q + u * vx * q + u * v * qx))
          = (3 * q ^ 2 * qt) + (ux * v + u * vx) * (3 * q ^ 3) + u * v * (3 * q ^ 2 * qx) := by
        ring
      _ = (mt * n + m * nt) + (ux * v + u * vx) * (3 * (m * n)) + u * v * (mx * n + m * nx) := by
        rw [hqt, hq3, hqx]
      _ = n * (mt + 3 * ux * v * m + u * v * mx) + m * (nt + 3 * vx * u * n + u * v * nx) := by
        ring
      _ = 0 := by rw [hgx1, hgx2]; ring
  exact (mul_eq_zero.mp hmain).resolve_left hq2

end GengXueSystem

/-! ### 3. Reciprocal transformation and associated Geng–Xue (aGX) system -/

noncomputable section ReciprocalAndAGX

/-- Reciprocal coordinate map `(x, t) ↦ (Y(x, t), t)` satisfying `dy = q dx - u v q dt`,
`dτ = dt` (`\eqref{gxre}`) on a domain `Ω`. -/
def IsReciprocalCoords (Ω : Set (ℝ × ℝ)) (Y u v q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    HasDerivAt (fun s ↦ Y s t) (q x t) x ∧
      HasDerivAt (fun s ↦ Y x s) (-(u x t * v x t * q x t)) t

/-- **Spatial chain rule for the reciprocal transformation**: `∂_x (Φ(Y(x, t), t)) = q Φ_y`. -/
theorem reciprocal_chain_rule_x {Ω : Set (ℝ × ℝ)} {Y u v q Φ Φy : ℝ → ℝ → ℝ}
    (hY : IsReciprocalCoords Ω Y u v q) {x t : ℝ} (hxt : (x, t) ∈ Ω)
    (hΦy : HasDerivAt (fun y ↦ Φ y t) (Φy (Y x t) t) (Y x t)) :
    HasDerivAt (fun s ↦ Φ (Y s t) t) (q x t * Φy (Y x t) t) x := by
  obtain ⟨hYx, _⟩ := hY x t hxt
  have hcomp : HasDerivAt ((fun y ↦ Φ y t) ∘ (fun s ↦ Y s t)) (Φy (Y x t) t * q x t) x :=
    hΦy.comp x hYx
  have hcomp' : HasDerivAt (fun s ↦ Φ (Y s t) t) (Φy (Y x t) t * q x t) x := hcomp
  convert hcomp' using 1
  ring

/-- **Temporal chain rule for the reciprocal transformation**:
`∂_t (Φ(Y(x, t), t)) = Φ_τ - u v q Φ_y`. -/
theorem reciprocal_chain_rule_t {Ω : Set (ℝ × ℝ)} {Y u v q Φ : ℝ → ℝ → ℝ}
    {dΦ : (ℝ × ℝ) →L[ℝ] ℝ}
    (hY : IsReciprocalCoords Ω Y u v q) {x t : ℝ} (hxt : (x, t) ∈ Ω)
    (hΦ : HasFDerivAt (Function.uncurry Φ) dΦ (Y x t, t)) :
    HasDerivAt (fun s ↦ Φ (Y x s) s)
      (dΦ (0, 1) - u x t * v x t * q x t * dΦ (1, 0)) t := by
  obtain ⟨_, hYt⟩ := hY x t hxt
  have hpair : HasDerivAt (fun s ↦ (Y x s, s)) (-(u x t * v x t * q x t), 1) t :=
    hYt.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ Φ (Y x s) s) (dΦ (-(u x t * v x t * q x t), 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (Y x s, s)) t hΦ hpair
  have hlin : (-(u x t * v x t * q x t), (1 : ℝ)) =
      (0, 1) - (u x t * v x t * q x t) • (1, 0) := by ext <;> simp
  rw [hlin, map_sub, map_smul, smul_eq_mul] at hcomp
  exact hcomp

/-- Spatial Lax matrix `F(λ)` of the associated Geng–Xue (aGX) system (`\eqref{agxlax}`). -/
def agxLaxF (lam p q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => lam * p
    | 0, 2 => 1 / q
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => lam * (q / p)
    | 2, 0 => 1 / q
    | 2, 1 => 0
    | 2, 2 => 0
    | _, _ => 0

/-- Entrywise evaluation of `agxLaxF`. -/
@[simp]
theorem agxLaxF_apply (lam p q : ℝ) (i j : Fin 3) :
    agxLaxF lam p q i j =
      match i.1, j.1 with
      | 0, 0 => 0
      | 0, 1 => lam * p
      | 0, 2 => 1 / q
      | 1, 0 => 0
      | 1, 1 => 0
      | 1, 2 => lam * (q / p)
      | 2, 0 => 1 / q
      | 2, 1 => 0
      | 2, 2 => 0
      | _, _ => 0 := rfl

/-- Temporal Lax matrix `G(λ)` of the associated Geng–Xue (aGX) system (`\eqref{agxlax}`). -/
def agxLaxG (lam u uy v vy q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(uy * v * q)
    | 0, 1 => uy * q / lam
    | 0, 2 => u * v + uy * vy * q ^ 2
    | 1, 0 => v / lam
    | 1, 1 => uy * v * q - u * vy * q - 1 / lam ^ 2
    | 1, 2 => -(vy * q / lam)
    | 2, 0 => 0
    | 2, 1 => u / lam
    | 2, 2 => u * vy * q
    | _, _ => 0

/-- Entrywise evaluation of `agxLaxG`. -/
@[simp]
theorem agxLaxG_apply (lam u uy v vy q : ℝ) (i j : Fin 3) :
    agxLaxG lam u uy v vy q i j =
      match i.1, j.1 with
      | 0, 0 => -(uy * v * q)
      | 0, 1 => uy * q / lam
      | 0, 2 => u * v + uy * vy * q ^ 2
      | 1, 0 => v / lam
      | 1, 1 => uy * v * q - u * vy * q - 1 / lam ^ 2
      | 1, 2 => -(vy * q / lam)
      | 2, 0 => 0
      | 2, 1 => u / lam
      | 2, 2 => u * vy * q
      | _, _ => 0 := rfl

/-- **Exact algebraic gauge bridge between GX and aGX Lax matrices**: under `m = p q`,
`n = q^2 / p`, `u_x = q u_y`, `v_x = q v_y`, and `q ≠ 0`, `p ≠ 0`, we have `U = q • F` and
`V = G - (u v q) • F`. -/
theorem gxLax_eq_agxLax {lam u uy v vy p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    gxLaxU lam (p * q) (q ^ 2 / p) = q • agxLaxF lam p q ∧
      gxLaxV lam u (q * uy) v (q * vy) (p * q) (q ^ 2 / p) =
        agxLaxG lam u uy v vy q - (u * v * q) • agxLaxF lam p q := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gxLaxU, agxLaxF, Matrix.smul_apply, of_apply, smul_eq_mul] <;>
      field_simp [hp, hq] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gxLaxV, agxLaxG, agxLaxF, Matrix.sub_apply, Matrix.smul_apply, of_apply,
        smul_eq_mul] <;>
      field_simp [hp, hq] <;> ring

/-- Pointwise algebraic relations of the associated Geng–Xue (aGX) system (`\eqref{agxsystem}`):
`p_τ = p q (u v_y - 2 u_y v)`, `q_τ = -q^2 (u v)_y`,
`u_{yy} q^2 + u_y q q_y + p q - u = 0`, and `v_{yy} q^2 + q q_y v_y + p⁻¹ q^2 - v = 0`. -/
def IsAGXJet (p pτ q qy qτ u uy uyy v vy vyy : ℝ) : Prop :=
  pτ = p * q * (u * vy - 2 * uy * v) ∧
    qτ = -(q ^ 2 * (uy * v + u * vy)) ∧
    uyy * q ^ 2 + uy * q * qy + p * q - u = 0 ∧
    vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v = 0

/-- Derivative `F_τ` of the spatial aGX Lax matrix with respect to `τ`. -/
def agxLaxFτ (lam p pτ q qτ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => lam * pτ
    | 0, 2 => -(qτ / q ^ 2)
    | 1, 2 => lam * ((qτ * p - q * pτ) / p ^ 2)
    | 2, 0 => -(qτ / q ^ 2)
    | _, _ => 0

/-- Derivative `G_y` of the temporal aGX Lax matrix with respect to `y`. -/
def agxLaxGy (lam u uy uyy v vy vyy q qy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(uyy * v * q + uy * vy * q + uy * v * qy)
    | 0, 1 => (uyy * q + uy * qy) / lam
    | 0, 2 => uy * v + u * vy + uyy * vy * q ^ 2 + uy * vyy * q ^ 2 + 2 * uy * vy * q * qy
    | 1, 0 => vy / lam
    | 1, 1 => uyy * v * q + uy * v * qy - u * vyy * q - u * vy * qy
    | 1, 2 => -((vyy * q + vy * qy) / lam)
    | 2, 0 => 0
    | 2, 1 => uy / lam
    | 2, 2 => uy * vy * q + u * vyy * q + u * vy * qy
    | _, _ => 0

private theorem agx_elim_01 {p pτ q qy qτ u uy uyy v vy vyy : ℝ} (hq : q ≠ 0)
    (h1 : agxLaxFτ 1 p pτ q qτ - agxLaxGy 1 u uy uyy v vy vyy q qy +
      (agxLaxF 1 p q * agxLaxG 1 u uy v vy q -
        agxLaxG 1 u uy v vy q * agxLaxF 1 p q) = 0)
    (h2 : agxLaxFτ 2 p pτ q qτ - agxLaxGy 2 u uy uyy v vy vyy q qy +
      (agxLaxF 2 p q * agxLaxG 2 u uy v vy q -
        agxLaxG 2 u uy v vy q * agxLaxF 2 p q) = 0) :
    pτ = p * q * (u * vy - 2 * uy * v) ∧ uyy * q ^ 2 + uy * q * qy + p * q - u = 0 := by
  have h1_01 : (agxLaxFτ 1 p pτ q qτ - agxLaxGy 1 u uy uyy v vy vyy q qy +
      (agxLaxF 1 p q * agxLaxG 1 u uy v vy q -
        agxLaxG 1 u uy v vy q * agxLaxF 1 p q)) 0 1 = 0 := by rw [h1]; rfl
  have h2_01 : (agxLaxFτ 2 p pτ q qτ - agxLaxGy 2 u uy uyy v vy vyy q qy +
      (agxLaxF 2 p q * agxLaxG 2 u uy v vy q -
        agxLaxG 2 u uy v vy q * agxLaxF 2 p q)) 0 1 = 0 := by rw [h2]; rfl
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    agxLaxFτ, agxLaxGy, agxLaxF, agxLaxG, of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, div_one, one_pow] at h1_01 h2_01
  have h1' : q * (pτ - p * q * (u * vy - 2 * uy * v)) -
      (uyy * q ^ 2 + uy * q * qy + p * q - u) = 0 := by
    field_simp [hq] at h1_01 ⊢; linear_combination h1_01
  have h2' : 4 * q * (pτ - p * q * (u * vy - 2 * uy * v)) -
      (uyy * q ^ 2 + uy * q * qy + p * q - u) = 0 := by
    field_simp [hq] at h2_01 ⊢; linear_combination h2_01
  have hpτ_q : q * (pτ - p * q * (u * vy - 2 * uy * v)) = 0 := by
    linear_combination (1 / 3) * h2' - (1 / 3) * h1'
  have hpτ : pτ = p * q * (u * vy - 2 * uy * v) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hpτ_q).resolve_left hq)
  have hu : uyy * q ^ 2 + uy * q * qy + p * q - u = 0 := by
    linear_combination (1 / 3) * h2' - (4 / 3) * h1'
  exact ⟨hpτ, hu⟩

private theorem agx_elim_12 {p pτ q qy qτ u uy uyy v vy vyy : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h1 : agxLaxFτ 1 p pτ q qτ - agxLaxGy 1 u uy uyy v vy vyy q qy +
      (agxLaxF 1 p q * agxLaxG 1 u uy v vy q -
        agxLaxG 1 u uy v vy q * agxLaxF 1 p q) = 0)
    (h2 : agxLaxFτ 2 p pτ q qτ - agxLaxGy 2 u uy uyy v vy vyy q qy +
      (agxLaxF 2 p q * agxLaxG 2 u uy v vy q -
        agxLaxG 2 u uy v vy q * agxLaxF 2 p q) = 0) :
    vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v = 0 := by
  have h1_12 : (agxLaxFτ 1 p pτ q qτ - agxLaxGy 1 u uy uyy v vy vyy q qy +
      (agxLaxF 1 p q * agxLaxG 1 u uy v vy q -
        agxLaxG 1 u uy v vy q * agxLaxF 1 p q)) 1 2 = 0 := by rw [h1]; rfl
  have h2_12 : (agxLaxFτ 2 p pτ q qτ - agxLaxGy 2 u uy uyy v vy vyy q qy +
      (agxLaxF 2 p q * agxLaxG 2 u uy v vy q -
        agxLaxG 2 u uy v vy q * agxLaxF 2 p q)) 1 2 = 0 := by rw [h2]; rfl
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    agxLaxFτ, agxLaxGy, agxLaxF, agxLaxG, of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, div_one, one_pow] at h1_12 h2_12
  have h1' : q * (qτ * p - q * pτ + p * q ^ 2 * (2 * u * vy - uy * v)) +
      p ^ 2 * (vyy * q ^ 2 + q * qy * vy - v) + p * q ^ 2 = 0 := by
    field_simp [hp, hq] at h1_12 ⊢; linear_combination h1_12
  have h2' : 4 * q * (qτ * p - q * pτ + p * q ^ 2 * (2 * u * vy - uy * v)) +
      p ^ 2 * (vyy * q ^ 2 + q * qy * vy - v) + p * q ^ 2 = 0 := by
    field_simp [hp, hq] at h2_12 ⊢; linear_combination h2_12
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  have hv_pq : p ^ 2 * (vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v) = 0 := by
    linear_combination (4 / 3) * h1' - (1 / 3) * h2' + p * q ^ 2 * hpp
  exact (mul_eq_zero.mp hv_pq).resolve_left (pow_ne_zero 2 hp)

private theorem agx_elim_02 {p pτ q qy qτ u uy uyy v vy vyy : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : uyy * q ^ 2 + uy * q * qy + p * q - u = 0)
    (hv : vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v = 0)
    (h1 : agxLaxFτ 1 p pτ q qτ - agxLaxGy 1 u uy uyy v vy vyy q qy +
      (agxLaxF 1 p q * agxLaxG 1 u uy v vy q -
        agxLaxG 1 u uy v vy q * agxLaxF 1 p q) = 0) :
    qτ = -(q ^ 2 * (uy * v + u * vy)) := by
  have h1_02 : (agxLaxFτ 1 p pτ q qτ - agxLaxGy 1 u uy uyy v vy vyy q qy +
      (agxLaxF 1 p q * agxLaxG 1 u uy v vy q -
        agxLaxG 1 u uy v vy q * agxLaxF 1 p q)) 0 2 = 0 := by rw [h1]; rfl
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    agxLaxFτ, agxLaxGy, agxLaxF, agxLaxG, of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, div_one, one_pow] at h1_02
  have h1' : -(p * qτ) - p * q ^ 4 * vy * uyy - p * q ^ 4 * uy * vyy -
      2 * p * q ^ 3 * uy * vy * qy - p ^ 2 * q ^ 3 * vy - q ^ 4 * uy = 0 := by
    field_simp [hp, hq] at h1_02 ⊢; linear_combination h1_02
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  have hqτ_p : p * (qτ + q ^ 2 * (uy * v + u * vy)) = 0 := by
    linear_combination -h1' - p * q ^ 2 * vy * hu - p * q ^ 2 * uy * hv + q ^ 4 * uy * hpp
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hqτ_p).resolve_left hp)

private theorem agxZeroCurvature_of_jet {lam p pτ q qy qτ u uy uyy v vy vyy : ℝ}
    (hlam : lam ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hjet : IsAGXJet p pτ q qy qτ u uy uyy v vy vyy) :
    agxLaxFτ lam p pτ q qτ - agxLaxGy lam u uy uyy v vy vyy q qy +
      (agxLaxF lam p q * agxLaxG lam u uy v vy q -
        agxLaxG lam u uy v vy q * agxLaxF lam p q) = 0 := by
  rcases hjet with ⟨hpτ, hqτ, hu, hv⟩
  have hu'' : uyy = (u - p * q - uy * q * qy) / q ^ 2 := by
    field_simp [hq] at hu ⊢; linear_combination hu
  have hv'' : vyy = (v - p⁻¹ * q ^ 2 - q * qy * vy) / q ^ 2 := by
    field_simp [hp, hq] at hv ⊢; linear_combination hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      agxLaxFτ, agxLaxGy, agxLaxF, agxLaxG, of_apply, Matrix.zero_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, hpτ, hqτ, hu'', hv''] <;>
    field_simp [hlam, hp, hq] <;>
    ring

/-- **Zero-curvature characterization of the aGX system**: for `p ≠ 0` and `q ≠ 0`, the
zero-curvature equation `F_τ - G_y + [F, G] = 0` holds for all `λ ≠ 0` if and only if
`IsAGXJet` holds (`\eqref{agxsystem}`). -/
theorem agxZeroCurvature_iff {p pτ q qy qτ u uy uyy v vy vyy : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ lam : ℝ, lam ≠ 0 →
      agxLaxFτ lam p pτ q qτ - agxLaxGy lam u uy uyy v vy vyy q qy +
        (agxLaxF lam p q * agxLaxG lam u uy v vy q -
          agxLaxG lam u uy v vy q * agxLaxF lam p q) = 0) ↔
      IsAGXJet p pτ q qy qτ u uy uyy v vy vyy := by
  constructor
  · intro hzc
    have h1 := hzc 1 one_ne_zero
    have h2 := hzc 2 (by norm_num)
    obtain ⟨hpτ, hu⟩ := agx_elim_01 hq h1 h2
    have hv := agx_elim_12 hp hq h1 h2
    have hqτ := agx_elim_02 hp hq hu hv h1
    exact ⟨hpτ, hqτ, hu, hv⟩
  · intro hjet lam hlam
    exact agxZeroCurvature_of_jet hlam hp hq hjet

/-- **Forward bridge from GX to aGX**: under the reciprocal relations `m = p q`, `n = p⁻¹ q^2`,
`u_x = q u_y`, `u_{xx} = q (q_y u_y + q u_{yy})`, `v_x = q v_y`,
`v_{xx} = q (q_y v_y + q v_{yy})`, `m_t = p_τ q + p q_τ - u v m_x`,
`q_t + (u v q)_x = 0`, and `q_τ = q_t + u v q_x`, every GX solution yields an aGX solution. -/
theorem gx_to_agx_solution {p pτ q qx qt qy qτ u ux uxx uy uyy v vx vxx vy vyy m mx mt n nx nt : ℝ}
    (hq : q ≠ 0)
    (hgx : IsGXJet u ux uxx v vx vxx m mx mt n nx nt)
    (hm : m = p * q) (hn : n = p⁻¹ * q ^ 2)
    (hux : ux = q * uy) (huxx : uxx = q * (qy * uy + q * uyy))
    (hvx : vx = q * vy) (hvxx : vxx = q * (qy * vy + q * vyy))
    (hqx : qx = q * qy)
    (hmt : mt = pτ * q + p * qτ - u * v * mx)
    (hqt_cons : qt + (ux * v * q + u * vx * q + u * v * qx) = 0)
    (hqτ : qτ = qt + u * v * qx) :
    IsAGXJet p pτ q qy qτ u uy uyy v vy vyy := by
  obtain ⟨hm_eq, hn_eq, hgx1, _⟩ := hgx
  have hu_agx : uyy * q ^ 2 + uy * q * qy + p * q - u = 0 := by
    linear_combination hm_eq - hm - huxx
  have hv_agx : vyy * q ^ 2 + q * qy * vy + p⁻¹ * q ^ 2 - v = 0 := by
    linear_combination hn_eq - hn - hvxx
  have hqτ_agx : qτ = -(q ^ 2 * (uy * v + u * vy)) := by
    rw [hqx] at hqt_cons hqτ
    linear_combination hqτ + hqt_cons - v * q * hux - u * q * hvx
  have hpτ_agx : pτ = p * q * (u * vy - 2 * uy * v) := by
    have hq_pτ : q * (pτ - p * q * (u * vy - 2 * uy * v)) = 0 := by
      calc
        q * (pτ - p * q * (u * vy - 2 * uy * v))
            = (pτ * q + p * qτ - u * v * mx) + 3 * (q * uy) * v * (p * q) +
                u * v * mx - p * (qτ + q ^ 2 * (uy * v + u * vy)) := by ring
        _ = mt + 3 * ux * v * m + u * v * mx - p * (qτ + q ^ 2 * (uy * v + u * vy)) := by
          rw [hmt, hux, hm]
        _ = 0 := by rw [hgx1, hqτ_agx]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hq_pτ).resolve_left hq)
  exact ⟨hpτ_agx, hqτ_agx, hu_agx, hv_agx⟩

end ReciprocalAndAGX

/-! ### 4. Scalar Boussinesq spectral reduction -/

noncomputable section BoussinesqReduction

/-- Boussinesq operator factor `r = 2 p_y / (3 p) - q_y / (3 q)` (`\eqref{gxpo}`). -/
def boussinesqR (p py q qy : ℝ) : ℝ :=
  2 * py / (3 * p) - qy / (3 * q)

/-- Boussinesq operator factor `s = -p_y / (3 p) - q_y / (3 q) - 1 / q` (`\eqref{gxpo}`). -/
def boussinesqS (p py q qy : ℝ) : ℝ :=
  -(py / (3 * p)) - qy / (3 * q) - 1 / q

/-- Derivative `r_y` of `boussinesqR`. -/
def boussinesqRy (p py pyy q qy qyy : ℝ) : ℝ :=
  2 * (pyy * p - py ^ 2) / (3 * p ^ 2) - (qyy * q - qy ^ 2) / (3 * q ^ 2)

/-- Derivative `s_y` of `boussinesqS`. -/
def boussinesqSy (p py pyy q qy qyy : ℝ) : ℝ :=
  -((pyy * p - py ^ 2) / (3 * p ^ 2)) - (qyy * q - qy ^ 2) / (3 * q ^ 2) + qy / q ^ 2

/-- Second derivative `r_{yy}` of `boussinesqR`. -/
def boussinesqRyy (p py pyy pyyy q qy qyy qyyy : ℝ) : ℝ :=
  2 * (pyyy * p ^ 2 - 3 * p * py * pyy + 2 * py ^ 3) / (3 * p ^ 3) -
    (qyyy * q ^ 2 - 3 * q * qy * qyy + 2 * qy ^ 3) / (3 * q ^ 3)

/-- Second derivative `s_{yy}` of `boussinesqS`. -/
def boussinesqSyy (p py pyy pyyy q qy qyy qyyy : ℝ) : ℝ :=
  -((pyyy * p ^ 2 - 3 * p * py * pyy + 2 * py ^ 3) / (3 * p ^ 3)) -
    (qyyy * q ^ 2 - 3 * q * qy * qyy + 2 * qy ^ 3) / (3 * q ^ 3) +
    (qyy * q - 2 * qy ^ 2) / q ^ 3

/-- Third-order factorized Boussinesq differential operator
`(∂_y - r)(∂_y - s)(∂_y + r + s) φ` (`\eqref{Boussinesq}`). -/
def boussinesqOp (r ry ryy s sy syy φ φy φyy φyyy : ℝ) : ℝ :=
  let u1 := φy + (r + s) * φ
  let u1y := φyy + (ry + sy) * φ + (r + s) * φy
  let u1yy := φyyy + (ryy + syy) * φ + 2 * (ry + sy) * φy + (r + s) * φyy
  let u2 := u1y - s * u1
  let u2y := u1yy - sy * u1 - s * u1y
  u2y - r * u2

/-- Scalar third-order operator obtained by eliminating `ψ₁, ψ₂` from `ψ_y = F(λ) ψ`:
`ψ_{3,yyy} + (2 q_y / q - p_y / p) ψ_{3,yy} + (q_{yy} / q - p_y q_y / (p q) - 1 / q^2) ψ_{3,y} +
(q_y / q^3 + p_y / (p q^2)) ψ_3`. -/
def agxScalarPsi3Op (p py q qy qyy ψ3 ψ3y ψ3yy ψ3yyy : ℝ) : ℝ :=
  ψ3yyy + (2 * qy / q - py / p) * ψ3yy +
    (qyy / q - py * qy / (p * q) - 1 / q ^ 2) * ψ3y +
    (qy / q ^ 3 + py / (p * q ^ 2)) * ψ3

/-- **Elimination of `ψ₁, ψ₂` from `ψ_y = F(λ) ψ`**: if `ψ = (ψ₁, ψ₂, ψ₃)^T` solves `ψ_y = F(λ) ψ`
along with its `y`-derivatives (`p ≠ 0`, `q ≠ 0`), then `ψ₃` solves
`agxScalarPsi3Op p py q qy qyy ψ3 ψ3y ψ3yy ψ3yyy = λ^2 ψ3`. -/
theorem agxLax_elim_psi3 {lam p py q qy qyy ψ1 ψ1y ψ1yy ψ2 ψ2y ψ3 ψ3y ψ3yy ψ3yyy : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h1 : ψ1y = lam * p * ψ2 + (1 / q) * ψ3)
    (h2 : ψ2y = lam * (q / p) * ψ3)
    (h3 : ψ3y = (1 / q) * ψ1)
    (h3y : ψ3yy = -(qy / q ^ 2) * ψ1 + (1 / q) * ψ1y)
    (h3yy : ψ3yyy = -((qyy * q - 2 * qy ^ 2) / q ^ 3) * ψ1 -
      2 * (qy / q ^ 2) * ψ1y + (1 / q) * ψ1yy)
    (h1y : ψ1yy = lam * py * ψ2 + lam * p * ψ2y - (qy / q ^ 2) * ψ3 + (1 / q) * ψ3y) :
    agxScalarPsi3Op p py q qy qyy ψ3 ψ3y ψ3yy ψ3yyy = lam ^ 2 * ψ3 := by
  have hψ1 : ψ1 = q * ψ3y := by
    field_simp [hq] at h3 ⊢; linear_combination -h3
  have hψ1y : ψ1y = q * ψ3yy + qy * ψ3y := by
    rw [hψ1] at h3y
    field_simp [hq] at h3y ⊢; linear_combination -h3y
  have hψ2 : lam * p * ψ2 = q * ψ3yy + qy * ψ3y - (1 / q) * ψ3 := by
    linear_combination -h1 + hψ1y
  have hψ1yy : ψ1yy = q * ψ3yyy + 2 * qy * ψ3yy + qyy * ψ3y := by
    rw [hψ1, hψ1y] at h3yy
    have h3yy' : ψ3yyy * q ^ 2 = -((qyy * q - 2 * qy ^ 2) * ψ3y) -
        2 * qy * (q * ψ3yy + qy * ψ3y) + q * ψ1yy := by
      field_simp [hq] at h3yy; linear_combination h3yy
    have hq_eq : q * (ψ1yy - (q * ψ3yyy + 2 * qy * ψ3yy + qyy * ψ3y)) = 0 := by
      linear_combination -h3yy'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hq_eq).resolve_left hq)
  simp only [agxScalarPsi3Op]
  calc
    ψ3yyy + (2 * qy / q - py / p) * ψ3yy +
        (qyy / q - py * qy / (p * q) - 1 / q ^ 2) * ψ3y +
        (qy / q ^ 3 + py / (p * q ^ 2)) * ψ3
        = (1 / q) * (q * ψ3yyy + 2 * qy * ψ3yy + qyy * ψ3y) -
            (py / (p * q)) * (q * ψ3yy + qy * ψ3y - (1 / q) * ψ3) +
            (qy / q ^ 3) * ψ3 - (1 / q ^ 2) * ψ3y := by field_simp [hp, hq]; ring
    _ = (1 / q) * ψ1yy - (py / (p * q)) * (lam * p * ψ2) +
          (qy / q ^ 3) * ψ3 - (1 / q ^ 2) * ψ3y := by rw [← hψ1yy, ← hψ2]
    _ = (1 / q) * (lam * py * ψ2 + lam * p * (lam * (q / p) * ψ3) -
          (qy / q ^ 2) * ψ3 + (1 / q) * ψ3y) -
          (py / (p * q)) * (lam * p * ψ2) + (qy / q ^ 3) * ψ3 - (1 / q ^ 2) * ψ3y := by
        rw [h1y, h2]
    _ = lam ^ 2 * ψ3 := by field_simp [hp, hq]; ring

/-- **Gauge transformation to the classical Boussinesq spectral problem (`\eqref{Boussinesq}`)**:
under `ψ₃ = g φ` where `g` has logarithmic derivative `α = p_y / (3 p) - 2 q_y / (3 q)`
(realizing `g = p^{1/3} q^{-2/3}`), the scalar `ψ₃`-operator transforms into
`g * (∂_y - r)(∂_y - s)(∂_y + r + s) φ`. -/
theorem boussinesq_gauge_reduction
    {p py pyy pyyy q qy qyy qyyy g φ φy φyy φyyy : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    let α := py / (3 * p) - 2 * qy / (3 * q)
    let αy := (pyy * p - py ^ 2) / (3 * p ^ 2) - 2 * (qyy * q - qy ^ 2) / (3 * q ^ 2)
    let αyy := (pyyy * p ^ 2 - 3 * p * py * pyy + 2 * py ^ 3) / (3 * p ^ 3) -
      2 * (qyyy * q ^ 2 - 3 * q * qy * qyy + 2 * qy ^ 3) / (3 * q ^ 3)
    let ψ3 := g * φ
    let ψ3y := g * (φy + α * φ)
    let ψ3yy := g * (φyy + 2 * α * φy + (αy + α ^ 2) * φ)
    let ψ3yyy := g * (φyyy + 3 * α * φyy + (3 * αy + 3 * α ^ 2) * φy +
      (αyy + 3 * α * αy + α ^ 3) * φ)
    agxScalarPsi3Op p py q qy qyy ψ3 ψ3y ψ3yy ψ3yyy =
      g * boussinesqOp (boussinesqR p py q qy) (boussinesqRy p py pyy q qy qyy)
        (boussinesqRyy p py pyy pyyy q qy qyy qyyy)
        (boussinesqS p py q qy) (boussinesqSy p py pyy q qy qyy)
        (boussinesqSyy p py pyy pyyy q qy qyy qyyy) φ φy φyy φyyy := by
  dsimp only [agxScalarPsi3Op, boussinesqOp, boussinesqR, boussinesqRy, boussinesqRyy,
    boussinesqS, boussinesqSy, boussinesqSyy]
  field_simp [hp, hq]
  ring

end BoussinesqReduction

end Papers.arxiv_2301_02495
