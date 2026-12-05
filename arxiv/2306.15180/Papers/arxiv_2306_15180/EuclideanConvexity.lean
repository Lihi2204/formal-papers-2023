module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, J. Lyle Noakes, Erchuan
   Zhang, "Multi-objective variational curves", arXiv:2306.15180 (v1),
   https://arxiv.org/abs/2306.15180. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15180.Convexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Closed-Form Euclidean Cubics in Tension and Asymptotic Pareto Front Convexity

Formalizes Remark 2 (`\label{cor_convex_eculidean}`, lines 354--356), Example 1 (lines 360--369),
and Appendix A (`\label{cor_convex_pf}`, lines 626--711) of *Multi-objective Variational Curves*
(`arXiv:2306.15180v1`):
- **Determinant and coefficient matrix**: `euclideanCubicDetTilde`, `euclideanCubicDet`,
  `euclideanCubicDetTilde_neg`, `euclideanCubicDet_neg`, `euclideanCubicMatrixA`,
  `det_euclideanCubicMatrixA`.
- **Closed-form solution (`\label{cor_convex_pf}`)**: `euclideanCubicCoeff1`,
  `euclideanCubicCoeff2`, `euclideanCubicInTension`, `euclideanCubicInTension_eulerLagrange`,
  `euclideanCubicInTension_boundary`.
- **Quadratic-form matrices**: `euclideanCubicB1`, `euclideanCubicB2`, `euclideanCubicB3`.
- **Remark 2 & Example 1**: `exists_interval_euclideanCubic_convex` and
  `example1_euclideanCubic_convex_interval`.

## Source correspondence
`main.tex`, Remark 2 (lines 354--356), Example 1 (lines 360--369),
and Appendix A (lines 626--711).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15180

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### Appendix A & Remark 2: Closed-form Euclidean cubics in tension (`\label{cor_convex_pf}`) -/

section AppendixAEuclidean

/-- Reduced determinant `\tilde{Δ}(τ_T) = 2 cosh(τ_T) - 2 - τ_T sinh(τ_T)`
(Appendix A, line 701). -/
def euclideanCubicDetTilde (τ_T : ℝ) : ℝ := 2 * Real.cosh τ_T - 2 - τ_T * Real.sinh τ_T

theorem euclideanCubicDetTilde_def (τ_T : ℝ) :
    euclideanCubicDetTilde τ_T = 2 * Real.cosh τ_T - 2 - τ_T * Real.sinh τ_T := rfl

/-- Determinant `Δ(τ_T) = τ_T (2 cosh(τ_T) - 2 - τ_T sinh(τ_T))` (Appendix A, line 652). -/
def euclideanCubicDet (τ_T : ℝ) : ℝ := τ_T * euclideanCubicDetTilde τ_T

theorem euclideanCubicDet_def (τ_T : ℝ) :
    euclideanCubicDet τ_T = τ_T * euclideanCubicDetTilde τ_T := rfl

/-- For `τ_T > 0`, `\tilde{Δ}(τ_T) < 0`. -/
theorem euclideanCubicDetTilde_neg {τ_T : ℝ} (hu : 0 < τ_T) : euclideanCubicDetTilde τ_T < 0 := by
  let f : ℝ → ℝ := fun u ↦ 2 * Real.cosh u - 2 - u * Real.sinh u
  let f' : ℝ → ℝ := fun u ↦ Real.sinh u - u * Real.cosh u
  have hf'_d : ∀ u : ℝ, HasDerivAt f' (-u * Real.sinh u) u := fun u ↦
    ((Real.hasDerivAt_sinh u).sub ((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u))).congr_deriv
      (by ring)
  have hf_d : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦
    (((Real.hasDerivAt_cosh u).const_mul 2).sub (hasDerivAt_const u (2 : ℝ)) |>.sub
      ((hasDerivAt_id' u).mul (Real.hasDerivAt_sinh u))).congr_deriv (by dsimp [f']; ring)
  have hf'_anti : StrictAntiOn f' (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (fun u _ ↦ (hf'_d u).continuousAt.continuousWithinAt)
      fun u hu' ↦ by
        rw [interior_Ici] at hu'
        rw [(hf'_d u).deriv]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu') (Real.sinh_pos_iff.mpr hu')
  have hf_anti : StrictAntiOn f (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (fun u _ ↦ (hf_d u).continuousAt.continuousWithinAt)
      fun u hu' ↦ by
        rw [interior_Ici] at hu'
        rw [(hf_d u).deriv, ← (by simp [f'] : f' 0 = 0)]
        exact hf'_anti (le_refl 0) hu'.le hu'
  change f τ_T < 0; rw [← (by simp [f] : f 0 = 0)]; exact hf_anti (le_refl 0) hu.le hu

/-- For `τ_T > 0`, `Δ(τ_T) < 0`. -/
theorem euclideanCubicDet_neg {τ_T : ℝ} (hu : 0 < τ_T) : euclideanCubicDet τ_T < 0 :=
  mul_neg_of_pos_of_neg hu (euclideanCubicDetTilde_neg hu)

/-- Coefficient matrix `A(τ_T)` from Appendix A (line 654). -/
def euclideanCubicMatrixA (τ_T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sinh τ_T - τ_T, Real.cosh τ_T - 1; τ_T * (Real.cosh τ_T - 1), τ_T * Real.sinh τ_T]

theorem euclideanCubicMatrixA_def (τ_T : ℝ) : euclideanCubicMatrixA τ_T =
    !![Real.sinh τ_T - τ_T, Real.cosh τ_T - 1;
      τ_T * (Real.cosh τ_T - 1), τ_T * Real.sinh τ_T] := rfl

/-- `det A(τ_T) = Δ(τ_T)`. -/
theorem det_euclideanCubicMatrixA (τ_T : ℝ) :
    (euclideanCubicMatrixA τ_T).det = euclideanCubicDet τ_T := by
  simp only [euclideanCubicMatrixA, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold euclideanCubicDet euclideanCubicDetTilde
  linear_combination (-τ_T) * Real.cosh_sq_sub_sinh_sq τ_T

section ClosedFormCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First coefficient vector `c₁` of the Euclidean cubic in tension
(Appendix A, lines 644--651). -/
def euclideanCubicCoeff1 (τ T : ℝ) (x₀ v₀ xT vT : E) : E :=
  let u := Real.sqrt τ * T
  (euclideanCubicDet u)⁻¹ •
    ((u * Real.sinh u) • (xT - x₀ - T • v₀) + (1 - Real.cosh u) • (T • (vT - v₀)))

theorem euclideanCubicCoeff1_def (τ T : ℝ) (x₀ v₀ xT vT : E) :
    euclideanCubicCoeff1 τ T x₀ v₀ xT vT = (euclideanCubicDet (Real.sqrt τ * T))⁻¹ •
      (((Real.sqrt τ * T) * Real.sinh (Real.sqrt τ * T)) • (xT - x₀ - T • v₀) +
        (1 - Real.cosh (Real.sqrt τ * T)) • (T • (vT - v₀))) := rfl

/-- Second coefficient vector `c₂` of the Euclidean cubic in tension
(Appendix A, lines 644--651). -/
def euclideanCubicCoeff2 (τ T : ℝ) (x₀ v₀ xT vT : E) : E :=
  let u := Real.sqrt τ * T
  (euclideanCubicDet u)⁻¹ •
    ((u * (1 - Real.cosh u)) • (xT - x₀ - T • v₀) + (Real.sinh u - u) • (T • (vT - v₀)))

theorem euclideanCubicCoeff2_def (τ T : ℝ) (x₀ v₀ xT vT : E) :
    euclideanCubicCoeff2 τ T x₀ v₀ xT vT = (euclideanCubicDet (Real.sqrt τ * T))⁻¹ •
      (((Real.sqrt τ * T) * (1 - Real.cosh (Real.sqrt τ * T))) • (xT - x₀ - T • v₀) +
        (Real.sinh (Real.sqrt τ * T) - Real.sqrt τ * T) • (T • (vT - v₀))) := rfl

/-- Closed-form Euclidean cubic in tension on `[0, T]` (Appendix A, line 637). -/
def euclideanCubicInTension (τ T : ℝ) (x₀ v₀ xT vT : E) (t : ℝ) : E :=
  let s := Real.sqrt τ
  x₀ + t • v₀ + (Real.sinh (s * t) - s * t) • euclideanCubicCoeff1 τ T x₀ v₀ xT vT +
    (Real.cosh (s * t) - 1) • euclideanCubicCoeff2 τ T x₀ v₀ xT vT

theorem euclideanCubicInTension_def (τ T : ℝ) (x₀ v₀ xT vT : E) (t : ℝ) :
    euclideanCubicInTension τ T x₀ v₀ xT vT t = x₀ + t • v₀ +
      (Real.sinh (Real.sqrt τ * t) - Real.sqrt τ * t) • euclideanCubicCoeff1 τ T x₀ v₀ xT vT +
      (Real.cosh (Real.sqrt τ * t) - 1) • euclideanCubicCoeff2 τ T x₀ v₀ xT vT := rfl

private theorem hasDerivAt_sinh_mul (s t : ℝ) :
    HasDerivAt (fun r ↦ Real.sinh (s * r)) (s * Real.cosh (s * t)) t :=
  ((Real.hasDerivAt_sinh (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)

private theorem hasDerivAt_cosh_mul (s t : ℝ) :
    HasDerivAt (fun r ↦ Real.cosh (s * r)) (s * Real.sinh (s * t)) t :=
  ((Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)

private theorem euclideanCubicInTension_deriv_eq (τ T : ℝ) (x₀ v₀ xT vT : E) (t : ℝ) :
    deriv (euclideanCubicInTension τ T x₀ v₀ xT vT) t =
      v₀ + (Real.sqrt τ * (Real.cosh (Real.sqrt τ * t) - 1)) •
          euclideanCubicCoeff1 τ T x₀ v₀ xT vT +
        (Real.sqrt τ * Real.sinh (Real.sqrt τ * t)) • euclideanCubicCoeff2 τ T x₀ v₀ xT vT := by
  let s := Real.sqrt τ
  let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT; let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
  refine ((((hasDerivAt_const t x₀).add ((hasDerivAt_id' t).smul_const v₀)).add
      (((hasDerivAt_sinh_mul s t).sub ((hasDerivAt_id' t).const_mul s)).smul_const c₁)).add
    (((hasDerivAt_cosh_mul s t).sub (hasDerivAt_const t (1 : ℝ))).smul_const c₂)).deriv.trans ?_
  dsimp [c₁, c₂, s]; simp only [zero_add, one_smul, mul_one, sub_zero]; module

private theorem euclideanCubicInTension_deriv2_eq {τ : ℝ} (hτ : 0 ≤ τ)
    (T : ℝ) (x₀ v₀ xT vT : E) (t : ℝ) :
    deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t =
      (τ * Real.sinh (Real.sqrt τ * t)) • euclideanCubicCoeff1 τ T x₀ v₀ xT vT +
        (τ * Real.cosh (Real.sqrt τ * t)) • euclideanCubicCoeff2 τ T x₀ v₀ xT vT := by
  let s := Real.sqrt τ
  let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT; let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
  rw [Function.iterate_succ_apply', Function.iterate_one,
    funext (euclideanCubicInTension_deriv_eq τ T x₀ v₀ xT vT)]
  refine (((hasDerivAt_const t v₀).add
      ((((hasDerivAt_cosh_mul s t).sub (hasDerivAt_const t (1 : ℝ))).const_mul s).smul_const
        c₁)).add (((hasDerivAt_sinh_mul s t).const_mul s).smul_const c₂)).deriv.trans ?_
  dsimp [c₁, c₂, s]; simp only [zero_add, sub_zero, ← mul_assoc, ← sq]; rw [Real.sq_sqrt hτ]

/-- **Euler--Lagrange equation (Appendix A, line 631)**: `x^{(4)}(t) - τ \ddot{x}(t) = 0`. -/
theorem euclideanCubicInTension_eulerLagrange {τ : ℝ} (hτ : 0 ≤ τ)
    (T : ℝ) (x₀ v₀ xT vT : E) (t : ℝ) :
    deriv^[4] (euclideanCubicInTension τ T x₀ v₀ xT vT) t -
      τ • deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) t = 0 := by
  let s := Real.sqrt τ; have hs2 : s ^ 2 = τ := Real.sq_sqrt hτ
  let c₁ := euclideanCubicCoeff1 τ T x₀ v₀ xT vT; let c₂ := euclideanCubicCoeff2 τ T x₀ v₀ xT vT
  have hd2_fn : deriv^[2] (euclideanCubicInTension τ T x₀ v₀ xT vT) = fun r ↦
      (τ * Real.sinh (s * r)) • c₁ + (τ * Real.cosh (s * r)) • c₂ :=
    funext (euclideanCubicInTension_deriv2_eq hτ T x₀ v₀ xT vT)
  have hd3_fn : deriv^[3] (euclideanCubicInTension τ T x₀ v₀ xT vT) = fun r ↦
      (τ * s * Real.cosh (s * r)) • c₁ + (τ * s * Real.sinh (s * r)) • c₂ := by
    funext r; rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hd2_fn]
    exact (((((hasDerivAt_sinh_mul s r).const_mul τ).smul_const c₁).add
      (((hasDerivAt_cosh_mul s r).const_mul τ).smul_const c₂)).congr_deriv
        (by simp only [← mul_assoc])).deriv
  have hd4 : deriv^[4] (euclideanCubicInTension τ T x₀ v₀ xT vT) t =
      (τ ^ 2 * Real.sinh (s * t)) • c₁ + (τ ^ 2 * Real.cosh (s * t)) • c₂ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', hd3_fn]
    refine (((((hasDerivAt_cosh_mul s t).const_mul (τ * s)).smul_const c₁).add
      (((hasDerivAt_sinh_mul s t).const_mul (τ * s)).smul_const c₂)).deriv).trans ?_
    simp only [← mul_assoc]; rw [show τ * s * s = τ ^ 2 by rw [mul_assoc, ← sq, hs2, sq]]
  rw [hd4, hd2_fn, smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, ← sq, sub_self]

private theorem cramer_pos {u : ℝ} (hu : 0 < u) (b₁ b₂ : E) :
    (Real.sinh u - u) • ((euclideanCubicDet u)⁻¹ •
        ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂)) +
      (Real.cosh u - 1) • ((euclideanCubicDet u)⁻¹ •
        ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂)) = b₁ := by
  have hc1 : (Real.sinh u - u) * (u * Real.sinh u) +
      (Real.cosh u - 1) * (u * (1 - Real.cosh u)) = euclideanCubicDet u := by
    unfold euclideanCubicDet euclideanCubicDetTilde
    linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
  rw [smul_comm (Real.sinh u - u), smul_comm (Real.cosh u - 1), ← smul_add,
    show (Real.sinh u - u) • ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂) +
      (Real.cosh u - 1) • ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂) =
      ((Real.sinh u - u) * (u * Real.sinh u) + (Real.cosh u - 1) * (u * (1 - Real.cosh u))) • b₁ +
      ((Real.sinh u - u) * (1 - Real.cosh u) + (Real.cosh u - 1) * (Real.sinh u - u)) • b₂ by
        module,
    hc1, (by ring : (Real.sinh u - u) * (1 - Real.cosh u) +
      (Real.cosh u - 1) * (Real.sinh u - u) = 0), zero_smul, add_zero,
    inv_smul_smul₀ (euclideanCubicDet_neg hu).ne]

private theorem cramer_vel {u : ℝ} (hu : 0 < u) (b₁ b₂ : E) :
    (u * (Real.cosh u - 1)) • ((euclideanCubicDet u)⁻¹ •
        ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂)) +
      (u * Real.sinh u) • ((euclideanCubicDet u)⁻¹ •
        ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂)) = b₂ := by
  have hc2 : u * (Real.cosh u - 1) * (1 - Real.cosh u) +
      u * Real.sinh u * (Real.sinh u - u) = euclideanCubicDet u := by
    unfold euclideanCubicDet euclideanCubicDetTilde
    linear_combination (-u) * Real.cosh_sq_sub_sinh_sq u
  rw [smul_comm (u * (Real.cosh u - 1)), smul_comm (u * Real.sinh u), ← smul_add,
    show (u * (Real.cosh u - 1)) • ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂) +
      (u * Real.sinh u) • ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂) =
      (u * (Real.cosh u - 1) * (u * Real.sinh u) + u * Real.sinh u * (u * (1 - Real.cosh u))) • b₁ +
      (u * (Real.cosh u - 1) * (1 - Real.cosh u) + u * Real.sinh u * (Real.sinh u - u)) • b₂ by
        module,
    hc2, (by ring : u * (Real.cosh u - 1) * (u * Real.sinh u) +
      u * Real.sinh u * (u * (1 - Real.cosh u)) = 0), zero_smul, zero_add,
    inv_smul_smul₀ (euclideanCubicDet_neg hu).ne]

/-- **Clamped boundary conditions (Appendix A, line 632)**: `x(0) = x₀, \dot{x}(0) = v₀,
x(T) = xT, \dot{x}(T) = vT`. -/
theorem euclideanCubicInTension_boundary {τ T : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (x₀ v₀ xT vT : E) :
    euclideanCubicInTension τ T x₀ v₀ xT vT 0 = x₀ ∧
      deriv (euclideanCubicInTension τ T x₀ v₀ xT vT) 0 = v₀ ∧
      euclideanCubicInTension τ T x₀ v₀ xT vT T = xT ∧
      deriv (euclideanCubicInTension τ T x₀ v₀ xT vT) T = vT := by
  let u := Real.sqrt τ * T; have hu : 0 < u := mul_pos (Real.sqrt_pos.mpr hτ) hT
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  refine ⟨by simp [euclideanCubicInTension], by simp [euclideanCubicInTension_deriv_eq], ?_, ?_⟩
  · dsimp only [euclideanCubicInTension, euclideanCubicCoeff1, euclideanCubicCoeff2]
    rw [add_assoc, cramer_pos hu b₁ b₂]; dsimp [b₁]; abel
  · refine smul_right_injective E hT.ne' ?_
    rw [euclideanCubicInTension_deriv_eq]
    dsimp only [euclideanCubicCoeff1, euclideanCubicCoeff2]
    change T • (v₀ + (Real.sqrt τ * (Real.cosh u - 1)) • ((euclideanCubicDet u)⁻¹ •
        ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂)) +
      (Real.sqrt τ * Real.sinh u) • ((euclideanCubicDet u)⁻¹ •
        ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂))) = T • vT
    generalize hb₁ : b₁ = w₁, hb₂ : b₂ = w₂
    have hvT : T • vT = T • v₀ + w₂ := by
      rw [← hb₂]; dsimp [b₂]; rw [smul_sub, add_sub_cancel]
    rw [hvT, smul_add, smul_add, add_assoc, add_right_inj]
    have hTu : T * Real.sqrt τ = u := by dsimp [u]; ring
    generalize hu_eq : u = w at hTu ⊢
    have hdet : euclideanCubicDet w ≠ 0 := by rw [← hu_eq]; exact (euclideanCubicDet_neg hu).ne
    calc _ =
        ((T * (Real.sqrt τ * (Real.cosh w - 1)) * (euclideanCubicDet w)⁻¹ * (w * Real.sinh w) +
          T * (Real.sqrt τ * Real.sinh w) * (euclideanCubicDet w)⁻¹ *
            (w * (1 - Real.cosh w))) • w₁) +
        ((T * (Real.sqrt τ * (Real.cosh w - 1)) * (euclideanCubicDet w)⁻¹ * (1 - Real.cosh w) +
          T * (Real.sqrt τ * Real.sinh w) * (euclideanCubicDet w)⁻¹ *
            (Real.sinh w - w)) • w₂) := by module
      _ = (0 : ℝ) • w₁ + (1 : ℝ) • w₂ := by
          refine congrArg₂ (· + ·) (congrArg (· • w₁) ?_) (congrArg (· • w₂) ?_)
          · calc T * (Real.sqrt τ * (Real.cosh w - 1)) * (euclideanCubicDet w)⁻¹ *
                    (w * Real.sinh w) +
                  T * (Real.sqrt τ * Real.sinh w) * (euclideanCubicDet w)⁻¹ *
                    (w * (1 - Real.cosh w))
                = (T * Real.sqrt τ) * ((Real.cosh w - 1) * (euclideanCubicDet w)⁻¹ *
                    (w * Real.sinh w) + Real.sinh w * (euclideanCubicDet w)⁻¹ *
                    (w * (1 - Real.cosh w))) := by ring
              _ = 0 := by rw [hTu]; ring
          · calc T * (Real.sqrt τ * (Real.cosh w - 1)) * (euclideanCubicDet w)⁻¹ *
                    (1 - Real.cosh w) +
                  T * (Real.sqrt τ * Real.sinh w) * (euclideanCubicDet w)⁻¹ * (Real.sinh w - w)
                = (T * Real.sqrt τ) * ((Real.cosh w - 1) * (1 - Real.cosh w) +
                    Real.sinh w * (Real.sinh w - w)) * (euclideanCubicDet w)⁻¹ := by ring
              _ = (w * (Real.cosh w - 1) * (1 - Real.cosh w) +
                    w * Real.sinh w * (Real.sinh w - w)) * (euclideanCubicDet w)⁻¹ := by
                  rw [hTu]; ring
              _ = euclideanCubicDet w * (euclideanCubicDet w)⁻¹ := by
                  refine congrArg (· * (euclideanCubicDet w)⁻¹) ?_
                  unfold euclideanCubicDet euclideanCubicDetTilde
                  linear_combination -w * Real.cosh_sq_sub_sinh_sq w
              _ = 1 := mul_inv_cancel₀ hdet
      _ = w₂ := by simp

end ClosedFormCurve

/-- Auxiliary `2 × 2` matrix `B₁(τ_T)` from Appendix A (lines 667--671). -/
def euclideanCubicB1 (τ_T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ_T / 4 * Real.cosh (2 * τ_T) - Real.sinh (2 * τ_T) / 8 - τ_T * Real.cosh τ_T + Real.sinh τ_T,
    τ_T / 4 * Real.sinh (2 * τ_T) - Real.sinh τ_T ^ 2 / 4 - τ_T ^ 2 / 4;
    -7 / 8 + τ_T ^ 2 / 4 + τ_T / 4 * Real.sinh (2 * τ_T) - τ_T * Real.sinh τ_T -
      Real.cosh (2 * τ_T) / 8 + Real.cosh τ_T,
    τ_T / 4 * Real.cosh (2 * τ_T) - Real.sinh (2 * τ_T) / 8]

theorem euclideanCubicB1_def (τ_T : ℝ) : euclideanCubicB1 τ_T =
    !![τ_T / 4 * Real.cosh (2 * τ_T) - Real.sinh (2 * τ_T) / 8 - τ_T * Real.cosh τ_T +
        Real.sinh τ_T,
      τ_T / 4 * Real.sinh (2 * τ_T) - Real.sinh τ_T ^ 2 / 4 - τ_T ^ 2 / 4;
      -7 / 8 + τ_T ^ 2 / 4 + τ_T / 4 * Real.sinh (2 * τ_T) - τ_T * Real.sinh τ_T -
        Real.cosh (2 * τ_T) / 8 + Real.cosh τ_T,
      τ_T / 4 * Real.cosh (2 * τ_T) - Real.sinh (2 * τ_T) / 8] := rfl

/-- Auxiliary `2 × 2` matrix `B₂(τ_T)` from Appendix A (lines 676--680). -/
def euclideanCubicB2 (τ_T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sinh (2 * τ_T) / 4 - τ_T / 2 - τ_T * Real.cosh τ_T + Real.sinh τ_T,
    (Real.cosh τ_T - 1) ^ 2 / 2;
    Real.sinh τ_T ^ 2 / 2 - τ_T * Real.sinh τ_T + Real.cosh τ_T - 1,
    τ_T / 2 + Real.sinh (2 * τ_T) / 4 - Real.sinh τ_T]

theorem euclideanCubicB2_def (τ_T : ℝ) : euclideanCubicB2 τ_T =
    !![Real.sinh (2 * τ_T) / 4 - τ_T / 2 - τ_T * Real.cosh τ_T + Real.sinh τ_T,
      (Real.cosh τ_T - 1) ^ 2 / 2;
      Real.sinh τ_T ^ 2 / 2 - τ_T * Real.sinh τ_T + Real.cosh τ_T - 1,
      τ_T / 2 + Real.sinh (2 * τ_T) / 4 - Real.sinh τ_T] := rfl

/-- Quadratic-form matrix `B₃(τ_T)` from Appendix A (lines 688--701). -/
def euclideanCubicB3 (τ_T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := euclideanCubicDetTilde τ_T
  !![-τ_T * Real.cosh τ_T + τ_T / 4 * Real.cosh (2 * τ_T) + Real.sinh τ_T -
      1 / 8 * Real.sinh (2 * τ_T) + τ_T / (2 * d) * (Real.cosh τ_T - 1) * Real.sinh τ_T *
        (τ_T - 2 * Real.sinh τ_T - Real.cosh τ_T * (Real.sinh τ_T - 2 * τ_T)),
    -τ_T ^ 2 / 4 - Real.sinh τ_T ^ 2 / 4 + τ_T * Real.sinh (2 * τ_T) / 4 +
      1 / (2 * d) * (Real.cosh τ_T - 1) ^ 3 * Real.sinh τ_T;
    -7 / 8 + τ_T ^ 2 / 4 + Real.cosh τ_T - Real.cosh (2 * τ_T) / 8 -
      τ_T * Real.sinh τ_T + τ_T / 4 * Real.sinh (2 * τ_T) -
      τ_T / (2 * d) * (Real.cosh τ_T - 1 + τ_T * Real.sinh τ_T) *
        (2 - 2 * Real.cosh τ_T + 2 * τ_T * Real.sinh τ_T - Real.sinh τ_T ^ 2),
    τ_T / 4 * Real.cosh (2 * τ_T) - Real.sinh (2 * τ_T) / 8 -
      1 / (4 * d) * (Real.sinh τ_T - τ_T) * (Real.sinh τ_T + τ_T * Real.cosh τ_T) *
        (2 * τ_T - 4 * Real.sinh τ_T + Real.sinh (2 * τ_T))]

theorem euclideanCubicB3_def (τ_T : ℝ) : euclideanCubicB3 τ_T =
    !![-τ_T * Real.cosh τ_T + τ_T / 4 * Real.cosh (2 * τ_T) + Real.sinh τ_T -
        1 / 8 * Real.sinh (2 * τ_T) + τ_T / (2 * euclideanCubicDetTilde τ_T) *
          (Real.cosh τ_T - 1) * Real.sinh τ_T *
          (τ_T - 2 * Real.sinh τ_T - Real.cosh τ_T * (Real.sinh τ_T - 2 * τ_T)),
      -τ_T ^ 2 / 4 - Real.sinh τ_T ^ 2 / 4 + τ_T * Real.sinh (2 * τ_T) / 4 +
        1 / (2 * euclideanCubicDetTilde τ_T) * (Real.cosh τ_T - 1) ^ 3 * Real.sinh τ_T;
      -7 / 8 + τ_T ^ 2 / 4 + Real.cosh τ_T - Real.cosh (2 * τ_T) / 8 -
        τ_T * Real.sinh τ_T + τ_T / 4 * Real.sinh (2 * τ_T) -
        τ_T / (2 * euclideanCubicDetTilde τ_T) * (Real.cosh τ_T - 1 + τ_T * Real.sinh τ_T) *
          (2 - 2 * Real.cosh τ_T + 2 * τ_T * Real.sinh τ_T - Real.sinh τ_T ^ 2),
      τ_T / 4 * Real.cosh (2 * τ_T) - Real.sinh (2 * τ_T) / 8 -
        1 / (4 * euclideanCubicDetTilde τ_T) * (Real.sinh τ_T - τ_T) *
          (Real.sinh τ_T + τ_T * Real.cosh τ_T) *
          (2 * τ_T - 4 * Real.sinh τ_T + Real.sinh (2 * τ_T))] := rfl

section Remark2ConvexInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev cubicD0 (b₁ b₂ : E) (u : ℝ) : E :=
  (-2 * u * (Real.cosh u - 1) * Real.exp (-u)) • b₁ + (u * (Real.cosh u - 1) * Real.exp (-u)) • b₂

private abbrev cubicP (b₁ b₂ : E) (u : ℝ) : E :=
  (u * (1 - Real.exp (-u))) • b₁ + (1 - u - Real.exp (-u)) • b₂

private abbrev cubicM (b₁ b₂ : E) (u : ℝ) : E :=
  (u * (1 - Real.exp (-u))) • b₁ + ((1 + u) * Real.exp (-u) - 1) • b₂

private abbrev cubicNum (T : ℝ) (b₁ b₂ : E) (u : ℝ) : ℝ :=
  T * (inner ℝ (cubicD0 b₁ b₂ u) (cubicD0 b₁ b₂ u) +
    (u ^ 2 / 2) * Real.exp (-u) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
    (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
    (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
    (u / 8) * (1 - Real.exp (-2 * u)) * inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
    (u / 8) * (1 - Real.exp (-2 * u)) * inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u))

private def euclideanCubicByU (T : ℝ) (x₀ v₀ xT vT : E) (u t : ℝ) : E :=
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let c₁ := (euclideanCubicDet u)⁻¹ • ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂)
  let c₂ := (euclideanCubicDet u)⁻¹ • ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂)
  x₀ + t • v₀ + (Real.sinh (u * t / T) - u * t / T) • c₁ + (Real.cosh (u * t / T) - 1) • c₂

private theorem euclideanCubicByU_eq_inTension {T : ℝ} (hT : 0 < T) {τ : ℝ}
    (x₀ v₀ xT vT : E) (t : ℝ) :
    euclideanCubicByU T x₀ v₀ xT vT (Real.sqrt τ * T) t =
      euclideanCubicInTension τ T x₀ v₀ xT vT t := by
  have hmul : Real.sqrt τ * T * t / T = Real.sqrt τ * t := by
    rw [mul_assoc, mul_comm T t, ← mul_assoc, mul_div_cancel_right₀ _ hT.ne']
  simp only [euclideanCubicByU, euclideanCubicInTension, euclideanCubicCoeff1,
    euclideanCubicCoeff2, hmul]

private theorem hasDerivAt_mul_div (a T t : ℝ) : HasDerivAt (fun r ↦ a * r / T) (a / T) t :=
  (((hasDerivAt_id' t).const_mul a).div_const T).congr_deriv (by simp)

private theorem hasDerivAt_div_mul (a T t : ℝ) : HasDerivAt (fun r ↦ r * a / T) (a / T) t :=
  (((hasDerivAt_id' t).mul_const a).div_const T).congr_deriv (by simp)

private theorem euclideanCubicByU_deriv_eq {T : ℝ} (x₀ v₀ xT vT : E) (u t : ℝ) :
    deriv (euclideanCubicByU T x₀ v₀ xT vT u) t =
      v₀ + ((u / T) * (Real.cosh (u * t / T) - 1)) • ((euclideanCubicDet u)⁻¹ •
          ((u * Real.sinh u) • (xT - x₀ - T • v₀) + (1 - Real.cosh u) • (T • (vT - v₀)))) +
        ((u / T) * Real.sinh (u * t / T)) • ((euclideanCubicDet u)⁻¹ •
          ((u * (1 - Real.cosh u)) • (xT - x₀ - T • v₀) +
            (Real.sinh u - u) • (T • (vT - v₀)))) := by
  let c₁ := (euclideanCubicDet u)⁻¹ •
    ((u * Real.sinh u) • (xT - x₀ - T • v₀) + (1 - Real.cosh u) • (T • (vT - v₀)))
  let c₂ := (euclideanCubicDet u)⁻¹ •
    ((u * (1 - Real.cosh u)) • (xT - x₀ - T • v₀) + (Real.sinh u - u) • (T • (vT - v₀)))
  refine ((((hasDerivAt_const t x₀).add ((hasDerivAt_id' t).smul_const v₀)).add
      ((((Real.hasDerivAt_sinh (u * t / T)).comp t (hasDerivAt_mul_div u T t)).sub
        (hasDerivAt_mul_div u T t)).smul_const c₁)).add
    ((((Real.hasDerivAt_cosh (u * t / T)).comp t (hasDerivAt_mul_div u T t)).sub
      (hasDerivAt_const t (1 : ℝ))).smul_const c₂)).deriv.trans ?_
  dsimp [c₁, c₂]; simp only [zero_add, one_smul, sub_zero]; module

private theorem integral_exp_mul_div {T c : ℝ} (hT : T ≠ 0) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.exp (c * t / T) = T / c * (Real.exp c - 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ T / c * Real.exp (c * t / T))
    (fun t _ ↦ ((HasDerivAt.comp (h₂ := Real.exp) (h := fun r ↦ c * r / T) t
      (Real.hasDerivAt_exp (c * t / T)) (hasDerivAt_mul_div c T t)).const_mul (T / c)).congr_deriv
      (by field_simp))
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp [mul_div_cancel_right₀ c hT]; ring

private theorem exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem exp_mul_exp_neg2 (x : ℝ) : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
  rw [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero]

private theorem exp_neg_sq (x : ℝ) : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private theorem exp_neg_unit_bounds {u : ℝ} (hu : 1 ≤ u) :
    (0 ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1) ∧ (0 ≤ Real.exp (-2 * u) ∧ Real.exp (-2 * u) ≤ 1) ∧
      u * Real.exp (-u) ≤ 1 ∧ u ^ 2 * Real.exp (-2 * u) ≤ 1 ∧ u * Real.exp (-2 * u) ≤ 1 := by
  have hu0 : 0 ≤ u := by linarith
  have hmu0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hem2 : 0 ≤ Real.exp (-2 * u) ∧ Real.exp (-2 * u) ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hu1 : u * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) hmu0).trans_eq
      (exp_mul_exp_neg u)
  have hu22 : u ^ 2 * Real.exp (-2 * u) ≤ 1 := by
    rw [← exp_neg_sq, ← mul_pow]; exact pow_le_one₀ (by positivity) hu1
  exact ⟨⟨hmu0, Real.exp_le_one_iff.mpr (by linarith)⟩, hem2, hu1, hu22,
    (mul_le_mul_of_nonneg_right (by nlinarith) hem2.1).trans hu22⟩

private theorem pow_mul_exp_neg_le {u : ℝ} (hu : 1 ≤ u) {k : ℕ} (hk : k ≤ 4) :
    u ^ k * Real.exp (-u) ≤ 24 := by
  have hmem := Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
    (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self 4))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (Nat.factorial 4 : ℝ)), mul_comm] at hmem
  have h4 : u ^ 4 ≤ 24 * Real.exp u := by
    simpa [Nat.factorial] using hmem.trans (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (by linarith) _) (by norm_num))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu hk) (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, exp_mul_exp_neg, mul_one]))

private theorem pow_mul_exp_neg2_le {u : ℝ} (hu : 1 ≤ u) {k : ℕ} (_hk : k ≤ 3) :
    u ^ k * Real.exp (-2 * u) ≤ 24 := by
  rw [show u ^ k * Real.exp (-2 * u) = (u ^ k * Real.exp (-u)) * Real.exp (-u) by
    rw [← exp_neg_sq]; ring]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith))).trans (pow_mul_exp_neg_le hu (by omega))

private theorem norm_smul_add_smul_le {b₁ b₂ : E} {a b c : ℝ}
    (ha : |a| ≤ c) (hb : |b| ≤ c) : ‖a • b₁ + b • b₂‖ ≤ c * (‖b₁‖ + ‖b₂‖) :=
  (norm_add_le (a • b₁) (b • b₂)).trans (by
    simp only [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg b₁, norm_nonneg b₂])

private theorem excess_energy_closed_form {T : ℝ} (hT : 0 < T) (x₀ v₀ xT vT : E)
    {u : ℝ} (hu : 0 < u) :
    Real.exp (-2 * u) * (T * euclideanCubicDet u) ^ 2 * ∫ t in (0 : ℝ)..T,
          ‖deriv (euclideanCubicByU T x₀ v₀ xT vT u) t - (1 / T) • (xT - x₀)‖ ^ 2 =
      cubicNum T (xT - x₀ - T • v₀) (T • (vT - v₀)) u := by
  rw [mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let D₀ := cubicD0 b₁ b₂ u; let P := cubicP b₁ b₂ u; let M := cubicM b₁ b₂ u
  have hcongr : (∫ t in (0 : ℝ)..T, Real.exp (-2 * u) * ((T * euclideanCubicDet u) ^ 2 *
        ‖deriv (euclideanCubicByU T x₀ v₀ xT vT u) t - (1 / T) • (xT - x₀)‖ ^ 2)) =
      ∫ t in (0 : ℝ)..T, ((‖D₀‖ ^ 2 + (u ^ 2 / 2) * Real.exp (-u) * inner ℝ P M) +
        (u * Real.exp (-u) * inner ℝ D₀ P) * Real.exp (u * t / T) +
        (u * inner ℝ D₀ M) * Real.exp (-u * t / T) +
        ((u ^ 2 / 4) * Real.exp (-2 * u) * ‖P‖ ^ 2) * Real.exp (2 * u * t / T) +
        ((u ^ 2 / 4) * ‖M‖ ^ 2) * Real.exp (-2 * u * t / T)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hpt : (Real.exp (-u) * (T * euclideanCubicDet u)) •
        (deriv (euclideanCubicByU T x₀ v₀ xT vT u) t - (1 / T) • (xT - x₀)) =
        D₀ + ((u / 2) * Real.exp (-u) * Real.exp (u * t / T)) • P +
          ((u / 2) * Real.exp (-(u * t / T))) • M := by
      rw [euclideanCubicByU_deriv_eq, show xT - x₀ = T • v₀ + b₁ by dsimp [b₁]; abel,
        smul_add (1 / T) (T • v₀) b₁, ← mul_smul (1 / T) T v₀, one_div_mul_cancel hT.ne',
        one_smul, ← mul_smul, smul_sub, ← mul_smul]
      dsimp only [D₀, P, M, cubicD0, cubicP, cubicM, b₁, b₂]
      generalize hb₁_eq : xT - x₀ - T • v₀ = w₁
      have hdet : euclideanCubicDet u ≠ 0 := (euclideanCubicDet_neg hu).ne
      calc _ =
          (Real.exp (-u) * (T * euclideanCubicDet u) *
            (-((u / T) * (Real.cosh (u * t / T) - 1) *
              ((euclideanCubicDet u)⁻¹ * ((1 - Real.cosh u) * T)) +
             (u / T) * Real.sinh (u * t / T) *
              ((euclideanCubicDet u)⁻¹ * ((Real.sinh u - u) * T))))) • v₀ +
          (Real.exp (-u) * (T * euclideanCubicDet u) *
            ((u / T) * (Real.cosh (u * t / T) - 1) *
              ((euclideanCubicDet u)⁻¹ * ((1 - Real.cosh u) * T)) +
             (u / T) * Real.sinh (u * t / T) *
              ((euclideanCubicDet u)⁻¹ * ((Real.sinh u - u) * T)))) • vT +
          (Real.exp (-u) * (T * euclideanCubicDet u) *
            ((u / T) * (Real.cosh (u * t / T) - 1) *
              ((euclideanCubicDet u)⁻¹ * (u * Real.sinh u)) +
             (u / T) * Real.sinh (u * t / T) *
              ((euclideanCubicDet u)⁻¹ * (u * (1 - Real.cosh u))) - 1 / T)) • w₁ := by
            module
        _ =
          (-2 * u * (Real.cosh u - 1) * Real.exp (-u) +
            (u / 2) * Real.exp (-u) * Real.exp (u * t / T) * (u * (1 - Real.exp (-u))) +
            (u / 2) * Real.exp (-(u * t / T)) * (u * (1 - Real.exp (-u)))) • w₁ +
          (u * (Real.cosh u - 1) * Real.exp (-u) +
            (u / 2) * Real.exp (-u) * Real.exp (u * t / T) * (1 - u - Real.exp (-u)) +
            (u / 2) * Real.exp (-(u * t / T)) * ((1 + u) * Real.exp (-u) - 1)) •
            (T • (vT - v₀)) := by
            have hc1 :
                Real.exp (-u) * (T * euclideanCubicDet u) *
                  ((u / T) * (Real.cosh (u * t / T) - 1) *
                    ((euclideanCubicDet u)⁻¹ * (u * Real.sinh u)) +
                   (u / T) * Real.sinh (u * t / T) *
                    ((euclideanCubicDet u)⁻¹ * (u * (1 - Real.cosh u))) - 1 / T) =
                -2 * u * (Real.cosh u - 1) * Real.exp (-u) +
                  (u / 2) * Real.exp (-u) * Real.exp (u * t / T) * (u * (1 - Real.exp (-u))) +
                  (u / 2) * Real.exp (-(u * t / T)) * (u * (1 - Real.exp (-u))) := by
              field_simp [hT.ne', hdet]; unfold euclideanCubicDet euclideanCubicDetTilde
              simp only [Real.cosh_eq, Real.sinh_eq]
              linear_combination (u ^ 2 * Real.exp (-(u * t / T))) * exp_mul_exp_neg u
            have hc2 :
                Real.exp (-u) * (T * euclideanCubicDet u) *
                  ((u / T) * (Real.cosh (u * t / T) - 1) *
                    ((euclideanCubicDet u)⁻¹ * ((1 - Real.cosh u) * T)) +
                   (u / T) * Real.sinh (u * t / T) *
                    ((euclideanCubicDet u)⁻¹ * ((Real.sinh u - u) * T))) =
                T * (u * (Real.cosh u - 1) * Real.exp (-u) +
                  (u / 2) * Real.exp (-u) * Real.exp (u * t / T) * (1 - u - Real.exp (-u)) +
                  (u / 2) * Real.exp (-(u * t / T)) * ((1 + u) * Real.exp (-u) - 1)) := by
              field_simp [hT.ne', hdet]; simp only [Real.cosh_eq, Real.sinh_eq]
              linear_combination (-Real.exp (-(u * t / T))) * exp_mul_exp_neg u
            have hc0 :
                Real.exp (-u) * (T * euclideanCubicDet u) *
                  (-((u / T) * (Real.cosh (u * t / T) - 1) *
                    ((euclideanCubicDet u)⁻¹ * ((1 - Real.cosh u) * T)) +
                   (u / T) * Real.sinh (u * t / T) *
                    ((euclideanCubicDet u)⁻¹ * ((Real.sinh u - u) * T)))) =
                -T * (u * (Real.cosh u - 1) * Real.exp (-u) +
                  (u / 2) * Real.exp (-u) * Real.exp (u * t / T) * (1 - u - Real.exp (-u)) +
                  (u / 2) * Real.exp (-(u * t / T)) * ((1 + u) * Real.exp (-u) - 1)) := by
              linear_combination -hc2
            rw [hc0, hc2, hc1]; module
        _ = _ := by module
    have he_sq : ∀ a : ℝ, Real.exp a ^ 2 = Real.exp (2 * a) := fun a ↦ by
      rw [sq, ← Real.exp_add, two_mul]
    rw [← mul_assoc, show Real.exp (-2 * u) * (T * euclideanCubicDet u) ^ 2 =
        ‖Real.exp (-u) * (T * euclideanCubicDet u)‖ ^ 2 by
          rw [Real.norm_eq_abs, sq_abs, mul_pow, ← exp_neg_sq]; ring,
      ← mul_pow, ← norm_smul, hpt, norm_add_sq_real _ _, norm_add_sq_real D₀ _,
      inner_add_left D₀ _ _, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial]
    rw [mul_pow, mul_pow, mul_pow, he_sq, he_sq, he_sq, show 2 * -u = -2 * u by ring,
      show 2 * (u * t / T) = 2 * u * t / T by ring, show 2 * -(u * t / T) = -2 * u * t / T by ring]
    linear_combination (u ^ 2 / 2 * Real.exp (-u) * inner ℝ P M) * exp_mul_exp_neg (u * t / T) +
      (u * inner ℝ D₀ M) * (by congr 1; ring : Real.exp (-(u * t / T)) = Real.exp (-u * t / T))
  have hic : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 T :=
    fun _ hg ↦ hg.intervalIntegrable 0 T
  rw [hcongr]
  repeat rw [intervalIntegral.integral_add (hic _ (by fun_prop)) (hic _ (by fun_prop))]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  repeat rw [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul_div hT.ne' hu.ne', integral_exp_mul_div hT.ne' (neg_ne_zero.mpr hu.ne'),
    integral_exp_mul_div hT.ne' (mul_ne_zero two_ne_zero hu.ne'),
    integral_exp_mul_div hT.ne' (mul_ne_zero (by norm_num) hu.ne')]
  dsimp only [cubicNum]; simp only [real_inner_self_eq_norm_sq]
  have hterm1 : u * Real.exp (-u) * inner ℝ D₀ P * (T / u * (Real.exp u - 1)) =
      T * ((1 - Real.exp (-u)) * inner ℝ D₀ P) := by
    calc _ = T * (inner ℝ D₀ P * (Real.exp u * Real.exp (-u) - Real.exp (-u))) := by
          field_simp [hu.ne']
      _ = T * ((1 - Real.exp (-u)) * inner ℝ D₀ P) := by rw [exp_mul_exp_neg]; ring
  have hterm2 : u ^ 2 / 4 * Real.exp (-2 * u) * ‖P‖ ^ 2 *
      (T / (2 * u) * (Real.exp (2 * u) - 1)) =
      T * ((u / 8) * (1 - Real.exp (-2 * u)) * ‖P‖ ^ 2) := by
    calc _ = T * ((u / 8) * ‖P‖ ^ 2 *
          (Real.exp (2 * u) * Real.exp (-2 * u) - Real.exp (-2 * u))) := by
          field_simp [hu.ne']; ring
      _ = T * ((u / 8) * (1 - Real.exp (-2 * u)) * ‖P‖ ^ 2) := by rw [exp_mul_exp_neg2]; ring
  have hterm3 : u * inner ℝ D₀ M * (T / (-u) * (Real.exp (-u) - 1)) =
      T * ((1 - Real.exp (-u)) * inner ℝ D₀ M) := by
    field_simp [hu.ne']; ring
  have hterm4 : u ^ 2 / 4 * ‖M‖ ^ 2 * (T / (-2 * u) * (Real.exp (-2 * u) - 1)) =
      T * ((u / 8) * (1 - Real.exp (-2 * u)) * ‖M‖ ^ 2) := by
    field_simp [hu.ne']; ring
  rw [hterm1, hterm2, hterm3, hterm4]; dsimp only [D₀, P, M, b₁, b₂]; ring

private theorem euclideanCubic_D_asymp (T : ℝ) :
    ∃ KD : ℝ, 0 ≤ KD ∧ ∀ u ≥ 1,
      |Real.exp (-2 * u) * (T * euclideanCubicDet u) ^ 2 - (T ^ 2 / 4) * u ^ 4| ≤ KD * u ^ 3 ∧
      |deriv (fun r ↦ Real.exp (-2 * r) * (T * euclideanCubicDet r) ^ 2) u -
          T ^ 2 * u ^ 3| ≤ KD * u ^ 2 := by
  refine ⟨200 * T ^ 2, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨⟨hmu0, _⟩, ⟨hem2, _⟩, hu1_mu, hu2_mu2, hu_mu2⟩ := exp_neg_unit_bounds hu
  have hu0 : 0 ≤ u := by linarith
  let f : ℝ → ℝ := fun r ↦ Real.exp (-r) * euclideanCubicDet r
  let f' : ℝ → ℝ := fun r ↦
    -r + 1 + (2 * r - 2) * Real.exp (-r) + (1 - r - r ^ 2) * Real.exp (-2 * r)
  have hf_d : HasDerivAt f (f' u) u := by
    have hem : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    have hdet_d : HasDerivAt euclideanCubicDet (2 * Real.cosh u - 2 - u ^ 2 * Real.cosh u) u := by
      unfold euclideanCubicDet euclideanCubicDetTilde
      exact ((hasDerivAt_id' u).mul (((Real.hasDerivAt_cosh u).const_mul 2).sub
        (hasDerivAt_const u (2 : ℝ)) |>.sub
          ((hasDerivAt_id' u).mul (Real.hasDerivAt_sinh u)))).congr_deriv (by dsimp; ring)
    refine (hem.mul hdet_d).congr_deriv ?_; dsimp [f']
    unfold euclideanCubicDet euclideanCubicDetTilde; rw [Real.cosh_eq, Real.sinh_eq, ← exp_neg_sq]
    linear_combination (1 - u) * exp_mul_exp_neg u
  have hfn : (fun r ↦ Real.exp (-2 * r) * (T * euclideanCubicDet r) ^ 2) =
      fun r ↦ T ^ 2 * f r ^ 2 := funext fun r ↦ by dsimp [f]; rw [mul_pow, ← exp_neg_sq]; ring
  have hdD : HasDerivAt (fun r ↦ Real.exp (-2 * r) * (T * euclideanCubicDet r) ^ 2)
      (2 * T ^ 2 * f u * f' u) u := by
    rw [hfn]; exact ((hf_d.pow 2).const_mul (T ^ 2)).congr_deriv (by ring)
  let r₀ := f u - (-(u ^ 2 / 2) + u); let r₁ := f' u - (-u + 1)
  have hr₀_eq : r₀ = -2 * (u * Real.exp (-u)) + u * Real.exp (-2 * u) +
      (1 / 2) * (u ^ 2 * Real.exp (-2 * u)) := by
    dsimp [r₀, f]; unfold euclideanCubicDet euclideanCubicDetTilde; rw [Real.cosh_eq, Real.sinh_eq]
    linear_combination (u - u ^ 2 / 2) * exp_mul_exp_neg u + (u + u ^ 2 / 2) * exp_neg_sq u
  have hr₁_eq : r₁ = 2 * (u * Real.exp (-u)) - 2 * Real.exp (-u) +
      Real.exp (-2 * u) - u * Real.exp (-2 * u) - u ^ 2 * Real.exp (-2 * u) := by
    dsimp [r₁, f']; ring
  have hn1 : 0 ≤ u * Real.exp (-u) := mul_nonneg hu0 hmu0
  have hn2 : 0 ≤ u * Real.exp (-2 * u) := mul_nonneg hu0 hem2
  have hn3 : 0 ≤ u ^ 2 * Real.exp (-2 * u) := mul_nonneg (sq_nonneg u) hem2
  have hr₀ : |r₀| ≤ 4 := by rw [hr₀_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  have hr₁ : |r₁| ≤ 7 := by rw [hr₁_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  have hp : |-(u ^ 2 / 2) + u| ≤ 2 * u ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have hp' : |-u + 1| ≤ 2 * u := by rw [abs_le]; constructor <;> linarith
  have h1 : 1 ≤ u ^ 2 := one_le_pow₀ hu; have hu12 : u ≤ u ^ 2 := by nlinarith
  have hu23 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by omega)
  rw [abs_le] at hr₀ hr₁ hp hp'; refine ⟨?_, ?_⟩
  · rw [congrFun hfn u, abs_le, show f u = -(u ^ 2 / 2) + u + r₀ by dsimp [r₀]; ring]
    have hlin : |2 * (-(u ^ 2 / 2) + u) + r₀| ≤ 8 * u ^ 2 :=
      abs_le.mpr ⟨by linarith [h1], by linarith [h1]⟩
    have hsq_b : |(2 * (-(u ^ 2 / 2) + u) + r₀) * r₀| ≤ 32 * u ^ 2 :=
      (abs_mul _ _).trans_le ((mul_le_mul hlin (abs_le.mpr hr₀) (abs_nonneg _)
        (by positivity)).trans (by linarith [h1]))
    rw [abs_le] at hsq_b
    rw [show T ^ 2 * (-(u ^ 2 / 2) + u + r₀) ^ 2 - (T ^ 2 / 4) * u ^ 4 =
        T ^ 2 * (-u ^ 3 + u ^ 2 + (2 * (-(u ^ 2 / 2) + u) + r₀) * r₀) by ring,
      show -(200 * T ^ 2 * u ^ 3) = T ^ 2 * (-(200 * u ^ 3)) by ring,
      show 200 * T ^ 2 * u ^ 3 = T ^ 2 * (200 * u ^ 3) by ring]
    have h0 : (0 : ℝ) ≤ u ^ 3 := by positivity
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg T),
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg T)⟩
  · rw [hdD.deriv, abs_le, show f u = -(u ^ 2 / 2) + u + r₀ by dsimp [r₀]; ring,
      show f' u = -u + 1 + r₁ by dsimp [r₁]; ring]
    have hprod_b : |(-(u ^ 2 / 2) + u) * r₁ + r₀ * (-u + 1) + r₀ * r₁| ≤ 50 * u ^ 2 := by
      have b1 := mul_le_mul (abs_le.mpr hp) (abs_le.mpr hr₁) (abs_nonneg _) (by positivity)
      have b2 := mul_le_mul (abs_le.mpr hr₀) (abs_le.mpr hp') (abs_nonneg _) (by positivity)
      have b3 := mul_le_mul (abs_le.mpr hr₀) (abs_le.mpr hr₁) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at b1 b2 b3; rw [abs_le] at b1 b2 b3; rw [abs_le]; constructor <;> linarith
    rw [abs_le] at hprod_b
    rw [show 2 * T ^ 2 * (-(u ^ 2 / 2) + u + r₀) * (-u + 1 + r₁) - T ^ 2 * u ^ 3 =
        T ^ 2 * (-3 * u ^ 2 + 2 * u + 2 * ((-(u ^ 2 / 2) + u) * r₁ + r₀ * (-u + 1) + r₀ * r₁)) by
          ring, show -(200 * T ^ 2 * u ^ 2) = T ^ 2 * (-(200 * u ^ 2)) by ring,
      show 200 * T ^ 2 * u ^ 2 = T ^ 2 * (200 * u ^ 2) by ring]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ u ^ 2 by positivity, hu12])
        (sq_nonneg T),
      mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ u ^ 2 by positivity, hu12])
        (sq_nonneg T)⟩

private theorem asymp_diag_quad_bounds {u B : ℝ} (hu : 1 ≤ u) (hB : 0 ≤ B) {v r r' F F' : E}
    (hF : F = u • v + r) (hF' : F' = v + r') (hv : ‖v‖ ≤ B) (hr : ‖r‖ ≤ B)
    (hr' : ‖r'‖ ≤ 2 * (u * Real.exp (-u)) * B) :
    |(u / 8) * (1 - Real.exp (-2 * u)) * inner ℝ F F - (1 / 8) * ‖v‖ ^ 2 * u ^ 3| ≤
        4 * (B ^ 2 * u ^ 2) ∧
      |((1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u)) * inner ℝ F F +
          (u / 8) * (1 - Real.exp (-2 * u)) * (2 * inner ℝ F' F) -
          (3 / 8) * ‖v‖ ^ 2 * u ^ 2| ≤ 25 * (B ^ 2 * u) := by
  obtain ⟨⟨hmu0, _⟩, hem2, _, hu2_mu2, hu_mu2⟩ := exp_neg_unit_bounds hu
  have hu0 : 0 ≤ u := by linarith
  have hr'B : ‖r'‖ ≤ 2 * B := hr'.trans (by nlinarith [mul_nonneg hu0 hmu0])
  have huv : ‖u • v‖ ≤ u * B := by rw [norm_smul_of_nonneg hu0]; gcongr
  have bFF : |inner ℝ F F - u ^ 2 * ‖v‖ ^ 2| ≤ 3 * B ^ 2 * u := by
    rw [hF, ← (by rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring :
        inner ℝ (u • v) (u • v) = u ^ 2 * ‖v‖ ^ 2),
      show inner ℝ (u • v + r) (u • v + r) - inner ℝ (u • v) (u • v) =
        inner ℝ (u • v) r + inner ℝ r (u • v) + inner ℝ r r by
          rw [inner_add_left, inner_add_right, inner_add_right]; ring]
    have h1 := (abs_real_inner_le_norm (u • v) r).trans
      (mul_le_mul huv hr (norm_nonneg r) (by positivity))
    have h2 := (abs_real_inner_le_norm r (u • v)).trans (mul_le_mul hr huv (norm_nonneg _) hB)
    have h3 := (abs_real_inner_le_norm r r).trans (mul_le_mul hr hr (norm_nonneg r) hB)
    have htri := (abs_add_le (inner ℝ (u • v) r + inner ℝ r (u • v)) (inner ℝ r r)).trans
      (add_le_add (abs_add_le (inner ℝ (u • v) r) (inner ℝ r (u • v))) le_rfl)
    calc _ ≤ u * B * B + B * (u * B) + B * B := by linarith
      _ ≤ (2 * u + u) * B ^ 2 := by nlinarith [sq_nonneg B]
      _ = 3 * B ^ 2 * u := by ring
  have bFF' : |inner ℝ F' F - u * ‖v‖ ^ 2| ≤ 51 * B ^ 2 := by
    rw [hF', hF, ← (by rw [inner_smul_right, real_inner_self_eq_norm_sq] :
        inner ℝ v (u • v) = u * ‖v‖ ^ 2), show inner ℝ (v + r') (u • v + r) - inner ℝ v (u • v) =
        inner ℝ v r + inner ℝ r' (u • v) + inner ℝ r' r by
          rw [inner_add_left, inner_add_right, inner_add_right]; ring]
    have h1 := (abs_real_inner_le_norm v r).trans (mul_le_mul hv hr (norm_nonneg r) hB)
    have h2 : |inner ℝ r' (u • v)| ≤ 48 * B ^ 2 :=
      ((abs_real_inner_le_norm r' (u • v)).trans (mul_le_mul hr' huv (norm_nonneg _)
        (by positivity))).trans ((by ring : 2 * (u * Real.exp (-u)) * B * (u * B) =
          2 * B ^ 2 * (u ^ 2 * Real.exp (-u))).le.trans ((mul_le_mul_of_nonneg_left
          (pow_mul_exp_neg_le (k := 2) hu (by omega)) (by positivity)).trans_eq (by ring)))
    have h3 := (abs_real_inner_le_norm r' r).trans
      (mul_le_mul hr'B hr (norm_nonneg r) (by positivity))
    have htri := (abs_add_le (inner ℝ v r + inner ℝ r' (u • v)) (inner ℝ r' r)).trans
      (add_le_add (abs_add_le (inner ℝ v r) (inner ℝ r' (u • v))) le_rfl)
    linarith [show B * B + 48 * B ^ 2 + 2 * B * B = 51 * B ^ 2 by ring]
  have hvsq : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hu_le_u2 : u ≤ u ^ 2 := by nlinarith
  rw [abs_le] at bFF bFF'; refine ⟨?_, ?_⟩
  · have ha : |(u / 8) * (1 - Real.exp (-2 * u)) * (inner ℝ F F - u ^ 2 * ‖v‖ ^ 2)| ≤
        B ^ 2 * u ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.mpr hem2.2)]
      have hfac : (u / 8) * (1 - Real.exp (-2 * u)) ≤ u / 8 := by nlinarith [hem2.1]
      exact (mul_le_mul hfac (abs_le.mpr bFF) (abs_nonneg _) (by positivity)).trans
        (by nlinarith [sq_nonneg B, hu_le_u2])
    have hb : (1 / 8) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 ≤ 3 * (B ^ 2 * u ^ 2) := by
      have h1 : (1 / 8) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 ≤ 3 * B ^ 2 := by
        nlinarith [pow_mul_exp_neg2_le (k := 3) hu le_rfl, hvsq, sq_nonneg B, sq_nonneg ‖v‖]
      nlinarith [one_le_pow₀ (n := 2) hu, sq_nonneg B]
    rw [abs_le] at ha; rw [abs_le]
    rw [show (u / 8) * (1 - Real.exp (-2 * u)) * inner ℝ F F - (1 / 8) * ‖v‖ ^ 2 * u ^ 3 =
      (u / 8) * (1 - Real.exp (-2 * u)) * (inner ℝ F F - u ^ 2 * ‖v‖ ^ 2) -
        (1 / 8) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 by ring]
    have h0 : 0 ≤ (1 / 8) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 := by positivity
    constructor <;> linarith
  · have hcoeff_nn : 0 ≤ (1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u) := by
      linarith [hem2.1, hem2.2, mul_nonneg hu0 hem2.1]
    have hcoeff_le : (1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u) ≤ 2 / 3 := by
      linarith [hem2.1, hem2.2, hu_mu2]
    have ha : |((1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u)) *
        (inner ℝ F F - u ^ 2 * ‖v‖ ^ 2)| ≤ 2 * (B ^ 2 * u) := by
      rw [abs_mul, abs_of_nonneg hcoeff_nn]
      exact (mul_le_mul hcoeff_le (abs_le.mpr bFF) (abs_nonneg _)
        (by positivity)).trans (by linarith [show 0 ≤ B ^ 2 * u by positivity])
    have hb : |(u / 4) * (1 - Real.exp (-2 * u)) * (inner ℝ F' F - u * ‖v‖ ^ 2)| ≤
        15 * (B ^ 2 * u) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.mpr hem2.2)]
      have hfac : (u / 4) * (1 - Real.exp (-2 * u)) ≤ u / 4 := by nlinarith [hem2.1]
      have h1 : (u / 4) * (1 - Real.exp (-2 * u)) * |inner ℝ F' F - u * ‖v‖ ^ 2| ≤
          (u / 4) * (51 * B ^ 2) := mul_le_mul hfac (abs_le.mpr bFF') (abs_nonneg _) (by positivity)
      linarith [show 0 ≤ B ^ 2 * u by positivity]
    have hc : (1 / 4) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 ≤ 6 * (B ^ 2 * u) := by
      have h1 : (1 / 4) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 ≤ 6 * B ^ 2 := by
        nlinarith [pow_mul_exp_neg2_le (k := 3) hu le_rfl, hvsq, sq_nonneg B, sq_nonneg ‖v‖]
      nlinarith [sq_nonneg B]
    have hd : (3 / 8) * (u ^ 2 * Real.exp (-2 * u)) * ‖v‖ ^ 2 ≤ B ^ 2 * u :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left hu2_mu2 (by norm_num : (0 : ℝ) ≤ 3 / 8)) hvsq
        (sq_nonneg _) (by positivity)).trans
        (mul_le_of_le_one_left (sq_nonneg B) (by norm_num))).trans
        (le_mul_of_one_le_right (sq_nonneg B) hu)
    rw [abs_le] at ha hb; rw [abs_le]
    rw [show ((1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u)) * inner ℝ F F +
        (u / 8) * (1 - Real.exp (-2 * u)) * (2 * inner ℝ F' F) - (3 / 8) * ‖v‖ ^ 2 * u ^ 2 =
      ((1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u)) *
          (inner ℝ F F - u ^ 2 * ‖v‖ ^ 2) +
        (u / 4) * (1 - Real.exp (-2 * u)) * (inner ℝ F' F - u * ‖v‖ ^ 2) +
        (1 / 4) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 -
        (3 / 8) * (u ^ 2 * Real.exp (-2 * u)) * ‖v‖ ^ 2 by ring]
    constructor <;>
      linarith [show 0 ≤ (1 / 4) * (u ^ 3 * Real.exp (-2 * u)) * ‖v‖ ^ 2 by positivity,
        show 0 ≤ (3 / 8) * (u ^ 2 * Real.exp (-2 * u)) * ‖v‖ ^ 2 by positivity]

private theorem asymp_cross_bounds {u B : ℝ} (hu : 1 ≤ u) {D D' F F' : E}
    (hD : ‖D‖ ≤ 4 * u * B) (hD' : ‖D'‖ ≤ 8 * B) (hF : ‖F‖ ≤ 2 * u * B) (hF' : ‖F'‖ ≤ 2 * B) :
    |(1 - Real.exp (-u)) * inner ℝ D F| ≤ 8 * (B ^ 2 * u ^ 2) ∧
      |Real.exp (-u) * inner ℝ D F + (1 - Real.exp (-u)) * (inner ℝ D' F + inner ℝ D F')| ≤
        220 * (B ^ 2 * u) := by
  obtain ⟨⟨hmu0, hem1⟩, _, _, _, _⟩ := exp_neg_unit_bounds hu
  have hu0 : 0 ≤ u := by linarith
  have hB : 0 ≤ B := by linarith [norm_nonneg D']
  have hDF : |inner ℝ D F| ≤ 8 * (B ^ 2 * u ^ 2) := (abs_real_inner_le_norm D F).trans
    ((mul_le_mul hD hF (norm_nonneg F) (by positivity)).trans_eq (by ring))
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hem1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hmu0)).trans hDF
  · have ha : |Real.exp (-u) * inner ℝ D F| ≤ 192 * (B ^ 2 * u) := by
      rw [abs_mul, abs_of_nonneg hmu0]
      calc Real.exp (-u) * |inner ℝ D F|
          ≤ Real.exp (-u) * (8 * (B ^ 2 * u ^ 2)) := mul_le_mul_of_nonneg_left hDF hmu0
        _ = 8 * B ^ 2 * (u ^ 2 * Real.exp (-u)) := by ring
        _ ≤ 8 * B ^ 2 * 24 := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (k := 2) hu (by omega))
            (by positivity)
        _ = 192 * B ^ 2 := by ring
        _ ≤ 192 * B ^ 2 * u := le_mul_of_one_le_right (by positivity) hu
        _ = 192 * (B ^ 2 * u) := by ring
    have hb : |(1 - Real.exp (-u)) * (inner ℝ D' F + inner ℝ D F')| ≤ 24 * (B ^ 2 * u) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hem1)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
        ((abs_add_le (inner ℝ D' F) (inner ℝ D F')).trans ?_)
      exact (add_le_add
        ((abs_real_inner_le_norm D' F).trans (mul_le_mul hD' hF (norm_nonneg F) (by positivity)))
        ((abs_real_inner_le_norm D F').trans (mul_le_mul hD hF' (norm_nonneg F')
          (by positivity)))).trans_eq (by ring)
    rw [abs_le] at ha hb; rw [abs_le]; constructor <;> linarith

private theorem asymp_pm_prod_bounds {u B : ℝ} (hu : 1 ≤ u) {P M P' M' : E}
    (hP : ‖P‖ ≤ 2 * u * B) (hM : ‖M‖ ≤ 2 * u * B) (hP' : ‖P'‖ ≤ 2 * B) (hM' : ‖M'‖ ≤ 2 * B) :
    |(u ^ 2 / 2) * Real.exp (-u) * inner ℝ P M| ≤ 48 * (B ^ 2 * u ^ 2) ∧
      |((u - u ^ 2 / 2) * Real.exp (-u)) * inner ℝ P M +
          (u ^ 2 / 2) * Real.exp (-u) * (inner ℝ P' M + inner ℝ P M')| ≤ 400 * (B ^ 2 * u) := by
  obtain ⟨⟨hmu0, _⟩, _, _, _, _⟩ := exp_neg_unit_bounds hu
  have hu0 : 0 ≤ u := by linarith
  have hB : 0 ≤ B := by nlinarith [norm_nonneg P]
  have hPM : |inner ℝ P M| ≤ 4 * u ^ 2 * B ^ 2 := (abs_real_inner_le_norm P M).trans
    ((mul_le_mul hP hM (norm_nonneg M) (by positivity)).trans_eq (by ring))
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    calc u ^ 2 / 2 * Real.exp (-u) * |inner ℝ P M|
        ≤ u ^ 2 / 2 * Real.exp (-u) * (4 * u ^ 2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left hPM (by positivity)
      _ = 2 * B ^ 2 * (u ^ 4 * Real.exp (-u)) := by ring
      _ ≤ 2 * B ^ 2 * 24 := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (k := 4) hu le_rfl)
          (by positivity)
      _ = 48 * B ^ 2 := by ring
      _ ≤ 48 * B ^ 2 * u ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 2) hu)
      _ = 48 * (B ^ 2 * u ^ 2) := by ring
  · have hlin_u : |u - u ^ 2 / 2| ≤ u ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    have ha : |((u - u ^ 2 / 2) * Real.exp (-u)) * inner ℝ P M| ≤ 250 * (B ^ 2 * u) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hmu0]
      calc |u - u ^ 2 / 2| * Real.exp (-u) * |inner ℝ P M|
          ≤ u ^ 2 * Real.exp (-u) * (4 * u ^ 2 * B ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hlin_u hmu0) hPM (abs_nonneg _) (by positivity)
        _ = 4 * B ^ 2 * (u ^ 4 * Real.exp (-u)) := by ring
        _ ≤ 4 * B ^ 2 * 24 := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (k := 4) hu le_rfl)
            (by positivity)
        _ = 96 * B ^ 2 := by ring
        _ ≤ 250 * B ^ 2 := by nlinarith [sq_nonneg B]
        _ ≤ 250 * B ^ 2 * u := le_mul_of_one_le_right (by positivity) hu
        _ = 250 * (B ^ 2 * u) := by ring
    have hb : |(u ^ 2 / 2) * Real.exp (-u) * (inner ℝ P' M + inner ℝ P M')| ≤
        150 * (B ^ 2 * u) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hcross : |inner ℝ P' M + inner ℝ P M'| ≤ 8 * u * B ^ 2 :=
        (abs_add_le _ _).trans ((add_le_add
          ((abs_real_inner_le_norm P' M).trans (mul_le_mul hP' hM (norm_nonneg M) (by positivity)))
          ((abs_real_inner_le_norm P M').trans (mul_le_mul hP hM' (norm_nonneg M')
            (by positivity)))).trans_eq (by ring))
      calc u ^ 2 / 2 * Real.exp (-u) * |inner ℝ P' M + inner ℝ P M'|
          ≤ u ^ 2 / 2 * Real.exp (-u) * (8 * u * B ^ 2) :=
            mul_le_mul_of_nonneg_left hcross (by positivity)
        _ = 4 * B ^ 2 * (u ^ 3 * Real.exp (-u)) := by ring
        _ ≤ 4 * B ^ 2 * 24 := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (k := 3) hu (by omega))
            (by positivity)
        _ = 96 * B ^ 2 := by ring
        _ ≤ 150 * B ^ 2 := by nlinarith [sq_nonneg B]
        _ ≤ 150 * B ^ 2 * u := le_mul_of_one_le_right (by positivity) hu
        _ = 150 * (B ^ 2 * u) := by ring
    rw [abs_le] at ha hb; rw [abs_le]; constructor <;> linarith

private theorem euclideanCubic_N_asymp {T : ℝ} (hT : 0 < T) (b₁ b₂ : E) :
    ∃ KN : ℝ, 0 ≤ KN ∧ ∀ u ≥ 1,
      |cubicNum T b₁ b₂ u - (T / 8) * (‖b₁ - b₂‖ ^ 2 + ‖b₁‖ ^ 2) * u ^ 3| ≤ KN * u ^ 2 ∧
      |deriv (cubicNum T b₁ b₂) u - 3 * ((T / 8) * (‖b₁ - b₂‖ ^ 2 + ‖b₁‖ ^ 2)) * u ^ 2| ≤
        KN * u := by
  let d₁ : E := b₁ - b₂; let A : ℝ := (T / 8) * (‖d₁‖ ^ 2 + ‖b₁‖ ^ 2); let B := ‖b₁‖ + ‖b₂‖
  refine ⟨1000 * T * B ^ 2, by positivity, fun u hu ↦ ?_⟩
  change |cubicNum T b₁ b₂ u - A * u ^ 3| ≤ 1000 * T * B ^ 2 * u ^ 2 ∧
    |deriv (cubicNum T b₁ b₂) u - 3 * A * u ^ 2| ≤ 1000 * T * B ^ 2 * u
  obtain ⟨⟨hmu0, hem1⟩, hem2_b, _, _, _⟩ := exp_neg_unit_bounds hu; have hu0 : 0 ≤ u := by linarith
  have hB : 0 ≤ B := by positivity
  have hD₀_simp : ∀ r : ℝ, (Real.cosh r - 1) * Real.exp (-r) =
      1 / 2 - Real.exp (-r) + (1 / 2) * Real.exp (-2 * r) := fun r ↦ by
    rw [Real.cosh_eq]
    linear_combination (1 / 2 : ℝ) * exp_mul_exp_neg r + (1 / 2 : ℝ) * exp_neg_sq r
  let D₀' : E := (-2 * (1 / 2 - Real.exp (-u) + (1 / 2) * Real.exp (-2 * u)) -
      2 * u * (Real.exp (-u) - Real.exp (-2 * u))) • b₁ +
    ((1 / 2 - Real.exp (-u) + (1 / 2) * Real.exp (-2 * u)) +
      u * (Real.exp (-u) - Real.exp (-2 * u))) • b₂
  let P' : E := (1 - Real.exp (-u) + u * Real.exp (-u)) • b₁ + (-1 + Real.exp (-u)) • b₂
  let M' : E := (1 - Real.exp (-u) + u * Real.exp (-u)) • b₁ + (-u * Real.exp (-u)) • b₂
  have hem : ∀ r : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-r)) r := fun r ↦
    ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
  have hem2d : ∀ r : ℝ, HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * r)) r :=
    fun r ↦ ((Real.hasDerivAt_exp (-2 * r)).comp r ((hasDerivAt_id' r).const_mul (-2))).congr_deriv
      (by ring)
  have hD₀_d : HasDerivAt (cubicD0 b₁ b₂) D₀' u := by
    rw [show cubicD0 b₁ b₂ = fun r ↦
        (-2 * r * (1 / 2 - Real.exp (-r) + (1 / 2) * Real.exp (-2 * r))) • b₁ +
        (r * (1 / 2 - Real.exp (-r) + (1 / 2) * Real.exp (-2 * r))) • b₂ from
      funext fun r ↦ by dsimp [cubicD0]; rw [mul_assoc (-2 * r), mul_assoc r, hD₀_simp]]
    have hfac : HasDerivAt (fun r : ℝ ↦ 1 / 2 - Real.exp (-r) + (1 / 2) * Real.exp (-2 * r))
        (Real.exp (-u) - Real.exp (-2 * u)) u :=
      (((hasDerivAt_const u (1 / 2 : ℝ)).sub (hem u)).add ((hem2d u).const_mul (1 / 2))).congr_deriv
        (by ring)
    exact ((((hasDerivAt_id' u).const_mul (-2)).mul hfac).smul_const b₁ |>.add
      (((hasDerivAt_id' u).mul hfac).smul_const b₂)).congr_deriv (by dsimp [D₀']; module)
  have hP_d : HasDerivAt (cubicP b₁ b₂) P' u :=
    (((hasDerivAt_id' u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hem u))).smul_const b₁ |>.add
      ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).sub (hem u)).smul_const
        b₂)).congr_deriv (by dsimp [P']; module)
  have hM_d : HasDerivAt (cubicM b₁ b₂) M' u :=
    (((hasDerivAt_id' u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hem u))).smul_const b₁ |>.add
      (((((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).mul (hem u)).sub
        (hasDerivAt_const u (1 : ℝ))).smul_const b₂)).congr_deriv (by dsimp [M']; module)
  have hN_d : HasDerivAt (cubicNum T b₁ b₂) (T * (2 * inner ℝ D₀' (cubicD0 b₁ b₂ u) +
      (((u - u ^ 2 / 2) * Real.exp (-u)) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
        (u ^ 2 / 2) * Real.exp (-u) *
          (inner ℝ P' (cubicM b₁ b₂ u) + inner ℝ (cubicP b₁ b₂ u) M')) +
      (Real.exp (-u) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
        (1 - Real.exp (-u)) * (inner ℝ D₀' (cubicP b₁ b₂ u) + inner ℝ (cubicD0 b₁ b₂ u) P')) +
      (Real.exp (-u) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
        (1 - Real.exp (-u)) * (inner ℝ D₀' (cubicM b₁ b₂ u) + inner ℝ (cubicD0 b₁ b₂ u) M')) +
      (((1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u)) *
          inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
        (u / 8) * (1 - Real.exp (-2 * u)) * (2 * inner ℝ P' (cubicP b₁ b₂ u))) +
      (((1 / 8) * (1 - Real.exp (-2 * u)) + (u / 4) * Real.exp (-2 * u)) *
          inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u) +
        (u / 8) * (1 - Real.exp (-2 * u)) * (2 * inner ℝ M' (cubicM b₁ b₂ u))))) u := by
    rw [show cubicNum T b₁ b₂ = fun y ↦ T * (inner ℝ (cubicD0 b₁ b₂ y) (cubicD0 b₁ b₂ y) +
        (y * y / 2) * Real.exp (-y) * inner ℝ (cubicP b₁ b₂ y) (cubicM b₁ b₂ y) +
        (1 - Real.exp (-y)) * inner ℝ (cubicD0 b₁ b₂ y) (cubicP b₁ b₂ y) +
        (1 - Real.exp (-y)) * inner ℝ (cubicD0 b₁ b₂ y) (cubicM b₁ b₂ y) +
        (y / 8) * (1 - Real.exp (-2 * y)) * inner ℝ (cubicP b₁ b₂ y) (cubicP b₁ b₂ y) +
        (y / 8) * (1 - Real.exp (-2 * y)) * inner ℝ (cubicM b₁ b₂ y) (cubicM b₁ b₂ y)) from
      funext fun y ↦ by dsimp [cubicNum]; rw [sq]]
    have t1 := (hD₀_d.inner (𝕜 := ℝ) hD₀_d).congr_deriv
      (by rw [real_inner_comm (cubicD0 b₁ b₂ u) D₀'])
    have t2 := ((((hasDerivAt_id' u).mul (hasDerivAt_id' u)).div_const 2).mul (hem u)).mul
      (hP_d.inner (𝕜 := ℝ) hM_d)
    have t3 := ((hasDerivAt_const u (1 : ℝ)).sub (hem u)).mul (hD₀_d.inner (𝕜 := ℝ) hP_d)
    have t4 := ((hasDerivAt_const u (1 : ℝ)).sub (hem u)).mul (hD₀_d.inner (𝕜 := ℝ) hM_d)
    have t5 := (((hasDerivAt_id' u).div_const 8).mul
      ((hasDerivAt_const u (1 : ℝ)).sub (hem2d u))).mul
      ((hP_d.inner (𝕜 := ℝ) hP_d).congr_deriv (by rw [real_inner_comm P' (cubicP b₁ b₂ u)]))
    have t6 := (((hasDerivAt_id' u).div_const 8).mul
      ((hasDerivAt_const u (1 : ℝ)).sub (hem2d u))).mul
      ((hM_d.inner (𝕜 := ℝ) hM_d).congr_deriv (by rw [real_inner_comm M' (cubicM b₁ b₂ u)]))
    exact (((((t1.add t2).add t3).add t4).add t5).add t6).const_mul T |>.congr_deriv (by
      simp only [Pi.mul_apply, Pi.sub_apply, real_inner_comm (cubicD0 b₁ b₂ u) D₀']; ring)
  have hd₁_n : ‖d₁‖ ≤ B := (norm_sub_le b₁ b₂).trans (by dsimp [B]; linarith)
  have hb1_n : ‖b₁‖ ≤ B := by dsimp [B]; linarith [norm_nonneg b₂]
  have hfac_b : |1 / 2 - Real.exp (-u) + 1 / 2 * Real.exp (-2 * u)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hem2_b.1]
  have hD₀_n : ‖cubicD0 b₁ b₂ u‖ ≤ 4 * u * B := by
    dsimp [cubicD0]; rw [mul_assoc (-2 * u), mul_assoc u, hD₀_simp]
    refine (norm_smul_add_smul_le (c := 4 * u) ?_ ?_).trans_eq (by dsimp [B])
    · rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg hu0]
      nlinarith [abs_nonneg (1 / 2 - Real.exp (-u) + 1 / 2 * Real.exp (-2 * u))]
    · rw [abs_mul, abs_of_nonneg hu0]
      nlinarith [abs_nonneg (1 / 2 - Real.exp (-u) + 1 / 2 * Real.exp (-2 * u))]
  have hD₀'_n : ‖D₀'‖ ≤ 8 * B := norm_smul_add_smul_le (c := 8)
    (abs_le.mpr ⟨by linarith [mul_nonneg hu0 hem2_b.1],
      by linarith [mul_nonneg hu0 hmu0, mul_nonneg hu0 hem2_b.1]⟩)
    (abs_le.mpr ⟨by linarith [mul_nonneg hu0 hmu0, mul_nonneg hu0 hem2_b.1],
      by linarith [mul_nonneg hu0 hmu0, mul_nonneg hu0 hem2_b.1]⟩)
  have hP_n : ‖cubicP b₁ b₂ u‖ ≤ 2 * u * B := (norm_smul_add_smul_le (c := 2 * u)
    (by rw [abs_of_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hem1))]; linarith [mul_nonneg hu0 hmu0])
    (by rw [abs_of_nonpos (by linarith)]; linarith)).trans_eq (by ring)
  have hP'_n : ‖P'‖ ≤ 2 * B := norm_smul_add_smul_le (c := 2)
    (by rw [abs_of_nonneg (by linarith [mul_nonneg hu0 hmu0])]; linarith)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hM_n : ‖cubicM b₁ b₂ u‖ ≤ 2 * u * B := (norm_smul_add_smul_le (c := 2 * u)
    (by rw [abs_of_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hem1))]; linarith [mul_nonneg hu0 hmu0])
    (abs_le.mpr ⟨by linarith [mul_nonneg hu0 hmu0],
      by linarith [mul_nonneg hu0 hmu0]⟩)).trans_eq (by ring)
  have hM'_n : ‖M'‖ ≤ 2 * B := norm_smul_add_smul_le (c := 2)
    (by rw [abs_of_nonneg (by linarith [mul_nonneg hu0 hmu0])]; linarith)
    (by rw [abs_of_nonpos (by linarith [mul_nonneg hu0 hmu0])]; linarith)
  let rP : E := (-u * Real.exp (-u)) • b₁ + (1 - Real.exp (-u)) • b₂
  let rP' : E := ((u - 1) * Real.exp (-u)) • b₁ + Real.exp (-u) • b₂
  let rM : E := (-u * Real.exp (-u)) • b₁ + ((1 + u) * Real.exp (-u) - 1) • b₂
  let rM' : E := ((u - 1) * Real.exp (-u)) • b₁ + (-u * Real.exp (-u)) • b₂
  have h_um1 : (u - 1) * Real.exp (-u) = u * Real.exp (-u) - Real.exp (-u) := by ring
  have hrP_n : ‖rP‖ ≤ B := (norm_smul_add_smul_le (c := 1)
    (by rw [abs_of_nonpos (by linarith [mul_nonneg hu0 hmu0])]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)).trans_eq (one_mul B)
  have hrP'_n : ‖rP'‖ ≤ 2 * (u * Real.exp (-u)) * B := norm_smul_add_smul_le
    (by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) hmu0), h_um1]
        linarith [mul_nonneg hu0 hmu0, hmu0])
    (by rw [abs_of_nonneg hmu0]; nlinarith)
  have hrM_n : ‖rM‖ ≤ B := (norm_smul_add_smul_le (c := 1)
    (by rw [abs_of_nonpos (by linarith [mul_nonneg hu0 hmu0])]; linarith)
    (abs_le.mpr ⟨by linarith [mul_nonneg hu0 hmu0],
      by linarith [mul_nonneg hu0 hmu0]⟩)).trans_eq (one_mul B)
  have hrM'_n : ‖rM'‖ ≤ 2 * (u * Real.exp (-u)) * B := norm_smul_add_smul_le
    (by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) hmu0), h_um1]
        linarith [mul_nonneg hu0 hmu0, hmu0])
    (by rw [abs_of_nonpos (by linarith [mul_nonneg hu0 hmu0])]; linarith [mul_nonneg hu0 hmu0])
  obtain ⟨hP_val, hP_der⟩ := asymp_diag_quad_bounds hu hB
    (show cubicP b₁ b₂ u = u • d₁ + rP by dsimp [cubicP, d₁, rP]; module)
    (show P' = d₁ + rP' by dsimp [P', d₁, rP']; module) hd₁_n hrP_n hrP'_n
  obtain ⟨hM_val, hM_der⟩ := asymp_diag_quad_bounds hu hB
    (show cubicM b₁ b₂ u = u • b₁ + rM by dsimp [cubicM, rM]; module)
    (show M' = b₁ + rM' by dsimp [M', rM']; module) hb1_n hrM_n hrM'_n
  obtain ⟨hDP_val, hDP_der⟩ := asymp_cross_bounds hu hD₀_n hD₀'_n hP_n hP'_n
  obtain ⟨hDM_val, hDM_der⟩ := asymp_cross_bounds hu hD₀_n hD₀'_n hM_n hM'_n
  obtain ⟨hPM_val, hPM_der⟩ := asymp_pm_prod_bounds hu hP_n hM_n hP'_n hM'_n
  have h1_val : |inner ℝ (cubicD0 b₁ b₂ u) (cubicD0 b₁ b₂ u)| ≤ 16 * (B ^ 2 * u ^ 2) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hD₀_n hD₀_n (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have h1_der : |2 * inner ℝ D₀' (cubicD0 b₁ b₂ u)| ≤ 64 * (B ^ 2 * u) := by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hD₀'_n hD₀_n (norm_nonneg _) (by positivity))) zero_le_two).trans_eq (by ring)
  rw [abs_le] at hP_val hP_der hM_val hM_der hDP_val hDP_der hDM_val hDM_der
  rw [abs_le] at hPM_val hPM_der h1_val h1_der; have hN_der_eq := hN_d.deriv
  clear hN_d hD₀_d hP_d hM_d hem hem2d hD₀_simp; refine ⟨?_, ?_⟩
  · rw [abs_le, show cubicNum T b₁ b₂ u = T * (inner ℝ (cubicD0 b₁ b₂ u) (cubicD0 b₁ b₂ u) +
        (u ^ 2 / 2) * Real.exp (-u) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
        (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
        (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
        (u / 8) * (1 - Real.exp (-2 * u)) * inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
        (u / 8) * (1 - Real.exp (-2 * u)) * inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u)) from rfl]
    rw [show 1000 * T * B ^ 2 * u ^ 2 = T * (1000 * (B ^ 2 * u ^ 2)) by ring,
      show A * u ^ 3 = T * ((1 / 8) * ‖d₁‖ ^ 2 * u ^ 3 + (1 / 8) * ‖b₁‖ ^ 2 * u ^ 3) by
        dsimp [A]; ring, ← mul_sub, ← mul_neg]
    have hlo : -(1000 * (B ^ 2 * u ^ 2)) ≤ inner ℝ (cubicD0 b₁ b₂ u) (cubicD0 b₁ b₂ u) +
        u ^ 2 / 2 * Real.exp (-u) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
        (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
        (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
        u / 8 * (1 - Real.exp (-2 * u)) * inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
        u / 8 * (1 - Real.exp (-2 * u)) * inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u) -
        (1 / 8 * ‖d₁‖ ^ 2 * u ^ 3 + 1 / 8 * ‖b₁‖ ^ 2 * u ^ 3) := by linarith
    have hhi : inner ℝ (cubicD0 b₁ b₂ u) (cubicD0 b₁ b₂ u) +
        u ^ 2 / 2 * Real.exp (-u) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
        (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
        (1 - Real.exp (-u)) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
        u / 8 * (1 - Real.exp (-2 * u)) * inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
        u / 8 * (1 - Real.exp (-2 * u)) * inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u) -
        (1 / 8 * ‖d₁‖ ^ 2 * u ^ 3 + 1 / 8 * ‖b₁‖ ^ 2 * u ^ 3) ≤ 1000 * (B ^ 2 * u ^ 2) := by
      linarith
    exact ⟨mul_le_mul_of_nonneg_left hlo hT.le, mul_le_mul_of_nonneg_left hhi hT.le⟩
  · rw [hN_der_eq, abs_le]
    rw [show 1000 * T * B ^ 2 * u = T * (1000 * (B ^ 2 * u)) by ring,
      show 3 * A * u ^ 2 = T * ((3 / 8) * ‖d₁‖ ^ 2 * u ^ 2 + (3 / 8) * ‖b₁‖ ^ 2 * u ^ 2) by
        dsimp [A]; ring, ← mul_sub, ← mul_neg]
    have hlo : -(1000 * (B ^ 2 * u)) ≤ 2 * inner ℝ D₀' (cubicD0 b₁ b₂ u) +
        ((u - u ^ 2 / 2) * Real.exp (-u) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
          u ^ 2 / 2 * Real.exp (-u) * (inner ℝ P' (cubicM b₁ b₂ u) + inner ℝ (cubicP b₁ b₂ u) M')) +
        (Real.exp (-u) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
          (1 - Real.exp (-u)) * (inner ℝ D₀' (cubicP b₁ b₂ u) + inner ℝ (cubicD0 b₁ b₂ u) P')) +
        (Real.exp (-u) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
          (1 - Real.exp (-u)) * (inner ℝ D₀' (cubicM b₁ b₂ u) + inner ℝ (cubicD0 b₁ b₂ u) M')) +
        ((1 / 8 * (1 - Real.exp (-2 * u)) + u / 4 * Real.exp (-2 * u)) *
            inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
          u / 8 * (1 - Real.exp (-2 * u)) * (2 * inner ℝ P' (cubicP b₁ b₂ u))) +
        ((1 / 8 * (1 - Real.exp (-2 * u)) + u / 4 * Real.exp (-2 * u)) *
            inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u) +
          u / 8 * (1 - Real.exp (-2 * u)) * (2 * inner ℝ M' (cubicM b₁ b₂ u))) -
        (3 / 8 * ‖d₁‖ ^ 2 * u ^ 2 + 3 / 8 * ‖b₁‖ ^ 2 * u ^ 2) := by linarith
    have hhi : 2 * inner ℝ D₀' (cubicD0 b₁ b₂ u) +
        ((u - u ^ 2 / 2) * Real.exp (-u) * inner ℝ (cubicP b₁ b₂ u) (cubicM b₁ b₂ u) +
          u ^ 2 / 2 * Real.exp (-u) * (inner ℝ P' (cubicM b₁ b₂ u) + inner ℝ (cubicP b₁ b₂ u) M')) +
        (Real.exp (-u) * inner ℝ (cubicD0 b₁ b₂ u) (cubicP b₁ b₂ u) +
          (1 - Real.exp (-u)) * (inner ℝ D₀' (cubicP b₁ b₂ u) + inner ℝ (cubicD0 b₁ b₂ u) P')) +
        (Real.exp (-u) * inner ℝ (cubicD0 b₁ b₂ u) (cubicM b₁ b₂ u) +
          (1 - Real.exp (-u)) * (inner ℝ D₀' (cubicM b₁ b₂ u) + inner ℝ (cubicD0 b₁ b₂ u) M')) +
        ((1 / 8 * (1 - Real.exp (-2 * u)) + u / 4 * Real.exp (-2 * u)) *
            inner ℝ (cubicP b₁ b₂ u) (cubicP b₁ b₂ u) +
          u / 8 * (1 - Real.exp (-2 * u)) * (2 * inner ℝ P' (cubicP b₁ b₂ u))) +
        ((1 / 8 * (1 - Real.exp (-2 * u)) + u / 4 * Real.exp (-2 * u)) *
            inner ℝ (cubicM b₁ b₂ u) (cubicM b₁ b₂ u) +
          u / 8 * (1 - Real.exp (-2 * u)) * (2 * inner ℝ M' (cubicM b₁ b₂ u))) -
        (3 / 8 * ‖d₁‖ ^ 2 * u ^ 2 + 3 / 8 * ‖b₁‖ ^ 2 * u ^ 2) ≤ 1000 * (B ^ 2 * u) := by linarith
    exact ⟨mul_le_mul_of_nonneg_left hlo hT.le, mul_le_mul_of_nonneg_left hhi hT.le⟩

private theorem euclideanCubic_excess_deriv_neg {T : ℝ} (hT : 0 < T)
    {x₀ v₀ xT vT : E} (hb : (xT - x₀ - T • v₀, T • (vT - v₀)) ≠ (0, 0)) :
    ∃ U₀ > 0, ∀ u > U₀, deriv (fun r ↦ ∫ t in (0 : ℝ)..T,
        ‖deriv (euclideanCubicByU T x₀ v₀ xT vT r) t - (1 / T) • (xT - x₀)‖ ^ 2) u < 0 := by
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀); let d₁ : E := b₁ - b₂
  let c₀ : ℝ := ‖d₁‖ ^ 2 + ‖b₁‖ ^ 2
  have hc₀ : 0 < c₀ := by
    by_contra hle; push Not at hle
    have hb1 : b₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖d₁‖]) (sq_nonneg _)))
    have h12 : d₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖b₁‖]) (sq_nonneg _)))
    exact hb (Prod.ext hb1
      (by dsimp [d₁] at h12; rw [hb1, zero_sub, neg_eq_zero] at h12; exact h12))
  let A : ℝ := (T / 8) * c₀; have hA : 0 < A := by positivity
  let D : ℝ → ℝ := fun u ↦ Real.exp (-2 * u) * (T * euclideanCubicDet u) ^ 2
  let N := cubicNum T b₁ b₂
  let g : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..T,
    ‖deriv (euclideanCubicByU T x₀ v₀ xT vT u) t - (1 / T) • (xT - x₀)‖ ^ 2
  have hg_eq : ∀ u > 0, g u = N u / D u := fun u hu ↦ by
    have hDne : D u ≠ 0 := mul_ne_zero (Real.exp_ne_zero _)
      (pow_ne_zero 2 (mul_ne_zero hT.ne' (euclideanCubicDet_neg hu).ne))
    rw [eq_div_iff hDne, mul_comm]; exact excess_energy_closed_form hT x₀ v₀ xT vT hu
  have hD_cd : ContDiff ℝ 2 D := by
    unfold D euclideanCubicDet euclideanCubicDetTilde
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul ((contDiff_const.mul
      (contDiff_id.mul (((contDiff_const (c := (2 : ℝ))).mul Real.contDiff_cosh).sub
        contDiff_const |>.sub (contDiff_id.mul Real.contDiff_sinh)))).pow 2)
  have hD₀_cd : ContDiff ℝ 2 (cubicD0 b₁ b₂) :=
    ((((contDiff_const (c := (-2 : ℝ))).mul contDiff_id).mul
      (Real.contDiff_cosh.sub contDiff_const)).mul
        (Real.contDiff_exp.comp contDiff_neg)).smul contDiff_const |>.add
      (((contDiff_id.mul (Real.contDiff_cosh.sub contDiff_const)).mul
        (Real.contDiff_exp.comp contDiff_neg)).smul contDiff_const)
  have hP_cd : ContDiff ℝ 2 (cubicP b₁ b₂) :=
    (contDiff_id.mul (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))).smul
        contDiff_const |>.add
      (((contDiff_const.sub contDiff_id).sub (Real.contDiff_exp.comp contDiff_neg)).smul
        contDiff_const)
  have hM_cd : ContDiff ℝ 2 (cubicM b₁ b₂) :=
    (contDiff_id.mul (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg))).smul
        contDiff_const |>.add
      ((((contDiff_const.add contDiff_id).mul (Real.contDiff_exp.comp contDiff_neg)).sub
        contDiff_const).smul contDiff_const)
  have hN_cd : ContDiff ℝ 2 N := contDiff_const.mul ((((((hD₀_cd.inner (𝕜 := ℝ) hD₀_cd).add
      ((((contDiff_id.pow 2).div_const 2).mul (Real.contDiff_exp.comp contDiff_neg)).mul
        (hP_cd.inner (𝕜 := ℝ) hM_cd))).add
      ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).mul
        (hD₀_cd.inner (𝕜 := ℝ) hP_cd))).add
      ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).mul
        (hD₀_cd.inner (𝕜 := ℝ) hM_cd))).add
      (((contDiff_id.div_const 8).mul (contDiff_const.sub (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id)))).mul (hP_cd.inner (𝕜 := ℝ) hP_cd))).add
      (((contDiff_id.div_const 8).mul (contDiff_const.sub (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id)))).mul (hM_cd.inner (𝕜 := ℝ) hM_cd)))
  obtain ⟨KD, hKD, hD_b⟩ := euclideanCubic_D_asymp T
  obtain ⟨KN, hKN, hN_b⟩ := euclideanCubic_N_asymp hT b₁ b₂
  let K_err : ℝ := 3 * A * KD + KN * (T ^ 2 / 4 + KD) + A * KD + KN * (T ^ 2 + KD)
  let U₀ : ℝ := max 1 (4 * K_err / (A * T ^ 2) + 2); refine ⟨U₀, by positivity, fun u hu ↦ ?_⟩
  have hu1 : 1 < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hu2 : 4 * K_err / (A * T ^ 2) + 2 < u := lt_of_le_of_lt (le_max_right _ _) hu
  have hupos : 0 < u := by linarith
  have hev : g =ᶠ[𝓝 u] fun r ↦ N r / D r := by
    filter_upwards [Ioi_mem_nhds hupos] with r hr; exact hg_eq r hr
  have hDpos : 0 < D u := mul_pos (Real.exp_pos _)
    (sq_pos_of_ne_zero (mul_ne_zero hT.ne' (euclideanCubicDet_neg hupos).ne))
  rw [hev.deriv_eq]; change deriv (N / D) u < 0
  have hdiv_d := ((hN_cd.differentiable two_ne_zero u).hasDerivAt).div
    ((hD_cd.differentiable two_ne_zero u).hasDerivAt) hDpos.ne'
  rw [hdiv_d.deriv]; refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hDpos)
  obtain ⟨hD0, hD1⟩ := hD_b u hu1.le; obtain ⟨hN0, hN1⟩ := hN_b u hu1.le
  rw [abs_le] at hD0 hD1 hN0 hN1
  have hD_ub : |D u| ≤ (T ^ 2 / 4 + KD) * u ^ 4 := by
    rw [abs_of_nonneg hDpos.le]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1.le (by omega : 3 ≤ 4)) hKD]
  have hD'_ub : |deriv D u| ≤ (T ^ 2 + KD) * u ^ 3 := by
    rw [abs_le]; have : KD * u ^ 2 ≤ KD * u ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1.le (by omega)) hKD
    constructor <;> linarith [show (0 : ℝ) ≤ T ^ 2 * u ^ 3 by positivity]
  have hb1 : (3 * A * u ^ 2) * (D u - (T ^ 2 / 4) * u ^ 4) ≤ 3 * A * KD * u ^ 5 :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hD0) (by positivity)).trans_eq (by ring))
  have hb2 : (deriv N u - 3 * A * u ^ 2) * D u ≤ KN * (T ^ 2 / 4 + KD) * u ^ 5 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr hN1) hD_ub (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have hb3 : -((A * u ^ 3) * (deriv D u - T ^ 2 * u ^ 3)) ≤ A * KD * u ^ 5 :=
    (neg_le_abs _).trans (by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hD1) (by positivity)).trans_eq (by ring))
  have hb4 : -((N u - A * u ^ 3) * deriv D u) ≤ KN * (T ^ 2 + KD) * u ^ 5 :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr hN0) hD'_ub (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have hid : deriv N u * D u - N u * deriv D u = -(1 / 4) * A * T ^ 2 * u ^ 6 +
      ((3 * A * u ^ 2) * (D u - (T ^ 2 / 4) * u ^ 4) + (deriv N u - 3 * A * u ^ 2) * D u -
        (A * u ^ 3) * (deriv D u - T ^ 2 * u ^ 3) - (N u - A * u ^ 3) * deriv D u) := by ring
  have hdom : K_err < (1 / 4) * A * T ^ 2 * u := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < A * T ^ 2)).mp
      (by linarith : 4 * K_err / (A * T ^ 2) < u); linarith
  rw [hid]; calc -(1 / 4) * A * T ^ 2 * u ^ 6 + _
      ≤ -(1 / 4) * A * T ^ 2 * u ^ 6 + K_err * u ^ 5 := by dsimp [K_err]; linarith
    _ = (K_err - (1 / 4) * A * T ^ 2 * u) * u ^ 5 := by ring
    _ < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)

private theorem hasDerivAt_u_fn {T w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt (fun s ↦ Real.sqrt (s / (1 - s)) * T)
      (T / (2 * Real.sqrt (w / (1 - w)) * (1 - w) ^ 2)) w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have h1w_ne : 1 - w ≠ 0 := h1w.ne'; have hs_pos : 0 < w / (1 - w) := div_pos hw0 h1w
  have hq : HasDerivAt (fun r : ℝ ↦ r / (1 - r)) (1 / (1 - w) ^ 2) w := by
    have hd := (hasDerivAt_id' w).div ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w)) h1w_ne
    refine hd.congr_deriv ?_; dsimp; field_simp; ring
  refine ((hq.sqrt hs_pos.ne').mul_const T).congr_deriv ?_; field_simp [hs_pos.ne', h1w_ne]

private theorem euclideanCubic_deriv_excess_eq {T : ℝ} (hT : 0 < T) (x₀ v₀ xT vT : E)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ ∫ t in (0 : ℝ)..T,
      ‖deriv (euclideanCubicByU T x₀ v₀ xT vT r) t - (1 / T) • (xT - x₀)‖ ^ 2)
        (Real.sqrt (w / (1 - w)) * T) = -2 * ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
          ((deriv (fun s ↦ Real.sqrt (s / (1 - s)) * T) w)⁻¹ •
            deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w) := by
  have hw0 : 0 < w := hw.1; have hw1 : w < 1 := hw.2; have h1w : 0 < 1 - w := sub_pos.mpr hw1
  let b₁ := xT - x₀ - T • v₀; let b₂ := T • (vT - v₀)
  let u_fn : ℝ → ℝ := fun s ↦ Real.sqrt (s / (1 - s)) * T; let u₀ := u_fn w
  have hu₀ : 0 < u₀ := mul_pos (Real.sqrt_pos.mpr (div_pos hw0 h1w)) hT
  have hu_deriv := hasDerivAt_u_fn (T := T) hw0 hw1
  have hu_deriv_ne : deriv u_fn w ≠ 0 := by
    rw [hu_deriv.deriv]; have hs_pos : 0 < w / (1 - w) := div_pos hw0 h1w; positivity
  let c₁ : ℝ → E := fun u ↦ (euclideanCubicDet u)⁻¹ •
    ((u * Real.sinh u) • b₁ + (1 - Real.cosh u) • b₂)
  let c₂ : ℝ → E := fun u ↦ (euclideanCubicDet u)⁻¹ •
    ((u * (1 - Real.cosh u)) • b₁ + (Real.sinh u - u) • b₂)
  have hdet_cd : ContDiffOn ℝ 2 euclideanCubicDet (Ioi 0) := by
    unfold euclideanCubicDet euclideanCubicDetTilde
    exact (contDiff_id.mul (((contDiff_const (c := (2 : ℝ))).mul Real.contDiff_cosh).sub
      contDiff_const |>.sub (contDiff_id.mul Real.contDiff_sinh))).contDiffOn
  have hinv_cd : ContDiffOn ℝ 2 (fun u ↦ (euclideanCubicDet u)⁻¹) (Ioi 0) :=
    hdet_cd.inv fun u hu ↦ (euclideanCubicDet_neg hu).ne
  have hc1_cd : ContDiffOn ℝ 2 c₁ (Ioi 0) := hinv_cd.smul
    (((contDiff_id.mul Real.contDiff_sinh).smul contDiff_const).add
      (((contDiff_const (c := (1 : ℝ))).sub Real.contDiff_cosh).smul contDiff_const)).contDiffOn
  have hc2_cd : ContDiffOn ℝ 2 c₂ (Ioi 0) := hinv_cd.smul
    (((contDiff_id.mul ((contDiff_const (c := (1 : ℝ))).sub Real.contDiff_cosh)).smul
      contDiff_const).add ((Real.contDiff_sinh.sub contDiff_id).smul contDiff_const)).contDiffOn
  have hc1 : HasDerivAt c₁ (deriv c₁ u₀) u₀ :=
    (hc1_cd.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu₀) |>.hasDerivAt
  have hc2 : HasDerivAt c₂ (deriv c₂ u₀) u₀ :=
    (hc2_cd.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu₀) |>.hasDerivAt
  let α : ℝ → ℝ → E := fun u t ↦ (-1 / T) • b₁ + ((u / T) * (Real.cosh (u * t / T) - 1)) • c₁ u +
    ((u / T) * Real.sinh (u * t / T)) • c₂ u
  let β : ℝ → ℝ → E := fun u t ↦
    (Real.sinh (u * t / T) - u * t / T) • c₁ u + (Real.cosh (u * t / T) - 1) • c₂ u
  let dβ : ℝ → E := fun t ↦ ((t / T) * (Real.cosh (u₀ * t / T) - 1)) • c₁ u₀ +
    (Real.sinh (u₀ * t / T) - u₀ * t / T) • deriv c₁ u₀ +
    (((t / T) * (Real.sinh (u₀ * t / T))) • c₂ u₀ + (Real.cosh (u₀ * t / T) - 1) • deriv c₂ u₀)
  let dα : ℝ → E := fun t ↦ ((1 / T) * (Real.cosh (u₀ * t / T) - 1) +
        (u₀ / T) * ((t / T) * Real.sinh (u₀ * t / T))) • c₁ u₀ +
      ((u₀ / T) * (Real.cosh (u₀ * t / T) - 1)) • deriv c₁ u₀ +
    (((1 / T) * (Real.sinh (u₀ * t / T)) + (u₀ / T) * ((t / T) * Real.cosh (u₀ * t / T))) • c₂ u₀ +
      ((u₀ / T) * Real.sinh (u₀ * t / T)) • deriv c₂ u₀)
  have h_u_partials : ∀ t : ℝ,
      HasDerivAt (fun r ↦ β r t) (dβ t) u₀ ∧ HasDerivAt (fun r ↦ α r t) (dα t) u₀ := fun t ↦ by
    have hs_u := (Real.hasDerivAt_sinh (u₀ * t / T)).comp u₀ (hasDerivAt_div_mul t T u₀)
    have hc_u := (Real.hasDerivAt_cosh (u₀ * t / T)).comp u₀ (hasDerivAt_div_mul t T u₀)
    have hs1 := hs_u.sub (hasDerivAt_div_mul t T u₀)
    have hc1' := hc_u.sub (hasDerivAt_const u₀ (1 : ℝ))
    have hd_uT := (hasDerivAt_id' u₀).div_const T
    refine ⟨((hs1.smul hc1).add (hc1'.smul hc2)).congr_deriv
        (by dsimp [dβ]; simp only [sub_zero]; module), ?_⟩
    exact (((hasDerivAt_const u₀ ((-1 / T) • b₁)).add ((hd_uT.mul hc1').smul hc1)).add
      ((hd_uT.mul hs_u).smul hc2)).congr_deriv
        (by dsimp [dα]; simp only [zero_add, sub_zero]; module)
  have h_t_partials : ∀ t : ℝ, HasDerivAt (fun r ↦ α u₀ r)
        (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t) t ∧
      HasDerivAt dβ (dα t) t := fun t ↦ by
    have hs_t := (Real.hasDerivAt_sinh (u₀ * t / T)).comp t (hasDerivAt_mul_div u₀ T t)
    have hc_t := (Real.hasDerivAt_cosh (u₀ * t / T)).comp t (hasDerivAt_mul_div u₀ T t)
    have hc1_t := hc_t.sub (hasDerivAt_const t (1 : ℝ))
    have hs1_t := hs_t.sub (hasDerivAt_mul_div u₀ T t); have ht_T := (hasDerivAt_id' t).div_const T
    refine ⟨?_, ?_⟩
    · refine (((hasDerivAt_const t ((-1 / T) • b₁)).add
          ((hc1_t.const_mul (u₀ / T)).smul_const (c₁ u₀))).add
        ((hs_t.const_mul (u₀ / T)).smul_const (c₂ u₀))).congr_deriv ?_
      have hτ : 0 ≤ w / (1 - w) := div_nonneg hw0.le h1w.le
      rw [euclideanCubicInTension_deriv2_eq hτ T x₀ v₀ xT vT t]
      dsimp [euclideanCubicCoeff1, euclideanCubicCoeff2, c₁, c₂, b₁, b₂]
      have hτ_eq : w / (1 - w) = (u₀ / T) ^ 2 := by
        dsimp [u₀, u_fn]; rw [div_pow, mul_pow, Real.sq_sqrt hτ]; field_simp [hT.ne']
      have hst : Real.sqrt (w / (1 - w)) * t = u₀ * t / T := by
        change Real.sqrt (w / (1 - w)) * t = Real.sqrt (w / (1 - w)) * T * t / T
        field_simp [hT.ne']
      rw [hst, show Real.sqrt (w / (1 - w)) * T = u₀ from rfl, hτ_eq]
      simp only [zero_add, sub_zero, smul_smul]; module
    · exact ((((ht_T.mul hc1_t).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).smul_const
          (c₁ u₀)).add (hs1_t.smul_const (deriv c₁ u₀))).add
        ((((ht_T.mul hs_t).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).smul_const
          (c₂ u₀)).add (hc1_t.smul_const (deriv c₂ u₀))) |>.congr_deriv
        (by dsimp [dα]; simp only [sub_zero]; module)
  let Φ : ℝ → ℝ → ℝ := fun u t ↦ inner ℝ (α u t) (α u t)
  have hg_Φ : (fun r ↦ ∫ t in (0 : ℝ)..T,
      ‖deriv (euclideanCubicByU T x₀ v₀ xT vT r) t - (1 / T) • (xT - x₀)‖ ^ 2) =
      fun r ↦ ∫ t in (0 : ℝ)..T, Φ r t := funext fun r ↦ by
    dsimp [Φ]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, euclideanCubicByU_deriv_eq]; congr 1 <;>
    · dsimp [α, c₁, c₂, b₁, b₂]
      have h1T : (1 / T) • (xT - x₀) = v₀ + (1 / T) • (xT - x₀ - T • v₀) := by
        simp only [smul_sub, smul_smul, (by field_simp [hT.ne'] : (1 / T) * T = 1), one_smul]
        module
      rw [h1T]; module
  have hΦ_cd : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioi 0 ×ˢ univ) := by
    have harg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2 / T) (Ioi 0 ×ˢ univ) :=
      ((contDiff_fst.mul contDiff_snd).div_const T).contDiffOn
    have hα_cd : ContDiffOn ℝ 1 (Function.uncurry α) (Ioi 0 ×ˢ univ) :=
      (contDiffOn_const.add (((contDiff_fst.div_const T).contDiffOn.mul
        ((Real.contDiff_cosh.comp_contDiffOn harg).sub contDiffOn_const)).smul
          ((hc1_cd.of_le one_le_two).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1))).add
        (((contDiff_fst.div_const T).contDiffOn.mul (Real.contDiff_sinh.comp_contDiffOn harg)).smul
          ((hc2_cd.of_le one_le_two).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1))
    exact ContDiffOn.inner (𝕜 := ℝ) hα_cd hα_cd
  have hg_hasDeriv : HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..T, Φ r t)
      (∫ t in (0 : ℝ)..T, 2 * inner ℝ (α u₀ t) (dα t)) u₀ := by
    have hsub : ({u₀} : Set ℝ) ×ˢ uIcc 0 T ⊆ Ioi 0 ×ˢ univ := fun p hp ↦ by
      rcases hp with ⟨hp1, _⟩; rw [mem_singleton_iff] at hp1; exact ⟨hp1 ▸ hu₀, trivial⟩
    refine ((TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
      (isOpen_Ioi.prod isOpen_univ) hΦ_cd hsub).2).congr_deriv ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz : (u₀, t) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hu₀, trivial⟩
    have hΦ_fderiv := ((hΦ_cd.differentiableOn one_ne_zero (u₀, t) hz).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)).hasFDerivAt
    have hdir := hΦ_fderiv.comp_hasDerivAt u₀ ((hasDerivAt_id' u₀).prodMk (hasDerivAt_const u₀ t))
    rw [← hdir.deriv]; change deriv (fun x ↦ inner ℝ (α x t) (α x t)) u₀ = _
    rw [((h_u_partials t).2.inner (𝕜 := ℝ) (h_u_partials t).2).deriv, real_inner_comm]; ring
  have hdβ_0 : dβ 0 = 0 := by simp [dβ]
  have hdβ_T : dβ T = 0 := by
    have hβT : ∀ u > 0, β u T = b₁ := fun u hu ↦ by
      dsimp [β, c₁, c₂]; rw [mul_div_cancel_right₀ u hT.ne']; exact cramer_pos hu b₁ b₂
    rw [← (h_u_partials T).1.deriv, (eventuallyEq_of_mem (Ioi_mem_nhds hu₀) hβT).deriv_eq,
      deriv_const]
  have hIBP : (∫ t in (0 : ℝ)..T, inner ℝ (α u₀ t) (dα t)) = -∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t) (dβ t) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ inner ℝ (α u₀ t) (dβ t))
      (f' := fun t ↦
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t) (dβ t) +
          inner ℝ (α u₀ t) (dα t))
      (fun t _ ↦ ((h_t_partials t).1.inner (𝕜 := ℝ) (h_t_partials t).2).congr_deriv (add_comm _ _))
      (Continuous.intervalIntegrable (by
        rw [funext (euclideanCubicInTension_deriv2_eq (div_nonneg hw0.le h1w.le) T x₀ v₀ xT vT)]
        fun_prop) 0 T)
    rw [hdβ_T, hdβ_0, inner_zero_right, inner_zero_right, sub_self] at hFTC
    have hi1 : IntervalIntegrable (fun t ↦
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t) (dβ t))
          volume 0 T := by
      rw [funext (euclideanCubicInTension_deriv2_eq (div_nonneg hw0.le h1w.le) T x₀ v₀ xT vT)]
      exact Continuous.intervalIntegrable (by fun_prop) 0 T
    rw [intervalIntegral.integral_add hi1 (Continuous.intervalIntegrable (by fun_prop) 0 T)] at hFTC
    linarith
  have hxw_deriv : ∀ t : ℝ,
      deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w =
        deriv u_fn w • dβ t := fun t ↦ by
    have hev : (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) =ᶠ[𝓝 w]
        fun s ↦ x₀ + t • v₀ + β (u_fn s) t := by
      filter_upwards [Ioo_mem_nhds hw0 hw1] with s hs
      rw [← euclideanCubicByU_eq_inTension hT x₀ v₀ xT vT t]
      dsimp [euclideanCubicByU, β, c₁, c₂, b₁, b₂]; abel
    have hcomp : HasDerivAt ((fun _ ↦ x₀ + t • v₀) + ((fun r ↦ β r t) ∘ u_fn))
        (deriv u_fn w • dβ t) w := ((hasDerivAt_const w (x₀ + t • v₀)).add
        ((h_u_partials t).1.scomp w (hu_deriv.differentiableAt.hasDerivAt))).congr_deriv
        (by rw [hu_deriv.deriv]; simp)
    rw [hev.deriv_eq]; exact hcomp.deriv
  rw [hg_Φ]; change deriv (fun r ↦ ∫ t in (0 : ℝ)..T, Φ r t) u₀ = _
  rw [hg_hasDeriv.deriv, intervalIntegral.integral_const_mul, hIBP]
  have hcongr : (∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
          ((deriv u_fn w)⁻¹ •
            deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w)) =
      ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t) (dβ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [hxw_deriv t, inv_smul_smul₀ hu_deriv_ne]
  rw [hcongr]; ring

/-- **Remark 2 (`\label{cor_convex_eculidean}`)**: on a real inner product space `E`, for any
time horizon `T > 0` and non-degenerate clamped boundary data `(xT - x₀ - T • v₀, T • (vT - v₀)) ≠
(0, 0)`, there exists `w₀ ∈ (0, 1)` such that for all weights `w ∈ (w₀, 1)` (`τ = w / (1 - w)`),
the weighted-sum convexity integral `∫₀ᵀ ⟪\ddot{x}(t, w), x'(t, w)⟫ dt` is strictly positive. -/
theorem exists_interval_euclideanCubic_convex {T : ℝ} (hT : 0 < T)
    {x₀ v₀ xT vT : E} (hb : (xT - x₀ - T • v₀, T • (vT - v₀)) ≠ (0, 0)) :
    ∃ w₀ ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo w₀ 1, 0 < ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
          (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w) := by
  obtain ⟨U₀, hU₀_pos, hderiv_neg⟩ := euclideanCubic_excess_deriv_neg hT hb
  let w₀ : ℝ := U₀ ^ 2 / (U₀ ^ 2 + T ^ 2); have hw₀_pos : 0 < w₀ := by positivity
  have hw₀_lt1 : w₀ < 1 := by rw [div_lt_one (by positivity)]; linarith [sq_pos_of_pos hT]
  refine ⟨w₀, ⟨hw₀_pos, hw₀_lt1⟩, fun w hw ↦ ?_⟩
  have hw0 : 0 < w := lt_trans hw₀_pos hw.1; have hw1 : w < 1 := hw.2
  have h1w : 0 < 1 - w := sub_pos.mpr hw1; let u_fn : ℝ → ℝ := fun s ↦ Real.sqrt (s / (1 - s)) * T
  have hu_gt_U₀ : U₀ < u_fn w := by
    have hratio : U₀ ^ 2 / T ^ 2 < w / (1 - w) := by
      have h1 : w₀ / (1 - w₀) = U₀ ^ 2 / T ^ 2 := by dsimp [w₀]; field_simp [hT.ne']; ring
      rw [← h1, div_lt_div_iff₀ (sub_pos.mpr hw₀_lt1) h1w]; nlinarith [hw.1]
    have hsqrt : U₀ / T < Real.sqrt (w / (1 - w)) := by
      rw [← Real.sqrt_sq (div_nonneg hU₀_pos.le hT.le), div_pow]
      exact Real.sqrt_lt_sqrt (by positivity) hratio
    dsimp [u_fn]; rwa [div_lt_iff₀ hT] at hsqrt
  have hu_deriv_pos : 0 < deriv u_fn w := by
    rw [(hasDerivAt_u_fn (T := T) hw0 hw1).deriv]
    have hs_pos : 0 < w / (1 - w) := div_pos hw0 h1w; positivity
  have hneg := hderiv_neg (u_fn w) hu_gt_U₀
  rw [euclideanCubic_deriv_excess_eq hT x₀ v₀ xT vT ⟨hw0, hw1⟩] at hneg
  have hpull : (∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
          ((deriv u_fn w)⁻¹ •
            deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w)) =
      (deriv u_fn w)⁻¹ * ∫ t in (0 : ℝ)..T,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) T x₀ v₀ xT vT) t)
          (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) T x₀ v₀ xT vT t) w) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [inner_smul_right]
  rw [hpull] at hneg; exact (mul_pos_iff_of_pos_left (inv_pos.mpr hu_deriv_pos)).mp (by linarith)

end Remark2ConvexInterval

end AppendixAEuclidean

/-- **Example 1 (lines 360--369)** in $\mathbb{E}^3$: with $T = 1$, $x_0 = (0, 0, 0)^T$,
$v_0 = (1, 0, 0)^T$, $x_T = (2, 2, 1)^T$, and $v_T = (0, 1, -1)^T$, the boundary data is
non-degenerate and there exists $w_0 \in (0, 1)$ such that the weighted-sum convexity integral
$\int_0^1 \langle \ddot{x}(t, w), x'(t, w) \rangle\,dt$ is strictly positive on $(w_0, 1)$. -/
theorem example1_euclideanCubic_convex_interval :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let xT : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, 1]
    let vT : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, -1]
    ∃ w₀ ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo w₀ 1, 0 < ∫ t in (0 : ℝ)..1,
        inner ℝ (deriv^[2] (euclideanCubicInTension (w / (1 - w)) 1 x₀ v₀ xT vT) t)
          (deriv (fun s ↦ euclideanCubicInTension (s / (1 - s)) 1 x₀ v₀ xT vT t) w) := by
  dsimp only
  refine exists_interval_euclideanCubic_convex zero_lt_one ?_
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp (Prod.mk.inj h).1) 0
  norm_num at h0

end

end Papers.arxiv_2306_15180
