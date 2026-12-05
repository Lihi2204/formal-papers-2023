module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2305_08613.FrenetCompatibility
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2305_08613.TangentModulus

/-!
# Interaction Generalized Frenet Frame and Reduced Vortex System

This module formalizes the interaction generalized Frenet frame (`n₂ = 0`) and the resulting
three-unknown reduction of the antiparallel vortex filament system from Iakunin and Vega
(`arXiv:2305.08613v2`) under standard Lean axioms, together with genuine smooth local spacetime PDE
counterexamples for the source discrepancies in the generalized Frenet section.

## Main declarations

* `interactionFrameN₁`, `interactionFrameN₂`, `interactionKappa₁`, `interactionKappa₂`,
  `interactionOmega`, `interactionUCoeff`, `interactionVCoeff`, `interactionLambda₃`,
  `isGeneralizedFrenetFrame_interactionFrame`, `interactionVelocity_eq_smul_interactionFrameN₂`.
* `lambda₃_eq_of_n2_zero`, `lambda₃_interactionFrame_eq`, `spatialKappa₁_interactionFrame`,
  `spatialOmega_interactionFrame`: closure formulas for `λ₃`, `κ₁`, and `ω`
  (`\label{eq:lambda_3_interaction}`, `\label{eq:kappa_1_omega}`).
* `deriv_x1_t_interactionFrame_eq`, `kappa₂_interactionFrame_eq`, `deriv_L_t_interactionFrame_eq`,
  `deriv_kappa₂_t_interactionFrame_eq`: reduced three-unknown system for `(x₁, L, κ₂)`
  (`\label{eq:frenet_x1_finite}`–`\label{eq:frenet_kappa2_finite}`).
* `errata_omega_t_counterexample`, `errata_interactionFrame_counterexamples`: smooth local
  spacetime solutions of `SatisfiesAntiparallelVortexPDE 1 1 X` refuting the printed sign/factor
  slips in Section 3.

## Source correspondence

* `frenet.tex` (`arXiv:2305.08613v2`), lines 96–136
  (`\label{eq:lambda_3_interaction}`, direct frame definitions, `\label{eq:kappa_1_omega}`,
  `\label{eq:frenet_x1_finite}`–`\label{eq:frenet_kappa2_finite}`, and the `κ₂` velocity relation).

## Formalization notes

* In `\label{eq:lambda_3_interaction}` (`frenet.tex`, line 98 of `arXiv:2305.08613v2`), the first
  equality holds verbatim, while on the direct interaction frame `N₁ = (T₁ T - e₁) / √(1 - T₁²)`
  one has `L n₁ = -√(L² - x_{1,s}²)`, flipping the sign of the second equality to
  `λ₃ = (v_s / L + ω u) x_{1,s} / √(L² - x_{1,s}²)` (`lambda₃_interactionFrame_eq`).
* In `\label{eq:kappa_1_omega}` (`frenet.tex`, line 113 of `arXiv:2305.08613v2`), both `κ₁` and `ω`
  carry a minus sign on the direct interaction frame:
  `κ₁ = -(x_{1,s} / L)_s / √(L² - x_{1,s}²)` and `ω = -κ₂ x_{1,s} / √(L² - x_{1,s}²)`
  (`spatialKappa₁_interactionFrame`, `spatialOmega_interactionFrame`).
* In `\label{eq:frenet_x1_finite}`, `\label{eq:frenet_L_finite}`, and line 126 (`frenet.tex`,
  lines 117, 118, 126 of `arXiv:2305.08613v2`), substituting `n₁ = -√(L² - x_{1,s}²) / L` yields
  `x_{1,t} = -κ₂ √(L² - x_{1,s}²) / L`,
  `L_t = ε (x₁ / (x₁² + r_c²)) κ₂ √(L² - x_{1,s}²)` (without the extra factor `L`, matching the
  analytical tangent-modulus law `L_t = -ε (x₁ x_{1,t} / (x₁² + r_c²)) L`), and
  `κ₂ = -L x_{1,t} / √(L² - x_{1,s}²)`. All discrepancies are witnessed on a genuine smooth local
  spacetime solution of `SatisfiesAntiparallelVortexPDE 1 1 X` in
  `errata_omega_t_counterexample` and `errata_interactionFrame_counterexamples`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2305_08613

section DirectInteractionFrame

/-- First normal vector `N₁(s) = (T₁(s) T(s) - e₁) / √(1 - T₁(s)²)` of the direct interaction
generalized Frenet frame along a spatial curve `X : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def interactionFrameN₁ (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2))⁻¹ •
    (InnerProductGeometry.curveTangent X s 0 • InnerProductGeometry.curveTangent X s - e₁)

private lemma interactionFrameN₁_def (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionFrameN₁ X s =
      (Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2))⁻¹ •
        (InnerProductGeometry.curveTangent X s 0 • InnerProductGeometry.curveTangent X s - e₁) := by
  rfl

/-- Second normal vector `N₂(s) = (e₁ ∧ T(s)) / √(1 - T₁(s)²)` of the direct interaction
generalized Frenet frame along a spatial curve `X : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def interactionFrameN₂ (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2))⁻¹ •
    vec3Cross e₁ (InnerProductGeometry.curveTangent X s)

lemma interactionFrameN₂_def (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionFrameN₂ X s =
      (Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2))⁻¹ •
        vec3Cross e₁ (InnerProductGeometry.curveTangent X s) := by
  rfl

private lemma curveTangent_zero_sq_le_one (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    InnerProductGeometry.curveTangent X s 0 ^ 2 ≤ 1 := by
  by_cases hreg : deriv X s = 0
  · simp [InnerProductGeometry.curveTangent_def, hreg]
  · have hn : ‖InnerProductGeometry.curveTangent X s‖ ^ 2 = 1 := by
      rw [InnerProductGeometry.norm_curveTangent hreg, one_pow]
    rw [norm_sq_vec3] at hn
    nlinarith [sq_nonneg (InnerProductGeometry.curveTangent X s 1),
      sq_nonneg (InnerProductGeometry.curveTangent X s 2)]

private lemma sub_sq_deriv_zero_nonneg {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : DifferentiableAt ℝ X s) :
    0 ≤ ‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2 := by
  rw [← deriv_vec3_apply hX 0, norm_sq_vec3]
  nlinarith [sq_nonneg (deriv X s 1), sq_nonneg (deriv X s 2)]

/-- Equivalence between `|T₁(s)| < 1` and positivity of `‖X_s(s)‖² - x_{1,s}(s)²` along a
differentiable regular curve. -/
theorem abs_curveTangent_zero_lt_one_iff {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : DifferentiableAt ℝ X s) (hreg : deriv X s ≠ 0) :
    |InnerProductGeometry.curveTangent X s 0| < 1 ↔
      0 < ‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2 := by
  have hL : 0 < ‖deriv X s‖ := norm_pos_iff.mpr hreg
  have hT0 : InnerProductGeometry.curveTangent X s 0 =
      deriv (fun q ↦ X q 0) s / ‖deriv X s‖ := by
    rw [InnerProductGeometry.curveTangent_def, PiLp.smul_apply, smul_eq_mul,
      deriv_vec3_apply hX 0, inv_mul_eq_div]
  rw [hT0, ← sq_lt_one_iff_abs_lt_one, div_pow, div_lt_one (pow_pos hL 2)]
  exact sub_pos.symm

/-- Along a differentiable curve, regularity together with non-collinearity `|T₁(s)| < 1` is
equivalent to `0 < ‖X_s(s)‖² - x_{1,s}(s)²`. -/
theorem deriv_ne_zero_and_abs_curveTangent_zero_lt_one_iff {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hX : DifferentiableAt ℝ X s) :
    deriv X s ≠ 0 ∧ |InnerProductGeometry.curveTangent X s 0| < 1 ↔
      0 < ‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2 := by
  constructor
  · rintro ⟨hreg, hT⟩
    exact (abs_curveTangent_zero_lt_one_iff hX hreg).mp hT
  · intro hpos
    have hL2 : 0 < ‖deriv X s‖ ^ 2 := by
      nlinarith [sq_nonneg (deriv (fun q ↦ X q 0) s)]
    have hreg : deriv X s ≠ 0 := by
      intro h0
      simp [h0] at hL2
    exact ⟨hreg, (abs_curveTangent_zero_lt_one_iff hX hreg).mpr hpos⟩

/-- The first coordinate `n₂` of `interactionFrameN₂` vanishes identically. -/
@[simp]
theorem interactionFrameN₂_apply_zero (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionFrameN₂ X s 0 = 0 := by
  simp [interactionFrameN₂_def]

/-- The first coordinate `n₁` of `interactionFrameN₁` equals `-√(1 - T₁(s)²)`. -/
@[simp]
theorem interactionFrameN₁_apply_zero (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionFrameN₁ X s 0 = -Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2) := by
  have hnonneg : 0 ≤ 1 - InnerProductGeometry.curveTangent X s 0 ^ 2 :=
    sub_nonneg.mpr (curveTangent_zero_sq_le_one X s)
  rw [interactionFrameN₁_def, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, e₁_apply_zero]
  have hsq : InnerProductGeometry.curveTangent X s 0 * InnerProductGeometry.curveTangent X s 0 - 1 =
      -(Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hnonneg]
    ring
  rw [hsq]
  by_cases hs : Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2) = 0
  · simp [hs]
  · field_simp [hs]

/-- Along a differentiable regular curve, `n₁(s) = -√(‖X_s(s)‖² - x_{1,s}(s)²) / ‖X_s(s)‖`. -/
theorem interactionFrameN₁_apply_zero_eq_div {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : DifferentiableAt ℝ X s) (hreg : deriv X s ≠ 0) :
    interactionFrameN₁ X s 0 =
      -Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) / ‖deriv X s‖ := by
  have hL : 0 < ‖deriv X s‖ := norm_pos_iff.mpr hreg
  have hT0 : InnerProductGeometry.curveTangent X s 0 =
      deriv (fun q ↦ X q 0) s / ‖deriv X s‖ := by
    rw [InnerProductGeometry.curveTangent_def, PiLp.smul_apply, smul_eq_mul,
      deriv_vec3_apply hX 0, inv_mul_eq_div]
  have hdiff : 1 - InnerProductGeometry.curveTangent X s 0 ^ 2 =
      (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) / ‖deriv X s‖ ^ 2 := by
    rw [hT0, div_pow]
    field_simp [hL.ne']
  rw [interactionFrameN₁_apply_zero, hdiff, Real.sqrt_div (sub_sq_deriv_zero_nonneg hX),
    Real.sqrt_sq hL.le, neg_div]

/-- Along a differentiable curve, `‖X_s(s)‖ * n₁(s) = -√(‖X_s(s)‖² - x_{1,s}(s)²)`. -/
theorem norm_deriv_mul_interactionFrameN₁_apply_zero {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : DifferentiableAt ℝ X s) :
    ‖deriv X s‖ * interactionFrameN₁ X s 0 =
      -Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) := by
  by_cases hreg : deriv X s = 0
  · have hx0 : deriv (fun q ↦ X q 0) s = 0 := by
      rw [← deriv_vec3_apply hX 0, hreg, PiLp.zero_apply]
    simp [hreg, hx0]
  · rw [interactionFrameN₁_apply_zero_eq_div hX hreg]
    have hL : ‖deriv X s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    field_simp [hL]

/-- Whenever `X_s(s) ≠ 0` and `|T₁(s)| < 1`, `(T, interactionFrameN₁ X, interactionFrameN₂ X)` is a
positively oriented orthonormal generalized Frenet frame at `s`. -/
theorem isGeneralizedFrenetFrame_interactionFrame {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hreg : deriv X s ≠ 0) (hT₁ : |InnerProductGeometry.curveTangent X s 0| < 1) :
    IsGeneralizedFrenetFrame X (InnerProductGeometry.curveTangent X)
      (interactionFrameN₁ X) (interactionFrameN₂ X) s := by
  let T := InnerProductGeometry.curveTangent X s
  have hnormT : ‖T‖ = 1 := InnerProductGeometry.norm_curveTangent hreg
  have hpos : 0 < 1 - T 0 ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁)
  have hsqrt_pos : 0 < Real.sqrt (1 - T 0 ^ 2) := Real.sqrt_pos.mpr hpos
  rw [isGeneralizedFrenetFrame_iff]
  refine ⟨hreg, rfl, ?_, ?_, ?_⟩
  · rw [interactionFrameN₁_def]
    change ‖(Real.sqrt (1 - T 0 ^ 2))⁻¹ • (T 0 • T - e₁)‖ = 1
    have hwnorm : ‖T 0 • T - e₁‖ ^ 2 = (Real.sqrt (1 - T 0 ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hnormT, real_inner_self_eq_norm_sq,
        norm_e₁, inner_vec3_e₁_left, inner_vec3_e₁_right]
      ring
    have hw : ‖T 0 • T - e₁‖ = Real.sqrt (1 - T 0 ^ 2) :=
      (sq_eq_sq₀ (norm_nonneg _) hsqrt_pos.le).mp hwnorm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), hw,
      inv_mul_cancel₀ hsqrt_pos.ne']
  · rw [interactionFrameN₁_def]
    change inner ℝ ((Real.sqrt (1 - T 0 ^ 2))⁻¹ • (T 0 • T - e₁)) T = 0
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hnormT, inner_vec3_e₁_left]
    ring
  · rw [interactionFrameN₁_def, interactionFrameN₂_def]
    change (Real.sqrt (1 - T 0 ^ 2))⁻¹ • vec3Cross e₁ T =
      vec3Cross T ((Real.sqrt (1 - T 0 ^ 2))⁻¹ • (T 0 • T - e₁))
    rw [vec3Cross_smul_right, vec3Cross_sub_right, vec3Cross_smul_right, vec3Cross_self,
      smul_zero, zero_sub, vec3Cross_anticomm T e₁, neg_neg]

/-- The regularized antiparallel interaction velocity points purely along `interactionFrameN₂`:
`interactionVelocity ε r_c X s = (interactionFactor ε r_c (X s 0) * √(1 - T₁(s)²)) • N₂(s)`. -/
theorem interactionVelocity_eq_smul_interactionFrameN₂ (ε r_c : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionVelocity ε r_c X s =
      (interactionFactor ε r_c (X s 0) *
        Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2)) •
        interactionFrameN₂ X s := by
  by_cases hreg : deriv X s = 0
  · simp [interactionVelocity_def, interactionFrameN₂_def, InnerProductGeometry.curveTangent_def,
      hreg]
  · by_cases hT₁ : |InnerProductGeometry.curveTangent X s 0| < 1
    · have hf := isGeneralizedFrenetFrame_interactionFrame hreg hT₁
      rw [interactionVelocity_eq_frame_comb ε r_c hf, interactionFrameN₂_apply_zero,
        interactionFrameN₁_apply_zero, mul_zero, zero_smul, zero_sub, mul_neg, neg_smul, neg_neg]
    · have hle : |InnerProductGeometry.curveTangent X s 0| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [curveTangent_zero_sq_le_one X s],
          by nlinarith [curveTangent_zero_sq_le_one X s]⟩
      have habs : |InnerProductGeometry.curveTangent X s 0| = 1 :=
        le_antisymm hle (not_lt.mp hT₁)
      have hsq1 : InnerProductGeometry.curveTangent X s 0 ^ 2 = 1 := by
        rw [← sq_abs, habs, one_pow]
      have hn : ‖InnerProductGeometry.curveTangent X s‖ ^ 2 = 1 := by
        rw [InnerProductGeometry.norm_curveTangent hreg, one_pow]
      rw [norm_sq_vec3, hsq1] at hn
      have hT1 : InnerProductGeometry.curveTangent X s 1 = 0 := by
        nlinarith [sq_nonneg (InnerProductGeometry.curveTangent X s 1),
          sq_nonneg (InnerProductGeometry.curveTangent X s 2)]
      have hT2 : InnerProductGeometry.curveTangent X s 2 = 0 := by
        nlinarith [sq_nonneg (InnerProductGeometry.curveTangent X s 1),
          sq_nonneg (InnerProductGeometry.curveTangent X s 2)]
      have hL : ‖deriv X s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
      have hderiv_eq : deriv X s = ‖deriv X s‖ • InnerProductGeometry.curveTangent X s := by
        rw [InnerProductGeometry.curveTangent_def, smul_smul, mul_inv_cancel₀ hL, one_smul]
      have hcr : vec3Cross (deriv X s) e₁ = 0 := by
        rw [hderiv_eq, vec3Cross_smul_left]
        apply smul_eq_zero_of_right
        apply vec3_ext <;> simp [hT1, hT2]
      rw [interactionVelocity_def, hcr, smul_zero, hsq1, sub_self, Real.sqrt_zero, mul_zero,
        zero_smul]

/-- First generalized normal curvature `κ₁(s)` in the direct interaction frame along `X`. -/
noncomputable def interactionKappa₁ (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  spatialKappa₁ X (InnerProductGeometry.curveTangent X) (interactionFrameN₁ X) s

private lemma interactionKappa₁_def (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionKappa₁ X s =
      spatialKappa₁ X (InnerProductGeometry.curveTangent X) (interactionFrameN₁ X) s := by rfl

/-- Second generalized normal curvature `κ₂(s)` in the direct interaction frame along `X`. -/
noncomputable def interactionKappa₂ (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  spatialKappa₂ X (InnerProductGeometry.curveTangent X) (interactionFrameN₂ X) s

private lemma interactionKappa₂_def (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionKappa₂ X s =
      spatialKappa₂ X (InnerProductGeometry.curveTangent X) (interactionFrameN₂ X) s := by rfl

/-- Generalized torsion-rate coefficient `ω(s)` in the direct interaction frame along `X`. -/
noncomputable def interactionOmega (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  spatialOmega X (interactionFrameN₁ X) (interactionFrameN₂ X) s

lemma interactionOmega_def (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionOmega X s =
      spatialOmega X (interactionFrameN₁ X) (interactionFrameN₂ X) s := by rfl

/-- First normal velocity component `u(s)` in the direct interaction frame along `X`. -/
noncomputable def interactionUCoeff (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  frenetUCoeff ε r_c (interactionKappa₂ X s) (X s 0) (interactionFrameN₂ X s 0)

private lemma interactionUCoeff_def (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionUCoeff ε r_c X s =
      frenetUCoeff ε r_c (interactionKappa₂ X s) (X s 0) (interactionFrameN₂ X s 0) := by rfl

/-- Second normal velocity component `v(s)` in the direct interaction frame along `X`. -/
noncomputable def interactionVCoeff (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  frenetVCoeff ε r_c (interactionKappa₁ X s) (X s 0) (interactionFrameN₁ X s 0)

private lemma interactionVCoeff_def (ε r_c : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    interactionVCoeff ε r_c X s =
      frenetVCoeff ε r_c (interactionKappa₁ X s) (X s 0) (interactionFrameN₁ X s 0) := by rfl

/-- Temporal torsion-rate coefficient `λ₃(s, t)` in the direct interaction frame along `X`. -/
noncomputable def interactionLambda₃ (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : ℝ :=
  temporalLambda₃ (fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q)
    (fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) s t

private lemma interactionLambda₃_def (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    interactionLambda₃ X s t =
      temporalLambda₃ (fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q)
        (fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) s t := by rfl

end DirectInteractionFrame

section ClosureFormulas

/-- First equality of `\label{eq:lambda_3_interaction}`: in any generalized Frenet frame whose
second normal has vanishing first coordinate `n₂(s, τ) = 0` near `t` and `n₁(s, t) ≠ 0`, the
temporal torsion rate is `λ₃ = -(v_s / L + ω u) x_{1,s} / (L n₁)`. -/
theorem lambda₃_eq_of_n2_zero {X T N₁ N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {u v κ₁ κ₂ ω lam₁ lam₂ lam₃ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
      (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s)
    (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
    (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
    (hN₁_s : DifferentiableAt ℝ (fun q ↦ N₁ q t) s) (hN₂_s : DifferentiableAt ℝ (fun q ↦ N₂ q t) s)
    (hN₂_t : DifferentiableAt ℝ (fun τ ↦ N₂ s τ) t)
    (hspatial : SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q t) (fun q ↦ T q t)
      (fun q ↦ N₁ q t) (fun q ↦ N₂ q t) (fun q ↦ κ₁ q t) (fun q ↦ κ₂ q t) (fun q ↦ ω q t) s)
    (htemp : SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ s t)
    (hn₂ : ∀ᶠ τ in nhds t, N₂ s τ 0 = 0) (hn₁ : N₁ s t 0 ≠ 0) :
    lam₃ s t =
      -(deriv (fun q ↦ v q t) s / ‖deriv (fun q ↦ X q t) s‖ + ω s t * u s t) *
        (deriv (fun q ↦ X q t 0) s / (‖deriv (fun q ↦ X q t) s‖ * N₁ s t 0)) := by
  have hd0 : deriv (fun τ ↦ N₂ s τ 0) t = 0 :=
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hn₂).deriv
  have hcompat := deriv_n2_t_eq hX hframe hXt hu hv hN₁_s hN₂_s hN₂_t hspatial htemp
  rw [hd0] at hcompat
  have hL : ‖deriv (fun q ↦ X q t) s‖ ≠ 0 := hframe.self_of_nhds.norm_deriv_ne_zero
  field_simp [hL, hn₁] at hcompat ⊢
  linarith

private lemma hasDerivAt_fst_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (s, t)) :
    HasDerivAt (fun q ↦ F q t) (fderiv ℝ (Function.uncurry F) (s, t) (1, 0)) s :=
  (hF.hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_snd_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (s, t)) :
    HasDerivAt (fun τ ↦ F s τ) (fderiv ℝ (Function.uncurry F) (s, t) (0, 1)) t :=
  (hF.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Repaired second equality of `\label{eq:lambda_3_interaction}` on the direct interaction frame:
since `L n₁ = -√(L² - x_{1,s}²)`, one has
`λ₃ = (v_s / L + ω u) x_{1,s} / √(L² - x_{1,s}²)`. -/
theorem lambda₃_interactionFrame_eq {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {u v κ₁ κ₂ ω lam₁ lam₂ lam₃ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hframe : ∀ᶠ τ in nhds t,
      IsGeneralizedFrenetFrame (fun q ↦ X q τ)
        (InnerProductGeometry.curveTangent (fun q ↦ X q τ))
        (interactionFrameN₁ (fun q ↦ X q τ))
        (interactionFrameN₂ (fun q ↦ X q τ)) s)
    (hXt : ∀ᶠ q in nhds s,
      deriv (fun τ ↦ X q τ) t =
        u q t • interactionFrameN₁ (fun r ↦ X r t) q +
          v q t • interactionFrameN₂ (fun r ↦ X r t) q)
    (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
    (hN₁_s : DifferentiableAt ℝ (interactionFrameN₁ (fun q ↦ X q t)) s)
    (hN₂_s : DifferentiableAt ℝ (interactionFrameN₂ (fun q ↦ X q t)) s)
    (hN₂_t : DifferentiableAt ℝ (fun τ ↦ interactionFrameN₂ (fun q ↦ X q τ) s) t)
    (hspatial : SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q t)
      (InnerProductGeometry.curveTangent (fun q ↦ X q t))
      (interactionFrameN₁ (fun q ↦ X q t))
      (interactionFrameN₂ (fun q ↦ X q t))
      (fun q ↦ κ₁ q t) (fun q ↦ κ₂ q t) (fun q ↦ ω q t) s)
    (htemp : SatisfiesTemporalGeneralizedFrenet
      (fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q)
      (fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q)
      (fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) lam₁ lam₂ lam₃ s t)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1) :
    lam₃ s t =
      (deriv (fun q ↦ v q t) s / ‖deriv (fun q ↦ X q t) s‖ + ω s t * u s t) *
        (deriv (fun q ↦ X q t 0) s /
          Real.sqrt (‖deriv (fun q ↦ X q t) s‖ ^ 2 - deriv (fun q ↦ X q t 0) s ^ 2)) := by
  have hX_s : DifferentiableAt ℝ (fun q ↦ X q t) s :=
    (hasDerivAt_fst_slice (hX.differentiableAt two_ne_zero)).differentiableAt
  have hn₁ : interactionFrameN₁ (fun q ↦ X q t) s 0 ≠ 0 := by
    rw [interactionFrameN₁_apply_zero, neg_ne_zero]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁))).ne'
  have h1 := lambda₃_eq_of_n2_zero hX hframe hXt hu hv hN₁_s hN₂_s hN₂_t hspatial htemp
    (Filter.Eventually.of_forall fun τ ↦ interactionFrameN₂_apply_zero (fun q ↦ X q τ) s) hn₁
  rw [h1, norm_deriv_mul_interactionFrameN₁_apply_zero hX_s, div_neg]
  ring

private lemma contDiffAt_interactionFrame_spatial {n : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hX : ContDiffAt ℝ (n + 1 : ℕ) X s) (hreg : deriv X s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent X s 0| < 1) :
    ContDiffAt ℝ n (InnerProductGeometry.curveTangent X) s ∧
      ContDiffAt ℝ n (interactionFrameN₁ X) s ∧
      ContDiffAt ℝ n (interactionFrameN₂ X) s := by
  have hdX : ContDiffAt ℝ n (deriv X) s := by
    simpa using hX.derivWithin (m := n) (by norm_num)
  have hnorm : ContDiffAt ℝ n (fun q ↦ ‖deriv X q‖) s := hdX.norm ℝ hreg
  have hL : ‖deriv X s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hT : ContDiffAt ℝ n (InnerProductGeometry.curveTangent X) s := by
    have heq : InnerProductGeometry.curveTangent X = fun q ↦ ‖deriv X q‖⁻¹ • deriv X q :=
      funext fun q ↦ InnerProductGeometry.curveTangent_def X q
    rw [heq]
    exact (hnorm.inv hL).smul hdX
  have hT0 : ContDiffAt ℝ n (fun q ↦ InnerProductGeometry.curveTangent X q 0) s :=
    (contDiffAt_euclidean.mp hT) 0
  have hrad_ne : 1 - InnerProductGeometry.curveTangent X s 0 ^ 2 ≠ 0 :=
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁)).ne'
  have hsqrt : ContDiffAt ℝ n
      (fun q ↦ Real.sqrt (1 - InnerProductGeometry.curveTangent X q 0 ^ 2)) s :=
    (contDiffAt_const.sub (hT0.pow 2)).sqrt hrad_ne
  have hsqrt_ne : Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁))).ne'
  have hinv : ContDiffAt ℝ n
      (fun q ↦ (Real.sqrt (1 - InnerProductGeometry.curveTangent X q 0 ^ 2))⁻¹) s :=
    hsqrt.inv hsqrt_ne
  have hN₁ : ContDiffAt ℝ n (interactionFrameN₁ X) s := by
    have heq : interactionFrameN₁ X = fun q ↦
        (Real.sqrt (1 - InnerProductGeometry.curveTangent X q 0 ^ 2))⁻¹ •
          (InnerProductGeometry.curveTangent X q 0 • InnerProductGeometry.curveTangent X q - e₁) :=
      funext fun q ↦ interactionFrameN₁_def X q
    rw [heq]
    exact hinv.smul ((hT0.smul hT).sub contDiffAt_const)
  have hN₂ : ContDiffAt ℝ n (interactionFrameN₂ X) s := by
    have heq : interactionFrameN₂ X = fun q ↦
        (Real.sqrt (1 - InnerProductGeometry.curveTangent X q 0 ^ 2))⁻¹ •
          vec3Cross e₁ (InnerProductGeometry.curveTangent X q) :=
      funext fun q ↦ interactionFrameN₂_def X q
    rw [heq]
    exact hinv.smul (contDiffAt_vec3Cross contDiffAt_const hT)
  exact ⟨hT, hN₁, hN₂⟩

/-- Repaired first formula of `\label{eq:kappa_1_omega}`: in the direct interaction frame,
`κ₁(s) = -(x_{1,s} / L)_s / √(L² - x_{1,s}²)`. -/
theorem spatialKappa₁_interactionFrame {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : ContDiffAt ℝ 2 X s) (hreg : deriv X s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent X s 0| < 1) :
    spatialKappa₁ X (InnerProductGeometry.curveTangent X) (interactionFrameN₁ X) s =
      -deriv (fun q ↦ deriv (fun r ↦ X r 0) q / ‖deriv X q‖) s /
        Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) := by
  have hX1 : DifferentiableAt ℝ X s := hX.differentiableAt two_ne_zero
  obtain ⟨hT_cd, _, _⟩ := contDiffAt_interactionFrame_spatial (n := 1) hX hreg hT₁
  have hT_diff : DifferentiableAt ℝ (InnerProductGeometry.curveTangent X) s :=
    hT_cd.differentiableAt one_ne_zero
  have hdT_T : inner ℝ (deriv (InnerProductGeometry.curveTangent X) s)
      (InnerProductGeometry.curveTangent X s) = 0 := by
    rw [InnerProductGeometry.deriv_curveTangent_eq_curveNormalAccel hX hreg,
      InnerProductGeometry.curveTangent_def, real_inner_smul_left, real_inner_smul_right,
      InnerProductGeometry.inner_curveNormalAccel_deriv]
    ring
  have hT0_ev : (fun q ↦ InnerProductGeometry.curveTangent X q 0) =ᶠ[nhds s]
      fun q ↦ deriv (fun r ↦ X r 0) q / ‖deriv X q‖ := by
    filter_upwards [hX.eventually (by norm_num)] with q hq
    have hq_diff : DifferentiableAt ℝ X q := hq.differentiableAt two_ne_zero
    rw [InnerProductGeometry.curveTangent_def, PiLp.smul_apply, smul_eq_mul,
      deriv_vec3_apply hq_diff 0, inv_mul_eq_div]
  have hdT0 : inner ℝ (deriv (InnerProductGeometry.curveTangent X) s) e₁ =
      deriv (fun q ↦ deriv (fun r ↦ X r 0) q / ‖deriv X q‖) s := by
    rw [inner_vec3_e₁_right, deriv_vec3_apply hT_diff 0, hT0_ev.deriv_eq]
  have hL : 0 < ‖deriv X s‖ := norm_pos_iff.mpr hreg
  have hsqrt_rel : ‖deriv X s‖ * Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2) =
      Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) := by
    have h1 := norm_deriv_mul_interactionFrameN₁_apply_zero hX1
    rw [interactionFrameN₁_apply_zero] at h1
    linarith
  have hsqrt_ne : Real.sqrt (1 - InnerProductGeometry.curveTangent X s 0 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁))).ne'
  rw [spatialKappa₁_apply, interactionFrameN₁_def, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, hdT_T, mul_zero, zero_sub, hdT0, ← hsqrt_rel]
  field_simp [hL.ne', hsqrt_ne]

/-- Repaired second formula of `\label{eq:kappa_1_omega}`: in the direct interaction frame,
`ω(s) = -κ₂(s) x_{1,s}(s) / √(L(s)² - x_{1,s}(s)²)`. -/
theorem spatialOmega_interactionFrame {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : ContDiffAt ℝ 2 X s) (hreg : deriv X s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent X s 0| < 1) :
    spatialOmega X (interactionFrameN₁ X) (interactionFrameN₂ X) s =
      -spatialKappa₂ X (InnerProductGeometry.curveTangent X) (interactionFrameN₂ X) s *
        deriv (fun q ↦ X q 0) s /
        Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) := by
  have hX1 : DifferentiableAt ℝ X s := hX.differentiableAt two_ne_zero
  obtain ⟨hT_cd, hN₁_cd, hN₂_cd⟩ := contDiffAt_interactionFrame_spatial (n := 1) hX hreg hT₁
  have hframe_ev : ∀ᶠ q in nhds s, IsGeneralizedFrenetFrame X
      (InnerProductGeometry.curveTangent X) (interactionFrameN₁ X) (interactionFrameN₂ X) q := by
    have hdX_cont : ContinuousAt (deriv X) s :=
      (hX.derivWithin (m := 1) (by norm_num)).continuousAt
    have hT0_cont : ContinuousAt (fun q ↦ |InnerProductGeometry.curveTangent X q 0|) s :=
      continuous_abs.continuousAt.comp ((contDiffAt_euclidean.mp hT_cd) 0).continuousAt
    filter_upwards [hdX_cont.eventually_ne hreg,
      hT0_cont.eventually (gt_mem_nhds hT₁)] with q hq1 hq2
    exact isGeneralizedFrenetFrame_interactionFrame hq1 hq2
  have hspatial := satisfiesSpatialGeneralizedFrenet_canonical hframe_ev
    (hT_cd.differentiableAt one_ne_zero) (hN₁_cd.differentiableAt one_ne_zero)
  have hn₁_ne : interactionFrameN₁ X s 0 ≠ 0 := by
    rw [interactionFrameN₁_apply_zero, neg_ne_zero]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁))).ne'
  have hn_sq : interactionFrameN₁ X s 0 ^ 2 + interactionFrameN₂ X s 0 ^ 2 ≠ 0 := by
    rw [interactionFrameN₂_apply_zero]
    positivity
  have hstat := omega_eq_stat hX1 (hN₁_cd.differentiableAt one_ne_zero)
    (hN₂_cd.differentiableAt one_ne_zero) hframe_ev.self_of_nhds hspatial hn_sq
  have hdN₂0 : deriv (fun q ↦ interactionFrameN₂ X q 0) s = 0 := by
    simp
  rw [hstat, interactionFrameN₂_apply_zero, hdN₂0]
  have hL : ‖deriv X s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hmul := norm_deriv_mul_interactionFrameN₁_apply_zero hX1
  have hrad_ne : Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr ((abs_curveTangent_zero_lt_one_iff hX1 hreg).mp hT₁)).ne'
  have hsimp :
      (deriv (fun q ↦ interactionFrameN₁ X q 0) s * 0 +
          spatialKappa₁ X (InnerProductGeometry.curveTangent X) (interactionFrameN₁ X) s *
            deriv (fun q ↦ X q 0) s * 0 -
          0 * interactionFrameN₁ X s 0 +
          spatialKappa₂ X (InnerProductGeometry.curveTangent X) (interactionFrameN₂ X) s *
            deriv (fun q ↦ X q 0) s * interactionFrameN₁ X s 0) /
        (‖deriv X s‖ * (interactionFrameN₁ X s 0 ^ 2 + 0 ^ 2)) =
      spatialKappa₂ X (InnerProductGeometry.curveTangent X) (interactionFrameN₂ X) s *
        deriv (fun q ↦ X q 0) s / (‖deriv X s‖ * interactionFrameN₁ X s 0) := by
    field_simp [hL, hn₁_ne]
    ring
  rw [hsimp, hmul]
  field_simp [hrad_ne]

end ClosureFormulas

section ReducedThreeUnknownSystem

/-- Normal velocity coefficient `v` along `interactionFrameN₂` in terms of `κ₁`, `x₁`, `L`, and
`x_{1,s}`: `v = κ₁ + (ε x₁ / (x₁² + r_c²)) √(L² - x_{1,s}²) / L`. -/
theorem frenetVCoeff_interactionFrame_eq (ε r_c κ₁ : ℝ)
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hX : DifferentiableAt ℝ X s) (hreg : deriv X s ≠ 0) :
    frenetVCoeff ε r_c κ₁ (X s 0) (interactionFrameN₁ X s 0) =
      κ₁ + interactionFactor ε r_c (X s 0) *
        Real.sqrt (‖deriv X s‖ ^ 2 - deriv (fun q ↦ X q 0) s ^ 2) / ‖deriv X s‖ := by
  rw [frenetVCoeff_def, interactionFrameN₁_apply_zero_eq_div hX hreg]
  ring

/-- Repaired first reduced evolution equation `\label{eq:frenet_x1_finite}`: along a solution of
`SatisfiesAntiparallelVortexPDE ε r_c X`, in the direct interaction frame,
`x_{1,t} = -κ₂ √(L² - x_{1,s}²) / L`. -/
theorem deriv_x1_t_interactionFrame_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {s t : ℝ} (hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t)
    (hX_s : ContDiffAt ℝ 2 (fun q ↦ X q t) s) (hreg : deriv (fun q ↦ X q t) s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1)
    (hpde : SatisfiesAntiparallelVortexPDE ε r_c X s t) :
    deriv (fun τ ↦ X s τ 0) t =
      -spatialKappa₂ (fun q ↦ X q t)
          (InnerProductGeometry.curveTangent (fun q ↦ X q t))
          (interactionFrameN₂ (fun q ↦ X q t)) s *
        Real.sqrt (‖deriv (fun q ↦ X q t) s‖ ^ 2 - deriv (fun q ↦ X q t 0) s ^ 2) /
        ‖deriv (fun q ↦ X q t) s‖ := by
  obtain ⟨hT_cd, hN₁_cd, _⟩ := contDiffAt_interactionFrame_spatial (n := 1) hX_s hreg hT₁
  have hframe_ev : ∀ᶠ q in nhds s, IsGeneralizedFrenetFrame (fun r ↦ X r t)
      (InnerProductGeometry.curveTangent (fun r ↦ X r t))
      (interactionFrameN₁ (fun r ↦ X r t)) (interactionFrameN₂ (fun r ↦ X r t)) q := by
    have hdX_cont : ContinuousAt (deriv (fun r ↦ X r t)) s :=
      (hX_s.derivWithin (m := 1) (by norm_num)).continuousAt
    have hT0_cont : ContinuousAt
        (fun q ↦ |InnerProductGeometry.curveTangent (fun r ↦ X r t) q 0|) s :=
      continuous_abs.continuousAt.comp ((contDiffAt_euclidean.mp hT_cd) 0).continuousAt
    filter_upwards [hdX_cont.eventually_ne hreg,
      hT0_cont.eventually (gt_mem_nhds hT₁)] with q hq1 hq2
    exact isGeneralizedFrenetFrame_interactionFrame hq1 hq2
  have hspatial := satisfiesSpatialGeneralizedFrenet_canonical hframe_ev
    (hT_cd.differentiableAt one_ne_zero) (hN₁_cd.differentiableAt one_ne_zero)
  have hXt : deriv (fun τ ↦ X s τ) t =
      frenetUCoeff ε r_c
          (spatialKappa₂ (fun q ↦ X q t) (InnerProductGeometry.curveTangent (fun q ↦ X q t))
            (interactionFrameN₂ (fun q ↦ X q t)) s)
          (X s t 0) (interactionFrameN₂ (fun q ↦ X q t) s 0) •
        interactionFrameN₁ (fun q ↦ X q t) s +
        frenetVCoeff ε r_c
          (spatialKappa₁ (fun q ↦ X q t) (InnerProductGeometry.curveTangent (fun q ↦ X q t))
            (interactionFrameN₁ (fun q ↦ X q t)) s)
          (X s t 0) (interactionFrameN₁ (fun q ↦ X q t) s 0) •
        interactionFrameN₂ (fun q ↦ X q t) s := by
    rw [(satisfiesAntiparallelVortexPDE_iff _ _ _ _ _).mp hpde]
    exact antiparallelFilamentRHS_eq_frame_comb ε r_c hX_s hframe_ev
      ((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hspatial).1
  have hx1 := deriv_x1_t_eq (X := X)
    (N₁ := fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q)
    (N₂ := fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q)
    (u := fun q τ ↦ frenetUCoeff ε r_c
      (spatialKappa₂ (fun r ↦ X r τ) (InnerProductGeometry.curveTangent (fun r ↦ X r τ))
        (interactionFrameN₂ (fun r ↦ X r τ)) q)
      (X q τ 0) (interactionFrameN₂ (fun r ↦ X r τ) q 0))
    (v := fun q τ ↦ frenetVCoeff ε r_c
      (spatialKappa₁ (fun r ↦ X r τ) (InnerProductGeometry.curveTangent (fun r ↦ X r τ))
        (interactionFrameN₁ (fun r ↦ X r τ)) q)
      (X q τ 0) (interactionFrameN₁ (fun r ↦ X r τ) q 0)) hX_t hXt
  rw [hx1, interactionFrameN₂_apply_zero, frenetUCoeff_zero_n2, mul_zero, add_zero,
    interactionFrameN₁_apply_zero_eq_div (hX_s.differentiableAt two_ne_zero) hreg]
  ring

/-- Repaired velocity relation for `κ₂` in the direct interaction frame:
`κ₂ = -L x_{1,t} / √(L² - x_{1,s}²)`. -/
theorem kappa₂_interactionFrame_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {s t : ℝ} (hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t)
    (hX_s : ContDiffAt ℝ 2 (fun q ↦ X q t) s) (hreg : deriv (fun q ↦ X q t) s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1)
    (hpde : SatisfiesAntiparallelVortexPDE ε r_c X s t) :
    spatialKappa₂ (fun q ↦ X q t)
        (InnerProductGeometry.curveTangent (fun q ↦ X q t))
        (interactionFrameN₂ (fun q ↦ X q t)) s =
      -‖deriv (fun q ↦ X q t) s‖ * deriv (fun τ ↦ X s τ 0) t /
        Real.sqrt (‖deriv (fun q ↦ X q t) s‖ ^ 2 - deriv (fun q ↦ X q t 0) s ^ 2) := by
  have hx1 := deriv_x1_t_interactionFrame_eq hX_t hX_s hreg hT₁ hpde
  have hL : ‖deriv (fun q ↦ X q t) s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hrad_ne :
      Real.sqrt (‖deriv (fun q ↦ X q t) s‖ ^ 2 - deriv (fun q ↦ X q t 0) s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr
      ((abs_curveTangent_zero_lt_one_iff (hX_s.differentiableAt two_ne_zero) hreg).mp hT₁)).ne'
  field_simp [hL, hrad_ne] at hx1 ⊢
  linarith

/-- Repaired second reduced evolution equation `\label{eq:frenet_L_finite}`: along a smooth
solution of `SatisfiesAntiparallelVortexPDE ε r_c X`, in the direct interaction frame,
`L_t = ε (x₁ / (x₁² + r_c²)) κ₂ √(L² - x_{1,s}²)`. -/
theorem deriv_L_t_interactionFrame_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {s t : ℝ} (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s) (hreg : deriv (fun q ↦ X q t) s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1)
    (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q t) :
    deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t =
      ε * (X s t 0 / (X s t 0 ^ 2 + r_c ^ 2)) *
        spatialKappa₂ (fun q ↦ X q t)
          (InnerProductGeometry.curveTangent (fun q ↦ X q t))
          (interactionFrameN₂ (fun q ↦ X q t)) s *
        Real.sqrt (‖deriv (fun q ↦ X q t) s‖ ^ 2 - deriv (fun q ↦ X q t 0) s ^ 2) := by
  have hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t :=
    (hasDerivAt_snd_slice (hX.differentiableAt two_ne_zero)).differentiableAt
  have hLt := deriv_norm_tangent_eq hX hX_s hreg hrc hpde
  have hx1 := deriv_x1_t_interactionFrame_eq hX_t (hX_s.of_le (by norm_num)) hreg hT₁
    hpde.self_of_nhds
  have hL : ‖deriv (fun q ↦ X q t) s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [hLt, hx1]
  field_simp [hL, hrc]

private lemma contDiffAt_inner_vec3 {n : WithTop ℕ∞} {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {f g : α → EuclideanSpace ℝ (Fin 3)} {a : α}
    (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a) :
    ContDiffAt ℝ n (fun x ↦ inner ℝ (f x) (g x)) a := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  have heq : (fun x ↦ inner ℝ (f x) (g x)) =
      fun x ↦ f x 0 * g x 0 + f x 1 * g x 1 + f x 2 * g x 2 :=
    funext fun x ↦ inner_vec3 (f x) (g x)
  rw [heq]
  exact (((hfi 0).mul (hgi 0)).add ((hfi 1).mul (hgi 1))).add ((hfi 2).mul (hgi 2))

private lemma contDiffAt_interactionFrame_spacetime {m : ℕ}
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry X) (s, t))
    (hreg : deriv (fun q ↦ X q t) s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1) :
    ContDiffAt ℝ m
        (Function.uncurry fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q) (s, t) ∧
      ContDiffAt ℝ m
        (Function.uncurry fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q) (s, t) ∧
      ContDiffAt ℝ m
        (Function.uncurry fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) (s, t) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hfderiv : ContDiffAt ℝ m (fderiv ℝ (Function.uncurry X)) (s, t) := by
    simpa using hX.fderiv_right (m := m) (by norm_num)
  have hdX_ev : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ X r p.2) p.1) =ᶠ[nhds (s, t)]
      fun p ↦ fderiv ℝ (Function.uncurry X) p (1, 0) := by
    filter_upwards [hX.eventually (by norm_num)] with p hp
    exact (hasDerivAt_fst_slice (hp.differentiableAt (by simp))).deriv
  have hdX : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ deriv (fun r ↦ X r p.2) p.1) (s, t) :=
    ((ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (s, t)
      hfderiv).congr_of_eventuallyEq hdX_ev
  have hnorm : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ ‖deriv (fun r ↦ X r p.2) p.1‖) (s, t) :=
    hdX.norm ℝ hreg
  have hL : ‖deriv (fun r ↦ X r t) s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hT : ContDiffAt ℝ m
      (Function.uncurry fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q) (s, t) := by
    have heq : (Function.uncurry fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q) =
        fun p ↦ (‖deriv (fun r ↦ X r p.2) p.1‖)⁻¹ • deriv (fun r ↦ X r p.2) p.1 :=
      funext fun p ↦ InnerProductGeometry.curveTangent_def (fun r ↦ X r p.2) p.1
    rw [heq]
    exact (hnorm.inv hL).smul hdX
  have hT0 : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0) (s, t) :=
    (contDiffAt_euclidean.mp hT) 0
  have hrad_ne : 1 - InnerProductGeometry.curveTangent (fun r ↦ X r t) s 0 ^ 2 ≠ 0 :=
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁)).ne'
  have hsqrt : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦
        Real.sqrt (1 - InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0 ^ 2))
      (s, t) :=
    (contDiffAt_const.sub (hT0.pow 2)).sqrt hrad_ne
  have hsqrt_ne : Real.sqrt (1 - InnerProductGeometry.curveTangent (fun r ↦ X r t) s 0 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hT₁))).ne'
  have hinv : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦
        (Real.sqrt (1 - InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0 ^ 2))⁻¹)
      (s, t) :=
    hsqrt.inv hsqrt_ne
  have hN₁ : ContDiffAt ℝ m
      (Function.uncurry fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q) (s, t) := by
    have heq : (Function.uncurry fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q) = fun p ↦
        (Real.sqrt (1 - InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0 ^ 2))⁻¹ •
          (InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0 •
            InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 - e₁) :=
      funext fun p ↦ interactionFrameN₁_def (fun r ↦ X r p.2) p.1
    rw [heq]
    exact hinv.smul ((hT0.smul hT).sub contDiffAt_const)
  have hcr : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦ vec3Cross e₁ (InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1))
      (s, t) := by
    have hTi := contDiffAt_euclidean.mp hT
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have heq : (fun p : ℝ × ℝ ↦
          vec3Cross e₁ (InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1) 0) = fun _ ↦ 0 :=
        funext fun p ↦ by simp
      rw [heq]; exact contDiffAt_const
    · have heq : (fun p : ℝ × ℝ ↦
          vec3Cross e₁ (InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1) 1) =
          fun p ↦ -InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 2 :=
        funext fun p ↦ by simp
      rw [heq]; exact (hTi 2).neg
    · have heq : (fun p : ℝ × ℝ ↦
          vec3Cross e₁ (InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1) 2) =
          fun p ↦ InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 1 :=
        funext fun p ↦ by simp
      rw [heq]; exact hTi 1
  have hN₂ : ContDiffAt ℝ m
      (Function.uncurry fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) (s, t) := by
    have heq : (Function.uncurry fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) = fun p ↦
        (Real.sqrt (1 - InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0 ^ 2))⁻¹ •
          vec3Cross e₁ (InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1) :=
      funext fun p ↦ interactionFrameN₂_def (fun r ↦ X r p.2) p.1
    rw [heq]
    exact hinv.smul hcr
  exact ⟨hT, hN₁, hN₂⟩

private lemma interactionFrame_spacetime_setup {ε r_c : ℝ}
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX : ContDiffAt ℝ 4 (Function.uncurry X) (s, t))
    (hreg : deriv (fun q ↦ X q t) s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1)
    (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ p in nhds (s, t), SatisfiesAntiparallelVortexPDE ε r_c X p.1 p.2) :
    let v := fun q τ ↦ frenetVCoeff ε r_c (interactionKappa₁ (fun r ↦ X r τ) q)
      (X q τ 0) (interactionFrameN₁ (fun r ↦ X r τ) q 0)
    ContDiffAt ℝ 3
        (Function.uncurry fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q) (s, t) ∧
      ContDiffAt ℝ 3
        (Function.uncurry fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q) (s, t) ∧
      ContDiffAt ℝ 3
        (Function.uncurry fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q) (s, t) ∧
      ContDiffAt ℝ 2 (interactionKappa₂ (fun r ↦ X r t)) s ∧
      ContDiffAt ℝ 2 (fun q ↦ v q t) s ∧
      ContDiffAt ℝ 2 (interactionOmega (fun r ↦ X r t)) s ∧
      (∀ᶠ p in nhds (s, t), IsGeneralizedFrenetFrame (fun q ↦ X q p.2)
        (InnerProductGeometry.curveTangent (fun q ↦ X q p.2))
        (interactionFrameN₁ (fun q ↦ X q p.2))
        (interactionFrameN₂ (fun q ↦ X q p.2)) p.1) ∧
      (∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t =
        interactionKappa₂ (fun r ↦ X r t) q • interactionFrameN₁ (fun r ↦ X r t) q +
          v q t • interactionFrameN₂ (fun r ↦ X r t) q) ∧
      (∀ᶠ p in nhds (s, t), SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q p.2)
        (InnerProductGeometry.curveTangent (fun q ↦ X q p.2))
        (interactionFrameN₁ (fun q ↦ X q p.2))
        (interactionFrameN₂ (fun q ↦ X q p.2))
        (interactionKappa₁ (fun q ↦ X q p.2))
        (interactionKappa₂ (fun q ↦ X q p.2))
        (interactionOmega (fun q ↦ X q p.2)) p.1) ∧
      (∀ᶠ q in nhds s, SatisfiesTemporalGeneralizedFrenet
        (fun q' τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q')
        (fun q' τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q')
        (fun q' τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q')
        (temporalLambda₁ (fun q' τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q')
          (fun q' τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q'))
        (temporalLambda₂ (fun q' τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q')
          (fun q' τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q'))
        (temporalLambda₃ (fun q' τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q')
          (fun q' τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q')) q t) := by
  intro v
  obtain ⟨hT3, hN₁3, hN₂3⟩ := contDiffAt_interactionFrame_spacetime (m := 3)
    (by simpa using hX) hreg hT₁
  have hX_s4 : ContDiffAt ℝ 4 (fun q ↦ X q t) s :=
    hX.comp s (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨hTs3, hN₁s3, hN₂s3⟩ := contDiffAt_interactionFrame_spatial (n := 3)
    (by simpa using hX_s4) hreg hT₁
  have hdXs : ContDiffAt ℝ 3 (deriv (fun q ↦ X q t)) s := by
    simpa using hX_s4.derivWithin (m := 3) (by norm_num)
  have hLinv_s2 : ContDiffAt ℝ 2 (fun q ↦ ‖deriv (fun r ↦ X r t) q‖⁻¹) s :=
    ((hdXs.of_le (by norm_num)).norm ℝ hreg).inv (norm_ne_zero_iff.mpr hreg)
  have hdTs2 : ContDiffAt ℝ 2 (deriv (InnerProductGeometry.curveTangent (fun r ↦ X r t))) s := by
    simpa using hTs3.derivWithin (m := 2) (by norm_num)
  have hdN₁s2 : ContDiffAt ℝ 2 (deriv (interactionFrameN₁ (fun r ↦ X r t))) s := by
    simpa using hN₁s3.derivWithin (m := 2) (by norm_num)
  have hle23 : (2 : WithTop ℕ∞) ≤ (3 : ℕ) := by norm_num
  have hκ₁_s2 : ContDiffAt ℝ 2 (interactionKappa₁ (fun r ↦ X r t)) s := by
    have heq : interactionKappa₁ (fun r ↦ X r t) = fun q ↦ ‖deriv (fun r ↦ X r t) q‖⁻¹ *
        inner ℝ (deriv (InnerProductGeometry.curveTangent (fun r ↦ X r t)) q)
          (interactionFrameN₁ (fun r ↦ X r t) q) := funext fun q ↦ by simp [interactionKappa₁_def]
    rw [heq]; exact hLinv_s2.mul (contDiffAt_inner_vec3 hdTs2 (hN₁s3.of_le hle23))
  have hκ₂_s2 : ContDiffAt ℝ 2 (interactionKappa₂ (fun r ↦ X r t)) s := by
    have heq : interactionKappa₂ (fun r ↦ X r t) = fun q ↦ -‖deriv (fun r ↦ X r t) q‖⁻¹ *
        inner ℝ (deriv (InnerProductGeometry.curveTangent (fun r ↦ X r t)) q)
          (interactionFrameN₂ (fun r ↦ X r t) q) := funext fun q ↦ by simp [interactionKappa₂_def]
    rw [heq]; exact hLinv_s2.neg.mul (contDiffAt_inner_vec3 hdTs2 (hN₂s3.of_le hle23))
  have hω_s2 : ContDiffAt ℝ 2 (interactionOmega (fun r ↦ X r t)) s := by
    have heq : interactionOmega (fun r ↦ X r t) = fun q ↦ ‖deriv (fun r ↦ X r t) q‖⁻¹ *
        inner ℝ (deriv (interactionFrameN₁ (fun r ↦ X r t)) q)
          (interactionFrameN₂ (fun r ↦ X r t) q) := funext fun q ↦ by simp [interactionOmega_def]
    rw [heq]; exact hLinv_s2.mul (contDiffAt_inner_vec3 hdN₁s2 (hN₂s3.of_le hle23))
  have hx0_s2 : ContDiffAt ℝ 2 (fun q ↦ X q t 0) s :=
    (contDiffAt_euclidean.mp (hX_s4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ)))) 0
  have hif_s2 : ContDiffAt ℝ 2 (fun q ↦ interactionFactor ε r_c (X q t 0)) s := by
    have heq : (fun q ↦ interactionFactor ε r_c (X q t 0)) =
        fun q ↦ ε * X q t 0 / (X q t 0 ^ 2 + r_c ^ 2) :=
      funext fun q ↦ interactionFactor_def ε r_c (X q t 0)
    rw [heq]; exact (contDiffAt_const.mul hx0_s2).div ((hx0_s2.pow 2).add contDiffAt_const) hrc
  have hv_s2 : ContDiffAt ℝ 2 (fun q ↦ v q t) s := by
    have heq : (fun q ↦ v q t) = fun q ↦ interactionKappa₁ (fun r ↦ X r t) q -
        interactionFactor ε r_c (X q t 0) * interactionFrameN₁ (fun r ↦ X r t) q 0 :=
      funext fun q ↦ frenetVCoeff_def ε r_c _ (X q t 0) _
    rw [heq]; exact hκ₁_s2.sub (hif_s2.mul ((contDiffAt_euclidean.mp (hN₁s3.of_le hle23)) 0))
  have hdX_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun r ↦ X r p.2) p.1) (s, t) := by
    have hfderiv : ContDiffAt ℝ 3 (fderiv ℝ (Function.uncurry X)) (s, t) := by
      simpa using hX.fderiv_right (m := 3) (by norm_num)
    have hdX_ev : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ X r p.2) p.1) =ᶠ[nhds (s, t)]
        fun p ↦ fderiv ℝ (Function.uncurry X) p (1, 0) := by
      filter_upwards [hX.eventually (by norm_num)] with p hp
      exact (hasDerivAt_fst_slice (hp.differentiableAt (by simp))).deriv
    exact (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (s, t)
      hfderiv).congr_of_eventuallyEq hdX_ev).continuousAt
  have hT0_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ |InnerProductGeometry.curveTangent (fun r ↦ X r p.2) p.1 0|) (s, t) :=
    continuous_abs.continuousAt.comp ((contDiffAt_euclidean.mp hT3) 0).continuousAt
  have hframe : ∀ᶠ p in nhds (s, t), IsGeneralizedFrenetFrame (fun q ↦ X q p.2)
      (InnerProductGeometry.curveTangent (fun q ↦ X q p.2))
      (interactionFrameN₁ (fun q ↦ X q p.2))
      (interactionFrameN₂ (fun q ↦ X q p.2)) p.1 := by
    filter_upwards [hdX_cont.eventually_ne hreg,
      hT0_cont.eventually (gt_mem_nhds hT₁)] with p hp1 hp2
    exact isGeneralizedFrenetFrame_interactionFrame hp1 hp2
  obtain ⟨U, hU_sub, hU_open, hstU⟩ := mem_nhds_iff.mp
    ((hX.eventually (by norm_num)).and ((hT3.eventually (by norm_num)).and
      ((hN₁3.eventually (by norm_num)).and (hframe.and hpde))))
  have hspatial : ∀ᶠ p in nhds (s, t), SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q p.2)
      (InnerProductGeometry.curveTangent (fun q ↦ X q p.2))
      (interactionFrameN₁ (fun q ↦ X q p.2))
      (interactionFrameN₂ (fun q ↦ X q p.2))
      (interactionKappa₁ (fun q ↦ X q p.2))
      (interactionKappa₂ (fun q ↦ X q p.2))
      (interactionOmega (fun q ↦ X q p.2)) p.1 := by
    filter_upwards [hU_open.mem_nhds hstU] with p hpU
    obtain ⟨_, hTp, hN₁p, _, _⟩ := hU_sub hpU
    have hfr_s : ∀ᶠ r in nhds p.1, IsGeneralizedFrenetFrame (fun q ↦ X q p.2)
        (InnerProductGeometry.curveTangent (fun q ↦ X q p.2))
        (interactionFrameN₁ (fun q ↦ X q p.2))
        (interactionFrameN₂ (fun q ↦ X q p.2)) r :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (Filter.eventually_of_mem (hU_open.mem_nhds hpU) fun z hz ↦ (hU_sub hz).2.2.2.1)
    exact satisfiesSpatialGeneralizedFrenet_canonical hfr_s
      (hasDerivAt_fst_slice (hTp.differentiableAt (by simp))).differentiableAt
      (hasDerivAt_fst_slice (hN₁p.differentiableAt (by simp))).differentiableAt
  have hcont_fst : ContinuousAt (fun q : ℝ ↦ (q, t)) s := continuousAt_id.prodMk continuousAt_const
  have htemp : ∀ᶠ q in nhds s, SatisfiesTemporalGeneralizedFrenet
      (fun q' τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q')
      (fun q' τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q')
      (fun q' τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q')
      (temporalLambda₁ (fun q' τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q')
        (fun q' τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q'))
      (temporalLambda₂ (fun q' τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q')
        (fun q' τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q'))
      (temporalLambda₃ (fun q' τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q')
        (fun q' τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q')) q t := by
    filter_upwards [hcont_fst.eventually (hU_open.mem_nhds hstU)] with q hqU
    obtain ⟨_, hTq, hN₁q, _, _⟩ := hU_sub hqU
    have hfr_t : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun r ↦ X r τ)
        (InnerProductGeometry.curveTangent (fun r ↦ X r τ))
        (interactionFrameN₁ (fun r ↦ X r τ))
        (interactionFrameN₂ (fun r ↦ X r τ)) q :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        (Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun z hz ↦ (hU_sub hz).2.2.2.1)
    exact satisfiesTemporalGeneralizedFrenet_canonical hfr_t
      (hasDerivAt_snd_slice (hTq.differentiableAt (by simp))).differentiableAt
      (hasDerivAt_snd_slice (hN₁q.differentiableAt (by simp))).differentiableAt
  have hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t =
      interactionKappa₂ (fun r ↦ X r t) q • interactionFrameN₁ (fun r ↦ X r t) q +
        v q t • interactionFrameN₂ (fun r ↦ X r t) q := by
    filter_upwards [hcont_fst.eventually (hU_open.mem_nhds hstU),
      hcont_fst.eventually hspatial] with q hqU hspq
    obtain ⟨hXq, _, _, _, hpdeq⟩ := hU_sub hqU
    have hXq2 : ContDiffAt ℝ 2 (fun r ↦ X r t) q :=
      (hXq.of_le (by norm_num)).comp q (contDiffAt_id.prodMk contDiffAt_const)
    have hfr_s : ∀ᶠ r in nhds q, IsGeneralizedFrenetFrame (fun z ↦ X z t)
        (InnerProductGeometry.curveTangent (fun z ↦ X z t))
        (interactionFrameN₁ (fun z ↦ X z t))
        (interactionFrameN₂ (fun z ↦ X z t)) r :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun z hz ↦ (hU_sub hz).2.2.2.1)
    rw [(satisfiesAntiparallelVortexPDE_iff _ _ _ _ _).mp hpdeq,
      antiparallelFilamentRHS_eq_frame_comb ε r_c hXq2 hfr_s
        ((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hspq).1]
    simp +zetaDelta only [interactionFrameN₂_apply_zero, frenetUCoeff_zero_n2]
  exact ⟨hT3, hN₁3, hN₂3, hκ₂_s2, hv_s2, hω_s2, hframe, hXt, hspatial, htemp⟩

/-- Third reduced evolution equation `\label{eq:frenet_kappa2_finite}`: along a local `C⁴` solution
of `SatisfiesAntiparallelVortexPDE ε r_c X`, the normal curvature `κ₂` in the direct interaction
frame satisfies the closed evolution equation with `u = κ₂`, `v = κ₁ - (ε x₁ / (x₁² + r_c²)) n₁`,
and `λ₃ = (v_s / L + ω u) x_{1,s} / √(L² - x_{1,s}²)`. -/
theorem deriv_kappa₂_t_interactionFrame_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {s t : ℝ} (hX : ContDiffAt ℝ 4 (Function.uncurry X) (s, t))
    (hreg : deriv (fun q ↦ X q t) s ≠ 0)
    (hT₁ : |InnerProductGeometry.curveTangent (fun q ↦ X q t) s 0| < 1)
    (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ p in nhds (s, t), SatisfiesAntiparallelVortexPDE ε r_c X p.1 p.2) :
    let u := fun q τ ↦ interactionKappa₂ (fun r ↦ X r τ) q
    let v := fun q τ ↦ frenetVCoeff ε r_c (interactionKappa₁ (fun r ↦ X r τ) q)
      (X q τ 0) (interactionFrameN₁ (fun r ↦ X r τ) q 0)
    let lam₃ := fun q τ ↦
      (deriv (fun r ↦ v r τ) q / ‖deriv (fun r ↦ X r τ) q‖ +
          interactionOmega (fun r ↦ X r τ) q * u q τ) *
        (deriv (fun r ↦ X r τ 0) q /
          Real.sqrt (‖deriv (fun r ↦ X r τ) q‖ ^ 2 - deriv (fun r ↦ X r τ 0) q ^ 2))
    deriv (fun τ ↦ interactionKappa₂ (fun r ↦ X r τ) s) t =
      -deriv (fun q ↦ deriv (fun r ↦ v r t) q / ‖deriv (fun r ↦ X r t) q‖) s /
          ‖deriv (fun r ↦ X r t) s‖ -
        (deriv (interactionOmega (fun r ↦ X r t)) s * u s t +
          2 * interactionOmega (fun r ↦ X r t) s * deriv (fun q ↦ u q t) s) /
          ‖deriv (fun r ↦ X r t) s‖ +
        interactionOmega (fun r ↦ X r t) s ^ 2 * v s t +
        interactionKappa₂ (fun r ↦ X r t) s *
          (u s t * interactionKappa₁ (fun r ↦ X r t) s -
            v s t * interactionKappa₂ (fun r ↦ X r t) s) +
        lam₃ s t * interactionKappa₁ (fun r ↦ X r t) s := by
  intro u v lam₃
  obtain ⟨hT3, hN₁3, hN₂3, hu_s2, hv_s2, hω_s2, hframe, hXt, hspatial, htemp⟩ :=
    interactionFrame_spacetime_setup hX hreg hT₁ hrc hpde
  have hk2 := deriv_kappa₂_t_eq
    (T := fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q)
    (N₁ := fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q)
    (N₂ := fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q)
    (κ₁ := fun q τ ↦ interactionKappa₁ (fun r ↦ X r τ) q)
    (κ₂ := u) (ω := fun q τ ↦ interactionOmega (fun r ↦ X r τ) q)
    (u := u) (v := v) (hX.of_le (by norm_num))
    (hT3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (3 : ℕ)))
    (hN₁3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : ℕ)))
    (hN₂3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : ℕ))) hu_s2 hv_s2
    (hω_s2.differentiableAt two_ne_zero) hframe hXt hspatial htemp
  have hcont_snd : ContinuousAt (fun τ : ℝ ↦ (s, τ)) t := continuousAt_const.prodMk continuousAt_id
  have hlam₃ := lambda₃_interactionFrame_eq
    (κ₁ := fun q τ ↦ interactionKappa₁ (fun r ↦ X r τ) q)
    (κ₂ := u) (ω := fun q τ ↦ interactionOmega (fun r ↦ X r τ) q) (u := u) (v := v)
    (hX.of_le (by norm_num)) (hcont_snd.eventually hframe) hXt
    (hu_s2.differentiableAt two_ne_zero) (hv_s2.differentiableAt two_ne_zero)
    (hasDerivAt_fst_slice (hN₁3.differentiableAt (by simp))).differentiableAt
    (hasDerivAt_fst_slice (hN₂3.differentiableAt (by simp))).differentiableAt
    (hasDerivAt_snd_slice (hN₂3.differentiableAt (by simp))).differentiableAt
    hspatial.self_of_nhds htemp.self_of_nhds hT₁
  rw [hk2, hlam₃]

end ReducedThreeUnknownSystem

section ErrataCounterexamples

private noncomputable def travelingWaveField
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (p.2,
    ‖p.2‖ • vec3Cross ((25 / 4 : ℝ) • e₃) p.2 +
      (‖p.2‖ ^ 2 * p.1 0 / (p.1 0 ^ 2 + 1)) • e₁ -
      (2 * p.1 0 * p.2 0 / (p.1 0 ^ 2 + 1)) • p.2)

private lemma contDiffAt_travelingWaveField {n : WithTop ℕ∞}
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ n travelingWaveField p := by
  have hp1i := contDiffAt_euclidean.mp (contDiffAt_fst (n := n) (p := p))
  have hp2i := contDiffAt_euclidean.mp (contDiffAt_snd (n := n) (p := p))
  have hnv := (contDiffAt_snd (n := n) (p := p)).norm ℝ hp
  have hden : p.1 0 ^ 2 + 1 ≠ 0 := by positivity
  have hcr : ContDiffAt ℝ n
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        vec3Cross ((25 / 4 : ℝ) • e₃) x.2) p := by
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have heq : (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          vec3Cross ((25 / 4 : ℝ) • e₃) x.2 0) =
          fun x ↦ -(25 / 4 : ℝ) * x.2 1 := funext fun x ↦ by simp
      rw [heq]; exact contDiffAt_const.mul (hp2i 1)
    · have heq : (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          vec3Cross ((25 / 4 : ℝ) • e₃) x.2 1) =
          fun x ↦ (25 / 4 : ℝ) * x.2 0 := funext fun x ↦ by simp
      rw [heq]; exact contDiffAt_const.mul (hp2i 0)
    · have heq : (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          vec3Cross ((25 / 4 : ℝ) • e₃) x.2 2) = fun _ ↦ 0 :=
        funext fun x ↦ by simp
      rw [heq]; exact contDiffAt_const
  exact contDiffAt_snd.prodMk (((hnv.smul hcr).add
    ((((hnv.pow 2).mul (hp1i 0)).div (((hp1i 0).pow 2).add contDiffAt_const) hden).smul
      contDiffAt_const)).sub
    ((((contDiffAt_const.mul (hp1i 0)).mul (hp2i 0)).div
      (((hp1i 0).pow 2).add contDiffAt_const) hden).smul contDiffAt_snd))

private lemma exists_smooth_travelingWave_pde_witness :
    ∃ X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffAt ℝ 4 (Function.uncurry X) (0, 0) ∧
      (∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), SatisfiesAntiparallelVortexPDE 1 1 X p.1 p.2) ∧
      X 0 0 = vec3Mk 1 0 0 ∧
      deriv (fun q ↦ X q 0) 0 = vec3Mk 3 0 4 ∧
      deriv (deriv (fun q ↦ X q 0)) 0 = vec3Mk (7 / 2) (375 / 4) (-12) ∧
      deriv (fun τ ↦ X 0 τ) 0 = vec3Mk (-3) 0 (9 / 4) ∧
      (∀ᶠ τ in nhds (0 : ℝ),
        interactionFrameN₁ (fun r ↦ X r τ) 0 = interactionFrameN₁ (fun r ↦ X r 0) (-τ)) := by
  let U : EuclideanSpace ℝ (Fin 3) := (25 / 4 : ℝ) • e₃
  let x₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (vec3Mk 1 0 0, vec3Mk 3 0 4)
  have hv₀_norm : ‖vec3Mk 3 0 4‖ = 5 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_vec3]; simp; norm_num)
  have hv₀_ne : vec3Mk 3 0 4 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; norm_num)
  obtain ⟨δ₀, hδ₀, a, r, L, K, _, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one (contDiffAt_travelingWaveField (p := x₀) hv₀_ne)
  obtain ⟨α, hα0, hα_d⟩ := (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self (NNReal.coe_nonneg r))
  have h0_δ₀ : (0 : ℝ) ∈ Set.Ioo (0 - δ₀) (0 + δ₀) := ⟨by linarith, by linarith⟩
  have hα_open : ∀ ξ ∈ Set.Ioo (0 - δ₀) (0 + δ₀),
      HasDerivAt α (travelingWaveField (α ξ)) ξ :=
    fun ξ hξ ↦ (hα_d ξ (Set.Ioo_subset_Icc_self hξ)).hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
  have hα_cont : ContinuousAt α 0 := (hα_open 0 h0_δ₀).continuousAt
  have h_ev : ∀ᶠ ξ in nhds (0 : ℝ), ξ ∈ Set.Ioo (0 - δ₀) (0 + δ₀) ∧ (α ξ).2 ≠ 0 := by
    have hc2 : ContinuousAt (fun ξ ↦ (α ξ).2) 0 := continuous_snd.continuousAt.comp hα_cont
    filter_upwards [Ioo_mem_nhds h0_δ₀.1 h0_δ₀.2,
      hc2.eventually_ne (by simpa [hα0, x₀] using hv₀_ne)] with ξ h1 h2 using ⟨h1, h2⟩
  rcases Metric.mem_nhds_iff.mp h_ev with ⟨δ, hδ, hball⟩
  have h0I : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hI_mem : ∀ ξ ∈ Set.Ioo (-δ) δ, ξ ∈ Set.Ioo (0 - δ₀) (0 + δ₀) ∧ (α ξ).2 ≠ 0 := fun ξ hξ ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨hξ.1, hξ.2⟩)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun ξ ↦ (α ξ).1
  let V : ℝ → EuclideanSpace ℝ (Fin 3) := fun ξ ↦ (α ξ).2
  have hγV : ∀ ξ ∈ Set.Ioo (-δ) δ, HasDerivAt γ (V ξ) ξ ∧
      HasDerivAt V (‖V ξ‖ • vec3Cross U (V ξ) +
        (‖V ξ‖ ^ 2 * γ ξ 0 / (γ ξ 0 ^ 2 + 1)) • e₁ -
        (2 * γ ξ 0 * V ξ 0 / (γ ξ 0 ^ 2 + 1)) • V ξ) ξ := by
    intro ξ hξ
    have hd := hα_open ξ (hI_mem ξ hξ).1
    exact ⟨(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt ξ hd,
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt ξ hd⟩
  have hα_deq : Set.EqOn (fun ξ ↦ travelingWaveField (α ξ)) (deriv α) (Set.Ioo (-δ) δ) :=
    fun ξ hξ ↦ (hα_open ξ (hI_mem ξ hξ).1).deriv.symm
  have hα_cd : ∀ k : ℕ, ContDiffOn ℝ k α (Set.Ioo (-δ) δ) := fun k ↦ by
    induction k with
    | zero => exact contDiffOn_zero.mpr fun ξ hξ ↦
        (hα_open ξ (hI_mem ξ hξ).1).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun ξ hξ ↦ (hα_open ξ (hI_mem ξ hξ).1).differentiableAt.differentiableWithinAt,
        by simp, ContDiffOn.congr (f := fun ξ ↦ travelingWaveField (α ξ)) ?_ hα_deq.symm⟩
      intro ξ hξ
      exact ((contDiffAt_travelingWaveField (n := k) (hI_mem ξ hξ).2).comp ξ
        (ih.contDiffAt (Ioo_mem_nhds hξ.1 hξ.2))).contDiffWithinAt
  have hα_cd4_0 : ContDiffAt ℝ 4 α 0 := by
    simpa using (hα_cd 4).contDiffAt (Ioo_mem_nhds h0I.1 h0I.2)
  have hy_eq : ∀ ξ ∈ Set.Ioo (-δ) δ, inner ℝ U (V ξ) = ‖V ξ‖ ^ 2 := by
    intro ξ hξ
    let F : ℝ → ℝ := fun q ↦ (-‖V q‖ ^ 2 + inner ℝ U (V q)) * (γ q 0 ^ 2 + 1)
    have hF_d : ∀ q ∈ Set.Ioo (-δ) δ, HasDerivAt F 0 q := fun q hq ↦ by
      obtain ⟨hdγ, hdV⟩ := hγV q hq
      let W := ‖V q‖ • vec3Cross U (V q) + (‖V q‖ ^ 2 * γ q 0 / (γ q 0 ^ 2 + 1)) • e₁ -
        (2 * γ q 0 * V q 0 / (γ q 0 ^ 2 + 1)) • V q
      change HasDerivAt V W q at hdV
      have hden : γ q 0 ^ 2 + 1 ≠ 0 := by positivity
      have hd_in : HasDerivAt (fun u ↦ inner ℝ U (V u)) (inner ℝ U W) q :=
        ((hasDerivAt_const q U).inner ℝ hdV).congr_deriv (by rw [inner_zero_left, add_zero])
      have hd_y := (hdV.norm_sq.neg).add hd_in
      have hd_g : HasDerivAt (fun u ↦ γ u 0 ^ 2 + 1) (2 * γ q 0 * V q 0) q :=
        (((hasDerivAt_vec3_apply hdγ 0).pow 2).add_const 1).congr_deriv (by push_cast; ring)
      have hVW : inner ℝ (V q) W = -(γ q 0 * V q 0 / (γ q 0 ^ 2 + 1)) * ‖V q‖ ^ 2 := by
        dsimp only [W]
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, inner_vec3Cross_self_right,
          mul_zero, zero_add, real_inner_smul_right, inner_vec3_e₁_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hden]; ring
      have hUW : inner ℝ U W = -(2 * γ q 0 * V q 0 / (γ q 0 ^ 2 + 1)) * inner ℝ U (V q) := by
        dsimp only [W]
        have hUe₁ : inner ℝ U e₁ = 0 := by simp [U]
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, inner_vec3Cross_self_left,
          mul_zero, zero_add, real_inner_smul_right, hUe₁, mul_zero, zero_sub,
          real_inner_smul_right, neg_mul]
      refine (hd_y.mul hd_g).congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
      rw [hVW, hUW]; field_simp [hden]; ring
    have hF_const : F ξ = F 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ) δ).isPreconnected
        (fun q hq ↦ (hF_d q hq).differentiableAt.differentiableWithinAt)
        (fun q hq ↦ (hF_d q hq).deriv) hξ h0I
    have hF0 : F 0 = 0 := by
      dsimp only [F, γ, V, U]; rw [hα0]; dsimp only [x₀]
      rw [hv₀_norm, inner_vec3]; simp; ring
    have hden : γ ξ 0 ^ 2 + 1 ≠ 0 := by positivity
    have hy0 : -‖V ξ‖ ^ 2 + inner ℝ U (V ξ) = 0 :=
      (mul_eq_zero.mp (hF0 ▸ hF_const)).resolve_right hden
    linarith
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s t ↦ γ (s - t) + t • U
  have hX_cd4 : ContDiffAt ℝ 4 (Function.uncurry X) (0, 0) := by
    have hsub : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ p.1 - p.2) (0, 0) :=
      contDiffAt_fst.sub contDiffAt_snd
    have hα_comp : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ α (p.1 - p.2)) (0, 0) :=
      (show ContDiffAt ℝ 4 α ((0 : ℝ) - 0) by simpa using hα_cd4_0).comp (0, 0) hsub
    have hγ_comp : ContDiffAt ℝ 4 (fun p : ℝ × ℝ ↦ γ (p.1 - p.2)) (0, 0) :=
      contDiffAt_fst.comp (0, 0) hα_comp
    exact hγ_comp.add (contDiffAt_snd.smul contDiffAt_const)
  have hX_s_deriv : ∀ s t : ℝ, s - t ∈ Set.Ioo (-δ) δ →
      HasDerivAt (fun q ↦ X q t) (V (s - t)) s := by
    intro s t hst
    have hlin : HasDerivAt (fun q ↦ q - t) 1 s := (hasDerivAt_id' s).sub_const t
    exact (((hγV (s - t) hst).1.scomp s hlin).add_const (t • U)).congr_deriv
      (by rw [one_smul])
  have hX_t_deriv : ∀ s t : ℝ, s - t ∈ Set.Ioo (-δ) δ →
      HasDerivAt (fun τ ↦ X s τ) (-V (s - t) + U) t := by
    intro s t hst
    have hlin : HasDerivAt (fun τ ↦ s - τ) (-1) t :=
      ((hasDerivAt_const t s).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have htu : HasDerivAt (fun τ : ℝ ↦ τ • U) U t :=
      ((hasDerivAt_id' t).smul_const U).congr_deriv (one_smul ℝ U)
    exact (((hγV (s - t) hst).1.scomp t hlin).add htu).congr_deriv
      (by rw [neg_one_smul])
  have hpde_ev : ∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), SatisfiesAntiparallelVortexPDE 1 1 X p.1 p.2 := by
    have hsub_mem : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), p.1 - p.2 ∈ Set.Ioo (-δ) δ :=
      (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds
        (by simpa using Ioo_mem_nhds h0I.1 h0I.2)
    filter_upwards [hsub_mem] with ⟨s, t⟩ hst
    dsimp only at hst ⊢
    let ξ := s - t
    have hvn : V ξ ≠ 0 := (hI_mem ξ hst).2
    have hnv : ‖V ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hvn
    have hden : γ ξ 0 ^ 2 + 1 ≠ 0 := by positivity
    have hdXs : deriv (fun q ↦ X q t) s = V ξ := (hX_s_deriv s t hst).deriv
    have hd2Xs : deriv (deriv (fun q ↦ X q t)) s =
        ‖V ξ‖ • vec3Cross U (V ξ) + (‖V ξ‖ ^ 2 * γ ξ 0 / (γ ξ 0 ^ 2 + 1)) • e₁ -
          (2 * γ ξ 0 * V ξ 0 / (γ ξ 0 ^ 2 + 1)) • V ξ := by
      have hev : deriv (fun q ↦ X q t) =ᶠ[nhds s] fun q ↦ V (q - t) := by
        filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds hst.1 hst.2)] with q hq using (hX_s_deriv q t hq).deriv
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun q ↦ q - t) 1 s := (hasDerivAt_id' s).sub_const t
      exact (((hγV ξ hst).2.scomp s hlin).congr_deriv (by rw [one_smul])).deriv
    have hX0 : X s t 0 = γ ξ 0 := by
      dsimp only [X, U, ξ]
      simp
    have hcross_lia :
        vec3Cross (V ξ)
          (‖V ξ‖ • vec3Cross U (V ξ) + (‖V ξ‖ ^ 2 * γ ξ 0 / (γ ξ 0 ^ 2 + 1)) • e₁ -
            (2 * γ ξ 0 * V ξ 0 / (γ ξ 0 ^ 2 + 1)) • V ξ) =
        (‖V ξ‖ ^ 3) • (-V ξ + U) +
          (‖V ξ‖ ^ 2 * γ ξ 0 / (γ ξ 0 ^ 2 + 1)) • vec3Cross (V ξ) e₁ := by
      have hVU : inner ℝ (V ξ) U = ‖V ξ‖ ^ 2 := by rw [real_inner_comm, hy_eq ξ hst]
      rw [vec3Cross_sub_right, vec3Cross_add_right, vec3Cross_smul_right, vec3Cross_smul_right,
        vec3Cross_smul_right, vec3Cross_self, smul_zero, sub_zero, vec3Cross_vec3Cross_right,
        real_inner_self_eq_norm_sq, hVU]
      apply vec3_ext <;> simp <;> ring
    rw [satisfiesAntiparallelVortexPDE_iff, (hX_t_deriv s t hst).deriv,
      antiparallelFilamentRHS_def, liaVelocity_def, interactionVelocity_def,
      interactionFactor_def, hX0, hdXs, hd2Xs, hcross_lia]
    dsimp only [ξ] at hnv hden ⊢
    apply vec3_ext <;>
      · simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, one_pow, one_mul]
        field_simp [hnv, hden]
        ring
  have hX00 : X 0 0 = vec3Mk 1 0 0 := by
    dsimp only [X, γ]; rw [sub_self, hα0]; simp [x₀]
  have hdX_s0 : deriv (fun q ↦ X q 0) 0 = vec3Mk 3 0 4 := by
    rw [(hX_s_deriv 0 0 (by simpa using h0I)).deriv]; dsimp only [V]; rw [sub_self, hα0]
  have hd2X_s0 : deriv (deriv (fun q ↦ X q 0)) 0 = vec3Mk (7 / 2) (375 / 4) (-12) := by
    have hev : deriv (fun q ↦ X q 0) =ᶠ[nhds (0 : ℝ)] V := by
      filter_upwards [Ioo_mem_nhds h0I.1 h0I.2] with q hq
      simpa only [sub_zero] using (hX_s_deriv q 0 (by rwa [sub_zero])).deriv
    rw [hev.deriv_eq, (hγV 0 h0I).2.deriv]
    dsimp only [γ, V, U]; rw [hα0]; dsimp only [x₀]; rw [hv₀_norm]
    apply vec3_ext <;> simp <;> norm_num
  have hdX_t0 : deriv (fun τ ↦ X 0 τ) 0 = vec3Mk (-3) 0 (9 / 4) := by
    rw [(hX_t_deriv 0 0 (by simpa using h0I)).deriv]; dsimp only [V, U]; rw [sub_self, hα0]
    dsimp only [x₀]; apply vec3_ext <;> simp; norm_num
  have hN₁_shift : ∀ᶠ τ in nhds (0 : ℝ),
      interactionFrameN₁ (fun r ↦ X r τ) 0 = interactionFrameN₁ (fun r ↦ X r 0) (-τ) := by
    filter_upwards [continuous_neg.continuousAt.preimage_mem_nhds
      (by simpa using Ioo_mem_nhds h0I.1 h0I.2)] with τ (hτ : -τ ∈ Set.Ioo (-δ) δ)
    have hd1 : deriv (fun r ↦ X r τ) 0 = V (-τ) :=
      by simpa using (hX_s_deriv 0 τ (by simpa using hτ)).deriv
    have hd2 : deriv (fun r ↦ X r 0) (-τ) = V (-τ) :=
      by simpa using (hX_s_deriv (-τ) 0 (by simpa using hτ)).deriv
    have hT_eq : InnerProductGeometry.curveTangent (fun r ↦ X r τ) 0 =
        InnerProductGeometry.curveTangent (fun r ↦ X r 0) (-τ) := by
      rw [InnerProductGeometry.curveTangent_def, InnerProductGeometry.curveTangent_def, hd1, hd2]
    rw [interactionFrameN₁_def, interactionFrameN₁_def, hT_eq]
  exact ⟨X, hX_cd4, hpde_ev, hX00, hdX_s0, hd2X_s0, hdX_t0, hN₁_shift⟩

private lemma witness_frame_evaluations {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hX : ContDiffAt ℝ 4 (Function.uncurry X) (0, 0))
    (hpde : ∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), SatisfiesAntiparallelVortexPDE 1 1 X p.1 p.2)
    (hX00 : X 0 0 = vec3Mk 1 0 0)
    (hdX_s0 : deriv (fun q ↦ X q 0) 0 = vec3Mk 3 0 4)
    (hd2X_s0 : deriv (deriv (fun q ↦ X q 0)) 0 = vec3Mk (7 / 2) (375 / 4) (-12))
    (hdX_t0 : deriv (fun τ ↦ X 0 τ) 0 = vec3Mk (-3) 0 (9 / 4))
    (hN₁_shift : ∀ᶠ τ in nhds (0 : ℝ),
      interactionFrameN₁ (fun r ↦ X r τ) 0 = interactionFrameN₁ (fun r ↦ X r 0) (-τ)) :
    deriv (fun q ↦ X q 0) 0 ≠ 0 ∧
      |InnerProductGeometry.curveTangent (fun r ↦ X r 0) 0 0| < 1 ∧
      ‖deriv (fun q ↦ X q 0) 0‖ = 5 ∧
      deriv (fun q ↦ X q 0 0) 0 = 3 ∧
      Real.sqrt (‖deriv (fun q ↦ X q 0) 0‖ ^ 2 - deriv (fun q ↦ X q 0 0) 0 ^ 2) = 4 ∧
      deriv (fun τ ↦ X 0 τ 0) 0 = -3 ∧
      interactionKappa₁ (fun r ↦ X r 0) 0 = -2 / 5 ∧
      interactionKappa₂ (fun r ↦ X r 0) 0 = 15 / 4 ∧
      interactionOmega (fun r ↦ X r 0) 0 = -45 / 16 ∧
      interactionUCoeff 1 1 (fun r ↦ X r 0) 0 = 15 / 4 ∧
      interactionVCoeff 1 1 (fun r ↦ X r 0) 0 = 0 ∧
      interactionLambda₃ X 0 0 = 225 / 16 ∧
      deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) 0‖) 0 = 15 / 2 := by
  have hX_s4 : ContDiffAt ℝ 4 (fun q ↦ X q 0) 0 :=
    ContDiffAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ) hX
      (contDiffAt_id.prodMk contDiffAt_const)
  have hX_s2 : ContDiffAt ℝ 2 (fun q ↦ X q 0) 0 :=
    hX_s4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ))
  have hX_s1 : DifferentiableAt ℝ (fun q ↦ X q 0) 0 := hX_s2.differentiableAt two_ne_zero
  have hX_t1 : DifferentiableAt ℝ (fun τ ↦ X 0 τ) 0 :=
    (hasDerivAt_snd_slice (hX.differentiableAt (by simp))).differentiableAt
  have hL : ‖deriv (fun q ↦ X q 0) 0‖ = 5 := by
    rw [hdX_s0]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_vec3]; simp; norm_num)
  have hreg : deriv (fun q ↦ X q 0) 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hL]; norm_num)
  have hx1_s : deriv (fun q ↦ X q 0 0) 0 = 3 := by
    rw [← deriv_vec3_apply hX_s1 0, hdX_s0]; simp
  have hx1_t : deriv (fun τ ↦ X 0 τ 0) 0 = -3 := by
    rw [← deriv_vec3_apply hX_t1 0, hdX_t0]; simp
  have hrad : Real.sqrt (‖deriv (fun q ↦ X q 0) 0‖ ^ 2 - deriv (fun q ↦ X q 0 0) 0 ^ 2) = 4 := by
    rw [hL, hx1_s]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hT₁ : |InnerProductGeometry.curveTangent (fun r ↦ X r 0) 0 0| < 1 := by
    rw [abs_curveTangent_zero_lt_one_iff hX_s1 hreg, hL, hx1_s]; norm_num
  have hT00 : InnerProductGeometry.curveTangent (fun r ↦ X r 0) 0 = vec3Mk (3 / 5) 0 (4 / 5) := by
    rw [InnerProductGeometry.curveTangent_def, hL, hdX_s0]
    apply vec3_ext <;> simp <;> norm_num
  have hN₁00 : interactionFrameN₁ (fun r ↦ X r 0) 0 = vec3Mk (-4 / 5) 0 (3 / 5) := by
    have hsq :
        Real.sqrt (1 - InnerProductGeometry.curveTangent (fun r ↦ X r 0) 0 0 ^ 2) = 4 / 5 := by
      rw [hT00]
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
        (by rw [Real.sq_sqrt (by simp; norm_num)]; simp; norm_num)
    rw [interactionFrameN₁_def, hsq, hT00]
    apply vec3_ext <;> simp <;> norm_num
  have hκ₂ : interactionKappa₂ (fun r ↦ X r 0) 0 = 15 / 4 := by
    rw [interactionKappa₂_def,
      kappa₂_interactionFrame_eq hX_t1 hX_s2 hreg hT₁ hpde.self_of_nhds, hrad, hL, hx1_t]
    norm_num
  have hκ₁ : interactionKappa₁ (fun r ↦ X r 0) 0 = -2 / 5 := by
    rw [interactionKappa₁_def, spatialKappa₁_apply,
      InnerProductGeometry.deriv_curveTangent_eq_curveNormalAccel hX_s2 hreg,
      InnerProductGeometry.curveNormalAccel_def, real_inner_smul_left, hL, hdX_s0, hd2X_s0,
      hN₁00, inner_vec3, inner_vec3]
    simp; norm_num
  have hω : interactionOmega (fun r ↦ X r 0) 0 = -45 / 16 := by
    rw [interactionOmega_def, spatialOmega_interactionFrame hX_s2 hreg hT₁,
      ← interactionKappa₂_def, hrad, hκ₂, hx1_s]
    norm_num
  have hu : interactionUCoeff 1 1 (fun r ↦ X r 0) 0 = 15 / 4 := by
    rw [interactionUCoeff_def, interactionFrameN₂_apply_zero, frenetUCoeff_zero_n2, hκ₂]
  have hv : interactionVCoeff 1 1 (fun r ↦ X r 0) 0 = 0 := by
    rw [interactionVCoeff_def, frenetVCoeff_def, interactionFactor_def, hκ₁, hX00, hN₁00]
    simp; norm_num
  have hlam₃ : interactionLambda₃ X 0 0 = 225 / 16 := by
    obtain ⟨_, hN₁_s1, _⟩ := contDiffAt_interactionFrame_spatial (n := 1) hX_s2 hreg hT₁
    have hdN₁_t : deriv (fun τ ↦ interactionFrameN₁ (fun r ↦ X r τ) 0) 0 =
        -deriv (interactionFrameN₁ (fun r ↦ X r 0)) 0 := by
      have hd0 : HasDerivAt (interactionFrameN₁ (fun r ↦ X r 0))
          (deriv (interactionFrameN₁ (fun r ↦ X r 0)) 0) (-(0 : ℝ)) := by
        simpa using (hN₁_s1.differentiableAt one_ne_zero).hasDerivAt
      exact (((hd0.scomp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg).congr_deriv
        (neg_one_smul ℝ _)).congr_of_eventuallyEq hN₁_shift).deriv
    have hω_def : interactionOmega (fun r ↦ X r 0) 0 = ‖deriv (fun q ↦ X q 0) 0‖⁻¹ *
        inner ℝ (deriv (interactionFrameN₁ (fun r ↦ X r 0)) 0)
          (interactionFrameN₂ (fun r ↦ X r 0) 0) := by simp [interactionOmega_def]
    rw [interactionLambda₃_def, temporalLambda₃_apply, hdN₁_t, inner_neg_left]
    have hL_ne : ‖deriv (fun q ↦ X q 0) 0‖ ≠ 0 := by rw [hL]; norm_num
    have hin : inner ℝ (deriv (interactionFrameN₁ (fun r ↦ X r 0)) 0)
        (interactionFrameN₂ (fun r ↦ X r 0) 0) =
        ‖deriv (fun q ↦ X q 0) 0‖ * interactionOmega (fun r ↦ X r 0) 0 := by
      rw [hω_def]; field_simp [hL_ne]
    rw [hin, hL, hω]; norm_num
  have hLt : deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) 0‖) 0 = 15 / 2 := by
    have hpde_s : ∀ᶠ q in nhds (0 : ℝ), SatisfiesAntiparallelVortexPDE 1 1 X q 0 :=
      (continuousAt_id.prodMk continuousAt_const).eventually hpde
    rw [deriv_L_t_interactionFrame_eq
      (hX.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ)))
      (hX_s4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ (4 : ℕ)))
      hreg hT₁ (by rw [hX00]; simp) hpde_s,
      ← interactionKappa₂_def, hX00, hκ₂, hrad]
    simp; norm_num
  exact ⟨hreg, hT₁, hL, hx1_s, hrad, hx1_t, hκ₁, hκ₂, hω, hu, hv, hlam₃, hLt⟩

/-- Smooth local spacetime solution of `SatisfiesAntiparallelVortexPDE 1 1 X` witnessing that the
printed differential equation `\label{eq:omega_t}` (`frenet.tex`, line 93 of `arXiv:2305.08613v1`),
which omits the arclength-time commutator doubling `ω (u κ₁ - v κ₂)`, fails on genuine 3D
solutions. -/
theorem errata_omega_t_counterexample :
    ∃ X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffAt ℝ 4 (Function.uncurry X) (0, 0) ∧
      (∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), SatisfiesAntiparallelVortexPDE 1 1 X p.1 p.2) ∧
      0 < X 0 0 0 ∧
      deriv (fun q ↦ X q 0) 0 ≠ 0 ∧
      |InnerProductGeometry.curveTangent (fun q ↦ X q 0) 0 0| < 1 ∧
      deriv (fun τ ↦ interactionOmega (fun r ↦ X r τ) 0) 0 ≠
        (deriv (interactionUCoeff 1 1 (fun r ↦ X r 0)) 0 * interactionKappa₂ (fun r ↦ X r 0) 0 +
          deriv (interactionVCoeff 1 1 (fun r ↦ X r 0)) 0 * interactionKappa₁ (fun r ↦ X r 0) 0 +
          deriv (fun q ↦ interactionLambda₃ X q 0) 0) / ‖deriv (fun q ↦ X q 0) 0‖ +
          interactionOmega (fun r ↦ X r 0) 0 *
            (-interactionVCoeff 1 1 (fun r ↦ X r 0) 0 * interactionKappa₂ (fun r ↦ X r 0) 0 +
              interactionUCoeff 1 1 (fun r ↦ X r 0) 0 * interactionKappa₁ (fun r ↦ X r 0) 0) := by
  obtain ⟨X, hX, hpde, hX00, hdX_s0, hd2X_s0, hdX_t0, hN₁_shift⟩ :=
    exists_smooth_travelingWave_pde_witness
  obtain ⟨hreg, hT₁, _, _, _, _, hκ₁, hκ₂, hω, _, hv, _, _⟩ :=
    witness_frame_evaluations hX hpde hX00 hdX_s0 hd2X_s0 hdX_t0 hN₁_shift
  refine ⟨X, hX, hpde, by simp [hX00], hreg, hT₁, ?_⟩
  have hrc : X 0 0 0 ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
  obtain ⟨_, hN₁3, hN₂3, hκ₂_s2, hv_s2, _, hframe, hXt, hspatial, htemp⟩ :=
    interactionFrame_spacetime_setup hX hreg hT₁ hrc hpde
  have hu_eq : interactionUCoeff 1 1 (fun r ↦ X r 0) = interactionKappa₂ (fun r ↦ X r 0) := by
    ext q; rw [interactionUCoeff_def, interactionFrameN₂_apply_zero, frenetUCoeff_zero_n2]
  rw [hu_eq]
  have hω_t := deriv_omega_t_eq
    (T := fun q τ ↦ InnerProductGeometry.curveTangent (fun r ↦ X r τ) q)
    (N₁ := fun q τ ↦ interactionFrameN₁ (fun r ↦ X r τ) q)
    (N₂ := fun q τ ↦ interactionFrameN₂ (fun r ↦ X r τ) q)
    (κ₁ := fun q τ ↦ interactionKappa₁ (fun r ↦ X r τ) q)
    (κ₂ := fun q τ ↦ interactionKappa₂ (fun r ↦ X r τ) q)
    (ω := fun q τ ↦ interactionOmega (fun r ↦ X r τ) q)
    (u := fun q τ ↦ interactionKappa₂ (fun r ↦ X r τ) q)
    (v := fun q τ ↦ interactionVCoeff 1 1 (fun r ↦ X r τ) q)
    (hX.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ)))
    (hN₁3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (3 : ℕ)))
    (hN₂3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : ℕ)))
    (hκ₂_s2.differentiableAt two_ne_zero) (hv_s2.differentiableAt two_ne_zero)
    hframe hXt hspatial htemp
  rw [hω_t]
  intro h
  change (deriv (interactionKappa₂ (fun r ↦ X r 0)) 0 * interactionKappa₂ (fun r ↦ X r 0) 0 +
      deriv (interactionVCoeff 1 1 (fun r ↦ X r 0)) 0 * interactionKappa₁ (fun r ↦ X r 0) 0 +
      deriv (fun q ↦ interactionLambda₃ X q 0) 0) / ‖deriv (fun q ↦ X q 0) 0‖ +
    2 * interactionOmega (fun r ↦ X r 0) 0 *
      (interactionKappa₂ (fun r ↦ X r 0) 0 * interactionKappa₁ (fun r ↦ X r 0) 0 -
        interactionVCoeff 1 1 (fun r ↦ X r 0) 0 * interactionKappa₂ (fun r ↦ X r 0) 0) = _ at h
  have hdiff : interactionOmega (fun r ↦ X r 0) 0 *
      (interactionKappa₂ (fun r ↦ X r 0) 0 * interactionKappa₁ (fun r ↦ X r 0) 0 -
        interactionVCoeff 1 1 (fun r ↦ X r 0) 0 * interactionKappa₂ (fun r ↦ X r 0) 0) = 0 := by
    linarith
  rw [hω, hκ₂, hκ₁, hv] at hdiff
  norm_num at hdiff

/-- Smooth local spacetime solution of `SatisfiesAntiparallelVortexPDE 1 1 X` witnessing that on
the direct interaction frame `N₁ = (T₁ T - e₁) / √(1 - T₁²)`, `N₂ = (e₁ ∧ T) / √(1 - T₁²)`,
all six un-repaired printed expressions in `\label{eq:lambda_3_interaction}` (second equality),
`\label{eq:kappa_1_omega}` (both equalities), `\label{eq:frenet_x1_finite}`,
`\label{eq:frenet_L_finite}`, and `frenet.tex` line 126 fail at `(0, 0)`. -/
theorem errata_interactionFrame_counterexamples :
    ∃ X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffAt ℝ 4 (Function.uncurry X) (0, 0) ∧
      (∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), SatisfiesAntiparallelVortexPDE 1 1 X p.1 p.2) ∧
      0 < X 0 0 0 ∧
      deriv (fun q ↦ X q 0) 0 ≠ 0 ∧
      |InnerProductGeometry.curveTangent (fun q ↦ X q 0) 0 0| < 1 ∧
      let L := fun q τ ↦ ‖deriv (fun r ↦ X r τ) q‖
      let rad := Real.sqrt (L 0 0 ^ 2 - deriv (fun q ↦ X q 0 0) 0 ^ 2)
      interactionLambda₃ X 0 0 ≠
          -(deriv (interactionVCoeff 1 1 (fun r ↦ X r 0)) 0 / L 0 0 +
              interactionOmega (fun r ↦ X r 0) 0 * interactionUCoeff 1 1 (fun r ↦ X r 0) 0) *
            (deriv (fun q ↦ X q 0 0) 0 / rad) ∧
        interactionKappa₁ (fun r ↦ X r 0) 0 ≠
          (1 / rad) * deriv (fun q ↦ deriv (fun r ↦ X r 0 0) q / L q 0) 0 ∧
        interactionOmega (fun r ↦ X r 0) 0 ≠
          interactionKappa₂ (fun r ↦ X r 0) 0 * deriv (fun q ↦ X q 0 0) 0 / rad ∧
        deriv (fun τ ↦ X 0 τ 0) 0 ≠ -interactionKappa₂ (fun r ↦ X r 0) 0 * rad ∧
        deriv (fun τ ↦ L 0 τ) 0 ≠
          L 0 0 * 1 * (X 0 0 0 / (X 0 0 0 ^ 2 + 1 ^ 2)) *
            interactionKappa₂ (fun r ↦ X r 0) 0 * rad ∧
        interactionKappa₂ (fun r ↦ X r 0) 0 ≠ L 0 0 * deriv (fun τ ↦ X 0 τ 0) 0 / rad := by
  obtain ⟨X, hX, hpde, hX00, hdX_s0, hd2X_s0, hdX_t0, hN₁_shift⟩ :=
    exists_smooth_travelingWave_pde_witness
  obtain ⟨hreg, hT₁, hL, hx1_s, hrad, hx1_t, hκ₁, hκ₂, hω, hu, _, hlam₃, hLt⟩ :=
    witness_frame_evaluations hX hpde hX00 hdX_s0 hd2X_s0 hdX_t0 hN₁_shift
  refine ⟨X, hX, hpde, by simp [hX00], hreg, hT₁, ?_⟩
  intro L rad
  have hrc : X 0 0 0 ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
  obtain ⟨_, hN₁3, hN₂3, hκ₂_s2, hv_s2, _, hframe, hXt, hspatial, htemp⟩ :=
    interactionFrame_spacetime_setup hX hreg hT₁ hrc hpde
  have hu0 : interactionUCoeff 1 1 (fun r ↦ X r 0) 0 = interactionKappa₂ (fun r ↦ X r 0) 0 := by
    rw [interactionUCoeff_def, interactionFrameN₂_apply_zero, frenetUCoeff_zero_n2]
  have hcont_snd : ContinuousAt (fun τ : ℝ ↦ ((0 : ℝ), τ)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hlam₃_eq : interactionLambda₃ X 0 0 =
      (deriv (interactionVCoeff 1 1 (fun r ↦ X r 0)) 0 / ‖deriv (fun q ↦ X q 0) 0‖ +
        interactionOmega (fun r ↦ X r 0) 0 * interactionKappa₂ (fun r ↦ X r 0) 0) *
        (deriv (fun q ↦ X q 0 0) 0 /
          Real.sqrt (‖deriv (fun q ↦ X q 0) 0‖ ^ 2 - deriv (fun q ↦ X q 0 0) 0 ^ 2)) :=
    lambda₃_interactionFrame_eq
      (κ₁ := fun q τ ↦ interactionKappa₁ (fun r ↦ X r τ) q)
      (κ₂ := fun q τ ↦ interactionKappa₂ (fun r ↦ X r τ) q)
      (ω := fun q τ ↦ interactionOmega (fun r ↦ X r τ) q)
      (u := fun q τ ↦ interactionKappa₂ (fun r ↦ X r τ) q)
      (v := fun q τ ↦ interactionVCoeff 1 1 (fun r ↦ X r τ) q)
      (hX.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ)))
      (hcont_snd.eventually hframe) hXt
      (hκ₂_s2.differentiableAt two_ne_zero) (hv_s2.differentiableAt two_ne_zero)
      (hasDerivAt_fst_slice (hN₁3.differentiableAt (by simp))).differentiableAt
      (hasDerivAt_fst_slice (hN₂3.differentiableAt (by simp))).differentiableAt
      (hasDerivAt_snd_slice (hN₂3.differentiableAt (by simp))).differentiableAt
      hspatial.self_of_nhds htemp.self_of_nhds hT₁
  have hX_s2 : ContDiffAt ℝ 2 (fun q ↦ X q 0) 0 :=
    ContDiffAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ)
      (hX.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ)))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hκ₁_eq := spatialKappa₁_interactionFrame hX_s2 hreg hT₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [L, rad]; rw [hu0]; intro h
    have hsum : 2 * interactionLambda₃ X 0 0 = 0 := by linarith [hlam₃_eq]
    rw [hlam₃] at hsum; norm_num at hsum
  · dsimp only [L, rad]; rw [← interactionKappa₁_def] at hκ₁_eq; rw [hrad] at hκ₁_eq ⊢; intro h
    have hsum : 2 * interactionKappa₁ (fun r ↦ X r 0) 0 = 0 := by linarith [hκ₁_eq]
    rw [hκ₁] at hsum; norm_num at hsum
  · dsimp only [L, rad]; rw [hrad, hω, hκ₂, hx1_s]; norm_num
  · dsimp only [L, rad]; rw [hrad, hx1_t, hκ₂]; norm_num
  · dsimp only [L, rad]; rw [hrad, hLt, hL, hX00, hκ₂]; simp; norm_num
  · dsimp only [L, rad]; rw [hrad, hκ₂, hL, hx1_t]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2305_08613

end
