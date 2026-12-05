module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import Papers.arxiv_2301_07076.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# HJB Quadratic Reduction, Optimal Control Verification, and Riccati ODEs

Formalization of Sections 1 and 2 (including Lemma 1, `\label{f2}`, `\label{AB}`) of
Olga S. Rozanova and Mikhail V. Inyakin, *Properties of moments of density for nonlocal mean field
game equations with a quadratic cost function* (`arXiv:2301.07076`,
`main.tex`, lines 131–197).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Section 1 quadratic optimal control verification**:
  `inner_sub_half_norm_sq_eq`, `inner_sub_half_norm_sq_le`, `inner_sub_half_norm_sq_eq_iff`,
  `hasDerivWithinAt_quadValueFun_comp`, `quadValueFun_hjb_verification_identity`,
  `hjb_verification_identity`, `quadValueFun_hjb_control_le`,
  `quadValueFun_hjb_control_eq_of_feedback`, `exists_feedbackTrajectory_quadValueFun`,
  `quadValueFun_feedback_isOptimal`.
- **Calculus of `quadValueFun`**:
  `laplacian_quadValueFun`, `integrable_quadValueFun_add_mul_of_isJumpDensity`,
  `integrable_quadValueFun_add_sub_mul_of_isJumpDensity`, `integral_quadValueFun_add_sub_mul`,
  `integral_quadValueFun_add_mul_sub`.
- **Lemma 1 (`\label{f2}`, `\label{AB}`)**:
  `isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn`,
  `isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun`,
  `isClassicalHJBSolOn_quadValueFun_iff`, `eqOn_of_isQuadAnsatzODERepairedOn`,
  `eqOn_quadValueFun_of_isClassicalHJBSolOn`.
- **Literal `\label{AB}` counterexamples and joint non-degenerate witness**:
  `not_isClassicalHJBSolOn_of_isQuadAnsatzODELiteralOn_const_c`,
  `not_isClassicalHJBSolOn_of_isQuadAnsatzODELiteralOn_dim_two`,
  `exists_isQuadAnsatzODERepairedOn_and_isClassicalHJBSolOn_dim_two`.

## Source correspondence

- `main.tex`, Section 1 (lines 131–150, `\label{HJB}`): quadratic
  Hamiltonian completion of squares (`inner_sub_half_norm_sq_le`, `inner_sub_half_norm_sq_eq_iff`),
  pathwise HJB verification (`hjb_verification_identity`, `quadValueFun_hjb_verification_identity`),
  and deterministic feedback optimality (`quadValueFun_feedback_isOptimal`).
- `main.tex`, Section 2 (lines 177–197, Lemma 1, `\label{f2}`,
  `\label{AB}`): sufficiency (`isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn`),
  necessity (`isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun`), and uniqueness
  (`eqOn_of_isQuadAnsatzODERepairedOn`, `eqOn_quadValueFun_of_isClassicalHJBSolOn`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory InnerProductSpace Laplacian
open scoped Gradient

/-! ### 1. Calculus of the quadratic value ansatz -/

section QuadValueFunCalculus

variable {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ) (t : ℝ)

/-- The Laplacian of `quadValueFun A B C t` on `EuclideanSpace ℝ (Fin n)` equals the constant
`2 * (n : ℝ) * A t`. -/
@[simp]
theorem laplacian_quadValueFun (x : EuclideanSpace ℝ (Fin n)) :
    Δ (quadValueFun A B C t) x = 2 * (n : ℝ) * A t := by
  have hfn : quadValueFun A B C t =
      (A t • fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) +
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪B t, y⟫_ℝ + C t) := by
    ext y
    simp [quadValueFun_apply, add_assoc]
  have hcd1 : ContDiffAt ℝ 2 (A t • fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
    ((contDiff_norm_sq ℝ).const_smul (A t)).contDiffAt
  have hcd2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪B t, y⟫_ℝ + C t) x :=
    ((innerSL ℝ (B t)).contDiff.add contDiff_const).contDiffAt
  have hlin : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪B t, y⟫_ℝ + C t) x = 0 := by
    have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪B t, y⟫_ℝ + C t) =
        fun _ ↦ innerSL ℝ (B t) := by
      ext y v
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪B t, y⟫_ℝ + C t)
          (innerSL ℝ (B t)) y := (innerSL ℝ (B t)).hasFDerivAt.add_const (C t)
      rw [hd.fderiv]
    rw [TauCeti.laplacian_eq_traceL, hf, fderiv_fun_const, Pi.zero_apply, map_zero]
  rw [hfn, hcd1.laplacian_add hcd2, hlin, add_zero,
    laplacian_smul (A t) (contDiff_norm_sq ℝ).contDiffAt, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin, smul_eq_mul]
  ring

private lemma quadValueFun_add_sub_mul_eq (x z : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    (quadValueFun A B C t (x + z) - quadValueFun A B C t x) * p z =
      2 * A t * ⟪x, p z • z⟫_ℝ + A t * (‖z‖ ^ 2 * p z) + ⟪B t, p z • z⟫_ℝ := by
  simp only [quadValueFun_apply, norm_add_sq_real, inner_add_right, real_inner_smul_right]
  ring

private lemma integrable_inner_mul_of_isJumpDensity
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ ⟪v, p z • z⟫_ℝ) :=
  (innerSL ℝ v).integrable_comp hp.integrable_smul

private lemma integral_inner_mul_of_isJumpDensity
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ⟪v, p z • z⟫_ℝ = ⟪v, jumpFirstMoment p⟫_ℝ := by
  rw [jumpFirstMoment_eq_integral]
  exact (innerSL ℝ v).integral_comp_comm hp.integrable_smul

/-- For a jump density `p`, the difference integrand
`z ↦ (quadValueFun A B C t (x + z) - quadValueFun A B C t x) * p z` is integrable. -/
theorem integrable_quadValueFun_add_sub_mul_of_isJumpDensity
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ (quadValueFun A B C t (x + z) - quadValueFun A B C t x) * p z) := by
  simp_rw [quadValueFun_add_sub_mul_eq A B C t x]
  exact (((integrable_inner_mul_of_isJumpDensity hp x).const_mul (2 * A t)).add
    (hp.integrable_norm_sq_mul.const_mul (A t))).add
    (integrable_inner_mul_of_isJumpDensity hp (B t))

/-- For a jump density `p`, the translated integrand `z ↦ quadValueFun A B C t (x + z) * p z` is
integrable. -/
theorem integrable_quadValueFun_add_mul_of_isJumpDensity
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ quadValueFun A B C t (x + z) * p z) := by
  have hadd := (integrable_quadValueFun_add_sub_mul_of_isJumpDensity A B C t hp x).add
    (hp.integrable.const_mul (quadValueFun A B C t x))
  refine hadd.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- Evaluation of the nonlocal jump integral difference
`∫ z, (quadValueFun A B C t (x + z) - quadValueFun A B C t x) * p z` in terms of the first and
second jump moments of a jump density `p`. -/
theorem integral_quadValueFun_add_sub_mul
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, (quadValueFun A B C t (x + z) - quadValueFun A B C t x) * p z =
      2 * A t * ⟪jumpFirstMoment p, x⟫_ℝ + A t * jumpSecondMoment p +
        ⟪B t, jumpFirstMoment p⟫_ℝ := by
  have h1 : Integrable (fun z ↦ 2 * A t * ⟪x, p z • z⟫_ℝ) :=
    (integrable_inner_mul_of_isJumpDensity hp x).const_mul _
  have h2 : Integrable (fun z ↦ A t * (‖z‖ ^ 2 * p z)) :=
    hp.integrable_norm_sq_mul.const_mul _
  have h12 : Integrable (fun z ↦ 2 * A t * ⟪x, p z • z⟫_ℝ + A t * (‖z‖ ^ 2 * p z)) :=
    h1.add h2
  have h3 : Integrable (fun z ↦ ⟪B t, p z • z⟫_ℝ) :=
    integrable_inner_mul_of_isJumpDensity hp (B t)
  simp_rw [quadValueFun_add_sub_mul_eq A B C t x]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_inner_mul_of_isJumpDensity hp x, integral_inner_mul_of_isJumpDensity hp (B t),
    ← jumpSecondMoment_eq_integral, real_inner_comm x (jumpFirstMoment p)]

/-- Evaluation of `(∫ z, quadValueFun A B C t (x + z) * p z) - quadValueFun A B C t x` for a
jump density `p`. -/
theorem integral_quadValueFun_add_mul_sub
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫ z, quadValueFun A B C t (x + z) * p z) - quadValueFun A B C t x =
      2 * A t * ⟪jumpFirstMoment p, x⟫_ℝ + A t * jumpSecondMoment p +
        ⟪B t, jumpFirstMoment p⟫_ℝ := by
  have hint1 := integrable_quadValueFun_add_mul_of_isJumpDensity A B C t hp x
  have hint2 : Integrable (fun z ↦ quadValueFun A B C t x * p z) :=
    hp.integrable.const_mul _
  have hconst : ∫ z, quadValueFun A B C t x * p z = quadValueFun A B C t x := by
    rw [integral_const_mul, hp.integral_eq_one, mul_one]
  rw [← hconst, ← integral_sub hint1 hint2]
  simp_rw [← sub_mul]
  exact integral_quadValueFun_add_sub_mul A B C t hp x

end QuadValueFunCalculus

/-! ### 2. Section 1: Legendre completion of squares and deterministic HJB verification -/

section OptimalControlVerification

/-- Exact Legendre completion-of-squares identity for the quadratic Hamiltonian:
`⟪q, v⟫_ℝ - ‖v‖ ^ 2 / 2 = ‖q‖ ^ 2 / 2 - ‖v - q‖ ^ 2 / 2`. -/
theorem inner_sub_half_norm_sq_eq {n : ℕ} (q v : EuclideanSpace ℝ (Fin n)) :
    ⟪q, v⟫_ℝ - ‖v‖ ^ 2 / 2 = ‖q‖ ^ 2 / 2 - ‖v - q‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, real_inner_comm v q]
  ring

/-- Pointwise Legendre inequality: `⟪q, v⟫_ℝ - ‖v‖ ^ 2 / 2 ≤ ‖q‖ ^ 2 / 2` for all
`q v : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_sub_half_norm_sq_le {n : ℕ} (q v : EuclideanSpace ℝ (Fin n)) :
    ⟪q, v⟫_ℝ - ‖v‖ ^ 2 / 2 ≤ ‖q‖ ^ 2 / 2 := by
  rw [inner_sub_half_norm_sq_eq]
  linarith [sq_nonneg ‖v - q‖]

/-- Characterization of equality in the pointwise Legendre completion-of-squares bound:
`⟪q, v⟫_ℝ - ‖v‖ ^ 2 / 2 = ‖q‖ ^ 2 / 2 ↔ v = q`. -/
theorem inner_sub_half_norm_sq_eq_iff {n : ℕ} (q v : EuclideanSpace ℝ (Fin n)) :
    ⟪q, v⟫_ℝ - ‖v‖ ^ 2 / 2 = ‖q‖ ^ 2 / 2 ↔ v = q := by
  rw [inner_sub_half_norm_sq_eq, sub_eq_self, div_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
  norm_num

/-- Total time derivative of `s ↦ quadValueFun A B C s (x s)` along a controlled trajectory
`x' = α` when `(A, B, C)` solves the deterministic (`δ = 0`, `lam = 0`) ansatz ODE system. -/
theorem hasDerivWithinAt_quadValueFun_comp {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {I : Set ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    {x α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p 0 0 T I A B C)
    (hx : ∀ t ∈ I, HasDerivWithinAt x (α t) I t) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ quadValueFun A B C s (x s))
      (-(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) -
        ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2)
      I t := by
  rcases (isQuadAnsatzODERepairedOn_iff.mp hode) with ⟨hA, hB, hC, _⟩
  have hAt : HasDerivWithinAt A (-a t + 0 * A t + (-2) * A t ^ 2) I t :=
    ODE.isRiccatiSolOn_iff.mp hA t ht
  have hfn : (fun s ↦ quadValueFun A B C s (x s)) =
      fun s ↦ A s * ‖x s‖ ^ 2 + ⟪B s, x s⟫_ℝ + C s :=
    funext fun s ↦ quadValueFun_apply A B C s (x s)
  rw [hfn]
  have hd : HasDerivWithinAt (fun s ↦ A s * ‖x s‖ ^ 2 + ⟪B s, x s⟫_ℝ + C s)
      (((-a t + 0 * A t + (-2) * A t ^ 2) * ‖x t‖ ^ 2 + A t * (2 * ⟪x t, α t⟫_ℝ)) +
        (⟪B t, α t⟫_ℝ + ⟪(-2 * A t) • B t - (2 * 0 * A t) • jumpFirstMoment p - b t, x t⟫_ℝ) +
        (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * 0 ^ 2 * A t -
          0 * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t))
      I t :=
    ((hAt.mul (hx t ht).norm_sq).add ((hB t ht).inner ℝ (hx t ht))).add (hC t ht)
  refine hd.congr_deriv ?_
  rw [gradient_quadValueFun, quadCost_apply, norm_sub_sq_real, norm_add_sq_real, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (B t) (x t), real_inner_comm (x t) (α t), real_inner_comm (B t) (α t)]
  ring

private lemma intervalIntegrable_quadCost_comp {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hx : ContinuousOn x (Set.Icc 0 T))
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hc : IntervalIntegrable c volume 0 T) :
    IntervalIntegrable (fun t ↦ quadCost a b c t (x t)) volume 0 T := by
  have ha' : IntervalIntegrable (fun t ↦ a t * ‖x t‖ ^ 2) volume 0 T := by
    have hcont : ContinuousOn (fun t ↦ ‖x t‖ ^ 2) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      exact (continuous_norm.pow 2).comp_continuousOn hx
    exact ha.mul_continuousOn hcont
  have hb' : IntervalIntegrable (fun t ↦ ⟪b t, x t⟫_ℝ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hb ⊢
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
    refine (hb.norm.const_mul M).mono' ?_ ?_
    · exact continuous_inner.comp_aestronglyMeasurable
        (hb.aestronglyMeasurable.prodMk
          ((hx.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      calc |⟪b t, x t⟫_ℝ| ≤ ‖b t‖ * ‖x t‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖b t‖ * M := mul_le_mul_of_nonneg_left (hM t (Set.Ioc_subset_Icc_self ht))
            (norm_nonneg _)
        _ = M * ‖b t‖ := mul_comm _ _
  have hfn : (fun t ↦ quadCost a b c t (x t)) =
      fun t ↦ a t * ‖x t‖ ^ 2 + ⟪b t, x t⟫_ℝ + c t := funext fun t ↦ quadCost_apply a b c t (x t)
  rw [hfn]
  exact (ha'.add hb').add hc

private lemma intervalIntegrable_half_norm_sub_sq {n : ℕ} {T : ℝ}
    {α g : ℝ → EuclideanSpace ℝ (Fin n)} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hα : IntervalIntegrable α volume 0 T)
    (hα2 : IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2) volume 0 T) :
    IntervalIntegrable (fun t ↦ ‖α t - g t‖ ^ 2 / 2) volume 0 T := by
  have hg2 : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume 0 T :=
    ((continuous_norm.pow 2).comp_continuousOn hg).intervalIntegrable_of_Icc hT
  have hinner : IntervalIntegrable (fun t ↦ 2 * ⟪α t, g t⟫_ℝ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hα ⊢
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (hα.norm.const_mul (2 * M)).mono' ?_ ?_
    · exact (continuous_inner.comp_aestronglyMeasurable
        (hα.aestronglyMeasurable.prodMk
          ((hg.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self))).const_mul
        2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * |⟪α t, g t⟫_ℝ| ≤ 2 * (‖α t‖ * ‖g t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ 2 * (‖α t‖ * M) := by
            gcongr
            exact hM t (Set.Ioc_subset_Icc_self ht)
        _ = 2 * M * ‖α t‖ := by ring
  have hfn : (fun t ↦ ‖α t - g t‖ ^ 2 / 2) =
      fun t ↦ (‖α t‖ ^ 2 - 2 * ⟪α t, g t⟫_ℝ + ‖g t‖ ^ 2) / 2 := by
    ext t
    rw [norm_sub_sq_real]
  rw [hfn]
  exact ((hα2.sub hinner).add hg2).div_const 2

/-- **Pathwise HJB verification identity** for the quadratic ansatz `quadValueFun A B C`:
if `(A, B, C)` solves the deterministic ansatz ODE system `IsQuadAnsatzODERepairedOn ... 0 0` on
`[0, T]` (`0 ≤ T`) and `x' = α` on `[0, T]`, then the deterministic quadratic control functional
equals `quadValueFun A B C 0 (x 0)` minus the control discrepancy `∫₀ᵀ ‖α t - ∇ Φ(t, x t)‖² / 2`. -/
theorem quadValueFun_hjb_verification_identity {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    {x α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T)
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p 0 0 T (Set.Icc 0 T) A B C)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (α t) (Set.Icc 0 T) t)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hc : IntervalIntegrable c volume 0 T)
    (hα : IntervalIntegrable α volume 0 T)
    (hα2 : IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) +
        quadTerminalCost AT BT CT (x T) =
      quadValueFun A B C 0 (x 0) -
        ∫ t in (0 : ℝ)..T, ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2 := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := hode.1.continuousOn
  have hB_cont : ContinuousOn B (Set.Icc 0 T) :=
    fun t ht ↦ (hode.2.1 t ht).continuousWithinAt
  have hg_cont : ContinuousOn (fun t ↦ ∇ (quadValueFun A B C t) (x t)) (Set.Icc 0 T) := by
    have hfn : (fun t ↦ ∇ (quadValueFun A B C t) (x t)) =
        fun t ↦ (2 * A t) • x t + B t := funext fun t ↦ gradient_quadValueFun A B C t (x t)
    rw [hfn]
    exact ((continuousOn_const.mul hA_cont).smul hx_cont).add hB_cont
  have hrun_int :
      IntervalIntegrable (fun t ↦ -‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) volume 0 T :=
    ((hα2.neg).div_const 2).add (intervalIntegrable_quadCost_comp hT hx_cont ha hb hc)
  have hrun_neg_int :
      IntervalIntegrable (fun t ↦ -(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) volume 0 T :=
    hrun_int.neg
  have herr_int :
      IntervalIntegrable (fun t ↦ ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2)
        volume 0 T :=
    intervalIntegrable_half_norm_sub_sq hT hg_cont hα hα2
  have hdiff_int :
      IntervalIntegrable
        (fun t ↦ -(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) -
          ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2)
        volume 0 T :=
    hrun_neg_int.sub herr_int
  have htot_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ quadValueFun A B C s (x s))
        (-(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) -
          ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2)
        (Set.Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_quadValueFun_comp hode hx ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht ↦ (htot_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (htot_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    hdiff_int
  rw [intervalIntegral.integral_sub hrun_neg_int herr_int] at hftc
  have hneg :
      ∫ t in (0 : ℝ)..T, -(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) =
        -∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) :=
    intervalIntegral.integral_neg
  rw [hneg] at hftc
  have hterm : quadValueFun A B C T (x T) = quadTerminalCost AT BT CT (x T) := by
    rcases hode.2.2.2 ⟨hT, le_rfl⟩ with ⟨hAT, hBT, hCT⟩
    simp [quadValueFun_apply, quadTerminalCost_apply, hAT, hBT, hCT]
  linarith

/-- **General pathwise HJB verification identity** for any deterministic classical HJB solution `Φ`
(`δ = 0`, `lam = 0`) that is jointly differentiable along `(t, x t)` with continuous spatial
gradient along the trajectory. -/
theorem hjb_verification_identity {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {x α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T)
    (hΦ : IsClassicalHJBSolOn a b c AT BT CT p 0 0 T (Set.Icc 0 T) Φ)
    (hΦ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (Function.uncurry Φ) (t, x t))
    (hgrad_cont : ContinuousOn (fun t ↦ ∇ (Φ t) (x t)) (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (α t) (Set.Icc 0 T) t)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hc : IntervalIntegrable c volume 0 T)
    (hα : IntervalIntegrable α volume 0 T)
    (hα2 : IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) +
        quadTerminalCost AT BT CT (x T) =
      Φ 0 (x 0) - ∫ t in (0 : ℝ)..T, ‖α t - ∇ (Φ t) (x t)‖ ^ 2 / 2 := by
  rcases hT.eq_or_lt with rfl | hTpos
  · have hterm := hΦ.2 ⟨le_rfl, le_rfl⟩ (x 0)
    simp [hterm]
  · have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦ (hx t ht).continuousWithinAt
    have hrun_int :
        IntervalIntegrable (fun t ↦ -‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) volume 0 T :=
      ((hα2.neg).div_const 2).add (intervalIntegrable_quadCost_comp hT hx_cont ha hb hc)
    have hrun_neg_int :
        IntervalIntegrable (fun t ↦ -(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) volume 0 T :=
      hrun_int.neg
    have herr_int :
        IntervalIntegrable (fun t ↦ ‖α t - ∇ (Φ t) (x t)‖ ^ 2 / 2) volume 0 T :=
      intervalIntegrable_half_norm_sub_sq hT hgrad_cont hα hα2
    have hdiff_int :
        IntervalIntegrable
          (fun t ↦ -(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) -
            ‖α t - ∇ (Φ t) (x t)‖ ^ 2 / 2)
          volume 0 T :=
      hrun_neg_int.sub herr_int
    have htot_deriv : ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ Φ s (x s))
          (-(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) - ‖α t - ∇ (Φ t) (x t)‖ ^ 2 / 2)
          (Set.Icc 0 T) t := by
      intro t ht
      set L := fderiv ℝ (Function.uncurry Φ) (t, x t)
      have hL : HasFDerivAt (Function.uncurry Φ) L (t, x t) := (hΦ_diff t ht).hasFDerivAt
      have ht_deriv : HasDerivWithinAt (fun s ↦ Φ s (x t)) (L (1, 0)) (Set.Icc 0 T) t := by
        have hpath : HasDerivAt (fun s : ℝ ↦ (s, x t))
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (x t))
        exact (hL.comp_hasDerivAt t hpath).hasDerivWithinAt
      have hL10 : L (1, 0) = -(1 / 2 * ‖∇ (Φ t) (x t)‖ ^ 2 + quadCost a b c t (x t)) := by
        have hsol := ((hΦ.1 t ht).2 (x t)).2
        have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t := uniqueDiffOn_Icc hTpos t ht
        have heq := (ht_deriv.derivWithin hu).symm.trans (hsol.derivWithin hu)
        simpa using heq
      have hx_fderiv : HasFDerivAt (Φ t) (L.comp (ContinuousLinearMap.inr ℝ ℝ _)) (x t) := by
        have hpath : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y))
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) (x t) :=
          (hasFDerivAt_const t (x t)).prodMk (hasFDerivAt_id (x t))
        exact hL.comp (x t) hpath
      have hL0v : L (0, α t) = ⟪∇ (Φ t) (x t), α t⟫_ℝ := by
        change (L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (α t) = _
        rw [← hx_fderiv.fderiv, inner_gradient_left]
      have hpath_within :
          HasDerivWithinAt (fun s ↦ (s, x s)) (1, α t) (Set.Icc 0 T) t :=
        (hasDerivWithinAt_id t (Set.Icc 0 T)).prodMk (hx t ht)
      have hcomp : HasDerivWithinAt (fun s ↦ Φ s (x s)) (L (1, α t)) (Set.Icc 0 T) t :=
        (hL.comp_hasDerivWithinAt t hpath_within).congr (fun _ _ ↦ rfl) rfl
      refine hcomp.congr_deriv ?_
      have hsplit : (1, α t) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, α t) := by
        ext <;> simp
      rw [hsplit, map_add, hL10, hL0v, norm_sub_sq_real, real_inner_comm (α t) (∇ (Φ t) (x t))]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun t ht ↦ (htot_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (htot_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      hdiff_int
    rw [intervalIntegral.integral_sub hrun_neg_int herr_int] at hftc
    have hneg :
        ∫ t in (0 : ℝ)..T, -(-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) =
          -∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t)) :=
      intervalIntegral.integral_neg
    rw [hneg] at hftc
    have hterm := hΦ.2 ⟨hT, le_rfl⟩ (x T)
    linarith

/-- **Upper bound of deterministic HJB verification**: any admissible controlled trajectory `(x, α)`
starting at `x 0` achieves objective at most `quadValueFun A B C 0 (x 0)`. -/
theorem quadValueFun_hjb_control_le {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    {x α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T)
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p 0 0 T (Set.Icc 0 T) A B C)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (α t) (Set.Icc 0 T) t)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hc : IntervalIntegrable c volume 0 T)
    (hα : IntervalIntegrable α volume 0 T)
    (hα2 : IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) +
        quadTerminalCost AT BT CT (x T) ≤
      quadValueFun A B C 0 (x 0) := by
  rw [quadValueFun_hjb_verification_identity hT hode hx ha hb hc hα hα2]
  have hnonneg :
      0 ≤ ∫ t in (0 : ℝ)..T, ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2 :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ by positivity
  linarith

/-- **Exact attainment under feedback control**: if `α t = ∇ (quadValueFun A B C t) (x t)` on
`[0, T]` along a solution `x' = α`, then `α` and `‖α ·‖²` are automatically interval integrable
on `[0, T]` and the deterministic control objective equals `quadValueFun A B C 0 (x 0)`. -/
theorem quadValueFun_hjb_control_eq_of_feedback {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    {x α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T)
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p 0 0 T (Set.Icc 0 T) A B C)
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (α t) (Set.Icc 0 T) t)
    (hfb : ∀ t ∈ Set.Icc 0 T, α t = ∇ (quadValueFun A B C t) (x t))
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hc : IntervalIntegrable c volume 0 T) :
    (∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) +
        quadTerminalCost AT BT CT (x T) =
      quadValueFun A B C 0 (x 0) := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := hode.1.continuousOn
  have hB_cont : ContinuousOn B (Set.Icc 0 T) :=
    fun t ht ↦ (hode.2.1 t ht).continuousWithinAt
  have hα_cont : ContinuousOn α (Set.Icc 0 T) := by
    refine ContinuousOn.congr ?_ hfb
    have hfn : (fun t ↦ ∇ (quadValueFun A B C t) (x t)) =
        fun t ↦ (2 * A t) • x t + B t := funext fun t ↦ gradient_quadValueFun A B C t (x t)
    rw [hfn]
    exact ((continuousOn_const.mul hA_cont).smul hx_cont).add hB_cont
  have hα_int : IntervalIntegrable α volume 0 T := hα_cont.intervalIntegrable_of_Icc hT
  have hα2_int : IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2) volume 0 T :=
    ((continuous_norm.pow 2).comp_continuousOn hα_cont).intervalIntegrable_of_Icc hT
  rw [quadValueFun_hjb_verification_identity hT hode hx ha hb hc hα_int hα2_int]
  have hzero : ∫ t in (0 : ℝ)..T, ‖α t - ∇ (quadValueFun A B C t) (x t)‖ ^ 2 / 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hT] at ht
    simp [hfb t ht]
  rw [hzero, sub_zero]

/-- **Existence of the closed-loop feedback trajectory**: for any solution `(A, B, C)` of the
deterministic ansatz ODE system on `[0, T]` and any initial state `x₀`, there exists a
trajectory `x` starting at `x 0 = x₀` solving `x'(t) = ∇ (quadValueFun A B C t) (x t)` on
`[0, T]`. -/
theorem exists_feedbackTrajectory_quadValueFun {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p 0 0 T (Set.Icc 0 T) A B C)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (∇ (quadValueFun A B C t) (x t)) (Set.Icc 0 T) t := by
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := hode.1.continuousOn
  have hB_cont : ContinuousOn B (Set.Icc 0 T) :=
    fun t ht ↦ (hode.2.1 t ht).continuousWithinAt
  let R : ℝ → ℝ := fun t ↦ 2 * ∫ s in (0 : ℝ)..t, A s
  have hR_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (2 * A t) (Set.Icc 0 T) t := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hA_int : IntervalIntegrable A volume 0 t := (hA_cont.mono hsub).intervalIntegrable
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    have hI := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 T)
      (t := Set.Icc 0 T) hA_int
      (hA_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hA_cont t ht)
    exact hI.const_mul 2
  have hR_cont : ContinuousOn R (Set.Icc 0 T) := fun t ht ↦ (hR_deriv t ht).continuousWithinAt
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Real.exp (-R s) • B s
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hR_cont.neg).smul hB_cont
  let Y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s
  have hY_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Y (g t) (Set.Icc 0 T) t := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hg_int : IntervalIntegrable g volume 0 t := (hg_cont.mono hsub).intervalIntegrable
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    have hI := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 T)
      (t := Set.Icc 0 T) hg_int
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg_cont t ht)
    exact hI.const_add x₀
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.exp (R t) • Y t
  refine ⟨x, ?_, fun t ht ↦ ?_⟩
  · simp [x, Y, R]
  · have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (R s)) (Real.exp (R t) * (2 * A t))
        (Set.Icc 0 T) t := (hR_deriv t ht).exp
    have hprod := hexp_deriv.smul (hY_deriv t ht)
    refine hprod.congr_deriv ?_
    rw [gradient_quadValueFun]
    have hcancel : Real.exp (R t) * Real.exp (-R t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (R t) • g t + (Real.exp (R t) * (2 * A t)) • Y t
        = (Real.exp (R t) * Real.exp (-R t)) • B t + (2 * A t) • (Real.exp (R t) • Y t) := by
          simp only [g, smul_smul]
          ring_nf
      _ = (2 * A t) • x t + B t := by rw [hcancel, one_smul, add_comm]

/-- **Optimality of the quadratic feedback control**: for any initial state `x₀`, the feedback
pair `(x*, α*)` with `α* t = ∇ (quadValueFun A B C t) (x* t) = (2 * A t) • x* t + B t` exists
and maximizes the deterministic quadratic control functional over all admissible controlled
trajectories `(x, α)` starting at `x₀`. -/
theorem quadValueFun_feedback_isOptimal {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p 0 0 T (Set.Icc 0 T) A B C)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hc : IntervalIntegrable c volume 0 T) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x_opt α_opt : ℝ → EuclideanSpace ℝ (Fin n),
      x_opt 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        α_opt t = ∇ (quadValueFun A B C t) (x_opt t) ∧
        HasDerivWithinAt x_opt (α_opt t) (Set.Icc 0 T) t) ∧
      ∀ x α : ℝ → EuclideanSpace ℝ (Fin n),
        x 0 = x₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (α t) (Set.Icc 0 T) t) →
        IntervalIntegrable α volume 0 T →
        IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2) volume 0 T →
        (∫ t in (0 : ℝ)..T, (-‖α t‖ ^ 2 / 2 + quadCost a b c t (x t))) +
            quadTerminalCost AT BT CT (x T) ≤
          (∫ t in (0 : ℝ)..T, (-‖α_opt t‖ ^ 2 / 2 + quadCost a b c t (x_opt t))) +
            quadTerminalCost AT BT CT (x_opt T) := by
  obtain ⟨x_opt, hx0, hxd⟩ := exists_feedbackTrajectory_quadValueFun hode x₀
  let α_opt : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ∇ (quadValueFun A B C t) (x_opt t)
  refine ⟨x_opt, α_opt, hx0, fun t ht ↦ ⟨rfl, hxd t ht⟩, fun x α hx0' hxd' hα hα2 ↦ ?_⟩
  have hopt_eq :
      (∫ t in (0 : ℝ)..T, (-‖α_opt t‖ ^ 2 / 2 + quadCost a b c t (x_opt t))) +
          quadTerminalCost AT BT CT (x_opt T) =
        quadValueFun A B C 0 x₀ := by
    rw [← hx0]
    exact quadValueFun_hjb_control_eq_of_feedback hT hode hxd (fun _ _ ↦ rfl) ha hb hc
  rw [hopt_eq, ← hx0']
  exact quadValueFun_hjb_control_le hT hode hxd' ha hb hc hα hα2

end OptimalControlVerification

/-! ### 3. Lemma 1 (`\label{f2}`, `\label{AB}`): HJB–ODE equivalence and uniqueness -/

section Lemma1

/-- Sufficiency of the quadratic-ansatz ODE system: if `p` is a jump density and `(A, B, C)`
solves `IsQuadAnsatzODERepairedOn` on `I`, then `quadValueFun A B C` is a classical solution of the
nonlocal HJB equation `IsClassicalHJBSolOn` on `I`. -/
theorem isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn
    {n : ℕ} {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ}
    {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ} {I : Set ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hp : IsJumpDensity p)
    (hode : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T I A B C) :
    IsClassicalHJBSolOn a b c AT BT CT p δ lam T I (quadValueFun A B C) := by
  rcases isQuadAnsatzODERepairedOn_iff.mp hode with ⟨hA, hB, hC, hT⟩
  rw [isClassicalHJBSolOn_iff]
  refine ⟨fun t ht ↦ ⟨contDiff_quadValueFun A B C t 2, fun x ↦ ?_⟩, fun hTI x ↦ ?_⟩
  · refine ⟨integrable_quadValueFun_add_mul_of_isJumpDensity A B C t hp x, ?_⟩
    have hAt : HasDerivWithinAt A (-a t + 0 * A t + (-2) * A t ^ 2) I t :=
      ODE.isRiccatiSolOn_iff.mp hA t ht
    have hfn : (fun s ↦ quadValueFun A B C s x) =
        fun s ↦ A s * ‖x‖ ^ 2 + ⟪B s, x⟫_ℝ + C s :=
      funext fun s ↦ quadValueFun_apply A B C s x
    rw [hfn]
    have hd : HasDerivWithinAt (fun s ↦ A s * ‖x‖ ^ 2 + ⟪B s, x⟫_ℝ + C s)
        (((-a t + 0 * A t + (-2) * A t ^ 2) * ‖x‖ ^ 2 +
          (⟪B t, 0⟫_ℝ + ⟪(-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t, x⟫_ℝ)) +
          (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
            lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t))
        I t :=
      ((hAt.mul_const (‖x‖ ^ 2)).add ((hB t ht).inner ℝ
        (hasDerivWithinAt_const t I x))).add (hC t ht)
    refine hd.congr_deriv ?_
    rw [gradient_quadValueFun, laplacian_quadValueFun,
      integral_quadValueFun_add_mul_sub A B C t hp x,
      quadCost_apply, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [inner_zero_right, inner_sub_left, real_inner_smul_left,
      real_inner_comm x (B t), real_inner_comm (B t) (jumpFirstMoment p)]
    ring
  · rcases hT hTI with ⟨hAT, hBT, hCT⟩
    simp [quadValueFun_apply, quadTerminalCost_apply, hAT, hBT, hCT]

private lemma quadValueFun_eq_sum_basis {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [PiLp.inner_apply, EuclideanSpace.single, Pi.single_apply]

/-- Necessity of the quadratic-ansatz ODE system: for positive dimension `0 < n` and a jump
density `p`, if `quadValueFun A B C` is a classical solution of `IsClassicalHJBSolOn` on `I`,
then `(A, B, C)` solves `IsQuadAnsatzODERepairedOn` on `I`. -/
theorem isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun
    {n : ℕ} (hn : 0 < n) {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ}
    {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ} {I : Set ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hp : IsJumpDensity p)
    (hsol : IsClassicalHJBSolOn a b c AT BT CT p δ lam T I (quadValueFun A B C)) :
    IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T I A B C := by
  rcases isClassicalHJBSolOn_iff.mp hsol with ⟨hPDE, hterm⟩
  have hpoint : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun s ↦ A s * ‖x‖ ^ 2 + ⟪B s, x⟫_ℝ + C s)
        ((-a t - 2 * A t ^ 2) * ‖x‖ ^ 2 +
          ⟪(-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t, x⟫_ℝ +
          (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
            lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t))
        I t := by
    intro t ht x
    have hraw := ((hPDE t ht).2 x).2
    have hfn : (fun s ↦ quadValueFun A B C s x) =
        fun s ↦ A s * ‖x‖ ^ 2 + ⟪B s, x⟫_ℝ + C s :=
      funext fun s ↦ quadValueFun_apply A B C s x
    rw [hfn] at hraw
    refine hraw.congr_deriv ?_
    rw [gradient_quadValueFun, laplacian_quadValueFun,
      integral_quadValueFun_add_mul_sub A B C t hp x,
      quadCost_apply, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_comm x (B t),
      real_inner_comm (B t) (jumpFirstMoment p)]
    ring
  have hC : ∀ t ∈ I, HasDerivWithinAt C
      (-1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
        lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
      I t := by
    intro t ht
    simpa using hpoint t ht 0
  have hAB_pt : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun s ↦ A s * ‖x‖ ^ 2 + ⟪B s, x⟫_ℝ)
        ((-a t - 2 * A t ^ 2) * ‖x‖ ^ 2 +
          ⟪(-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t, x⟫_ℝ)
        I t := by
    intro t ht x
    refine (((hpoint t ht x).sub (hC t ht)).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · simp only [Pi.sub_apply]
      ring
    · simp only [Pi.sub_apply]
      ring
    · ring
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm : ∀ i, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have hB : ∀ t ∈ I, HasDerivWithinAt B
      ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t) I t := by
    intro t ht
    set B' := (-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b t
    have hcoord : ∀ i : Fin n,
        HasDerivWithinAt (fun s ↦ ⟪B s, e i⟫_ℝ) ⟪B', e i⟫_ℝ I t := by
      intro i
      have hp_pos := hAB_pt t ht (e i)
      have hp_neg := hAB_pt t ht (-(e i))
      refine (((hp_pos.sub hp_neg).const_mul (2⁻¹ : ℝ)).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
      · simp only [Pi.sub_apply, norm_neg, inner_neg_right]
        ring
      · simp only [Pi.sub_apply, norm_neg, inner_neg_right]
        ring
      · rw [norm_neg, inner_neg_right]
        ring
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
      fun i _ ↦ (hcoord i).smul_const (e i)
    have hB_eq : (fun s ↦ ∑ i : Fin n, ⟪B s, e i⟫_ℝ • e i) = B :=
      funext fun s ↦ (quadValueFun_eq_sum_basis (B s)).symm
    rw [hB_eq, ← quadValueFun_eq_sum_basis B'] at hsum
    exact hsum
  have hA : ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A I := by
    rw [ODE.isRiccatiSolOn_iff]
    intro t ht
    let i₀ : Fin n := ⟨0, hn⟩
    have hp_pos := hAB_pt t ht (e i₀)
    have hp_neg := hAB_pt t ht (-(e i₀))
    refine (((hp_pos.add hp_neg).const_mul (2⁻¹ : ℝ)).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
    · simp only [Pi.add_apply, norm_neg, he_norm i₀, inner_neg_right]
      ring
    · simp only [Pi.add_apply, norm_neg, he_norm i₀, inner_neg_right]
      ring
    · rw [norm_neg, he_norm i₀, inner_neg_right]
      ring
  refine isQuadAnsatzODERepairedOn_iff.mpr ⟨hA, hB, hC, fun hTI ↦ ?_⟩
  have hT_eq : ∀ x, A T * ‖x‖ ^ 2 + ⟪B T, x⟫_ℝ + C T = AT * ‖x‖ ^ 2 + ⟪BT, x⟫_ℝ + CT :=
    fun x ↦ by simpa [quadValueFun_apply, quadTerminalCost_apply] using hterm hTI x
  have hCT : C T = CT := by simpa using hT_eq 0
  have hAB_eq : ∀ x, A T * ‖x‖ ^ 2 + ⟪B T, x⟫_ℝ = AT * ‖x‖ ^ 2 + ⟪BT, x⟫_ℝ := fun x ↦ by
    have := hT_eq x
    linarith
  have hAT : A T = AT := by
    let i₀ : Fin n := ⟨0, hn⟩
    have h1 := hAB_eq (e i₀)
    have h2 := hAB_eq (-(e i₀))
    rw [norm_neg, he_norm i₀, inner_neg_right, inner_neg_right] at h2
    rw [he_norm i₀] at h1
    linarith
  have hBT : B T = BT := by
    rw [quadValueFun_eq_sum_basis (B T), quadValueFun_eq_sum_basis BT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := hAB_eq (e i)
    have h2 := hAB_eq (-(e i))
    rw [norm_neg, inner_neg_right, inner_neg_right] at h2
    have hi : ⟪B T, e i⟫_ℝ = ⟪BT, e i⟫_ℝ := by linarith
    rw [hi]
  exact ⟨hAT, hBT, hCT⟩

/-- Equivalence between quadratic classical HJB solutions and ODE solutions: for positive dimension
`0 < n` and a jump density `p`, `quadValueFun A B C` satisfies `IsClassicalHJBSolOn` on `I` if and
only if `(A, B, C)` solves `IsQuadAnsatzODERepairedOn` on `I`. -/
theorem isClassicalHJBSolOn_quadValueFun_iff
    {n : ℕ} (hn : 0 < n) {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ}
    {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ} {I : Set ℝ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hp : IsJumpDensity p) :
    IsClassicalHJBSolOn a b c AT BT CT p δ lam T I (quadValueFun A B C) ↔
      IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T I A B C :=
  ⟨isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun hn hp,
    isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn hp⟩

/-- Uniqueness of quadratic-ansatz ODE coefficients: if `(A₁, B₁, C₁)` and `(A₂, B₂, C₂)` both
solve `IsQuadAnsatzODERepairedOn` on a compact interval `Set.Icc t₀ t₁` with `T ∈ Set.Icc t₀ t₁`,
then they agree on `Set.Icc t₀ t₁` (no continuity hypothesis on `a, b, c` is needed). -/
theorem eqOn_of_isQuadAnsatzODERepairedOn
    {n : ℕ} {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ}
    {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t₀ t₁ : ℝ}
    {A₁ A₂ : ℝ → ℝ} {B₁ B₂ : ℝ → EuclideanSpace ℝ (Fin n)} {C₁ C₂ : ℝ → ℝ}
    (hT : T ∈ Set.Icc t₀ t₁)
    (h₁ : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc t₀ t₁) A₁ B₁ C₁)
    (h₂ : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc t₀ t₁) A₂ B₂ C₂) :
    Set.EqOn A₁ A₂ (Set.Icc t₀ t₁) ∧
      Set.EqOn B₁ B₂ (Set.Icc t₀ t₁) ∧
      Set.EqOn C₁ C₂ (Set.Icc t₀ t₁) := by
  rcases isQuadAnsatzODERepairedOn_iff.mp h₁ with ⟨hA₁, hB₁, hC₁, hT₁⟩
  rcases isQuadAnsatzODERepairedOn_iff.mp h₂ with ⟨hA₂, hB₂, hC₂, hT₂⟩
  rcases hT₁ hT with ⟨hAT₁, hBT₁, hCT₁⟩
  rcases hT₂ hT with ⟨hAT₂, hBT₂, hCT₂⟩
  have hA_eq : ∀ t ∈ Set.Icc t₀ t₁, A₁ t = A₂ t := by
    have hcont : ContinuousOn (fun t ↦ (-2 : ℝ) * (A₁ t + A₂ t)) (Set.Icc t₀ t₁) :=
      continuousOn_const.mul (hA₁.continuousOn.add hA₂.continuousOn)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := fun s ↦ A₁ s - A₂ s)
      (f' := fun t ↦ (0 + (-2) * (A₁ t + A₂ t)) * (A₁ t - A₂ t))
      (K := K) (a := t₀) (b := t₁) (c := T)
      (fun t ht ↦ ODE.hasDerivWithinAt_sub_of_isRiccatiSolOn hA₁ hA₂ ht)
      (fun t ht ↦ by
        rw [zero_add, norm_mul]
        exact mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
      hT (by simp [hAT₁, hAT₂])
    exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  have hB_eq : ∀ t ∈ Set.Icc t₀ t₁, B₁ t = B₂ t := by
    have hcont : ContinuousOn (fun t ↦ (-2 : ℝ) * A₁ t) (Set.Icc t₀ t₁) :=
      continuousOn_const.mul hA₁.continuousOn
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := fun s ↦ B₁ s - B₂ s)
      (f' := fun t ↦ (-2 * A₁ t) • (B₁ t - B₂ t))
      (K := K) (a := t₀) (b := t₁) (c := T)
      (fun t ht ↦ by
        refine ((hB₁ t ht).sub (hB₂ t ht)).congr_deriv ?_
        rw [hA_eq t ht]
        simp only [smul_sub]
        abel)
      (fun t ht ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
      hT (by simp [hBT₁, hBT₂])
    exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  have hC_eq : ∀ t ∈ Set.Icc t₀ t₁, C₁ t = C₂ t := by
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := fun s ↦ C₁ s - C₂ s)
      (f' := fun _ ↦ (0 : ℝ))
      (K := 0) (a := t₀) (b := t₁) (c := T)
      (fun t ht ↦ by
        refine ((hC₁ t ht).sub (hC₂ t ht)).congr_deriv ?_
        rw [hA_eq t ht, hB_eq t ht]
        ring)
      (fun t _ ↦ by simp)
      hT (by simp [hCT₁, hCT₂])
    exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  exact ⟨hA_eq, hB_eq, hC_eq⟩

/-- Uniqueness of quadratic HJB solutions: for `0 < n` and a jump density `p`, any two quadratic
classical HJB solutions `quadValueFun A₁ B₁ C₁` and `quadValueFun A₂ B₂ C₂` on `Set.Icc t₀ t₁`
with `T ∈ Set.Icc t₀ t₁` coincide on `Set.Icc t₀ t₁ ×ˢ Set.univ`. -/
theorem eqOn_quadValueFun_of_isClassicalHJBSolOn
    {n : ℕ} (hn : 0 < n) {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ}
    {AT : ℝ} {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t₀ t₁ : ℝ}
    {A₁ A₂ : ℝ → ℝ} {B₁ B₂ : ℝ → EuclideanSpace ℝ (Fin n)} {C₁ C₂ : ℝ → ℝ}
    (hp : IsJumpDensity p) (hT : T ∈ Set.Icc t₀ t₁)
    (h₁ : IsClassicalHJBSolOn a b c AT BT CT p δ lam T (Set.Icc t₀ t₁) (quadValueFun A₁ B₁ C₁))
    (h₂ : IsClassicalHJBSolOn a b c AT BT CT p δ lam T (Set.Icc t₀ t₁) (quadValueFun A₂ B₂ C₂)) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      quadValueFun A₁ B₁ C₁ t x = quadValueFun A₂ B₂ C₂ t x := by
  obtain ⟨hA, hB, hC⟩ := eqOn_of_isQuadAnsatzODERepairedOn hT
    (isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun hn hp h₁)
    (isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun hn hp h₂)
  intro t ht x
  simp [quadValueFun_apply, hA ht, hB ht, hC ht]

end Lemma1

/-! ### 4. Literal `\label{AB}` counterexamples and concrete `n = 2` joint witness -/

section CounterexamplesAndWitness

/-- Counterexample showing the necessity of `- c(t)` in the `C` equation: in dimension `n = 1` with
`p = TauCeti.heatKernel (1 / 2)`, `δ = 1`, `lam = 0`, `a = 0`, `b = 0`, `c ≡ 1`, `AT = BT = CT = 0`,
and `A = B = C = 0` on `[0, 1]` with `T = 1`, `IsQuadAnsatzODELiteralOn` holds while
`quadValueFun A B C` fails `IsClassicalHJBSolOn`. -/
theorem not_isClassicalHJBSolOn_of_isQuadAnsatzODELiteralOn_const_c :
    IsJumpDensity (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
      IsQuadAnsatzODELiteralOn (n := 1) 0 0 0 0 0
        (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ) 1 0 1 (Set.Icc 0 1)
        0 0 0 ∧
      ¬ IsClassicalHJBSolOn (n := 1) 0 0 (fun _ ↦ 1) 0 0 0
        (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ) 1 0 1 (Set.Icc 0 1)
        (quadValueFun 0 0 0) := by
  have hp : IsJumpDensity (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    isJumpDensity_heatKernel_half 1
  refine ⟨hp, ?_, ?_⟩
  · rw [isQuadAnsatzODELiteralOn_iff]
    refine ⟨?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    · rw [ODE.isRiccatiSolOn_iff]
      intro t _
      refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr_deriv ?_
      simp
    · refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1)
        (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv ?_
      simp
    · refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr_deriv ?_
      simp
  · intro hsol
    have hrep := isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun
      Nat.zero_lt_one hp hsol
    have hC := (isQuadAnsatzODERepairedOn_iff.mp hrep).2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩
    have hC0 : HasDerivWithinAt (0 : ℝ → ℝ) 0 (Set.Icc 0 1) (1 / 2) :=
      hasDerivWithinAt_const (1 / 2) (Set.Icc 0 1) 0
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) (1 / 2) :=
      uniqueDiffOn_Icc zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
    have heq := (hC.derivWithin hu).symm.trans (hC0.derivWithin hu)
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, one_pow, mul_one, sub_zero, zero_mul] at heq
    norm_num at heq

/-- Counterexample showing the necessity of the dimension factor `n` on `δ ^ 2 * A`: in dimension
`n = 2` with `p = TauCeti.heatKernel (1 / 2)`, `δ = 1`, `lam = 0`, `a = b = c = 0`, `AT = 1 / 2`,
`BT = CT = 0`, `I = Set.Icc 1 2`, `T = 1`, `A(t) = (2 * t)⁻¹`, `B = 0`, and
`C(t) = -1 / 2 * Real.log t`, `IsQuadAnsatzODELiteralOn` holds on `[1, 2]`, yet
`quadValueFun A B C` fails `IsClassicalHJBSolOn` because `2 * δ² * A ≠ δ² * A`. -/
theorem not_isClassicalHJBSolOn_of_isQuadAnsatzODELiteralOn_dim_two :
    IsJumpDensity (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      IsQuadAnsatzODELiteralOn (n := 2) 0 0 (1 / 2) 0 0
        (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) 1 0 1 (Set.Icc 1 2)
        (fun t ↦ (2 * t)⁻¹) 0 (fun t ↦ -1 / 2 * Real.log t) ∧
      ¬ IsClassicalHJBSolOn (n := 2) 0 0 0 (1 / 2) 0 0
        (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) 1 0 1 (Set.Icc 1 2)
        (quadValueFun (fun t ↦ (2 * t)⁻¹) 0 (fun t ↦ -1 / 2 * Real.log t)) := by
  have hp : IsJumpDensity (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    isJumpDensity_heatKernel_half 2
  have hA_deriv : ∀ t ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt (fun s ↦ (2 * s)⁻¹) (-2 * ((2 * t)⁻¹) ^ 2) (Set.Icc 1 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hfn : (fun s : ℝ ↦ (2 * s)⁻¹) = fun s ↦ 2⁻¹ * s⁻¹ := funext fun s ↦ by ring
    rw [hfn]
    refine ((hasDerivAt_inv ht0).const_mul (2⁻¹ : ℝ)).hasDerivWithinAt.congr_deriv ?_
    field_simp [ht0]
  have hC_deriv : ∀ t ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt (fun s ↦ -1 / 2 * Real.log s) (-(2 * t)⁻¹) (Set.Icc 1 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    refine ((Real.hasDerivAt_log ht0).const_mul (-1 / 2 : ℝ)).hasDerivWithinAt.congr_deriv ?_
    field_simp [ht0]
  refine ⟨hp, ?_, ?_⟩
  · rw [isQuadAnsatzODELiteralOn_iff]
    refine ⟨?_, fun t _ ↦ ?_, fun t ht ↦ ?_, fun _ ↦ ?_⟩
    · rw [ODE.isRiccatiSolOn_iff]
      intro t ht
      refine (hA_deriv t ht).congr_deriv ?_
      simp
    · refine (hasDerivWithinAt_const t (Set.Icc (1 : ℝ) 2)
        (0 : EuclideanSpace ℝ (Fin 2))).congr_deriv ?_
      simp
    · refine (hC_deriv t ht).congr_deriv ?_
      simp
    · norm_num
  · intro hsol
    have hrep := isQuadAnsatzODERepairedOn_of_isClassicalHJBSolOn_quadValueFun
      (by norm_num : 0 < 2) hp hsol
    have hmem : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hC := (isQuadAnsatzODERepairedOn_iff.mp hrep).2.2.1 (3 / 2) hmem
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (1 : ℝ) 2) (3 / 2) :=
      uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) (3 / 2) hmem
    have heq := (hC.derivWithin hu).symm.trans ((hC_deriv (3 / 2) hmem).derivWithin hu)
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Nat.cast_ofNat, one_pow, mul_one, sub_zero, inner_zero_right, add_zero,
      zero_mul] at heq
    norm_num at heq

/-- **Concrete `n = 2` non-degenerate joint witness**: with `p = TauCeti.heatKernel (1 / 2)`,
`δ = 1`, `lam = 1`, `a(t) = -(1 + 2 * t ^ 2)`, `b(t) = (-2 * t) • e₀`,
`c(t) = -(1 / 2 + (2 + jumpSecondMoment p) * t)` (all nonzero on `[0, 1]`), and
`(A(t), B(t), C(t)) = (t, e₀, 0)` on `[0, 1]` with `T = 1`, both `IsQuadAnsatzODERepairedOn` and
`IsClassicalHJBSolOn` hold simultaneously. -/
theorem exists_isQuadAnsatzODERepairedOn_and_isClassicalHJBSolOn_dim_two :
    IsJumpDensity (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (fun t : ℝ ↦ -(1 + 2 * t ^ 2)) ≠ 0 ∧
      (fun t : ℝ ↦ (-2 * t) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) ≠ 0 ∧
      (fun t : ℝ ↦
        -(1 / 2 + (2 + jumpSecondMoment
          (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)) * t)) ≠ 0 ∧
      IsQuadAnsatzODERepairedOn
        (fun t : ℝ ↦ -(1 + 2 * t ^ 2))
        (fun t : ℝ ↦ (-2 * t) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
        (fun t : ℝ ↦
          -(1 / 2 + (2 + jumpSecondMoment
            (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)) * t))
        1 (EuclideanSpace.single 0 1) 0
        (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) 1 1 1 (Set.Icc 0 1)
        id (fun _ ↦ EuclideanSpace.single 0 1) 0 ∧
      IsClassicalHJBSolOn
        (fun t : ℝ ↦ -(1 + 2 * t ^ 2))
        (fun t : ℝ ↦ (-2 * t) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
        (fun t : ℝ ↦
          -(1 / 2 + (2 + jumpSecondMoment
            (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ)) * t))
        1 (EuclideanSpace.single 0 1) 0
        (TauCeti.heatKernel (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) 1 1 1 (Set.Icc 0 1)
        (quadValueFun id (fun _ ↦ EuclideanSpace.single 0 1) 0) := by
  set p : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set a : ℝ → ℝ := fun t ↦ -(1 + 2 * t ^ 2)
  set b : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-2 * t) • e₀
  set c : ℝ → ℝ := fun t ↦ -(1 / 2 + (2 + jumpSecondMoment p) * t)
  have hp : IsJumpDensity p := isJumpDensity_heatKernel_half 2
  have hm1 : jumpFirstMoment p = 0 := jumpFirstMoment_heatKernel_half 2
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have ha_ne : a ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [a] at this
  have hb_ne : b ≠ 0 := by
    intro h
    have h1 : b 1 = 0 := congrFun h 1
    have hnorm : ‖b 1‖ = 2 := by
      simp [b, norm_smul, he0_norm]
    rw [h1, norm_zero] at hnorm
    norm_num at hnorm
  have hc_ne : c ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [c] at this
  have hode : IsQuadAnsatzODERepairedOn a b c 1 e₀ 0 p 1 1 1 (Set.Icc 0 1)
      id (fun _ ↦ e₀) 0 := by
    rw [isQuadAnsatzODERepairedOn_iff]
    refine ⟨?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    · rw [ODE.isRiccatiSolOn_iff]
      intro t _
      refine (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).congr_deriv ?_
      simp [a]
    · refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) e₀).congr_deriv ?_
      simp [b, hm1]
    · refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr_deriv ?_
      simp only [c, hm1, inner_zero_left, add_zero, one_mul, one_pow, mul_one,
        he0_norm, Nat.cast_ofNat, id_eq]
      ring
  exact ⟨hp, ha_ne, hb_ne, hc_ne, hode,
    isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn hp hode⟩

end CounterexamplesAndWitness

end Papers.arxiv_2301_07076

end
