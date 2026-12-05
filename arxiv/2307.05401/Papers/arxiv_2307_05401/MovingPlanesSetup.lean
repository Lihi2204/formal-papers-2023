module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.Pohozaev

import PaperLib.Analysis.Sobolev.RieszConvolution
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moving-Plane Setup, Initialization, and Nonlinearity Monotonicity

This module formalizes the moving-plane geometry on `EuclideanSpace ℝ (Fin n)`, the integral
identities for the reflected difference `w_{ε, λ}`, the kernel estimates and large-`λ₀`
initialization, and the small-`ε_*` monotonicity of the GJMS nonlinearity across hyperplanes,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.halfSpace`, `Papers.arxiv_2307_05401.reflectPlane`,
  `Papers.arxiv_2307_05401.movingPlaneDiff`, `Papers.arxiv_2307_05401.movingPlanePolyTilde`,
  `Papers.arxiv_2307_05401.movingPlaneKernel`, `Papers.arxiv_2307_05401.IsConformalBounded`.
* `Papers.arxiv_2307_05401.norm_sub_pow_sub_reflectPlane_eq`,
  `Papers.arxiv_2307_05401.gjmsNonlinearRHS_bounds_of_isConformalBounded`,
  `Papers.arxiv_2307_05401.integrable_weighted_gjmsNonlinearRHS_of_isConformalBounded`.
* `Papers.arxiv_2307_05401.movingPlaneDiff_eq_integral`,
  `Papers.arxiv_2307_05401.movingPlaneDiff_eq_setIntegral_halfSpace`,
  `Papers.arxiv_2307_05401.movingPlaneDiff_mul_eq_integral`.
* `Papers.arxiv_2307_05401.movingPlaneKernel_upper_bound_one`,
  `Papers.arxiv_2307_05401.movingPlaneKernel_upper_bound_ge_three`,
  `Papers.arxiv_2307_05401.movingPlaneKernel_lower_bound_ball`,
  `Papers.arxiv_2307_05401.exists_lambda0_movingPlaneDiff_nonneg`.
* `Papers.arxiv_2307_05401.exists_epsStar_gjmsNonlinearRHS_le`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Lemma 4.1 ((4.1), (4.2), (4.10)):
  `Papers.arxiv_2307_05401.movingPlaneDiff_eq_integral`,
  `Papers.arxiv_2307_05401.movingPlaneDiff_eq_setIntegral_halfSpace`,
  `Papers.arxiv_2307_05401.movingPlaneDiff_mul_eq_integral`.
* Lemma 4.2 ((4.3), (4.4), (4.5)):
  `Papers.arxiv_2307_05401.gjmsNonlinearRHS_bounds_of_isConformalBounded`,
  `Papers.arxiv_2307_05401.movingPlaneKernel_upper_bound_one`,
  `Papers.arxiv_2307_05401.movingPlaneKernel_upper_bound_ge_three`,
  `Papers.arxiv_2307_05401.movingPlaneKernel_lower_bound_ball`,
  `Papers.arxiv_2307_05401.exists_lambda0_movingPlaneDiff_nonneg`.
* Lemma 4.3: `Papers.arxiv_2307_05401.exists_epsStar_gjmsNonlinearRHS_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open Filter MeasureTheory Metric PaperLib Set TauCeti Topology
open scoped InnerProductSpace

/-! ### Section 1: Moving-Plane Definitions and Reflection Algebra -/

/-- The open moving-plane half-space `Σ_λ = {x ∈ ℝⁿ | λ < x₀}`. -/
def halfSpace (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lam < x ⟨0, hn⟩}

/-- Definitional unfolding of `halfSpace`. -/
theorem halfSpace_def (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    halfSpace n hn lam = {x | lam < x ⟨0, hn⟩} := (rfl)

/-- Membership characterization for `halfSpace`. -/
@[simp, grind =]
theorem mem_halfSpace_iff {n : ℕ} {hn : 1 ≤ n} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfSpace n hn lam ↔ lam < x ⟨0, hn⟩ := Iff.rfl

/-- Reflection `x^λ` across the hyperplane `{x ∈ ℝⁿ | x₀ = λ}`. -/
def reflectPlane (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨0, hn⟩ then 2 * lam - x ⟨0, hn⟩ else x i

/-- Definitional unfolding of `reflectPlane`. -/
theorem reflectPlane_def (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) : reflectPlane n hn lam = fun x ↦
    WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨0, hn⟩ then 2 * lam - x ⟨0, hn⟩ else x i := (rfl)

/-- Coordinate `0` of `reflectPlane` is `2 * lam - x 0`. -/
@[simp, grind =]
theorem reflectPlane_apply_zero (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectPlane n hn lam x ⟨0, hn⟩ = 2 * lam - x ⟨0, hn⟩ := by simp [reflectPlane]

/-- Any coordinate `i ≠ 0` of `reflectPlane` is unchanged. -/
@[simp, grind =]
theorem reflectPlane_apply_ne (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {i : Fin n} (hi : i ≠ ⟨0, hn⟩) : reflectPlane n hn lam x i = x i := by simp [reflectPlane, hi]

/-- `reflectPlane` is an involution. -/
@[simp, grind =]
theorem reflectPlane_reflectPlane (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectPlane n hn lam (reflectPlane n hn lam x) = x := by
  ext i; by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp [reflectPlane]
  · simp [reflectPlane, hi]

/-- `reflectPlane` preserves distances between reflected points. -/
@[simp]
theorem norm_reflectPlane_sub_reflectPlane (n : ℕ) (hn : 1 ≤ n) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectPlane n hn lam x - reflectPlane n hn lam y‖ = ‖x - y‖ := by
  have hsq : ‖reflectPlane n hn lam x - reflectPlane n hn lam y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp only [PiLp.sub_apply, reflectPlane_apply_zero, Real.norm_eq_abs, sq_abs]; ring
    · simp only [PiLp.sub_apply, reflectPlane_apply_ne n hn lam _ hi]
  nlinarith [norm_nonneg (reflectPlane n hn lam x - reflectPlane n hn lam y), norm_nonneg (x - y)]

/-- Symmetry `‖x^λ - y‖ = ‖x - y^λ‖`. -/
theorem norm_reflectPlane_sub (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectPlane n hn lam x - y‖ = ‖x - reflectPlane n hn lam y‖ := by
  conv_lhs => rw [← reflectPlane_reflectPlane n hn lam y]
  exact norm_reflectPlane_sub_reflectPlane n hn lam x (reflectPlane n hn lam y)

/-- Polarization identity `‖x - y‖² - ‖x^λ - y‖² = 4 (x₀ - λ) (λ - y₀)`. -/
theorem norm_sq_sub_norm_sq_reflectPlane (n : ℕ) (hn : 1 ≤ n) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 2 - ‖reflectPlane n hn lam x - y‖ ^ 2 =
      4 * (x ⟨0, hn⟩ - lam) * (lam - y ⟨0, hn⟩) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n, (‖(x - y) i‖ ^ 2 - ‖(reflectPlane n hn lam x - y) i‖ ^ 2)) =
      ‖(x - y) ⟨0, hn⟩‖ ^ 2 - ‖(reflectPlane n hn lam x - y) ⟨0, hn⟩‖ ^ 2 := by
    refine Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun i _ hi ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    simp [PiLp.sub_apply, reflectPlane_apply_ne n hn lam x hi]
  rw [hsum]; simp only [PiLp.sub_apply, reflectPlane_apply_zero, Real.norm_eq_abs, sq_abs]; ring

/-- For `0 < λ` and `x ∈ Σ_λ`, reflection strictly decreases the Euclidean norm: `‖x^λ‖ < ‖x‖`. -/
theorem norm_reflectPlane_lt_of_mem_halfSpace {n : ℕ} {hn : 1 ≤ n} {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hlam : 0 < lam) (hx : x ∈ halfSpace n hn lam) :
    ‖reflectPlane n hn lam x‖ < ‖x‖ := by
  have hdiff := norm_sq_sub_norm_sq_reflectPlane n hn lam x 0
  simp only [sub_zero, PiLp.zero_apply] at hdiff
  have hpos : 0 < ‖x‖ ^ 2 - ‖reflectPlane n hn lam x‖ ^ 2 := by
    rw [hdiff]; have hx' : 0 < x ⟨0, hn⟩ - lam := sub_pos.mpr hx; positivity
  nlinarith [norm_nonneg (reflectPlane n hn lam x), norm_nonneg x]

/-- For `x, y ∈ Σ_λ`, `‖x - y‖ < ‖x^λ - y‖`. -/
theorem norm_sub_lt_norm_reflectPlane_sub {n : ℕ} {hn : 1 ≤ n} {lam : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam)
    (hy : y ∈ halfSpace n hn lam) : ‖x - y‖ < ‖reflectPlane n hn lam x - y‖ := by
  have hdiff := norm_sq_sub_norm_sq_reflectPlane n hn lam x y
  have hneg : ‖x - y‖ ^ 2 - ‖reflectPlane n hn lam x - y‖ ^ 2 < 0 := by
    rw [hdiff]; have hx' : 0 < x ⟨0, hn⟩ - lam := sub_pos.mpr hx
    have hy' : lam - y ⟨0, hn⟩ < 0 := sub_neg.mpr hy; nlinarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflectPlane n hn lam x - y)]

private def reflectPlaneAffineIsometryEquiv (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := reflectPlane n hn 0
      map_add' := fun x y ↦ by
        ext i; by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [reflectPlane]; ring
        · simp [reflectPlane, hi]
      map_smul' := fun c x ↦ by
        ext i; by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [reflectPlane]
        · simp [reflectPlane, hi] }
  let LI : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv := LinearEquiv.ofInvolutive L (fun x ↦ reflectPlane_reflectPlane n hn 0 x)
      norm_map' := fun x ↦ by
        have h0 : reflectPlane n hn 0 0 = 0 := by
          ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [reflectPlane, hi]
        have h := norm_reflectPlane_sub_reflectPlane n hn 0 x 0
        rwa [h0, sub_zero, sub_zero] at h }
  exact LI.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ
    (WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨0, hn⟩ then 2 * lam else 0))

private theorem coe_reflectPlaneAffineIsometryEquiv (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    ⇑(reflectPlaneAffineIsometryEquiv n hn lam) = reflectPlane n hn lam := by
  ext x i
  simp only [reflectPlaneAffineIsometryEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    PiLp.add_apply]
  change reflectPlane n hn 0 x i + (if i = ⟨0, hn⟩ then 2 * lam else 0) = reflectPlane n hn lam x i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp only [ite_true, reflectPlane_apply_zero]; ring
  · simp [reflectPlane, hi]

/-- `reflectPlane` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_reflectPlane (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    MeasurePreserving (reflectPlane n hn lam) volume volume := by
  rw [← coe_reflectPlaneAffineIsometryEquiv n hn lam]
  exact (reflectPlaneAffineIsometryEquiv n hn lam).measurePreserving

/-- The moving-plane difference `w_{ε, λ}(x) = u(x) - u(x^λ)`. -/
def movingPlaneDiff (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := u x - u (reflectPlane n hn lam x)

/-- Unapplied definitional unfolding of `movingPlaneDiff`. -/
theorem movingPlaneDiff_def (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    movingPlaneDiff n hn u lam = fun x ↦ u x - u (reflectPlane n hn lam x) := (rfl)

/-- Pointwise evaluation of `movingPlaneDiff`. -/
@[simp, grind =]
theorem movingPlaneDiff_apply (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneDiff n hn u lam x = u x - u (reflectPlane n hn lam x) := (rfl)

/-- Homogeneous polynomial factor
`P̃_λ(x, y) = ∑_{k=0}^{2m-n-1} ‖x - y‖^{2(2m-n-1-k)} ‖x^λ - y‖^{2k}`. -/
def movingPlanePolyTilde (m n : ℕ) (hn : 1 ≤ n) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k ∈ Finset.range (2 * m - n),
    ‖x - y‖ ^ (2 * (2 * m - n - 1 - k)) * ‖reflectPlane n hn lam x - y‖ ^ (2 * k)

/-- Unapplied definitional unfolding of `movingPlanePolyTilde`. -/
theorem movingPlanePolyTilde_def (m n : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    movingPlanePolyTilde m n hn lam = fun x y ↦ ∑ k ∈ Finset.range (2 * m - n),
      ‖x - y‖ ^ (2 * (2 * m - n - 1 - k)) * ‖reflectPlane n hn lam x - y‖ ^ (2 * k) := (rfl)

/-- Pointwise evaluation of `movingPlanePolyTilde`. -/
@[simp, grind =]
theorem movingPlanePolyTilde_apply (m n : ℕ) (hn : 1 ≤ n) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : movingPlanePolyTilde m n hn lam x y =
      ∑ k ∈ Finset.range (2 * m - n),
        ‖x - y‖ ^ (2 * (2 * m - n - 1 - k)) * ‖reflectPlane n hn lam x - y‖ ^ (2 * k) := (rfl)

/-- The rescaled moving-plane kernel
`P_λ(x, y) = 4 γ (‖x‖^{2 + n - 2m} / (‖x - y‖^{2m - n} + ‖x^λ - y‖^{2m - n})) P̃_λ(x, y)`. -/
def movingPlaneKernel (m n : ℕ) (hn : 1 ≤ n) (γ lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) /
    (‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ))) *
    movingPlanePolyTilde m n hn lam x y

/-- Unapplied definitional unfolding of `movingPlaneKernel`. -/
theorem movingPlaneKernel_def (m n : ℕ) (hn : 1 ≤ n) (γ lam : ℝ) :
    movingPlaneKernel m n hn γ lam = fun x y ↦ 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) /
      (‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ))) *
      movingPlanePolyTilde m n hn lam x y := (rfl)

/-- Pointwise evaluation of `movingPlaneKernel`. -/
@[simp, grind =]
theorem movingPlaneKernel_apply (m n : ℕ) (hn : 1 ≤ n) (γ lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : movingPlaneKernel m n hn γ lam x y =
      4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) /
        (‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ))) *
        movingPlanePolyTilde m n hn lam x y := (rfl)

/-- Two-sided conformal stereographic bound
`C⁻¹ (2 / (1 + ‖x‖²))^{(n - 2m) / 2} ≤ u(x) ≤ C (2 / (1 + ‖x‖²))^{(n - 2m) / 2}`. -/
def IsConformalBounded (m n : ℕ) (C : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x, C⁻¹ * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) ≤ u x ∧
    u x ≤ C * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2)

/-- Unfolding equivalence for `IsConformalBounded`. -/
@[simp, grind =]
theorem isConformalBounded_iff {m n : ℕ} {C : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsConformalBounded m n C u ↔
      ∀ x, C⁻¹ * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) ≤ u x ∧
        u x ≤ C * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) := Iff.rfl

/-- Algebraic factorization of `‖x - y‖^{2m - n} - ‖x^λ - y‖^{2m - n}` via `movingPlanePolyTilde`
whenever `x ≠ y ∨ reflectPlane n hn lam x ≠ y`. -/
theorem norm_sub_pow_sub_reflectPlane_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m) (lam : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hne : x ≠ y ∨ reflectPlane n hn lam x ≠ y) :
    ‖x - y‖ ^ (2 * m - n : ℕ) - ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) =
      (4 * (x ⟨0, hn⟩ - lam) * (lam - y ⟨0, hn⟩) /
        (‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ))) *
      movingPlanePolyTilde m n hn lam x y := by
  set N : ℕ := 2 * m - n; have hN : 1 ≤ N := by omega
  set a : ℝ := ‖x - y‖; set b : ℝ := ‖reflectPlane n hn lam x - y‖
  have hden_pos : 0 < a ^ N + b ^ N := by
    rcases hne with hxy | hxly
    · have : 0 < a ^ N := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) N; positivity
    · have : 0 < b ^ N := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxly)) N; positivity
  have hgeom := geom_sum₂_mul (b ^ 2) (a ^ 2) N
  have hpoly : movingPlanePolyTilde m n hn lam x y =
      ∑ k ∈ Finset.range N, (b ^ 2) ^ k * (a ^ 2) ^ (N - 1 - k) := by
    rw [movingPlanePolyTilde_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_mul]; ring
  have hprod : (a ^ N - b ^ N) * (a ^ N + b ^ N) =
      (a ^ 2 - b ^ 2) * movingPlanePolyTilde m n hn lam x y := by
    calc (a ^ N - b ^ N) * (a ^ N + b ^ N) = (a ^ 2) ^ N - (b ^ 2) ^ N := by
          rw [← pow_mul, ← pow_mul]
          linarith [show a ^ (2 * N) = (a ^ N) ^ 2 by ring, show b ^ (2 * N) = (b ^ N) ^ 2 by ring]
      _ = -((b ^ 2) ^ N - (a ^ 2) ^ N) := by ring
      _ = -((∑ k ∈ Finset.range N, (b ^ 2) ^ k * (a ^ 2) ^ (N - 1 - k)) * (b ^ 2 - a ^ 2)) := by
          rw [hgeom]
      _ = (a ^ 2 - b ^ 2) * movingPlanePolyTilde m n hn lam x y := by rw [hpoly]; ring
  rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne', ← norm_sq_sub_norm_sq_reflectPlane n hn lam x y]
  exact hprod

private theorem one_add_pow_le_two_pow_mul_one_add_sq_rpow (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    1 + r ^ d ≤ (2 : ℝ) ^ (((d : ℝ) / 2) + 1) * (1 + r ^ 2) ^ ((d : ℝ) / 2) := by
  have h1 : 1 ≤ (1 + r ^ 2) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by nlinarith) (by positivity)
  have h2 : r ^ d ≤ (1 + r ^ 2) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast r d]
    have hr2 : r ≤ (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    calc r ^ (d : ℝ) ≤ ((1 + r ^ 2) ^ ((1 : ℝ) / 2)) ^ (d : ℝ) :=
          Real.rpow_le_rpow hr hr2 (Nat.cast_nonneg d)
      _ = (1 + r ^ 2) ^ ((d : ℝ) / 2) := by rw [← Real.rpow_mul (by positivity)]; ring_nf
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) / 2) + 1) := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (1 : ℝ) ≤ (d : ℝ) / 2 + 1)
    simpa only [Real.rpow_one] using hpow
  nlinarith

private theorem one_add_sq_rpow_le_two_rpow_mul_one_add_pow (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + r ^ d) := by
  by_cases hr1 : r ≤ 1
  · have hpow : (1 + r ^ 2) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    have hrd : 0 ≤ r ^ d := pow_nonneg hr d
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((d : ℝ) / 2)]
  · push Not at hr1
    calc (1 + r ^ 2) ^ ((d : ℝ) / 2) ≤ (2 * r ^ 2) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * r ^ d := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg r), ← Real.rpow_natCast r 2,
            ← Real.rpow_mul hr, ← Real.rpow_natCast r d]; ring_nf
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + r ^ d) := by
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((d : ℝ) / 2)]

/-- Uniform two-sided polynomial decay bounds on `gjmsNonlinearRHS` for conformally bounded
functions, with constants depending only on `m`, `n`, `C`, and `εStar`. -/
theorem gjmsNonlinearRHS_bounds_of_isConformalBounded {m n : ℕ} (hnm : n < 2 * m)
    {εStar C : ℝ} (hεStar : 0 ≤ εStar) (hC : 1 ≤ C) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ {ε α : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ},
      0 ≤ ε → ε ≤ εStar → 0 < α → α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) →
      IsConformalBounded m n C u → ∀ y : EuclideanSpace ℝ (Fin n),
        c₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) ≤ gjmsNonlinearRHS m n ε α u y ∧
          gjmsNonlinearRHS m n ε α u y ≤ C₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
  have h2m_n : (0 : ℝ) < (2 * m : ℝ) - n := by
    have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hm_pos : (0 : ℝ) < (n : ℝ) + 2 * m := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  let αMax : ℝ := ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)
  let c₁ : ℝ := C ^ (-αMax)
  let C₁ : ℝ := (εStar * C + C ^ αMax) * (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) + 1)
  have hC0 : 0 < C := by linarith
  have hC₁ : 0 < C₁ := by
    have : 0 < C ^ αMax := Real.rpow_pos_of_pos hC0 αMax
    have : 0 ≤ εStar * C := mul_nonneg hεStar hC0.le; positivity
  refine ⟨c₁, by positivity, C₁, hC₁, fun {ε α u} hε0 hεS hα0 hαM hu y ↦ ?_⟩
  set f : ℝ := stereoConformalFactor y
  have hf0 : 0 < f := stereoConformalFactor_pos y
  obtain ⟨hu_lo, hu_hi⟩ := hu y
  have huy_pos : 0 < u y := lt_of_lt_of_le (by positivity) hu_lo
  set d : ℕ := 2 * m + n
  have hf_eq : f ^ (((n : ℝ) + 2 * m) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) / (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) := by
    rw [show (((n : ℝ) + 2 * m) / 2) = ((d : ℝ) / 2) by dsimp only [d]; push_cast; ring]
    dsimp only [f]; rw [stereoConformalFactor_def, Real.div_rpow (by norm_num) (by positivity)]
  have hf_inv : f ^ (α * (((n : ℝ) - 2 * m) / 2)) * f ^ (-α * (((n : ℝ) - 2 * m) / 2)) = 1 := by
    rw [← Real.rpow_add hf0]; ring_nf; exact Real.rpow_zero f
  have hterm2_lo : C ^ (-αMax) * f ^ (((n : ℝ) + 2 * m) / 2) ≤
      f ^ (-cAlpha m n α) * (u y) ^ (-α) := by
    have hu_rpow : (C * f ^ (((n : ℝ) - 2 * m) / 2)) ^ (-α) ≤ (u y) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos huy_pos hu_hi (by linarith)
    have hCf : (C * f ^ (((n : ℝ) - 2 * m) / 2)) ^ (-α) =
        C ^ (-α) * f ^ (-α * (((n : ℝ) - 2 * m) / 2)) := by
      rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul hf0.le]; ring_nf
    have hCpow : C ^ (-αMax) ≤ C ^ (-α) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
    calc C ^ (-αMax) * f ^ (((n : ℝ) + 2 * m) / 2)
        ≤ C ^ (-α) * f ^ (((n : ℝ) + 2 * m) / 2) := by gcongr
      _ = f ^ (-cAlpha m n α) * (C ^ (-α) * f ^ (-α * (((n : ℝ) - 2 * m) / 2))) := by
          rw [neg_cAlpha_eq, Real.rpow_add hf0]
          calc C ^ (-α) * f ^ (((n : ℝ) + 2 * m) / 2)
              = C ^ (-α) * f ^ (((n : ℝ) + 2 * m) / 2) *
                  (f ^ (α * (((n : ℝ) - 2 * m) / 2)) *
                    f ^ (-α * (((n : ℝ) - 2 * m) / 2))) := by rw [hf_inv, mul_one]
            _ = (f ^ (((n : ℝ) + 2 * m) / 2) * f ^ (α * (((n : ℝ) - 2 * m) / 2))) *
                  (C ^ (-α) * f ^ (-α * (((n : ℝ) - 2 * m) / 2))) := by ring
      _ = f ^ (-cAlpha m n α) * (C * f ^ (((n : ℝ) - 2 * m) / 2)) ^ (-α) := by rw [hCf]
      _ ≤ f ^ (-cAlpha m n α) * (u y) ^ (-α) := by gcongr
  have hterm2_hi : f ^ (-cAlpha m n α) * (u y) ^ (-α) ≤
      C ^ αMax * f ^ (((n : ℝ) + 2 * m) / 2) := by
    have hu_rpow : (u y) ^ (-α) ≤ (C⁻¹ * f ^ (((n : ℝ) - 2 * m) / 2)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hu_lo (by linarith)
    have hCf : (C⁻¹ * f ^ (((n : ℝ) - 2 * m) / 2)) ^ (-α) =
        C ^ α * f ^ (-α * (((n : ℝ) - 2 * m) / 2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hC0.le,
        ← Real.rpow_neg hC0.le, neg_neg, ← Real.rpow_mul hf0.le]; ring_nf
    have hCpow : C ^ α ≤ C ^ αMax := Real.rpow_le_rpow_of_exponent_le hC hαM
    calc f ^ (-cAlpha m n α) * (u y) ^ (-α)
        ≤ f ^ (-cAlpha m n α) * (C⁻¹ * f ^ (((n : ℝ) - 2 * m) / 2)) ^ (-α) := by gcongr
      _ = f ^ (-cAlpha m n α) * (C ^ α * f ^ (-α * (((n : ℝ) - 2 * m) / 2))) := by rw [hCf]
      _ = C ^ α * f ^ (((n : ℝ) + 2 * m) / 2) := by
          rw [neg_cAlpha_eq, Real.rpow_add hf0]
          calc (f ^ (((n : ℝ) + 2 * m) / 2) * f ^ (α * (((n : ℝ) - 2 * m) / 2))) *
                (C ^ α * f ^ (-α * (((n : ℝ) - 2 * m) / 2)))
              = C ^ α * f ^ (((n : ℝ) + 2 * m) / 2) *
                  (f ^ (α * (((n : ℝ) - 2 * m) / 2)) *
                    f ^ (-α * (((n : ℝ) - 2 * m) / 2))) := by ring
            _ = C ^ α * f ^ (((n : ℝ) + 2 * m) / 2) := by rw [hf_inv, mul_one]
      _ ≤ C ^ αMax * f ^ (((n : ℝ) + 2 * m) / 2) := by gcongr
  have hterm1_hi : ε * f ^ (2 * m) * u y ≤ εStar * C * f ^ (((n : ℝ) + 2 * m) / 2) := by
    have hf_split : f ^ (2 * m) * f ^ (((n : ℝ) - 2 * m) / 2) = f ^ (((n : ℝ) + 2 * m) / 2) := by
      rw [← Real.rpow_natCast f (2 * m), ← Real.rpow_add hf0]; congr 1; push_cast; ring
    calc ε * f ^ (2 * m) * u y
        ≤ ε * f ^ (2 * m) * (C * f ^ (((n : ℝ) - 2 * m) / 2)) := by gcongr
      _ = ε * C * (f ^ (2 * m) * f ^ (((n : ℝ) - 2 * m) / 2)) := by ring
      _ = ε * C * f ^ (((n : ℝ) + 2 * m) / 2) := by rw [hf_split]
      _ ≤ εStar * C * f ^ (((n : ℝ) + 2 * m) / 2) := by gcongr
  have hd_pos : (0 : ℝ) < 1 + ‖y‖ ^ d := by positivity
  have hd2_pos : (0 : ℝ) < (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) := by positivity
  have hf_lo : 1 / (1 + ‖y‖ ^ d) ≤ f ^ (((n : ℝ) + 2 * m) / 2) := by
    rw [hf_eq, div_le_div_iff₀ hd_pos hd2_pos, one_mul]
    exact one_add_sq_rpow_le_two_rpow_mul_one_add_pow d ‖y‖ (norm_nonneg y)
  have hf_hi : f ^ (((n : ℝ) + 2 * m) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) + 1) / (1 + ‖y‖ ^ d) := by
    rw [hf_eq, div_le_div_iff₀ hd2_pos hd_pos]
    have hmul := mul_le_mul_of_nonneg_left
      (one_add_pow_le_two_pow_mul_one_add_sq_rpow d ‖y‖ (norm_nonneg y))
      (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2))
    calc (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + ‖y‖ ^ d)
        ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2 + 1) *
            (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2)) := hmul
      _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 1)) *
            (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) := by ring
      _ = (2 : ℝ) ^ ((d : ℝ) + 1) * (1 + ‖y‖ ^ 2) ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
  constructor
  · have hterm1_nn : 0 ≤ ε * f ^ (2 * m) * u y := by positivity
    calc c₁ / (1 + ‖y‖ ^ d) = C ^ (-αMax) * (1 / (1 + ‖y‖ ^ d)) := by dsimp only [c₁]; ring
      _ ≤ C ^ (-αMax) * f ^ (((n : ℝ) + 2 * m) / 2) := by gcongr
      _ ≤ gjmsNonlinearRHS m n ε α u y := by rw [gjmsNonlinearRHS_def]; linarith
  · have hsum_nn : 0 ≤ εStar * C + C ^ αMax := by
      have : 0 ≤ εStar * C := mul_nonneg hεStar hC0.le
      have : 0 < C ^ αMax := Real.rpow_pos_of_pos hC0 αMax; linarith
    calc gjmsNonlinearRHS m n ε α u y
        ≤ (εStar * C + C ^ αMax) * f ^ (((n : ℝ) + 2 * m) / 2) := by
          rw [gjmsNonlinearRHS_def]; linarith
      _ ≤ (εStar * C + C ^ αMax) * ((2 : ℝ) ^ ((d : ℝ) + 1) / (1 + ‖y‖ ^ d)) :=
          mul_le_mul_of_nonneg_left hf_hi hsum_nn
      _ = C₁ / (1 + ‖y‖ ^ d) := by dsimp only [C₁, d]; ring

private theorem integrable_weighted_of_le_div {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {C₁ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ C₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖f y‖) volume := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 * C₁ * (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) / 2)) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ))) volume := by
    refine Integrable.const_mul ?_ _
    have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simpa [neg_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
      (TauCeti.integrable_rpow_neg_sq_add_norm_sq (V := EuclideanSpace ℝ (Fin n)) volume
        one_ne_zero hr)
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖f y‖) volume :=
    ((measurable_const.add (measurable_norm.pow_const _)).aestronglyMeasurable).mul hf_meas.norm
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (hf_nn y), Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn y))]
  set r : ℝ := ‖y‖
  have hr0 : 0 ≤ r := norm_nonneg y
  have hneg_n : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  have hexp : 1 ≤ (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.one_le_rpow (by norm_num) ?_
    have hlt : (2 * n : ℕ) < 2 * m + n := by omega
    have hcast' : (2 * (n : ℝ)) ≤ ((2 * m + n : ℕ) : ℝ) := by exact_mod_cast hlt.le
    linarith
  have hrat : (1 + r ^ (2 * m - n : ℕ)) / (1 + r ^ (2 * m + n : ℕ)) ≤
      2 * (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) / 2) * (1 + r ^ 2) ^ (-(n : ℝ)) := by
    by_cases hr1 : r ≤ 1
    · have hlhs : (1 + r ^ (2 * m - n : ℕ)) / (1 + r ^ (2 * m + n : ℕ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [pow_le_one₀ hr0 hr1 (n := 2 * m - n), pow_nonneg hr0 (2 * m + n)]
      have hpow_ge : (2 : ℝ) ^ (-(n : ℝ)) ≤ (1 + r ^ 2) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hneg_n
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (((2 * m + n : ℕ) : ℝ) / 2)]
    · push Not at hr1
      have hsub : 2 * m + n = (2 * m - n) + 2 * n := by omega
      have hden_ge : r ^ (2 * m - n : ℕ) * r ^ (2 * n) ≤ 1 + r ^ (2 * m + n : ℕ) := by
        rw [← pow_add, ← hsub]; linarith
      have hlhs : (1 + r ^ (2 * m - n : ℕ)) / (1 + r ^ (2 * m + n : ℕ)) ≤ 2 / r ^ (2 * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnum : 1 + r ^ (2 * m - n : ℕ) ≤ 2 * r ^ (2 * m - n : ℕ) := by
          linarith [one_le_pow₀ hr1.le (n := 2 * m - n)]
        calc (1 + r ^ (2 * m - n : ℕ)) * r ^ (2 * n)
            ≤ (2 * r ^ (2 * m - n : ℕ)) * r ^ (2 * n) := by gcongr
          _ = 2 * (r ^ (2 * m - n : ℕ) * r ^ (2 * n)) := by ring
          _ ≤ 2 * (1 + r ^ (2 * m + n : ℕ)) := by gcongr
      have hrpow : (2 * r ^ 2) ^ (-(n : ℝ)) ≤ (1 + r ^ 2) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hneg_n
      have hrpow_eq : (2 * r ^ 2) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-(n : ℝ)) / r ^ (2 * n) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg r), Real.rpow_neg (sq_nonneg r),
          ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0,
          show ((2 : ℕ) : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, div_eq_mul_inv]
      have h2div : 2 / r ^ (2 * n) ≤
          2 * (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) / 2) * (2 * r ^ 2) ^ (-(n : ℝ)) := by
        rw [hrpow_eq]
        have hr2n_pos : 0 < r ^ (2 * n) := by positivity
        rw [mul_div_assoc', le_div_iff₀ hr2n_pos, div_mul_cancel₀ _ hr2n_pos.ne']
        nlinarith
      exact hlhs.trans (h2div.trans (by gcongr))
  have hC1_nn : 0 ≤ C₁ := by
    have := (hf_nn y).trans (hf_le y)
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at this) (by positivity)
  calc (1 + r ^ (2 * m - n : ℕ)) * f y
      ≤ (1 + r ^ (2 * m - n : ℕ)) * (C₁ / (1 + r ^ (2 * m + n : ℕ))) := by
        have := hf_le y; gcongr
    _ = C₁ * ((1 + r ^ (2 * m - n : ℕ)) / (1 + r ^ (2 * m + n : ℕ))) := by ring
    _ ≤ C₁ * (2 * (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) / 2) * (1 + r ^ 2) ^ (-(n : ℝ))) := by gcongr
    _ = (2 * C₁ * (2 : ℝ) ^ (((2 * m + n : ℕ) : ℝ) / 2)) * (1 + r ^ 2) ^ (-(n : ℝ)) := by ring

/-- Weighted integrability `(1 + ‖y‖^{2m - n}) ‖gjmsNonlinearRHS m n ε α u y‖ ∈ L¹(ℝⁿ)` when
`1 ≤ n`, `n < 2m`, and `u` is conformally bounded (and measurable). -/
theorem integrable_weighted_gjmsNonlinearRHS_of_isConformalBounded {m n : ℕ}
    (hn : 1 ≤ n) (hnm : n < 2 * m) {ε α C : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hα : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hC : 1 ≤ C) (hu_meas : AEStronglyMeasurable u volume) (hu : IsConformalBounded m n C u) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖gjmsNonlinearRHS m n ε α u y‖) volume := by
  obtain ⟨_, hc₁, C₁, _, hbounds⟩ :=
    gjmsNonlinearRHS_bounds_of_isConformalBounded (m := m) (n := n) hnm hε hC
  have hcf : Measurable (stereoConformalFactor (n := n)) :=
    continuous_stereoConformalFactor.measurable
  have hmeas_F : AEStronglyMeasurable (gjmsNonlinearRHS m n ε α u) volume := by
    rw [funext (gjmsNonlinearRHS_def m n ε α u)]
    exact (((measurable_const.mul (hcf.pow_const (2 * m))).aestronglyMeasurable).mul hu_meas).add
      (((hcf.pow measurable_const).aestronglyMeasurable).mul
        (hu_meas.aemeasurable.pow aemeasurable_const).aestronglyMeasurable)
  exact integrable_weighted_of_le_div hn hnm hmeas_F
    (fun y ↦ le_trans (by positivity) (hbounds hε le_rfl hα0 hα hu y).1)
    (fun y ↦ (hbounds hε le_rfl hα0 hα hu y).2)

/-! ### Section 2: Integral Representations of the Moving-Plane Difference -/

private theorem integrable_norm_sub_pow_mul {k n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖x - y‖ ^ k * g y) volume := by
  let Cₓ : ℝ := (2 : ℝ) ^ k * max 1 (‖x‖ ^ k)
  have hmeas : AEStronglyMeasurable (fun y ↦ ‖x - y‖ ^ k * g y) volume :=
    (((measurable_const.sub measurable_id).norm.pow_const k).aestronglyMeasurable).mul hg_meas
  refine (hg.const_mul Cₓ).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hxy : ‖x - y‖ ^ k ≤ Cₓ * (1 + ‖y‖ ^ k) := by
    have htri : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
      linarith [norm_sub_le x y, le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
    have hpow : ‖x - y‖ ^ k ≤ (2 : ℝ) ^ k * (max ‖x‖ ‖y‖) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) htri k
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · rw [max_eq_right hle] at hpow
      have hmax1 : (1 : ℝ) ≤ max 1 (‖x‖ ^ k) := le_max_left _ _
      have hyk : ‖y‖ ^ k ≤ 1 + ‖y‖ ^ k := by linarith [pow_nonneg (norm_nonneg y) k]
      calc ‖x - y‖ ^ k ≤ (2 : ℝ) ^ k * 1 * (1 + ‖y‖ ^ k) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
        _ ≤ (2 : ℝ) ^ k * max 1 (‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by gcongr
        _ = Cₓ * (1 + ‖y‖ ^ k) := rfl
    · rw [max_eq_left hle] at hpow
      have hmax2 : ‖x‖ ^ k ≤ max 1 (‖x‖ ^ k) := le_max_right _ _
      have h1y : (1 : ℝ) ≤ 1 + ‖y‖ ^ k := by linarith [pow_nonneg (norm_nonneg y) k]
      calc ‖x - y‖ ^ k ≤ (2 : ℝ) ^ k * max 1 (‖x‖ ^ k) * 1 := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
        _ ≤ (2 : ℝ) ^ k * max 1 (‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by gcongr
        _ = Cₓ * (1 + ‖y‖ ^ k) := rfl
  calc ‖x - y‖ ^ k * ‖g y‖ ≤ (Cₓ * (1 + ‖y‖ ^ k)) * ‖g y‖ := by gcongr
    _ = Cₓ * ((1 + ‖y‖ ^ k) * ‖g y‖) := by ring

private theorem volume_hyperplane_eq_zero {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ = lam} = 0 := by
  let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {y | y ⟨0, hn⟩ = lam}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  have hs_ne_top : s ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 (fun _ : Fin n ↦ lam + 1) ∈ (⊤ : AffineSubspace ℝ _) :=
      AffineSubspace.mem_top ℝ _ _
    rw [← htop] at hmem; change (lam + 1 : ℝ) = lam at hmem; linarith
  exact Measure.addHaar_affineSubspace volume s hs_ne_top

private theorem aestronglyMeasurable_of_weighted_integrable {k n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * g y) volume) :
    AEStronglyMeasurable g volume := by
  have hinv : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ k)⁻¹) :=
    (measurable_const.add (measurable_norm.pow_const k)).inv
  refine (hinv.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  exact inv_mul_cancel_left₀ (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ k).ne' (g y)

/-- Whole-space integral representation of `movingPlaneDiff`:
`w_{ε, λ}(x) = γ ∫ (‖x - y‖^{2m - n} - ‖x^λ - y‖^{2m - n}) F_ε(y) dy`. -/
theorem movingPlaneDiff_eq_integral {m n : ℕ} (hn : 1 ≤ n) {γ ε α lam : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hε : 0 ≤ ε) (hu_pos : ∀ y, 0 < u y)
    (hu_eq : ∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y)
    (hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
      ‖gjmsNonlinearRHS m n ε α u y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneDiff n hn u lam x =
      γ * ∫ y, (‖x - y‖ ^ (2 * m - n : ℕ) - ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)) *
        gjmsNonlinearRHS m n ε α u y := by
  have hF_meas : AEStronglyMeasurable (gjmsNonlinearRHS m n ε α u) volume :=
    aestronglyMeasurable_of_weighted_integrable (hF_int.congr (Filter.Eventually.of_forall fun y ↦
      by dsimp only; rw [Real.norm_of_nonneg (gjmsNonlinearRHS_pos hε (hu_pos y)).le]))
  rw [movingPlaneDiff_apply, hu_eq x, hu_eq (reflectPlane n hn lam x), ← mul_sub,
    ← integral_sub (integrable_norm_sub_pow_mul hF_meas hF_int x)
      (integrable_norm_sub_pow_mul hF_meas hF_int (reflectPlane n hn lam x))]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only; ring

/-- Half-space integral representation of `movingPlaneDiff`:
`w_{ε, λ}(x) = γ ∫_{Σ_λ} (‖x^λ - y‖^{2m - n} - ‖x - y‖^{2m - n}) (F_ε(y^λ) - F_ε(y)) dy`. -/
theorem movingPlaneDiff_eq_setIntegral_halfSpace {m n : ℕ} (hn : 1 ≤ n) {γ ε α lam : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hε : 0 ≤ ε) (hu_pos : ∀ y, 0 < u y)
    (hu_eq : ∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y)
    (hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
      ‖gjmsNonlinearRHS m n ε α u y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneDiff n hn u lam x =
      γ * ∫ y in halfSpace n hn lam,
        (‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) - ‖x - y‖ ^ (2 * m - n : ℕ)) *
          (gjmsNonlinearRHS m n ε α u (reflectPlane n hn lam y) -
            gjmsNonlinearRHS m n ε α u y) := by
  have hF_meas : AEStronglyMeasurable (gjmsNonlinearRHS m n ε α u) volume :=
    aestronglyMeasurable_of_weighted_integrable (hF_int.congr (Filter.Eventually.of_forall fun y ↦
      by dsimp only; rw [Real.norm_of_nonneg (gjmsNonlinearRHS_pos hε (hu_pos y)).le]))
  rw [movingPlaneDiff_eq_integral hn hε hu_pos hu_eq hF_int x]; congr 1
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (‖x - y‖ ^ (2 * m - n : ℕ) - ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)) *
      gjmsNonlinearRHS m n ε α u y
  have hg_int : Integrable g volume := ((integrable_norm_sub_pow_mul hF_meas hF_int x).sub
    (integrable_norm_sub_pow_mul hF_meas hF_int (reflectPlane n hn lam x))).congr
    (Filter.Eventually.of_forall fun y ↦ by dsimp only [g, Pi.sub_apply]; ring)
  have hs_meas : MeasurableSet (halfSpace n hn lam) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous).measurableSet
  rw [← integral_add_compl hs_meas hg_int]
  have hcompl_ae : (halfSpace n hn lam)ᶜ =ᵐ[volume]
      reflectPlane n hn lam '' halfSpace n hn lam := by
    have himg : reflectPlane n hn lam '' halfSpace n hn lam =
        {y : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ < lam} := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; rw [mem_halfSpace_iff] at hz
        simp only [Set.mem_ofPred_eq, reflectPlane_apply_zero]; linarith
      · intro hy; simp only [Set.mem_ofPred_eq] at hy
        refine ⟨reflectPlane n hn lam y, ?_, reflectPlane_reflectPlane n hn lam y⟩
        rw [mem_halfSpace_iff, reflectPlane_apply_zero]; linarith
    rw [himg]; refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : (halfSpace n hn lam)ᶜ \ {y : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ < lam} ⊆
          {y : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ = lam} := fun y hy ↦ by
        simp only [Set.mem_sdiff, mem_compl_iff, mem_halfSpace_iff, Set.mem_ofPred_eq,
          not_lt] at hy ⊢; linarith
      exact measure_mono_null hsub (volume_hyperplane_eq_zero hn lam)
    · have hsub : {y : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ < lam} \ (halfSpace n hn lam)ᶜ = ∅ := by
        ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_compl_iff, mem_halfSpace_iff,
          not_not, mem_empty_iff_false, iff_false, not_and]; intro hy1 hy2; linarith
      rw [hsub, measure_empty]
  have hemb : MeasurableEmbedding (reflectPlane n hn lam) := by
    rw [← coe_reflectPlaneAffineIsometryEquiv n hn lam]
    exact (reflectPlaneAffineIsometryEquiv n hn lam).toHomeomorph.measurableEmbedding
  rw [setIntegral_congr_set hcompl_ae,
    (measurePreserving_reflectPlane n hn lam).setIntegral_image_emb hemb g (halfSpace n hn lam)]
  have hg_refl_int : IntegrableOn (fun y ↦ g (reflectPlane n hn lam y))
      (halfSpace n hn lam) volume :=
    ((measurePreserving_reflectPlane n hn lam).integrable_comp_emb hemb |>.mpr hg_int).integrableOn
  rw [← integral_add hg_int.integrableOn hg_refl_int]
  refine setIntegral_congr_fun hs_meas fun y _ ↦ ?_; dsimp only [g]
  rw [← norm_reflectPlane_sub n hn lam x y,
    show ‖reflectPlane n hn lam x - reflectPlane n hn lam y‖ = ‖x - y‖ from
      norm_reflectPlane_sub_reflectPlane n hn lam x y]; ring

private theorem movingPlaneKernel_factor_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam)) *
      (‖x - y‖ ^ (2 * m - n : ℕ) - ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)) =
      (lam - y ⟨0, hn⟩) * movingPlaneKernel m n hn γ lam x y := by
  have hx_sub : x ⟨0, hn⟩ - lam ≠ 0 := (sub_pos.mpr hx).ne'
  have hne : x ≠ y ∨ reflectPlane n hn lam x ≠ y := by
    by_contra h; push Not at h; rcases h with ⟨rfl, hxly⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) hxly
    simp only [reflectPlane_apply_zero] at h0; linarith [mem_halfSpace_iff.mp hx]
  rw [norm_sub_pow_sub_reflectPlane_eq hn hnm lam hne, movingPlaneKernel_apply]
  set D : ℝ := ‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)
  calc (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam)) *
        (4 * (x ⟨0, hn⟩ - lam) * (lam - y ⟨0, hn⟩) / D * movingPlanePolyTilde m n hn lam x y)
      = ((x ⟨0, hn⟩ - lam) / (x ⟨0, hn⟩ - lam)) *
          ((lam - y ⟨0, hn⟩) * (4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / D) *
            movingPlanePolyTilde m n hn lam x y)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = (lam - y ⟨0, hn⟩) * (4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / D) *
          movingPlanePolyTilde m n hn lam x y) := by rw [div_self hx_sub, one_mul]

/-- Rescaled moving-plane kernel identities on both `ℝⁿ` and `Σ_λ` for
`x ∈ halfSpace n hn lam` with `0 < ‖x‖`. -/
theorem movingPlaneDiff_mul_eq_integral {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ ε α lam : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hε : 0 ≤ ε) (hu_pos : ∀ y, 0 < u y)
    (hu_eq : ∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y)
    (hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
      ‖gjmsNonlinearRHS m n ε α u y‖) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam) (hx0 : 0 < ‖x‖) :
    ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * (movingPlaneDiff n hn u lam x / (x ⟨0, hn⟩ - lam)) =
      (∫ y, (lam - y ⟨0, hn⟩) * movingPlaneKernel m n hn γ lam x y *
        gjmsNonlinearRHS m n ε α u y) ∧
    ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * (movingPlaneDiff n hn u lam x / (x ⟨0, hn⟩ - lam)) =
      ∫ y in halfSpace n hn lam, (y ⟨0, hn⟩ - lam) * movingPlaneKernel m n hn γ lam x y *
        (gjmsNonlinearRHS m n ε α u (reflectPlane n hn lam y) -
          gjmsNonlinearRHS m n ε α u y) := by
  have _ := hx0
  constructor
  · rw [movingPlaneDiff_eq_integral hn hε hu_pos hu_eq hF_int x, ← mul_div_assoc,
      show ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
          (γ * ∫ y, (‖x - y‖ ^ (2 * m - n : ℕ) - ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)) *
            gjmsNonlinearRHS m n ε α u y) / (x ⟨0, hn⟩ - lam) =
        (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam)) *
          ∫ y, (‖x - y‖ ^ (2 * m - n : ℕ) - ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)) *
            gjmsNonlinearRHS m n ε α u y by ring, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← mul_assoc, movingPlaneKernel_factor_eq hn hnm hx y]
  · rw [movingPlaneDiff_eq_setIntegral_halfSpace hn hε hu_pos hu_eq hF_int x, ← mul_div_assoc,
      show ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
          (γ * ∫ y in halfSpace n hn lam,
            (‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) - ‖x - y‖ ^ (2 * m - n : ℕ)) *
              (gjmsNonlinearRHS m n ε α u (reflectPlane n hn lam y) -
                gjmsNonlinearRHS m n ε α u y)) / (x ⟨0, hn⟩ - lam) =
        (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam)) *
          ∫ y in halfSpace n hn lam,
            (‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) - ‖x - y‖ ^ (2 * m - n : ℕ)) *
              (gjmsNonlinearRHS m n ε α u (reflectPlane n hn lam y) -
                gjmsNonlinearRHS m n ε α u y) by ring, ← integral_const_mul]
    have hs_meas : MeasurableSet (halfSpace n hn lam) :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous).measurableSet
    refine setIntegral_congr_fun hs_meas fun y _ ↦ ?_; dsimp only
    have hneg : (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam)) *
        (‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) - ‖x - y‖ ^ (2 * m - n : ℕ)) =
        (y ⟨0, hn⟩ - lam) * movingPlaneKernel m n hn γ lam x y := by
      linarith [movingPlaneKernel_factor_eq (γ := γ) hn hnm hx y]
    rw [← mul_assoc, hneg]

/-! ### Section 3: Kernel Estimates and Large-`λ₀` Initialization -/

private theorem coord_le_norm {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    x ⟨0, hn⟩ ≤ ‖x‖ :=
  (Real.le_norm_self (x ⟨0, hn⟩)).trans (PiLp.norm_apply_le x ⟨0, hn⟩)

private theorem movingPlaneKernel_nonneg {m n : ℕ} (hn : 1 ≤ n) {γ lam : ℝ} (hγ : 0 ≤ γ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ movingPlaneKernel m n hn γ lam x y := by
  rw [movingPlaneKernel_apply]
  have hpoly : 0 ≤ movingPlanePolyTilde m n hn lam x y := Finset.sum_nonneg fun k _ ↦ by positivity
  have hnum : 0 ≤ ‖x‖ ^ ((2 : ℝ) + n - 2 * m) := Real.rpow_nonneg (norm_nonneg x) _
  have hden : 0 ≤ ‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) :=
    by positivity
  positivity

/-- Upper bound on `movingPlaneKernel` in the critical order gap `2 * m - n = 1`. -/
theorem movingPlaneKernel_upper_bound_one {m n : ℕ} (hn : 1 ≤ n) (hgap : 2 * m - n = 1)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam) (hy : y ∈ halfSpace n hn lam)
    (hxy : x ≠ y) :
    movingPlaneKernel m n hn γ lam x y ≤ 4 * γ * (‖x‖ / ‖x - y‖) := by
  have _ := hy
  have hx0 : 0 < ‖x‖ :=
    lt_of_lt_of_le hlam ((mem_halfSpace_iff.mp hx).le.trans (coord_le_norm hn x))
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : (2 : ℝ) + n - 2 * m = 1 := by
    have hcast : (2 * (m : ℝ)) = (n : ℝ) + 1 := by exact_mod_cast (show 2 * m = n + 1 by omega)
    linarith
  rw [movingPlaneKernel_apply, hgap, hexp, Real.rpow_one, movingPlanePolyTilde_apply, hgap]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, mul_zero, pow_zero, mul_one,
    pow_one]
  have hden : ‖x - y‖ ≤ ‖x - y‖ + ‖reflectPlane n hn lam x - y‖ := by
    linarith [norm_nonneg (reflectPlane n hn lam x - y)]
  have hdiv : ‖x‖ / (‖x - y‖ + ‖reflectPlane n hn lam x - y‖) ≤ ‖x‖ / ‖x - y‖ :=
    div_le_div_of_nonneg_left hx0.le hxy0 hden
  nlinarith

/-- Upper bound on `movingPlaneKernel` for higher order gaps `3 ≤ 2 * m - n`. -/
theorem movingPlaneKernel_upper_bound_ge_three {m n : ℕ} (hn : 1 ≤ n) (hgap : 3 ≤ 2 * m - n)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam) (hy : y ∈ halfSpace n hn lam) :
    movingPlaneKernel m n hn γ lam x y ≤
      (8 * γ * (2 * m - n : ℕ) * (2 : ℝ) ^ (2 * m - n - 2 : ℕ)) *
        ‖y‖ ^ (2 * m - n - 2 : ℕ) := by
  set N : ℕ := 2 * m - n
  have hx_gt1 : 1 < ‖x‖ :=
    lt_of_le_of_lt hlam ((mem_halfSpace_iff.mp hx).trans_le (coord_le_norm hn x))
  have hy_gt1 : 1 < ‖y‖ :=
    lt_of_le_of_lt hlam ((mem_halfSpace_iff.mp hy).trans_le (coord_le_norm hn y))
  set a : ℝ := ‖x - y‖
  set b : ℝ := ‖reflectPlane n hn lam x - y‖
  have hab : a < b := norm_sub_lt_norm_reflectPlane_sub hx hy
  have hb0 : 0 < b := lt_of_le_of_lt (norm_nonneg _) hab
  have hpoly_le : movingPlanePolyTilde m n hn lam x y ≤ (N : ℝ) * b ^ (2 * (N - 1)) := by
    rw [movingPlanePolyTilde_apply]
    calc ∑ k ∈ Finset.range N, a ^ (2 * (N - 1 - k)) * b ^ (2 * k)
        ≤ ∑ _k ∈ Finset.range N, b ^ (2 * (N - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hexp : 2 * (N - 1 - k) + 2 * k = 2 * (N - 1) := by omega
          calc a ^ (2 * (N - 1 - k)) * b ^ (2 * k)
              ≤ b ^ (2 * (N - 1 - k)) * b ^ (2 * k) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hab.le _)
                  (by positivity)
            _ = b ^ (2 * (N - 1)) := by rw [← pow_add, hexp]
      _ = (N : ℝ) * b ^ (2 * (N - 1)) := by simp
  have hden_ge : b ^ N ≤ a ^ N + b ^ N := by linarith [pow_nonneg (norm_nonneg (x - y)) N]
  have hquot_le : movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N) ≤
      (N : ℝ) * b ^ (N - 2 : ℕ) := by
    have hbN : 0 < b ^ N := pow_pos hb0 N
    calc movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N)
        ≤ ((N : ℝ) * b ^ (2 * (N - 1))) / b ^ N :=
          div_le_div₀ (by positivity) hpoly_le hbN hden_ge
      _ = (N : ℝ) * (b ^ (2 * (N - 1)) / b ^ N) := by ring
      _ = (N : ℝ) * b ^ (N - 2 : ℕ) := by
          have hexp : 2 * (N - 1) = (N - 2) + N := by omega
          rw [hexp, pow_add, mul_div_cancel_right₀ _ hbN.ne']
  have hb_tri : b ≤ ‖x‖ + ‖y‖ := by
    have hnorm_refl := norm_reflectPlane_lt_of_mem_halfSpace (by linarith : 0 < lam) hx
    have htri : b ≤ ‖reflectPlane n hn lam x‖ + ‖y‖ := norm_sub_le _ _
    linarith
  have hb_pow : b ^ (N - 2 : ℕ) ≤
      (2 : ℝ) ^ (N - 2 : ℕ) * (‖x‖ ^ (N - 2 : ℕ) + ‖y‖ ^ (N - 2 : ℕ)) := by
    have hmax : ‖x‖ + ‖y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
      linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
    have h1 : b ^ (N - 2 : ℕ) ≤ (2 * max ‖x‖ ‖y‖) ^ (N - 2 : ℕ) :=
      pow_le_pow_left₀ hb0.le (hb_tri.trans hmax) _
    rw [mul_pow] at h1
    rcases le_total ‖x‖ ‖y‖ with hxy | hxy
    · rw [max_eq_right hxy] at h1
      nlinarith [pow_nonneg (norm_nonneg x) (N - 2), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (N - 2)]
    · rw [max_eq_left hxy] at h1
      nlinarith [pow_nonneg (norm_nonneg y) (N - 2), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (N - 2)]
  have hx_rpow_eq : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (N - 2 : ℕ) = 1 := by
    rw [← Real.rpow_natCast ‖x‖ (N - 2), ← Real.rpow_add (by linarith : 0 < ‖x‖)]
    have hexp : (2 : ℝ) + n - 2 * m + ((N - 2 : ℕ) : ℝ) = 0 := by
      have hN2 : ((N - 2 : ℕ) : ℝ) = (2 * (m : ℝ)) - n - 2 := by
        dsimp only [N]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    rw [hexp, Real.rpow_zero]
  have hx_rpow_le1 : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos hx_gt1.le ?_
    have hcast : (n : ℝ) + 3 ≤ 2 * (m : ℝ) := by exact_mod_cast (show n + 3 ≤ 2 * m by omega)
    linarith
  have hy_one_le : 1 ≤ ‖y‖ ^ (N - 2 : ℕ) := one_le_pow₀ hy_gt1.le
  rw [movingPlaneKernel_apply,
    show 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / (a ^ N + b ^ N)) *
        movingPlanePolyTilde m n hn lam x y =
      4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
        (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N)) by ring]
  calc 4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
        (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N))
      ≤ 4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ((N : ℝ) * b ^ (N - 2 : ℕ)) := by gcongr
    _ ≤ 4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
          ((N : ℝ) * ((2 : ℝ) ^ (N - 2 : ℕ) * (‖x‖ ^ (N - 2 : ℕ) + ‖y‖ ^ (N - 2 : ℕ)))) := by
          gcongr
    _ = 4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ) *
          ((‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (N - 2 : ℕ)) +
            ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ)) := by ring
    _ = 4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ) *
          (1 + ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ)) := by rw [hx_rpow_eq]
    _ ≤ 4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ) *
          (‖y‖ ^ (N - 2 : ℕ) + 1 * ‖y‖ ^ (N - 2 : ℕ)) := by gcongr
    _ = (8 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ)) * ‖y‖ ^ (N - 2 : ℕ) := by ring

/-- Uniform positive lower bound on `movingPlaneKernel` for `y ∈ ball 0 1`,
`x ∈ halfSpace n hn lam`, and `2 ≤ lam`. -/
theorem movingPlaneKernel_lower_bound_ball {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 2 ≤ lam)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    2 * γ / (2 : ℝ) ^ (3 * (2 * m - n : ℕ) - 2 : ℕ) ≤
      movingPlaneKernel m n hn γ lam x y := by
  set N : ℕ := 2 * m - n
  have hN : 1 ≤ N := by omega
  have hx_gt2 : 2 < ‖x‖ :=
    lt_of_le_of_lt hlam ((mem_halfSpace_iff.mp hx).trans_le (coord_le_norm hn x))
  have hx0 : 0 < ‖x‖ := by linarith
  have hy_lt1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  set a : ℝ := ‖x - y‖
  set b : ℝ := ‖reflectPlane n hn lam x - y‖
  have ha_ge : ‖x‖ / 2 ≤ a := by linarith [norm_sub_norm_le x y]
  have ha0 : 0 < a := by linarith
  have ha_le : a ≤ 2 * ‖x‖ := by linarith [norm_sub_le x y]
  have hb_le : b ≤ 2 * ‖x‖ := by
    have hnorm_refl := norm_reflectPlane_lt_of_mem_halfSpace (by linarith : 0 < lam) hx
    have htri : b ≤ ‖reflectPlane n hn lam x‖ + ‖y‖ := norm_sub_le _ _
    linarith
  have hpoly_nn : 0 ≤ movingPlanePolyTilde m n hn lam x y :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hpoly_ge : a ^ (2 * (N - 1)) ≤ movingPlanePolyTilde m n hn lam x y := by
    rw [movingPlanePolyTilde_apply]
    simpa using Finset.single_le_sum (f := fun k ↦ a ^ (2 * (N - 1 - k)) * b ^ (2 * k))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr hN)
  have hden_pos : 0 < a ^ N + b ^ N := by have : 0 < a ^ N := pow_pos ha0 N; positivity
  have hden_le : a ^ N + b ^ N ≤ 2 * (2 * ‖x‖) ^ N := by
    linarith [pow_le_pow_left₀ ha0.le ha_le N, pow_le_pow_left₀ (norm_nonneg _) hb_le N]
  have ha_pow_ge : (‖x‖ / 2) ^ (2 * (N - 1)) ≤ a ^ (2 * (N - 1)) :=
    pow_le_pow_left₀ (by positivity) ha_ge _
  have hquot_ge :
      ((‖x‖ / 2) ^ (2 * (N - 1))) / (2 * (2 * ‖x‖) ^ N) ≤
        movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N) := by
    calc ((‖x‖ / 2) ^ (2 * (N - 1))) / (2 * (2 * ‖x‖) ^ N)
        ≤ a ^ (2 * (N - 1)) / (2 * (2 * ‖x‖) ^ N) := by gcongr
      _ ≤ movingPlanePolyTilde m n hn lam x y / (2 * (2 * ‖x‖) ^ N) := by gcongr
      _ ≤ movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N) :=
          div_le_div_of_nonneg_left hpoly_nn hden_pos hden_le
  have hexp_cancel :
      ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
        (((‖x‖ / 2) ^ (2 * (N - 1))) / (2 * (2 * ‖x‖) ^ N)) =
      1 / (2 * (2 : ℝ) ^ (3 * N - 2 : ℕ)) := by
    rw [div_pow, mul_pow]
    have hx_cancel : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (2 * (N - 1)) = ‖x‖ ^ N := by
      rw [← Real.rpow_natCast ‖x‖ (2 * (N - 1)), ← Real.rpow_add hx0, ← Real.rpow_natCast ‖x‖ N]
      congr 1
      have hN_cast : (N : ℝ) = 2 * (m : ℝ) - n := by
        dsimp only [N]; rw [Nat.cast_sub hnm.le]; push_cast; ring
      have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
      push_cast; linarith
    have h2_pow : (2 : ℝ) ^ (2 * (N - 1)) * (2 : ℝ) ^ N = (2 : ℝ) ^ (3 * N - 2 : ℕ) := by
      rw [← pow_add]; congr 1; omega
    have hxN_ne : ‖x‖ ^ N ≠ 0 := pow_ne_zero N hx0.ne'
    calc ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ((‖x‖ ^ (2 * (N - 1)) / (2 : ℝ) ^ (2 * (N - 1))) /
          (2 * ((2 : ℝ) ^ N * ‖x‖ ^ N)))
        = ((‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (2 * (N - 1))) / ‖x‖ ^ N) /
            (2 * ((2 : ℝ) ^ (2 * (N - 1)) * (2 : ℝ) ^ N)) := by field_simp
      _ = 1 / (2 * (2 : ℝ) ^ (3 * N - 2 : ℕ)) := by rw [hx_cancel, div_self hxN_ne, h2_pow]
  rw [movingPlaneKernel_apply,
    show 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / (a ^ N + b ^ N)) *
        movingPlanePolyTilde m n hn lam x y =
      4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
        (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N))) by ring]
  have hmul : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
      (((‖x‖ / 2) ^ (2 * (N - 1))) / (2 * (2 * ‖x‖) ^ N)) ≤
      ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
        (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N)) :=
    mul_le_mul_of_nonneg_left hquot_ge (Real.rpow_nonneg hx0.le _)
  rw [hexp_cancel] at hmul
  calc 2 * γ / (2 : ℝ) ^ (3 * N - 2 : ℕ)
      = 4 * γ * (1 / (2 * (2 : ℝ) ^ (3 * N - 2 : ℕ))) := by field_simp; ring
    _ ≤ 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
          (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

private theorem exists_upper_bound_tail_integral {m n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (hnm : n < 2 * m) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M_I2 : ℝ, 0 ≤ M_I2 ∧ ∀ {lam : ℝ}, 2 ≤ lam →
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ halfSpace n (by omega) lam →
        ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ},
          IntegrableOn g (halfSpace n (by omega) lam) volume →
          (∀ y ∈ halfSpace n (by omega) lam, 0 ≤ g y) →
          (∀ y ∈ halfSpace n (by omega) lam,
            g y ≤ (y ⟨0, by omega⟩ - lam) *
              movingPlaneKernel m n (by omega) γ lam x y / (1 + ‖y‖ ^ (2 * m + n : ℕ))) →
          ∫ y in halfSpace n (by omega) lam, g y ≤ M_I2 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hgap_cases : 2 * m - n = 1 ∨ 3 ≤ 2 * m - n := by rcases hn_odd with ⟨k, rfl⟩; omega
  let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvol_nn : 0 ≤ volB1 := measureReal_nonneg
  have hexp_ext : -2 * (n : ℝ) < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3]
  have hint_ext : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-2 * (n : ℝ)))
      (closedBall 0 2)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num : (0 : ℝ) < 2)).mpr hexp_ext
  have hint_ext_le : ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ,
      ‖z‖ ^ (-2 * (n : ℝ)) ≤ volB1 := by
    rw [MeasureTheory.integral_norm_rpow_compl_closedBall hexp_ext (by norm_num : (0 : ℝ) < 2),
      finrank_euclideanSpace_fin, show (n : ℝ) + -2 * (n : ℝ) = -(n : ℝ) by ring, neg_neg]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2_le1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc (n : ℝ) * volB1 * ((2 : ℝ) ^ (-(n : ℝ)) / (n : ℝ))
        = volB1 * (2 : ℝ) ^ (-(n : ℝ)) := by field_simp
      _ ≤ volB1 * 1 := by gcongr
      _ = volB1 := mul_one volB1
  rcases hgap_cases with hgap1 | hgap3
  · let M_I2 : ℝ :=
      (8 * γ + 4 * γ * (2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n - 1 : ℕ) * (n : ℝ)) * volB1
    refine ⟨M_I2, by positivity, fun {lam} hlam {x} hx {g} hg_int _hg_nn hg_le ↦ ?_⟩
    have hx_gt2 : 2 < ‖x‖ :=
      lt_of_le_of_lt hlam ((mem_halfSpace_iff.mp hx).trans_le (coord_le_norm hn1 x))
    have hx0 : 0 < ‖x‖ := by linarith
    let cLoc : ℝ := 4 * γ * (2 : ℝ) ^ (2 * n) * ‖x‖ / ‖x‖ ^ (2 * n)
    let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ.indicator
        (fun z ↦ 8 * γ * ‖z‖ ^ (-2 * (n : ℝ))) y +
      (ball x (4 * ‖x‖)).indicator (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y
    have hexp_loc : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (-1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3]
    have hint_loc : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖x - z‖ ^ (-1 : ℝ))
        (ball x (4 * ‖x‖)) volume := TauCeti.integrableOn_norm_sub_rpow_ball hexp_loc x
    have h1_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ.indicator
          (fun z ↦ 8 * γ * ‖z‖ ^ (-2 * (n : ℝ))) y) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet.compl).mpr
        (hint_ext.const_mul (8 * γ))
    have h2_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (ball x (4 * ‖x‖)).indicator (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (hint_loc.const_mul cLoc)
    have hdom_int : Integrable dom volume := h1_int.add h2_int
    have hs_meas : MeasurableSet (halfSpace n hn1 lam) :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous).measurableSet
    have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ y :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton x)) fun _ hy hxy ↦ hy hxy.symm
    have hle_ae : ∀ᵐ y ∂volume, y ∈ halfSpace n hn1 lam → g y ≤ dom y := by
      filter_upwards [hae_ne] with y hxy hy
      have hy_gt2 : 2 < ‖y‖ :=
        lt_of_le_of_lt hlam ((mem_halfSpace_iff.mp hy).trans_le (coord_le_norm hn1 y))
      have hy0 : 0 < ‖y‖ := by linarith
      have hy_sub_le : y ⟨0, hn1⟩ - lam ≤ ‖y‖ := by linarith [coord_le_norm hn1 y]
      have hker := movingPlaneKernel_upper_bound_one hn1 hgap1 hγ.le (by linarith) hx hy hxy
      have hden_ge : ‖y‖ ^ (2 * n + 1) ≤ 1 + ‖y‖ ^ (2 * m + n : ℕ) := by
        have : 2 * m + n = 2 * n + 1 := by omega
        rw [this]; linarith
      have hg_y : g y ≤ 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ ^ (2 * n))⁻¹ := by
        have h1 := hg_le y hy
        have hker_nn := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
        have hstep : g y ≤ 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ / ‖y‖ ^ (2 * n + 1)) := by
          calc g y ≤ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y /
                (1 + ‖y‖ ^ (2 * m + n : ℕ)) := h1
            _ ≤ ‖y‖ * (4 * γ * (‖x‖ / ‖x - y‖)) / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by gcongr
            _ = 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by ring
            _ ≤ 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ / ‖y‖ ^ (2 * n + 1)) := by gcongr
        have hy_pow_simp : ‖y‖ / ‖y‖ ^ (2 * n + 1) = (‖y‖ ^ (2 * n))⁻¹ := by
          rw [pow_succ]; field_simp
        rwa [hy_pow_simp] at hstep
      have hdom1_nn : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ.indicator
          (fun z ↦ 8 * γ * ‖z‖ ^ (-2 * (n : ℝ))) y :=
        indicator_nonneg (fun _ _ ↦ by positivity) y
      have hdom2_nn : 0 ≤ (ball x (4 * ‖x‖)).indicator
          (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y := indicator_nonneg (fun _ _ ↦ by positivity) y
      by_cases hnear : ‖y‖ < ‖x‖ / 2 ∨ 2 * ‖x‖ < ‖y‖
      · have hdist_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
          rcases hnear with hlt | hgt
          · linarith [norm_sub_norm_le x y]
          · have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
        have hquot2 : ‖x‖ / ‖x - y‖ ≤ 2 := by
          rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]; linarith
        have hy_compl : y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ := by
          simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hy_gt2
        have hrpow_eq : (‖y‖ ^ (2 * n))⁻¹ = ‖y‖ ^ (-2 * (n : ℝ)) := by
          rw [← Real.rpow_natCast ‖y‖ (2 * n), ← Real.rpow_neg hy0.le]; congr 1; push_cast; ring
        have hle1 : 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ ^ (2 * n))⁻¹ ≤
            (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ.indicator
              (fun z ↦ 8 * γ * ‖z‖ ^ (-2 * (n : ℝ))) y := by
          rw [indicator_of_mem hy_compl, ← hrpow_eq]
          have : 4 * γ * (‖x‖ / ‖x - y‖) ≤ 8 * γ := by nlinarith
          nlinarith [inv_pos.mpr (pow_pos hy0 (2 * n))]
        dsimp only [dom]; linarith
      · push Not at hnear; rcases hnear with ⟨hy_ge, hy_le⟩
        have hy_ball : y ∈ ball x (4 * ‖x‖) := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith [norm_sub_le x y]
        have hy_inv_le : (‖y‖ ^ (2 * n))⁻¹ ≤ (2 : ℝ) ^ (2 * n) / ‖x‖ ^ (2 * n) := by
          calc (‖y‖ ^ (2 * n))⁻¹ ≤ ((‖x‖ / 2) ^ (2 * n))⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hy_ge _)
            _ = (2 : ℝ) ^ (2 * n) / ‖x‖ ^ (2 * n) := by rw [div_pow, inv_div]
        have hle2 : 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ ^ (2 * n))⁻¹ ≤
            (ball x (4 * ‖x‖)).indicator (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y := by
          rw [indicator_of_mem hy_ball, Real.rpow_neg_one]
          calc 4 * γ * (‖x‖ / ‖x - y‖) * (‖y‖ ^ (2 * n))⁻¹
              ≤ 4 * γ * (‖x‖ / ‖x - y‖) * ((2 : ℝ) ^ (2 * n) / ‖x‖ ^ (2 * n)) :=
                mul_le_mul_of_nonneg_left hy_inv_le (by positivity)
            _ = cLoc * ‖x - y‖⁻¹ := by dsimp only [cLoc]; rw [div_eq_mul_inv]; ring
        dsimp only [dom]; linarith
    have hint_le1 : ∫ y in halfSpace n hn1 lam, g y ≤ ∫ y, dom y :=
      (setIntegral_mono_on_ae hg_int hdom_int.integrableOn hs_meas hle_ae).trans
        (setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [dom]; exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) y)
            (indicator_nonneg (fun _ _ ↦ by positivity) y)))
    have hdom_eval : ∫ y, dom y ≤ M_I2 := by
      dsimp only [dom]
      rw [integral_add h1_int h2_int, integral_indicator isClosed_closedBall.measurableSet.compl,
        integral_indicator measurableSet_ball, integral_const_mul, integral_const_mul,
        TauCeti.integral_norm_sub_rpow_ball hexp_loc (by positivity : 0 ≤ 4 * ‖x‖) x,
        finrank_euclideanSpace_fin]
      have hterm1 : 8 * γ * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ,
          ‖z‖ ^ (-2 * (n : ℝ)) ≤ 8 * γ * volB1 := by gcongr
      have hterm2 : cLoc * ((n : ℝ) * volB1 *
          ((4 * ‖x‖) ^ ((n : ℝ) + -1) / ((n : ℝ) + -1))) ≤
          (4 * γ * (2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n - 1 : ℕ) * (n : ℝ)) * volB1 := by
        have hn1_cast : (n : ℝ) + -1 = ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn1, Nat.cast_one]; ring
        have hn1_ge2 : (1 : ℝ) ≤ (n : ℝ) + -1 := by
          have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          linarith
        rw [hn1_cast, Real.rpow_natCast, mul_pow, ← hn1_cast]
        have hdiv_le : (4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ) / ((n : ℝ) + -1) ≤
            (4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ) := div_le_self (by positivity) hn1_ge2
        have hx_pow_le : ‖x‖ * ‖x‖ ^ (n - 1 : ℕ) / ‖x‖ ^ (2 * n) ≤ 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hn1, div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by linarith : 1 ≤ ‖x‖) (by omega)
        calc cLoc * ((n : ℝ) * volB1 * ((4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ) / ((n : ℝ) + -1)))
            ≤ cLoc * ((n : ℝ) * volB1 * ((4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ))) := by gcongr
          _ = (4 * γ * (2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n - 1 : ℕ) * (n : ℝ) * volB1) *
                (‖x‖ * ‖x‖ ^ (n - 1 : ℕ) / ‖x‖ ^ (2 * n)) := by dsimp only [cLoc]; ring
          _ ≤ (4 * γ * (2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n - 1 : ℕ) * (n : ℝ) * volB1) * 1 := by gcongr
          _ = (4 * γ * (2 : ℝ) ^ (2 * n) * (4 : ℝ) ^ (n - 1 : ℕ) * (n : ℝ)) * volB1 := by ring
      dsimp only [M_I2]; linarith
    exact hint_le1.trans hdom_eval
  · let C_P : ℝ := 8 * γ * (2 * m - n : ℕ) * (2 : ℝ) ^ (2 * m - n - 2 : ℕ)
    let M_I2 : ℝ := C_P * volB1
    have hCP_nn : 0 ≤ C_P := by positivity
    refine ⟨M_I2, by positivity, fun {lam} hlam {x} hx {g} hg_int _hg_nn hg_le ↦ ?_⟩
    let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ.indicator
        (fun z ↦ C_P * ‖z‖ ^ (-2 * (n : ℝ))) y
    have hdom_int : Integrable dom volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet.compl).mpr
        (hint_ext.const_mul C_P)
    have hs_meas : MeasurableSet (halfSpace n hn1 lam) :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous).measurableSet
    have hle_pt : ∀ y ∈ halfSpace n hn1 lam, g y ≤ dom y := fun y hy ↦ by
      have hy_gt2 : 2 < ‖y‖ :=
        lt_of_le_of_lt hlam ((mem_halfSpace_iff.mp hy).trans_le (coord_le_norm hn1 y))
      have hy0 : 0 < ‖y‖ := by linarith
      have hy_compl : y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hy_gt2
      have hker := movingPlaneKernel_upper_bound_ge_three hn1 hgap3 hγ.le (by linarith) hx hy
      have hker_nn := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
      have hy_sub_le : y ⟨0, hn1⟩ - lam ≤ ‖y‖ := by linarith [coord_le_norm hn1 y]
      have hpow_eq : ‖y‖ * ‖y‖ ^ (2 * m - n - 2 : ℕ) * ‖y‖ ^ (2 * n) =
          ‖y‖ ^ (2 * m + n - 1 : ℕ) := by
        have hexp : 1 + (2 * m - n - 2) + 2 * n = 2 * m + n - 1 := by omega
        calc ‖y‖ * ‖y‖ ^ (2 * m - n - 2 : ℕ) * ‖y‖ ^ (2 * n)
            = ‖y‖ ^ 1 * ‖y‖ ^ (2 * m - n - 2 : ℕ) * ‖y‖ ^ (2 * n) := by rw [pow_one]
          _ = ‖y‖ ^ (1 + (2 * m - n - 2) + 2 * n) := by rw [← pow_add, ← pow_add]
          _ = ‖y‖ ^ (2 * m + n - 1 : ℕ) := by rw [hexp]
      have hden_ge : ‖y‖ ^ (2 * m + n - 1 : ℕ) ≤ 1 + ‖y‖ ^ (2 * m + n : ℕ) := by
        have hle_pow : ‖y‖ ^ (2 * m + n - 1 : ℕ) ≤ ‖y‖ ^ (2 * m + n : ℕ) :=
          pow_le_pow_right₀ (by linarith : 1 ≤ ‖y‖) (by omega)
        linarith
      have hrat_le : ‖y‖ * ‖y‖ ^ (2 * m - n - 2 : ℕ) / (1 + ‖y‖ ^ (2 * m + n : ℕ)) ≤
          ‖y‖ ^ (-2 * (n : ℝ)) := by
        have hrpow_eq : (‖y‖ ^ (2 * n))⁻¹ = ‖y‖ ^ (-2 * (n : ℝ)) := by
          rw [← Real.rpow_natCast ‖y‖ (2 * n), ← Real.rpow_neg hy0.le]; congr 1; push_cast; ring
        rw [← hrpow_eq, div_le_iff₀ (by positivity)]
        have h1 : ‖y‖ * ‖y‖ ^ (2 * m - n - 2 : ℕ) =
            (‖y‖ ^ (2 * n))⁻¹ * ‖y‖ ^ (2 * m + n - 1 : ℕ) := by rw [← hpow_eq]; field_simp
        rw [h1]; gcongr
      dsimp only [dom]; rw [indicator_of_mem hy_compl]
      calc g y ≤ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y /
            (1 + ‖y‖ ^ (2 * m + n : ℕ)) := hg_le y hy
        _ ≤ ‖y‖ * (C_P * ‖y‖ ^ (2 * m - n - 2 : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by gcongr
        _ = C_P * (‖y‖ * ‖y‖ ^ (2 * m - n - 2 : ℕ) / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by ring
        _ ≤ C_P * ‖y‖ ^ (-2 * (n : ℝ)) := by gcongr
    calc ∫ y in halfSpace n hn1 lam, g y
        ≤ ∫ y in halfSpace n hn1 lam, dom y :=
          setIntegral_mono_on hg_int hdom_int.integrableOn hs_meas hle_pt
      _ ≤ ∫ y, dom y := setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun y ↦
          indicator_nonneg (fun _ _ ↦ by positivity) y)
      _ = C_P * ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)ᶜ, ‖z‖ ^ (-2 * (n : ℝ)) := by
          dsimp only [dom]
          rw [integral_indicator isClosed_closedBall.measurableSet.compl, integral_const_mul]
      _ ≤ C_P * volB1 := by gcongr

/-- Moving-plane initialization for large `λ₀`: there exists `lam₀ ≥ 2`, depending only on
`m, n, γ, εStar, C`, such that for every `ε ∈ [0, εStar]`, `α ∈ (0, (n + 2m) / (2m - n)]`,
every conformally bounded integral-equation solution `u`, and every `lam ≥ lam₀`,
`movingPlaneDiff` is strictly positive (hence nonnegative) on `halfSpace n hn lam`. -/
theorem exists_lambda0_movingPlaneDiff_nonneg {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {γ εStar C : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar) (_hεStar1 : εStar < 1)
    (hC : 1 ≤ C) :
    ∃ lam₀ : ℝ, 2 ≤ lam₀ ∧
      ∀ ε ∈ Set.Icc 0 εStar, ∀ α ∈ Set.Ioc 0 (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          IsConformalBounded m n C u →
          (∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y) →
          ∀ lam ≥ lam₀, ∀ x ∈ halfSpace n (by omega) lam,
            0 < movingPlaneDiff n (by omega) u lam x ∧
              0 ≤ movingPlaneDiff n (by omega) u lam x := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨c₁, hc₁, C₁, hC₁, hF_bounds⟩ :=
    gjmsNonlinearRHS_bounds_of_isConformalBounded (m := m) (n := n) hnm hεStar0.le hC
  obtain ⟨M_I2, hM_nn, hI2_bound⟩ :=
    exists_upper_bound_tail_integral (m := m) hn_odd hn hnm hγ
  let c_P : ℝ := 2 * γ / (2 : ℝ) ^ (3 * (2 * m - n : ℕ) - 2 : ℕ)
  have hc_P : 0 < c_P := by positivity
  let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvol_pos : 0 < volB1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let c_I1 : ℝ := c₁ / 2 * c_P * volB1
  have hc_I1 : 0 < c_I1 := by positivity
  let lam₀ : ℝ := max 2 ((C₁ * M_I2 + 1) / c_I1 + 1)
  have hlam₀_ge2 : 2 ≤ lam₀ := le_max_left _ _
  refine ⟨lam₀, hlam₀_ge2, fun ε hε α hα u hu_cb hu_eq lam hlam x hx ↦ ?_⟩
  have hlam2 : 2 ≤ lam := hlam₀_ge2.trans hlam
  have hx0 : 0 < ‖x‖ :=
    lt_of_lt_of_le (by linarith : 0 < lam)
      ((mem_halfSpace_iff.mp hx).le.trans (coord_le_norm hn1 x))
  have hu_pos : ∀ y, 0 < u y := fun y ↦ by
    have hC0 : 0 < C := by linarith
    have hf0 : 0 < stereoConformalFactor y := stereoConformalFactor_pos y
    exact lt_of_lt_of_le (by positivity) (hu_cb y).1
  have hF_meas : AEStronglyMeasurable (gjmsNonlinearRHS m n ε α u) volume := by
    have hint0 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ (2 * m - n : ℕ) *
          gjmsNonlinearRHS m n ε α u y) volume := by
      by_contra hnot
      have h0 := hu_eq 0; rw [integral_undef hnot, mul_zero] at h0; linarith [hu_pos 0]
    have hinv_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ (2 * m - n : ℕ))⁻¹) :=
      ((measurable_const.sub measurable_id).norm.pow_const _).inv
    refine (hinv_meas.aestronglyMeasurable.mul hint0.aestronglyMeasurable).congr
      (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton 0)) fun y hy ↦ ?_)
    have hy_pos : 0 < ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ (2 * m - n : ℕ) := by
      rw [zero_sub, norm_neg]; exact pow_pos (norm_pos_iff.mpr hy) _
    exact inv_mul_cancel_left₀ hy_pos.ne' _
  have hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
      ‖gjmsNonlinearRHS m n ε α u y‖) volume :=
    integrable_weighted_of_le_div hn1 hnm hF_meas
      (fun y ↦ (gjmsNonlinearRHS_pos hε.1 (hu_pos y)).le)
      (fun y ↦ (hF_bounds hε.1 hε.2 hα.1 hα.2 hu_cb y).2)
  have hident := (movingPlaneDiff_mul_eq_integral hn1 hnm hε.1 hu_pos hu_eq hF_int hx hx0).1
  set h_intgd : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (lam - y ⟨0, hn1⟩) * movingPlaneKernel m n hn1 γ lam x y * gjmsNonlinearRHS m n ε α u y
  have hh_int : Integrable h_intgd volume := by
    have hsub := ((integrable_norm_sub_pow_mul hF_meas hF_int x).sub
      (integrable_norm_sub_pow_mul hF_meas hF_int (reflectPlane n hn1 lam x))).const_mul
      (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn1⟩ - lam))
    refine hsub.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [h_intgd, Pi.sub_apply]
    rw [← sub_mul, ← mul_assoc, movingPlaneKernel_factor_eq hn1 hnm hx y]
  have hs_meas : MeasurableSet (halfSpace n hn1 lam) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous).measurableSet
  rw [← integral_add_compl hs_meas hh_int] at hident
  have hB1_sub : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ (halfSpace n hn1 lam)ᶜ := fun y hy ↦ by
    rw [mem_compl_iff, mem_halfSpace_iff, not_lt]
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    linarith [coord_le_norm hn1 y]
  have hcompl_ge : c_I1 * (lam - 1) ≤ ∫ y in (halfSpace n hn1 lam)ᶜ, h_intgd y := by
    have hnn_compl : 0 ≤ᵐ[volume.restrict (halfSpace n hn1 lam)ᶜ] h_intgd := by
      rw [EventuallyLE, ae_restrict_iff' hs_meas.compl]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [mem_compl_iff, mem_halfSpace_iff, not_lt] at hy; dsimp only [h_intgd]
      have h1 : 0 ≤ lam - y ⟨0, hn1⟩ := sub_nonneg.mpr hy
      have h2 := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
      have h3 : 0 ≤ gjmsNonlinearRHS m n ε α u y := (gjmsNonlinearRHS_pos hε.1 (hu_pos y)).le
      positivity
    have hmono1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, h_intgd y ≤
        ∫ y in (halfSpace n hn1 lam)ᶜ, h_intgd y :=
      setIntegral_mono_set hh_int.integrableOn hnn_compl hB1_sub.eventuallySubset
    have hB1_ge : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((lam - 1) * c_P * (c₁ / 2)) ≤
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, h_intgd y := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hh_int.integrableOn measurableSet_ball fun y hy ↦ ?_
      dsimp only [h_intgd]
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      have hy_coord : lam - 1 ≤ lam - y ⟨0, hn1⟩ := by linarith [coord_le_norm hn1 y]
      have hP_lo : c_P ≤ movingPlaneKernel m n hn1 γ lam x y :=
        movingPlaneKernel_lower_bound_ball hn1 hnm hγ hlam2 hx hy
      have hF_lo : c₁ / 2 ≤ gjmsNonlinearRHS m n ε α u y := by
        obtain ⟨hlo, _⟩ := hF_bounds hε.1 hε.2 hα.1 hα.2 hu_cb y
        have hden_le2 : 1 + ‖y‖ ^ (2 * m + n : ℕ) ≤ 2 := by
          linarith [pow_le_one₀ (norm_nonneg y) hy1.le (n := 2 * m + n)]
        exact (div_le_div_of_nonneg_left hc₁.le (by positivity) hden_le2).trans hlo
      have hlam1_nn : 0 ≤ lam - 1 := by linarith
      have hy_sub_nn : 0 ≤ lam - y ⟨0, hn1⟩ := by linarith
      have hP_nn := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
      have hprod_nn : 0 ≤ (lam - y ⟨0, hn1⟩) * movingPlaneKernel m n hn1 γ lam x y :=
        mul_nonneg hy_sub_nn hP_nn
      calc (lam - 1) * c_P * (c₁ / 2)
          ≤ (lam - y ⟨0, hn1⟩) * movingPlaneKernel m n hn1 γ lam x y * (c₁ / 2) := by gcongr
        _ ≤ (lam - y ⟨0, hn1⟩) * movingPlaneKernel m n hn1 γ lam x y *
              gjmsNonlinearRHS m n ε α u y := by gcongr
    rw [setIntegral_const, smul_eq_mul, show volB1 * ((lam - 1) * c_P * (c₁ / 2)) =
      c_I1 * (lam - 1) by dsimp only [c_I1, volB1]; ring] at hB1_ge
    exact hB1_ge.trans hmono1
  have hhalf_ge : -(C₁ * M_I2) ≤ ∫ y in halfSpace n hn1 lam, h_intgd y := by
    let g_neg : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
        (gjmsNonlinearRHS m n ε α u y / C₁)
    have hg_neg_int : IntegrableOn g_neg (halfSpace n hn1 lam) volume :=
      IntegrableOn.congr_fun (hh_int.integrableOn.div_const C₁).neg
        (fun y _ ↦ by dsimp only [g_neg, h_intgd, Pi.neg_apply]; ring) hs_meas
    have hg_neg_nn : ∀ y ∈ halfSpace n hn1 lam, 0 ≤ g_neg y := fun y hy ↦ by
      have h1 : 0 ≤ y ⟨0, hn1⟩ - lam := sub_nonneg.mpr (mem_halfSpace_iff.mp hy).le
      have h2 := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
      have h3 : 0 ≤ gjmsNonlinearRHS m n ε α u y := (gjmsNonlinearRHS_pos hε.1 (hu_pos y)).le
      exact mul_nonneg (mul_nonneg h1 h2) (div_nonneg h3 hC₁.le)
    have hg_neg_le : ∀ y ∈ halfSpace n hn1 lam,
        g_neg y ≤ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y /
          (1 + ‖y‖ ^ (2 * m + n : ℕ)) := fun y hy ↦ by
      obtain ⟨_, hhi⟩ := hF_bounds hε.1 hε.2 hα.1 hα.2 hu_cb y
      have hF_div : gjmsNonlinearRHS m n ε α u y / C₁ ≤ 1 / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
        rw [div_le_iff₀ hC₁]
        calc gjmsNonlinearRHS m n ε α u y ≤ C₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := hhi
          _ = 1 / (1 + ‖y‖ ^ (2 * m + n : ℕ)) * C₁ := by ring
      have h1 : 0 ≤ y ⟨0, hn1⟩ - lam := sub_nonneg.mpr (mem_halfSpace_iff.mp hy).le
      have h2 := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
      calc (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
            (gjmsNonlinearRHS m n ε α u y / C₁)
          ≤ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
              (1 / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by gcongr
        _ = (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y /
              (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by ring
    have hI2 := hI2_bound hlam2 hx hg_neg_int hg_neg_nn hg_neg_le
    have hrel : ∫ y in halfSpace n hn1 lam, h_intgd y =
        -C₁ * ∫ y in halfSpace n hn1 lam, g_neg y := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun hs_meas fun y _ ↦ ?_
      dsimp only [h_intgd, g_neg]; field_simp; ring
    rw [hrel]; nlinarith
  have hrhs_pos : 0 < (∫ y in halfSpace n hn1 lam, h_intgd y) +
      (∫ y in (halfSpace n hn1 lam)ᶜ, h_intgd y) := by
    have hlam_big : (C₁ * M_I2 + 1) / c_I1 + 1 ≤ lam :=
      (le_max_right 2 ((C₁ * M_I2 + 1) / c_I1 + 1)).trans hlam
    have hmul_big : C₁ * M_I2 + 1 ≤ c_I1 * (lam - 1) := by
      have hdiv : (C₁ * M_I2 + 1) / c_I1 ≤ lam - 1 := by linarith
      rw [div_le_iff₀ hc_I1] at hdiv; linarith
    linarith
  have hrhs_pos' : 0 < ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
      (movingPlaneDiff n hn1 u lam x / (x ⟨0, hn1⟩ - lam)) := hident.symm ▸ hrhs_pos
  have hquot_pos : 0 < movingPlaneDiff n hn1 u lam x / (x ⟨0, hn1⟩ - lam) :=
    pos_of_mul_pos_right hrhs_pos' (Real.rpow_pos_of_pos hx0 _).le
  have hw_pos : 0 < movingPlaneDiff n hn1 u lam x :=
    (div_pos_iff_of_pos_right (sub_pos.mpr hx)).mp hquot_pos
  exact ⟨hw_pos, hw_pos.le⟩

/-! ### Section 4: Small-`ε_*` Nonlinearity Monotonicity Across Hyperplanes -/

/-- Small-`ε_*` comparison for `gjmsNonlinearRHS` across any hyperplane `λ > 0`:
there exists `ε_star ∈ (0, εStar)` such that for every `ε ∈ [0, ε_star)`,
`α ∈ [α₀, (n + 2m) / (2m - n)]`, `lam > 0`, and conformally bounded positive `u`,
nonnegativity (resp. strict positivity) of `movingPlaneDiff` on `halfSpace` implies
`gjmsNonlinearRHS m n ε α u x ≤ gjmsNonlinearRHS m n ε α u (reflectPlane n hn lam x)`
(resp. `<`). -/
theorem exists_epsStar_gjmsNonlinearRHS_le {m n : ℕ} (hn : 3 ≤ n) (hnm : n < 2 * m)
    {εStar C α₀ : ℝ} (hεStar0 : 0 < εStar) (_hεStar1 : εStar < 1) (hC : 1 ≤ C)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ ε_star ∈ Set.Ioo 0 εStar,
      ∀ ε ∈ Set.Ico 0 ε_star,
        ∀ α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
          ∀ lam : ℝ, 0 < lam →
            ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
              IsConformalBounded m n C u → (∀ x, 0 < u x) →
                (∀ x ∈ halfSpace n (by omega) lam,
                  0 ≤ movingPlaneDiff n (by omega) u lam x →
                    gjmsNonlinearRHS m n ε α u x ≤
                      gjmsNonlinearRHS m n ε α u (reflectPlane n (by omega) lam x)) ∧
                (∀ x ∈ halfSpace n (by omega) lam,
                  0 < movingPlaneDiff n (by omega) u lam x →
                    gjmsNonlinearRHS m n ε α u x <
                      gjmsNonlinearRHS m n ε α u (reflectPlane n (by omega) lam x)) := by
  have hn1 : 1 ≤ n := by omega
  have hC0 : 0 < C := by linarith
  let αMax : ℝ := ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)
  let ε_star : ℝ := min (εStar / 2) ((α₀ / 2) * C ^ (-(αMax + 1)))
  have hε_star_pos : 0 < ε_star := lt_min (by positivity) (by positivity)
  have hε_star_lt : ε_star < εStar := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨ε_star, ⟨hε_star_pos, hε_star_lt⟩, fun ε hε α hα lam hlam u hu_cb hu_pos ↦ ?_⟩
  have _ := hα₀_le
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hstrict : ∀ x ∈ halfSpace n hn1 lam,
      0 < movingPlaneDiff n hn1 u lam x →
        gjmsNonlinearRHS m n ε α u x <
          gjmsNonlinearRHS m n ε α u (reflectPlane n hn1 lam x) := fun x hx hw ↦ by
    set x_lam : EuclideanSpace ℝ (Fin n) := reflectPlane n hn1 lam x
    set a : ℝ := u x_lam; set b : ℝ := u x
    have ha0 : 0 < a := hu_pos x_lam
    have hab : a < b := sub_pos.mp hw
    have hb0 : 0 < b := lt_trans ha0 hab
    have hnorm_lt : ‖x_lam‖ < ‖x‖ := norm_reflectPlane_lt_of_mem_halfSpace hlam hx
    set fx : ℝ := stereoConformalFactor x; set fxl : ℝ := stereoConformalFactor x_lam
    have hfx_pos : 0 < fx := stereoConformalFactor_pos x
    have hfxl_pos : 0 < fxl := stereoConformalFactor_pos x_lam
    have hfx_lt_fxl : fx < fxl := by
      dsimp only [fx, fxl]; rw [stereoConformalFactor_def, stereoConformalFactor_def]
      have hsq : ‖x_lam‖ ^ 2 < ‖x‖ ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have hc_nonpos : cAlpha m n α ≤ 0 := cAlpha_nonpos hnm hα.2
    have hf_cAlpha_le : fx ^ (-cAlpha m n α) ≤ fxl ^ (-cAlpha m n α) :=
      Real.rpow_le_rpow hfx_pos.le hfx_lt_fxl.le (by linarith)
    have hf_2m_lt : fx ^ (2 * m) < fxl ^ (2 * m) :=
      pow_lt_pow_left₀ hfx_lt_fxl hfx_pos.le (by omega)
    have hlin_le : ε * fx ^ (2 * m) * b - ε * fxl ^ (2 * m) * a ≤ ε * fx ^ (2 * m) * (b - a) := by
      have : ε * fx ^ (2 * m) * a ≤ ε * fxl ^ (2 * m) * a := by have := hε.1; gcongr
      linarith
    have hmvt : α * b ^ (-α - 1) * (b - a) < a ^ (-α) - b ^ (-α) := by
      let φ : ℝ → ℝ := fun t ↦ -t ^ (-α)
      have hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (α * t ^ (-α - 1)) t := fun t ht ↦ by
        have hd := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (lt_trans ha0 ht.1).ne')).neg
        convert hd using 1; ring
      have hcont : ContinuousOn φ (Icc a b) :=
        ContinuousOn.neg (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc a b) ↦
          Or.inl (lt_of_lt_of_le ha0 ht.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ α * t ^ (-α - 1)) hab hcont
        hderiv
      have hrpow_strict : b ^ (-α - 1) < ξ ^ (-α - 1) :=
        Real.rpow_lt_rpow_of_neg (lt_trans ha0 hξ.1) hξ.2 (by linarith)
      have hba : 0 < b - a := sub_pos.mpr hab
      have hφ_sub : φ b - φ a = a ^ (-α) - b ^ (-α) := by dsimp only [φ]; ring
      rw [hφ_sub, eq_div_iff hba.ne'] at hslope
      have hmul_lt : α * b ^ (-α - 1) * (b - a) < α * ξ ^ (-α - 1) * (b - a) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrpow_strict hα_pos) hba
      linarith
    have hb_hi : b ≤ C * fx ^ (((n : ℝ) - 2 * m) / 2) := (hu_cb x).2
    have hb_rpow_ge : C ^ (-(α + 1)) * fx ^ (((2 * m : ℝ) - n) * ((1 + α) / 2)) ≤
        b ^ (-α - 1) := by
      have hle1 : (C * fx ^ (((n : ℝ) - 2 * m) / 2)) ^ (-(α + 1)) ≤ b ^ (-(α + 1)) :=
        Real.rpow_le_rpow_of_nonpos hb0 hb_hi (by linarith)
      have heq1 : (C * fx ^ (((n : ℝ) - 2 * m) / 2)) ^ (-(α + 1)) =
          C ^ (-(α + 1)) * fx ^ (((2 * m : ℝ) - n) * ((1 + α) / 2)) := by
        rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul hfx_pos.le]; congr 1; ring_nf
      rw [heq1] at hle1; simpa [show -(α + 1) = -α - 1 by ring] using hle1
    have hC_ge : C ^ (-(αMax + 1)) ≤ C ^ (-(α + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hC (by have := hα.2; linarith)
    have hfx_prod : fx ^ (-cAlpha m n α) * fx ^ (((2 * m : ℝ) - n) * ((1 + α) / 2)) =
        fx ^ (2 * m) := by
      rw [← Real.rpow_add hfx_pos, ← Real.rpow_natCast fx (2 * m)]
      congr 1; have h2m_c := two_mul_add_cAlpha m n α; push_cast at h2m_c ⊢; linarith
    have hε_lt : ε < α * C ^ (-(α + 1)) := by
      have hε_lt1 : ε < (α₀ / 2) * C ^ (-(αMax + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hα_ge : α₀ / 2 < α := by linarith [hα.1]
      calc ε < (α₀ / 2) * C ^ (-(αMax + 1)) := hε_lt1
        _ ≤ (α₀ / 2) * C ^ (-(α + 1)) := by gcongr
        _ < α * C ^ (-(α + 1)) := by gcongr
    have hdiff_neg : fx ^ (-cAlpha m n α) * b ^ (-α) - fxl ^ (-cAlpha m n α) * a ^ (-α) <
        -(ε * fx ^ (2 * m) * (b - a)) := by
      have ha_rpow_pos : 0 < a ^ (-α) := Real.rpow_pos_of_pos ha0 _
      have h1 : fx ^ (-cAlpha m n α) * a ^ (-α) ≤ fxl ^ (-cAlpha m n α) * a ^ (-α) := by gcongr
      have h2 : fx ^ (-cAlpha m n α) * (α * b ^ (-α - 1) * (b - a)) <
          fx ^ (-cAlpha m n α) * (a ^ (-α) - b ^ (-α)) :=
        mul_lt_mul_of_pos_left hmvt (Real.rpow_pos_of_pos hfx_pos _)
      have h3 : ε * fx ^ (2 * m) * (b - a) <
          fx ^ (-cAlpha m n α) * (α * b ^ (-α - 1) * (b - a)) := by
        have hba : 0 < b - a := sub_pos.mpr hab
        calc ε * fx ^ (2 * m) * (b - a)
            < (α * C ^ (-(α + 1))) * fx ^ (2 * m) * (b - a) := by gcongr
          _ = α * (C ^ (-(α + 1)) * fx ^ (((2 * m : ℝ) - n) * ((1 + α) / 2))) *
                fx ^ (-cAlpha m n α) * (b - a) := by rw [← hfx_prod]; ring
          _ ≤ α * b ^ (-α - 1) * fx ^ (-cAlpha m n α) * (b - a) := by gcongr
          _ = fx ^ (-cAlpha m n α) * (α * b ^ (-α - 1) * (b - a)) := by ring
      linarith
    rw [gjmsNonlinearRHS_def, gjmsNonlinearRHS_def]
    dsimp only [fx, fxl, a, b, x_lam] at hlin_le hdiff_neg ⊢; linarith
  refine ⟨fun x hx hw ↦ ?_, hstrict⟩
  rcases lt_or_eq_of_le hw with hw_pos | hw_zero
  · exact (hstrict x hx hw_pos).le
  · have hu_eq_pt : u x = u (reflectPlane n hn1 lam x) := by
      rw [movingPlaneDiff_apply] at hw_zero; linarith
    have hnorm_lt : ‖reflectPlane n hn1 lam x‖ < ‖x‖ :=
      norm_reflectPlane_lt_of_mem_halfSpace hlam hx
    have hfx_lt_fxl : stereoConformalFactor x <
        stereoConformalFactor (reflectPlane n hn1 lam x) := by
      rw [stereoConformalFactor_def, stereoConformalFactor_def]
      have hsq : ‖reflectPlane n hn1 lam x‖ ^ 2 < ‖x‖ ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have hfx_pos : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
    have hc_nonpos : cAlpha m n α ≤ 0 := cAlpha_nonpos hnm hα.2
    have h1 : ε * stereoConformalFactor x ^ (2 * m) * u (reflectPlane n hn1 lam x) ≤
        ε * stereoConformalFactor (reflectPlane n hn1 lam x) ^ (2 * m) *
          u (reflectPlane n hn1 lam x) := by
      have := hε.1; have := (hu_pos (reflectPlane n hn1 lam x)).le
      have := pow_le_pow_left₀ hfx_pos.le hfx_lt_fxl.le (2 * m); gcongr
    have h2 : stereoConformalFactor x ^ (-cAlpha m n α) *
          u (reflectPlane n hn1 lam x) ^ (-α) ≤
        stereoConformalFactor (reflectPlane n hn1 lam x) ^ (-cAlpha m n α) *
          u (reflectPlane n hn1 lam x) ^ (-α) := by
      have := Real.rpow_le_rpow hfx_pos.le hfx_lt_fxl.le (by linarith : 0 ≤ -cAlpha m n α)
      have := (Real.rpow_pos_of_pos (hu_pos (reflectPlane n hn1 lam x)) (-α)).le; gcongr
    rw [gjmsNonlinearRHS_def, gjmsNonlinearRHS_def, hu_eq_pt]; linarith

end Papers.arxiv_2307_05401

end
