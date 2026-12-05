module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2301_04241.Geometry

import Mathlib.LinearAlgebra.StdBasis

/-!
# Curve Closure via Gram--Schmidt and Rigid Repositioning

This module formalizes §3.4 (closing a filtered closed curve by two-step trapezoidal
Gram--Schmidt) and §3.5 (centroid-and-rotation repositioning, Euclidean rigid-motion and
similarity equivariance, and an affine-shear counterexample) of
*A Continuation Method for Fitting a Bandlimited Curve to Points in the Plane*
(`arXiv:2301.04241v1`) in Lean with standard Lean axioms.

## Main declarations

* `trapInner`, `closeStep1`, `closeLambda`, `closeCurveSpeed`, `IsDiscreteClosedSpeed`:
  two-step trapezoidal Gram--Schmidt orthogonalization on `Fin N → ℝ`, equivalence of the
  non-degeneracy guard (`∃ i j, cos(θ_i) sin(θ_j) ≠ cos(θ_j) sin(θ_i)`) with linear independence
  and denominator positivity, exact discrete closure (`trapInner_closeCurveSpeed_cos`,
  `trapInner_closeCurveSpeed_sin`, `isDiscreteClosedSpeed_closeCurveSpeed`), idempotence, and
  unique $L^2$ optimality (`isLeast_closeCurveSpeed_l2`, `sum_sq_closeCurveSpeed_eq_iff`).
* `contL2Inner`, `closeContStep1`, `closeContLambda`, `closeContinuousSpeed`: continuous
  $L^2[0, L]$ counterpart producing exact curve closure
  (`reconstructCurve_closeContinuousSpeed_closed`), $C^\infty$ smoothness, and global
  $L$-periodicity (`periodic_reconstructCurve_closeContinuousSpeed`).
* `pointCentroid`, `polarRadius`, `polarAngle`, `rotateVec`, `repositionPoint`,
  `repositionObjective`: polar-coordinate rigid repositioning objective, exact bias--variance
  decoupling (`repositionObjective_decouple`), closed-form global optimal shift
  `repositionOptShift` and optimal rotation `repositionOptAngle` (`repositionObjective_global_min`).
* `rigidMotion`, `similarityMap`, `horizShear`: Euclidean similarity/rigid-motion equivariance of
  tangent angles, speeds, curve reconstruction, and repositioning, together with the concrete
  horizontal-shear counterexample on `unitCircle` (`horizShear_unitCircle_speed_not_const`,
  `horizShear_unitCircle_angle_not_const_shift`, `horizShear_square_reposition_residual_pos`).

## Source correspondence

* `test131.tex` (`arXiv:2301.04241v1`), §3.4 (`eq:close1`,
  `eq:close2`, lines 1244–1290): `trapInner`, `closeStep1`, `closeLambda`, `closeCurveSpeed`,
  `trapInner_closeLambda_cos`, `isDiscreteClosedSpeed_closeCurveSpeed`,
  `isLeast_closeCurveSpeed_l2`, `closeContinuousSpeed`, and
  `reconstructCurve_closeContinuousSpeed_closed`.
* `test131.tex` (`arXiv:2301.04241v1`), §3.5 (`eq:repos2`,
  lines 1292–1335) and §1 (line 419): `pointCentroid`, `polarRadius`, `polarAngle`,
  `repositionPoint`, `repositionObjective_eq_polarSum`, `repositionObjective_decouple`,
  `repositionObjective_global_min`, `repositionPoint_opt_rigidMotion_target`, and `horizShear_*`
  (with Remark `rem:repos1` formalized in `Papers/arxiv_2301_04241/GaussianSchedule.lean`). Here
  `repositionOptShift = C̄ - p̄` and `repositionOptAngle = atan2(B, A)` provide the exact
  closed-form global minimizer of the §3.5 objective `eq:repos2`.

## Formalization Notes

* `test131.tex` (`arXiv:2301.04241v1`), §1 (line 419) and §3.5
  (line 1334), describe the repositioned curve construction as "affine invariant". Under a
  nonsingular horizontal shear `S(x, y) = (x + y, y)`, neither constant speed, tangential angle
  modulo `2π`, nor the rigid repositioning residual is preserved
  (`horizShear_unitCircle_speed_not_const`, `horizShear_unitCircle_angle_not_const_shift`,
  `horizShear_square_reposition_residual_pos`); the construction is Euclidean rigid-motion and
  similarity equivariant rather than general affine invariant.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Real Topology

namespace Papers.arxiv_2301_04241

/-! ### Part 1: Discrete Trapezoidal Inner Product and Two-Step Gram--Schmidt (§3.4) -/

/-- Discrete trapezoidal inner product `(1 / N) ∑_{j=0}^{N-1} u_j v_j` on `Fin N → ℝ`. -/
def trapInner {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, u j * v j

theorem trapInner_def {N : ℕ} (u v : Fin N → ℝ) :
    trapInner u v = (1 / (N : ℝ)) * ∑ j : Fin N, u j * v j := by rfl

@[simp, grind =]
theorem trapInner_zero_left {N : ℕ} (v : Fin N → ℝ) : trapInner 0 v = 0 := by
  simp [trapInner_def]

@[simp, grind =]
theorem trapInner_zero_right {N : ℕ} (u : Fin N → ℝ) : trapInner u 0 = 0 := by
  simp [trapInner_def]

theorem trapInner_comm {N : ℕ} (u v : Fin N → ℝ) : trapInner u v = trapInner v u := by
  simp only [trapInner_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

theorem trapInner_add_left {N : ℕ} (u₁ u₂ v : Fin N → ℝ) :
    trapInner (u₁ + u₂) v = trapInner u₁ v + trapInner u₂ v := by
  simp only [trapInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem trapInner_add_right {N : ℕ} (u v₁ v₂ : Fin N → ℝ) :
    trapInner u (v₁ + v₂) = trapInner u v₁ + trapInner u v₂ := by
  rw [trapInner_comm, trapInner_add_left, trapInner_comm v₁ u, trapInner_comm v₂ u]

theorem trapInner_sub_left {N : ℕ} (u₁ u₂ v : Fin N → ℝ) :
    trapInner (u₁ - u₂) v = trapInner u₁ v - trapInner u₂ v := by
  simp only [trapInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem trapInner_sub_right {N : ℕ} (u v₁ v₂ : Fin N → ℝ) :
    trapInner u (v₁ - v₂) = trapInner u v₁ - trapInner u v₂ := by
  rw [trapInner_comm, trapInner_sub_left, trapInner_comm v₁ u, trapInner_comm v₂ u]

theorem trapInner_smul_left {N : ℕ} (c : ℝ) (u v : Fin N → ℝ) :
    trapInner (c • u) v = c * trapInner u v := by
  simp only [trapInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem trapInner_smul_right {N : ℕ} (c : ℝ) (u v : Fin N → ℝ) :
    trapInner u (c • v) = c * trapInner u v := by
  rw [trapInner_comm, trapInner_smul_left, trapInner_comm]

theorem trapInner_self_nonneg {N : ℕ} (u : Fin N → ℝ) : 0 ≤ trapInner u u :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u j))

theorem trapInner_eq_zero_iff_sum_eq_zero {N : ℕ} (hN : 0 < N) (u v : Fin N → ℝ) :
    trapInner u v = 0 ↔ ∑ j : Fin N, u j * v j = 0 := by
  rw [trapInner_def, mul_eq_zero]
  have hinv : (1 / (N : ℝ)) ≠ 0 := by positivity
  exact ⟨fun h ↦ h.resolve_left hinv, fun h ↦ Or.inr h⟩

theorem quadrature_mul_eq_mul_trapInner {N : ℕ} (hN : 0 < N) (L : ℝ) (u v : Fin N → ℝ) :
    (L / (N : ℝ)) * ∑ j : Fin N, u j * v j = L * trapInner u v := by
  rw [trapInner_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

theorem trapInner_self_pos_iff {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    0 < trapInner u u ↔ 0 < ∑ j : Fin N, u j ^ 2 := by
  rw [trapInner_def]
  simp_rw [← sq]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem sum_sq_pos_iff_ne_zero {N : ℕ} (u : Fin N → ℝ) :
    0 < ∑ j : Fin N, u j ^ 2 ↔ u ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun h ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (u j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

theorem sum_sq_eq_zero_iff {N : ℕ} (u : Fin N → ℝ) :
    ∑ j : Fin N, u j ^ 2 = 0 ↔ u = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u j)]
  simp [funext_iff]

/-- Step 1 of discrete two-step Gram--Schmidt orthogonalizing `sPrime` against `cos ∘ θ`. -/
def closeStep1 {N : ℕ} (θ sPrime : Fin N → ℝ) (j : Fin N) : ℝ :=
  sPrime j - Real.cos (θ j) *
    (trapInner sPrime (fun k ↦ Real.cos (θ k)) /
      trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k)))

theorem closeStep1_def {N : ℕ} (θ sPrime : Fin N → ℝ) :
    closeStep1 θ sPrime = fun j ↦
      sPrime j - Real.cos (θ j) *
        (trapInner sPrime (fun k ↦ Real.cos (θ k)) /
          trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))) := by rfl

theorem closeStep1_apply {N : ℕ} (θ sPrime : Fin N → ℝ) (j : Fin N) :
    closeStep1 θ sPrime j = sPrime j - Real.cos (θ j) *
      (trapInner sPrime (fun k ↦ Real.cos (θ k)) /
        trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))) := by rfl

/-- Intermediate Gram--Schmidt orthogonal vector `λ` projecting `sin ∘ θ` orthogonal to
`cos ∘ θ`. -/
def closeLambda {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.sin (θ j) - Real.cos (θ j) *
    (trapInner (fun k ↦ Real.sin (θ k)) (fun k ↦ Real.cos (θ k)) /
      trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k)))

theorem closeLambda_def {N : ℕ} (θ : Fin N → ℝ) :
    closeLambda θ = fun j ↦
      Real.sin (θ j) - Real.cos (θ j) *
        (trapInner (fun k ↦ Real.sin (θ k)) (fun k ↦ Real.cos (θ k)) /
          trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))) := by rfl

theorem closeLambda_apply {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    closeLambda θ j = Real.sin (θ j) - Real.cos (θ j) *
      (trapInner (fun k ↦ Real.sin (θ k)) (fun k ↦ Real.cos (θ k)) /
        trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))) := by rfl

/-- Two-step trapezoidal Gram--Schmidt projection of discrete speeds `sPrime` onto the orthogonal
complement of `{cos ∘ θ, sin ∘ θ}` (`§3.4`, lines 1269–1286). -/
def closeCurveSpeed {N : ℕ} (θ sPrime : Fin N → ℝ) (j : Fin N) : ℝ :=
  closeStep1 θ sPrime j - closeLambda θ j *
    (trapInner (closeStep1 θ sPrime) (closeLambda θ) /
      trapInner (closeLambda θ) (closeLambda θ))

theorem closeCurveSpeed_def {N : ℕ} (θ sPrime : Fin N → ℝ) :
    closeCurveSpeed θ sPrime = fun j ↦
      closeStep1 θ sPrime j - closeLambda θ j *
        (trapInner (closeStep1 θ sPrime) (closeLambda θ) /
          trapInner (closeLambda θ) (closeLambda θ)) := by rfl

theorem closeCurveSpeed_apply {N : ℕ} (θ sPrime : Fin N → ℝ) (j : Fin N) :
    closeCurveSpeed θ sPrime j = closeStep1 θ sPrime j - closeLambda θ j *
      (trapInner (closeStep1 θ sPrime) (closeLambda θ) /
        trapInner (closeLambda θ) (closeLambda θ)) := by rfl

/-- Discrete trapezoidal closure predicate for speed samples `v` and angles `θ`. -/
def IsDiscreteClosedSpeed {N : ℕ} (θ v : Fin N → ℝ) : Prop :=
  (∑ j : Fin N, v j * Real.cos (θ j) = 0) ∧ (∑ j : Fin N, v j * Real.sin (θ j) = 0)

theorem isDiscreteClosedSpeed_def {N : ℕ} (θ v : Fin N → ℝ) :
    IsDiscreteClosedSpeed θ v ↔
      (∑ j : Fin N, v j * Real.cos (θ j) = 0) ∧ (∑ j : Fin N, v j * Real.sin (θ j) = 0) := by
  rfl

theorem isDiscreteClosedSpeed_iff_trapInner {N : ℕ} (hN : 0 < N) (θ v : Fin N → ℝ) :
    IsDiscreteClosedSpeed θ v ↔
      trapInner v (fun j ↦ Real.cos (θ j)) = 0 ∧
        trapInner v (fun j ↦ Real.sin (θ j)) = 0 := by
  rw [isDiscreteClosedSpeed_def, trapInner_eq_zero_iff_sum_eq_zero hN,
    trapInner_eq_zero_iff_sum_eq_zero hN]

theorem isDiscreteClosedSpeed_sub {N : ℕ} {θ u v : Fin N → ℝ}
    (hu : IsDiscreteClosedSpeed θ u) (hv : IsDiscreteClosedSpeed θ v) :
    IsDiscreteClosedSpeed θ (u - v) :=
  ⟨by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hu.1, hv.1, sub_zero],
   by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hu.2, hv.2, sub_zero]⟩

private lemma trapInner_sub_proj_eq_zero {N : ℕ} (u w : Fin N → ℝ) :
    trapInner (fun j ↦ u j - w j * (trapInner u w / trapInner w w)) w = 0 := by
  have heq : (fun j ↦ u j - w j * (trapInner u w / trapInner w w)) =
      u - (trapInner u w / trapInner w w) • w := by ext j; simp [mul_comm]
  rw [heq, trapInner_sub_left, trapInner_smul_left]
  by_cases hww : trapInner w w = 0
  · rw [hww, div_zero, zero_mul, sub_zero]
    have hw0 : w = 0 := funext fun j ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact Fin.elim0 j
      · have hs : ∑ k : Fin N, w k ^ 2 = 0 := by
          simpa [sq] using (trapInner_eq_zero_iff_sum_eq_zero hN w w).mp hww
        exact congrFun ((sum_sq_eq_zero_iff w).mp hs) j
    rw [hw0, trapInner_zero_right]
  · rw [div_mul_cancel₀ _ hww, sub_self]

theorem trapInner_closeStep1_cos {N : ℕ} (θ sPrime : Fin N → ℝ) :
    trapInner (closeStep1 θ sPrime) (fun j ↦ Real.cos (θ j)) = 0 := by
  simpa only [closeStep1_def] using
    trapInner_sub_proj_eq_zero sPrime (fun j ↦ Real.cos (θ j))

theorem trapInner_closeLambda_cos {N : ℕ} (θ : Fin N → ℝ) :
    trapInner (closeLambda θ) (fun j ↦ Real.cos (θ j)) = 0 := by
  simpa only [closeLambda_def] using
    trapInner_sub_proj_eq_zero (fun j ↦ Real.sin (θ j)) (fun j ↦ Real.cos (θ j))

theorem trapInner_closeCurveSpeed_cos {N : ℕ} (θ sPrime : Fin N → ℝ) :
    trapInner (closeCurveSpeed θ sPrime) (fun j ↦ Real.cos (θ j)) = 0 := by
  have heq : closeCurveSpeed θ sPrime = closeStep1 θ sPrime -
      (trapInner (closeStep1 θ sPrime) (closeLambda θ) /
        trapInner (closeLambda θ) (closeLambda θ)) • closeLambda θ := by
    ext j; rw [closeCurveSpeed_apply]; simp [mul_comm]
  rw [heq, trapInner_sub_left, trapInner_smul_left, trapInner_closeStep1_cos,
    trapInner_closeLambda_cos, mul_zero, sub_zero]

theorem trapInner_closeCurveSpeed_closeLambda {N : ℕ} (θ sPrime : Fin N → ℝ) :
    trapInner (closeCurveSpeed θ sPrime) (closeLambda θ) = 0 := by
  simpa only [closeCurveSpeed_def] using
    trapInner_sub_proj_eq_zero (closeStep1 θ sPrime) (closeLambda θ)

/-- Linear independence of `(cos ∘ θ, sin ∘ θ)` on `Fin N` is equivalent to the existence of two
nodes `i, j` where `(cos (θ i), sin (θ i))` and `(cos (θ j), sin (θ j))` are non-collinear. -/
theorem trigSample_linIndep_iff_exists_det_ne_zero {N : ℕ} (θ : Fin N → ℝ) :
    (∀ α β : ℝ, (∀ j : Fin N, α * Real.cos (θ j) + β * Real.sin (θ j) = 0) →
        α = 0 ∧ β = 0) ↔
      ∃ i j : Fin N, Real.cos (θ i) * Real.sin (θ j) ≠ Real.cos (θ j) * Real.sin (θ i) := by
  constructor
  · intro hli
    by_contra! hdet
    by_cases hc0 : ∀ i : Fin N, Real.cos (θ i) = 0
    · exact one_ne_zero (hli 1 0 fun j ↦ by simp [hc0 j]).1
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hc0
      have h := hli (Real.sin (θ i₀)) (-Real.cos (θ i₀)) fun j ↦ by
        have hij := hdet i₀ j; linarith
      exact hi₀ (by linarith [h.2])
  · rintro ⟨i, j, hdet⟩ α β hlin
    have hi := hlin i
    have hj := hlin j
    have hα : α * (Real.cos (θ i) * Real.sin (θ j) - Real.cos (θ j) * Real.sin (θ i)) = 0 := by
      linear_combination Real.sin (θ j) * hi - Real.sin (θ i) * hj
    have hβ : β * (Real.cos (θ i) * Real.sin (θ j) - Real.cos (θ j) * Real.sin (θ i)) = 0 := by
      linear_combination Real.cos (θ i) * hj - Real.cos (θ j) * hi
    have hne : Real.cos (θ i) * Real.sin (θ j) - Real.cos (θ j) * Real.sin (θ i) ≠ 0 :=
      sub_ne_zero.mpr hdet
    exact ⟨(mul_eq_zero.mp hα).resolve_right hne, (mul_eq_zero.mp hβ).resolve_right hne⟩

/-- Linear independence of `(cos ∘ θ, sin ∘ θ)` is equivalent to positivity of both
Gram--Schmidt denominators `∑ (cos (θ j))^2 > 0` and `∑ (closeLambda θ j)^2 > 0`. -/
theorem trigSample_linIndep_iff_sum_pos {N : ℕ} (θ : Fin N → ℝ) :
    (∀ α β : ℝ, (∀ j : Fin N, α * Real.cos (θ j) + β * Real.sin (θ j) = 0) →
        α = 0 ∧ β = 0) ↔
      0 < ∑ j : Fin N, Real.cos (θ j) ^ 2 ∧ 0 < ∑ j : Fin N, closeLambda θ j ^ 2 := by
  let c : Fin N → ℝ := fun j ↦ Real.cos (θ j)
  let s : Fin N → ℝ := fun j ↦ Real.sin (θ j)
  constructor
  · intro hli
    refine ⟨?_, ?_⟩
    · rw [sum_sq_pos_iff_ne_zero]
      intro hc0
      exact one_ne_zero (hli 1 0 fun j ↦ by simp [show Real.cos (θ j) = 0 from congrFun hc0 j]).1
    · rw [sum_sq_pos_iff_ne_zero]
      intro hl0
      let γ : ℝ := trapInner s c / trapInner c c
      have h := hli (-γ) 1 fun j ↦ by
        have hlj := congrFun hl0 j
        rw [closeLambda_apply] at hlj
        dsimp [c, s, γ] at hlj ⊢; linarith
      exact one_ne_zero h.2
  · rintro ⟨hc_pos, hl_pos⟩ α β hlin
    have hN : 0 < N := by
      by_contra hN0; have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0; subst h0; simp at hc_pos
    have hcc : trapInner c c ≠ 0 := ((trapInner_self_pos_iff hN c).mpr hc_pos).ne'
    have hll : trapInner (closeLambda θ) (closeLambda θ) ≠ 0 :=
      ((trapInner_self_pos_iff hN (closeLambda θ)).mpr hl_pos).ne'
    let γ : ℝ := trapInner s c / trapInner c c
    have hs_eq : s = closeLambda θ + γ • c := by
      ext j; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, closeLambda_apply]
      dsimp [c, s, γ]; ring
    have hcomb : α • c + β • s = 0 := funext fun j ↦ hlin j
    have hinner_lam : trapInner (α • c + β • s) (closeLambda θ) = 0 := by
      rw [hcomb, trapInner_zero_left]
    rw [trapInner_add_left, trapInner_smul_left, trapInner_smul_left,
      trapInner_comm c (closeLambda θ), trapInner_closeLambda_cos, mul_zero, zero_add,
      hs_eq, trapInner_add_left, trapInner_smul_left, trapInner_comm c (closeLambda θ),
      trapInner_closeLambda_cos, mul_zero, add_zero] at hinner_lam
    have hβ : β = 0 := (mul_eq_zero.mp hinner_lam).resolve_right hll
    subst hβ
    rw [zero_smul, add_zero] at hcomb
    have hinner_c : trapInner (α • c) c = 0 := by rw [hcomb, trapInner_zero_left]
    rw [trapInner_smul_left] at hinner_c
    exact ⟨(mul_eq_zero.mp hinner_c).resolve_right hcc, rfl⟩

theorem trigSample_sum_pos_iff_exists_det_ne_zero {N : ℕ} (θ : Fin N → ℝ) :
    (0 < ∑ j : Fin N, Real.cos (θ j) ^ 2 ∧ 0 < ∑ j : Fin N, closeLambda θ j ^ 2) ↔
      ∃ i j : Fin N, Real.cos (θ i) * Real.sin (θ j) ≠ Real.cos (θ j) * Real.sin (θ i) :=
  (trigSample_linIndep_iff_sum_pos θ).symm.trans (trigSample_linIndep_iff_exists_det_ne_zero θ)

theorem linearIndependent_cos_sin_iff {N : ℕ} (θ : Fin N → ℝ) :
    LinearIndependent ℝ ![(fun j ↦ Real.cos (θ j)), (fun j ↦ Real.sin (θ j))] ↔
      ∃ i j : Fin N, Real.cos (θ i) * Real.sin (θ j) ≠ Real.cos (θ j) * Real.sin (θ i) := by
  rw [← trigSample_linIndep_iff_exists_det_ne_zero, Fintype.linearIndependent_iff]
  refine ⟨fun h α β hlin ↦ ?_, fun h g hg i ↦ ?_⟩
  · have hres := h ![α, β] (funext fun j ↦ by simp [Fin.sum_univ_two, hlin j])
    exact ⟨hres 0, hres 1⟩
  · have hres := h (g 0) (g 1) fun j ↦ by simpa [Fin.sum_univ_two] using congrFun hg j
    fin_cases i <;> [exact hres.1; exact hres.2]

theorem trapInner_cos_pos_of_sum_pos {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (hc : 0 < ∑ j : Fin N, Real.cos (θ j) ^ 2) :
    0 < trapInner (fun j ↦ Real.cos (θ j)) (fun j ↦ Real.cos (θ j)) :=
  (trapInner_self_pos_iff hN _).mpr hc

theorem trapInner_closeLambda_pos_of_sum_pos {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (hl : 0 < ∑ j : Fin N, closeLambda θ j ^ 2) :
    0 < trapInner (closeLambda θ) (closeLambda θ) :=
  (trapInner_self_pos_iff hN _).mpr hl

/-- `closeCurveSpeed θ sPrime` is orthogonal to `sin ∘ θ` under `trapInner`. -/
theorem trapInner_closeCurveSpeed_sin {N : ℕ} (θ sPrime : Fin N → ℝ) :
    trapInner (closeCurveSpeed θ sPrime) (fun j ↦ Real.sin (θ j)) = 0 := by
  let c : Fin N → ℝ := fun j ↦ Real.cos (θ j)
  let s : Fin N → ℝ := fun j ↦ Real.sin (θ j)
  let γ : ℝ := trapInner s c / trapInner c c
  have hs_eq : s = closeLambda θ + γ • c := by
    ext j; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, closeLambda_apply]
    dsimp [c, s, γ]; ring
  rw [show (fun j ↦ Real.sin (θ j)) = s from rfl, hs_eq, trapInner_add_right,
    trapInner_smul_right, trapInner_closeCurveSpeed_closeLambda,
    trapInner_closeCurveSpeed_cos, mul_zero, add_zero]

/-- Exact discrete closure (`eq:close1` and `eq:close2` in trapezoidal quadrature) for
`closeCurveSpeed θ sPrime`. -/
theorem isDiscreteClosedSpeed_closeCurveSpeed {N : ℕ} (θ sPrime : Fin N → ℝ) :
    IsDiscreteClosedSpeed θ (closeCurveSpeed θ sPrime) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [IsDiscreteClosedSpeed]
  · rw [isDiscreteClosedSpeed_iff_trapInner hN]
    exact ⟨trapInner_closeCurveSpeed_cos θ sPrime, trapInner_closeCurveSpeed_sin θ sPrime⟩

/-- The trapezoidal quadrature integrals `(L / N) ∑ s'_closed cos θ_j` and
`(L / N) ∑ s'_closed sin θ_j` vanish identically. -/
theorem quadrature_closeCurveSpeed_eq_zero {N : ℕ} (L : ℝ) (θ sPrime : Fin N → ℝ) :
    (L / (N : ℝ)) * ∑ j : Fin N, closeCurveSpeed θ sPrime j * Real.cos (θ j) = 0 ∧
      (L / (N : ℝ)) * ∑ j : Fin N, closeCurveSpeed θ sPrime j * Real.sin (θ j) = 0 := by
  have hcl := isDiscreteClosedSpeed_closeCurveSpeed θ sPrime
  simp [hcl.1, hcl.2]

/-- Idempotence on already-closed discrete speeds: if `sPrime` satisfies `IsDiscreteClosedSpeed`,
then `closeCurveSpeed θ sPrime = sPrime`. -/
theorem closeCurveSpeed_eq_self_of_isDiscreteClosedSpeed {N : ℕ} {θ sPrime : Fin N → ℝ}
    (hcl : IsDiscreteClosedSpeed θ sPrime) :
    closeCurveSpeed θ sPrime = sPrime := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext j; exact Fin.elim0 j
  · have ht := (isDiscreteClosedSpeed_iff_trapInner hN θ sPrime).mp hcl
    have hstep1 : closeStep1 θ sPrime = sPrime := by
      ext j; rw [closeStep1_apply, ht.1, zero_div, mul_zero, sub_zero]
    have hlam_eq : closeLambda θ = (fun j ↦ Real.sin (θ j)) -
        (trapInner (fun k ↦ Real.sin (θ k)) (fun k ↦ Real.cos (θ k)) /
          trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))) •
            (fun j ↦ Real.cos (θ j)) := by ext j; rw [closeLambda_apply]; simp [mul_comm]
    have hlam : trapInner sPrime (closeLambda θ) = 0 := by
      rw [hlam_eq, trapInner_sub_right, trapInner_smul_right, ht.2, ht.1, mul_zero, sub_zero]
    ext j; rw [closeCurveSpeed_apply, hstep1, hlam, zero_div, mul_zero, sub_zero]

theorem closeCurveSpeed_idempotent {N : ℕ} (θ sPrime : Fin N → ℝ) :
    closeCurveSpeed θ (closeCurveSpeed θ sPrime) = closeCurveSpeed θ sPrime :=
  closeCurveSpeed_eq_self_of_isDiscreteClosedSpeed
    (isDiscreteClosedSpeed_closeCurveSpeed θ sPrime)

private lemma closeCurveSpeed_sub_eq_linearComb {N : ℕ} (θ sPrime : Fin N → ℝ) :
    ∃ a b : ℝ, ∀ j : Fin N,
      closeCurveSpeed θ sPrime j - sPrime j = a * Real.cos (θ j) + b * Real.sin (θ j) := by
  let c₁ := trapInner sPrime (fun k ↦ Real.cos (θ k)) /
    trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))
  let c₂ := trapInner (fun k ↦ Real.sin (θ k)) (fun k ↦ Real.cos (θ k)) /
    trapInner (fun k ↦ Real.cos (θ k)) (fun k ↦ Real.cos (θ k))
  let c₃ := trapInner (closeStep1 θ sPrime) (closeLambda θ) /
    trapInner (closeLambda θ) (closeLambda θ)
  refine ⟨-(c₁ - c₃ * c₂), -c₃, fun j ↦ ?_⟩
  rw [closeCurveSpeed_apply, closeStep1_apply, closeLambda_apply]; dsimp [c₁, c₂, c₃]; ring

/-- Pythagorean identity for the $L^2$ projection `closeCurveSpeed θ sPrime`. -/
theorem sum_sq_sub_eq_pythagoras {N : ℕ} {θ : Fin N → ℝ}
    (sPrime v : Fin N → ℝ) (hv : IsDiscreteClosedSpeed θ v) :
    ∑ j : Fin N, (v j - sPrime j) ^ 2 =
      ∑ j : Fin N, (v j - closeCurveSpeed θ sPrime j) ^ 2 +
        ∑ j : Fin N, (closeCurveSpeed θ sPrime j - sPrime j) ^ 2 := by
  let u := closeCurveSpeed θ sPrime
  have hdiff := isDiscreteClosedSpeed_sub hv (isDiscreteClosedSpeed_closeCurveSpeed θ sPrime)
  obtain ⟨a, b, hab⟩ := closeCurveSpeed_sub_eq_linearComb θ sPrime
  have hv1 : ∑ j : Fin N, (v j - u j) * Real.cos (θ j) = 0 := hdiff.1
  have hv2 : ∑ j : Fin N, (v j - u j) * Real.sin (θ j) = 0 := hdiff.2
  have horth : ∑ j : Fin N, (v j - u j) * (u j - sPrime j) = 0 := by
    have hsum : ∑ j : Fin N, (v j - u j) * (u j - sPrime j) =
        a * ∑ j : Fin N, (v j - u j) * Real.cos (θ j) +
          b * ∑ j : Fin N, (v j - u j) * Real.sin (θ j) := by
      have hab' : ∀ j : Fin N, u j - sPrime j = a * Real.cos (θ j) + b * Real.sin (θ j) := hab
      simp_rw [hab', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsum, hv1, hv2, mul_zero, mul_zero, add_zero]
  have hsq : ∀ j : Fin N, (v j - sPrime j) ^ 2 =
      (v j - u j) ^ 2 + (u j - sPrime j) ^ 2 + 2 * ((v j - u j) * (u j - sPrime j)) := fun j ↦ by
    ring
  change _ = ∑ j : Fin N, (v j - u j) ^ 2 + ∑ j : Fin N, (u j - sPrime j) ^ 2
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

/-- $L^2$ projection optimality of `closeCurveSpeed θ sPrime` among all closed discrete speeds. -/
theorem sum_sq_closeCurveSpeed_le {N : ℕ} {θ : Fin N → ℝ}
    (sPrime v : Fin N → ℝ) (hv : IsDiscreteClosedSpeed θ v) :
    ∑ j : Fin N, (closeCurveSpeed θ sPrime j - sPrime j) ^ 2 ≤
      ∑ j : Fin N, (v j - sPrime j) ^ 2 := by
  rw [sum_sq_sub_eq_pythagoras sPrime v hv]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniqueness of the $L^2$-optimal closed discrete speed `closeCurveSpeed θ sPrime`. -/
theorem sum_sq_closeCurveSpeed_eq_iff {N : ℕ} {θ : Fin N → ℝ}
    (sPrime v : Fin N → ℝ) (hv : IsDiscreteClosedSpeed θ v) :
    ∑ j : Fin N, (v j - sPrime j) ^ 2 =
        ∑ j : Fin N, (closeCurveSpeed θ sPrime j - sPrime j) ^ 2 ↔
      v = closeCurveSpeed θ sPrime := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [sum_sq_sub_eq_pythagoras sPrime v hv, add_eq_right] at heq
  exact sub_eq_zero.mp ((sum_sq_eq_zero_iff (v - closeCurveSpeed θ sPrime)).mp heq)

/-- `IsLeast` formulation of the $L^2$ optimality of `closeCurveSpeed`. -/
theorem isLeast_closeCurveSpeed_l2 {N : ℕ} (θ sPrime : Fin N → ℝ) :
    IsLeast
      {d : ℝ | ∃ v : Fin N → ℝ, IsDiscreteClosedSpeed θ v ∧ d = ∑ j : Fin N, (v j - sPrime j) ^ 2}
      (∑ j : Fin N, (closeCurveSpeed θ sPrime j - sPrime j) ^ 2) :=
  ⟨⟨closeCurveSpeed θ sPrime, isDiscreteClosedSpeed_closeCurveSpeed θ sPrime, rfl⟩,
    fun _ ⟨v, hv, hd⟩ ↦ hd ▸ sum_sq_closeCurveSpeed_le sPrime v hv⟩

/-! ### Part 2: Continuous Hilbert-Space Closure on `[0, L]` (§3.4) -/

/-- Continuous $L^2[0, L]$ inner product `∫ t in 0..L, u t * v t`. -/
def contL2Inner (L : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, u t * v t

theorem contL2Inner_def (L : ℝ) (u v : ℝ → ℝ) :
    contL2Inner L u v = ∫ t in (0 : ℝ)..L, u t * v t := by rfl

theorem contL2Inner_comm (L : ℝ) (u v : ℝ → ℝ) :
    contL2Inner L u v = contL2Inner L v u :=
  intervalIntegral.integral_congr fun t _ ↦ mul_comm (u t) (v t)

/-- Step 1 of continuous $L^2[0, L]$ Gram--Schmidt orthogonalization of `sPrime` against
`cos ∘ θ`. -/
def closeContStep1 (L : ℝ) (θ sPrime : ℝ → ℝ) (t : ℝ) : ℝ :=
  sPrime t - Real.cos (θ t) *
    (contL2Inner L sPrime (fun τ ↦ Real.cos (θ τ)) /
      contL2Inner L (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.cos (θ τ)))

/-- Intermediate continuous Gram--Schmidt function projecting `sin ∘ θ` orthogonal to
`cos ∘ θ` on `[0, L]`. -/
def closeContLambda (L : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin (θ t) - Real.cos (θ t) *
    (contL2Inner L (fun τ ↦ Real.sin (θ τ)) (fun τ ↦ Real.cos (θ τ)) /
      contL2Inner L (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.cos (θ τ)))

/-- Continuous two-step Gram--Schmidt projection of `sPrime` onto `{cos ∘ θ, sin ∘ θ}⊥` on
`[0, L]` (`eq:close1`, `eq:close2`, lines 1249–1257). -/
def closeContinuousSpeed (L : ℝ) (θ sPrime : ℝ → ℝ) (t : ℝ) : ℝ :=
  closeContStep1 L θ sPrime t - closeContLambda L θ t *
    (contL2Inner L (closeContStep1 L θ sPrime) (closeContLambda L θ) /
      contL2Inner L (closeContLambda L θ) (closeContLambda L θ))

theorem closeContStep1_def (L : ℝ) (θ sPrime : ℝ → ℝ) :
    closeContStep1 L θ sPrime = fun t ↦ sPrime t - Real.cos (θ t) *
      (contL2Inner L sPrime (fun τ ↦ Real.cos (θ τ)) /
        contL2Inner L (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.cos (θ τ))) := by rfl

theorem closeContLambda_def (L : ℝ) (θ : ℝ → ℝ) :
    closeContLambda L θ = fun t ↦ Real.sin (θ t) - Real.cos (θ t) *
      (contL2Inner L (fun τ ↦ Real.sin (θ τ)) (fun τ ↦ Real.cos (θ τ)) /
        contL2Inner L (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.cos (θ τ))) := by rfl

theorem closeContinuousSpeed_def (L : ℝ) (θ sPrime : ℝ → ℝ) :
    closeContinuousSpeed L θ sPrime = fun t ↦ closeContStep1 L θ sPrime t - closeContLambda L θ t *
      (contL2Inner L (closeContStep1 L θ sPrime) (closeContLambda L θ) /
        contL2Inner L (closeContLambda L θ) (closeContLambda L θ)) := by rfl

private lemma intervalIntegral_sq_eq_zero_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hint : ∫ t in a..b, f t * f t = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hsq_cont : ContinuousOn (fun τ ↦ f τ * f τ) (Set.Icc a b) := hf.mul hf
  have hpos : 0 < f t * f t := mul_self_pos.mpr hne
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousOn_iff.mp hsq_cont t ht ((f t * f t) / 2) (half_pos hpos)
  let u := max a (t - δ / 2)
  let v := min b (t + δ / 2)
  have huv : u < v := by
    dsimp [u, v]; rcases ht with ⟨hat, htb⟩; simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun τ hτ ↦
    ⟨le_trans (le_max_left _ _) hτ.1, le_trans hτ.2 (min_le_left _ _)⟩
  have hge : ∀ τ ∈ Set.Icc u v, (f t * f t) / 2 ≤ f τ * f τ := fun τ hτ ↦ by
    have hdist : dist τ t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (t - δ / 2), hτ.1],
        by linarith [min_le_right b (t + δ / 2), hτ.2]⟩
    have hdb := (abs_lt.mp (by simpa [Real.dist_eq] using hball τ (hsub hτ) hdist)).1
    linarith
  have hmono1 : (f t * f t) / 2 * (v - u) ≤ ∫ τ in u..v, f τ * f τ := by
    have hle := intervalIntegral.integral_mono_on huv.le
      (intervalIntegrable_const (μ := volume))
      ((hsq_cont.mono hsub).intervalIntegrable_of_Icc huv.le) hge
    have hc : ∫ _ in u..v, (f t * f t) / 2 = (f t * f t) / 2 * (v - u) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    linarith
  have hmono2 : ∫ τ in u..v, f τ * f τ ≤ ∫ τ in a..b, f τ * f τ := by
    have hsub1 : Set.Icc a u ⊆ Set.Icc a b :=
      Icc_subset_Icc le_rfl (le_trans huv.le (min_le_left _ _))
    have hsub3 : Set.Icc v b ⊆ Set.Icc a b :=
      Icc_subset_Icc (le_trans (le_max_left _ _) huv.le) le_rfl
    have hiu : IntervalIntegrable (fun τ ↦ f τ * f τ) volume a u :=
      (hsq_cont.mono hsub1).intervalIntegrable_of_Icc (le_max_left _ _)
    have hiv : IntervalIntegrable (fun τ ↦ f τ * f τ) volume u v :=
      (hsq_cont.mono hsub).intervalIntegrable_of_Icc huv.le
    have hvb : IntervalIntegrable (fun τ ↦ f τ * f τ) volume v b :=
      (hsq_cont.mono hsub3).intervalIntegrable_of_Icc (min_le_left _ _)
    have h1 := intervalIntegral.integral_add_adjacent_intervals hiu hiv
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hiu.trans hiv) hvb
    have hnn1 : 0 ≤ ∫ τ in a..u, f τ * f τ :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ ↦ mul_self_nonneg _
    have hnn2 : 0 ≤ ∫ τ in v..b, f τ * f τ :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ ↦ mul_self_nonneg _
    linarith
  have hpos_int : 0 < (f t * f t) / 2 * (v - u) := mul_pos (half_pos hpos) (sub_pos.mpr huv)
  linarith

/-- Non-degeneracy of `(cos ∘ θ, sin ∘ θ)` at two points in `[0, L]` (`0 < L`) guarantees that
both continuous Gram--Schmidt denominators are strictly positive. -/
theorem contL2Inner_pos_of_exists_det_ne_zero {L : ℝ} (hL : 0 < L) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc 0 L))
    (hdet : ∃ t₁ ∈ Set.Icc 0 L, ∃ t₂ ∈ Set.Icc 0 L,
      Real.cos (θ t₁) * Real.sin (θ t₂) ≠ Real.cos (θ t₂) * Real.sin (θ t₁)) :
    0 < contL2Inner L (fun t ↦ Real.cos (θ t)) (fun t ↦ Real.cos (θ t)) ∧
      0 < contL2Inner L (closeContLambda L θ) (closeContLambda L θ) := by
  have hc_cont : ContinuousOn (fun t ↦ Real.cos (θ t)) (Set.Icc 0 L) :=
    Real.continuous_cos.comp_continuousOn hθ
  have hs_cont : ContinuousOn (fun t ↦ Real.sin (θ t)) (Set.Icc 0 L) :=
    Real.continuous_sin.comp_continuousOn hθ
  have hl_cont : ContinuousOn (closeContLambda L θ) (Set.Icc 0 L) :=
    hs_cont.sub (hc_cont.mul continuousOn_const)
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hdet
  refine ⟨lt_of_le_of_ne (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ mul_self_nonneg _)
      (fun h0 ↦ ?_),
    lt_of_le_of_ne (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ mul_self_nonneg _)
      (fun h0 ↦ ?_)⟩
  · have hz := intervalIntegral_sq_eq_zero_of_continuousOn hL hc_cont h0.symm
    exact hne (by simp [hz t₁ ht₁, hz t₂ ht₂])
  · have hz := intervalIntegral_sq_eq_zero_of_continuousOn hL hl_cont h0.symm
    have h1 := hz t₁ ht₁
    have h2 := hz t₂ ht₂
    rw [closeContLambda] at h1 h2
    set γ := contL2Inner L (fun τ ↦ Real.sin (θ τ)) (fun τ ↦ Real.cos (θ τ)) /
      contL2Inner L (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.cos (θ τ))
    have hs1 : Real.sin (θ t₁) = Real.cos (θ t₁) * γ := sub_eq_zero.mp h1
    have hs2 : Real.sin (θ t₂) = Real.cos (θ t₂) * γ := sub_eq_zero.mp h2
    exact hne (by rw [hs1, hs2]; ring)

private lemma contL2Inner_sub_proj_eq_zero {L : ℝ} (hL : 0 ≤ L) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 L)) (hw : ContinuousOn w (Set.Icc 0 L)) :
    contL2Inner L (fun t ↦ u t - w t * (contL2Inner L u w / contL2Inner L w w)) w = 0 := by
  let γ := contL2Inner L u w / contL2Inner L w w
  have huw : IntervalIntegrable (fun t ↦ u t * w t) volume 0 L :=
    (hu.mul hw).intervalIntegrable_of_Icc hL
  have hgw : IntervalIntegrable (fun t ↦ γ * (w t * w t)) volume 0 L :=
    ((hw.mul hw).intervalIntegrable_of_Icc hL).const_mul γ
  have heq : ∫ t in (0 : ℝ)..L, (u t - w t * γ) * w t =
      (∫ t in (0 : ℝ)..L, u t * w t) - γ * ∫ t in (0 : ℝ)..L, w t * w t := by
    have hfun : (fun t ↦ (u t - w t * γ) * w t) = fun t ↦ u t * w t - γ * (w t * w t) :=
      funext fun t ↦ by ring
    rw [hfun, intervalIntegral.integral_sub huw hgw, intervalIntegral.integral_const_mul]
  rw [contL2Inner_def, heq]
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp
  · by_cases hww0 : contL2Inner L w w = 0
    · have hwz := intervalIntegral_sq_eq_zero_of_continuousOn hL_pos hw hww0
      have huw0 : ∫ t in (0 : ℝ)..L, u t * w t = 0 := by
        have hcon : ∫ t in (0 : ℝ)..L, u t * w t = ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hL] at ht; simp [hwz t ht]
        rw [hcon, intervalIntegral.integral_zero]
      rw [show (∫ t in (0 : ℝ)..L, w t * w t) = 0 from hww0, mul_zero, sub_zero, huw0]
    · change contL2Inner L u w - γ * contL2Inner L w w = 0
      dsimp [γ]
      rw [div_mul_cancel₀ _ hww0, sub_self]

theorem contL2Inner_closeContStep1_cos {L : ℝ} (hL : 0 ≤ L) {θ sPrime : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc 0 L)) (hs : ContinuousOn sPrime (Set.Icc 0 L)) :
    contL2Inner L (closeContStep1 L θ sPrime) (fun t ↦ Real.cos (θ t)) = 0 := by
  have hc : ContinuousOn (fun t ↦ Real.cos (θ t)) (Set.Icc 0 L) :=
    Real.continuous_cos.comp_continuousOn hθ
  simpa only [closeContStep1_def] using contL2Inner_sub_proj_eq_zero hL hs hc

theorem contL2Inner_closeContLambda_cos {L : ℝ} (hL : 0 ≤ L) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc 0 L)) :
    contL2Inner L (closeContLambda L θ) (fun t ↦ Real.cos (θ t)) = 0 := by
  have hc : ContinuousOn (fun t ↦ Real.cos (θ t)) (Set.Icc 0 L) :=
    Real.continuous_cos.comp_continuousOn hθ
  have hsin : ContinuousOn (fun t ↦ Real.sin (θ t)) (Set.Icc 0 L) :=
    Real.continuous_sin.comp_continuousOn hθ
  simpa only [closeContLambda_def] using contL2Inner_sub_proj_eq_zero hL hsin hc

theorem contL2Inner_closeContinuousSpeed_cos {L : ℝ} (hL : 0 ≤ L) {θ sPrime : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc 0 L)) (hs : ContinuousOn sPrime (Set.Icc 0 L)) :
    ∫ t in (0 : ℝ)..L, closeContinuousSpeed L θ sPrime t * Real.cos (θ t) = 0 := by
  have hc_cont : ContinuousOn (fun t ↦ Real.cos (θ t)) (Set.Icc 0 L) :=
    Real.continuous_cos.comp_continuousOn hθ
  have hl_cont : ContinuousOn (closeContLambda L θ) (Set.Icc 0 L) :=
    (Real.continuous_sin.comp_continuousOn hθ).sub (hc_cont.mul continuousOn_const)
  have hs1_cont : ContinuousOn (closeContStep1 L θ sPrime) (Set.Icc 0 L) :=
    hs.sub (hc_cont.mul continuousOn_const)
  let α := contL2Inner L (closeContStep1 L θ sPrime) (closeContLambda L θ) /
    contL2Inner L (closeContLambda L θ) (closeContLambda L θ)
  have h1 : IntervalIntegrable (fun t ↦ closeContStep1 L θ sPrime t * Real.cos (θ t))
      volume 0 L := (hs1_cont.mul hc_cont).intervalIntegrable_of_Icc hL
  have h2 : IntervalIntegrable (fun t ↦ α * (closeContLambda L θ t * Real.cos (θ t)))
      volume 0 L := ((hl_cont.mul hc_cont).intervalIntegrable_of_Icc hL).const_mul α
  have heq : (fun t ↦ closeContinuousSpeed L θ sPrime t * Real.cos (θ t)) =
      fun t ↦ closeContStep1 L θ sPrime t * Real.cos (θ t) -
        α * (closeContLambda L θ t * Real.cos (θ t)) := funext fun t ↦ by
    rw [closeContinuousSpeed_def]; dsimp [α]; ring
  rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  change contL2Inner L (closeContStep1 L θ sPrime) (fun t ↦ Real.cos (θ t)) -
    α * contL2Inner L (closeContLambda L θ) (fun t ↦ Real.cos (θ t)) = 0
  rw [contL2Inner_closeContStep1_cos hL hθ hs, contL2Inner_closeContLambda_cos hL hθ,
    mul_zero, sub_zero]

theorem contL2Inner_closeContinuousSpeed_sin {L : ℝ} (hL : 0 < L) {θ sPrime : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc 0 L)) (hs : ContinuousOn sPrime (Set.Icc 0 L)) :
    ∫ t in (0 : ℝ)..L, closeContinuousSpeed L θ sPrime t * Real.sin (θ t) = 0 := by
  have hc_cont : ContinuousOn (fun t ↦ Real.cos (θ t)) (Set.Icc 0 L) :=
    Real.continuous_cos.comp_continuousOn hθ
  have hs_cont : ContinuousOn (fun t ↦ Real.sin (θ t)) (Set.Icc 0 L) :=
    Real.continuous_sin.comp_continuousOn hθ
  have hl_cont : ContinuousOn (closeContLambda L θ) (Set.Icc 0 L) :=
    hs_cont.sub (hc_cont.mul continuousOn_const)
  have hs1_cont : ContinuousOn (closeContStep1 L θ sPrime) (Set.Icc 0 L) :=
    hs.sub (hc_cont.mul continuousOn_const)
  have hcl_cont : ContinuousOn (closeContinuousSpeed L θ sPrime) (Set.Icc 0 L) :=
    hs1_cont.sub (hl_cont.mul continuousOn_const)
  have h_lam : contL2Inner L (closeContinuousSpeed L θ sPrime) (closeContLambda L θ) = 0 := by
    simpa only [closeContinuousSpeed_def] using
      contL2Inner_sub_proj_eq_zero hL.le hs1_cont hl_cont
  let γ := contL2Inner L (fun τ ↦ Real.sin (θ τ)) (fun τ ↦ Real.cos (θ τ)) /
    contL2Inner L (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.cos (θ τ))
  have h1 : IntervalIntegrable (fun t ↦ closeContinuousSpeed L θ sPrime t * closeContLambda L θ t)
      volume 0 L := (hcl_cont.mul hl_cont).intervalIntegrable_of_Icc hL.le
  have h2 : IntervalIntegrable (fun t ↦ γ * (closeContinuousSpeed L θ sPrime t * Real.cos (θ t)))
      volume 0 L := ((hcl_cont.mul hc_cont).intervalIntegrable_of_Icc hL.le).const_mul γ
  have hs_eq : (fun t ↦ closeContinuousSpeed L θ sPrime t * Real.sin (θ t)) =
      fun t ↦ closeContinuousSpeed L θ sPrime t * closeContLambda L θ t +
        γ * (closeContinuousSpeed L θ sPrime t * Real.cos (θ t)) := funext fun t ↦ by
    rw [closeContLambda]; dsimp [γ]; ring
  rw [hs_eq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  change contL2Inner L (closeContinuousSpeed L θ sPrime) (closeContLambda L θ) +
    γ * ∫ t in (0 : ℝ)..L, closeContinuousSpeed L θ sPrime t * Real.cos (θ t) = 0
  rw [h_lam, contL2Inner_closeContinuousSpeed_cos hL.le hθ hs, mul_zero, add_zero]

/-- Exact closed-curve reconstruction (`γ 0 = γ L`) using `closeContinuousSpeed`. -/
theorem reconstructCurve_closeContinuousSpeed_closed {p₀ : EuclideanSpace ℝ (Fin 2)}
    {L : ℝ} (hL : 0 < L) {θ sPrime : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Icc 0 L)) (hs : ContinuousOn sPrime (Set.Icc 0 L)) :
    reconstructCurve p₀ 0 (closeContinuousSpeed L θ sPrime) θ 0 =
      reconstructCurve p₀ 0 (closeContinuousSpeed L θ sPrime) θ L := by
  have hc_cont := Real.continuous_cos.comp_continuousOn hθ
  have hs_cont := Real.continuous_sin.comp_continuousOn hθ
  have hl_cont : ContinuousOn (closeContLambda L θ) (Set.Icc 0 L) :=
    hs_cont.sub (hc_cont.mul continuousOn_const)
  have hs1_cont : ContinuousOn (closeContStep1 L θ sPrime) (Set.Icc 0 L) :=
    hs.sub (hc_cont.mul continuousOn_const)
  have hcl_cont : ContinuousOn (closeContinuousSpeed L θ sPrime) (Set.Icc 0 L) :=
    hs1_cont.sub (hl_cont.mul continuousOn_const)
  exact (reconstructCurve_closed_iff
      ((hcl_cont.mul hc_cont).intervalIntegrable_of_Icc hL.le)
      ((hcl_cont.mul hs_cont).intervalIntegrable_of_Icc hL.le)).mpr
    ⟨contL2Inner_closeContinuousSpeed_cos hL.le hθ hs,
      contL2Inner_closeContinuousSpeed_sin hL hθ hs⟩

theorem contDiff_closeContinuousSpeed {n : ℕ∞ω} (L : ℝ) {θ sPrime : ℝ → ℝ}
    (hθ : ContDiff ℝ n θ) (hs : ContDiff ℝ n sPrime) :
    ContDiff ℝ n (closeContinuousSpeed L θ sPrime) :=
  (hs.sub ((Real.contDiff_cos.comp hθ).mul contDiff_const)).sub
    (((Real.contDiff_sin.comp hθ).sub ((Real.contDiff_cos.comp hθ).mul contDiff_const)).mul
      contDiff_const)

theorem contDiff_reconstructCurve_closeContinuousSpeed_infty
    (p₀ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) {θ sPrime : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hs : ContDiff ℝ ∞ sPrime) :
    ContDiff ℝ ∞ (reconstructCurve p₀ 0 (closeContinuousSpeed L θ sPrime) θ) :=
  contDiff_reconstructCurve_infty (contDiff_closeContinuousSpeed L hθ hs) hθ

theorem periodic_closeContinuousSpeed {L : ℝ} {θ sPrime : ℝ → ℝ}
    (hper_s : Function.Periodic sPrime L)
    (hper_u : Function.Periodic (fun t ↦ unitVec (θ t)) L) :
    Function.Periodic (closeContinuousSpeed L θ sPrime) L := by
  have hper_cos : ∀ t, Real.cos (θ (t + L)) = Real.cos (θ t) := fun t ↦ by
    simpa [coordX_unitVec] using congrArg coordX (hper_u t)
  have hper_sin : ∀ t, Real.sin (θ (t + L)) = Real.sin (θ t) := fun t ↦ by
    simpa [coordY_unitVec] using congrArg coordY (hper_u t)
  intro t
  simp only [closeContinuousSpeed, closeContStep1, closeContLambda,
    hper_s t, hper_cos t, hper_sin t]

theorem periodic_reconstructCurve_closeContinuousSpeed
    {p₀ : EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hL : 0 < L) {θ sPrime : ℝ → ℝ}
    (hθ : Continuous θ) (hs : Continuous sPrime)
    (hper_s : Function.Periodic sPrime L)
    (hper_u : Function.Periodic (fun t ↦ unitVec (θ t)) L) :
    Function.Periodic (reconstructCurve p₀ 0 (closeContinuousSpeed L θ sPrime) θ) L := by
  let sc := closeContinuousSpeed L θ sPrime
  let γ := reconstructCurve p₀ 0 sc θ
  have hsc_cont : Continuous sc :=
    ((hs.sub ((Real.continuous_cos.comp hθ).mul continuous_const)).sub
      (((Real.continuous_sin.comp hθ).sub
        ((Real.continuous_cos.comp hθ).mul continuous_const)).mul continuous_const))
  have hdiff_diff : ∀ t : ℝ, HasDerivAt (fun τ ↦ γ (τ + L) - γ τ) 0 t := fun t ↦ by
    have hd1 : HasDerivAt (fun τ ↦ γ (τ + L)) (sc (t + L) • unitVec (θ (t + L))) t := by
      have hg : HasDerivAt γ (sc (t + L) • unitVec (θ (t + L))) (t + L) :=
        hasDerivAt_reconstructCurve (p₀ := p₀) hsc_cont hθ (t + L)
      have ha : HasDerivAt (fun τ : ℝ ↦ τ + L) 1 t := (hasDerivAt_id' t).add_const L
      have h0 := hg.scomp t ha
      rw [one_smul] at h0
      exact h0
    have hd2 : HasDerivAt γ (sc t • unitVec (θ t)) t :=
      hasDerivAt_reconstructCurve hsc_cont hθ t
    have hper_sc := periodic_closeContinuousSpeed hper_s hper_u t
    have hper_ut : unitVec (θ (t + L)) = unitVec (θ t) := hper_u t
    convert hd1.sub hd2 using 1
    simp [sc, hper_sc, hper_ut]
  have hconst : ∀ t : ℝ, γ (t + L) - γ t = γ (0 + L) - γ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hdiff_diff τ).differentiableAt)
      (fun τ ↦ (hdiff_diff τ).deriv) t 0
  have h0L : γ L = γ 0 :=
    (reconstructCurve_closeContinuousSpeed_closed hL hθ.continuousOn hs.continuousOn).symm
  intro t
  have ht := hconst t
  rw [zero_add, h0L, sub_self] at ht
  exact sub_eq_zero.mp ht

/-! ### Part 3: Centroids, Polar Coordinates, and Optimal Rigid Repositioning (§3.5) -/

/-- Arithmetic mean (centroid) of `m + 1` planar points `q : Fin (m + 1) → ℝ²`. -/
def pointCentroid {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((m + 1 : ℝ)⁻¹) • ∑ i : Fin (m + 1), q i

theorem pointCentroid_def {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    pointCentroid q = ((m + 1 : ℝ)⁻¹) • ∑ i : Fin (m + 1), q i := by rfl

theorem coordX_pointCentroid {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    coordX (pointCentroid q) = ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), coordX (q i) := by
  rw [pointCentroid_def, coordX_smul, ← coordXCLM_apply, map_sum]
  simp only [coordXCLM_apply]

theorem coordY_pointCentroid {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    coordY (pointCentroid q) = ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), coordY (q i) := by
  rw [pointCentroid_def, coordY_smul, ← coordYCLM_apply, map_sum]
  simp only [coordYCLM_apply]

theorem sum_sub_pointCentroid {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin (m + 1), (q i - pointCentroid q) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ (m + 1), Nat.cast_add, Nat.cast_one, pointCentroid_def, smul_smul]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hm, one_smul, sub_self]

/-- Polar distance `r_i = ‖q - p̄‖` relative to center `p̄`. -/
def polarRadius (pBar q : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖q - pBar‖

/-- Polar angle `φ_i = atan2(y - ȳ, x - x̄)` relative to center `p̄`. -/
def polarAngle (pBar q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  atan2Real (coordY (q - pBar)) (coordX (q - pBar))

theorem polarRadius_def (pBar q : EuclideanSpace ℝ (Fin 2)) :
    polarRadius pBar q = ‖q - pBar‖ := by rfl

theorem polarAngle_def (pBar q : EuclideanSpace ℝ (Fin 2)) :
    polarAngle pBar q = atan2Real (coordY (q - pBar)) (coordX (q - pBar)) := by rfl

theorem polarRadius_smul_unitVec_polarAngle (pBar q : EuclideanSpace ℝ (Fin 2)) :
    polarRadius pBar q • unitVec (polarAngle pBar q) = q - pBar := by
  rw [polarRadius_def, polarAngle_def, norm_eq_coord, norm_smul_unitVec_atan2Real,
    planarPoint_coord]

/-- Counterclockwise rotation by angle `ψ` in `EuclideanSpace ℝ (Fin 2)`. -/
def rotateVec (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.cos ψ * coordX v - Real.sin ψ * coordY v)
    (Real.sin ψ * coordX v + Real.cos ψ * coordY v)

theorem rotateVec_def (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotateVec ψ v = planarPoint (Real.cos ψ * coordX v - Real.sin ψ * coordY v)
      (Real.sin ψ * coordX v + Real.cos ψ * coordY v) := by rfl

@[simp, grind =]
theorem coordX_rotateVec (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    coordX (rotateVec ψ v) = Real.cos ψ * coordX v - Real.sin ψ * coordY v := by
  rw [rotateVec_def, coordX_planarPoint]

@[simp, grind =]
theorem coordY_rotateVec (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    coordY (rotateVec ψ v) = Real.sin ψ * coordX v + Real.cos ψ * coordY v := by
  rw [rotateVec_def, coordY_planarPoint]

@[simp, grind =]
theorem rotateVec_zero_angle (v : EuclideanSpace ℝ (Fin 2)) : rotateVec 0 v = v := by
  rw [planarPoint_ext_iff]; simp

@[simp, grind =]
theorem rotateVec_zero (ψ : ℝ) : rotateVec ψ 0 = 0 := by
  rw [planarPoint_ext_iff]; simp

theorem rotateVec_add (ψ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    rotateVec ψ (u + v) = rotateVec ψ u + rotateVec ψ v := by
  rw [planarPoint_ext_iff]; simp; constructor <;> ring

theorem rotateVec_sub (ψ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    rotateVec ψ (u - v) = rotateVec ψ u - rotateVec ψ v := by
  rw [planarPoint_ext_iff]; simp; constructor <;> ring

theorem rotateVec_smul (ψ c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotateVec ψ (c • v) = c • rotateVec ψ v := by
  rw [planarPoint_ext_iff]; simp; constructor <;> ring

theorem rotateVec_unitVec (ψ φ : ℝ) : rotateVec ψ (unitVec φ) = unitVec (φ + ψ) := by
  rw [planarPoint_ext_iff]; simp [Real.cos_add, Real.sin_add]; constructor <;> ring

theorem rotateVec_add_angle (ψ₁ ψ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotateVec ψ₁ (rotateVec ψ₂ v) = rotateVec (ψ₁ + ψ₂) v := by
  rw [planarPoint_ext_iff]
  simp only [coordX_rotateVec, coordY_rotateVec, Real.cos_add, Real.sin_add]
  constructor <;> ring

@[simp, grind =]
theorem norm_rotateVec (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rotateVec ψ v‖ = ‖v‖ := by
  have hsq : ‖rotateVec ψ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_coord, norm_sq_eq_coord, coordX_rotateVec, coordY_rotateVec]
    calc (Real.cos ψ * coordX v - Real.sin ψ * coordY v) ^ 2 +
          (Real.sin ψ * coordX v + Real.cos ψ * coordY v) ^ 2
        = (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * (coordX v ^ 2 + coordY v ^ 2) := by ring
      _ = coordX v ^ 2 + coordY v ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Linear map packaging of `rotateVec ψ`. -/
def rotateVecCLM (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := rotateVec ψ
      map_add' := rotateVec_add ψ
      map_smul' := rotateVec_smul ψ }

@[simp, grind =]
theorem rotateVecCLM_apply (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotateVecCLM ψ v = rotateVec ψ v := by rfl

@[fun_prop]
theorem contDiff_rotateVec {n : ℕ∞ω} (ψ : ℝ) : ContDiff ℝ n (rotateVec ψ) :=
  (rotateVecCLM ψ).contDiff

theorem hasDerivAt_rotateVec_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ψ : ℝ) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun τ ↦ rotateVec ψ (γ τ)) (rotateVec ψ v) t :=
  (rotateVecCLM ψ).hasFDerivAt.comp_hasDerivAt t hγ

/-- Rigid repositioning map (`§3.5`, lines 1307–1317): rotates `q - pBar` around `pBar` by angle
`ψ` and translates `pBar` by `Δ`. -/
def repositionPoint (pBar Δ : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pBar + Δ + rotateVec ψ (q - pBar)

theorem repositionPoint_def (pBar Δ : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    repositionPoint pBar Δ ψ q = pBar + Δ + rotateVec ψ (q - pBar) := by rfl

theorem coordX_repositionPoint_polar (pBar Δ : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    coordX (repositionPoint pBar Δ ψ q) =
      coordX pBar + coordX Δ + polarRadius pBar q * Real.cos (polarAngle pBar q + ψ) := by
  have hrot : rotateVec ψ (q - pBar) =
      polarRadius pBar q • unitVec (polarAngle pBar q + ψ) := by
    conv_lhs => rw [← polarRadius_smul_unitVec_polarAngle pBar q]
    rw [rotateVec_smul, rotateVec_unitVec]
  rw [repositionPoint_def, coordX_add, coordX_add, hrot, coordX_smul, coordX_unitVec]

theorem coordY_repositionPoint_polar (pBar Δ : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    coordY (repositionPoint pBar Δ ψ q) =
      coordY pBar + coordY Δ + polarRadius pBar q * Real.sin (polarAngle pBar q + ψ) := by
  have hrot : rotateVec ψ (q - pBar) =
      polarRadius pBar q • unitVec (polarAngle pBar q + ψ) := by
    conv_lhs => rw [← polarRadius_smul_unitVec_polarAngle pBar q]
    rw [rotateVec_smul, rotateVec_unitVec]
  rw [repositionPoint_def, coordY_add, coordY_add, hrot, coordY_smul, coordY_unitVec]

/-- Rigid-repositioning least-squares objective `f(ψ, Δx, Δy)` (`eq:repos2`, line 1315). -/
def repositionObjective {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin (n + 1), ‖repositionPoint (pointCentroid p) Δ ψ (p i) - C i‖ ^ 2

theorem repositionObjective_def {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective C p ψ Δ =
      ∑ i : Fin (n + 1), ‖repositionPoint (pointCentroid p) Δ ψ (p i) - C i‖ ^ 2 := by rfl

/-- Exact coordinate polar-sum expansion of `repositionObjective` (`eq:repos2`, lines 1315–1317). -/
theorem repositionObjective_eq_polarSum {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective C p ψ Δ =
      ∑ i : Fin (n + 1),
        ((coordX (pointCentroid p) + coordX Δ +
            polarRadius (pointCentroid p) (p i) *
              Real.cos (polarAngle (pointCentroid p) (p i) + ψ) - coordX (C i)) ^ 2 +
          (coordY (pointCentroid p) + coordY Δ +
            polarRadius (pointCentroid p) (p i) *
              Real.sin (polarAngle (pointCentroid p) (p i) + ψ) - coordY (C i)) ^ 2) := by
  rw [repositionObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sq_eq_coord, coordX_sub, coordY_sub, coordX_repositionPoint_polar,
    coordY_repositionPoint_polar]

/-- Globally optimal translation shift `Δ* = C̄ - p̄` aligning the point centroids. -/
def repositionOptShift {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pointCentroid C - pointCentroid p

/-- Centered inner-product cosine coefficient `A = ∑ ⟨p_i - p̄, C_i - C̄⟩`. -/
def repositionCrossCos {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin (n + 1), inner ℝ (p i - pointCentroid p) (C i - pointCentroid C)

/-- Centered cross-product sine coefficient `B = ∑ (x_i Y_i - y_i X_i)`. -/
def repositionCrossSin {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin (n + 1),
    (coordX (p i - pointCentroid p) * coordY (C i - pointCentroid C) -
      coordY (p i - pointCentroid p) * coordX (C i - pointCentroid C))

/-- Globally optimal rotation angle `ψ* = atan2(B, A)` minimizing `repositionObjective`. -/
def repositionOptAngle {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  atan2Real (repositionCrossSin C p) (repositionCrossCos C p)

theorem repositionOptShift_def {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    repositionOptShift C p = pointCentroid C - pointCentroid p := by rfl

theorem repositionCrossCos_def {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    repositionCrossCos C p =
      ∑ i : Fin (n + 1), inner ℝ (p i - pointCentroid p) (C i - pointCentroid C) := by rfl

theorem repositionCrossSin_def {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    repositionCrossSin C p = ∑ i : Fin (n + 1),
      (coordX (p i - pointCentroid p) * coordY (C i - pointCentroid C) -
        coordY (p i - pointCentroid p) * coordX (C i - pointCentroid C)) := by rfl

theorem repositionOptAngle_def {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    repositionOptAngle C p = atan2Real (repositionCrossSin C p) (repositionCrossCos C p) := by rfl

/-- Exact bias--variance decoupling of `repositionObjective` in the translation `Δ`. -/
theorem repositionObjective_decouple {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective C p ψ Δ =
      repositionObjective C p ψ (repositionOptShift C p) +
        ((n + 1 : ℝ) * ‖Δ - repositionOptShift C p‖ ^ 2) := by
  let pBar := pointCentroid p
  let cBar := pointCentroid C
  let Δ₀ := repositionOptShift C p
  let r : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ rotateVec ψ (p i - pBar) - (C i - cBar)
  have hr_sum : ∑ i : Fin (n + 1), r i = 0 := by
    have h1 : ∑ i : Fin (n + 1), rotateVec ψ (p i - pBar) =
        rotateVec ψ (∑ i : Fin (n + 1), (p i - pBar)) := by
      simpa [rotateVecCLM_apply] using
        (map_sum (rotateVecCLM ψ) (fun i ↦ p i - pBar) Finset.univ).symm
    have hp0 : ∑ i : Fin (n + 1), (p i - pBar) = 0 := sum_sub_pointCentroid p
    have hc0 : ∑ i : Fin (n + 1), (C i - cBar) = 0 := sum_sub_pointCentroid C
    simp_rw [r]
    rw [Finset.sum_sub_distrib, h1, hp0, rotateVec_zero, hc0, sub_self]
  have hdiff : ∀ i : Fin (n + 1),
      repositionPoint pBar Δ ψ (p i) - C i = r i + (Δ - Δ₀) := fun i ↦ by
    rw [repositionPoint_def]; dsimp [r, Δ₀, repositionOptShift, pBar, cBar]; abel
  have hdiff0 : ∀ i : Fin (n + 1), repositionPoint pBar Δ₀ ψ (p i) - C i = r i := fun i ↦ by
    dsimp only [pBar, Δ₀, r]; rw [repositionPoint_def, repositionOptShift_def]; abel
  rw [repositionObjective_def, repositionObjective_def]
  change ∑ i : Fin (n + 1), ‖repositionPoint pBar Δ ψ (p i) - C i‖ ^ 2 =
    (∑ i : Fin (n + 1), ‖repositionPoint pBar Δ₀ ψ (p i) - C i‖ ^ 2) +
      (n + 1 : ℝ) * ‖Δ - Δ₀‖ ^ 2
  simp_rw [hdiff, hdiff0, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← sum_inner, hr_sum, inner_zero_left, mul_zero, add_zero, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- For every angle `ψ`, `Δ* = pointCentroid C - pointCentroid p` uniquely minimizes
`Δ ↦ repositionObjective C p ψ Δ`. -/
theorem repositionObjective_optShift_le {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective C p ψ (repositionOptShift C p) ≤ repositionObjective C p ψ Δ := by
  rw [repositionObjective_decouple C p ψ Δ]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

theorem repositionObjective_optShift_eq_iff {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective C p ψ Δ = repositionObjective C p ψ (repositionOptShift C p) ↔
      Δ = repositionOptShift C p := by
  rw [repositionObjective_decouple C p ψ Δ, add_eq_left, mul_eq_zero]
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  simp [hpos, sub_eq_zero]

/-- Exact trigonometric expansion of the centered repositioning objective in `ψ`. -/
theorem repositionObjective_centered_expand {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) :
    repositionObjective C p ψ (repositionOptShift C p) =
      (∑ i : Fin (n + 1), ‖p i - pointCentroid p‖ ^ 2 +
          ∑ i : Fin (n + 1), ‖C i - pointCentroid C‖ ^ 2) -
        2 * (repositionCrossCos C p * Real.cos ψ + repositionCrossSin C p * Real.sin ψ) := by
  let pBar := pointCentroid p
  let cBar := pointCentroid C
  have hdiff : ∀ i : Fin (n + 1),
      repositionPoint pBar (repositionOptShift C p) ψ (p i) - C i =
        rotateVec ψ (p i - pBar) - (C i - cBar) := fun i ↦ by
    rw [repositionPoint_def, repositionOptShift_def]; dsimp [pBar, cBar]; abel
  have hnorm : ∀ i : Fin (n + 1),
      ‖rotateVec ψ (p i - pBar) - (C i - cBar)‖ ^ 2 =
        ‖p i - pBar‖ ^ 2 + ‖C i - cBar‖ ^ 2 -
          2 * inner ℝ (rotateVec ψ (p i - pBar)) (C i - cBar) := fun i ↦ by
    rw [norm_sub_sq_real, norm_rotateVec]; ring
  have hcross : ∑ i : Fin (n + 1), inner ℝ (rotateVec ψ (p i - pBar)) (C i - cBar) =
      repositionCrossCos C p * Real.cos ψ + repositionCrossSin C p * Real.sin ψ := by
    rw [repositionCrossCos_def, repositionCrossSin_def, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_eq_coord, inner_eq_coord, coordX_rotateVec, coordY_rotateVec]
    dsimp [pBar, cBar]; ring
  rw [repositionObjective_def]
  change ∑ i : Fin (n + 1), ‖repositionPoint pBar (repositionOptShift C p) ψ (p i) - C i‖ ^ 2 =
    (∑ i : Fin (n + 1), ‖p i - pBar‖ ^ 2 + ∑ i : Fin (n + 1), ‖C i - cBar‖ ^ 2) -
      2 * (repositionCrossCos C p * Real.cos ψ + repositionCrossSin C p * Real.sin ψ)
  simp_rw [hdiff, hnorm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]

/-- Global optimality of `(ψ*, Δ*) = (repositionOptAngle C p, repositionOptShift C p)` over all
`(ψ, Δ) : ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem repositionObjective_global_min {n : ℕ} (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective C p (repositionOptAngle C p) (repositionOptShift C p) ≤
      repositionObjective C p ψ Δ := by
  refine le_trans ?_ (repositionObjective_optShift_le C p ψ Δ)
  rw [repositionObjective_centered_expand C p (repositionOptAngle C p),
    repositionObjective_centered_expand C p ψ]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  let A := repositionCrossCos C p
  let B := repositionCrossSin C p
  let R := √(A ^ 2 + B ^ 2)
  let ψStar := repositionOptAngle C p
  have hvec := norm_smul_unitVec_atan2Real B A
  have hA : A = R * Real.cos ψStar := by
    simpa [R, ψStar, repositionOptAngle_def] using (congrArg coordX hvec).symm
  have hB : B = R * Real.sin ψStar := by
    simpa [R, ψStar, repositionOptAngle_def] using (congrArg coordY hvec).symm
  have hid1 : A * Real.cos ψ + B * Real.sin ψ = R * Real.cos (ψ - ψStar) := by
    rw [hA, hB, Real.cos_sub]; ring
  have hid2 : A * Real.cos ψStar + B * Real.sin ψStar = R := by
    rw [hA, hB]
    calc R * Real.cos ψStar * Real.cos ψStar + R * Real.sin ψStar * Real.sin ψStar
        = R * (Real.cos ψStar ^ 2 + Real.sin ψStar ^ 2) := by ring
      _ = R := by rw [Real.cos_sq_add_sin_sq, mul_one]
  change A * Real.cos ψ + B * Real.sin ψ ≤ A * Real.cos ψStar + B * Real.sin ψStar
  rw [hid1, hid2]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)

/-! ### Part 4: Euclidean Similarity Equivariance and Affine-Shear Counterexample (§3.5 & §1) -/

/-- Proper Euclidean rigid motion `T(q) = rotateVec ψ₀ q + v₀`. -/
def rigidMotion (ψ₀ : ℝ) (v₀ q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rotateVec ψ₀ q + v₀

/-- Proper Euclidean similarity `T(q) = λ • rotateVec ψ₀ q + v₀`. -/
def similarityMap (lam ψ₀ : ℝ) (v₀ q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  lam • rotateVec ψ₀ q + v₀

theorem rigidMotion_def (ψ₀ : ℝ) (v₀ q : EuclideanSpace ℝ (Fin 2)) :
    rigidMotion ψ₀ v₀ q = rotateVec ψ₀ q + v₀ := by rfl

theorem similarityMap_def (lam ψ₀ : ℝ) (v₀ q : EuclideanSpace ℝ (Fin 2)) :
    similarityMap lam ψ₀ v₀ q = lam • rotateVec ψ₀ q + v₀ := by rfl

theorem similarityMap_one (ψ₀ : ℝ) (v₀ q : EuclideanSpace ℝ (Fin 2)) :
    similarityMap 1 ψ₀ v₀ q = rigidMotion ψ₀ v₀ q := by
  simp [similarityMap_def, rigidMotion_def]

theorem norm_sub_rigidMotion (ψ₀ : ℝ) (v₀ x y : EuclideanSpace ℝ (Fin 2)) :
    ‖rigidMotion ψ₀ v₀ x - rigidMotion ψ₀ v₀ y‖ = ‖x - y‖ := by
  rw [rigidMotion_def, rigidMotion_def, add_sub_add_right_eq_sub, ← rotateVec_sub, norm_rotateVec]

@[fun_prop]
theorem contDiff_similarityMap {n : ℕ∞ω} (lam ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (similarityMap lam ψ₀ v₀) := by
  change ContDiff ℝ n (fun q ↦ lam • rotateVec ψ₀ q + v₀)
  exact ((contDiff_const (c := lam)).smul (contDiff_rotateVec ψ₀)).add contDiff_const

theorem tangentVec_similarityMap_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (lam ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (hγ : DifferentiableAt ℝ γ t) :
    tangentVec (fun τ ↦ similarityMap lam ψ₀ v₀ (γ τ)) t =
      lam • rotateVec ψ₀ (tangentVec γ t) := by
  rw [tangentVec_def, tangentVec_def]
  have hd : HasDerivAt (fun τ ↦ similarityMap lam ψ₀ v₀ (γ τ))
      (lam • rotateVec ψ₀ (deriv γ t)) t := by
    simpa [similarityMap_def] using
      ((hasDerivAt_rotateVec_comp ψ₀ hγ.hasDerivAt).const_smul lam).add_const v₀
  exact hd.deriv

theorem norm_tangentVec_similarityMap_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (hγ : DifferentiableAt ℝ γ t) :
    ‖tangentVec (fun τ ↦ similarityMap lam ψ₀ v₀ (γ τ)) t‖ = lam * ‖tangentVec γ t‖ := by
  rw [tangentVec_similarityMap_comp lam ψ₀ v₀ hγ, norm_smul, norm_rotateVec,
    Real.norm_of_nonneg hlam]

theorem norm_tangentVec_rigidMotion_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (hγ : DifferentiableAt ℝ γ t) :
    ‖tangentVec (fun τ ↦ rigidMotion ψ₀ v₀ (γ τ)) t‖ = ‖tangentVec γ t‖ := by
  have heq : (fun τ ↦ rigidMotion ψ₀ v₀ (γ τ)) = fun τ ↦ similarityMap 1 ψ₀ v₀ (γ τ) :=
    funext fun τ ↦ (similarityMap_one ψ₀ v₀ (γ τ)).symm
  rw [heq, norm_tangentVec_similarityMap_comp zero_le_one ψ₀ v₀ hγ, one_mul]

theorem unitVec_tangentialAngle_similarityMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {lam : ℝ} (hlam : 0 < lam) (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (hγ : DifferentiableAt ℝ γ t) (hne : tangentVec γ t ≠ 0) :
    unitVec (tangentialAngle (fun τ ↦ similarityMap lam ψ₀ v₀ (γ τ)) t) =
      unitVec (tangentialAngle γ t + ψ₀) := by
  have h1 := tangentVec_eq_norm_smul_unitVec (fun τ ↦ similarityMap lam ψ₀ v₀ (γ τ)) t
  rw [norm_tangentVec_similarityMap_comp hlam.le ψ₀ v₀ hγ,
    tangentVec_similarityMap_comp lam ψ₀ v₀ hγ] at h1
  conv_rhs at h1 => rw [← tangentVec_eq_norm_smul_unitVec γ t]
  rw [rotateVec_smul, rotateVec_unitVec, smul_smul] at h1
  exact smul_right_injective (EuclideanSpace ℝ (Fin 2))
    (mul_ne_zero hlam.ne' (norm_ne_zero_iff.mpr hne)) h1

theorem isContinuousAngleLift_similarityMap_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {θ : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (hθ : IsContinuousAngleLift γ a b θ)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ γ t) :
    IsContinuousAngleLift (fun τ ↦ similarityMap lam ψ₀ v₀ (γ τ)) a b (fun t ↦ θ t + ψ₀) := by
  rw [isContinuousAngleLift_def] at hθ ⊢
  refine ⟨hθ.1.add continuousOn_const, fun t ht ↦ ?_⟩
  rw [norm_tangentVec_similarityMap_comp hlam ψ₀ v₀ (hdiff t ht),
    tangentVec_similarityMap_comp lam ψ₀ v₀ (hdiff t ht), mul_smul,
    ← rotateVec_unitVec ψ₀ (θ t), ← rotateVec_smul ψ₀, hθ.2 t ht]

theorem reconstructCurve_similarityMap (p₀ : EuclideanSpace ℝ (Fin 2)) (a lam ψ₀ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) {speed θ : ℝ → ℝ}
    (hs : Continuous speed) (hθ : Continuous θ) (t : ℝ) :
    reconstructCurve (similarityMap lam ψ₀ v₀ p₀) a (fun τ ↦ lam * speed τ)
        (fun τ ↦ θ τ + ψ₀) t =
      similarityMap lam ψ₀ v₀ (reconstructCurve p₀ a speed θ t) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := lam • rotateVecCLM ψ₀
  have hL : ∀ w, L w = lam • rotateVec ψ₀ w := fun _ ↦ rfl
  have hint : IntervalIntegrable (fun τ ↦ speed τ • unitVec (θ τ)) volume a t :=
    (hs.smul (continuous_unitVec.comp hθ)).intervalIntegrable a t
  have hcomm : ∫ τ in a..t, (lam * speed τ) • unitVec (θ τ + ψ₀) =
      L (∫ τ in a..t, speed τ • unitVec (θ τ)) := by
    have heq : (fun τ ↦ (lam * speed τ) • unitVec (θ τ + ψ₀)) =
        fun τ ↦ L (speed τ • unitVec (θ τ)) := funext fun τ ↦ by
      rw [hL, rotateVec_smul, rotateVec_unitVec, smul_smul, mul_comm]
    rw [heq, L.intervalIntegral_comp_comm hint]
  rw [reconstructCurve_def, reconstructCurve_def, hcomm, hL, similarityMap_def, similarityMap_def,
    rotateVec_add, smul_add]
  abel

theorem pointCentroid_similarityMap {m : ℕ} (lam ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    pointCentroid (fun i ↦ similarityMap lam ψ₀ v₀ (q i)) =
      similarityMap lam ψ₀ v₀ (pointCentroid q) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := lam • rotateVecCLM ψ₀
  have hL : ∀ w, L w = lam • rotateVec ψ₀ w := fun _ ↦ rfl
  rw [pointCentroid_def, pointCentroid_def]
  have hsum : ∑ i : Fin (m + 1), similarityMap lam ψ₀ v₀ (q i) =
      L (∑ i : Fin (m + 1), q i) + (m + 1 : ℕ) • v₀ := by
    simp only [similarityMap_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
    congr 1
    exact (map_sum L (fun i ↦ q i) Finset.univ).symm
  rw [hsum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ (m + 1) v₀, Nat.cast_add, Nat.cast_one,
    smul_smul]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hm, one_smul, ← map_smul L, hL, similarityMap_def]

theorem pointCentroid_rigidMotion {m : ℕ} (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (q : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    pointCentroid (fun i ↦ rigidMotion ψ₀ v₀ (q i)) =
      rigidMotion ψ₀ v₀ (pointCentroid q) := by
  simpa [similarityMap_one] using pointCentroid_similarityMap 1 ψ₀ v₀ q

theorem repositionPoint_rigidMotion_comm (pBar Δ : EuclideanSpace ℝ (Fin 2)) (ψ ψ₀ : ℝ)
    (v₀ q : EuclideanSpace ℝ (Fin 2)) :
    repositionPoint (rigidMotion ψ₀ v₀ pBar) (rotateVec ψ₀ Δ) ψ (rigidMotion ψ₀ v₀ q) =
      rigidMotion ψ₀ v₀ (repositionPoint pBar Δ ψ q) := by
  rw [repositionPoint_def, repositionPoint_def, rigidMotion_def, rigidMotion_def, rigidMotion_def,
    add_sub_add_right_eq_sub, ← rotateVec_sub, rotateVec_add_angle, add_comm ψ ψ₀,
    ← rotateVec_add_angle, rotateVec_add, rotateVec_add]
  abel

theorem repositionObjective_rigidMotion_both {n : ℕ}
    (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (ψ ψ₀ : ℝ)
    (v₀ Δ : EuclideanSpace ℝ (Fin 2)) :
    repositionObjective (fun i ↦ rigidMotion ψ₀ v₀ (C i))
        (fun i ↦ rigidMotion ψ₀ v₀ (p i)) ψ (rotateVec ψ₀ Δ) =
      repositionObjective C p ψ Δ := by
  rw [repositionObjective_def, repositionObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pointCentroid_rigidMotion, repositionPoint_rigidMotion_comm, norm_sub_rigidMotion]

theorem repositionCross_rigidMotion_target {n : ℕ}
    (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) :
    planarPoint (repositionCrossCos (fun i ↦ rigidMotion ψ₀ v₀ (C i)) p)
        (repositionCrossSin (fun i ↦ rigidMotion ψ₀ v₀ (C i)) p) =
      rotateVec ψ₀ (planarPoint (repositionCrossCos C p) (repositionCrossSin C p)) := by
  have hc : ∀ i : Fin (n + 1),
      rigidMotion ψ₀ v₀ (C i) - pointCentroid (fun j ↦ rigidMotion ψ₀ v₀ (C j)) =
        rotateVec ψ₀ (C i - pointCentroid C) := fun i ↦ by
    rw [pointCentroid_rigidMotion, rigidMotion_def, rigidMotion_def, add_sub_add_right_eq_sub,
      rotateVec_sub]
  rw [planarPoint_ext_iff, coordX_planarPoint, coordY_planarPoint, coordX_rotateVec,
    coordY_rotateVec, coordX_planarPoint, coordY_planarPoint]
  simp_rw [repositionCrossCos_def, repositionCrossSin_def, hc, inner_eq_coord,
    coordX_rotateVec, coordY_rotateVec, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

/-- Rigid-motion equivariance of the globally optimal repositioned point/curve when transforming
the target points `C ↦ rigidMotion ψ₀ v₀ ∘ C` (assuming `(A, B) ≠ 0`). -/
theorem repositionPoint_opt_rigidMotion_target {n : ℕ}
    (C p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (ψ₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (hAB : repositionCrossCos C p ≠ 0 ∨ repositionCrossSin C p ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    repositionPoint (pointCentroid p)
        (repositionOptShift (fun i ↦ rigidMotion ψ₀ v₀ (C i)) p)
        (repositionOptAngle (fun i ↦ rigidMotion ψ₀ v₀ (C i)) p) q =
      rigidMotion ψ₀ v₀
        (repositionPoint (pointCentroid p) (repositionOptShift C p)
          (repositionOptAngle C p) q) := by
  let C' : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ rigidMotion ψ₀ v₀ (C i)
  let A := repositionCrossCos C p
  let B := repositionCrossSin C p
  let A' := repositionCrossCos C' p
  let B' := repositionCrossSin C' p
  have hvec : planarPoint A' B' = rotateVec ψ₀ (planarPoint A B) :=
    repositionCross_rigidMotion_target C p ψ₀ v₀
  have hnorm : √(A' ^ 2 + B' ^ 2) = √(A ^ 2 + B ^ 2) := by
    rw [← norm_planarPoint, ← norm_planarPoint, hvec, norm_rotateVec]
  have hR_pos : 0 < √(A ^ 2 + B ^ 2) := Real.sqrt_pos.mpr (by
    rcases hAB with hA | hB
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hA) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hB))
  have hu : unitVec (repositionOptAngle C' p) = unitVec (repositionOptAngle C p + ψ₀) := by
    have h1 := norm_smul_unitVec_atan2Real B' A'
    have h2 := norm_smul_unitVec_atan2Real B A
    rw [← repositionOptAngle_def C' p] at h1
    rw [← repositionOptAngle_def C p] at h2
    have h3 : √(A ^ 2 + B ^ 2) • unitVec (repositionOptAngle C' p) =
        √(A ^ 2 + B ^ 2) • unitVec (repositionOptAngle C p + ψ₀) := by
      calc √(A ^ 2 + B ^ 2) • unitVec (repositionOptAngle C' p)
          = √(A' ^ 2 + B' ^ 2) • unitVec (repositionOptAngle C' p) := by rw [hnorm]
        _ = planarPoint A' B' := h1
        _ = rotateVec ψ₀ (planarPoint A B) := hvec
        _ = rotateVec ψ₀ (√(A ^ 2 + B ^ 2) • unitVec (repositionOptAngle C p)) := by rw [h2]
        _ = √(A ^ 2 + B ^ 2) • unitVec (repositionOptAngle C p + ψ₀) := by
          rw [rotateVec_smul, rotateVec_unitVec]
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hR_pos.ne' h3
  have hrot_eq : rotateVec (repositionOptAngle C' p) (q - pointCentroid p) =
      rotateVec (repositionOptAngle C p + ψ₀) (q - pointCentroid p) := by
    rw [planarPoint_ext_iff]
    have hc := congrArg coordX hu
    have hs := congrArg coordY hu
    simp only [coordX_unitVec, coordY_unitVec] at hc hs
    simp [hc, hs]
  rw [repositionPoint_def, repositionPoint_def, repositionOptShift_def, repositionOptShift_def,
    pointCentroid_rigidMotion, hrot_eq, add_comm (repositionOptAngle C p) ψ₀,
    ← rotateVec_add_angle, rigidMotion_def, rigidMotion_def, rotateVec_add]
  abel_nf

/-- Nonsingular horizontal shear `S(x, y) = (x + y, y)` used for the Erratum 5 affine-invariance
counterexample. -/
def horizShear (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (coordX q + coordY q) (coordY q)

theorem horizShear_def (q : EuclideanSpace ℝ (Fin 2)) :
    horizShear q = planarPoint (coordX q + coordY q) (coordY q) := by rfl

@[simp, grind =]
theorem coordX_horizShear (q : EuclideanSpace ℝ (Fin 2)) :
    coordX (horizShear q) = coordX q + coordY q := by
  rw [horizShear_def, coordX_planarPoint]

@[simp, grind =]
theorem coordY_horizShear (q : EuclideanSpace ℝ (Fin 2)) :
    coordY (horizShear q) = coordY q := by
  rw [horizShear_def, coordY_planarPoint]

/-- `horizShear` is a bijective (nonsingular) linear transformation of `ℝ²`. -/
theorem horizShear_bijective : Function.Bijective horizShear := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ⟨planarPoint (coordX q - coordY q) (coordY q), ?_⟩⟩
  · have hx := congrArg coordX h
    have hy := congrArg coordY h
    simp only [coordX_horizShear, coordY_horizShear] at hx hy
    rw [planarPoint_ext_iff]; exact ⟨by linarith, hy⟩
  · rw [planarPoint_ext_iff]; simp

private def horizShearCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := horizShear
      map_add' := fun u v ↦ by rw [planarPoint_ext_iff]; simp; ring
      map_smul' := fun (c : ℝ) v ↦ by rw [planarPoint_ext_iff]; simp; ring }

private lemma horizShear_unitCircle_tangent_0 :
    tangentVec (horizShear ∘ unitCircle) 0 = planarPoint (2 * Real.pi) (2 * Real.pi) := by
  have hdiff : DifferentiableAt ℝ unitCircle 0 :=
    (contDiff_unitCircle.differentiable (by simp)) 0
  have hd := (horizShearCLM.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
  change deriv (horizShear ∘ unitCircle) 0 = horizShear (deriv unitCircle 0) at hd
  rw [tangentVec_def, hd, ← tangentVec_def, tangentVec_unitCircle 0, planarPoint_ext_iff]
  simp [unitCircleAngle_def]

private lemma horizShear_unitCircle_tangent_quarter :
    tangentVec (horizShear ∘ unitCircle) (1 / 4) = planarPoint (-2 * Real.pi) 0 := by
  have hdiff : DifferentiableAt ℝ unitCircle (1 / 4) :=
    (contDiff_unitCircle.differentiable (by simp)) (1 / 4)
  have hd := (horizShearCLM.hasFDerivAt.comp_hasDerivAt (1 / 4) hdiff.hasDerivAt).deriv
  change deriv (horizShear ∘ unitCircle) (1 / 4) = horizShear (deriv unitCircle (1 / 4)) at hd
  have hpi : unitCircleAngle (1 / 4) = Real.pi := by rw [unitCircleAngle_def]; ring
  rw [tangentVec_def, hd, ← tangentVec_def, tangentVec_unitCircle (1 / 4), hpi, planarPoint_ext_iff]
  simp

/-- **Erratum 5 (speed non-invariance under shear)**: `horizShear ∘ unitCircle` does not have
constant speed (`2π √2` at `t = 0` vs `2π` at `t = 1/4`). -/
theorem horizShear_unitCircle_speed_not_const :
    ‖tangentVec (horizShear ∘ unitCircle) 0‖ ≠
      ‖tangentVec (horizShear ∘ unitCircle) (1 / 4)‖ := by
  rw [horizShear_unitCircle_tangent_0, horizShear_unitCircle_tangent_quarter,
    norm_planarPoint, norm_planarPoint]
  intro heq
  have hsq : (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2 = (-2 * Real.pi) ^ 2 + 0 ^ 2 := by
    have h := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
    exact h
  exact Real.pi_ne_zero (sq_eq_zero_iff.mp (by linarith))

/-- **Erratum 5 (angle non-equivariance under shear)**: `horizShear ∘ unitCircle` does not
shift the tangential angle by a constant even modulo `2π`. -/
theorem horizShear_unitCircle_angle_not_const_shift :
    unitVec (tangentialAngle (horizShear ∘ unitCircle) 0 - tangentialAngle unitCircle 0) ≠
      unitVec (tangentialAngle (horizShear ∘ unitCircle) (1 / 4) -
        tangentialAngle unitCircle (1 / 4)) := by
  have h1 : tangentialAngle unitCircle 0 = Real.pi / 2 := by
    rw [tangentialAngle_def, tangentVec_unitCircle 0, coordY_smul, coordX_smul,
      coordY_unitVec, coordX_unitVec, show unitCircleAngle 0 = Real.pi / 2 by
        rw [unitCircleAngle_def]; ring]
    exact atan2Real_smul_sin_cos Real.two_pi_pos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : tangentialAngle unitCircle (1 / 4) = Real.pi := unitCircle_branch_cut_jump.1
  have h3 : tangentialAngle (horizShear ∘ unitCircle) 0 = Real.pi / 4 := by
    rw [tangentialAngle_def, horizShear_unitCircle_tangent_0, coordY_planarPoint,
      coordX_planarPoint]
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hcos : 2 * Real.pi * √2 * Real.cos (Real.pi / 4) = 2 * Real.pi := by
      calc 2 * Real.pi * √2 * Real.cos (Real.pi / 4)
          = Real.pi * (√2 * √2) := by rw [Real.cos_pi_div_four]; ring
        _ = 2 * Real.pi := by rw [hsq2]; ring
    have hsin : 2 * Real.pi * √2 * Real.sin (Real.pi / 4) = 2 * Real.pi := by
      calc 2 * Real.pi * √2 * Real.sin (Real.pi / 4)
          = Real.pi * (√2 * √2) := by rw [Real.sin_pi_div_four]; ring
        _ = 2 * Real.pi := by rw [hsq2]; ring
    rw [show atan2Real (2 * Real.pi) (2 * Real.pi) =
        atan2Real (2 * Real.pi * √2 * Real.sin (Real.pi / 4))
          (2 * Real.pi * √2 * Real.cos (Real.pi / 4)) by rw [hsin, hcos]]
    exact atan2Real_smul_sin_cos (mul_pos Real.two_pi_pos (Real.sqrt_pos.mpr (by norm_num)))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h4 : tangentialAngle (horizShear ∘ unitCircle) (1 / 4) = Real.pi := by
    rw [tangentialAngle_def, horizShear_unitCircle_tangent_quarter, coordY_planarPoint,
      coordX_planarPoint]
    rw [show (0 : ℝ) = (2 * Real.pi) * Real.sin Real.pi by simp,
      show (-2 * Real.pi : ℝ) = (2 * Real.pi) * Real.cos Real.pi by simp]
    exact atan2Real_smul_sin_cos Real.two_pi_pos ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [h1, h2, h3, h4, sub_self, show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring]
  intro heq
  have hx := congrArg coordX heq
  simp only [coordX_unitVec, Real.cos_neg, Real.cos_pi_div_four, Real.cos_zero] at hx
  have hsq : (√2 / 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [hx]
  have hhalf : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-- **Erratum 5 (rigid repositioning residual under shear)**: on the 4 square/diamond vertices of
`unitCircle`, rigidly repositioning `C` to match `horizShear ∘ C` yields strictly positive residual
for all `(ψ, Δ)`. -/
theorem horizShear_square_reposition_residual_pos :
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![planarPoint 1 0, planarPoint 0 1, planarPoint (-1) 0, planarPoint 0 (-1)]
    ∀ (ψ : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)),
      0 < repositionObjective (horizShear ∘ C) C ψ Δ := by
  intro C ψ Δ
  refine lt_of_lt_of_le ?_ (repositionObjective_optShift_le (horizShear ∘ C) C ψ Δ)
  have hcp : pointCentroid C = 0 := by
    rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid]
    simp [C, Fin.sum_univ_four]
  have hcs : pointCentroid (horizShear ∘ C) = 0 := by
    rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid]
    simp [C, Fin.sum_univ_four]
  have hshift : repositionOptShift (horizShear ∘ C) C = 0 := by
    rw [repositionOptShift_def, hcp, hcs, sub_zero]
  rw [hshift, repositionObjective_def]
  have hterm1 : 0 < ‖repositionPoint (pointCentroid C) 0 ψ (C 1) - (horizShear ∘ C) 1‖ ^ 2 := by
    rw [hcp, repositionPoint_def, zero_add, zero_add, sub_zero]
    have hn1 : ‖rotateVec ψ (C 1)‖ = 1 := by
      rw [norm_rotateVec]; simp [C, norm_planarPoint]
    have hn2 : ‖(horizShear ∘ C) 1‖ = √2 := by
      have hC1 : C 1 = planarPoint 0 1 := by rfl
      rw [Function.comp_apply, hC1, horizShear_def, coordX_planarPoint, coordY_planarPoint,
        norm_planarPoint]
      norm_num
    have htri : √2 - 1 ≤ ‖rotateVec ψ (C 1) - (horizShear ∘ C) 1‖ := by
      have h := norm_sub_norm_le ((horizShear ∘ C) 1) (rotateVec ψ (C 1))
      rwa [norm_sub_rev, hn1, hn2] at h
    have hpos : 0 < √2 - 1 := by
      have : (1 : ℝ) < √2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact sq_pos_of_pos (lt_of_lt_of_le hpos htri)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, Finset.mem_univ 1, hterm1⟩

end Papers.arxiv_2301_04241
