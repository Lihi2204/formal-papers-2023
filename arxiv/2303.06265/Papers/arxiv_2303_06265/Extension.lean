module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v1 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Papers.arxiv_2303_06265.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2303_06265.SmoothMax

/-!
# Global Convex Extension of Local $C^{1,1}$ and $C^k$ Convex Functions (`arXiv:2303.06265v1`)

This file proves that a convex function defined on an open ball $B^n(0, R) \subset \mathbb{R}^n$
of class $C^{1,1}_{\mathrm{loc}}$ (or $C^k$, $k \in \mathbb{N} \cup \{\infty\}$) agrees on every
strictly smaller closed ball $\overline{B}^n(0, r)$ ($0 < r < R$) with a globally convex function
on $\mathbb{R}^n$ of class $C^{1,1}(\mathbb{R}^n)$ (respectively $C^k(\mathbb{R}^n)$).

Following Section 6 of Azagra–Cappello–Hajłasz (`arXiv:2303.06265v1`), the extension is constructed
by choosing $\rho \in (r, R)$ and a quadratic barrier $q(x) = a\|x\|^2 - b$ ($a > 0$) lying strictly
below $h - 1$ on $\overline{B}^n(0, r)$ and strictly above $h + 1$ on the sphere of radius $\rho$,
and gluing $h$ with $q$ via the smooth maximum $\mathcal{M}(h(x), q(x))$ inside
$\overline{B}^n(0, \rho)$ and $q(x)$ outside.

## Main declarations

* `Papers.arxiv_2303_06265.exists_convex_isC11On_univ_eqOn_closedBall`: global
  $C^{1,1}(\mathbb{R}^n)$ convex extension agreeing on `Metric.closedBall 0 r` with a local
  $C^{1,1}_{\mathrm{loc}}$ convex function on `Metric.ball 0 R` ($0 < r < R$).
* `Papers.arxiv_2303_06265.exists_convex_contDiff_univ_eqOn_closedBall`: global
  $C^k(\mathbb{R}^n)$ convex extension ($k \in \mathbb{N} \cup \{\infty\}$) agreeing on
  `Metric.closedBall 0 r` with a local $C^k$ convex function on `Metric.ball 0 R` ($0 < r < R$).

## Source correspondence

Formalized from `main.tex` (`arXiv:2303.06265v1`), Section 6:

* Proposition `\label{T17}` (lines 771–815):
  `Papers.arxiv_2303_06265.exists_convex_isC11On_univ_eqOn_closedBall`.
* Remark following Proposition `\label{T17}` (line 782):
  `Papers.arxiv_2303_06265.exists_convex_contDiff_univ_eqOn_closedBall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Filter Metric Set Topology
open scoped NNReal

/-! ### Private quadratic barrier and gluing helpers -/

private lemma convexOn_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ a * ‖x‖ ^ 2 - b) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  have hnorm : ‖c • x + d • y‖ ≤ c * ‖x‖ + d * ‖y‖ := by
    calc ‖c • x + d • y‖
        ≤ ‖c • x‖ + ‖d • y‖ := norm_add_le _ _
      _ = c * ‖x‖ + d * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hc, abs_of_nonneg hd]
  have hsq1 : ‖c • x + d • y‖ ^ 2 ≤ (c * ‖x‖ + d * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : c * ‖x‖ ^ 2 + d * ‖y‖ ^ 2 - (c * ‖x‖ + d * ‖y‖) ^ 2 =
      c * d * (‖x‖ - ‖y‖) ^ 2 := by
    linear_combination -(c * ‖x‖ ^ 2 + d * ‖y‖ ^ 2) * hcd
  have hsq2 : (c * ‖x‖ + d * ‖y‖) ^ 2 ≤ c * ‖x‖ ^ 2 + d * ‖y‖ ^ 2 := by
    have hnn : 0 ≤ c * d * (‖x‖ - ‖y‖) ^ 2 :=
      mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
    linarith
  have hmul : a * ‖c • x + d • y‖ ^ 2 ≤ a * (c * ‖x‖ ^ 2 + d * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hsq1.trans hsq2) ha
  simp only [smul_eq_mul]
  have hrhs : c * (a * ‖x‖ ^ 2 - b) + d * (a * ‖y‖ ^ 2 - b) =
      a * (c * ‖x‖ ^ 2 + d * ‖y‖ ^ 2) - b := by
    linear_combination -b * hcd
  linarith

private lemma contDiff_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ∞) (a b : ℝ) :
    ContDiff ℝ k (fun x : E ↦ a * ‖x‖ ^ 2 - b) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const

private lemma isC11On_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsC11On Set.univ (fun x : E ↦ a * ‖x‖ ^ 2 - b) := by
  have hfd : ∀ x : E,
      fderiv ℝ (fun y : E ↦ a * ‖y‖ ^ 2 - b) x = (2 * a) • innerSL ℝ x := fun x ↦ by
    have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h1 : HasFDerivAt (fun y : E ↦ a * ‖y‖ ^ 2 - b) (a • ((2 : ℝ) • innerSL ℝ x)) x :=
      (hsq.const_mul a).sub_const b
    have h2 : a • ((2 : ℝ) • innerSL ℝ x) = (2 * a) • innerSL ℝ x := by
      rw [smul_smul, mul_comm]
    rw [h2] at h1
    exact h1.fderiv
  let L : ℝ≥0 := ⟨2 * a, by positivity⟩
  refine isC11On_iff.mpr ⟨isOpen_univ, (contDiff_quad 1 a b).contDiffOn, L, ?_⟩
  rw [lipschitzOnWith_univ]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (fderiv ℝ (fun y : E ↦ a * ‖y‖ ^ 2 - b) x)
    (fderiv ℝ (fun y : E ↦ a * ‖y‖ ^ 2 - b) y) ≤ (2 * a) * dist x y
  rw [dist_eq_norm, dist_eq_norm, hfd x, hfd y, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
  have hle : ‖innerSL ℝ (x - y)‖ ≤ ‖x - y‖ := by
    calc ‖innerSL ℝ (x - y)‖
        ≤ ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (norm_innerSL_le (𝕜 := ℝ)) (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma isC11LocOn_univ_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U₁ U₂ : Set E} {f : E → ℝ}
    (hcov : ∀ x : E, x ∈ U₁ ∨ x ∈ U₂)
    (h₁ : IsC11LocOn U₁ f) (h₂ : IsC11LocOn U₂ f) :
    IsC11LocOn Set.univ f := by
  refine isC11LocOn_iff.mpr ⟨isOpen_univ, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rcases hcov x with hx | hx
    · exact (h₁.contDiffOn.contDiffAt (h₁.isOpen.mem_nhds hx)).contDiffWithinAt
    · exact (h₂.contDiffOn.contDiffAt (h₂.isOpen.mem_nhds hx)).contDiffWithinAt
  · rcases hcov x with hx | hx
    · rcases (isC11LocOn_iff.mp h₁).2.2 x hx with ⟨r, hr, _, L, hL⟩
      exact ⟨r, hr, Set.subset_univ _, L, hL⟩
    · rcases (isC11LocOn_iff.mp h₂).2.2 x hx with ⟨r, hr, _, L, hL⟩
      exact ⟨r, hr, Set.subset_univ _, L, hL⟩

private lemma convexOn_univ_of_gluing_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H q : E → ℝ} {ρ ε : ℝ} (hε : 0 < ε)
    (hH_ball : ConvexOn ℝ (Metric.ball 0 (ρ + ε)) H)
    (hq_conv : ConvexOn ℝ Set.univ q)
    (hq_le : ∀ x : E, q x ≤ H x)
    (hH_eq : ∀ x : E, ρ - ε < ‖x‖ → H x = q x) :
    ConvexOn ℝ Set.univ H := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hd1 : d = 1 := by linarith
    subst hd1
    simp
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hc1 : c = 1 := by linarith
    subst hc1
    simp
  set t : ℝ := d
  have hc_eq : c = 1 - t := by linarith
  rw [hc_eq]
  have ht0 : 0 < t := hd_pos
  have ht1 : t < 1 := by linarith
  have h1t : 0 < 1 - t := by linarith
  let γ : ℝ → E := fun s ↦ (1 - s) • x + s • y
  change H (γ t) ≤ (1 - t) * H x + t * H y
  by_cases hz : ρ ≤ ‖γ t‖
  · rw [hH_eq (γ t) (by linarith)]
    have hq_ineq := hq_conv.2 (Set.mem_univ x) (Set.mem_univ y) h1t.le ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hq_ineq
    exact hq_ineq.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hq_le x) h1t.le)
      (mul_le_mul_of_nonneg_left (hq_le y) ht0.le))
  push Not at hz
  have hγ_cont : Continuous (fun s : ℝ ↦ ‖γ s‖) := by
    dsimp only [γ]
    fun_prop
  have hu_ex : ∃ u : ℝ, 0 ≤ u ∧ u < t ∧ ‖γ u‖ < ρ + ε ∧
      t * H (γ u) ≤ (t - u) * H x + u * H (γ t) := by
    by_cases hx : ‖x‖ < ρ + ε
    · refine ⟨0, le_rfl, ht0, ?_, ?_⟩
      · simpa [γ] using hx
      · simp [γ]
    · push Not at hx
      have hmem : ρ ∈ Set.Icc ‖γ t‖ ‖γ 0‖ := ⟨hz.le, by simpa [γ] using (by linarith : ρ ≤ ‖x‖)⟩
      obtain ⟨u, hu_mem, hγu_norm⟩ :=
        intermediate_value_Icc' ht0.le hγ_cont.continuousOn hmem
      have hu_lt : u < t := lt_of_le_of_ne hu_mem.2 fun hEq ↦ by
        rw [hEq] at hγu_norm
        linarith
      have hγu_comb : γ u = ((t - u) / t) • x + (u / t) • γ t := by
        dsimp only [γ]
        rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        congr 1
        · congr 1; field_simp [ht0.ne']; ring
        · congr 1; field_simp [ht0.ne']
      have hq_u := hq_conv.2 (Set.mem_univ x) (Set.mem_univ (γ t))
        (div_nonneg (sub_nonneg.mpr hu_mem.2) ht0.le)
        (div_nonneg hu_mem.1 ht0.le)
        (by field_simp [ht0.ne']; ring)
      simp only [smul_eq_mul] at hq_u
      rw [← hγu_comb, ← hH_eq (γ u) (by linarith)] at hq_u
      have hH_u : H (γ u) ≤ ((t - u) / t) * H x + (u / t) * H (γ t) :=
        hq_u.trans (add_le_add
          (mul_le_mul_of_nonneg_left (hq_le x) (div_nonneg (sub_nonneg.mpr hu_mem.2) ht0.le))
          (mul_le_mul_of_nonneg_left (hq_le (γ t)) (div_nonneg hu_mem.1 ht0.le)))
      have hmul := mul_le_mul_of_nonneg_left hH_u ht0.le
      have hrhs : t * (((t - u) / t) * H x + (u / t) * H (γ t)) =
          (t - u) * H x + u * H (γ t) := by
        field_simp [ht0.ne']
      exact ⟨u, hu_mem.1, hu_lt, by linarith, by linarith⟩
  have hv_ex : ∃ v : ℝ, t < v ∧ v ≤ 1 ∧ ‖γ v‖ < ρ + ε ∧
      (1 - t) * H (γ v) ≤ (1 - v) * H (γ t) + (v - t) * H y := by
    by_cases hy : ‖y‖ < ρ + ε
    · refine ⟨1, ht1, le_rfl, ?_, ?_⟩
      · simpa [γ] using hy
      · simp [γ]
    · push Not at hy
      have hmem : ρ ∈ Set.Icc ‖γ t‖ ‖γ 1‖ := ⟨hz.le, by simpa [γ] using (by linarith : ρ ≤ ‖y‖)⟩
      obtain ⟨v, hv_mem, hγv_norm⟩ :=
        intermediate_value_Icc ht1.le hγ_cont.continuousOn hmem
      have hv_gt : t < v := lt_of_le_of_ne hv_mem.1 fun hEq ↦ by
        rw [← hEq] at hγv_norm
        linarith
      have hγv_comb : γ v = ((1 - v) / (1 - t)) • γ t + ((v - t) / (1 - t)) • y := by
        dsimp only [γ]
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        congr 1
        · congr 1; field_simp [h1t.ne']
        · congr 1; field_simp [h1t.ne']; ring
      have hq_v := hq_conv.2 (Set.mem_univ (γ t)) (Set.mem_univ y)
        (div_nonneg (sub_nonneg.mpr hv_mem.2) h1t.le)
        (div_nonneg (sub_nonneg.mpr hv_mem.1) h1t.le)
        (by field_simp [h1t.ne']; ring)
      simp only [smul_eq_mul] at hq_v
      rw [← hγv_comb, ← hH_eq (γ v) (by linarith)] at hq_v
      have hH_v : H (γ v) ≤ ((1 - v) / (1 - t)) * H (γ t) + ((v - t) / (1 - t)) * H y :=
        hq_v.trans (add_le_add
          (mul_le_mul_of_nonneg_left (hq_le (γ t))
            (div_nonneg (sub_nonneg.mpr hv_mem.2) h1t.le))
          (mul_le_mul_of_nonneg_left (hq_le y)
            (div_nonneg (sub_nonneg.mpr hv_mem.1) h1t.le)))
      have hmul := mul_le_mul_of_nonneg_left hH_v h1t.le
      have hrhs : (1 - t) * (((1 - v) / (1 - t)) * H (γ t) + ((v - t) / (1 - t)) * H y) =
          (1 - v) * H (γ t) + (v - t) * H y := by
        field_simp [h1t.ne']
      exact ⟨v, hv_gt, hv_mem.2, by linarith, by linarith⟩
  obtain ⟨u, _, hu_lt, hu_ball, h1⟩ := hu_ex
  obtain ⟨v, hv_gt, _, hv_ball, h2⟩ := hv_ex
  have hvu : 0 < v - u := by linarith
  have hγt_comb : γ t = ((v - t) / (v - u)) • γ u + ((t - u) / (v - u)) • γ v := by
    dsimp only [γ]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul]
    congr 1
    · congr 1; field_simp [hvu.ne']; ring
    · congr 1; field_simp [hvu.ne']; ring
  have h3 : H (γ t) ≤ ((v - t) / (v - u)) * H (γ u) + ((t - u) / (v - u)) * H (γ v) := by
    have hconv := hH_ball.2
      (mem_ball_zero_iff.mpr hu_ball)
      (mem_ball_zero_iff.mpr hv_ball)
      (div_nonneg (sub_nonneg.mpr hv_gt.le) hvu.le)
      (div_nonneg (sub_nonneg.mpr hu_lt.le) hvu.le)
      (by field_simp [hvu.ne']; ring)
    simp only [smul_eq_mul] at hconv
    rwa [← hγt_comb] at hconv
  have hD : 0 < (v - u) * t * (1 - t) := by positivity
  have h3' : (v - u) * t * (1 - t) * H (γ t) ≤
      (v - t) * (1 - t) * (t * H (γ u)) + (t - u) * t * ((1 - t) * H (γ v)) := by
    have hmul := mul_le_mul_of_nonneg_left h3 hD.le
    have hrhs : (v - u) * t * (1 - t) *
        (((v - t) / (v - u)) * H (γ u) + ((t - u) / (v - u)) * H (γ v)) =
        (v - t) * (1 - t) * (t * H (γ u)) + (t - u) * t * ((1 - t) * H (γ v)) := by
      field_simp [hvu.ne']
    linarith
  have h1' : (v - t) * (1 - t) * (t * H (γ u)) ≤
      (v - t) * (1 - t) * ((t - u) * H x + u * H (γ t)) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hv_gt.le) h1t.le)
  have h2' : (t - u) * t * ((1 - t) * H (γ v)) ≤
      (t - u) * t * ((1 - v) * H (γ t) + (v - t) * H y) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr hu_lt.le) ht0.le)
  have hid :
      (v - u) * t * (1 - t) * H (γ t) -
        ((v - t) * (1 - t) * ((t - u) * H x + u * H (γ t)) +
          (t - u) * t * ((1 - v) * H (γ t) + (v - t) * H y)) =
      (v - t) * (t - u) * H (γ t) -
        (v - t) * (t - u) * ((1 - t) * H x + t * H y) := by
    ring
  have hcomb : (v - t) * (t - u) * H (γ t) ≤
      (v - t) * (t - u) * ((1 - t) * H x + t * H y) := by
    linarith
  exact le_of_mul_le_mul_left hcomb (mul_pos (sub_pos.mpr hv_gt) (sub_pos.mpr hu_lt))

private lemma exists_convex_gluing_quad {n : ℕ} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conv : ConvexOn ℝ (Metric.ball 0 R) h)
    (hh_cont : ContinuousOn h (Metric.ball 0 R)) :
    ∃ (H : EuclideanSpace ℝ (Fin n) → ℝ) (a b ρ ε : ℝ),
      0 < a ∧ r < ρ ∧ 0 < ε ∧ ρ + ε < R ∧
      ConvexOn ℝ Set.univ H ∧
      (∀ x ∈ Metric.closedBall 0 r, H x = h x) ∧
      (∀ x ∈ Metric.ball 0 (ρ + ε), H x = smoothMaxInf (h x) (a * ‖x‖ ^ 2 - b)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ρ - ε < ‖x‖ → H x = a * ‖x‖ ^ 2 - b) := by
  let ρ : ℝ := (r + R) / 2
  have hrρ : r < ρ := by dsimp only [ρ]; linarith
  have hρR : ρ < R := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := hr.trans hrρ
  have hKρ : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    isCompact_closedBall 0 ρ
  have hKρ_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hρ_pos.le⟩
  have hKρ_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hρR
  obtain ⟨x_min, _, hmin⟩ := hKρ.exists_isMinOn hKρ_ne (hh_cont.mono hKρ_sub)
  obtain ⟨x_max, hx_max, hmax⟩ := hKρ.exists_isMaxOn hKρ_ne (hh_cont.mono hKρ_sub)
  let m : ℝ := h x_min
  let M : ℝ := h x_max
  have hmM : m ≤ M := hmin hx_max
  have hden_pos : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
  let a : ℝ := (M - m + 4) / (ρ ^ 2 - r ^ 2)
  have ha_pos : 0 < a := div_pos (by linarith) hden_pos
  let b : ℝ := a * r ^ 2 - (m - 2)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a * ‖x‖ ^ 2 - b
  have hq_lt_h_ball : ∀ x ∈ Metric.closedBall 0 r, q x + 1 ≤ h x := fun x hx ↦ by
    have hx_norm : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
    have hx_sq : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have hmx : m ≤ h x := hmin (Metric.closedBall_subset_closedBall hrρ.le hx)
    have ha_sq : a * ‖x‖ ^ 2 ≤ a * r ^ 2 := mul_le_mul_of_nonneg_left hx_sq ha_pos.le
    dsimp only [q, b]
    linarith
  have hh_lt_q_sphere : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = ρ → h x + 1 < q x := fun x hx ↦ by
    have hxM : h x ≤ M := hmax (mem_closedBall_zero_iff.mpr hx.le)
    have hq_eq : q x = M + 2 := by
      dsimp only [q, b, a]
      rw [hx]
      field_simp [hden_pos.ne']
      ring
    linarith
  let δ₀ : ℝ := min (ρ - r) (R - ρ) / 2
  have hδ₀_pos : 0 < δ₀ :=
    div_pos (lt_min (sub_pos.mpr hrρ) (sub_pos.mpr hρR)) zero_lt_two
  have hδ₀_hi : ρ + δ₀ < R := by
    have hle : min (ρ - r) (R - ρ) ≤ R - ρ := min_le_right _ _
    dsimp only [δ₀]
    linarith
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | ρ - δ₀ ≤ ‖x‖ ∧ ‖x‖ ≤ ρ + δ₀}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_sub_cb : A ⊆ Metric.closedBall 0 (ρ + δ₀) := fun x hx ↦
    mem_closedBall_zero_iff.mpr hx.2
  have hA_sub_ball : A ⊆ Metric.ball 0 R :=
    hA_sub_cb.trans (Metric.closedBall_subset_ball hδ₀_hi)
  have hA_comp : IsCompact A :=
    (isCompact_closedBall 0 (ρ + δ₀)).of_isClosed_subset hA_closed hA_sub_cb
  have hq_cont : Continuous q := (contDiff_quad 1 a b).continuous
  let K : Set (EuclideanSpace ℝ (Fin n)) := A ∩ (fun x ↦ q x - (h x + 1)) ⁻¹' Set.Iic 0
  have hK_closed : IsClosed K := by
    have hdiff_cont : ContinuousOn (fun x ↦ q x - (h x + 1)) A :=
      hq_cont.continuousOn.sub ((hh_cont.mono hA_sub_ball).add continuousOn_const)
    exact hdiff_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic
  have hK_comp : IsCompact K :=
    hA_comp.of_isClosed_subset hK_closed Set.inter_subset_left
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ρ + ε < R ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ρ - ε < ‖x‖ → ‖x‖ < ρ + ε → h x + 1 ≤ q x := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀min⟩ :=
        hK_comp.exists_isMinOn hKne ((continuous_norm.sub continuous_const).abs.continuousOn)
      have hx₀_ne : ‖x₀‖ ≠ ρ := fun hEq ↦ by
        have hlt := hh_lt_q_sphere x₀ hEq
        have hle : q x₀ - (h x₀ + 1) ≤ 0 := hx₀K.2
        linarith
      have hd_pos : 0 < |‖x₀‖ - ρ| := abs_pos.mpr (sub_ne_zero.mpr hx₀_ne)
      refine ⟨min δ₀ |‖x₀‖ - ρ|, lt_min hδ₀_pos hd_pos,
        by linarith [min_le_left δ₀ |‖x₀‖ - ρ|], fun x hx1 hx2 ↦ ?_⟩
      have hxA : x ∈ A := ⟨by linarith [min_le_left δ₀ |‖x₀‖ - ρ|],
        by linarith [min_le_left δ₀ |‖x₀‖ - ρ|]⟩
      by_contra hnot
      push Not at hnot
      have hxK : x ∈ K := ⟨hxA, by change q x - (h x + 1) ≤ 0; linarith⟩
      have hle : |‖x₀‖ - ρ| ≤ |‖x‖ - ρ| := hx₀min hxK
      have hlt : |‖x‖ - ρ| < |‖x₀‖ - ρ| := abs_lt.mpr
        ⟨by linarith [min_le_right δ₀ |‖x₀‖ - ρ|], by linarith [min_le_right δ₀ |‖x₀‖ - ρ|]⟩
      linarith
    · refine ⟨δ₀, hδ₀_pos, hδ₀_hi, fun x hx1 hx2 ↦ ?_⟩
      have hxA : x ∈ A := ⟨hx1.le, hx2.le⟩
      by_contra hnot
      push Not at hnot
      exact hKne ⟨x, hxA, by change q x - (h x + 1) ≤ 0; linarith⟩
  obtain ⟨ε, hε_pos, hρεR, hann⟩ := hε_ex
  let H : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if ‖x‖ ≤ ρ then smoothMaxInf (h x) (q x) else q x
  have hH_r : ∀ x ∈ Metric.closedBall 0 r, H x = h x := fun x hx ↦ by
    have hxρ : ‖x‖ ≤ ρ := (mem_closedBall_zero_iff.mp hx).trans hrρ.le
    dsimp only [H]
    rw [ite_eq_left hxρ]
    exact smoothMaxInf_eq_left_of_le (hq_lt_h_ball x hx)
  have hH_ball_eq : ∀ x ∈ Metric.ball 0 (ρ + ε), H x = smoothMaxInf (h x) (q x) := fun x hx ↦ by
    have hx_lt : ‖x‖ < ρ + ε := mem_ball_zero_iff.mp hx
    dsimp only [H]
    split_ifs with hxρ
    · rfl
    · push Not at hxρ
      exact (smoothMaxInf_eq_right_of_le (hann x (by linarith) hx_lt)).symm
  have hH_out_eq : ∀ x : EuclideanSpace ℝ (Fin n), ρ - ε < ‖x‖ → H x = q x := fun x hx ↦ by
    dsimp only [H]
    split_ifs with hxρ
    · exact smoothMaxInf_eq_right_of_le (hann x hx (by linarith))
    · rfl
  have hq_le_H : ∀ x : EuclideanSpace ℝ (Fin n), q x ≤ H x := fun x ↦ by
    dsimp only [H]
    split_ifs
    · exact (le_max_right (h x) (q x)).trans (max_le_smoothMaxInf (h x) (q x))
    · exact le_rfl
  have hM_conv : ConvexOn ℝ (Metric.ball 0 (ρ + ε)) (fun x ↦ smoothMaxInf (h x) (q x)) :=
    convexOn_smoothMaxInf_comp
      (hh_conv.subset (Metric.ball_subset_ball hρεR.le) (convex_ball 0 (ρ + ε)))
      ((convexOn_quad ha_pos.le b).subset (Set.subset_univ _) (convex_ball 0 (ρ + ε)))
  have hH_ball_conv : ConvexOn ℝ (Metric.ball 0 (ρ + ε)) H := by
    refine ⟨convex_ball 0 (ρ + ε), fun x hx y hy c d hc hd hcd ↦ ?_⟩
    rw [hH_ball_eq _ (convex_ball 0 (ρ + ε) hx hy hc hd hcd), hH_ball_eq x hx, hH_ball_eq y hy]
    exact hM_conv.2 hx hy hc hd hcd
  have hH_conv : ConvexOn ℝ Set.univ H :=
    convexOn_univ_of_gluing_ball hε_pos hH_ball_conv (convexOn_quad ha_pos.le b) hq_le_H hH_out_eq
  exact ⟨H, a, b, ρ, ε, ha_pos, hrρ, hε_pos, hρεR, hH_conv, hH_r, hH_ball_eq, hH_out_eq⟩

/-! ### Global convex extensions -/

/-- Every convex $C^{1,1}_{\mathrm{loc}}$ function `h` on `Metric.ball 0 R` in
`EuclideanSpace ℝ (Fin n)` agrees on `Metric.closedBall 0 r` (`0 < r < R`) with a globally convex
$C^{1,1}$ function `H` on `Set.univ`. -/
theorem exists_convex_isC11On_univ_eqOn_closedBall {n : ℕ} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conv : ConvexOn ℝ (Metric.ball 0 R) h)
    (hh_c11 : IsC11LocOn (Metric.ball 0 R) h) :
    ∃ H : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ H ∧ IsC11On Set.univ H ∧
      ∀ x ∈ Metric.closedBall 0 r, H x = h x := by
  obtain ⟨H, a, b, ρ, ε, ha, _, hε, hρεR, hH_conv, hH_r, hH_ball_eq, hH_out_eq⟩ :=
    exists_convex_gluing_quad hr hrR hh_conv hh_c11.continuousOn
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a * ‖x‖ ^ 2 - b
  have hq_c11 : IsC11On Set.univ q := isC11On_quad ha.le b
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (ρ + ε)
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := {x | ρ - ε < ‖x‖}
  have hh_U₁ : IsC11LocOn U₁ h := hh_c11.mono Metric.isOpen_ball (Metric.ball_subset_ball hρεR.le)
  have hq_U₁ : IsC11LocOn U₁ q := hq_c11.isC11LocOn.mono Metric.isOpen_ball (Set.subset_univ _)
  have hM_U₁ : IsC11LocOn U₁ (fun x ↦ smoothMaxInf (h x) (q x)) :=
    isC11LocOn_iff.mpr
      ⟨Metric.isOpen_ball,
        contDiffOn_smoothMaxInf_comp hh_U₁.contDiffOn hq_U₁.contDiffOn,
        exists_lipschitzOnWith_fderiv_smoothMaxInf_comp Metric.isOpen_ball
          hh_U₁.contDiffOn hq_U₁.contDiffOn
          (isC11LocOn_iff.mp hh_U₁).2.2 (isC11LocOn_iff.mp hq_U₁).2.2⟩
  have hH_U₁ : IsC11LocOn U₁ H := hM_U₁.congr fun x hx ↦ (hH_ball_eq x hx).symm
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
  have hH_U₂ : IsC11LocOn U₂ H :=
    (hq_c11.isC11LocOn.mono hU₂_open (Set.subset_univ _)).congr fun x hx ↦ (hH_out_eq x hx).symm
  have hH_loc : IsC11LocOn Set.univ H :=
    isC11LocOn_univ_of_cover
      (fun x ↦ by
        by_cases hx : ‖x‖ < ρ + ε
        · exact Or.inl (mem_ball_zero_iff.mpr hx)
        · exact Or.inr (by change ρ - ε < ‖x‖; linarith))
      hH_U₁ hH_U₂
  have hH_c11 : IsC11On Set.univ H :=
    isC11On_univ_of_eq_outside_closedBall (R := ρ) hH_loc hq_c11
      fun x hx ↦ hH_out_eq x (by linarith)
  exact ⟨H, hH_conv, hH_c11, hH_r⟩

/-- Every convex $C^k$ function `h` ($k \in \mathbb{N} \cup \{\infty\}$) on `Metric.ball 0 R` in
`EuclideanSpace ℝ (Fin n)` agrees on `Metric.closedBall 0 r` (`0 < r < R`) with a globally convex
$C^k$ function `H` on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_convex_contDiff_univ_eqOn_closedBall {n : ℕ} {k : ℕ∞} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conv : ConvexOn ℝ (Metric.ball 0 R) h)
    (hh_cd : ContDiffOn ℝ k h (Metric.ball 0 R)) :
    ∃ H : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ H ∧ ContDiff ℝ k H ∧
      ∀ x ∈ Metric.closedBall 0 r, H x = h x := by
  obtain ⟨H, a, b, ρ, ε, _, _, hε, hρεR, hH_conv, hH_r, hH_ball_eq, hH_out_eq⟩ :=
    exists_convex_gluing_quad hr hrR hh_conv hh_cd.continuousOn
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a * ‖x‖ ^ 2 - b
  have hq_cd : ContDiff ℝ k q := contDiff_quad k a b
  have hM_cd : ContDiffOn ℝ k (fun x ↦ smoothMaxInf (h x) (q x)) (Metric.ball 0 (ρ + ε)) :=
    contDiffOn_smoothMaxInf_comp (hh_cd.mono (Metric.ball_subset_ball hρεR.le)) hq_cd.contDiffOn
  have hU₂_open : IsOpen {x : EuclideanSpace ℝ (Fin n) | ρ - ε < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hH_cd : ContDiff ℝ k H := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < ρ + ε
    · have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ + ε) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)
      exact (hM_cd.contDiffAt hmem).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem hH_ball_eq)
    · have hmem : {y : EuclideanSpace ℝ (Fin n) | ρ - ε < ‖y‖} ∈ 𝓝 x :=
        hU₂_open.mem_nhds (by change ρ - ε < ‖x‖; linarith)
      exact hq_cd.contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem hH_out_eq)
  exact ⟨H, hH_conv, hH_cd, hH_r⟩

end Papers.arxiv_2303_06265
