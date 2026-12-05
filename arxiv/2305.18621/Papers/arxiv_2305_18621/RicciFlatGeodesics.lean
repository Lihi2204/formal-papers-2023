/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Yang, Xiao Zhang, "Geodesics on
   metrics of Eguchi-Hanson type", arXiv:2305.18621 (v1), https://arxiv.org/abs/2305.18621v1, DOI:
   https://doi.org/10.1140/epjc/s10052-023-11762-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_18621/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.EllipticIntegralReduction
public import Papers.arxiv_2305_18621.Christoffel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.Order.Interval

/-!
# Geodesics for Constant `θ` on Ricci-Flat Eguchi-Hanson Metrics

This module formalizes the opening of Section 4 ("Geodesics for constant `θ` on Eguchi-Hanson
metrics") of `arXiv:2305.18621v1` (with Lemma 4.2, Theorem 4.1, and Theorem 4.2 continuing in
`RicciFlatSolutions`, `RicciFlatFirstIntegrals`, `RicciFlatTrajectories`, and
`RicciFlatThroughR0`):

1. **Reduced geodesic ODEs and global dichotomy** (`RicciFlatConstThetaODE`,
   `ricciFlat_geodesicODE_const_theta`, `ricciFlat_const_theta_dichotomy`) for constant polar angle
   `θ = θ₁` on `ricciFlatSpace B`.
2. **Auxiliary cubic-angle function `T(x)` (Lemma 4.1)**: derivative, strict anti-monotonicity on
   `[1, ∞)`, asymptotic limit at `+∞`, sharp bounds `-1 < T(x) ≤ 1`, and equality characterization
   `T(x) = 1 ↔ x = 1 ∧ θ = π / 2` (`ricciFlatAuxT`, `ricciFlatAuxT_def`, `ricciFlatAuxT_one`,
   `hasDerivAt_ricciFlatAuxT`, `strictAntiOn_ricciFlatAuxT`, `tendsto_ricciFlatAuxT_atTop`,
   `ricciFlatAuxT_gt_neg_one`, `ricciFlatAuxT_le_one`, `ricciFlatAuxT_eq_one_iff`).

## Source correspondence

* Section 4 of `arXiv:2305.18621v1`: equations `\ref{eq21}`–`\ref{eq24}`, `\ref{eqf1}`, and
  Lemma 4.1 (`\ref{T0-1}`, `\ref{T0-2}`).

## Formalization Notes

* Lemma 4.1 (`\ref{T0-2}`): repaired equality characterization `T(x) = 1 ↔ x = 1 ∧ θ = π / 2`
  (source printed `x = 1 ↔ θ = π / 2`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-! ### Section 4 Opening: Reduced Geodesic ODEs and Global Dichotomy -/

/-- Reduced coordinate geodesic equations on `ricciFlatSpace B` when the polar angle `θ(t) = θ₁`
is constant on `s`. -/
structure RicciFlatConstThetaODE (B θ₁ : ℝ) (r φ ψ : ℝ → ℝ) (s : Set ℝ) : Prop where
  /-- Radial second-order equation for `r''(t)`. -/
  eq21 : ∀ t ∈ s,
    let fr := ricciFlatPotential B (r t)
    let fpr := deriv (ricciFlatPotential B) (r t)
    let r2fp := 2 * r t * fr + r t ^ 2 * fpr
    deriv (deriv r) t - (fpr / (2 * fr)) * deriv r t ^ 2 -
      (fr / 4) * (r t * sin θ₁ ^ 2 + (r2fp / 2) * cos θ₁ ^ 2) * deriv φ t ^ 2 -
      (fr * r2fp / 4) * cos θ₁ * deriv φ t * deriv ψ t -
      (fr * r2fp / 8) * deriv ψ t ^ 2 = 0
  /-- Polar-angle compatibility relation obtained from the `θ`-geodesic equation by dividing out
  `sin θ₁ ≠ 0`. -/
  eq22 : ∀ t ∈ s,
    ricciFlatPotential B (r t) * deriv φ t * deriv ψ t +
      (ricciFlatPotential B (r t) - 1) * cos θ₁ * deriv φ t ^ 2 = 0
  /-- Azimuthal second-order equation for `φ''(t)`. -/
  eq23 : ∀ t ∈ s,
    deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t = 0
  /-- Hopf-fiber second-order equation for `ψ''(t)`. -/
  eq24 : ∀ t ∈ s,
    let fr := ricciFlatPotential B (r t)
    let fpr := deriv (ricciFlatPotential B) (r t)
    let r2fp := 2 * r t * fr + r t ^ 2 * fpr
    deriv (deriv ψ) t + (fpr / fr) * cos θ₁ * deriv r t * deriv φ t +
      (r2fp / (r t ^ 2 * fr)) * deriv r t * deriv ψ t = 0

private lemma deriv_const_on_open {s : Set ℝ} (hs : IsOpen s) (θ₁ : ℝ) {θ : ℝ → ℝ}
    (hθ : ∀ t ∈ s, θ t = θ₁) :
    (∀ t ∈ s, deriv θ t = 0) ∧ (∀ t ∈ s, deriv (deriv θ) t = 0) := by
  have hd1 : ∀ t ∈ s, deriv θ t = 0 := fun t ht ↦ by
    have hev : θ =ᶠ[𝓝 t] fun _ ↦ θ₁ :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds ht) fun τ hτ ↦ hθ τ hτ
    rw [hev.deriv_eq, deriv_const]
  refine ⟨hd1, fun t ht ↦ ?_⟩
  have hev2 : deriv θ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds ht) fun τ hτ ↦ hd1 τ hτ
  rw [hev2.deriv_eq, deriv_const]

/-- A geodesic `γ` on `ricciFlatSpace B` over an open set `s` with constant polar coordinate
`θ(t) = θ₁` satisfies the reduced constant-`θ` ODE system `RicciFlatConstThetaODE`. -/
theorem ricciFlat_geodesicODE_const_theta {B θ₁ : ℝ} {γ : ℝ → ricciFlatSpace B} {s : Set ℝ}
    (hs : IsOpen s) (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ s)
    (hθ : ∀ t ∈ s, coordCurveOf γ t 1 = θ₁) :
    RicciFlatConstThetaODE B θ₁
      (fun t ↦ coordCurveOf γ t 0)
      (fun t ↦ coordCurveOf γ t 2)
      (fun t ↦ coordCurveOf γ t 3) s := by
  obtain ⟨_, hode⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
    (contDiffOn_ricciFlatPotential B) hs).mp hγ
  obtain ⟨hdθ, hddθ⟩ := deriv_const_on_open hs θ₁ hθ
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hode.eq_r t ht
    dsimp only at h ⊢
    rw [hθ t ht, hdθ t ht] at h
    linarith
  · have h := hode.eq_theta t ht
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ t).ofWithMetric.2 with ⟨_, hθ0, hθπ, _⟩
    change 0 < (γ t).ofWithMetric.1 1 at hθ0
    change (γ t).ofWithMetric.1 1 < π at hθπ
    rw [← coordCurveOf_apply γ t, hθ t ht] at hθ0 hθπ
    have hsin : sin θ₁ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
    rw [hθ t ht, hdθ t ht, hddθ t ht] at h
    have hmul : sin θ₁ * (ricciFlatPotential B (coordCurveOf γ t 0) *
        deriv (fun τ ↦ coordCurveOf γ τ 2) t * deriv (fun τ ↦ coordCurveOf γ τ 3) t +
        (ricciFlatPotential B (coordCurveOf γ t 0) - 1) * cos θ₁ *
          deriv (fun τ ↦ coordCurveOf γ τ 2) t ^ 2) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsin
  · have h := hode.eq_phi t ht
    rw [hθ t ht, hdθ t ht] at h
    linarith
  · have h := hode.eq_psi t ht
    dsimp only at h ⊢
    rw [hθ t ht, hdθ t ht] at h
    linarith

private lemma sq_mul_deriv_phi_is_const {r φ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) (hr_smooth : ContDiffOn ℝ 2 r s) (hφ_smooth : ContDiffOn ℝ 2 φ s)
    (hr_pos : ∀ t ∈ s, 0 < r t)
    (heq23 : ∀ t ∈ s, deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t = 0) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, r t₁ ^ 2 * deriv φ t₁ = r t₂ ^ 2 * deriv φ t₂ := by
  have hd_fun : ∀ t ∈ s, HasDerivAt (fun τ ↦ r τ ^ 2 * deriv φ τ) 0 t := by
    intro t ht
    have hr_d : DifferentiableAt ℝ r t :=
      (hr_smooth.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)
    have hdφ_d : DifferentiableAt ℝ (deriv φ) t :=
      ((hφ_smooth.deriv_of_isOpen hs (m := 1) le_rfl).contDiffAt
        (hs.mem_nhds ht)).differentiableAt one_ne_zero
    have hsq : HasDerivAt (fun τ ↦ r τ ^ 2) (2 * r t * deriv r t) t := by
      simpa using (hr_d.hasDerivAt.fun_pow 2)
    refine (hsq.mul hdφ_d.hasDerivAt).congr_deriv ?_
    have h23 := heq23 t ht
    have hr0 : r t ≠ 0 := (hr_pos t ht).ne'
    have hrel : 2 * r t * deriv r t * deriv φ t + r t ^ 2 * deriv (deriv φ) t =
        r t ^ 2 * (deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t) := by
      field_simp [hr0]
      ring
    rw [hrel, h23, mul_zero]
  intro t₁ ht₁ t₂ ht₂
  exact hs.is_const_of_deriv_eq_zero hconn
    (fun t ht ↦ (hd_fun t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd_fun t ht).deriv) ht₁ ht₂

/-- Global constant-`θ` geodesic dichotomy: on any open interval `(a, b)`, a geodesic on
`ricciFlatSpace B` with constant `θ = θ₁` satisfies either `φ'(t) = 0` identically on `(a, b)` or
`(f(r(t)) - 1) * cos θ₁ * φ'(t) + f(r(t)) * ψ'(t) = 0` identically on `(a, b)`. -/
theorem ricciFlat_const_theta_dichotomy {B θ₁ a b : ℝ} {γ : ℝ → ricciFlatSpace B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁) :
    (∀ t ∈ Ioo a b, deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0) ∨
      (∀ t ∈ Ioo a b,
        (ricciFlatPotential B (coordCurveOf γ t 0) - 1) * cos θ₁ *
            deriv (fun τ ↦ coordCurveOf γ τ 2) t +
          ricciFlatPotential B (coordCurveOf γ t 0) *
            deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0) := by
  let r : ℝ → ℝ := fun t ↦ coordCurveOf γ t 0
  let φ : ℝ → ℝ := fun t ↦ coordCurveOf γ t 2
  let ψ : ℝ → ℝ := fun t ↦ coordCurveOf γ t 3
  have hred := ricciFlat_geodesicODE_const_theta isOpen_Ioo hγ hθ
  obtain ⟨hc, _⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
    (contDiffOn_ricciFlatPotential B) isOpen_Ioo).mp hγ
  have hr_smooth : ContDiffOn ℝ 2 r (Ioo a b) := by
    change ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0 ∘ coordCurveOf γ) (Ioo a b)
    exact (EuclideanSpace.proj 0).contDiff.comp_contDiffOn hc
  have hφ_smooth : ContDiffOn ℝ 2 φ (Ioo a b) := by
    change ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2 ∘ coordCurveOf γ) (Ioo a b)
    exact (EuclideanSpace.proj 2).contDiff.comp_contDiffOn hc
  have hr_pos : ∀ t ∈ Ioo a b, 0 < r t := fun t _ ↦ by
    have hmem := ((mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ t).ofWithMetric.2).1
    simpa only [r, coordCurveOf_apply] using hmem
  by_cases hall : ∀ t ∈ Ioo a b, deriv φ t = 0
  · exact Or.inl hall
  · right
    push Not at hall
    rcases hall with ⟨t₀, ht₀, hne₀⟩
    intro t ht
    have hconst := sq_mul_deriv_phi_is_const isOpen_Ioo isPreconnected_Ioo
      hr_smooth hφ_smooth hr_pos hred.eq23 t ht t₀ ht₀
    have hdφ_ne : deriv φ t ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hconst
      exact mul_ne_zero (pow_ne_zero 2 (hr_pos t₀ ht₀).ne') hne₀ hconst.symm
    have h22 := hred.eq22 t ht
    have hfac : deriv φ t * ((ricciFlatPotential B (r t) - 1) * cos θ₁ * deriv φ t +
        ricciFlatPotential B (r t) * deriv ψ t) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hdφ_ne

/-! ### Lemma 4.1: Auxiliary Cubic-Angle Function `T(x)` -/

/-- Auxiliary cubic-angle function
`T(x) = x * (27 * sin²θ - 2 * x² - 9) / (2 * (x² + 3)^(3/2))`. -/
def ricciFlatAuxT (θ x : ℝ) : ℝ :=
  x * (27 * sin θ ^ 2 - 2 * x ^ 2 - 9) / (2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ))

/-- Unfolding lemma for `ricciFlatAuxT`. -/
theorem ricciFlatAuxT_def (θ x : ℝ) :
    ricciFlatAuxT θ x =
      x * (27 * sin θ ^ 2 - 2 * x ^ 2 - 9) / (2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ)) :=
  (rfl)

/-- Value of `ricciFlatAuxT θ` at `x = 1`: `T(1) = (27 * sin²θ - 11) / 16`. -/
theorem ricciFlatAuxT_one (θ : ℝ) :
    ricciFlatAuxT θ 1 = (27 * sin θ ^ 2 - 11) / 16 := by
  rw [ricciFlatAuxT_def]
  have h4 : ((1 : ℝ) ^ 2 + 3) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (1 : ℝ) ^ 2 + 3 = (2 : ℝ) ^ 2 by norm_num, ← rpow_natCast (2 : ℝ) 2,
      ← rpow_mul (by positivity)]
    norm_num
  rw [h4]
  ring

/-- Derivative of `ricciFlatAuxT θ` at any `x : ℝ`:
`T'(x) = -27 * ((2 * x² - 3) * sin²θ + 1) / (2 * (x² + 3)^(5/2))`. -/
theorem hasDerivAt_ricciFlatAuxT (θ x : ℝ) :
    HasDerivAt (ricciFlatAuxT θ)
      (-(27 * ((2 * x ^ 2 - 3) * sin θ ^ 2 + 1)) / (2 * (x ^ 2 + 3) ^ (5 / 2 : ℝ))) x := by
  unfold ricciFlatAuxT
  have hpos : 0 < x ^ 2 + 3 := by positivity
  have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 3) (2 * x) x := by
    simpa using ((hasDerivAt_id x).fun_pow 2).add_const 3
  have hnum : HasDerivAt (fun y : ℝ ↦ y * (27 * sin θ ^ 2 - 2 * y ^ 2 - 9))
      (27 * sin θ ^ 2 - 6 * x ^ 2 - 9) x := by
    have hpoly : HasDerivAt (fun y : ℝ ↦ 27 * sin θ ^ 2 - 2 * y ^ 2 - 9) (-4 * x) x := by
      refine (((hasDerivAt_const x (27 * sin θ ^ 2)).sub
        (((hasDerivAt_id x).fun_pow 2).const_mul 2)).sub_const 9).congr_deriv ?_
      simp only [id_eq]
      ring
    refine ((hasDerivAt_id x).mul hpoly).congr_deriv ?_
    simp only [id_eq]
    ring
  have hden : HasDerivAt (fun y : ℝ ↦ 2 * (y ^ 2 + 3) ^ (3 / 2 : ℝ))
      (6 * x * (x ^ 2 + 3) ^ (1 / 2 : ℝ)) x := by
    refine ((hx2.rpow_const (Or.inl hpos.ne')).const_mul 2).congr_deriv ?_
    have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [hexp]
    ring
  have hden_ne : 2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr_deriv ?_
  have hp32 : (x ^ 2 + 3) ^ (3 / 2 : ℝ) = (x ^ 2 + 3) * (x ^ 2 + 3) ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hpos, rpow_one]
  have hp52 : (x ^ 2 + 3) ^ (5 / 2 : ℝ) = (x ^ 2 + 3) ^ 2 * (x ^ 2 + 3) ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, rpow_add hpos, rpow_natCast]
  have hp12_ne : (x ^ 2 + 3) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  rw [hp32, hp52]
  field_simp [hpos.ne', hp12_ne]
  ring

/-- `ricciFlatAuxT θ` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_ricciFlatAuxT (θ : ℝ) : StrictAntiOn (ricciFlatAuxT θ) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (fun x _ ↦ (hasDerivAt_ricciFlatAuxT θ x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_ricciFlatAuxT θ x).deriv]
  have hx2 : 1 < x ^ 2 := by nlinarith [mem_Ioi.mp hx]
  have htrig : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hnum_pos : 0 < 27 * ((2 * x ^ 2 - 3) * sin θ ^ 2 + 1) := by
    have heq : (2 * x ^ 2 - 3) * sin θ ^ 2 + 1 = 2 * (x ^ 2 - 1) * sin θ ^ 2 + cos θ ^ 2 := by
      linarith
    have hprod : 0 < (x ^ 2 - 1) * (sin θ ^ 2 + cos θ ^ 2) := mul_pos (by linarith) (by linarith)
    have hsin_nn : 0 ≤ (x ^ 2 - 1) * sin θ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hcos_nn : 0 ≤ cos θ ^ 2 := sq_nonneg _
    have hsum : 0 < 2 * (x ^ 2 - 1) * sin θ ^ 2 + cos θ ^ 2 := by
      rcases eq_or_lt_of_le hcos_nn with hc0 | hcpos
      · have hs1 : sin θ ^ 2 = 1 := by linarith
        rw [← hc0, add_zero, hs1]
        linarith
      · linarith
    linarith
  have hden_pos : 0 < 2 * (x ^ 2 + 3) ^ (5 / 2 : ℝ) := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos

/-- Asymptotic limit `lim_{x → ∞} T(x) = -1`. -/
theorem tendsto_ricciFlatAuxT_atTop (θ : ℝ) :
    Tendsto (ricciFlatAuxT θ) atTop (𝓝 (-1)) := by
  have hev : ricciFlatAuxT θ =ᶠ[atTop] fun x : ℝ ↦
      ((27 * sin θ ^ 2 - 9) * (x ^ 2)⁻¹ - 2) / (2 * (1 + 3 * (x ^ 2)⁻¹) ^ (3 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [ricciFlatAuxT_def]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have hsplit : x ^ 2 + 3 = x ^ 2 * (1 + 3 * (x ^ 2)⁻¹) := by
      field_simp [hx.ne']
    have hrpow : (x ^ 2 + 3) ^ (3 / 2 : ℝ) = x ^ 3 * (1 + 3 * (x ^ 2)⁻¹) ^ (3 / 2 : ℝ) := by
      rw [hsplit, mul_rpow hx2.le (by positivity)]
      have hx3 : (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
        rw [← rpow_natCast x 2, ← rpow_mul hx.le, ← rpow_natCast x 3]
        norm_num
      rw [hx3]
    rw [hrpow]
    have hden_ne : (1 + 3 * (x ^ 2)⁻¹) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hx.ne', hden_ne]
    ring
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hnum : Tendsto (fun x : ℝ ↦ (27 * sin θ ^ 2 - 9) * (x ^ 2)⁻¹ - 2) atTop (𝓝 (-2)) := by
    simpa using (hinv.const_mul (27 * sin θ ^ 2 - 9)).sub_const 2
  have hden : Tendsto (fun x : ℝ ↦ 2 * (1 + 3 * (x ^ 2)⁻¹) ^ (3 / 2 : ℝ)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + 3 * (x ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using (hinv.const_mul 3).const_add 1
    simpa using (h1.rpow_const (Or.inl one_ne_zero)).const_mul 2
  have hdiv := hnum.div hden two_ne_zero
  simpa [Pi.div_def] using hdiv

/-- Strict lower bound `-1 < T(x)` for all `x ≥ 1`. -/
theorem ricciFlatAuxT_gt_neg_one (θ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    -1 < ricciFlatAuxT θ x := by
  rw [ricciFlatAuxT_def, lt_div_iff₀ (by positivity)]
  have hx_pos : 0 < x := by linarith
  have hle : x * (2 * x ^ 2 + 9 - 27 * sin θ ^ 2) ≤ x * (2 * x ^ 2 + 9) := by
    nlinarith [sq_nonneg (sin θ)]
  have hlt : x * (2 * x ^ 2 + 9) < 2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ) := by
    have ha_pos : 0 < x * (2 * x ^ 2 + 9) := by positivity
    have hb_pos : 0 < 2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ) := by positivity
    have hsq : (2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (x ^ 2 + 3) ^ 3 := by
      rw [mul_pow, ← rpow_natCast ((x ^ 2 + 3) ^ (3 / 2 : ℝ)) 2,
        ← rpow_mul (by positivity), ← rpow_natCast (x ^ 2 + 3) 3]
      norm_num
    have hdiff : (x * (2 * x ^ 2 + 9)) ^ 2 < (2 * (x ^ 2 + 3) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg x]
    nlinarith
  linarith

/-- Upper bound `T(x) ≤ 1` for all `x ≥ 1`. -/
theorem ricciFlatAuxT_le_one (θ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ricciFlatAuxT θ x ≤ 1 := by
  calc
    ricciFlatAuxT θ x ≤ ricciFlatAuxT θ 1 :=
      (strictAntiOn_ricciFlatAuxT θ).antitoneOn Set.self_mem_Ici hx hx
    _ = (27 * sin θ ^ 2 - 11) / 16 := ricciFlatAuxT_one θ
    _ ≤ 1 := by nlinarith [sin_sq_le_one θ]

/-- Repaired equality characterization for `ricciFlatAuxT`: for `θ ∈ (0, π)` and `x ≥ 1`,
`T(x) = 1 ↔ x = 1 ∧ θ = π / 2`. -/
theorem ricciFlatAuxT_eq_one_iff {θ x : ℝ} (hθ : θ ∈ Ioo 0 π) (hx : 1 ≤ x) :
    ricciFlatAuxT θ x = 1 ↔ x = 1 ∧ θ = π / 2 := by
  constructor
  · intro heq
    have hx1 : x = 1 := by
      by_contra hne
      have hgt : 1 < x := lt_of_le_of_ne hx (Ne.symm hne)
      have hlt : ricciFlatAuxT θ x < ricciFlatAuxT θ 1 :=
        strictAntiOn_ricciFlatAuxT θ Set.self_mem_Ici hx hgt
      linarith [ricciFlatAuxT_le_one θ le_rfl]
    subst hx1
    rw [ricciFlatAuxT_one] at heq
    have hsin2 : sin θ ^ 2 = 1 := by linarith
    have hcos0 : cos θ = 0 := by
      have : cos θ ^ 2 = 0 := by linarith [sin_sq_add_cos_sq θ]
      exact sq_eq_zero_iff.mp this
    refine ⟨rfl, ?_⟩
    exact strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩
      (hcos0.trans cos_pi_div_two.symm)
  · rintro ⟨rfl, rfl⟩
    rw [ricciFlatAuxT_one, sin_pi_div_two]
    norm_num

end Papers.arxiv_2305_18621
