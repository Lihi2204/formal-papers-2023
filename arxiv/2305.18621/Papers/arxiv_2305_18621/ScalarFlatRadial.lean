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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar-Flat Radial and Polar Geodesic Reductions (Subsections 3.1–3.2)

This module formalizes Subsections 3.1 and 3.2 of `arXiv:2305.18621v1` for scalar-flat metrics of
Eguchi-Hanson type:

1. **Constant `(θ, φ, ψ)`** (`\ref{subsec1}`): the reduced radial ODE (`\ref{k11}`) and the
   closed-form geodesic trajectory `t(r)` (`\ref{thm3-1}`) passing through the removable
   singularity `r₀`, expressed in terms of `legendreE` and `legendreF`.
2. **Constant `(φ, ψ)`** (`\ref{subsec2}`): the reduced radial-polar ODE system (`\ref{eq001}`,
   `\ref{eq002}`) and the closed-form trajectories `t(r)` and `θ(r)` (`\ref{thm3-2}`) passing
   through `r₀` for all limiting polar velocities `θ₀ ∈ ℝ` (including `θ₀ = 0`).

## Main declarations

* `Papers.arxiv_2305_18621.scalarFlat_geodesicODE_const_theta_phi_psi`: characterization of
  geodesics with constant `(θ, φ, ψ)` via the reduced radial ODE `\ref{k11}`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_theta_phi_psi`: closed-form solution for
  purely radial scalar-flat geodesics passing through `r₀`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesicODE_const_phi_psi`: characterization of geodesics
  with constant `(φ, ψ)` via the reduced `(r, θ)` ODE system `\ref{eq001}`–`\ref{eq002}`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_phi_psi`: closed-form solution for
  constant-`(φ, ψ)` scalar-flat geodesics passing through `r₀`.

## Source correspondence

* Subsection 3.1 of `arXiv:2305.18621v1`: `\ref{k11}` and `\ref{thm3-1}`.
* Subsection 3.2 of `arXiv:2305.18621v1`: `\ref{eq001}`, `\ref{eq002}`, and `\ref{thm3-2}`.

## Formalization Notes

* In `\ref{thm3-1}` (`main.tex:263`), the boundary condition prints `(1 / √f) (dr/dt) → r₁`
  alongside `dt/dr = ε / (r₁ √f)`, which requires `r₁ > 0` and `(1 / √f) |dr/dt| → r₁` when
  `ε = -1`.
* In `\ref{thm3-2}` (`main.tex:301` and `328`), the inequality `r₁ > r₀ θ₀ / 2` requires
  `r₁ > r₀ |θ₀| / 2` when `θ₀ < 0`, and the conserved angular momentum `dθ/dt = r₀² θ₀ / r²`
  carries no `ε` factor.
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-! ### Internal Calculus and Coordinate Helpers -/

private lemma contDiffOn_coord_proj {c : ℝ → CoordSpace} {s : Set ℝ}
    (hc : ContDiffOn ℝ 2 c s) (i : Fin 4) :
    ContDiffOn ℝ 2 (fun t ↦ c t i) s := by
  change ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i ∘ c) s
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hc

private lemma contDiffOn_coordCurveOf_of_components {f : ℝ → ℝ} {hf : ContDiffOn ℝ ∞ f (Ioi 0)}
    {γ : ℝ → EguchiHansonSpace f hf} {s : Set ℝ}
    (h0 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) s)
    (h1 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) s)
    (h2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) s)
    (h3 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) s) :
    ContDiffOn ℝ 2 (coordCurveOf γ) s := by
  have hsum : coordCurveOf γ = fun t ↦
      coordCurveOf γ t 0 • coordBasis 0 + coordCurveOf γ t 1 • coordBasis 1 +
        coordCurveOf γ t 2 • coordBasis 2 + coordCurveOf γ t 3 • coordBasis 3 := by
    funext t
    ext i
    fin_cases i <;> simp [coordBasis_apply]
  rw [hsum]
  exact (((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add
    (h2.smul contDiffOn_const)).add (h3.smul contDiffOn_const)

private lemma deriv_eq_zero_of_eq_const_Ioo {u : ℝ → ℝ} {a b c₀ t : ℝ}
    (hu : ∀ τ ∈ Ioo a b, u τ = c₀) (ht : t ∈ Ioo a b) :
    deriv u t = 0 := by
  have hev : u =ᶠ[𝓝 t] fun _ ↦ c₀ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦ hu τ hτ
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_deriv_eq_zero_of_eq_const_Ioo {u : ℝ → ℝ} {a b c₀ t : ℝ}
    (hu : ∀ τ ∈ Ioo a b, u τ = c₀) (ht : t ∈ Ioo a b) :
    deriv (deriv u) t = 0 :=
  deriv_eq_zero_of_eq_const_Ioo (fun _ hτ ↦ deriv_eq_zero_of_eq_const_Ioo hu hτ) ht

private lemma eq_const_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) {t t' : ℝ}
    (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    g t = g t' :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ ↦ (hg τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hg τ hτ).deriv) ht ht'

private lemma differentiableAt_of_contDiffOn_two_Ioo {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ u t :=
  (hu.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)

private lemma differentiableAt_deriv_of_contDiffOn_two_Ioo {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ (deriv u) t :=
  ((hu.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).contDiffAt
    (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero

private lemma sq_mul_deriv_const_of_ode {r u : ℝ → ℝ} {a b : ℝ}
    (hr : ContDiffOn ℝ 2 r (Ioo a b)) (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (hr_pos : ∀ t ∈ Ioo a b, 0 < r t)
    (hode : ∀ t ∈ Ioo a b, deriv (deriv u) t + (2 / r t) * deriv r t * deriv u t = 0)
    {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    r t ^ 2 * deriv u t = r t' ^ 2 * deriv u t' := by
  have hr2_deriv : ∀ τ ∈ Ioo a b,
      HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ := by
    intro τ hτ
    have hdr := (differentiableAt_of_contDiffOn_two_Ioo hr hτ).hasDerivAt
    exact (hdr.fun_pow 2).congr_deriv (by ring)
  refine isOpen_Ioo.is_const_of_deriv_eq_zero
    (f := fun s ↦ r s ^ 2 * deriv u s) isPreconnected_Ioo ?_ ?_ ht ht'
  · intro τ hτ
    have hddu := (differentiableAt_deriv_of_contDiffOn_two_Ioo hu hτ).hasDerivAt
    exact ((hr2_deriv τ hτ).mul hddu).differentiableAt.differentiableWithinAt
  · intro τ hτ
    have hddu := (differentiableAt_deriv_of_contDiffOn_two_Ioo hu hτ).hasDerivAt
    have hd : HasDerivAt (fun s ↦ r s ^ 2 * deriv u s) 0 τ := by
      refine ((hr2_deriv τ hτ).mul hddu).congr_deriv ?_
      have hr0 : r τ ≠ 0 := (hr_pos τ hτ).ne'
      have h1 := hode τ hτ
      have h2 : r τ ^ 2 * deriv (deriv u) τ = -2 * r τ * deriv r τ * deriv u τ := by
        have hmul := congrArg (r τ * ·) h1
        field_simp [hr0] at hmul
        have hmul2 := congrArg (r τ * ·) hmul
        linarith
      linarith
    exact hd.deriv

private lemma nhdsWithin_Ioo_neBot {a b t₁ : ℝ} (hab : a < b) (ht₁ : t₁ ∈ Icc a b) :
    (𝓝[Ioo a b] t₁).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
  exact ht₁

private lemma scalarFlatRadius_lt_of_pos_of_potential_pos {n : ℕ} (hn : 2 ≤ n) {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hf : 0 < scalarFlatPotential n B r) :
    scalarFlatRadius n B < r := by
  rw [scalarFlatPotential_eq_factorized hn hB.le hr.ne'] at hf
  have hden : 0 < r ^ 4 := pow_pos hr 4
  have hfac2 : 0 < r ^ 2 + √(((n : ℝ) - 1) * B) := by positivity
  have hnum : 0 < (r ^ 2 - scalarFlatRadius n B ^ 2) * (r ^ 2 + √(((n : ℝ) - 1) * B)) :=
    (div_pos_iff_of_pos_right hden).mp hf
  have hsq : scalarFlatRadius n B ^ 2 < r ^ 2 :=
    sub_pos.mp (pos_of_mul_pos_left hnum hfac2.le)
  have hr0 := scalarFlatRadius_pos hn hB
  nlinarith

private lemma sqrt_mul_pred_eq_mul_scalarFlatRadius_sq {n : ℕ} (hn : 2 ≤ n) {B : ℝ}
    (hB : 0 ≤ B) :
    √(((n : ℝ) - 1) * B) = ((n : ℝ) - 1) * scalarFlatRadius n B ^ 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [scalarFlatRadius_sq hn hB]
  have heq : ((n : ℝ) - 1) * B = ((n : ℝ) - 1) ^ 2 * (B / ((n : ℝ) - 1)) := by
    field_simp [hn1.ne']
  rw [heq, sqrt_mul (sq_nonneg _), sqrt_sq hn1.le]

private lemma scalarFlat_quartic_eq_expanded {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) (r : ℝ) :
    (r ^ 2 - scalarFlatRadius n B ^ 2) * (r ^ 2 + ((n : ℝ) - 1) * scalarFlatRadius n B ^ 2) =
      r ^ 4 + ((n : ℝ) - 2) * scalarFlatRadius n B ^ 2 * r ^ 2 - B := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hB_eq : ((n : ℝ) - 1) * scalarFlatRadius n B ^ 4 = B := by
    rw [scalarFlatRadius_pow_four hn hB]
    field_simp [hn1.ne']
  calc
    (r ^ 2 - scalarFlatRadius n B ^ 2) * (r ^ 2 + ((n : ℝ) - 1) * scalarFlatRadius n B ^ 2)
      = r ^ 4 + ((n : ℝ) - 2) * scalarFlatRadius n B ^ 2 * r ^ 2 -
          ((n : ℝ) - 1) * scalarFlatRadius n B ^ 4 := by ring
    _ = r ^ 4 + ((n : ℝ) - 2) * scalarFlatRadius n B ^ 2 * r ^ 2 - B := by rw [hB_eq]

/-! ### Subsection 3.1: Geodesics for Constant `θ`, `φ`, `ψ` -/

/-- For a curve `γ : ℝ → scalarFlatSpace n B` on `(a, b)` with constant angular coordinates
`(θ, φ, ψ) = (θ₁, φ₁, ψ₁)`, `γ` is a geodesic on `(a, b)` if and only if `r` is `C²` on `(a, b)`
and satisfies the reduced radial equation `r'' - (f'(r) / (2 f(r))) (r')² = 0`. -/
theorem scalarFlat_geodesicODE_const_theta_phi_psi (n : ℕ) (B : ℝ) {a b θ₁ φ₁ ψ₁ : ℝ}
    {γ : ℝ → scalarFlatSpace n B}
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) (Ioo a b) ∧
      ∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let f := scalarFlatPotential n B
        deriv (deriv r) t - (deriv f (r t) / (2 * f (r t))) * deriv r t ^ 2 = 0 := by
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo]
  have hdθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 1) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hddθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 1) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hdφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hφ ht
  have hddφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 2) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hφ ht
  have hdψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hψ ht
  have hddψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 3) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hψ ht
  constructor
  · rintro ⟨hc, hode⟩
    refine ⟨contDiffOn_coord_proj hc 0, fun t ht ↦ ?_⟩
    have h0 := hode.eq_r t ht
    dsimp only at h0 ⊢
    rw [hdθ t ht, hdφ t ht, hdψ t ht] at h0
    linarith
  · rintro ⟨hr_c2, heq_r⟩
    have hθ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hθ t ht
    have hφ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hφ t ht
    have hψ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hψ t ht
    refine ⟨contDiffOn_coordCurveOf_of_components hr_c2 hθ_c2 hφ_c2 hψ_c2,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := heq_r t ht
      dsimp only at h0 ⊢
      rw [hdθ t ht, hdφ t ht, hdψ t ht]
      linarith
    · rw [hddθ t ht, hdθ t ht, hdφ t ht, hdψ t ht]
      ring
    · rw [hddφ t ht, hdθ t ht, hdφ t ht, hdψ t ht]
      ring
    · dsimp only
      rw [hddψ t ht, hdθ t ht, hdφ t ht, hdψ t ht]
      ring

/-- Closed-form trajectory for purely radial scalar-flat Eguchi-Hanson-type geodesics on `(a, b)`
with constant angular coordinates `(θ, φ, ψ) = (θ₁, φ₁, ψ₁)`, strictly positive limiting speed
`|r'| / √f → r₁ > 0`, radial monotonicity sign `ε ∈ {1, -1}`, and boundary time `t₁ ∈ [a, b]` as
`r → r₀`: `t(r)` is expressed in terms of `legendreE` and `legendreF`. -/
theorem scalarFlat_geodesic_const_theta_phi_psi {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {r₁ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ} (hr₁ : 0 < r₁) (hε : ε = 1 ∨ ε = -1)
    (hab : a < b) (ht₁ : t₁ ∈ Icc a b) {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁) (𝓝 (scalarFlatRadius n B)))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential n B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁) (𝓝 r₁)) :
    ∀ t ∈ Ioo a b,
      let r₀ := scalarFlatRadius n B
      let rt := coordCurveOf γ t 0
      let α := arcsin √(1 - r₀ ^ 2 / rt ^ 2)
      let k := √(1 - 1 / (n : ℝ))
      t = t₁ + (ε / r₁) *
        (√(rt ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * rt ^ 2 - B) / rt -
          √(n : ℝ) * r₀ * TauCeti.Real.legendreE α k +
          (r₀ / √(n : ℝ)) * TauCeti.Real.legendreF α k) := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  let r₀ := scalarFlatRadius n B
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hr_c2, heq_r⟩ := (scalarFlat_geodesicODE_const_theta_phi_psi n B hθ hφ hψ).mp hγ
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ ∧ 0 < f (r τ) ∧ r₀ < r τ := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hr_pos, _, _, hf_pos⟩
    have hr_pos' : 0 < r τ := by simpa only [r, coordCurveOf_apply] using hr_pos
    have hf_pos' : 0 < f (r τ) := by simpa only [r, f, coordCurveOf_apply] using hf_pos
    exact ⟨hr_pos', hf_pos', scalarFlatRadius_lt_of_pos_of_potential_pos hn hB hr_pos' hf_pos'⟩
  -- Step 1: First integral `(r'(τ))² / f(r(τ)) = r₁²`.
  let E : ℝ → ℝ := fun τ ↦ deriv r τ ^ 2 / f (r τ)
  have hE_deriv : ∀ τ ∈ Ioo a b, HasDerivAt E 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, hf_pos, _⟩
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hddr_at := (differentiableAt_deriv_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hdf_at : HasDerivAt f (deriv f (r τ)) (r τ) :=
      (hasDerivAt_scalarFlatPotential n B hr_pos.ne').congr_deriv
        (deriv_scalarFlatPotential n B hr_pos.ne').symm
    have hdf_comp : HasDerivAt (fun s ↦ f (r s)) (deriv f (r τ) * deriv r τ) τ :=
      hdf_at.comp τ hdr_at
    have hnum : HasDerivAt (fun s ↦ deriv r s ^ 2) (2 * deriv r τ * deriv (deriv r) τ) τ :=
      (hddr_at.fun_pow 2).congr_deriv (by ring)
    refine (hnum.div hdf_comp hf_pos.ne').congr_deriv ?_
    have hr_ode := heq_r τ hτ
    dsimp only at hr_ode
    have hddr_eq : deriv (deriv r) τ = (deriv f (r τ) / (2 * f (r τ))) * deriv r τ ^ 2 := by
      linarith
    rw [hddr_eq]
    have hf_ne : f (r τ) ≠ 0 := hf_pos.ne'
    field_simp [hf_ne]
    ring
  have hE_eq : ∀ τ ∈ Ioo a b, E τ = r₁ ^ 2 := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b, E s = E τ := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hE_deriv hs hτ
    have hlim_E : Tendsto E (𝓝[Ioo a b] t₁) (𝓝 (r₁ ^ 2)) := by
      have h1 : Tendsto (fun s ↦ (|deriv r s| / √(f (r s))) ^ 2) (𝓝[Ioo a b] t₁) (𝓝 (r₁ ^ 2)) :=
        hdr_lim.pow 2
      refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
      rw [div_pow, sq_abs, sq_sqrt (hdom s hs).2.1.le]
    have hlim_const : Tendsto E (𝓝[Ioo a b] t₁) (𝓝 (E τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hlim_E
  -- Step 2: Cubic root parameters `a_u > b_u > c_u` and radial velocity formula.
  let a_u : ℝ := r₀ ^ 2
  let b_u : ℝ := 0
  let c_u : ℝ := -(((n : ℝ) - 1) * r₀ ^ 2)
  let k : ℝ := √(1 - 1 / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hb_lt_a : b_u < a_u := sq_pos_of_pos hr₀_pos
  have hc_lt_b : c_u < b_u := neg_lt_zero.mpr (mul_pos hn1_pos (sq_pos_of_pos hr₀_pos))
  have hac_eq : a_u - c_u = (n : ℝ) * r₀ ^ 2 := by dsimp only [a_u, c_u]; ring
  have hsac_eq : √(a_u - c_u) = √(n : ℝ) * r₀ := by
    rw [hac_eq, sqrt_mul hn_pos.le, sqrt_sq hr₀_pos.le]
  have hk_sq : k ^ 2 = (b_u - c_u) / (a_u - c_u) := by
    have hk_arg_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
      have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
      linarith
    dsimp only [k, a_u, b_u, c_u]
    rw [sq_sqrt hk_arg_nn]
    field_simp [hn_pos.ne', hr₀_pos.ne']
    ring
  have hk_lt_one : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (sub_pos.mpr (hc_lt_b.trans hb_lt_a))]
    linarith
  have hcubic_eq : ∀ τ ∈ Ioo a b,
      √((r τ ^ 2 - a_u) * (r τ ^ 2 - b_u) * (r τ ^ 2 - c_u)) =
        r τ ^ 3 * (ε * deriv r τ) / r₁ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, hf_pos, _⟩
    have hf_fac := scalarFlatPotential_eq_factorized hn hB.le hr_pos.ne' (r := r τ)
    rw [sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le] at hf_fac
    have hac_prod : (r τ ^ 2 - a_u) * (r τ ^ 2 - c_u) = r τ ^ 4 * f (r τ) := by
      dsimp only [a_u, c_u, r₀, f]
      rw [hf_fac]
      field_simp [hr_pos.ne']
      ring
    have hdr_sq : deriv r τ ^ 2 = r₁ ^ 2 * f (r τ) := by
      have hE_τ := hE_eq τ hτ
      dsimp only [E] at hE_τ
      rwa [div_eq_iff hf_pos.ne'] at hE_τ
    have hprod_eq : (r τ ^ 2 - a_u) * (r τ ^ 2 - b_u) * (r τ ^ 2 - c_u) =
        (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
      calc
        (r τ ^ 2 - a_u) * (r τ ^ 2 - b_u) * (r τ ^ 2 - c_u)
          = ((r τ ^ 2 - a_u) * (r τ ^ 2 - c_u)) * r τ ^ 2 := by dsimp only [b_u]; ring
        _ = r τ ^ 4 * f (r τ) * r τ ^ 2 := by rw [hac_prod]
        _ = r τ ^ 6 * deriv r τ ^ 2 / r₁ ^ 2 := by
          rw [hdr_sq]
          field_simp [hr₁.ne']
        _ = (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
          have h2 : (ε * deriv r τ) ^ 2 = deriv r τ ^ 2 := by rw [mul_pow, hε_sq, one_mul]
          rw [div_pow, mul_pow, h2]
          ring
    have hrhs_pos : 0 < r τ ^ 3 * (ε * deriv r τ) / r₁ :=
      div_pos (mul_pos (pow_pos hr_pos 3) (hε_dr τ hτ)) hr₁
    rw [hprod_eq, sqrt_sq hrhs_pos.le]
  -- Step 3: Differentiate the explicit elliptic-integral primitive along `u(τ) = r(τ)²`.
  let G : ℝ → ℝ := fun τ ↦ τ - (ε / (2 * r₁)) * ellipticCubicPrim2 a_u b_u c_u k (r τ ^ 2)
  have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, _, _⟩
    have hu_gt : a_u < r τ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hr_pos])
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp2 := (hasDerivAt_ellipticCubicPrim2 hu_gt hb_lt_a hc_lt_b hk_sq).comp τ hu_at
    refine ((hasDerivAt_id τ).sub (hp2.const_mul (ε / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_eq τ hτ]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    have hε_ne : ε ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, zero_mul])
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hr₁_ne : r₁ ≠ 0 := hr₁.ne'
    field_simp [hdr_ne, hε_ne, hr_ne, hr₁_ne]
    linarith [hε_sq]
  -- Step 4: Evaluate the constant `G = t₁` via the boundary limit at `t₁`.
  intro t ht
  have hu_tendsto : Tendsto (fun τ ↦ r τ ^ 2) (𝓝[Ioo a b] t₁) (𝓝[Ici a_u] a_u) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.pow 2) ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    exact mem_Ici.mpr (pow_le_pow_left₀ hr₀_pos.le (hdom τ hτ).2.2.le 2)
  have hp2_lim : Tendsto (fun τ ↦ ellipticCubicPrim2 a_u b_u c_u k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim2 hb_lt_a c_u hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht' := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim2_self] at ht'
  have hG_eq : G t = t₁ := by
    have hconst : ∀ s ∈ Ioo a b, G s = G t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hG_deriv hs ht
    have hlim1 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 t₁) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub
        (hp2_lim.const_mul (ε / (2 * r₁)))
    have hlim2 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 (G t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  -- Step 5: Rewrite `ellipticCubicPrim2` into the paper's radial trajectory formula.
  rcases hdom t ht with ⟨hrt_pos, _, _⟩
  have hamp_eq : ellipticAmplitude (r t ^ 2) a_u b_u = arcsin √(1 - r₀ ^ 2 / r t ^ 2) := by
    rw [ellipticAmplitude_def]
    congr 2
    dsimp only [a_u, b_u]
    field_simp [hrt_pos.ne']
    ring
  have hrad_num : (r t ^ 2 - a_u) * (r t ^ 2 - c_u) =
      r t ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * r t ^ 2 - B := by
    dsimp only [a_u, c_u, r₀]
    rw [sub_neg_eq_add]
    exact scalarFlat_quartic_eq_expanded hn hB.le (r t)
  have hrad_den : √(r t ^ 2 - b_u) = r t := by
    dsimp only [b_u]
    rw [sub_zero, sqrt_sq hrt_pos.le]
  have hsn_ne : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
  dsimp only
  have ht_expr : t = t₁ + (ε / (2 * r₁)) * ellipticCubicPrim2 a_u b_u c_u k (r t ^ 2) := by
    dsimp only [G] at hG_eq; linarith
  refine ht_expr.trans ?_
  rw [ellipticCubicPrim2_def, hamp_eq, hrad_num, hrad_den, hsac_eq]
  dsimp only [a_u, r₀, r, k]
  field_simp [hr₁.ne', hr₀_pos.ne', hsn_ne, hrt_pos.ne']

/-! ### Subsection 3.2: Geodesics for Constant `φ`, `ψ` -/

/-- For a curve `γ : ℝ → scalarFlatSpace n B` on `(a, b)` with constant azimuthal and Hopf fiber
angles `(φ, ψ) = (φ₁, ψ₁)`, `γ` is a geodesic on `(a, b)` if and only if `r` and `θ` are `C²` on
`(a, b)` and satisfy the reduced second-order system
`r'' - (f'(r) / (2 f(r))) (r')² - (r f(r) / 4) (θ')² = 0` and `θ'' + (2 / r) r' θ' = 0`. -/
theorem scalarFlat_geodesicODE_const_phi_psi (n : ℕ) (B : ℝ) {a b φ₁ ψ₁ : ℝ}
    {γ : ℝ → scalarFlatSpace n B}
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) (Ioo a b) ∧
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) (Ioo a b) ∧
      (∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let θ := fun τ ↦ coordCurveOf γ τ 1
        let f := scalarFlatPotential n B
        deriv (deriv r) t - (deriv f (r t) / (2 * f (r t))) * deriv r t ^ 2 -
          (r t * f (r t) / 4) * deriv θ t ^ 2 = 0) ∧
      (∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let θ := fun τ ↦ coordCurveOf γ τ 1
        deriv (deriv θ) t + (2 / r t) * deriv r t * deriv θ t = 0) := by
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo]
  have hdφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hφ ht
  have hddφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 2) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hφ ht
  have hdψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hψ ht
  have hddψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 3) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hψ ht
  constructor
  · rintro ⟨hc, hode⟩
    refine ⟨contDiffOn_coord_proj hc 0, contDiffOn_coord_proj hc 1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := hode.eq_r t ht
      dsimp only at h0 ⊢
      rw [hdφ t ht, hdψ t ht] at h0
      linarith
    · have h1 := hode.eq_theta t ht
      dsimp only at h1 ⊢
      rw [hdφ t ht, hdψ t ht] at h1
      linarith
  · rintro ⟨hr_c2, hθ_c2, heq_r, heq_θ⟩
    have hφ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hφ t ht
    have hψ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hψ t ht
    refine ⟨contDiffOn_coordCurveOf_of_components hr_c2 hθ_c2 hφ_c2 hψ_c2,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := heq_r t ht
      dsimp only at h0 ⊢
      rw [hdφ t ht, hdψ t ht]
      linarith
    · have h1 := heq_θ t ht
      dsimp only at h1 ⊢
      rw [hdφ t ht, hdψ t ht]
      linarith
    · rw [hddφ t ht, hdφ t ht, hdψ t ht]
      ring
    · dsimp only
      rw [hddψ t ht, hdφ t ht, hdψ t ht]
      ring

/-- Closed-form trajectory solution for scalar-flat Eguchi-Hanson-type geodesics on `(a, b)` with
constant azimuthal and Hopf fiber coordinates `(φ, ψ) = (φ₁, ψ₁)`, repaired parameter condition
`r₁ > r₀ * |θ₀| / 2` (valid for all `θ₀ : ℝ`, including `θ₀ = 0`), strict radial monotonicity
sign `ε ∈ {1, -1}`, and limiting values at `t₁ ∈ [a, b]` along `(a, b)` as `r → r₀`: `t` and
`θ(t)` are given in terms of `legendreE` and `legendreF`. -/
theorem scalarFlat_geodesic_const_phi_psi {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {r₁ θ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hr₁ : scalarFlatRadius n B * |θ₀| / 2 < r₁)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁) (𝓝 (scalarFlatRadius n B)))
    (hθ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo a b] t₁) (𝓝 θ₁))
    (hdθ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo a b] t₁) (𝓝 θ₀))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential n B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 √(r₁ ^ 2 - scalarFlatRadius n B ^ 2 * θ₀ ^ 2 / 4))) :
    ∀ t ∈ Ioo a b,
      let r₀ := scalarFlatRadius n B
      let rt := coordCurveOf γ t 0
      let α := arcsin √((4 * r₁ ^ 2 * rt ^ 2 - 4 * r₀ ^ 2 * r₁ ^ 2) /
        (4 * r₁ ^ 2 * rt ^ 2 - r₀ ^ 4 * θ₀ ^ 2))
      let k := √(1 - 1 / (n : ℝ) + r₀ ^ 2 * θ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2))
      t = t₁ + (ε / r₁) *
        (2 * r₁ * √(rt ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * rt ^ 2 - B) /
            √(4 * r₁ ^ 2 * rt ^ 2 - r₀ ^ 4 * θ₀ ^ 2) -
          √(n : ℝ) * r₀ * TauCeti.Real.legendreE α k +
          (r₀ / √(n : ℝ)) * TauCeti.Real.legendreF α k) ∧
      coordCurveOf γ t 1 = θ₁ +
        (ε * r₀ * θ₀ / (√(n : ℝ) * r₁)) * TauCeti.Real.legendreF α k := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  let r₀ := scalarFlatRadius n B
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let θ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 1
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ r₀ * |θ₀| / 2 := by positivity
    linarith
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hr_c2, hθ_c2, heq_r, heq_θ⟩ :=
    (scalarFlat_geodesicODE_const_phi_psi n B hφ hψ).mp hγ
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ ∧ 0 < f (r τ) ∧ r₀ < r τ := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hr_pos, _, _, hf_pos⟩
    have hr_pos' : 0 < r τ := by simpa only [r, coordCurveOf_apply] using hr_pos
    have hf_pos' : 0 < f (r τ) := by simpa only [r, f, coordCurveOf_apply] using hf_pos
    exact ⟨hr_pos', hf_pos', scalarFlatRadius_lt_of_pos_of_potential_pos hn hB hr_pos' hf_pos'⟩
  -- Step 1: First integral `r(τ)² * θ'(τ) = r₀² * θ₀`.
  have hθ_first_int : ∀ τ ∈ Ioo a b, r τ ^ 2 * deriv θ τ = r₀ ^ 2 * θ₀ := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b, r s ^ 2 * deriv θ s = r τ ^ 2 * deriv θ τ := fun s hs ↦
      sq_mul_deriv_const_of_ode hr_c2 hθ_c2 (fun s hs ↦ (hdom s hs).1) heq_θ hs hτ
    have hlim1 : Tendsto (fun s ↦ r s ^ 2 * deriv θ s) (𝓝[Ioo a b] t₁) (𝓝 (r₀ ^ 2 * θ₀)) :=
      (hr_lim.pow 2).mul hdθ_lim
    have hlim2 : Tendsto (fun s ↦ r s ^ 2 * deriv θ s) (𝓝[Ioo a b] t₁)
        (𝓝 (r τ ^ 2 * deriv θ τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  have hdθ_eq : ∀ τ ∈ Ioo a b, deriv θ τ = r₀ ^ 2 * θ₀ / r τ ^ 2 := by
    intro τ hτ
    rw [eq_div_iff (pow_ne_zero 2 (hdom τ hτ).1.ne'), mul_comm]
    exact hθ_first_int τ hτ
  -- Step 2: Energy first integral `(r'(τ))² / f(r(τ)) + r₀⁴ * θ₀² / (4 * r(τ)²) = r₁²`.
  have hr₁_sq_sub_pos : 0 < r₁ ^ 2 - r₀ ^ 2 * θ₀ ^ 2 / 4 := by
    have habs : r₀ * |θ₀| / 2 < r₁ := hr₁
    have hnn : 0 ≤ r₀ * |θ₀| / 2 := by positivity
    have hsq : (r₀ * |θ₀| / 2) ^ 2 < r₁ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg hnn, abs_of_pos hr₁_pos])
    have habs_sq : (r₀ * |θ₀| / 2) ^ 2 = r₀ ^ 2 * θ₀ ^ 2 / 4 := by
      rw [div_pow, mul_pow, sq_abs]
      ring
    linarith
  let E : ℝ → ℝ := fun τ ↦ deriv r τ ^ 2 / f (r τ) + r₀ ^ 4 * θ₀ ^ 2 / (4 * r τ ^ 2)
  have hE_deriv : ∀ τ ∈ Ioo a b, HasDerivAt E 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, hf_pos, _⟩
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hddr_at := (differentiableAt_deriv_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hdf_at : HasDerivAt f (deriv f (r τ)) (r τ) :=
      (hasDerivAt_scalarFlatPotential n B hr_pos.ne').congr_deriv
        (deriv_scalarFlatPotential n B hr_pos.ne').symm
    have hdf_comp : HasDerivAt (fun s ↦ f (r s)) (deriv f (r τ) * deriv r τ) τ :=
      hdf_at.comp τ hdr_at
    have hnum1 : HasDerivAt (fun s ↦ deriv r s ^ 2) (2 * deriv r τ * deriv (deriv r) τ) τ :=
      (hddr_at.fun_pow 2).congr_deriv (by ring)
    have hterm1 := hnum1.div hdf_comp hf_pos.ne'
    have hden2 : HasDerivAt (fun s ↦ 4 * r s ^ 2) (8 * r τ * deriv r τ) τ := by
      have hdr2 : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
        (hdr_at.fun_pow 2).congr_deriv (by ring)
      exact (hdr2.const_mul 4).congr_deriv (by ring)
    have hterm2 := (hasDerivAt_const τ (r₀ ^ 4 * θ₀ ^ 2)).div hden2 (by positivity)
    refine (hterm1.add hterm2).congr_deriv ?_
    have hr_ode := heq_r τ hτ
    dsimp only at hr_ode
    rw [hdθ_eq τ hτ] at hr_ode
    have hddr_eq : deriv (deriv r) τ =
        (deriv f (r τ) / (2 * f (r τ))) * deriv r τ ^ 2 +
          (r τ * f (r τ) / 4) * (r₀ ^ 2 * θ₀ / r τ ^ 2) ^ 2 := by linarith
    rw [hddr_eq]
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hf_ne : f (r τ) ≠ 0 := hf_pos.ne'
    field_simp [hr_ne, hf_ne]
    ring
  have hE_eq : ∀ τ ∈ Ioo a b, E τ = r₁ ^ 2 := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b, E s = E τ := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hE_deriv hs hτ
    have hlim_E : Tendsto E (𝓝[Ioo a b] t₁) (𝓝 (r₁ ^ 2)) := by
      have h1 : Tendsto (fun s ↦ (|deriv r s| / √(f (r s))) ^ 2) (𝓝[Ioo a b] t₁)
          (𝓝 (√(r₁ ^ 2 - r₀ ^ 2 * θ₀ ^ 2 / 4) ^ 2)) := hdr_lim.pow 2
      rw [sq_sqrt hr₁_sq_sub_pos.le] at h1
      have h1' : Tendsto (fun s ↦ deriv r s ^ 2 / f (r s)) (𝓝[Ioo a b] t₁)
          (𝓝 (r₁ ^ 2 - r₀ ^ 2 * θ₀ ^ 2 / 4)) := by
        refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
        rw [div_pow, sq_abs, sq_sqrt (hdom s hs).2.1.le]
      have h2 : Tendsto (fun s ↦ r₀ ^ 4 * θ₀ ^ 2 / (4 * r s ^ 2)) (𝓝[Ioo a b] t₁)
          (𝓝 (r₀ ^ 4 * θ₀ ^ 2 / (4 * r₀ ^ 2))) :=
        tendsto_const_nhds.div ((hr_lim.pow 2).const_mul 4) (by positivity)
      have hsum := h1'.add h2
      have hval : (r₁ ^ 2 - r₀ ^ 2 * θ₀ ^ 2 / 4) + r₀ ^ 4 * θ₀ ^ 2 / (4 * r₀ ^ 2) = r₁ ^ 2 := by
        field_simp [hr₀_pos.ne']
        ring
      rwa [hval] at hsum
    have hlim_const : Tendsto E (𝓝[Ioo a b] t₁) (𝓝 (E τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hlim_E
  -- Step 3: Cubic root parameters `a_u > b_u > c_u` and radial velocity formula.
  let a_u : ℝ := r₀ ^ 2
  let b_u : ℝ := r₀ ^ 4 * θ₀ ^ 2 / (4 * r₁ ^ 2)
  let c_u : ℝ := -(((n : ℝ) - 1) * r₀ ^ 2)
  let k : ℝ := √(1 - 1 / (n : ℝ) + r₀ ^ 2 * θ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2))
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hb_lt_a : b_u < a_u := by
    dsimp only [a_u, b_u]
    rw [div_lt_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_left hr₁_sq_sub_pos (sq_pos_of_pos hr₀_pos)
    linarith
  have hc_lt_b : c_u < b_u := by
    have hc_neg : c_u < 0 := by
      dsimp only [c_u]
      exact neg_lt_zero.mpr (mul_pos hn1_pos (sq_pos_of_pos hr₀_pos))
    have hb_nn : 0 ≤ b_u := by dsimp only [b_u]; positivity
    linarith
  have hac_eq : a_u - c_u = (n : ℝ) * r₀ ^ 2 := by dsimp only [a_u, c_u]; ring
  have hsac_eq : √(a_u - c_u) = √(n : ℝ) * r₀ := by
    rw [hac_eq, sqrt_mul hn_pos.le, sqrt_sq hr₀_pos.le]
  have hk_sq : k ^ 2 = (b_u - c_u) / (a_u - c_u) := by
    have hk_arg_nn : 0 ≤ 1 - 1 / (n : ℝ) + r₀ ^ 2 * θ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2) := by
      have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
      have h2 : 0 ≤ r₀ ^ 2 * θ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2) := by positivity
      linarith
    dsimp only [k, a_u, b_u, c_u]
    rw [sq_sqrt hk_arg_nn]
    field_simp [hn_pos.ne', hr₀_pos.ne', hr₁_pos.ne']
    ring
  have hk_lt_one : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (sub_pos.mpr (hc_lt_b.trans hb_lt_a))]
    linarith
  have hcubic_eq : ∀ τ ∈ Ioo a b,
      √((r τ ^ 2 - a_u) * (r τ ^ 2 - b_u) * (r τ ^ 2 - c_u)) =
        r τ ^ 3 * (ε * deriv r τ) / r₁ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, hf_pos, _⟩
    have hf_fac := scalarFlatPotential_eq_factorized hn hB.le hr_pos.ne' (r := r τ)
    rw [sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le] at hf_fac
    have hac_prod : (r τ ^ 2 - a_u) * (r τ ^ 2 - c_u) = r τ ^ 4 * f (r τ) := by
      dsimp only [a_u, c_u, r₀, f]
      rw [hf_fac]
      field_simp [hr_pos.ne']
      ring
    have hE_τ := hE_eq τ hτ
    have hdr_sq : deriv r τ ^ 2 = r₁ ^ 2 * ((r τ ^ 2 - b_u) / r τ ^ 2) * f (r τ) := by
      have h1 : deriv r τ ^ 2 / f (r τ) = r₁ ^ 2 - r₀ ^ 4 * θ₀ ^ 2 / (4 * r τ ^ 2) := by
        dsimp only [E] at hE_τ; linarith
      rw [div_eq_iff hf_pos.ne'] at h1
      rw [h1]
      dsimp only [b_u]
      field_simp [hr_pos.ne', hr₁_pos.ne']
    have hprod_eq : (r τ ^ 2 - a_u) * (r τ ^ 2 - b_u) * (r τ ^ 2 - c_u) =
        (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
      calc
        (r τ ^ 2 - a_u) * (r τ ^ 2 - b_u) * (r τ ^ 2 - c_u)
          = ((r τ ^ 2 - a_u) * (r τ ^ 2 - c_u)) * (r τ ^ 2 - b_u) := by ring
        _ = r τ ^ 4 * f (r τ) * (r τ ^ 2 - b_u) := by rw [hac_prod]
        _ = r τ ^ 6 * deriv r τ ^ 2 / r₁ ^ 2 := by
          rw [hdr_sq]
          field_simp [hr_pos.ne', hr₁_pos.ne']
        _ = (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
          have h2 : (ε * deriv r τ) ^ 2 = deriv r τ ^ 2 := by rw [mul_pow, hε_sq, one_mul]
          rw [div_pow, mul_pow, h2]
          ring
    have hrhs_pos : 0 < r τ ^ 3 * (ε * deriv r τ) / r₁ :=
      div_pos (mul_pos (pow_pos hr_pos 3) (hε_dr τ hτ)) hr₁_pos
    rw [hprod_eq, sqrt_sq hrhs_pos.le]
  -- Step 4: Differentiate the explicit elliptic-integral primitives along `u(τ) = r(τ)²`.
  let G : ℝ → ℝ := fun τ ↦ τ - (ε / (2 * r₁)) * ellipticCubicPrim2 a_u b_u c_u k (r τ ^ 2)
  let H : ℝ → ℝ := fun τ ↦
    θ τ - (ε * r₀ ^ 2 * θ₀ / (2 * r₁)) * ellipticCubicPrim1 a_u b_u c_u k (r τ ^ 2)
  have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, _, _⟩
    have hu_gt : a_u < r τ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hr_pos])
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp2 := (hasDerivAt_ellipticCubicPrim2 hu_gt hb_lt_a hc_lt_b hk_sq).comp τ hu_at
    refine ((hasDerivAt_id τ).sub (hp2.const_mul (ε / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_eq τ hτ]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    have hε_ne : ε ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, zero_mul])
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    field_simp [hdr_ne, hε_ne, hr_ne, hr₁_ne]
    linarith [hε_sq]
  have hH_deriv : ∀ τ ∈ Ioo a b, HasDerivAt H 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, _, _⟩
    have hu_gt : a_u < r τ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hr_pos])
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hdθ_at := (differentiableAt_of_contDiffOn_two_Ioo hθ_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp1 := (hasDerivAt_ellipticCubicPrim1 hu_gt hb_lt_a hc_lt_b hk_sq).comp τ hu_at
    refine (hdθ_at.sub (hp1.const_mul (ε * r₀ ^ 2 * θ₀ / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_eq τ hτ, hdθ_eq τ hτ]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    have hε_ne : ε ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, zero_mul])
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    field_simp [hdr_ne, hε_ne, hr_ne, hr₁_ne]
    ring
  -- Step 5: Evaluate the constants `G = t₁` and `H = θ₁` via boundary limits at `t₁`.
  intro t ht
  have hu_tendsto : Tendsto (fun τ ↦ r τ ^ 2) (𝓝[Ioo a b] t₁) (𝓝[Ici a_u] a_u) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.pow 2) ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    exact mem_Ici.mpr (pow_le_pow_left₀ hr₀_pos.le (hdom τ hτ).2.2.le 2)
  have hp2_lim : Tendsto (fun τ ↦ ellipticCubicPrim2 a_u b_u c_u k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim2 hb_lt_a c_u hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht' := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim2_self] at ht'
  have hp1_lim : Tendsto (fun τ ↦ ellipticCubicPrim1 a_u b_u c_u k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim1 hb_lt_a c_u hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht' := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim1_self] at ht'
  have hG_eq : G t = t₁ := by
    have hconst : ∀ s ∈ Ioo a b, G s = G t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hG_deriv hs ht
    have hlim1 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 t₁) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub
        (hp2_lim.const_mul (ε / (2 * r₁)))
    have hlim2 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 (G t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  have hH_eq : H t = θ₁ := by
    have hconst : ∀ s ∈ Ioo a b, H s = H t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hH_deriv hs ht
    have hlim1 : Tendsto H (𝓝[Ioo a b] t₁) (𝓝 θ₁) := by
      have hsub := hθ_lim.sub (hp1_lim.const_mul (ε * r₀ ^ 2 * θ₀ / (2 * r₁)))
      simpa [H, θ] using hsub
    have hlim2 : Tendsto H (𝓝[Ioo a b] t₁) (𝓝 (H t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  -- Step 6: Rewrite `ellipticCubicPrim2` and `ellipticCubicPrim1` into the paper's expressions.
  rcases hdom t ht with ⟨hrt_pos, _, _⟩
  have hu_gt_a : a_u < r t ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hrt_pos])
  have hu_gt_b : b_u < r t ^ 2 := hb_lt_a.trans hu_gt_a
  have hden_pos : 0 < 4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * θ₀ ^ 2 := by
    have hsub : 0 < r t ^ 2 - b_u := sub_pos.mpr hu_gt_b
    have h := mul_pos (by positivity : 0 < 4 * r₁ ^ 2) hsub
    have heq : 4 * r₁ ^ 2 * (r t ^ 2 - b_u) = 4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * θ₀ ^ 2 := by
      dsimp only [b_u]; field_simp [hr₁_pos.ne']
    linarith
  have hamp_eq : ellipticAmplitude (r t ^ 2) a_u b_u =
      arcsin √((4 * r₁ ^ 2 * r t ^ 2 - 4 * r₀ ^ 2 * r₁ ^ 2) /
        (4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * θ₀ ^ 2)) := by
    rw [ellipticAmplitude_def]
    congr 2
    dsimp only [a_u, b_u]
    field_simp [hr₁_pos.ne', hden_pos.ne', (sub_pos.mpr hu_gt_b).ne']
  have hrad_num : (r t ^ 2 - a_u) * (r t ^ 2 - c_u) =
      r t ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * r t ^ 2 - B := by
    dsimp only [a_u, c_u, r₀]
    rw [sub_neg_eq_add]
    exact scalarFlat_quartic_eq_expanded hn hB.le (r t)
  have hrad_den : √(r t ^ 2 - b_u) = √(4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * θ₀ ^ 2) / (2 * r₁) := by
    have heq : r t ^ 2 - b_u = (4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * θ₀ ^ 2) / (2 * r₁) ^ 2 := by
      dsimp only [b_u]
      field_simp [hr₁_pos.ne']
      ring
    rw [heq, sqrt_div hden_pos.le, sqrt_sq (by positivity)]
  have hsn_ne : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
  have hsden_ne : √(4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * θ₀ ^ 2) ≠ 0 := (sqrt_pos.mpr hden_pos).ne'
  dsimp only
  constructor
  · have ht_expr : t = t₁ + (ε / (2 * r₁)) * ellipticCubicPrim2 a_u b_u c_u k (r t ^ 2) := by
      dsimp only [G] at hG_eq; linarith
    refine ht_expr.trans ?_
    rw [ellipticCubicPrim2_def, hamp_eq, hrad_num, hrad_den, hsac_eq]
    dsimp only [a_u, r₀, r, k]
    field_simp [hr₁_pos.ne', hr₀_pos.ne', hsn_ne, hsden_ne]
  · have hθ_expr : θ t =
        θ₁ + (ε * r₀ ^ 2 * θ₀ / (2 * r₁)) * ellipticCubicPrim1 a_u b_u c_u k (r t ^ 2) := by
      dsimp only [H] at hH_eq; linarith
    refine hθ_expr.trans ?_
    rw [ellipticCubicPrim1_def, hamp_eq, hsac_eq]
    dsimp only [r₀, r, k]
    field_simp [hr₁_pos.ne', hr₀_pos.ne', hsn_ne]

end Papers.arxiv_2305_18621
