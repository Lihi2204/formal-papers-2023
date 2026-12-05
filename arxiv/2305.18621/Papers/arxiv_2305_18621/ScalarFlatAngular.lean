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
# Scalar-Flat Angular Geodesic Reductions (Subsections 3.4–3.6)

This module formalizes Subsections 3.4, 3.5, and 3.6 of `arXiv:2305.18621v1` for scalar-flat
metrics of Eguchi-Hanson type:

1. **Constant `θ ∈ (0, π)` and `ψ`** (`\ref{subsec4}`): the dichotomy forcing either `φ' = 0` or
   `θ = π / 2`, the equatorial ODE reduction (`\ref{eq3-4-11}`–`\ref{eq3-4-2}`), and the closed-form
   geodesic trajectory formulas (`\ref{thm3-4}`) in terms of Legendre's incomplete elliptic
   integrals `legendreF` and `legendreE`.
2. **Constant radial coordinate `r`** (`\ref{subsec5}`): the complete reduced ODE system retaining
   all radial Christoffel terms of `\ref{eqa}`, the repaired classification showing that every
   constant-`r` geodesic on `scalarFlatSpace n B` has vanishing angular velocities
   `θ' = φ' = ψ' = 0` (and is therefore a constant curve), and the converse showing that every
   constant point curve in the domain is a geodesic.
3. **Constant azimuthal coordinate `φ`** (`\ref{subsec6}`): the global dichotomy on `(a, b)` proving
   that either `θ' = 0` throughout `(a, b)` or `ψ' = 0` throughout `(a, b)`.

## Main declarations

* `Papers.arxiv_2305_18621.scalarFlat_const_theta_psi_dichotomy`: constant `θ, ψ` geodesic
  dichotomy (`deriv φ = 0` on `(a, b)` or `θ₁ = π / 2`).
* `Papers.arxiv_2305_18621.scalarFlat_geodesicODE_const_theta_psi_equatorial`: equatorial
  (`θ = π / 2`, constant `ψ`) geodesic ODE characterization.
* `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_theta_psi` and
  `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_theta_psi_of_nonconst`: closed-form
  solutions for scalar-flat geodesics with constant `θ, ψ` and nonconstant `φ` passing through
  `r₀`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesicODE_const_r`: exact constant-`r` geodesic ODE
  characterization retaining `(f * (2 * r_c * f + r_c ^ 2 * f') / 8) * (cos θ * φ' + ψ') ^ 2`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_r`,
  `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_r_of_tendsto`,
  `Papers.arxiv_2305_18621.isGeodesicCurveOn_const_scalarFlatSpace`: repaired constant-`r`
  geodesic classification and converse.
* `Papers.arxiv_2305_18621.scalarFlat_const_phi_dichotomy`: global dichotomy (`deriv θ = 0` on
  `(a, b)` or `deriv ψ = 0` on `(a, b)`) for constant-`φ` geodesics.

## Source correspondence

* Subsection 3.4 of `arXiv:2305.18621v1`: `\ref{eq3-4-11}`, `\ref{eq3-4-2}`, and `\ref{thm3-4}`.
* Subsection 3.5 of `arXiv:2305.18621v1`: `\ref{Eq41}`, `\ref{Eq43}`, `\ref{Eq42}`, repaired
  `\ref{Eq44}`, and repaired `\ref{thm4}`.
* Subsection 3.6 of `arXiv:2305.18621v1`: global constant-`φ` reduction.

## Formalization Notes

* In `\ref{thm3-4}` (`arXiv:2305.18621v1`, p. 8), the hypothesis `r₁ > r₀ φ₀ / 2` requires
  `r₁ > r₀ |φ₀| / 2` when `φ₀ < 0` so that `r₁ > 0` and `r₁ ^ 2 - r₀ ^ 2 * φ₀ ^ 2 / 4 > 0`, and
  the denominator `√(4 r₁² r² - r₀⁴ θ₀²)` in `t(r)` contains a typographical symbol `θ₀²` in place
  of `φ₀²`.
* In `\ref{Eq44}` and `\ref{thm4}` (`arXiv:2305.18621v1`, p. 9), setting `r = r_c > r₀` constant in
  `\ref{eqa}` retains the strictly positive quadratic term
  `(f(r_c) * (r² f)'(r_c) / 8) * (cos θ * φ' + ψ')²` (because
  `(r² f)'(r_c) = 2 r_c + 2 B / r_c³ > 0`), forcing `ψ' = 0` (`ψ₀ = 0`) alongside `θ' = φ' = 0`.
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

private lemma eguchiHansonSpace_ext {f : ℝ → ℝ} {hf : ContDiffOn ℝ ∞ f (Ioi 0)}
    {p q : EguchiHansonSpace f hf} (h : coordCurveOf (fun _ : ℝ ↦ p) 0 =
      coordCurveOf (fun _ : ℝ ↦ q) 0) :
    p = q := by
  rw [coordCurveOf_apply, coordCurveOf_apply] at h
  have hsub : p.ofWithMetric = q.ofWithMetric := Subtype.ext h
  simpa using congrArg (TauCeti.WithMetric.toWithMetric (eguchiHansonMetric f hf)) hsub

/-! ### Subsection 3.4: Geodesics for Constant `θ ∈ (0, π)` and `ψ` -/

/-- For any geodesic `γ` on `scalarFlatSpace n B` (`B > 0`) over a nonempty open interval `(a, b)`
with constant polar coordinate `θ(t) = θ₁` and constant Hopf fiber coordinate `ψ(t) = ψ₁`, either
`deriv φ = 0` everywhere on `(a, b)` or the polar angle is equatorial (`θ₁ = π / 2`). -/
theorem scalarFlat_const_theta_psi_dichotomy (n : ℕ) {B : ℝ} (hB : 0 < B)
    {a b θ₁ ψ₁ : ℝ} (hab : a < b) {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) :
    (∀ t ∈ Ioo a b, deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0) ∨ θ₁ = π / 2 := by
  obtain ⟨hc, hode⟩ :=
    (isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo).mp hγ
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let θ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 1
  let φ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 2
  let ψ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 3
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr_c2 : ContDiffOn ℝ 2 r (Ioo a b) := contDiffOn_coord_proj hc 0
  have hφ_c2 : ContDiffOn ℝ 2 φ (Ioo a b) := contDiffOn_coord_proj hc 2
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hdom (t : ℝ) (ht : t ∈ Ioo a b) : 0 < r t ∧ 0 < θ t ∧ θ t < π ∧ 0 < f (r t) := by
    have hmem := (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ t).ofWithMetric.2
    simpa only [r, θ, f, coordCurveOf_apply] using hmem
  have hθ0 : 0 < θ₁ := by rw [← hθ _ ht₀]; exact (hdom _ ht₀).2.1
  have hθπ : θ₁ < π := by rw [← hθ _ ht₀]; exact (hdom _ ht₀).2.2.1
  have hsin_pos : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hdθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv θ t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hddθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv θ) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hdψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv ψ t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hψ ht
  have hddψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv ψ) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hψ ht
  have hφ_ode : ∀ t ∈ Ioo a b, deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t = 0 := by
    intro t ht
    have h := hode.eq_phi t ht
    rw [hdθ t ht, hdψ t ht] at h
    linarith
  have hconst_φ : ∀ t ∈ Ioo a b,
      r t ^ 2 * deriv φ t = r ((a + b) / 2) ^ 2 * deriv φ ((a + b) / 2) :=
    fun t ht ↦ sq_mul_deriv_const_of_ode hr_c2 hφ_c2 (fun τ hτ ↦ (hdom τ hτ).1) hφ_ode ht ht₀
  by_cases hC : deriv φ ((a + b) / 2) = 0
  · left
    intro t ht
    have hmul := hconst_φ t ht
    rw [hC, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (hdom t ht).1.ne')
  · right
    have hdφ_ne : ∀ t ∈ Ioo a b, deriv φ t ≠ 0 := by
      intro t ht h0
      have hmul := hconst_φ t ht
      rw [h0, mul_zero] at hmul
      exact hC ((mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero 2 (hdom _ ht₀).1.ne'))
    have hcos_zero : cos θ₁ = 0 := by
      by_contra hcos
      have hf1 : ∀ t ∈ Ioo a b, f (r t) = 1 := by
        intro t ht
        have h := hode.eq_theta t ht
        rw [hddθ t ht, hdθ t ht, hdψ t ht, hθ t ht] at h
        have hprod : (f (r t) - 1) * (sin θ₁ * cos θ₁ * deriv φ t ^ 2) = 0 := by linarith
        have hne : sin θ₁ * cos θ₁ * deriv φ t ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hsin_pos.ne' hcos) (pow_ne_zero 2 (hdφ_ne t ht))
        linarith [(mul_eq_zero.mp hprod).resolve_right hne]
      have hdr_zero : ∀ t ∈ Ioo a b, deriv r t = 0 := by
        intro t ht
        have h := hode.eq_psi t ht
        dsimp only at h
        have hf1t : scalarFlatPotential n B (coordCurveOf γ t 0) = 1 := hf1 t ht
        rw [hddψ t ht, hdθ t ht, hdψ t ht, hθ t ht, hf1t] at h
        have hfp_pos : 0 < deriv f (r t) :=
          deriv_scalarFlatPotential_pos_of_eq_one n hB (hdom t ht).1 (hf1 t ht)
        have hprod : deriv r t * (deriv f (r t) * cos θ₁ * deriv φ t) = 0 := by linarith
        have hne : deriv f (r t) * cos θ₁ * deriv φ t ≠ 0 :=
          mul_ne_zero (mul_ne_zero hfp_pos.ne' hcos) (hdφ_ne t ht)
        exact (mul_eq_zero.mp hprod).resolve_right hne
      have hddr_zero : deriv (deriv r) ((a + b) / 2) = 0 :=
        deriv_eq_zero_of_eq_const_Ioo hdr_zero ht₀
      have hr_eq := hode.eq_r ((a + b) / 2) ht₀
      dsimp only at hr_eq
      have hf10 : scalarFlatPotential n B (coordCurveOf γ ((a + b) / 2) 0) = 1 := hf1 _ ht₀
      rw [hddr_zero, hdr_zero _ ht₀, hdθ _ ht₀, hdψ _ ht₀, hθ _ ht₀, hf10] at hr_eq
      have hfp_pos : 0 < deriv f (r ((a + b) / 2)) :=
        deriv_scalarFlatPotential_pos_of_eq_one n hB (hdom _ ht₀).1 (hf1 _ ht₀)
      have hr_pos : 0 < r ((a + b) / 2) := (hdom _ ht₀).1
      have hcoeff_pos : 0 < r ((a + b) / 2) * sin θ₁ ^ 2 +
          ((2 * r ((a + b) / 2) * 1 + r ((a + b) / 2) ^ 2 * deriv f (r ((a + b) / 2))) / 2) *
            cos θ₁ ^ 2 := by
        have h1 : 0 < r ((a + b) / 2) * sin θ₁ ^ 2 := mul_pos hr_pos (sq_pos_of_pos hsin_pos)
        have h2 : 0 ≤ ((2 * r ((a + b) / 2) * 1 +
            r ((a + b) / 2) ^ 2 * deriv f (r ((a + b) / 2))) / 2) * cos θ₁ ^ 2 := by positivity
        linarith
      have hφ2_pos : 0 < deriv φ ((a + b) / 2) ^ 2 := sq_pos_of_ne_zero hC
      nlinarith
    exact strictAntiOn_cos.injOn ⟨hθ0.le, hθπ.le⟩ ⟨by positivity, by linarith⟩
      (hcos_zero.trans cos_pi_div_two.symm)

/-- For a curve `γ : ℝ → scalarFlatSpace n B` on `(a, b)` with equatorial polar angle
`θ(t) = π / 2` and constant Hopf fiber angle `ψ(t) = ψ₁`, `γ` is a geodesic on `(a, b)` if and only
if `r` and `φ` are `C²` on `(a, b)` and satisfy the reduced second-order system
`r'' - (f'(r) / (2 f(r))) (r')² - (r f(r) / 4) (φ')² = 0` and `φ'' + (2 / r) r' φ' = 0`. -/
theorem scalarFlat_geodesicODE_const_theta_psi_equatorial (n : ℕ) (B : ℝ)
    {a b ψ₁ : ℝ} {γ : ℝ → scalarFlatSpace n B}
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = π / 2)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) (Ioo a b) ∧
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) (Ioo a b) ∧
      (∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let φ := fun τ ↦ coordCurveOf γ τ 2
        let f := scalarFlatPotential n B
        deriv (deriv r) t - (deriv f (r t) / (2 * f (r t))) * deriv r t ^ 2 -
          (r t * f (r t) / 4) * deriv φ t ^ 2 = 0) ∧
      (∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let φ := fun τ ↦ coordCurveOf γ τ 2
        deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t = 0) := by
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo]
  have hdθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 1) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hddθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 1) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hdψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hψ ht
  have hddψ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 3) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hψ ht
  constructor
  · rintro ⟨hc, hode⟩
    refine ⟨contDiffOn_coord_proj hc 0, contDiffOn_coord_proj hc 2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := hode.eq_r t ht
      dsimp only at h0 ⊢
      rw [hθ t ht, hdθ t ht, hdψ t ht, sin_pi_div_two, cos_pi_div_two] at h0
      linarith
    · have h2 := hode.eq_phi t ht
      dsimp only at h2 ⊢
      rw [hdθ t ht, hdψ t ht] at h2
      linarith
  · rintro ⟨hr_c2, hφ_c2, heq_r, heq_φ⟩
    have hθ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hθ t ht
    have hψ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hψ t ht
    refine ⟨contDiffOn_coordCurveOf_of_components hr_c2 hθ_c2 hφ_c2 hψ_c2,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := heq_r t ht
      dsimp only at h0 ⊢
      rw [hθ t ht, hdθ t ht, hdψ t ht, sin_pi_div_two, cos_pi_div_two]
      linarith
    · rw [hddθ t ht, hdθ t ht, hdψ t ht, hθ t ht, cos_pi_div_two]
      ring
    · have h2 := heq_φ t ht
      dsimp only at h2 ⊢
      rw [hdθ t ht, hdψ t ht]
      linarith
    · dsimp only
      rw [hddψ t ht, hdθ t ht, hdψ t ht, hθ t ht, cos_pi_div_two]
      ring

/-- Closed-form trajectory solution for scalar-flat Eguchi-Hanson-type geodesics on `(a, b)` with
constant polar coordinate `θ(t) = θ₁`, constant Hopf fiber coordinate `ψ(t) = ψ₁`, nonvanishing
limiting azimuthal velocity `φ₀ ≠ 0`, `r₁ > r₀ * |φ₀| / 2`, strict radial monotonicity sign
`ε ∈ {1, -1}`, and limiting values at `t₁ ∈ [a, b]` along `(a, b)` as `r → r₀`: the polar angle is
necessarily `θ₁ = π / 2`, and `t` and `φ(t)` are given in terms of `legendreE` and `legendreF`
with repaired denominator `√(4 * r₁ ^ 2 * r(t) ^ 2 - r₀ ^ 4 * φ₀ ^ 2)`. -/
theorem scalarFlat_geodesic_const_theta_psi {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {r₁ φ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hr₁ : scalarFlatRadius n B * |φ₀| / 2 < r₁) (hφ₀ : φ₀ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁) (𝓝 (scalarFlatRadius n B)))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hdφ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₀))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential n B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 √(r₁ ^ 2 - scalarFlatRadius n B ^ 2 * φ₀ ^ 2 / 4))) :
    θ₁ = π / 2 ∧
      ∀ t ∈ Ioo a b,
        let r₀ := scalarFlatRadius n B
        let rt := coordCurveOf γ t 0
        let α := arcsin √((4 * r₁ ^ 2 * rt ^ 2 - 4 * r₀ ^ 2 * r₁ ^ 2) /
          (4 * r₁ ^ 2 * rt ^ 2 - r₀ ^ 4 * φ₀ ^ 2))
        let k := √(1 - 1 / (n : ℝ) + r₀ ^ 2 * φ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2))
        t = t₁ + (ε / r₁) *
          (2 * r₁ * √(rt ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * rt ^ 2 - B) /
              √(4 * r₁ ^ 2 * rt ^ 2 - r₀ ^ 4 * φ₀ ^ 2) -
            √(n : ℝ) * r₀ * TauCeti.Real.legendreE α k +
            (r₀ / √(n : ℝ)) * TauCeti.Real.legendreF α k) ∧
        coordCurveOf γ t 2 = φ₁ +
          (ε * r₀ * φ₀ / (√(n : ℝ) * r₁)) * TauCeti.Real.legendreF α k := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  let r₀ := scalarFlatRadius n B
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let φ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 2
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ r₀ * |φ₀| / 2 := by positivity
    linarith
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hθ_eq : θ₁ = π / 2 := by
    rcases scalarFlat_const_theta_psi_dichotomy n hB hab hγ hθ hψ with hφ_zero | hπ
    · exfalso
      have h0 : Tendsto (deriv φ) (𝓝[Ioo a b] t₁) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ (hφ_zero τ hτ).symm))
      exact hφ₀ (tendsto_nhds_unique hdφ_lim h0)
    · exact hπ
  refine ⟨hθ_eq, fun t ht ↦ ?_⟩
  have hθ_pi : ∀ τ ∈ Ioo a b, coordCurveOf γ τ 1 = π / 2 := fun τ hτ ↦ (hθ τ hτ).trans hθ_eq
  obtain ⟨hr_c2, hφ_c2, heq_r, heq_φ⟩ :=
    (scalarFlat_geodesicODE_const_theta_psi_equatorial n B hθ_pi hψ).mp hγ
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ ∧ 0 < f (r τ) ∧ r₀ < r τ := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hr_pos, _, _, hf_pos⟩
    have hr_pos' : 0 < r τ := by simpa only [r, coordCurveOf_apply] using hr_pos
    have hf_pos' : 0 < f (r τ) := by simpa only [r, f, coordCurveOf_apply] using hf_pos
    exact ⟨hr_pos', hf_pos', scalarFlatRadius_lt_of_pos_of_potential_pos hn hB hr_pos' hf_pos'⟩
  -- Step 1: First integral `r(τ)² * φ'(τ) = r₀² * φ₀`.
  have hφ_first_int : ∀ τ ∈ Ioo a b, r τ ^ 2 * deriv φ τ = r₀ ^ 2 * φ₀ := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b, r s ^ 2 * deriv φ s = r τ ^ 2 * deriv φ τ := fun s hs ↦
      sq_mul_deriv_const_of_ode hr_c2 hφ_c2 (fun s hs ↦ (hdom s hs).1) heq_φ hs hτ
    have hlim1 : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁) (𝓝 (r₀ ^ 2 * φ₀)) :=
      (hr_lim.pow 2).mul hdφ_lim
    have hlim2 : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁)
        (𝓝 (r τ ^ 2 * deriv φ τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  have hdφ_eq : ∀ τ ∈ Ioo a b, deriv φ τ = r₀ ^ 2 * φ₀ / r τ ^ 2 := by
    intro τ hτ
    rw [eq_div_iff (pow_ne_zero 2 (hdom τ hτ).1.ne'), mul_comm]
    exact hφ_first_int τ hτ
  -- Step 2: Energy first integral `(r'(τ))² / f(r(τ)) + r₀⁴ * φ₀² / (4 * r(τ)²) = r₁²`.
  have hr₁_sq_sub_pos : 0 < r₁ ^ 2 - r₀ ^ 2 * φ₀ ^ 2 / 4 := by
    have habs : r₀ * |φ₀| / 2 < r₁ := hr₁
    have hnn : 0 ≤ r₀ * |φ₀| / 2 := by positivity
    have hsq : (r₀ * |φ₀| / 2) ^ 2 < r₁ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg hnn, abs_of_pos hr₁_pos])
    have habs_sq : (r₀ * |φ₀| / 2) ^ 2 = r₀ ^ 2 * φ₀ ^ 2 / 4 := by
      rw [div_pow, mul_pow, sq_abs]
      ring
    linarith
  let E : ℝ → ℝ := fun τ ↦ deriv r τ ^ 2 / f (r τ) + r₀ ^ 4 * φ₀ ^ 2 / (4 * r τ ^ 2)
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
    have hterm2 := (hasDerivAt_const τ (r₀ ^ 4 * φ₀ ^ 2)).div hden2 (by positivity)
    refine (hterm1.add hterm2).congr_deriv ?_
    have hr_ode := heq_r τ hτ
    dsimp only at hr_ode
    rw [hdφ_eq τ hτ] at hr_ode
    have hddr_eq : deriv (deriv r) τ =
        (deriv f (r τ) / (2 * f (r τ))) * deriv r τ ^ 2 +
          (r τ * f (r τ) / 4) * (r₀ ^ 2 * φ₀ / r τ ^ 2) ^ 2 := by linarith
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
          (𝓝 (√(r₁ ^ 2 - r₀ ^ 2 * φ₀ ^ 2 / 4) ^ 2)) := hdr_lim.pow 2
      rw [sq_sqrt hr₁_sq_sub_pos.le] at h1
      have h1' : Tendsto (fun s ↦ deriv r s ^ 2 / f (r s)) (𝓝[Ioo a b] t₁)
          (𝓝 (r₁ ^ 2 - r₀ ^ 2 * φ₀ ^ 2 / 4)) := by
        refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
        rw [div_pow, sq_abs, sq_sqrt (hdom s hs).2.1.le]
      have h2 : Tendsto (fun s ↦ r₀ ^ 4 * φ₀ ^ 2 / (4 * r s ^ 2)) (𝓝[Ioo a b] t₁)
          (𝓝 (r₀ ^ 4 * φ₀ ^ 2 / (4 * r₀ ^ 2))) :=
        tendsto_const_nhds.div ((hr_lim.pow 2).const_mul 4) (by positivity)
      have hsum := h1'.add h2
      have hval : (r₁ ^ 2 - r₀ ^ 2 * φ₀ ^ 2 / 4) + r₀ ^ 4 * φ₀ ^ 2 / (4 * r₀ ^ 2) = r₁ ^ 2 := by
        field_simp [hr₀_pos.ne']
        ring
      rwa [hval] at hsum
    have hlim_const : Tendsto E (𝓝[Ioo a b] t₁) (𝓝 (E τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hlim_E
  -- Step 3: Cubic root parameters `a_u > b_u > c_u` and radial velocity formula.
  let a_u : ℝ := r₀ ^ 2
  let b_u : ℝ := r₀ ^ 4 * φ₀ ^ 2 / (4 * r₁ ^ 2)
  let c_u : ℝ := -(((n : ℝ) - 1) * r₀ ^ 2)
  let k : ℝ := √(1 - 1 / (n : ℝ) + r₀ ^ 2 * φ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2))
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
    have hk_arg_nn : 0 ≤ 1 - 1 / (n : ℝ) + r₀ ^ 2 * φ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2) := by
      have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
      have h2 : 0 ≤ r₀ ^ 2 * φ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2) := by positivity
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
    rcases hdom τ hτ with ⟨hr_pos, hf_pos, hr_gt⟩
    have hf_fac := scalarFlatPotential_eq_factorized hn hB.le hr_pos.ne' (r := r τ)
    rw [sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le] at hf_fac
    have hac_prod : (r τ ^ 2 - a_u) * (r τ ^ 2 - c_u) = r τ ^ 4 * f (r τ) := by
      dsimp only [a_u, c_u, r₀, f]
      rw [hf_fac]
      field_simp [hr_pos.ne']
      ring
    have hE_τ := hE_eq τ hτ
    have hdr_sq : deriv r τ ^ 2 = r₁ ^ 2 * ((r τ ^ 2 - b_u) / r τ ^ 2) * f (r τ) := by
      have h1 : deriv r τ ^ 2 / f (r τ) = r₁ ^ 2 - r₀ ^ 4 * φ₀ ^ 2 / (4 * r τ ^ 2) := by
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
    φ τ - (ε * r₀ ^ 2 * φ₀ / (2 * r₁)) * ellipticCubicPrim1 a_u b_u c_u k (r τ ^ 2)
  have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hr_pos, _, hr_gt⟩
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
    rcases hdom τ hτ with ⟨hr_pos, _, hr_gt⟩
    have hu_gt : a_u < r τ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hr_pos])
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hdφ_at := (differentiableAt_of_contDiffOn_two_Ioo hφ_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp1 := (hasDerivAt_ellipticCubicPrim1 hu_gt hb_lt_a hc_lt_b hk_sq).comp τ hu_at
    refine (hdφ_at.sub (hp1.const_mul (ε * r₀ ^ 2 * φ₀ / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_eq τ hτ, hdφ_eq τ hτ]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    have hε_ne : ε ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, zero_mul])
    have hr_ne : r τ ≠ 0 := hr_pos.ne'
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    field_simp [hdr_ne, hε_ne, hr_ne, hr₁_ne]
    ring
  -- Step 5: Evaluate the constants `G = t₁` and `H = φ₁` via boundary limits at `t₁`.
  have hu_tendsto : Tendsto (fun τ ↦ r τ ^ 2) (𝓝[Ioo a b] t₁) (𝓝[Ici a_u] a_u) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.pow 2) ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    exact mem_Ici.mpr (pow_le_pow_left₀ hr₀_pos.le (hdom τ hτ).2.2.le 2)
  have hp2_lim : Tendsto (fun τ ↦ ellipticCubicPrim2 a_u b_u c_u k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim2 hb_lt_a c_u hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim2_self] at ht
  have hp1_lim : Tendsto (fun τ ↦ ellipticCubicPrim1 a_u b_u c_u k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim1 hb_lt_a c_u hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim1_self] at ht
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
  have hH_eq : H t = φ₁ := by
    have hconst : ∀ s ∈ Ioo a b, H s = H t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hH_deriv hs ht
    have hlim1 : Tendsto H (𝓝[Ioo a b] t₁) (𝓝 φ₁) := by
      have hsub := hφ_lim.sub (hp1_lim.const_mul (ε * r₀ ^ 2 * φ₀ / (2 * r₁)))
      simpa [H, φ] using hsub
    have hlim2 : Tendsto H (𝓝[Ioo a b] t₁) (𝓝 (H t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  -- Step 6: Rewrite `ellipticCubicPrim2` and `ellipticCubicPrim1` into the paper's expressions.
  rcases hdom t ht with ⟨hrt_pos, _, hrt_gt⟩
  have hu_gt_a : a_u < r t ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hrt_pos])
  have hu_gt_b : b_u < r t ^ 2 := hb_lt_a.trans hu_gt_a
  have hden_pos : 0 < 4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * φ₀ ^ 2 := by
    have hsub : 0 < r t ^ 2 - b_u := sub_pos.mpr hu_gt_b
    have h := mul_pos (by positivity : 0 < 4 * r₁ ^ 2) hsub
    have heq : 4 * r₁ ^ 2 * (r t ^ 2 - b_u) = 4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * φ₀ ^ 2 := by
      dsimp only [b_u]; field_simp [hr₁_pos.ne']
    linarith
  have hamp_eq : ellipticAmplitude (r t ^ 2) a_u b_u =
      arcsin √((4 * r₁ ^ 2 * r t ^ 2 - 4 * r₀ ^ 2 * r₁ ^ 2) /
        (4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * φ₀ ^ 2)) := by
    rw [ellipticAmplitude_def]
    congr 2
    dsimp only [a_u, b_u]
    field_simp [hr₁_pos.ne', hden_pos.ne', (sub_pos.mpr hu_gt_b).ne']
  have hrad_num : (r t ^ 2 - a_u) * (r t ^ 2 - c_u) =
      r t ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * r t ^ 2 - B := by
    dsimp only [a_u, c_u, r₀]
    rw [sub_neg_eq_add]
    exact scalarFlat_quartic_eq_expanded hn hB.le (r t)
  have hrad_den : √(r t ^ 2 - b_u) = √(4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * φ₀ ^ 2) / (2 * r₁) := by
    have heq : r t ^ 2 - b_u = (4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * φ₀ ^ 2) / (2 * r₁) ^ 2 := by
      dsimp only [b_u]
      field_simp [hr₁_pos.ne']
      ring
    rw [heq, sqrt_div hden_pos.le, sqrt_sq (by positivity)]
  have hsn_ne : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
  have hsden_ne : √(4 * r₁ ^ 2 * r t ^ 2 - r₀ ^ 4 * φ₀ ^ 2) ≠ 0 := (sqrt_pos.mpr hden_pos).ne'
  dsimp only
  constructor
  · have ht_expr : t = t₁ + (ε / (2 * r₁)) * ellipticCubicPrim2 a_u b_u c_u k (r t ^ 2) := by
      dsimp only [G] at hG_eq; linarith
    refine ht_expr.trans ?_
    rw [ellipticCubicPrim2_def, hamp_eq, hrad_num, hrad_den, hsac_eq]
    dsimp only [a_u, r₀, r, k]
    field_simp [hr₁_pos.ne', hr₀_pos.ne', hsn_ne, hsden_ne]
  · have hφ_expr : φ t =
        φ₁ + (ε * r₀ ^ 2 * φ₀ / (2 * r₁)) * ellipticCubicPrim1 a_u b_u c_u k (r t ^ 2) := by
      dsimp only [H] at hH_eq; linarith
    refine hφ_expr.trans ?_
    rw [ellipticCubicPrim1_def, hamp_eq, hsac_eq]
    dsimp only [r₀, r, k]
    field_simp [hr₁_pos.ne', hr₀_pos.ne', hsn_ne]

/-- Nonconstant-`φ` formulation of the constant-`(θ, ψ)` geodesic solution on
`scalarFlatSpace n B`: assuming `∃ t t' ∈ (a, b), φ(t) ≠ φ(t')` instead of `φ₀ ≠ 0`, conserved
angular momentum `r² φ' = r₀² φ₀` derives `φ₀ ≠ 0` and yields `θ₁ = π / 2` together with the
closed-form `t(r)` and `φ(r)` trajectories. -/
theorem scalarFlat_geodesic_const_theta_psi_of_nonconst {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {r₁ φ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hr₁ : scalarFlatRadius n B * |φ₀| / 2 < r₁)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hψ : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁)
    (hφ_nonconst : ∃ t ∈ Ioo a b, ∃ t' ∈ Ioo a b, coordCurveOf γ t 2 ≠ coordCurveOf γ t' 2)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁) (𝓝 (scalarFlatRadius n B)))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hdφ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₀))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential n B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 √(r₁ ^ 2 - scalarFlatRadius n B ^ 2 * φ₀ ^ 2 / 4))) :
    θ₁ = π / 2 ∧
      ∀ t ∈ Ioo a b,
        let r₀ := scalarFlatRadius n B
        let rt := coordCurveOf γ t 0
        let α := arcsin √((4 * r₁ ^ 2 * rt ^ 2 - 4 * r₀ ^ 2 * r₁ ^ 2) /
          (4 * r₁ ^ 2 * rt ^ 2 - r₀ ^ 4 * φ₀ ^ 2))
        let k := √(1 - 1 / (n : ℝ) + r₀ ^ 2 * φ₀ ^ 2 / (4 * (n : ℝ) * r₁ ^ 2))
        t = t₁ + (ε / r₁) *
          (2 * r₁ * √(rt ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * rt ^ 2 - B) /
              √(4 * r₁ ^ 2 * rt ^ 2 - r₀ ^ 4 * φ₀ ^ 2) -
            √(n : ℝ) * r₀ * TauCeti.Real.legendreE α k +
            (r₀ / √(n : ℝ)) * TauCeti.Real.legendreF α k) ∧
        coordCurveOf γ t 2 = φ₁ +
          (ε * r₀ * φ₀ / (√(n : ℝ) * r₁)) * TauCeti.Real.legendreF α k := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  obtain ⟨hc, hode⟩ :=
    (isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo).mp hγ
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let φ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 2
  have hr_c2 : ContDiffOn ℝ 2 r (Ioo a b) := contDiffOn_coord_proj hc 0
  have hφ_c2 : ContDiffOn ℝ 2 φ (Ioo a b) := contDiffOn_coord_proj hc 2
  have hdom_r : ∀ τ ∈ Ioo a b, 0 < r τ := fun τ _ ↦ by
    have h0 := ((mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ τ).ofWithMetric.2).1
    simpa only [r, coordCurveOf_apply] using h0
  have hdθ (τ : ℝ) (hτ : τ ∈ Ioo a b) : deriv (fun s ↦ coordCurveOf γ s 1) τ = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hθ hτ
  have hdψ (τ : ℝ) (hτ : τ ∈ Ioo a b) : deriv (fun s ↦ coordCurveOf γ s 3) τ = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hψ hτ
  have hφ_ode : ∀ τ ∈ Ioo a b, deriv (deriv φ) τ + (2 / r τ) * deriv r τ * deriv φ τ = 0 := by
    intro τ hτ
    have h := hode.eq_phi τ hτ
    rw [hdθ τ hτ, hdψ τ hτ] at h
    linarith
  have hφ₀ : φ₀ ≠ 0 := by
    intro hzero
    rcases hφ_nonconst with ⟨t, ht, t', ht', hne⟩
    have hdφ_zero : ∀ τ ∈ Ioo a b, deriv φ τ = 0 := by
      intro τ hτ
      have hconst : ∀ s ∈ Ioo a b, r s ^ 2 * deriv φ s = r τ ^ 2 * deriv φ τ := fun s hs ↦
        sq_mul_deriv_const_of_ode hr_c2 hφ_c2 hdom_r hφ_ode hs hτ
      have hlim_const : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁)
          (𝓝 (r τ ^ 2 * deriv φ τ)) :=
        tendsto_const_nhds.congr'
          (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
      have hlim_zero : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁) (𝓝 0) := by
        have h : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁)
            (𝓝 (scalarFlatRadius n B ^ 2 * φ₀)) := (hr_lim.pow 2).mul hdφ_lim
        rwa [hzero, mul_zero] at h
      have hmul0 := tendsto_nhds_unique hlim_const hlim_zero
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 (hdom_r τ hτ).ne')
    have hfeq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (differentiableAt_of_contDiffOn_two_Ioo hφ_c2 hτ).differentiableWithinAt)
      hdφ_zero ht ht'
    exact hne hfeq
  exact scalarFlat_geodesic_const_theta_psi hn hB hr₁ hφ₀ hε hab ht₁ hγ hθ hψ hε_dr
    hr_lim hφ_lim hdφ_lim hdr_lim

/-! ### Subsection 3.5: Geodesics for Constant Radial Coordinate `r` (Repaired) -/

/-- Exact reduced coordinate ODE system for a curve `γ : ℝ → scalarFlatSpace n B` on `(a, b)` with
constant radial coordinate `r(t) = r_c`: `γ` is a geodesic on `(a, b)` if and only if `(θ, φ, ψ)`
are `C²` on `(a, b)`, satisfy the three angular second-order equations, and satisfy the complete
radial constraint
`(r_c * f / 4) * (θ')² + (r_c * f / 4) * sin² θ * (φ')² +
  (f * (2 * r_c * f + r_c² * f') / 8) * (cos θ * φ' + ψ')² = 0`
retaining all Christoffel terms from the radial geodesic equation. -/
theorem scalarFlat_geodesicODE_const_r (n : ℕ) (B : ℝ) {a b r_c : ℝ}
    {γ : ℝ → scalarFlatSpace n B}
    (hr : ∀ t ∈ Ioo a b, coordCurveOf γ t 0 = r_c) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) (Ioo a b) ∧
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) (Ioo a b) ∧
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) (Ioo a b) ∧
      (∀ t ∈ Ioo a b,
        let θ := fun τ ↦ coordCurveOf γ τ 1
        let φ := fun τ ↦ coordCurveOf γ τ 2
        let ψ := fun τ ↦ coordCurveOf γ τ 3
        let fc := scalarFlatPotential n B r_c
        deriv (deriv θ) t + (fc - 1) * sin (θ t) * cos (θ t) * deriv φ t ^ 2 +
          fc * sin (θ t) * deriv φ t * deriv ψ t = 0) ∧
      (∀ t ∈ Ioo a b,
        let θ := fun τ ↦ coordCurveOf γ τ 1
        let φ := fun τ ↦ coordCurveOf γ τ 2
        let ψ := fun τ ↦ coordCurveOf γ τ 3
        let fc := scalarFlatPotential n B r_c
        deriv (deriv φ) t - (fc - 2) * (cos (θ t) / sin (θ t)) * deriv φ t * deriv θ t -
          (fc / sin (θ t)) * deriv θ t * deriv ψ t = 0) ∧
      (∀ t ∈ Ioo a b,
        let θ := fun τ ↦ coordCurveOf γ τ 1
        let φ := fun τ ↦ coordCurveOf γ τ 2
        let ψ := fun τ ↦ coordCurveOf γ τ 3
        let fc := scalarFlatPotential n B r_c
        deriv (deriv ψ) t + (((fc - 1) * cos (θ t) ^ 2 - 1) / sin (θ t)) * deriv θ t * deriv φ t +
          fc * (cos (θ t) / sin (θ t)) * deriv θ t * deriv ψ t = 0) ∧
      (∀ t ∈ Ioo a b,
        let θ := fun τ ↦ coordCurveOf γ τ 1
        let φ := fun τ ↦ coordCurveOf γ τ 2
        let ψ := fun τ ↦ coordCurveOf γ τ 3
        let f := scalarFlatPotential n B
        let fc := f r_c
        let fpc := deriv f r_c
        (r_c * fc / 4) * deriv θ t ^ 2 + (r_c * fc / 4) * sin (θ t) ^ 2 * deriv φ t ^ 2 +
          (fc * (2 * r_c * fc + r_c ^ 2 * fpc) / 8) *
            (cos (θ t) * deriv φ t + deriv ψ t) ^ 2 = 0) := by
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo]
  have hdr (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 0) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hr ht
  have hddr (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hr ht
  constructor
  · rintro ⟨hc, hode⟩
    refine ⟨contDiffOn_coord_proj hc 1, contDiffOn_coord_proj hc 2, contDiffOn_coord_proj hc 3,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 := hode.eq_theta t ht
      rw [hr t ht, hdr t ht] at h1
      dsimp only; linarith
    · have h2 := hode.eq_phi t ht
      rw [hr t ht, hdr t ht] at h2
      dsimp only; linarith
    · have h3 := hode.eq_psi t ht
      dsimp only at h3 ⊢
      rw [hr t ht, hdr t ht] at h3
      linarith
    · have h0 := hode.eq_r t ht
      dsimp only at h0 ⊢
      rw [hr t ht, hdr t ht, hddr t ht] at h0
      linarith
  · rintro ⟨hθ_c2, hφ_c2, hψ_c2, heq_θ, heq_φ, heq_ψ, heq_r⟩
    have hr_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hr t ht
    refine ⟨contDiffOn_coordCurveOf_of_components hr_c2 hθ_c2 hφ_c2 hψ_c2,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := heq_r t ht
      dsimp only at h0 ⊢
      rw [hr t ht, hdr t ht, hddr t ht]
      linarith
    · have h1 := heq_θ t ht
      dsimp only at h1 ⊢
      rw [hr t ht, hdr t ht]
      linarith
    · have h2 := heq_φ t ht
      dsimp only at h2 ⊢
      rw [hr t ht, hdr t ht]
      linarith
    · have h3 := heq_ψ t ht
      dsimp only at h3 ⊢
      rw [hr t ht, hdr t ht]
      linarith

/-- Repaired classification of geodesics with constant radial coordinate `r(t) = r_c` on
`scalarFlatSpace n B` (`n ≥ 2`, `B > 0`) over `(a, b)`: the constant radius satisfies
`r_c > scalarFlatRadius n B`, all three angular coordinate derivatives vanish on `(a, b)`
(`θ' = 0`, `φ' = 0`, `ψ' = 0`, because `(r² f)'(r_c) = 2 r_c + 2 B / r_c³ > 0` makes the third
quadratic term `(f (r² f)' / 8) (cos θ φ' + ψ')²` in the radial geodesic equation strictly
positive-definite alongside the `θ'` and `φ'` terms), and `γ` is completely constant on `(a, b)`. -/
theorem scalarFlat_geodesic_const_r {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {a b r_c : ℝ} (hab : a < b) {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hr : ∀ t ∈ Ioo a b, coordCurveOf γ t 0 = r_c) :
    scalarFlatRadius n B < r_c ∧
      (∀ t ∈ Ioo a b,
        deriv (fun τ ↦ coordCurveOf γ τ 1) t = 0 ∧
        deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0 ∧
        deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0) ∧
      ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, coordCurveOf γ t = coordCurveOf γ t' ∧ γ t = γ t' := by
  obtain ⟨hθ_c2, hφ_c2, hψ_c2, _, _, _, heq_r⟩ :=
    (scalarFlat_geodesicODE_const_r n B hr).mp hγ
  have hdom0 : 0 < r_c ∧ 0 < scalarFlatPotential n B r_c := by
    have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ ((a + b) / 2)).ofWithMetric.2 with ⟨hr_pos0, _, _, hf_pos0⟩
    rw [← coordCurveOf_apply γ ((a + b) / 2), hr _ ht₀] at hr_pos0 hf_pos0
    exact ⟨hr_pos0, hf_pos0⟩
  rcases hdom0 with ⟨hr_pos0, hf_pos0⟩
  have hr_gt : scalarFlatRadius n B < r_c :=
    scalarFlatRadius_lt_of_pos_of_potential_pos hn hB hr_pos0 hf_pos0
  have hr2fp_eq : 2 * r_c * scalarFlatPotential n B r_c +
      r_c ^ 2 * deriv (scalarFlatPotential n B) r_c = 2 * r_c + 2 * B / r_c ^ 3 := by
    have hd1 := hasDerivAt_sq_mul_scalarFlatPotential n B hr_pos0.ne'
    have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r_c) r_c :=
      ((hasDerivAt_id' r_c).fun_pow 2).congr_deriv (by ring)
    have hd_f : HasDerivAt (scalarFlatPotential n B) (deriv (scalarFlatPotential n B) r_c) r_c :=
      (hasDerivAt_scalarFlatPotential n B hr_pos0.ne').congr_deriv
        (deriv_scalarFlatPotential n B hr_pos0.ne').symm
    exact (hd_sq.mul hd_f).unique hd1
  have hr2fp_pos : 0 < 2 * r_c * scalarFlatPotential n B r_c +
      r_c ^ 2 * deriv (scalarFlatPotential n B) r_c := by
    rw [hr2fp_eq]
    positivity
  have hderiv_zero : ∀ t ∈ Ioo a b,
      deriv (fun τ ↦ coordCurveOf γ τ 1) t = 0 ∧
      deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0 ∧
      deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0 := by
    intro t ht
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ t).ofWithMetric.2 with ⟨_, hθ0, hθπ, _⟩
    change 0 < (γ t).ofWithMetric.1 1 at hθ0
    change (γ t).ofWithMetric.1 1 < π at hθπ
    rw [← coordCurveOf_apply] at hθ0 hθπ
    have hsin_pos : 0 < sin (coordCurveOf γ t 1) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hsum := heq_r t ht
    dsimp only at hsum
    let dθ := deriv (fun τ ↦ coordCurveOf γ τ 1) t
    let dφ := deriv (fun τ ↦ coordCurveOf γ τ 2) t
    let dψ := deriv (fun τ ↦ coordCurveOf γ τ 3) t
    have hc1 : 0 < r_c * scalarFlatPotential n B r_c / 4 := by positivity
    have hc2 : 0 < (r_c * scalarFlatPotential n B r_c / 4) * sin (coordCurveOf γ t 1) ^ 2 :=
      mul_pos hc1 (sq_pos_of_pos hsin_pos)
    have hc3 : 0 < scalarFlatPotential n B r_c *
        (2 * r_c * scalarFlatPotential n B r_c +
          r_c ^ 2 * deriv (scalarFlatPotential n B) r_c) / 8 := by positivity
    have ht1 : 0 ≤ (r_c * scalarFlatPotential n B r_c / 4) * dθ ^ 2 :=
      mul_nonneg hc1.le (sq_nonneg _)
    have ht2 : 0 ≤ (r_c * scalarFlatPotential n B r_c / 4) *
        sin (coordCurveOf γ t 1) ^ 2 * dφ ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    have ht3 : 0 ≤ (scalarFlatPotential n B r_c *
        (2 * r_c * scalarFlatPotential n B r_c +
          r_c ^ 2 * deriv (scalarFlatPotential n B) r_c) / 8) *
        (cos (coordCurveOf γ t 1) * dφ + dψ) ^ 2 := mul_nonneg hc3.le (sq_nonneg _)
    have hdθ0 : dθ = 0 := by
      have hsq0 : dθ ^ 2 = 0 :=
        (mul_eq_zero.mp (by linarith : (r_c * scalarFlatPotential n B r_c / 4) * dθ ^ 2 = 0))
          |>.resolve_left hc1.ne'
      exact sq_eq_zero_iff.mp hsq0
    have hdφ0 : dφ = 0 := by
      have hsq0 : dφ ^ 2 = 0 :=
        (mul_eq_zero.mp (by
          linarith : (r_c * scalarFlatPotential n B r_c / 4) *
            sin (coordCurveOf γ t 1) ^ 2 * dφ ^ 2 = 0)).resolve_left hc2.ne'
      exact sq_eq_zero_iff.mp hsq0
    have hdψ0 : dψ = 0 := by
      have hsq0 : (cos (coordCurveOf γ t 1) * dφ + dψ) ^ 2 = 0 :=
        (mul_eq_zero.mp (by
          linarith : (scalarFlatPotential n B r_c *
            (2 * r_c * scalarFlatPotential n B r_c +
              r_c ^ 2 * deriv (scalarFlatPotential n B) r_c) / 8) *
            (cos (coordCurveOf γ t 1) * dφ + dψ) ^ 2 = 0)).resolve_left hc3.ne'
      have hlin := sq_eq_zero_iff.mp hsq0
      rw [hdφ0, mul_zero, zero_add] at hlin
      exact hlin
    exact ⟨hdθ0, hdφ0, hdψ0⟩
  refine ⟨hr_gt, hderiv_zero, fun t ht t' ht' ↦ ?_⟩
  have hθ_eq : coordCurveOf γ t 1 = coordCurveOf γ t' 1 :=
    eq_const_of_hasDerivAt_zero_Ioo
      (fun τ hτ ↦ (hderiv_zero τ hτ).1 ▸
        (differentiableAt_of_contDiffOn_two_Ioo hθ_c2 hτ).hasDerivAt) ht ht'
  have hφ_eq : coordCurveOf γ t 2 = coordCurveOf γ t' 2 :=
    eq_const_of_hasDerivAt_zero_Ioo
      (fun τ hτ ↦ (hderiv_zero τ hτ).2.1 ▸
        (differentiableAt_of_contDiffOn_two_Ioo hφ_c2 hτ).hasDerivAt) ht ht'
  have hψ_eq : coordCurveOf γ t 3 = coordCurveOf γ t' 3 :=
    eq_const_of_hasDerivAt_zero_Ioo
      (fun τ hτ ↦ (hderiv_zero τ hτ).2.2 ▸
        (differentiableAt_of_contDiffOn_two_Ioo hψ_c2 hτ).hasDerivAt) ht ht'
  have hc_eq : coordCurveOf γ t = coordCurveOf γ t' := by
    ext i
    fin_cases i
    · exact (hr t ht).trans (hr t' ht').symm
    · exact hθ_eq
    · exact hφ_eq
    · exact hψ_eq
  exact ⟨hc_eq, eguchiHansonSpace_ext (by simpa [coordCurveOf_apply] using hc_eq)⟩

/-- Boundary-limit formulation of the repaired constant-`r` geodesic classification: if a geodesic
`γ : ℝ → scalarFlatSpace n B` (`n ≥ 2`, `B > 0`) on `(a, b)` has constant radial coordinate `r_c`
and limiting values `θ → θ₁`, `φ → φ₁`, `ψ → ψ₁`, and `deriv ψ → ψ₀` along `𝓝[Ioo a b] t₁` at
`t₁ ∈ [a, b]`, then necessarily `ψ₀ = 0` and `coordCurveOf γ t = mkCoord r_c θ₁ φ₁ ψ₁` for all
`t ∈ (a, b)`. -/
theorem scalarFlat_geodesic_const_r_of_tendsto {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {a b t₁ r_c θ₁ φ₁ ψ₁ ψ₀ : ℝ} (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hr : ∀ t ∈ Ioo a b, coordCurveOf γ t 0 = r_c)
    (hθ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo a b] t₁) (𝓝 θ₁))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hdψ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₀)) :
    ψ₀ = 0 ∧ ∀ t ∈ Ioo a b, coordCurveOf γ t = mkCoord r_c θ₁ φ₁ ψ₁ := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  obtain ⟨_, hderiv_zero, hconst⟩ := scalarFlat_geodesic_const_r hn hB hab hγ hr
  have hψ₀ : ψ₀ = 0 := by
    have h0 : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
        (Eventually.of_forall fun τ hτ ↦ (hderiv_zero τ hτ).2.2.symm))
    exact tendsto_nhds_unique hdψ_lim h0
  refine ⟨hψ₀, fun t ht ↦ ?_⟩
  have hcoord (i : Fin 4) {L : ℝ}
      (hlim : Tendsto (fun τ ↦ coordCurveOf γ τ i) (𝓝[Ioo a b] t₁) (𝓝 L)) :
      coordCurveOf γ t i = L := by
    have hc : Tendsto (fun τ ↦ coordCurveOf γ τ i) (𝓝[Ioo a b] t₁) (𝓝 (coordCurveOf γ t i)) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
        (Eventually.of_forall fun τ hτ ↦ congrArg (· i) (hconst t ht τ hτ).1))
    exact tendsto_nhds_unique hc hlim
  ext i
  fin_cases i
  · exact (hr t ht).trans (mkCoord_zero ..).symm
  · exact (hcoord 1 hθ_lim).trans (mkCoord_one ..).symm
  · exact (hcoord 2 hφ_lim).trans (mkCoord_two ..).symm
  · exact (hcoord 3 hψ_lim).trans (mkCoord_three ..).symm

/-- Converse to `scalarFlat_geodesic_const_r`: for any `n ≥ 2`, `B > 0`, constant radius
`r_c > scalarFlatRadius n B`, polar angle `θ₁ ∈ (0, π)`, and angles `φ₁, ψ₁ : ℝ`, the coordinate
point `mkCoord r_c θ₁ φ₁ ψ₁` lies in `EguchiHansonDomain` and the constant curve at that point is a
geodesic on `scalarFlatSpace n B` over any open set `s ⊆ ℝ`. -/
theorem isGeodesicCurveOn_const_scalarFlatSpace {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {r_c θ₁ : ℝ} (hr_c : scalarFlatRadius n B < r_c) (hθ₁ : θ₁ ∈ Ioo 0 π) (φ₁ ψ₁ : ℝ)
    {s : Set ℝ} (hs : IsOpen s) :
    ∃ hdom : mkCoord r_c θ₁ φ₁ ψ₁ ∈
        EguchiHansonDomain (scalarFlatPotential n B)
          (contDiffOn_scalarFlatPotential n B).continuousOn,
      TauCeti.Manifold.IsGeodesicCurveOn coordModel
        (fun _ : ℝ ↦ mkEguchiHansonPoint (contDiffOn_scalarFlatPotential n B)
          (mkCoord r_c θ₁ φ₁ ψ₁) hdom) s := by
  have hr₀_pos := scalarFlatRadius_pos hn hB
  have hdom : mkCoord r_c θ₁ φ₁ ψ₁ ∈
      EguchiHansonDomain (scalarFlatPotential n B)
        (contDiffOn_scalarFlatPotential n B).continuousOn := by
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨hr₀_pos.trans hr_c, hθ₁.1, hθ₁.2, scalarFlatPotential_pos hn hB hr_c⟩
  refine ⟨hdom, ?_⟩
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) hs]
  let p := mkEguchiHansonPoint (contDiffOn_scalarFlatPotential n B) (mkCoord r_c θ₁ φ₁ ψ₁) hdom
  have hc_eq : coordCurveOf (fun _ : ℝ ↦ p) = fun _ : ℝ ↦ mkCoord r_c θ₁ φ₁ ψ₁ := by
    funext t
    rw [coordCurveOf_apply]
    exact coe_mkEguchiHansonPoint _ _ _
  rw [hc_eq]
  refine ⟨contDiffOn_const, ?_⟩
  have hdd (i : Fin 4) (t : ℝ) :
      deriv (deriv fun _ : ℝ ↦ mkCoord r_c θ₁ φ₁ ψ₁ i) t = 0 := by
    have hd : deriv (fun _ : ℝ ↦ mkCoord r_c θ₁ φ₁ ψ₁ i) = fun _ ↦ 0 := by
      ext τ; exact deriv_const τ _
    rw [hd]; exact deriv_const t (0 : ℝ)
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩ <;>
    (dsimp only; simp only [deriv_const, hdd]; ring)

/-! ### Subsection 3.6: Geodesics for Constant Azimuthal Coordinate `φ` -/

/-- Global dichotomy for scalar-flat Eguchi-Hanson-type geodesics with constant azimuthal
coordinate `φ(t) = φ₁` on `(a, b)`: either `deriv θ = 0` throughout `(a, b)` (so `θ` is globally
constant on `(a, b)`) or `deriv ψ = 0` throughout `(a, b)` (so `ψ` is globally constant on
`(a, b)`). -/
theorem scalarFlat_const_phi_dichotomy (n : ℕ) (B : ℝ) {a b φ₁ : ℝ} (hab : a < b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁) :
    ((∀ t ∈ Ioo a b, deriv (fun τ ↦ coordCurveOf γ τ 1) t = 0) ∧
      ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, coordCurveOf γ t 1 = coordCurveOf γ t' 1) ∨
    ((∀ t ∈ Ioo a b, deriv (fun τ ↦ coordCurveOf γ τ 3) t = 0) ∧
      ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, coordCurveOf γ t 3 = coordCurveOf γ t' 3) := by
  obtain ⟨hc, hode⟩ :=
    (isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo).mp hγ
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let θ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 1
  let φ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 2
  let ψ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 3
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr_c2 : ContDiffOn ℝ 2 r (Ioo a b) := contDiffOn_coord_proj hc 0
  have hθ_c2 : ContDiffOn ℝ 2 θ (Ioo a b) := contDiffOn_coord_proj hc 1
  have hψ_c2 : ContDiffOn ℝ 2 ψ (Ioo a b) := contDiffOn_coord_proj hc 3
  have hdom (t : ℝ) (ht : t ∈ Ioo a b) : 0 < r t ∧ 0 < θ t ∧ θ t < π ∧ 0 < f (r t) := by
    have hmem := (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ t).ofWithMetric.2
    simpa only [r, θ, f, coordCurveOf_apply] using hmem
  have hdφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv φ t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hφ ht
  have hddφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv φ) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hφ ht
  -- Pointwise orthogonality `θ'(t) * ψ'(t) = 0` from the `φ`-geodesic equation.
  have hprod_zero : ∀ t ∈ Ioo a b, deriv θ t * deriv ψ t = 0 := by
    intro t ht
    have h2 := hode.eq_phi t ht
    rw [hddφ t ht, hdφ t ht] at h2
    rcases hdom t ht with ⟨_, hθ0, hθπ, hf_pos⟩
    have hsin_pos : 0 < sin (θ t) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hcoeff_ne : f (r t) / sin (θ t) ≠ 0 := (div_pos hf_pos hsin_pos).ne'
    have hm : (f (r t) / sin (θ t)) * (deriv θ t * deriv ψ t) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left hcoeff_ne
  -- First integral `r(t)² * θ'(t) = const` from the `θ`-geodesic equation.
  have hθ_ode : ∀ t ∈ Ioo a b, deriv (deriv θ) t + (2 / r t) * deriv r t * deriv θ t = 0 := by
    intro t ht
    have h1 := hode.eq_theta t ht
    rw [hdφ t ht] at h1
    linarith
  have hθ_const : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, r t ^ 2 * deriv θ t = r t' ^ 2 * deriv θ t' :=
    fun t ht t' ht' ↦
      sq_mul_deriv_const_of_ode hr_c2 hθ_c2 (fun τ hτ ↦ (hdom τ hτ).1) hθ_ode ht ht'
  -- First integral `r(t)² * f(r(t)) * ψ'(t) = const` from the `ψ`-geodesic equation.
  have hψ_const : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b,
      r t ^ 2 * f (r t) * deriv ψ t = r t' ^ 2 * f (r t') * deriv ψ t' := by
    have hconst_fun : ∀ τ ∈ Ioo a b, HasDerivAt (fun s ↦ r s ^ 2 * f (r s) * deriv ψ s) 0 τ := by
      intro τ hτ
      rcases hdom τ hτ with ⟨hr_pos, _, _, hf_pos⟩
      have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
      have hddψ_at := (differentiableAt_deriv_of_contDiffOn_two_Ioo hψ_c2 hτ).hasDerivAt
      have hdf_at : HasDerivAt f (deriv f (r τ)) (r τ) :=
        (hasDerivAt_scalarFlatPotential n B hr_pos.ne').congr_deriv
          (deriv_scalarFlatPotential n B hr_pos.ne').symm
      have hr2_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
        (hdr_at.fun_pow 2).congr_deriv (by ring)
      have hr2f_at : HasDerivAt (fun s ↦ r s ^ 2 * f (r s))
          ((2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) * deriv r τ) τ :=
        (hr2_at.mul (hdf_at.comp τ hdr_at)).congr_deriv (by dsimp only [Function.comp_def]; ring)
      refine (hr2f_at.mul hddψ_at).congr_deriv ?_
      have h3 : deriv (deriv ψ) τ +
          (deriv f (r τ) / f (r τ)) * cos (θ τ) * deriv r τ * deriv φ τ +
          ((2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) / (r τ ^ 2 * f (r τ))) *
            deriv r τ * deriv ψ τ +
          (((f (r τ) - 1) * cos (θ τ) ^ 2 - 1) / sin (θ τ)) * deriv θ τ * deriv φ τ +
          f (r τ) * (cos (θ τ) / sin (θ τ)) * deriv θ τ * deriv ψ τ = 0 :=
        hode.eq_psi τ hτ
      have hθψ : f (r τ) * (cos (θ τ) / sin (θ τ)) * deriv θ τ * deriv ψ τ = 0 := by
        calc f (r τ) * (cos (θ τ) / sin (θ τ)) * deriv θ τ * deriv ψ τ
          = f (r τ) * (cos (θ τ) / sin (θ τ)) * (deriv θ τ * deriv ψ τ) := by ring
        _ = 0 := by rw [hprod_zero τ hτ, mul_zero]
      rw [hdφ τ hτ, hθψ] at h3
      simp only [mul_zero, add_zero] at h3
      have hr_ne : r τ ≠ 0 := hr_pos.ne'
      have hf_ne : f (r τ) ≠ 0 := hf_pos.ne'
      have hmul := congrArg (r τ ^ 2 * f (r τ) * ·) h3
      field_simp [hr_ne, hf_ne] at hmul
      nlinarith
    exact fun t ht t' ht' ↦ eq_const_of_hasDerivAt_zero_Ioo hconst_fun ht ht'
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases mul_eq_zero.mp (hprod_zero ((a + b) / 2) ht₀) with hdθ0 | hdψ0
  · left
    have hall : ∀ t ∈ Ioo a b, deriv θ t = 0 := by
      intro t ht
      have hmul := hθ_const t ht ((a + b) / 2) ht₀
      rw [hdθ0, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (hdom t ht).1.ne')
    refine ⟨hall, fun t ht t' ht' ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (differentiableAt_of_contDiffOn_two_Ioo hθ_c2 hτ).differentiableWithinAt)
      (fun τ hτ ↦ hall τ hτ) ht ht'⟩
  · right
    have hall : ∀ t ∈ Ioo a b, deriv ψ t = 0 := by
      intro t ht
      have hmul := hψ_const t ht ((a + b) / 2) ht₀
      rw [hdψ0, mul_zero] at hmul
      have hpos : 0 < r t ^ 2 * f (r t) :=
        mul_pos (sq_pos_of_pos (hdom t ht).1) (hdom t ht).2.2.2
      exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    refine ⟨hall, fun t ht t' ht' ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (differentiableAt_of_contDiffOn_two_Ioo hψ_c2 hτ).differentiableWithinAt)
      (fun τ hτ ↦ hall τ hτ) ht ht'⟩

end Papers.arxiv_2305_18621
