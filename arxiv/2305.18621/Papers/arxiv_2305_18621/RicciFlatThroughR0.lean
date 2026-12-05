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

public import Papers.arxiv_2305_18621.RicciFlatFirstIntegrals
public import Papers.arxiv_2305_18621.ScalarFlatAngular

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ClusterPt

/-!
# Closed-Form Constant-`θ` Trajectories Passing Through `B^(1/4)` (Theorem 4.2)

This module formalizes Theorem 4.2 (repaired, unlabeled theorem at the end of Section 4 of
`arXiv:2305.18621v1`) for constant-`θ` geodesics on `ricciFlatSpace B` passing through the
removable singularity `B^(1/4)`.

## Main declarations

* `Papers.arxiv_2305_18621.ricciFlat_geodesic_const_theta_through_r0_of_phi0_ne_zero`:
  core `φ₀ ≠ 0` form of Theorem 4.2 proving `θ₁ = π / 2`, `ψ = ψ₁` constant, and reducing `t(r)`
  and `φ(r)` to Theorem 3.4 at `n = 2`.
* `Papers.arxiv_2305_18621.ricciFlat_geodesic_const_theta_through_r0`: literal nonconstant-`φ`
  formulation matching `main.tex:725-752`.

## Source correspondence

* Section 4 of `arXiv:2305.18621v1`: Theorem 4.2 (unlabeled theorem at the end of Section 4,
  `main.tex:725-752`).

## Formalization Notes

* Theorem 4.2 (`main.tex:725-752`): requires `r₁ > B^(1/4) |φ₀| / 2` and uses `B * φ₀²` and
  `B^(1/4)` in `t(r)` (source printed `r₀⁴ θ₀²` and undefined `r₀`); additionally, finiteness of
  `|r'| / √f` at `r → B^(1/4)` in the energy integral directly forces `cos θ₁ = 0` (`θ₁ = π / 2`)
  throughout the regime `r₁ > B^(1/4) |φ₀| / 2`.
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-- Core `φ₀ ≠ 0` closed-form solution for a geodesic on `ricciFlatSpace B` over `(a, b)` with
constant polar angle `θ = θ₁`, `φ₀ ≠ 0`, `r₁ > B^(1/4) |φ₀| / 2`, radial monotonicity
`ε ∈ {1, -1}`, and boundary limits as `r → B^(1/4)`: necessarily `θ₁ = π / 2`, `ψ = ψ₁` is
constant, and `t(r)` and `φ(r)` match the `n = 2` equatorial scalar-flat formulas with
denominator `√(4 r₁² r² - B φ₀²)`. -/
theorem ricciFlat_geodesic_const_theta_through_r0_of_phi0_ne_zero
    {B r₁ φ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hB : 0 < B) (hr₁ : ricciFlatRadius B * |φ₀| / 2 < r₁) (hφ₀ : φ₀ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → ricciFlatSpace B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁) (𝓝 (ricciFlatRadius B)))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hdφ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₀))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(ricciFlatPotential B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 √(r₁ ^ 2 - √B * φ₀ ^ 2 / 4))) :
    θ₁ = π / 2 ∧
      (∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) ∧
      ∀ t ∈ Ioo a b,
        let r₀ := ricciFlatRadius B
        let rt := coordCurveOf γ t 0
        let α := arcsin √((4 * r₁ ^ 2 * rt ^ 2 - 4 * √B * r₁ ^ 2) /
          (4 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2))
        let k := √(1 / 2 + √B * φ₀ ^ 2 / (8 * r₁ ^ 2))
        t = t₁ + (ε / r₁) *
          (2 * r₁ * √(rt ^ 4 - B) / √(4 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2) -
            √2 * r₀ * TauCeti.Real.legendreE α k +
            (r₀ / √2) * TauCeti.Real.legendreF α k) ∧
        coordCurveOf γ t 2 = φ₁ +
          (ε * r₀ * φ₀ / (√2 * r₁)) * TauCeti.Real.legendreF α k := by
  have : (𝓝[Ioo a b] t₁).NeBot := ricciFlat_nhdsWithin_Ioo_neBot hab ht₁
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let φ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 2
  let ψ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 3
  let f : ℝ → ℝ := ricciFlatPotential B
  let r₀ : ℝ := ricciFlatRadius B
  have hr₀_pos : 0 < r₀ := ricciFlatRadius_pos hB
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ r₀ * |φ₀| / 2 := by positivity
    linarith
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ ∧ 0 < f (r τ) ∧ r₀ < r τ := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hrp, _, _, hfp⟩
    have hrp' : 0 < r τ := by simpa only [r, coordCurveOf_apply] using hrp
    have hfp' : 0 < f (r τ) := by simpa only [r, f, coordCurveOf_apply] using hfp
    exact ⟨hrp', hfp', ricciFlatRadius_lt_of_pos_of_potential_pos hB hrp' hfp'⟩
  have hθ_mem : θ₁ ∈ Ioo 0 π := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ ((a + b) / 2)).ofWithMetric.2 with ⟨_, hθ0, hθπ, _⟩
    change 0 < (γ ((a + b) / 2)).ofWithMetric.1 1 at hθ0
    change (γ ((a + b) / 2)).ofWithMetric.1 1 < π at hθπ
    rw [← coordCurveOf_apply γ _, hθ _ ht₀] at hθ0 hθπ
    exact ⟨hθ0, hθπ⟩
  obtain ⟨hc, _⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
    (contDiffOn_ricciFlatPotential B) isOpen_Ioo).mp hγ
  have hr_c2 : ContDiffOn ℝ 2 r (Ioo a b) := ricciFlat_contDiffOn_coord_proj hc 0
  have hφ_c2 : ContDiffOn ℝ 2 φ (Ioo a b) := ricciFlat_contDiffOn_coord_proj hc 2
  have hψ_c2 : ContDiffOn ℝ 2 ψ (Ioo a b) := ricciFlat_contDiffOn_coord_proj hc 3
  have hred := ricciFlat_geodesicODE_const_theta isOpen_Ioo hγ hθ
  -- Step 1: First integral `r(τ)² * φ'(τ) = √B * φ₀` and dichotomy relation `\ref{eqf1}`.
  have hφ_first : ∀ τ ∈ Ioo a b, r τ ^ 2 * deriv φ τ = √B * φ₀ := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b, r s ^ 2 * deriv φ s = r τ ^ 2 * deriv φ τ := fun s hs ↦
      ricciFlat_sq_mul_deriv_phi_const hr_c2 hφ_c2 (fun u hu ↦ (hdom u hu).1) hred.eq23 hs hτ
    have hlim_const : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁)
        (𝓝 (r τ ^ 2 * deriv φ τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    have hlim_val : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁) (𝓝 (√B * φ₀)) := by
      have h := (hr_lim.pow 2).mul hdφ_lim
      rwa [ricciFlatRadius_sq hB.le] at h
    exact tendsto_nhds_unique hlim_const hlim_val
  have hψ_rel : ∀ τ ∈ Ioo a b,
      (f (r τ) - 1) * cos θ₁ * deriv φ τ + f (r τ) * deriv ψ τ = 0 := by
    rcases ricciFlat_const_theta_dichotomy hγ hθ with hφ0 | hrel
    · exfalso
      have h0 := hφ0 ((a + b) / 2) ht₀
      have h1 := hφ_first ((a + b) / 2) ht₀
      rw [h0, mul_zero] at h1
      exact mul_ne_zero (sqrt_pos.mpr hB).ne' hφ₀ h1.symm
    · exact hrel
  -- Step 2: Energy conservation forces `cos θ₁ = 0`, hence `θ₁ = π / 2` and `ψ = ψ₁` constant.
  let E : ℝ → ℝ := fun τ ↦
    deriv r τ ^ 2 / f (r τ) + B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r τ ^ 2) +
      B * φ₀ ^ 2 * cos θ₁ ^ 2 / (4 * r τ ^ 2 * f (r τ))
  have hE_deriv : ∀ τ ∈ Ioo a b, HasDerivAt E 0 τ := by
    have hE0 := ricciFlat_const_theta_energy_deriv_zero hr_c2 (fun u hu ↦ (hdom u hu).1)
      (fun u hu ↦ (hdom u hu).2.1) hφ_first hψ_rel hred.eq21
    have hEq : (fun s ↦
        deriv r s ^ 2 / ricciFlatPotential B (r s) +
          (√B * φ₀) ^ 2 * sin θ₁ ^ 2 / (4 * r s ^ 2) +
          (√B * φ₀) ^ 2 * cos θ₁ ^ 2 / (4 * r s ^ 2 * ricciFlatPotential B (r s))) = E := by
      funext s
      dsimp only [E, f]
      rw [mul_pow, sq_sqrt hB.le]
    rwa [hEq] at hE0
  let E₀ : ℝ := E ((a + b) / 2)
  have hE_eq : ∀ τ ∈ Ioo a b, E τ = E₀ := fun τ hτ ↦
    ricciFlat_eq_const_of_hasDerivAt_zero_Ioo hE_deriv hτ ht₀
  have hdr_sq_lim : Tendsto (fun τ ↦ deriv r τ ^ 2 / f (r τ)) (𝓝[Ioo a b] t₁)
      (𝓝 (r₁ ^ 2 - √B * φ₀ ^ 2 / 4)) := by
    have hnn : 0 ≤ r₁ ^ 2 - √B * φ₀ ^ 2 / 4 := by
      have hmul : r₀ * |φ₀| / 2 < r₁ := hr₁
      have hsq : (r₀ * |φ₀| / 2) ^ 2 < r₁ ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_pos hr₁_pos]; exact hmul)
      rw [div_pow, mul_pow, sq_abs, ricciFlatRadius_sq hB.le] at hsq
      linarith
    have h1 := hdr_lim.pow 2
    rw [sq_sqrt hnn] at h1
    refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    rw [div_pow, sq_abs, sq_sqrt (hdom τ hτ).2.1.le]
  have hf_lim : Tendsto (fun τ ↦ f (r τ)) (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont : ContinuousAt f r₀ :=
      (contDiffOn_ricciFlatPotential B).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr₀_pos)
    have ht := hcont.tendsto.comp hr_lim
    have hfz : f r₀ = 0 := by
      dsimp only [f, r₀]
      rw [← ricciFlatPotential_eq_scalarFlatPotential, ← scalarFlatRadius_two]
      exact scalarFlatPotential_self_eq_zero le_rfl hB
    rwa [hfz] at ht
  have hsin_lim : Tendsto (fun τ ↦ B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 (√B * φ₀ ^ 2 * sin θ₁ ^ 2 / 4)) := by
    have h := (tendsto_const_nhds (x := B * φ₀ ^ 2 * sin θ₁ ^ 2)).div
      ((hr_lim.pow 2).const_mul 4) (by positivity)
    have heq : B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₀ ^ 2) = √B * φ₀ ^ 2 * sin θ₁ ^ 2 / 4 := by
      dsimp only [r₀]
      rw [ricciFlatRadius_sq hB.le]
      field_simp [(sqrt_pos.mpr hB).ne']
      rw [sq_sqrt hB.le]
      ring
    rwa [heq] at h
  have hcos_zero : cos θ₁ = 0 := by
    have hden_lim : Tendsto (fun τ ↦ 4 * r τ ^ 2 * f (r τ)) (𝓝[Ioo a b] t₁) (𝓝 0) := by
      simpa only [mul_zero] using ((hr_lim.pow 2).const_mul 4).mul hf_lim
    have hrem_lim : Tendsto (fun τ ↦ B * φ₀ ^ 2 * cos θ₁ ^ 2 / (4 * r τ ^ 2 * f (r τ)))
        (𝓝[Ioo a b] t₁) (𝓝 (E₀ - (r₁ ^ 2 - √B * φ₀ ^ 2 / 4) - √B * φ₀ ^ 2 * sin θ₁ ^ 2 / 4)) := by
      have hsub := ((tendsto_const_nhds (x := E₀)).sub hdr_sq_lim).sub hsin_lim
      refine hsub.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
      linarith [hE_eq τ hτ]
    have hprod := hden_lim.mul hrem_lim
    rw [zero_mul] at hprod
    have hconst : Tendsto (fun τ ↦ (4 * r τ ^ 2 * f (r τ)) *
        (B * φ₀ ^ 2 * cos θ₁ ^ 2 / (4 * r τ ^ 2 * f (r τ))))
        (𝓝[Ioo a b] t₁) (𝓝 (B * φ₀ ^ 2 * cos θ₁ ^ 2)) := by
      refine tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
      field_simp [(hdom τ hτ).1.ne', (hdom τ hτ).2.1.ne']
    have hzero := tendsto_nhds_unique hconst hprod
    have hcsq : cos θ₁ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hB.ne' (pow_ne_zero 2 hφ₀))
    exact sq_eq_zero_iff.mp hcsq
  have hθ_eq : θ₁ = π / 2 :=
    strictAntiOn_cos.injOn ⟨hθ_mem.1.le, hθ_mem.2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩
      (hcos_zero.trans cos_pi_div_two.symm)
  have hψ_const : ∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁ := by
    have hdψ_zero : ∀ τ ∈ Ioo a b, deriv ψ τ = 0 := by
      intro τ hτ
      have hrel := hψ_rel τ hτ
      rw [hθ_eq, cos_pi_div_two, mul_zero, zero_mul, zero_add] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (hdom τ hτ).2.1.ne'
    intro t ht
    have hconst : ∀ s ∈ Ioo a b, ψ s = ψ t := fun s hs ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun τ hτ ↦
          (ricciFlat_differentiableAt_of_contDiffOn_two hψ_c2 hτ).differentiableWithinAt)
        hdψ_zero hs ht
    have hlim_const : Tendsto ψ (𝓝[Ioo a b] t₁) (𝓝 (ψ t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hψ_lim
  -- Step 3: Transport `γ` onto `scalarFlatSpace 2 B` and reduce to Theorem 3.4 at `n = 2`.
  have hθ_pi : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = π / 2 := fun t ht ↦ (hθ t ht).trans hθ_eq
  have hr₁' : scalarFlatRadius 2 B * |φ₀| / 2 < r₁ := by rwa [scalarFlatRadius_two]
  have hp₀_dom : coordCurveOf γ ((a + b) / 2) ∈
      EguchiHansonDomain (scalarFlatPotential 2 B)
        (contDiffOn_scalarFlatPotential 2 B).continuousOn := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ ((a + b) / 2)).ofWithMetric.2 with ⟨h0, h1, h2, h3⟩
    rw [mem_eguchiHansonDomain_iff, coordCurveOf_apply, ricciFlatPotential_eq_scalarFlatPotential]
    exact ⟨h0, h1, h2, h3⟩
  let p₀ : scalarFlatSpace 2 B :=
    mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 B) (coordCurveOf γ ((a + b) / 2)) hp₀_dom
  let γ₂ : ℝ → scalarFlatSpace 2 B :=
    mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 B) p₀
      (fun t ↦ coordCurveOf γ t 0) (fun t ↦ coordCurveOf γ t 1)
      (fun t ↦ coordCurveOf γ t 2) (fun t ↦ coordCurveOf γ t 3)
  have hdom₂ : ∀ t ∈ Ioo a b,
      mkCoord (coordCurveOf γ t 0) (coordCurveOf γ t 1)
          (coordCurveOf γ t 2) (coordCurveOf γ t 3) ∈
        EguchiHansonDomain (scalarFlatPotential 2 B)
          (contDiffOn_scalarFlatPotential 2 B).continuousOn := by
    intro t ht
    have hmk : mkCoord (coordCurveOf γ t 0) (coordCurveOf γ t 1)
        (coordCurveOf γ t 2) (coordCurveOf γ t 3) = coordCurveOf γ t := by
      ext i
      fin_cases i <;> simp
    rw [hmk]
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ t).ofWithMetric.2 with ⟨h0, h1, h2, h3⟩
    rw [mem_eguchiHansonDomain_iff, coordCurveOf_apply, ricciFlatPotential_eq_scalarFlatPotential]
    exact ⟨h0, h1, h2, h3⟩
  have hcoord₂ : ∀ t ∈ Ioo a b, coordCurveOf γ₂ t = coordCurveOf γ t := by
    intro t ht
    rw [coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom₂ t ht)]
    ext i
    fin_cases i <;> simp
  have hθ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) (Ioo a b) :=
    ricciFlat_contDiffOn_coord_proj hc 1
  have hγ₂ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ₂ (Ioo a b) := by
    obtain ⟨_, hode⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
      (contDiffOn_ricciFlatPotential B) isOpen_Ioo).mp hγ
    rw [mkEguchiHansonCurve_isGeodesicCurveOn_iff (contDiffOn_scalarFlatPotential 2 B) p₀
      isOpen_Ioo hdom₂]
    have hf_eq : scalarFlatPotential 2 B = ricciFlatPotential B :=
      funext fun x ↦ ricciFlatPotential_eq_scalarFlatPotential B x
    refine ⟨hr_c2, hθ_c2, hφ_c2, hψ_c2, ?_⟩
    simpa only [hf_eq] using hode
  have hθ_pi₂ : ∀ t ∈ Ioo a b, coordCurveOf γ₂ t 1 = π / 2 := fun t ht ↦ by
    rw [hcoord₂ t ht, hθ_pi t ht]
  have hψ_const₂ : ∀ t ∈ Ioo a b, coordCurveOf γ₂ t 3 = ψ₁ := fun t ht ↦ by
    rw [hcoord₂ t ht, hψ_const t ht]
  have heq₀ : EqOn (fun τ ↦ coordCurveOf γ₂ τ 0) r (Ioo a b) := fun t ht ↦ by
    dsimp only; rw [hcoord₂ t ht]
  have heq₂ : EqOn (fun τ ↦ coordCurveOf γ₂ τ 2) φ (Ioo a b) := fun t ht ↦ by
    dsimp only; rw [hcoord₂ t ht]
  have hε_dr₂ : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ₂ τ 0) t := by
    intro t ht
    rw [(heq₀.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact hε_dr t ht
  have hr_lim₂ : Tendsto (fun τ ↦ coordCurveOf γ₂ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (scalarFlatRadius 2 B)) := by
    have h1 : Tendsto r (𝓝[Ioo a b] t₁) (𝓝 (scalarFlatRadius 2 B)) := by rwa [scalarFlatRadius_two]
    exact h1.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ (heq₀ ht).symm))
  have hφ_lim₂ : Tendsto (fun τ ↦ coordCurveOf γ₂ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁) :=
    hφ_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ (heq₂ ht).symm))
  have hdφ_lim₂ : Tendsto (deriv fun τ ↦ coordCurveOf γ₂ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₀) := by
    refine hdφ_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    exact (heq₂.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq.symm
  have hdr_lim₂ : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ₂ s 0) τ| /
        √(scalarFlatPotential 2 B (coordCurveOf γ₂ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 √(r₁ ^ 2 - scalarFlatRadius 2 B ^ 2 * φ₀ ^ 2 / 4)) := by
    have hdr_lim' : Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
          √(scalarFlatPotential 2 B (coordCurveOf γ τ 0)))
        (𝓝[Ioo a b] t₁)
        (𝓝 √(r₁ ^ 2 - scalarFlatRadius 2 B ^ 2 * φ₀ ^ 2 / 4)) := by
      simpa only [ricciFlatPotential_eq_scalarFlatPotential, scalarFlatRadius_two,
        ricciFlatRadius_sq hB.le] using hdr_lim
    refine hdr_lim'.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    dsimp only
    have hrt : coordCurveOf γ₂ t 0 = coordCurveOf γ t 0 := heq₀ ht
    rw [(heq₀.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq, hrt]
  obtain ⟨_, hsol⟩ := scalarFlat_geodesic_const_theta_psi (n := 2) le_rfl hB hr₁' hφ₀ hε hab ht₁
    hγ₂ hθ_pi₂ hψ_const₂ hε_dr₂ hr_lim₂ hφ_lim₂ hdφ_lim₂ hdr_lim₂
  refine ⟨hθ_eq, hψ_const, fun t ht ↦ ?_⟩
  have hsol_t := hsol t ht
  dsimp only at hsol_t
  rw [hcoord₂ t ht] at hsol_t
  rcases hsol_t with ⟨ht_eq, hφ_eq⟩
  have hr0_4 : r₀ ^ 4 = B := ricciFlatRadius_pow_four hB.le
  have hr0_2 : r₀ ^ 2 = √B := ricciFlatRadius_sq hB.le
  have hamp_eq :
      (4 * r₁ ^ 2 * coordCurveOf γ t 0 ^ 2 - 4 * scalarFlatRadius 2 B ^ 2 * r₁ ^ 2) /
          (4 * r₁ ^ 2 * coordCurveOf γ t 0 ^ 2 - scalarFlatRadius 2 B ^ 4 * φ₀ ^ 2) =
        (4 * r₁ ^ 2 * coordCurveOf γ t 0 ^ 2 - 4 * √B * r₁ ^ 2) /
          (4 * r₁ ^ 2 * coordCurveOf γ t 0 ^ 2 - B * φ₀ ^ 2) := by
    rw [scalarFlatRadius_two]
    dsimp only [r₀] at hr0_4 hr0_2
    rw [hr0_4, hr0_2]
  have hk_eq : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) +
      scalarFlatRadius 2 B ^ 2 * φ₀ ^ 2 / (4 * ((2 : ℕ) : ℝ) * r₁ ^ 2) =
      1 / 2 + √B * φ₀ ^ 2 / (8 * r₁ ^ 2) := by
    rw [scalarFlatRadius_two]
    dsimp only [r₀] at hr0_2
    rw [hr0_2]
    norm_num
  have hrad_eq : coordCurveOf γ t 0 ^ 4 + (((2 : ℕ) : ℝ) - 2) * scalarFlatRadius 2 B ^ 2 *
      coordCurveOf γ t 0 ^ 2 - B = coordCurveOf γ t 0 ^ 4 - B := by
    norm_num
  have hden_eq : 4 * r₁ ^ 2 * coordCurveOf γ t 0 ^ 2 - scalarFlatRadius 2 B ^ 4 * φ₀ ^ 2 =
      4 * r₁ ^ 2 * coordCurveOf γ t 0 ^ 2 - B * φ₀ ^ 2 := by
    rw [scalarFlatRadius_two]
    dsimp only [r₀] at hr0_4
    rw [hr0_4]
  dsimp only
  constructor
  · refine ht_eq.trans ?_
    rw [hamp_eq, hk_eq, hrad_eq, hden_eq, scalarFlatRadius_two]
    norm_num
  · refine hφ_eq.trans ?_
    rw [hamp_eq, hk_eq, scalarFlatRadius_two]
    norm_num

/-- Closed-form solution for a geodesic on `ricciFlatSpace B` over `(a, b)` with constant polar
angle `θ = θ₁`, nonconstant `φ`, `r₁ > B^(1/4) |φ₀| / 2`, radial monotonicity `ε ∈ {1, -1}`, and
boundary limits as `r → B^(1/4)`: necessarily `θ₁ = π / 2`, `ψ = ψ₁` is constant, and `t(r)`
and `φ(r)` match the `n = 2` equatorial closed-form formulas with denominator
`√(4 r₁² r² - B φ₀²)`. -/
theorem ricciFlat_geodesic_const_theta_through_r0 {B r₁ φ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hB : 0 < B) (hr₁ : ricciFlatRadius B * |φ₀| / 2 < r₁)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → ricciFlatSpace B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hφ_nonconst : ∃ t ∈ Ioo a b, ∃ t' ∈ Ioo a b, coordCurveOf γ t 2 ≠ coordCurveOf γ t' 2)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁) (𝓝 (ricciFlatRadius B)))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hdφ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₀))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(ricciFlatPotential B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 √(r₁ ^ 2 - √B * φ₀ ^ 2 / 4))) :
    θ₁ = π / 2 ∧
      (∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) ∧
      ∀ t ∈ Ioo a b,
        let r₀ := ricciFlatRadius B
        let rt := coordCurveOf γ t 0
        let α := arcsin √((4 * r₁ ^ 2 * rt ^ 2 - 4 * √B * r₁ ^ 2) /
          (4 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2))
        let k := √(1 / 2 + √B * φ₀ ^ 2 / (8 * r₁ ^ 2))
        t = t₁ + (ε / r₁) *
          (2 * r₁ * √(rt ^ 4 - B) / √(4 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2) -
            √2 * r₀ * TauCeti.Real.legendreE α k +
            (r₀ / √2) * TauCeti.Real.legendreF α k) ∧
        coordCurveOf γ t 2 = φ₁ +
          (ε * r₀ * φ₀ / (√2 * r₁)) * TauCeti.Real.legendreF α k := by
  have : (𝓝[Ioo a b] t₁).NeBot := ricciFlat_nhdsWithin_Ioo_neBot hab ht₁
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let φ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 2
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ := by
    have hrp := ((mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ τ).ofWithMetric.2).1
    simpa only [r, coordCurveOf_apply] using hrp
  obtain ⟨hc, _⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
    (contDiffOn_ricciFlatPotential B) isOpen_Ioo).mp hγ
  have hr_c2 : ContDiffOn ℝ 2 r (Ioo a b) := ricciFlat_contDiffOn_coord_proj hc 0
  have hφ_c2 : ContDiffOn ℝ 2 φ (Ioo a b) := ricciFlat_contDiffOn_coord_proj hc 2
  have hred := ricciFlat_geodesicODE_const_theta isOpen_Ioo hγ hθ
  have hφ₀ : φ₀ ≠ 0 := by
    intro hzero
    rcases hφ_nonconst with ⟨t, ht, t', ht', hne⟩
    have hconst : ∀ τ ∈ Ioo a b, deriv φ τ = 0 := by
      intro τ hτ
      have hsq_const : ∀ s ∈ Ioo a b, r s ^ 2 * deriv φ s = r τ ^ 2 * deriv φ τ := fun s hs ↦
        ricciFlat_sq_mul_deriv_phi_const hr_c2 hφ_c2 hdom hred.eq23 hs hτ
      have hlim_const : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁)
          (𝓝 (r τ ^ 2 * deriv φ τ)) :=
        tendsto_const_nhds.congr'
          (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hsq_const s hs).symm))
      have hlim_zero : Tendsto (fun s ↦ r s ^ 2 * deriv φ s) (𝓝[Ioo a b] t₁) (𝓝 0) := by
        dsimp only [r, φ]
        simpa [hzero] using (hr_lim.pow 2).mul hdφ_lim
      have hmul0 := tendsto_nhds_unique hlim_const hlim_zero
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 (hdom τ hτ).ne')
    have hfeq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦
        (ricciFlat_differentiableAt_of_contDiffOn_two hφ_c2 hτ).differentiableWithinAt)
      hconst ht ht'
    exact hne hfeq
  exact ricciFlat_geodesic_const_theta_through_r0_of_phi0_ne_zero hB hr₁ hφ₀ hε hab ht₁ hγ hθ
    hε_dr hr_lim hφ_lim hψ_lim hdφ_lim hdr_lim

end Papers.arxiv_2305_18621
