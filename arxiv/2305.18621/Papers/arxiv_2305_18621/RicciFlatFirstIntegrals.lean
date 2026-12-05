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
public import Papers.arxiv_2305_18621.RicciFlatSolutions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ClusterPt

/-!
# First Integrals and Elliptic-Primitive Evaluations for Ricci-Flat Constant-`θ` Geodesics

This module extracts the shared first-integral, root-ordering, and elliptic-primitive evaluation
lemmas needed to prove Theorems 4.1 and 4.2 of `arXiv:2305.18621v1` on `ricciFlatSpace B`.

## Main declarations

* `Papers.arxiv_2305_18621.ricciFlatRadius_lt_of_pos_of_potential_pos`: positive domain radius
  with positive Ricci-flat potential satisfies `ricciFlatRadius B < r`.
* `Papers.arxiv_2305_18621.ricciFlat_sq_mul_deriv_phi_const`: conserved angular momentum
  `r² φ' = const` from `\ref{eq23}`.
* `Papers.arxiv_2305_18621.ricciFlat_const_theta_energy_deriv_zero`: energy conservation
  `(r')² / f + C² sin² θ₁ / (4 r²) + C² cos² θ₁ / (4 r² f) = const`.
* `Papers.arxiv_2305_18621.ricciFlat_roots_strictMono`,
  `Papers.arxiv_2305_18621.ricciFlat_equatorial_rootU3_eq_sqrt`,
  `Papers.arxiv_2305_18621.ricciFlat_off_equatorial_rootU3_lt_sqrt`: ordering of the cubic
  roots `u₄ < 0 < u₃ < u₂`, `√B < u₂`, and position of `r_- = u₃` relative to `√B`.
* `Papers.arxiv_2305_18621.ricciFlat_ellipticAmplitude_eq`,
  `Papers.arxiv_2305_18621.ricciFlat_prim2_eval`,
  `Papers.arxiv_2305_18621.ricciFlat_primQuad_eval`: closed-form algebraic reductions of
  `ellipticAmplitude`, `ellipticCubicPrim2`, and `ellipticCubicPrimQuad` into Theorem 4.1 terms.

## Source correspondence

* Section 4 of `arXiv:2305.18621v1`: conserved angular momentum (`\ref{eq23}`), constant-`θ` energy
  conservation along `\ref{eq21}` and `\ref{eqf1}`, cubic root order and `r_-` vs. `√B`
  comparison, and elliptic-primitive reductions used in Theorem 4.1 (`\ref{thm6}`).

## Formalization Notes

* `ricciFlat_primQuad_eval` incorporates the repaired `1 / (2 * √2 * r₁ ^ 2)` prefactors on the
  `Π(h₁)` and `Π(h₂)` terms of Theorem 4.1 (`\ref{thm6}`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-! ### Calculus, Domain, and First-Integral Helpers -/

/-- Projecting a `C²` coordinate curve onto coordinate `i : Fin 4` preserves `C²` regularity. -/
theorem ricciFlat_contDiffOn_coord_proj {c : ℝ → CoordSpace} {s : Set ℝ}
    (hc : ContDiffOn ℝ 2 c s) (i : Fin 4) :
    ContDiffOn ℝ 2 (fun t ↦ c t i) s := by
  change ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i ∘ c) s
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hc

/-- A real function with zero derivative throughout `(a, b)` is constant on `(a, b)`. -/
theorem ricciFlat_eq_const_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) {t t' : ℝ}
    (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    g t = g t' :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ ↦ (hg τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hg τ hτ).deriv) ht ht'

/-- A `C²` real function on `(a, b)` is differentiable at every point of `(a, b)`. -/
theorem ricciFlat_differentiableAt_of_contDiffOn_two {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ u t :=
  (hu.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)

/-- The first derivative of a `C²` real function on `(a, b)` is differentiable on `(a, b)`. -/
theorem ricciFlat_differentiableAt_deriv_of_contDiffOn_two {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ (deriv u) t :=
  ((hu.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).contDiffAt
    (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero

/-- The within-`(a, b)` neighborhood filter at `t₁ ∈ [a, b]` is nontrivial when `a < b`. -/
theorem ricciFlat_nhdsWithin_Ioo_neBot {a b t₁ : ℝ} (hab : a < b) (ht₁ : t₁ ∈ Icc a b) :
    (𝓝[Ioo a b] t₁).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
  exact ht₁

/-- Any positive radius where the Ricci-flat potential is strictly positive exceeds
`ricciFlatRadius B`. -/
theorem ricciFlatRadius_lt_of_pos_of_potential_pos {B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hf : 0 < ricciFlatPotential B r) :
    ricciFlatRadius B < r := by
  rw [← ricciFlatPotential_eq_scalarFlatPotential] at hf
  rw [← scalarFlatRadius_two]
  have hf' : 0 < ((r ^ 2 - scalarFlatRadius 2 B ^ 2) *
      (r ^ 2 + √((((2 : ℕ) : ℝ) - 1) * B))) / r ^ 4 := by
    rwa [← scalarFlatPotential_eq_factorized le_rfl hB.le hr.ne']
  have hden : 0 < r ^ 4 := pow_pos hr 4
  have hfac2 : 0 < r ^ 2 + √((((2 : ℕ) : ℝ) - 1) * B) := by positivity
  have hnum : 0 < (r ^ 2 - scalarFlatRadius 2 B ^ 2) *
      (r ^ 2 + √((((2 : ℕ) : ℝ) - 1) * B)) :=
    (div_pos_iff_of_pos_right hden).mp hf'
  have hsq : scalarFlatRadius 2 B ^ 2 < r ^ 2 :=
    sub_pos.mp (pos_of_mul_pos_left hnum hfac2.le)
  have hr0 := scalarFlatRadius_pos le_rfl hB
  nlinarith

/-- Conserved angular momentum `r(t)² φ'(t) = const` on `(a, b)` for solutions of the azimuthal
second-order equation `φ'' + (2 / r) r' φ' = 0`. -/
theorem ricciFlat_sq_mul_deriv_phi_const {r φ : ℝ → ℝ} {a b : ℝ}
    (hr_c2 : ContDiffOn ℝ 2 r (Ioo a b)) (hφ_c2 : ContDiffOn ℝ 2 φ (Ioo a b))
    (hr_pos : ∀ t ∈ Ioo a b, 0 < r t)
    (heq23 : ∀ t ∈ Ioo a b, deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t = 0)
    {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    r t ^ 2 * deriv φ t = r t' ^ 2 * deriv φ t' := by
  refine ricciFlat_eq_const_of_hasDerivAt_zero_Ioo
    (g := fun s ↦ r s ^ 2 * deriv φ s) (fun τ hτ ↦ ?_) ht ht'
  have hdr_at := (ricciFlat_differentiableAt_of_contDiffOn_two hr_c2 hτ).hasDerivAt
  have hddφ_at := (ricciFlat_differentiableAt_deriv_of_contDiffOn_two hφ_c2 hτ).hasDerivAt
  have hr2_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
    (hdr_at.fun_pow 2).congr_deriv (by ring)
  refine (hr2_at.mul hddφ_at).congr_deriv ?_
  have hr_ne : r τ ≠ 0 := (hr_pos τ hτ).ne'
  calc
    2 * r τ * deriv r τ * deriv φ τ + r τ ^ 2 * deriv (deriv φ) τ
      = r τ ^ 2 * (deriv (deriv φ) τ + (2 / r τ) * deriv r τ * deriv φ τ) := by
        field_simp [hr_ne]
        ring
    _ = 0 := by rw [heq23 τ hτ, mul_zero]

/-- Zero-derivative energy conservation for constant-`θ` Ricci-flat geodesics along the coupled
radial ODE and constant-`θ` compatibility relation. -/
theorem ricciFlat_const_theta_energy_deriv_zero {B θ₁ C a b : ℝ} {r φ ψ : ℝ → ℝ}
    (hr_c2 : ContDiffOn ℝ 2 r (Ioo a b))
    (hr_pos : ∀ t ∈ Ioo a b, 0 < r t)
    (hf_pos : ∀ t ∈ Ioo a b, 0 < ricciFlatPotential B (r t))
    (hφ_first : ∀ t ∈ Ioo a b, r t ^ 2 * deriv φ t = C)
    (hψ_rel : ∀ t ∈ Ioo a b,
      (ricciFlatPotential B (r t) - 1) * cos θ₁ * deriv φ t +
        ricciFlatPotential B (r t) * deriv ψ t = 0)
    (heq21 : ∀ t ∈ Ioo a b,
      let fr := ricciFlatPotential B (r t)
      let fpr := deriv (ricciFlatPotential B) (r t)
      let r2fp := 2 * r t * fr + r t ^ 2 * fpr
      deriv (deriv r) t - (fpr / (2 * fr)) * deriv r t ^ 2 -
        (fr / 4) * (r t * sin θ₁ ^ 2 + (r2fp / 2) * cos θ₁ ^ 2) * deriv φ t ^ 2 -
        (fr * r2fp / 4) * cos θ₁ * deriv φ t * deriv ψ t -
        (fr * r2fp / 8) * deriv ψ t ^ 2 = 0) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦
        deriv r s ^ 2 / ricciFlatPotential B (r s) +
          C ^ 2 * sin θ₁ ^ 2 / (4 * r s ^ 2) +
          C ^ 2 * cos θ₁ ^ 2 / (4 * r s ^ 2 * ricciFlatPotential B (r s))) 0 t := by
  let f := ricciFlatPotential B
  intro τ hτ
  have hrp := hr_pos τ hτ
  have hfp := hf_pos τ hτ
  have hdr_at := (ricciFlat_differentiableAt_of_contDiffOn_two hr_c2 hτ).hasDerivAt
  have hddr_at := (ricciFlat_differentiableAt_deriv_of_contDiffOn_two hr_c2 hτ).hasDerivAt
  have hdf_at : HasDerivAt f (deriv f (r τ)) (r τ) :=
    (hasDerivAt_ricciFlatPotential B hrp.ne').congr_deriv
      (deriv_ricciFlatPotential B hrp.ne').symm
  have hdf_comp : HasDerivAt (fun s ↦ f (r s)) (deriv f (r τ) * deriv r τ) τ :=
    hdf_at.comp τ hdr_at
  have hnum1 : HasDerivAt (fun s ↦ deriv r s ^ 2) (2 * deriv r τ * deriv (deriv r) τ) τ :=
    (hddr_at.fun_pow 2).congr_deriv (by ring)
  have hterm1 := hnum1.div hdf_comp hfp.ne'
  have hr2_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
    (hdr_at.fun_pow 2).congr_deriv (by ring)
  have hden2 : HasDerivAt (fun s ↦ 4 * r s ^ 2) (8 * r τ * deriv r τ) τ :=
    (hr2_at.const_mul 4).congr_deriv (by ring)
  have hterm2 := (hasDerivAt_const τ (C ^ 2 * sin θ₁ ^ 2)).div hden2 (by positivity)
  have hden3 : HasDerivAt (fun s ↦ 4 * r s ^ 2 * f (r s))
      (4 * (2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) * deriv r τ) τ :=
    ((hr2_at.const_mul 4).mul hdf_comp).congr_deriv (by ring)
  have hterm3 := (hasDerivAt_const τ (C ^ 2 * cos θ₁ ^ 2)).div hden3 (by positivity)
  refine ((hterm1.add hterm2).add hterm3).congr_deriv ?_
  have hdφ_eq : deriv φ τ = C / r τ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hrp.ne'), mul_comm]
    exact hφ_first τ hτ
  have hdψ_eq : deriv ψ τ = (1 - f (r τ)) * cos θ₁ * C / (r τ ^ 2 * f (r τ)) := by
    have hrel := hψ_rel τ hτ
    have hmul : f (r τ) * deriv ψ τ = (1 - f (r τ)) * cos θ₁ * (C / r τ ^ 2) := by
      rw [← hdφ_eq]; linarith
    rw [eq_div_iff (by positivity)]
    have hmul' := congrArg (r τ ^ 2 * ·) hmul
    field_simp [hrp.ne'] at hmul'
    linarith
  have hr_ode := heq21 τ hτ
  dsimp only at hr_ode
  rw [hdφ_eq, hdψ_eq] at hr_ode
  have hddr_eq : deriv (deriv r) τ =
      (deriv f (r τ) / (2 * f (r τ))) * deriv r τ ^ 2 +
      (f (r τ) / 4) * (r τ * sin θ₁ ^ 2 +
        ((2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) / 2) * cos θ₁ ^ 2) *
          (C / r τ ^ 2) ^ 2 +
      (f (r τ) * (2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) / 4) * cos θ₁ *
        (C / r τ ^ 2) * ((1 - f (r τ)) * cos θ₁ * C / (r τ ^ 2 * f (r τ))) +
      (f (r τ) * (2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) / 8) *
        ((1 - f (r τ)) * cos θ₁ * C / (r τ ^ 2 * f (r τ))) ^ 2 := by
    linarith
  rw [hddr_eq]
  have hr_ne : r τ ≠ 0 := hrp.ne'
  have hf_ne : f (r τ) ≠ 0 := hfp.ne'
  field_simp [hr_ne, hf_ne]
  ring

/-! ### Cubic Root Ordering and Elliptic-Primitive Evaluations -/

/-- Strict ordering `η ∈ (0, π)`, `u₄ < 0 < u₃ < u₂`, and `√B < u₂` for the depressed cubic roots
whenever `r̄₀ > B^(1/4)` and `θ₁ ∈ (0, π)`. -/
theorem ricciFlat_roots_strictMono {B r₁ φ₀ θ₁ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hθ : θ₁ ∈ Ioo 0 π) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
    let u₃ := ricciFlatRootU3 B r₁ φ₀ θ₁
    let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
    η ∈ Ioo 0 π ∧ u₄ < 0 ∧ 0 < u₃ ∧ u₃ < u₂ ∧ √B < u₂ := by
  intro η u₂ u₃ u₄
  have hφ₀_ne : φ₀ ≠ 0 := by
    have hpos : 0 < 2 * |r₁| / ricciFlatRadius B :=
      div_pos (mul_pos two_pos (abs_pos.mpr hr₁.ne')) (ricciFlatRadius_pos hB)
    exact abs_pos.mp (hpos.trans_le hφ)
  have hx : 1 ≤ √B * φ₀ ^ 2 / (4 * r₁ ^ 2) := by
    have hmul : 2 * |r₁| ≤ |φ₀| * ricciFlatRadius B :=
      (div_le_iff₀ (ricciFlatRadius_pos hB)).mp hφ
    have hsq : (2 * |r₁|) ^ 2 ≤ (|φ₀| * ricciFlatRadius B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs, ricciFlatRadius_sq hB.le] at hsq
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hT_gt : -1 < ricciFlatParamT B r₁ φ₀ θ₁ := by
    rw [ricciFlatParamT_def]
    exact ricciFlatAuxT_gt_neg_one θ₁ hx
  have hT_le : ricciFlatParamT B r₁ φ₀ θ₁ ≤ 1 := by
    rw [ricciFlatParamT_def]
    exact ricciFlatAuxT_le_one θ₁ hx
  have hT_ne : ricciFlatParamT B r₁ φ₀ θ₁ ≠ 1 := by
    intro hT1
    rw [ricciFlatParamT_def] at hT1
    obtain ⟨hx1, hθ_eq⟩ := (ricciFlatAuxT_eq_one_iff hθ hx).mp hT1
    have hx1' : √B * φ₀ ^ 2 = 4 * r₁ ^ 2 := (div_eq_one_iff_eq (by positivity)).mp hx1
    have hsq : |φ₀| ^ 2 = (2 * |r₁| / ricciFlatRadius B) ^ 2 := by
      rw [sq_abs, div_pow, mul_pow, sq_abs, ricciFlatRadius_sq hB.le]
      field_simp [(sqrt_pos.mpr hB).ne']
      linarith
    have habs : |φ₀| = 2 * |r₁| / ricciFlatRadius B := by
      have hpos_rhs : 0 ≤ 2 * |r₁| / ricciFlatRadius B :=
        div_nonneg (by positivity) (ricciFlatRadius_pos hB).le
      nlinarith [abs_nonneg φ₀, hpos_rhs]
    have heq := (ricciFlatTurningRadius_eq_iff hB hr₁.ne' hθ hφ).mpr ⟨habs, hθ_eq⟩
    exact hr_bar.ne heq.symm
  have hT_lt : ricciFlatParamT B r₁ φ₀ θ₁ < 1 := lt_of_le_of_ne hT_le hT_ne
  have hη_mem : η ∈ Ioo 0 π := by
    dsimp only [η]
    rw [ricciFlatEta_def]
    exact ⟨arccos_pos.mpr hT_lt, arccos_lt_pi.mpr hT_gt⟩
  have hc12 := cos_add_two_pi_div_three_lt_cos_sub hη_mem.1 hη_mem.2
  have hc23 := cos_sub_two_pi_div_three_lt_cos hη_mem.1 hη_mem.2
  have hS_pos : 0 < √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) := by positivity
  have hu32 : u₃ < u₂ := by
    dsimp only [u₃, u₂]
    rw [ricciFlatRootU3_def, ricciFlatRootU2_def]
    have hmul : 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 + 2 * π / 3) <
        2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 - 2 * π / 3) :=
      mul_lt_mul_of_pos_left hc12 (by positivity)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hmul _) (by positivity)
  have hu43 : u₄ < u₃ := by
    dsimp only [u₄, u₃]
    rw [ricciFlatRootU4_def, ricciFlatRootU3_def]
    have hmul : 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 - 2 * π / 3) <
        2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3) :=
      mul_lt_mul_of_pos_left hc23 (by positivity)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hmul _) (by positivity)
  have hu2_gt : √B < u₂ := by
    have hsq : ricciFlatRadius B ^ 2 < ricciFlatTurningRadius B r₁ φ₀ θ₁ ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (ricciFlatRadius_pos hB),
          abs_of_pos ((ricciFlatRadius_pos hB).trans hr_bar)]
        exact hr_bar)
    rwa [ricciFlatRadius_sq hB.le, ricciFlatTurningRadius_sq hB.le hr₁.ne'] at hsq
  have hu2_pos : 0 < u₂ := (sqrt_pos.mpr hB).trans hu2_gt
  have hP0 : (0 - u₂) * (0 - u₃) * (0 - u₄) =
      (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ₁ ^ 2 := by
    simpa using ricciFlatCubic_eq_prod_roots hB hr₁.ne' hφ 0 (θ := θ₁)
  have hsin_pos : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hprod_neg : u₃ * u₄ < 0 := by
    have hP0_pos : 0 < -u₂ * u₃ * u₄ := by
      have heq : (0 - u₂) * (0 - u₃) * (0 - u₄) = -u₂ * u₃ * u₄ := by ring
      rw [← heq, hP0]
      exact mul_pos
        (div_pos (mul_pos (sq_pos_of_pos hB) (sq_pos_of_ne_zero hφ₀_ne)) (by positivity))
        (sq_pos_of_pos hsin_pos)
    nlinarith
  have hu4_neg : u₄ < 0 := by
    rcases mul_neg_iff.mp hprod_neg with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exfalso; linarith
  have hu3_pos : 0 < u₃ := by
    rcases mul_neg_iff.mp hprod_neg with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; linarith
  exact ⟨hη_mem, hu4_neg, hu3_pos, hu32, hu2_gt⟩

/-- On the equatorial slice `θ = π / 2`, the middle root `r_- = u₃` equals `√B`. -/
theorem ricciFlat_equatorial_rootU3_eq_sqrt {B r₁ φ₀ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ (π / 2)) :
    ricciFlatRootU3 B r₁ φ₀ (π / 2) = √B := by
  have hθ : (π / 2 : ℝ) ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  rcases ricciFlat_roots_strictMono hB hr₁ hθ hφ hr_bar with ⟨_, hu4_neg, _, hu32, hu2_gt⟩
  have hP := ricciFlatCubic_eq_prod_roots hB hr₁.ne' hφ (√B) (θ := π / 2)
  have hzero : (√B - ricciFlatRootU2 B r₁ φ₀ (π / 2)) *
      (√B - ricciFlatRootU3 B r₁ φ₀ (π / 2)) *
      (√B - ricciFlatRootU4 B r₁ φ₀ (π / 2)) = 0 := by
    rw [hP, sin_pi_div_two, one_pow, mul_one]
    have hsq : √B ^ 2 = B := sq_sqrt hB.le
    calc
      √B ^ 3 - B * φ₀ ^ 2 / (4 * r₁ ^ 2) * √B ^ 2 - B * √B + B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)
        = (√B ^ 2 - B) * √B - (B * φ₀ ^ 2 / (4 * r₁ ^ 2)) * (√B ^ 2 - B) := by ring
      _ = 0 := by rw [hsq, sub_self, zero_mul, mul_zero, sub_zero]
  have h2_ne : √B - ricciFlatRootU2 B r₁ φ₀ (π / 2) ≠ 0 := by linarith
  have h4_ne : √B - ricciFlatRootU4 B r₁ φ₀ (π / 2) ≠ 0 := by
    have : 0 < √B := sqrt_pos.mpr hB
    linarith
  have h3_eq : √B - ricciFlatRootU3 B r₁ φ₀ (π / 2) = 0 := by
    rcases mul_eq_zero.mp hzero with hab | hc
    · exact (mul_eq_zero.mp hab).resolve_left h2_ne
    · exact absurd hc h4_ne
  linarith

/-- Away from `θ₁ = π / 2`, the middle root `r_- = u₃` satisfies `u₃ < √B`. -/
theorem ricciFlat_off_equatorial_rootU3_lt_sqrt {B r₁ φ₀ θ₁ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hθ : θ₁ ∈ Ioo 0 π) (hθ_ne : θ₁ ≠ π / 2) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁) :
    ricciFlatRootU3 B r₁ φ₀ θ₁ < √B := by
  rcases ricciFlat_roots_strictMono hB hr₁ hθ hφ hr_bar with ⟨_, hu4_neg, _, _, hu2_gt⟩
  have hφ₀_ne : φ₀ ≠ 0 := by
    have hpos : 0 < 2 * |r₁| / ricciFlatRadius B :=
      div_pos (mul_pos two_pos (abs_pos.mpr hr₁.ne')) (ricciFlatRadius_pos hB)
    exact abs_pos.mp (hpos.trans_le hφ)
  have hcos_ne : cos θ₁ ≠ 0 := by
    intro hc0
    exact hθ_ne (strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩
      (hc0.trans cos_pi_div_two.symm))
  have hP := ricciFlatCubic_eq_prod_roots hB hr₁.ne' hφ (√B) (θ := θ₁)
  have hval : (√B - ricciFlatRootU2 B r₁ φ₀ θ₁) * (√B - ricciFlatRootU3 B r₁ φ₀ θ₁) *
      (√B - ricciFlatRootU4 B r₁ φ₀ θ₁) =
      -(B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * cos θ₁ ^ 2 := by
    rw [hP]
    have hsq : √B ^ 2 = B := sq_sqrt hB.le
    have htrig : sin θ₁ ^ 2 = 1 - cos θ₁ ^ 2 := by linarith [sin_sq_add_cos_sq θ₁]
    calc
      √B ^ 3 - B * φ₀ ^ 2 / (4 * r₁ ^ 2) * √B ^ 2 - B * √B +
          B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2) * sin θ₁ ^ 2
        = (√B ^ 2 - B) * √B - (B * φ₀ ^ 2 / (4 * r₁ ^ 2)) * (√B ^ 2 - B) -
            (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * cos θ₁ ^ 2 := by
          rw [htrig]; ring
      _ = -(B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * cos θ₁ ^ 2 := by rw [hsq]; ring
  have hneg : (√B - ricciFlatRootU2 B r₁ φ₀ θ₁) * (√B - ricciFlatRootU3 B r₁ φ₀ θ₁) *
      (√B - ricciFlatRootU4 B r₁ φ₀ θ₁) < 0 := by
    rw [hval]
    have hpos : 0 < (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * cos θ₁ ^ 2 :=
      mul_pos (div_pos (mul_pos (sq_pos_of_pos hB) (sq_pos_of_ne_zero hφ₀_ne)) (by positivity))
        (sq_pos_of_ne_zero hcos_ne)
    linarith
  have hsB : 0 < √B := sqrt_pos.mpr hB
  have h1 : √B - ricciFlatRootU2 B r₁ φ₀ θ₁ < 0 := by linarith
  have h3 : 0 < √B - ricciFlatRootU4 B r₁ φ₀ θ₁ := by linarith
  by_contra! hle
  have h12 : 0 ≤ (√B - ricciFlatRootU2 B r₁ φ₀ θ₁) * (√B - ricciFlatRootU3 B r₁ φ₀ θ₁) :=
    mul_nonneg_of_nonpos_of_nonpos h1.le (sub_nonpos.mpr hle)
  have h123 : 0 ≤ (√B - ricciFlatRootU2 B r₁ φ₀ θ₁) * (√B - ricciFlatRootU3 B r₁ φ₀ θ₁) *
      (√B - ricciFlatRootU4 B r₁ φ₀ θ₁) := mul_nonneg h12 h3.le
  linarith

/-- Trigonometric root difference `u₂ - u₄ = (Q² / (2 r₁²)) sin (η / 3 + π / 3)`. -/
theorem ricciFlat_diff_u2_u4 {B r₁ φ₀ θ₁ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let Q := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
    ricciFlatRootU2 B r₁ φ₀ θ₁ - ricciFlatRootU4 B r₁ φ₀ θ₁ =
      (Q ^ 2 / (2 * r₁ ^ 2)) * sin (η / 3 + π / 3) := by
  intro η Q
  let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
  have hrad_pos : 0 < 16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3 := by positivity
  have hS_eq : S = √3 * Q ^ 2 := by
    have hQ2 : Q ^ 2 = √(16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) := by
      dsimp only [Q]
      rw [sqrt_eq_rpow, ← rpow_natCast _ 2, ← rpow_mul hrad_pos.le]
      norm_num
    rw [hQ2, ← sqrt_mul (by norm_num)]
    dsimp only [S]
    congr 1
    ring
  rw [ricciFlatRootU2_def, ricciFlatRootU4_def]
  have hd : cos (η / 3) - cos (η / 3 + 2 * π / 3) = √3 * sin (η / 3 + π / 3) :=
    cos_div_three_sub_cos_add_two_pi_div_three η
  have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  calc
    (1 / (12 * r₁ ^ 2)) * (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3)) -
        (1 / (12 * r₁ ^ 2)) * (B * φ₀ ^ 2 - 2 * S * cos (η / 3))
      = (S / (6 * r₁ ^ 2)) * (cos (η / 3) - cos (η / 3 + 2 * π / 3)) := by ring
    _ = ((√3 * Q ^ 2) / (6 * r₁ ^ 2)) * (√3 * sin (η / 3 + π / 3)) := by rw [hS_eq, hd]
    _ = ((√3) ^ 2 * Q ^ 2 / (6 * r₁ ^ 2)) * sin (η / 3 + π / 3) := by ring
    _ = (Q ^ 2 / (2 * r₁ ^ 2)) * sin (η / 3 + π / 3) := by rw [h3]; ring

/-- Trigonometric root difference `u₂ - u₃ = (Q² / (2 r₁²)) sin (η / 3)`. -/
theorem ricciFlat_diff_u2_u3 {B r₁ φ₀ θ₁ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let Q := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
    ricciFlatRootU2 B r₁ φ₀ θ₁ - ricciFlatRootU3 B r₁ φ₀ θ₁ =
      (Q ^ 2 / (2 * r₁ ^ 2)) * sin (η / 3) := by
  intro η Q
  let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
  have hrad_pos : 0 < 16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3 := by positivity
  have hS_eq : S = √3 * Q ^ 2 := by
    have hQ2 : Q ^ 2 = √(16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) := by
      dsimp only [Q]
      rw [sqrt_eq_rpow, ← rpow_natCast _ 2, ← rpow_mul hrad_pos.le]
      norm_num
    rw [hQ2, ← sqrt_mul (by norm_num)]
    dsimp only [S]
    congr 1
    ring
  rw [ricciFlatRootU2_def, ricciFlatRootU3_def]
  have hd : cos (η / 3 - 2 * π / 3) - cos (η / 3 + 2 * π / 3) = √3 * sin (η / 3) :=
    cos_sub_two_pi_div_three_sub_cos_add_two_pi_div_three η
  have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  calc
    (1 / (12 * r₁ ^ 2)) * (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3)) -
        (1 / (12 * r₁ ^ 2)) * (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3))
      = (S / (6 * r₁ ^ 2)) * (cos (η / 3 - 2 * π / 3) - cos (η / 3 + 2 * π / 3)) := by ring
    _ = ((√3 * Q ^ 2) / (6 * r₁ ^ 2)) * (√3 * sin (η / 3)) := by rw [hS_eq, hd]
    _ = ((√3) ^ 2 * Q ^ 2 / (6 * r₁ ^ 2)) * sin (η / 3) := by ring
    _ = (Q ^ 2 / (2 * r₁ ^ 2)) * sin (η / 3) := by rw [h3]; ring

/-- Square-root identity `√(u₂ - u₄) = Q √(sin (η / 3 + π / 3)) / (√2 r₁)` for `η ∈ (0, π)`. -/
theorem ricciFlat_sqrt_diff_u2_u4 {B r₁ φ₀ θ₁ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hη : ricciFlatEta B r₁ φ₀ θ₁ ∈ Ioo 0 π) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let Q := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
    √(ricciFlatRootU2 B r₁ φ₀ θ₁ - ricciFlatRootU4 B r₁ φ₀ θ₁) =
      Q * √(sin (η / 3 + π / 3)) / (√2 * r₁) := by
  intro η Q
  rw [ricciFlat_diff_u2_u4 hB hr₁]
  have hQ_nn : 0 ≤ Q := rpow_nonneg (by positivity) _
  have hsin_nn : 0 ≤ sin (η / 3 + π / 3) := by
    have hη0 : 0 < η := hη.1
    have hηpi : η < π := hη.2
    exact (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])).le
  have heq : Q ^ 2 / (2 * r₁ ^ 2) * sin (η / 3 + π / 3) =
      (Q / (√2 * r₁)) ^ 2 * sin (η / 3 + π / 3) := by
    rw [div_pow, mul_pow, sq_sqrt (by norm_num)]
  rw [heq, sqrt_mul (sq_nonneg _), sqrt_sq (div_nonneg hQ_nn (by positivity))]
  ring

/-- Trigonometric amplitude conversion for `ellipticAmplitude (rt ^ 2) u₂ u₃`. -/
theorem ricciFlat_ellipticAmplitude_eq {B r₁ φ₀ θ₁ rt : ℝ} (hr₁ : 0 < r₁) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
    ellipticAmplitude (rt ^ 2) (ricciFlatRootU2 B r₁ φ₀ θ₁) (ricciFlatRootU3 B r₁ φ₀ θ₁) =
      arcsin √((12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 + 2 * π / 3)) /
        (12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 - 2 * π / 3))) := by
  intro η S
  rw [ellipticAmplitude_def]
  congr 2
  have hnum : 12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 + 2 * π / 3) =
      12 * r₁ ^ 2 * (rt ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) := by
    dsimp only [S, η]; rw [ricciFlatRootU2_def]; field_simp [hr₁.ne']; ring
  have hden : 12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 - 2 * π / 3) =
      12 * r₁ ^ 2 * (rt ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) := by
    dsimp only [S, η]; rw [ricciFlatRootU3_def]; field_simp [hr₁.ne']; ring
  rw [hnum, hden, mul_div_mul_left _ _ (by positivity)]

/-- Evaluation of `(ε / (2 r₁)) * ellipticCubicPrim2` into closed-form `legendreE` and
`legendreF` terms for constant-`θ` Ricci-flat trajectories. -/
theorem ricciFlat_prim2_eval {B r₁ φ₀ θ₁ ε rt : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hθ : θ₁ ∈ Ioo 0 π) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁)
    (hε : ε = 1 ∨ ε = -1) (hrt : ricciFlatTurningRadius B r₁ φ₀ θ₁ < rt) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let r_bar0 := ricciFlatTurningRadius B r₁ φ₀ θ₁
    let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
    let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
    let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
    let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
    let Q := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
    let α := arcsin √((12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 + 2 * π / 3)) /
      (12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 - 2 * π / 3)))
    let k := √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3))
    (ε / (2 * r₁)) * ellipticCubicPrim2 u₂ r_minus u₄ k (rt ^ 2) =
      √(rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
          B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus)) /
          (ε * r₁ * √(rt ^ 2 - r_minus)) -
        Q * √(sin (η / 3 + π / 3)) / (ε * √2 * r₁ ^ 2) * TauCeti.Real.legendreE α k +
        ε * √2 * r_bar0 ^ 2 / (Q * √(sin (η / 3 + π / 3))) * TauCeti.Real.legendreF α k := by
  intro η r_bar0 u₂ r_minus u₄ S Q α k
  rcases ricciFlat_roots_strictMono hB hr₁ hθ hφ hr_bar with
    ⟨hη, hu4_neg, hu3_pos, hu32, hu2_gt⟩
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hr_bar_pos : 0 < r_bar0 := (ricciFlatRadius_pos hB).trans hr_bar
  have hu2_eq : r_bar0 ^ 2 = u₂ := ricciFlatTurningRadius_sq hB.le hr₁.ne'
  have hu_gt : u₂ < rt ^ 2 := by
    rw [← hu2_eq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos hr_bar_pos, abs_of_pos (hr_bar_pos.trans hrt)]
      exact hrt)
  have hden_pos : 0 < rt ^ 2 - r_minus := sub_pos.mpr (hu32.trans hu_gt)
  have hamp_eq : ellipticAmplitude (rt ^ 2) u₂ r_minus = α := by
    simpa only [u₂, r_minus, α, S, η] using
      ricciFlat_ellipticAmplitude_eq (B := B) (φ₀ := φ₀) (θ₁ := θ₁) (rt := rt) hr₁
  have hcub_div : (rt ^ 2 - u₂) * (rt ^ 2 - u₄) =
      rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
        B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus) := by
    have h1 := ricciFlatCubic_eq_prod_roots hB hr₁.ne' hφ (rt ^ 2) (θ := θ₁)
    have hP3 := ricciFlatCubic_eq_prod_roots hB hr₁.ne' hφ r_minus (θ := θ₁)
    have h3_zero : (r_minus - u₂) * (r_minus - r_minus) * (r_minus - u₄) = 0 := by
      dsimp only [r_minus]; simp
    rw [h3_zero] at hP3
    have hrhs_mul : (rt ^ 2 - r_minus) *
        (rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
          B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus)) =
        (rt ^ 2 - u₂) * (rt ^ 2 - r_minus) * (rt ^ 2 - u₄) := by
      have hrm_ne : r_minus ≠ 0 := hu3_pos.ne'
      have hid : (rt ^ 2 - r_minus) *
          (rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
            B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus)) =
          (rt ^ 2) ^ 3 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2)) * (rt ^ 2) ^ 2 - B * rt ^ 2 +
            (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ₁ ^ 2 -
            (rt ^ 2 / r_minus) * (r_minus ^ 3 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2)) * r_minus ^ 2 -
              B * r_minus + (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ₁ ^ 2) := by
        field_simp [hrm_ne, hr₁.ne']
        ring
      rw [hid, ← hP3, mul_zero, sub_zero]
      exact h1.symm
    have heq' : (rt ^ 2 - r_minus) * ((rt ^ 2 - u₂) * (rt ^ 2 - u₄)) =
        (rt ^ 2 - r_minus) *
          (rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
            B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus)) := by
      rw [hrhs_mul]; ring
    exact mul_left_cancel₀ hden_pos.ne' heq'
  have hsdiff := ricciFlat_sqrt_diff_u2_u4 hB hr₁ hη (θ₁ := θ₁)
  dsimp only at hsdiff
  have hQ_pos : 0 < Q := rpow_pos_of_pos (by positivity) _
  have hsin_pos : 0 < sin (η / 3 + π / 3) := by
    have hη0 : 0 < η := hη.1
    have hηpi : η < π := hη.2
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hs_sin_ne : √(sin (η / 3 + π / 3)) ≠ 0 := (sqrt_pos.mpr hsin_pos).ne'
  have hs2_ne : (√2 : ℝ) ≠ 0 := by positivity
  have hsden_ne : √(rt ^ 2 - r_minus) ≠ 0 := (sqrt_pos.mpr hden_pos).ne'
  rw [ellipticCubicPrim2_def, hamp_eq, hcub_div, hsdiff, ← hu2_eq]
  change (ε / (2 * r₁)) *
      (2 * √(rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
            B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus)) / √(rt ^ 2 - r_minus) -
        2 * (Q * √(sin (η / 3 + π / 3)) / (√2 * r₁)) * legendreE α k +
        (2 * r_bar0 ^ 2 / (Q * √(sin (η / 3 + π / 3)) / (√2 * r₁))) * legendreF α k) = _
  field_simp [hε_ne, hr₁.ne', hQ_pos.ne', hs_sin_ne, hs2_ne, hsden_ne]
  rw [show ε ^ 2 = 1 from hε_sq]
  ring

/-- Evaluation of `(ε B^(3/2) φ₀ cos θ₁ / (2 r₁)) * ellipticCubicPrimQuad` into closed-form
`legendreF` and `legendrePi` terms with `1 / (2 √2 r₁²)` prefactors. -/
theorem ricciFlat_primQuad_eval {B r₁ φ₀ θ₁ ε rt : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hθ : θ₁ ∈ Ioo 0 π) (hθ_ne : θ₁ ≠ π / 2) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let r_bar0 := ricciFlatTurningRadius B r₁ φ₀ θ₁
    let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
    let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
    let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
    let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
    let Q := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
    let α := arcsin √((12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 + 2 * π / 3)) /
      (12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 - 2 * π / 3)))
    let k := √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3))
    let h₁ := (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3) - 12 * √B * r₁ ^ 2) /
      (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3) - 12 * √B * r₁ ^ 2)
    let h₂ := (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3) + 12 * √B * r₁ ^ 2) /
      (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3) + 12 * √B * r₁ ^ 2)
    (ε * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ / (2 * r₁)) *
        ellipticCubicPrimQuad u₂ r_minus u₄ (√B) k (rt ^ 2) =
      ε * √2 * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ * TauCeti.Real.legendreF α k /
          ((r_minus ^ 2 - B) * Q * √(sin (η / 3 + π / 3))) -
        ε * B * φ₀ * Q * cos θ₁ * sin (η / 3) * TauCeti.Real.legendrePi α k h₁ /
          (2 * √2 * r₁ ^ 2 * (r_minus - √B) * (r_bar0 ^ 2 - √B) * √(sin (η / 3 + π / 3))) +
        ε * B * φ₀ * Q * cos θ₁ * sin (η / 3) * TauCeti.Real.legendrePi α k h₂ /
          (2 * √2 * r₁ ^ 2 * (r_minus + √B) * (r_bar0 ^ 2 + √B) * √(sin (η / 3 + π / 3))) := by
  intro η r_bar0 u₂ r_minus u₄ S Q α k h₁ h₂
  rcases ricciFlat_roots_strictMono hB hr₁ hθ hφ hr_bar with
    ⟨hη, hu4_neg, hu3_pos, hu32, hu2_gt⟩
  have hr_minus_lt : r_minus < √B :=
    ricciFlat_off_equatorial_rootU3_lt_sqrt hB hr₁ hθ hθ_ne hφ hr_bar
  have hB32 : B ^ ((3 : ℝ) / 2) = B * √B := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hB, rpow_one, ← sqrt_eq_rpow]
  have hsB_pos : 0 < √B := sqrt_pos.mpr hB
  have hu2_eq : r_bar0 ^ 2 = u₂ := ricciFlatTurningRadius_sq hB.le hr₁.ne'
  have hQ_pos : 0 < Q := rpow_pos_of_pos (by positivity) _
  have hsin_pos : 0 < sin (η / 3 + π / 3) := by
    have hη0 : 0 < η := hη.1
    have hηpi : η < π := hη.2
    exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hs_sin_ne : √(sin (η / 3 + π / 3)) ≠ 0 := (sqrt_pos.mpr hsin_pos).ne'
  have hs2_ne : (√2 : ℝ) ≠ 0 := by positivity
  have h2_sq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hrm_sub_ne : r_minus - √B ≠ 0 := sub_ne_zero.mpr hr_minus_lt.ne
  have hrm_add_ne : r_minus + √B ≠ 0 := (add_pos hu3_pos hsB_pos).ne'
  have hrm_sq_ne : r_minus ^ 2 - B ≠ 0 := by
    have hsq : r_minus ^ 2 - B = (r_minus - √B) * (r_minus + √B) := by nlinarith [sq_sqrt hB.le]
    rw [hsq]
    exact mul_ne_zero hrm_sub_ne hrm_add_ne
  have hu2_sub_ne : r_bar0 ^ 2 - √B ≠ 0 := by rw [hu2_eq]; exact sub_ne_zero.mpr hu2_gt.ne'
  have hu2_add_ne : r_bar0 ^ 2 + √B ≠ 0 := by
    rw [hu2_eq]; exact (add_pos (hsB_pos.trans hu2_gt) hsB_pos).ne'
  have hamp_eq : ellipticAmplitude (rt ^ 2) u₂ r_minus = α := by
    simpa only [u₂, r_minus, α, S, η] using
      ricciFlat_ellipticAmplitude_eq (B := B) (φ₀ := φ₀) (θ₁ := θ₁) (rt := rt) hr₁
  have hh₁_eq : (r_minus - √B) / (u₂ - √B) = h₁ := by
    dsimp only [r_minus, u₂, S, η, h₁]
    rw [ricciFlatRootU3_def, ricciFlatRootU2_def]
    field_simp [hr₁.ne']
  have hh₂_eq : (r_minus + √B) / (u₂ + √B) = h₂ := by
    dsimp only [r_minus, u₂, S, η, h₂]
    rw [ricciFlatRootU3_def, ricciFlatRootU2_def]
    field_simp [hr₁.ne']
  have hdiff24 : √(u₂ - u₄) = Q * √(sin (η / 3 + π / 3)) / (√2 * r₁) :=
    ricciFlat_sqrt_diff_u2_u4 hB hr₁ hη (θ₁ := θ₁)
  have hdiff23 : u₂ - r_minus = (Q ^ 2 / (2 * r₁ ^ 2)) * sin (η / 3) :=
    ricciFlat_diff_u2_u3 hB hr₁ (θ₁ := θ₁)
  rw [ellipticCubicPrimQuad_def, hamp_eq, hh₁_eq, hh₂_eq, hdiff24, hdiff23, ← hu2_eq,
    sq_sqrt hB.le, hB32]
  field_simp [hr₁.ne', hsB_pos.ne', hQ_pos.ne', hs_sin_ne, hs2_ne, hrm_sq_ne, hrm_sub_ne,
    hrm_add_ne, hu2_sub_ne, hu2_add_ne]
  rw [h2_sq]
  ring

end Papers.arxiv_2305_18621
