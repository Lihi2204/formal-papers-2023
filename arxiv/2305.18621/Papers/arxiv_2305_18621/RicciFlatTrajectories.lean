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
public import Papers.arxiv_2305_18621.RicciFlatFirstIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ClusterPt

/-!
# Closed-Form Constant-`θ` Trajectories on Ricci-Flat Metrics (`r̄₀ > B^(1/4)`, Theorem 4.1)

This module formalizes Theorem 4.1 (`\ref{thm6}`, repaired) of `arXiv:2305.18621v1` for
constant-`θ` geodesics on `ricciFlatSpace B` whose radial turning point satisfies `r̄₀ > B^(1/4)`.

## Main declarations

* `Papers.arxiv_2305_18621.ricciFlat_geodesic_const_theta`: solves the coupled `(r, φ, ψ)` system
  for constant `θ₁ ∈ (0, π)` when `r̄₀ > B^(1/4)` in terms of `legendreE`, `legendreF`, and
  `legendrePi`, with repaired reciprocal modulus `k² = sin (π / 3 - η / 3) / sin (η / 3 + π / 3)`,
  repaired `1 / (2 √2 r₁²)` prefactors on `Π(h₁)` and `Π(h₂)`, and the equatorial specialization
  `ψ = ψ₁` when `θ₁ = π / 2` (where `r_- = √B`).

## Source correspondence

* Section 4 of `arXiv:2305.18621v1`: Theorem 4.1 (`\ref{thm6}`, `main.tex:623-654`).

## Formalization Notes

* Theorem 4.1 (`\ref{thm6}`, `main.tex:623-654`): requires `r₁ > 0`, reciprocal elliptic modulus
  `k² = sin (π / 3 - η / 3) / sin (η / 3 + π / 3) ∈ (0, 1)`, `1 / (2 √2 r₁²)` prefactor on the
  `Π(h₁)` and `Π(h₂)` terms of `ψ(r)`, conserved momentum `r² φ' = √B φ₀` without `ε`, and explicit
  equatorial split (`θ₁ = π / 2 → ψ = ψ₁`, avoiding `r_- = √B`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

private lemma ricciFlat_k_sq {B r₁ φ₀ θ₁ : ℝ} (hB : 0 < B) (hr₁ : 0 < r₁)
    (hη : ricciFlatEta B r₁ φ₀ θ₁ ∈ Ioo 0 π) :
    let η := ricciFlatEta B r₁ φ₀ θ₁
    √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3)) ^ 2 =
      (ricciFlatRootU3 B r₁ φ₀ θ₁ - ricciFlatRootU4 B r₁ φ₀ θ₁) /
        (ricciFlatRootU2 B r₁ φ₀ θ₁ - ricciFlatRootU4 B r₁ φ₀ θ₁) := by
  intro η
  have hk_pos : 0 < sin (π / 3 - η / 3) / sin (η / 3 + π / 3) :=
    sin_pi_div_three_sub_div_sin_add_pos hη.1 hη.2
  rw [sq_sqrt hk_pos.le, ricciFlatRootU3_def, ricciFlatRootU4_def, ricciFlatRootU2_def]
  change _ = ((1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 - 2 * π / 3)) -
      (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3))) /
      ((1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 + 2 * π / 3)) -
      (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3)))
  have h1 : (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 - 2 * π / 3)) -
      (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3)) =
      (√(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2)) *
        (√3 * sin (π / 3 - η / 3)) := by
    have hid := cos_div_three_sub_cos_sub_two_pi_div_three η
    rw [← hid]
    ring
  have h2 : (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 + 2 * π / 3)) -
      (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3)) =
      (√(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2)) *
        (√3 * sin (η / 3 + π / 3)) := by
    have hid := cos_div_three_sub_cos_add_two_pi_div_three η
    rw [← hid]
    ring
  rw [h1, h2]
  have hcoeff_ne : √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2) * √3 ≠ 0 := by positivity
  have heq1 : √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2) * (√3 * sin (π / 3 - η / 3)) =
      (√(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2) * √3) * sin (π / 3 - η / 3) := by ring
  have heq2 : √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2) * (√3 * sin (η / 3 + π / 3)) =
      (√(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (6 * r₁ ^ 2) * √3) * sin (η / 3 + π / 3) := by ring
  rw [heq1, heq2, mul_div_mul_left _ _ hcoeff_ne]

private lemma ricciFlat_const_theta_setup {B r₁ φ₀ θ₁ : ℝ}
    (hB : 0 < B) (hr₁ : 0 < r₁) (hθ_mem : θ₁ ∈ Ioo 0 π)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁) :
    let r_bar0 := ricciFlatTurningRadius B r₁ φ₀ θ₁
    let η := ricciFlatEta B r₁ φ₀ θ₁
    let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
    let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
    let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
    let k := √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3))
    0 < r_bar0 ∧ η ∈ Ioo 0 π ∧ u₄ < 0 ∧ 0 < r_minus ∧ r_minus < u₂ ∧ √B < u₂ ∧
      r_bar0 ^ 2 = u₂ ∧ k ^ 2 = (r_minus - u₄) / (u₂ - u₄) ∧ k ^ 2 < 1 := by
  intro r_bar0 η u₂ r_minus u₄ k
  have hr_bar_pos : 0 < r_bar0 := (ricciFlatRadius_pos hB).trans hr_bar
  rcases ricciFlat_roots_strictMono hB hr₁ hθ_mem hφ hr_bar with
    ⟨hη, hu4_neg, hu3_pos, hu32, hu2_gt⟩
  have hu2_eq : r_bar0 ^ 2 = u₂ := ricciFlatTurningRadius_sq hB.le hr₁.ne'
  have hk_sq : k ^ 2 = (r_minus - u₄) / (u₂ - u₄) := ricciFlat_k_sq hB hr₁ hη
  have hk_lt_one : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (sub_pos.mpr ((hu4_neg.trans hu3_pos).trans hu32))]
    linarith
  exact ⟨hr_bar_pos, hη, hu4_neg, hu3_pos, hu32, hu2_gt, hu2_eq, hk_sq, hk_lt_one⟩

private lemma ricciFlat_tendsto_sq_Ici {B r₁ φ₀ θ₁ a b t₁ : ℝ} {γ : ℝ → ricciFlatSpace B}
    (hr_bar_pos : 0 < ricciFlatTurningRadius B r₁ φ₀ θ₁)
    (hu2_eq : ricciFlatTurningRadius B r₁ φ₀ θ₁ ^ 2 = ricciFlatRootU2 B r₁ φ₀ θ₁)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (ricciFlatTurningRadius B r₁ φ₀ θ₁)))
    (hr_gt_bar : ∀ τ ∈ Ioo a b, ricciFlatTurningRadius B r₁ φ₀ θ₁ < coordCurveOf γ τ 0) :
    Tendsto (fun τ ↦ coordCurveOf γ τ 0 ^ 2) (𝓝[Ioo a b] t₁)
      (𝓝[Ici (ricciFlatRootU2 B r₁ φ₀ θ₁)] (ricciFlatRootU2 B r₁ φ₀ θ₁)) := by
  have hr2_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0 ^ 2) (𝓝[Ioo a b] t₁)
      (𝓝 (ricciFlatRootU2 B r₁ φ₀ θ₁)) := by
    rw [← hu2_eq]; exact hr_lim.pow 2
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr2_lim ?_
  refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [mem_Ici, ← hu2_eq]
  exact pow_le_pow_left₀ hr_bar_pos.le (hr_gt_bar τ hτ).le 2

private lemma ricciFlat_u2_lt_sq {r_bar0 u₂ rt : ℝ}
    (hr_bar_pos : 0 < r_bar0) (hu2_eq : r_bar0 ^ 2 = u₂) (hrp : 0 < rt) (hrt : r_bar0 < rt) :
    u₂ < rt ^ 2 := by
  rw [← hu2_eq]
  exact sq_lt_sq.mpr (by rw [abs_of_pos hr_bar_pos, abs_of_pos hrp]; exact hrt)

private lemma ricciFlat_hasDerivAt_sq {r : ℝ → ℝ} {a b τ : ℝ}
    (hr_c2 : ContDiffOn ℝ 2 r (Ioo a b)) (hτ : τ ∈ Ioo a b) :
    HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
  ((ricciFlat_differentiableAt_of_contDiffOn_two hr_c2 hτ).hasDerivAt.fun_pow 2).congr_deriv
    (by ring)

private lemma ricciFlat_limit_const_on_Ioo {g : ℝ → ℝ} {a b t₁ t c : ℝ}
    (hne : (𝓝[Ioo a b] t₁).NeBot)
    (hconst : ∀ s ∈ Ioo a b, g s = g t)
    (hlim : Tendsto g (𝓝[Ioo a b] t₁) (𝓝 c)) :
    g t = c := by
  have hlim_const : Tendsto g (𝓝[Ioo a b] t₁) (𝓝 (g t)) :=
    tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
  exact tendsto_nhds_unique hlim_const hlim

private lemma ricciFlat_eq_limit_of_hasDerivAt_zero {g : ℝ → ℝ} {a b t₁ t c : ℝ}
    (hne : (𝓝[Ioo a b] t₁).NeBot) (ht : t ∈ Ioo a b)
    (hg : ∀ τ ∈ Ioo a b, HasDerivAt g 0 τ)
    (hlim : Tendsto g (𝓝[Ioo a b] t₁) (𝓝 c)) :
    g t = c :=
  ricciFlat_limit_const_on_Ioo hne
    (fun _ hs ↦ ricciFlat_eq_const_of_hasDerivAt_zero_Ioo hg hs ht) hlim

private lemma ricciFlat_const_theta_t_phi_sol
    {B r₁ φ₀ ε a b t₁ θ₁ φ₁ : ℝ}
    (hB : 0 < B) (hr₁ : 0 < r₁) (hθ_mem : θ₁ ∈ Ioo 0 π)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → ricciFlatSpace B}
    (hr_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 0) (Ioo a b))
    (hφ_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 2) (Ioo a b))
    (hdom : ∀ τ ∈ Ioo a b, 0 < coordCurveOf γ τ 0)
    (hε_dr : ∀ τ ∈ Ioo a b, 0 < ε * deriv (fun s ↦ coordCurveOf γ s 0) τ)
    (hdφ_eq : ∀ τ ∈ Ioo a b,
      deriv (fun s ↦ coordCurveOf γ s 2) τ = √B * φ₀ / coordCurveOf γ τ 0 ^ 2)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (ricciFlatTurningRadius B r₁ φ₀ θ₁)))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hr_gt_bar : ∀ τ ∈ Ioo a b, ricciFlatTurningRadius B r₁ φ₀ θ₁ < coordCurveOf γ τ 0)
    (hcubic_sqrt : ∀ τ ∈ Ioo a b,
      √((coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁)) =
        coordCurveOf γ τ 0 ^ 3 * (ε * deriv (fun s ↦ coordCurveOf γ s 0) τ) / r₁) :
    ∀ t ∈ Ioo a b,
      let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
      let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
      let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
      let η := ricciFlatEta B r₁ φ₀ θ₁
      let k := √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3))
      t = t₁ + (ε / (2 * r₁)) * ellipticCubicPrim2 u₂ r_minus u₄ k (coordCurveOf γ t 0 ^ 2) ∧
        coordCurveOf γ t 2 =
          φ₁ + (ε * √B * φ₀ / (2 * r₁)) *
            ellipticCubicPrim1 u₂ r_minus u₄ k (coordCurveOf γ t 0 ^ 2) := by
  have hne : (𝓝[Ioo a b] t₁).NeBot := ricciFlat_nhdsWithin_Ioo_neBot hab ht₁
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rcases ricciFlat_const_theta_setup hB hr₁ hθ_mem hφ hr_bar with
    ⟨hr_bar_pos, _, hu4_neg, hu3_pos, hu32, _, hu2_eq, hk_sq, hk_lt_one⟩
  let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
  let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
  let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
  let k := √(sin (π / 3 - ricciFlatEta B r₁ φ₀ θ₁ / 3) /
    sin (ricciFlatEta B r₁ φ₀ θ₁ / 3 + π / 3))
  let G : ℝ → ℝ := fun τ ↦
    τ - (ε / (2 * r₁)) * ellipticCubicPrim2 u₂ r_minus u₄ k (coordCurveOf γ τ 0 ^ 2)
  let Hφ : ℝ → ℝ := fun τ ↦
    coordCurveOf γ τ 2 -
      (ε * √B * φ₀ / (2 * r₁)) * ellipticCubicPrim1 u₂ r_minus u₄ k (coordCurveOf γ τ 0 ^ 2)
  have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G 0 τ := by
    intro τ hτ
    have hrp := hdom τ hτ
    have hu_gt : u₂ < coordCurveOf γ τ 0 ^ 2 :=
      ricciFlat_u2_lt_sq hr_bar_pos hu2_eq hrp (hr_gt_bar τ hτ)
    have hp2 := (hasDerivAt_ellipticCubicPrim2 hu_gt hu32 (hu4_neg.trans hu3_pos) hk_sq).comp τ
      (ricciFlat_hasDerivAt_sq hr_c2 hτ)
    refine ((hasDerivAt_id τ).sub (hp2.const_mul (ε / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_sqrt τ hτ]
    have hdr_ne : deriv (fun s ↦ coordCurveOf γ s 0) τ ≠ 0 :=
      fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    field_simp [hdr_ne, hε_ne, hrp.ne', hr₁.ne']
    linarith [hε_sq]
  have hHφ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt Hφ 0 τ := by
    intro τ hτ
    have hrp := hdom τ hτ
    have hu_gt : u₂ < coordCurveOf γ τ 0 ^ 2 :=
      ricciFlat_u2_lt_sq hr_bar_pos hu2_eq hrp (hr_gt_bar τ hτ)
    have hdφ_at := (ricciFlat_differentiableAt_of_contDiffOn_two hφ_c2 hτ).hasDerivAt
    have hp1 := (hasDerivAt_ellipticCubicPrim1 hu_gt hu32 (hu4_neg.trans hu3_pos) hk_sq).comp τ
      (ricciFlat_hasDerivAt_sq hr_c2 hτ)
    refine (hdφ_at.sub (hp1.const_mul (ε * √B * φ₀ / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_sqrt τ hτ, hdφ_eq τ hτ]
    have hdr_ne : deriv (fun s ↦ coordCurveOf γ s 0) τ ≠ 0 :=
      fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    field_simp [hdr_ne, hε_ne, hrp.ne', hr₁.ne']
    ring
  have hu_tendsto := ricciFlat_tendsto_sq_Ici hr_bar_pos hu2_eq hr_lim hr_gt_bar
  have hp2_lim : Tendsto (fun τ ↦ ellipticCubicPrim2 u₂ r_minus u₄ k (coordCurveOf γ τ 0 ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim2 hu32 u₄ hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim2_self] at ht
  have hp1_lim : Tendsto (fun τ ↦ ellipticCubicPrim1 u₂ r_minus u₄ k (coordCurveOf γ τ 0 ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim1 hu32 u₄ hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim1_self] at ht
  intro t ht
  have hG_eq : G t = t₁ := ricciFlat_eq_limit_of_hasDerivAt_zero hne ht hG_deriv <| by
    have hsub := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioo a b) tendsto_id).sub
      (hp2_lim.const_mul (ε / (2 * r₁)))
    rwa [mul_zero, sub_zero] at hsub
  have hHφ_eq : Hφ t = φ₁ := ricciFlat_eq_limit_of_hasDerivAt_zero hne ht hHφ_deriv <| by
    have hsub := hφ_lim.sub (hp1_lim.const_mul (ε * √B * φ₀ / (2 * r₁)))
    rwa [mul_zero, sub_zero] at hsub
  refine ⟨?_, ?_⟩
  · dsimp only [G] at hG_eq; linarith
  · dsimp only [Hφ] at hHφ_eq; linarith

private lemma ricciFlat_const_theta_psi_sol
    {B r₁ φ₀ ε a b t₁ θ₁ ψ₁ : ℝ}
    (hB : 0 < B) (hr₁ : 0 < r₁) (hθ_mem : θ₁ ∈ Ioo 0 π)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → ricciFlatSpace B}
    (hr_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 0) (Ioo a b))
    (hψ_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 3) (Ioo a b))
    (hdom : ∀ τ ∈ Ioo a b, 0 < coordCurveOf γ τ 0 ∧ 0 < ricciFlatPotential B (coordCurveOf γ τ 0))
    (hε_dr : ∀ τ ∈ Ioo a b, 0 < ε * deriv (fun s ↦ coordCurveOf γ s 0) τ)
    (hdφ_eq : ∀ τ ∈ Ioo a b,
      deriv (fun s ↦ coordCurveOf γ s 2) τ = √B * φ₀ / coordCurveOf γ τ 0 ^ 2)
    (hψ_rel : ∀ τ ∈ Ioo a b,
      (ricciFlatPotential B (coordCurveOf γ τ 0) - 1) * cos θ₁ *
          deriv (fun s ↦ coordCurveOf γ s 2) τ +
        ricciFlatPotential B (coordCurveOf γ τ 0) *
          deriv (fun s ↦ coordCurveOf γ s 3) τ = 0)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (ricciFlatTurningRadius B r₁ φ₀ θ₁)))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hr_gt_bar : ∀ τ ∈ Ioo a b, ricciFlatTurningRadius B r₁ φ₀ θ₁ < coordCurveOf γ τ 0)
    (hcubic_sqrt : ∀ τ ∈ Ioo a b,
      √((coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁)) =
        coordCurveOf γ τ 0 ^ 3 * (ε * deriv (fun s ↦ coordCurveOf γ s 0) τ) / r₁) :
    ∀ t ∈ Ioo a b,
      let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
      let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
      let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
      let η := ricciFlatEta B r₁ φ₀ θ₁
      let k := √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3))
      coordCurveOf γ t 3 = (if θ₁ = π / 2 then ψ₁ else
        ψ₁ + (ε * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ / (2 * r₁)) *
          ellipticCubicPrimQuad u₂ r_minus u₄ (√B) k (coordCurveOf γ t 0 ^ 2)) := by
  have hne : (𝓝[Ioo a b] t₁).NeBot := ricciFlat_nhdsWithin_Ioo_neBot hab ht₁
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rcases ricciFlat_const_theta_setup hB hr₁ hθ_mem hφ hr_bar with
    ⟨hr_bar_pos, _, hu4_neg, hu3_pos, hu32, hu2_gt, hu2_eq, hk_sq, hk_lt_one⟩
  let u₂ := ricciFlatRootU2 B r₁ φ₀ θ₁
  let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
  let u₄ := ricciFlatRootU4 B r₁ φ₀ θ₁
  let k := √(sin (π / 3 - ricciFlatEta B r₁ φ₀ θ₁ / 3) /
    sin (ricciFlatEta B r₁ φ₀ θ₁ / 3 + π / 3))
  have hu_tendsto := ricciFlat_tendsto_sq_Ici hr_bar_pos hu2_eq hr_lim hr_gt_bar
  intro t ht
  dsimp only
  split_ifs with hθ_eq
  · have hdψ_zero : ∀ τ ∈ Ioo a b, HasDerivAt (fun s ↦ coordCurveOf γ s 3) 0 τ := by
      intro τ hτ
      have hrel := hψ_rel τ hτ
      rw [hθ_eq, cos_pi_div_two, mul_zero, zero_mul, zero_add] at hrel
      have hd0 : deriv (fun s ↦ coordCurveOf γ s 3) τ = 0 :=
        (mul_eq_zero.mp hrel).resolve_left (hdom τ hτ).2.ne'
      have hd_at := (ricciFlat_differentiableAt_of_contDiffOn_two hψ_c2 hτ).hasDerivAt
      rwa [hd0] at hd_at
    exact ricciFlat_eq_limit_of_hasDerivAt_zero hne ht hdψ_zero hψ_lim
  · have hsB_pos : 0 < √B := sqrt_pos.mpr hB
    have hrm_lt : r_minus < √B :=
      ricciFlat_off_equatorial_rootU3_lt_sqrt hB hr₁ hθ_mem hθ_eq hφ hr_bar
    have hna : -u₂ < √B := by linarith [hsB_pos.trans hu2_gt]
    let Hψ : ℝ → ℝ := fun s ↦
      coordCurveOf γ s 3 - (ε * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ / (2 * r₁)) *
        ellipticCubicPrimQuad u₂ r_minus u₄ (√B) k (coordCurveOf γ s 0 ^ 2)
    have hHψ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt Hψ 0 τ := by
      intro τ hτ
      rcases hdom τ hτ with ⟨hrp, hfp⟩
      have hu_gt : u₂ < coordCurveOf γ τ 0 ^ 2 :=
        ricciFlat_u2_lt_sq hr_bar_pos hu2_eq hrp (hr_gt_bar τ hτ)
      have hdψ_at := (ricciFlat_differentiableAt_of_contDiffOn_two hψ_c2 hτ).hasDerivAt
      have hpq := (hasDerivAt_ellipticCubicPrimQuad hu_gt hu32 (hu4_neg.trans hu3_pos)
        hsB_pos.ne' hna hu2_gt hrm_lt.ne' (by linarith) hk_sq).comp τ
        (ricciFlat_hasDerivAt_sq hr_c2 hτ)
      refine (hdψ_at.sub (hpq.const_mul (ε * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ /
        (2 * r₁)))).congr_deriv ?_
      have hdψ_eq : deriv (fun s ↦ coordCurveOf γ s 3) τ =
          B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ /
            (((coordCurveOf γ τ 0 ^ 2) ^ 2 - B) * coordCurveOf γ τ 0 ^ 2) := by
        have hrel := hψ_rel τ hτ
        have h1 : ricciFlatPotential B (coordCurveOf γ τ 0) *
              deriv (fun s ↦ coordCurveOf γ s 3) τ =
            (1 - ricciFlatPotential B (coordCurveOf γ τ 0)) * cos θ₁ *
              (√B * φ₀ / coordCurveOf γ τ 0 ^ 2) := by
          rw [← hdφ_eq τ hτ]; linarith
        have hf_eq : ricciFlatPotential B (coordCurveOf γ τ 0) =
            ((coordCurveOf γ τ 0 ^ 2) ^ 2 - B) / coordCurveOf γ τ 0 ^ 4 := by
          rw [ricciFlatPotential_def]; field_simp [hrp.ne']
        have h1f_eq : 1 - ricciFlatPotential B (coordCurveOf γ τ 0) =
            B / coordCurveOf γ τ 0 ^ 4 := by
          rw [ricciFlatPotential_def]; ring
        have hB32 : B ^ ((3 : ℝ) / 2) = B * √B := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hB, rpow_one, ← sqrt_eq_rpow]
        have hden_ne : (coordCurveOf γ τ 0 ^ 2) ^ 2 - B ≠ 0 := by
          have : (coordCurveOf γ τ 0 ^ 2) ^ 2 - B =
              coordCurveOf γ τ 0 ^ 4 * ricciFlatPotential B (coordCurveOf γ τ 0) := by
            rw [hf_eq]; field_simp [hrp.ne']
          rw [this]
          exact mul_ne_zero (pow_ne_zero 4 hrp.ne') hfp.ne'
        rw [eq_div_iff (mul_ne_zero hden_ne (pow_ne_zero 2 hrp.ne'))]
        have hmul := congrArg (coordCurveOf γ τ 0 ^ 6 * ·) h1
        rw [h1f_eq, hf_eq] at hmul
        field_simp [hrp.ne'] at hmul
        rw [hB32]
        nlinarith
      rw [hcubic_sqrt τ hτ, hdψ_eq, sq_sqrt hB.le]
      have hdr_ne : deriv (fun s ↦ coordCurveOf γ s 0) τ ≠ 0 :=
        fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
      have hden_ne : (coordCurveOf γ τ 0 ^ 2) ^ 2 - B ≠ 0 := by
        have hr_gt_B : B < coordCurveOf γ τ 0 ^ 4 := by
          have h0 := ricciFlatPotential_def B (coordCurveOf γ τ 0) ▸ hfp
          rw [sub_pos, div_lt_one (pow_pos hrp 4)] at h0
          exact h0
        linarith [show (coordCurveOf γ τ 0 ^ 2) ^ 2 = coordCurveOf γ τ 0 ^ 4 by ring]
      field_simp [hdr_ne, hε_ne, hrp.ne', hr₁.ne', hden_ne]
      ring
    have hpq_lim : Tendsto (fun τ ↦ ellipticCubicPrimQuad u₂ r_minus u₄ (√B) k
          (coordCurveOf γ τ 0 ^ 2)) (𝓝[Ioo a b] t₁) (𝓝 0) := by
      have hcont := (continuousOn_ellipticCubicPrimQuad hu32 (hu4_neg.trans (hsB_pos.trans hu2_gt))
        hsB_pos.ne' hna hu2_gt hrm_lt.ne' (by linarith) hk_lt_one).continuousWithinAt
        Set.self_mem_Ici
      have ht' := hcont.tendsto.comp hu_tendsto
      rwa [ellipticCubicPrimQuad_self] at ht'
    have hHψ_eq : Hψ t = ψ₁ := ricciFlat_eq_limit_of_hasDerivAt_zero hne ht hHψ_deriv <| by
      have hsub := hψ_lim.sub (hpq_lim.const_mul (ε * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ /
        (2 * r₁)))
      rwa [mul_zero, sub_zero] at hsub
    dsimp only [Hψ] at hHψ_eq; linarith

private lemma ricciFlat_cubic_vel_sq {B r₁ φ₀ θ₁ ε rt drt : ℝ}
    (hB : 0 < B) (hr₁_ne : r₁ ≠ 0) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hε_sq : ε ^ 2 = 1) (hrp : 0 < rt) (hfp : 0 < ricciFlatPotential B rt)
    (hE : drt ^ 2 / ricciFlatPotential B rt + B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * rt ^ 2) +
        B * φ₀ ^ 2 * cos θ₁ ^ 2 / (4 * rt ^ 2 * ricciFlatPotential B rt) = r₁ ^ 2) :
    (rt ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
        (rt ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
        (rt ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁) =
      (rt ^ 3 * (ε * drt) / r₁) ^ 2 := by
  have hf_eq : ricciFlatPotential B rt = ((rt ^ 2) ^ 2 - B) / rt ^ 4 := by
    rw [ricciFlatPotential_def]; field_simp [hrp.ne']
  have hmul := congrArg (rt ^ 4 * ricciFlatPotential B rt * ·) hE
  have hr4f : rt ^ 4 * ricciFlatPotential B rt = (rt ^ 2) ^ 2 - B := by
    rw [hf_eq]; field_simp [hrp.ne']
  have hleft : rt ^ 4 * ricciFlatPotential B rt *
      (drt ^ 2 / ricciFlatPotential B rt + B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * rt ^ 2) +
        B * φ₀ ^ 2 * cos θ₁ ^ 2 / (4 * rt ^ 2 * ricciFlatPotential B rt)) =
      rt ^ 4 * drt ^ 2 +
        B * φ₀ ^ 2 * sin θ₁ ^ 2 * ((rt ^ 2) ^ 2 - B) / (4 * rt ^ 2) +
        B * φ₀ ^ 2 * cos θ₁ ^ 2 * rt ^ 2 / 4 := by
    have hf_ne : ricciFlatPotential B rt ≠ 0 := hfp.ne'
    calc
      rt ^ 4 * ricciFlatPotential B rt *
          (drt ^ 2 / ricciFlatPotential B rt + B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * rt ^ 2) +
            B * φ₀ ^ 2 * cos θ₁ ^ 2 / (4 * rt ^ 2 * ricciFlatPotential B rt))
        = rt ^ 4 * drt ^ 2 +
            B * φ₀ ^ 2 * sin θ₁ ^ 2 * (rt ^ 4 * ricciFlatPotential B rt) / (4 * rt ^ 2) +
            B * φ₀ ^ 2 * cos θ₁ ^ 2 * rt ^ 2 / 4 := by
          field_simp [hrp.ne', hf_ne]
      _ = _ := by rw [hr4f]
  rw [hleft, hr4f] at hmul
  have htrig : sin θ₁ ^ 2 + cos θ₁ ^ 2 = 1 := sin_sq_add_cos_sq θ₁
  have hP_val : (rt ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
        (rt ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
        (rt ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁) =
      rt ^ 6 * drt ^ 2 / r₁ ^ 2 := by
    rw [ricciFlatCubic_eq_prod_roots hB hr₁_ne hφ (rt ^ 2) (θ := θ₁),
      eq_div_iff (pow_ne_zero 2 hr₁_ne)]
    have hmul' := congrArg (4 * rt ^ 2 * ·) hmul
    field_simp [hrp.ne'] at hmul' ⊢
    have hsin2 : cos θ₁ ^ 2 = 1 - sin θ₁ ^ 2 := by linarith
    rw [hsin2] at hmul'
    nlinarith
  rw [hP_val]
  have h2 : (ε * drt) ^ 2 = drt ^ 2 := by rw [mul_pow, hε_sq, one_mul]
  rw [div_pow, mul_pow, h2]
  ring

/-- Closed-form geodesic solution on `ricciFlatSpace B` over `(a, b)` for constant polar angle
`θ = θ₁ ∈ (0, π)`, parameter regime `|φ₀| ≥ 2 * |r₁| / B^(1/4)` with `r₁ > 0` and strict
turning point `r̄₀ > B^(1/4)`, radial monotonicity `ε ∈ {1, -1}`, and boundary limits at
`t₁ ∈ [a, b]` as `r → r̄₀`. Every point satisfies `r̄₀ < r(t)`, `t(r)` and `φ(r)` are given in
terms of `legendreE` and `legendreF` with modulus
`k ^ 2 = sin (π / 3 - η / 3) / sin (η / 3 + π / 3) ∈ (0, 1)`, and `ψ(r)` splits cleanly into
`ψ₁` when `θ₁ = π / 2` (where `r_- = √B`) and the `legendreF`/`legendrePi` formula with
`1 / (2 * √2 * r₁ ^ 2)` prefactors when `θ₁ ≠ π / 2`. -/
theorem ricciFlat_geodesic_const_theta {B r₁ φ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hB : 0 < B) (hr₁ : 0 < r₁) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|)
    (hr_bar : ricciFlatRadius B < ricciFlatTurningRadius B r₁ φ₀ θ₁)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → ricciFlatSpace B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (ricciFlatTurningRadius B r₁ φ₀ θ₁)))
    (hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo a b] t₁) (𝓝 φ₁))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hdφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0 ^ 2 * deriv (fun s ↦ coordCurveOf γ s 2) τ)
      (𝓝[Ioo a b] t₁) (𝓝 (√B * φ₀)))
    (hdr_lim : Tendsto
      (fun τ ↦
        deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 /
            ricciFlatPotential B (coordCurveOf γ τ 0) +
          B * φ₀ ^ 2 * cos θ₁ ^ 2 /
            (4 * coordCurveOf γ τ 0 ^ 2 * ricciFlatPotential B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁)
      (𝓝 (r₁ ^ 2 - B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * ricciFlatTurningRadius B r₁ φ₀ θ₁ ^ 2)))) :
    ∀ t ∈ Ioo a b,
      let rt := coordCurveOf γ t 0
      let r_bar0 := ricciFlatTurningRadius B r₁ φ₀ θ₁
      let η := ricciFlatEta B r₁ φ₀ θ₁
      let r_minus := ricciFlatRootU3 B r₁ φ₀ θ₁
      let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
      let Q := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
      let α := arcsin √((12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 + 2 * π / 3)) /
        (12 * r₁ ^ 2 * rt ^ 2 - B * φ₀ ^ 2 + 2 * S * cos (η / 3 - 2 * π / 3)))
      let k := √(sin (π / 3 - η / 3) / sin (η / 3 + π / 3))
      let h₁ := (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3) - 12 * √B * r₁ ^ 2) /
        (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3) - 12 * √B * r₁ ^ 2)
      let h₂ := (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3) + 12 * √B * r₁ ^ 2) /
        (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3) + 12 * √B * r₁ ^ 2)
      r_bar0 < rt ∧
        t = t₁ +
          √(rt ^ 4 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2) - r_minus) * rt ^ 2 -
              B ^ 2 * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * r₁ ^ 2 * r_minus)) /
              (ε * r₁ * √(rt ^ 2 - r_minus)) -
            Q * √(sin (η / 3 + π / 3)) / (ε * √2 * r₁ ^ 2) * TauCeti.Real.legendreE α k +
            ε * √2 * r_bar0 ^ 2 / (Q * √(sin (η / 3 + π / 3))) * TauCeti.Real.legendreF α k ∧
        coordCurveOf γ t 2 = φ₁ +
          ε * √(2 * B) * φ₀ / (Q * √(sin (η / 3 + π / 3))) * TauCeti.Real.legendreF α k ∧
        coordCurveOf γ t 3 = (if θ₁ = π / 2 then ψ₁ else
          ψ₁ +
            ε * √2 * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ₁ * TauCeti.Real.legendreF α k /
                ((r_minus ^ 2 - B) * Q * √(sin (η / 3 + π / 3))) -
              ε * B * φ₀ * Q * cos θ₁ * sin (η / 3) * TauCeti.Real.legendrePi α k h₁ /
                (2 * √2 * r₁ ^ 2 * (r_minus - √B) * (r_bar0 ^ 2 - √B) *
                  √(sin (η / 3 + π / 3))) +
              ε * B * φ₀ * Q * cos θ₁ * sin (η / 3) * TauCeti.Real.legendrePi α k h₂ /
                (2 * √2 * r₁ ^ 2 * (r_minus + √B) * (r_bar0 ^ 2 + √B) *
                  √(sin (η / 3 + π / 3)))) := by
  have hne : (𝓝[Ioo a b] t₁).NeBot := ricciFlat_nhdsWithin_Ioo_neBot hab ht₁
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hr₀_pos : 0 < ricciFlatRadius B := ricciFlatRadius_pos hB
  have hφ₀_ne : φ₀ ≠ 0 := by
    have hpos : 0 < 2 * |r₁| / ricciFlatRadius B :=
      div_pos (mul_pos two_pos (abs_pos.mpr hr₁.ne')) hr₀_pos
    exact abs_pos.mp (hpos.trans_le hφ)
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      0 < coordCurveOf γ τ 0 ∧
        0 < ricciFlatPotential B (coordCurveOf γ τ 0) ∧
        ricciFlatRadius B < coordCurveOf γ τ 0 := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hrp, _, _, hfp⟩
    have hrp' : 0 < coordCurveOf γ τ 0 := by simpa only [coordCurveOf_apply] using hrp
    have hfp' : 0 < ricciFlatPotential B (coordCurveOf γ τ 0) := by
      simpa only [coordCurveOf_apply] using hfp
    exact ⟨hrp', hfp', ricciFlatRadius_lt_of_pos_of_potential_pos hB hrp' hfp'⟩
  have hθ_mem : θ₁ ∈ Ioo 0 π := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_ricciFlatPotential B).continuousOn).mp
      (γ ((a + b) / 2)).ofWithMetric.2 with ⟨_, hθ0, hθπ, _⟩
    change 0 < (γ ((a + b) / 2)).ofWithMetric.1 1 at hθ0
    change (γ ((a + b) / 2)).ofWithMetric.1 1 < π at hθπ
    rw [← coordCurveOf_apply γ _, hθ _ ht₀] at hθ0 hθπ
    exact ⟨hθ0, hθπ⟩
  rcases ricciFlat_const_theta_setup hB hr₁ hθ_mem hφ hr_bar with
    ⟨_, hη, hu4_neg, _, _, _, hu2_eq, _, _⟩
  obtain ⟨hc, _⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
    (contDiffOn_ricciFlatPotential B) isOpen_Ioo).mp hγ
  have hr_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 0) (Ioo a b) :=
    ricciFlat_contDiffOn_coord_proj hc 0
  have hφ_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 2) (Ioo a b) :=
    ricciFlat_contDiffOn_coord_proj hc 2
  have hψ_c2 : ContDiffOn ℝ 2 (fun τ ↦ coordCurveOf γ τ 3) (Ioo a b) :=
    ricciFlat_contDiffOn_coord_proj hc 3
  have hred := ricciFlat_geodesicODE_const_theta isOpen_Ioo hγ hθ
  -- Step 1: First integral `r(τ)² * φ'(τ) = √B * φ₀` and dichotomy relation `\ref{eqf1}`.
  have hφ_first : ∀ τ ∈ Ioo a b,
      coordCurveOf γ τ 0 ^ 2 * deriv (fun s ↦ coordCurveOf γ s 2) τ = √B * φ₀ :=
    fun τ hτ ↦ ricciFlat_limit_const_on_Ioo
      (g := fun s ↦ coordCurveOf γ s 0 ^ 2 * deriv (fun u ↦ coordCurveOf γ u 2) s) hne
      (fun s hs ↦ ricciFlat_sq_mul_deriv_phi_const hr_c2 hφ_c2
        (fun u hu ↦ (hdom u hu).1) hred.eq23 hs hτ)
      hdφ_lim
  have hdφ_eq : ∀ τ ∈ Ioo a b,
      deriv (fun s ↦ coordCurveOf γ s 2) τ = √B * φ₀ / coordCurveOf γ τ 0 ^ 2 := by
    intro τ hτ
    rw [eq_div_iff (pow_ne_zero 2 (hdom τ hτ).1.ne'), mul_comm]
    exact hφ_first τ hτ
  have hψ_rel : ∀ τ ∈ Ioo a b,
      (ricciFlatPotential B (coordCurveOf γ τ 0) - 1) * cos θ₁ *
          deriv (fun s ↦ coordCurveOf γ s 2) τ +
        ricciFlatPotential B (coordCurveOf γ τ 0) *
          deriv (fun s ↦ coordCurveOf γ s 3) τ = 0 := by
    rcases ricciFlat_const_theta_dichotomy hγ hθ with hφ0 | hrel
    · exfalso
      have h0 := hφ0 ((a + b) / 2) ht₀
      have h1 := hφ_first ((a + b) / 2) ht₀
      rw [h0, mul_zero] at h1
      exact mul_ne_zero (sqrt_pos.mpr hB).ne' hφ₀_ne h1.symm
    · exact hrel
  -- Step 2: Energy first integral equals `r₁²`.
  let E : ℝ → ℝ := fun τ ↦
    deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 / ricciFlatPotential B (coordCurveOf γ τ 0) +
      B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * coordCurveOf γ τ 0 ^ 2) +
      B * φ₀ ^ 2 * cos θ₁ ^ 2 /
        (4 * coordCurveOf γ τ 0 ^ 2 * ricciFlatPotential B (coordCurveOf γ τ 0))
  have hE_deriv : ∀ τ ∈ Ioo a b, HasDerivAt E 0 τ := by
    have hE0 := ricciFlat_const_theta_energy_deriv_zero hr_c2 (fun u hu ↦ (hdom u hu).1)
      (fun u hu ↦ (hdom u hu).2.1) hφ_first hψ_rel hred.eq21
    have hEq : (fun s ↦
        deriv (fun t ↦ coordCurveOf γ t 0) s ^ 2 /
            ricciFlatPotential B (coordCurveOf γ s 0) +
          (√B * φ₀) ^ 2 * sin θ₁ ^ 2 / (4 * coordCurveOf γ s 0 ^ 2) +
          (√B * φ₀) ^ 2 * cos θ₁ ^ 2 /
            (4 * coordCurveOf γ s 0 ^ 2 * ricciFlatPotential B (coordCurveOf γ s 0))) = E := by
      funext s
      dsimp only [E]
      rw [mul_pow, sq_sqrt hB.le]
    rwa [hEq] at hE0
  have hE_eq : ∀ τ ∈ Ioo a b, E τ = r₁ ^ 2 := by
    intro τ hτ
    refine ricciFlat_eq_limit_of_hasDerivAt_zero hne hτ hE_deriv ?_
    have hsin_lim : Tendsto (fun s ↦ B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * coordCurveOf γ s 0 ^ 2))
        (𝓝[Ioo a b] t₁)
        (𝓝 (B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * ricciFlatTurningRadius B r₁ φ₀ θ₁ ^ 2))) :=
      tendsto_const_nhds.div ((hr_lim.pow 2).const_mul 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr₀_pos.trans hr_bar).ne'))
    have h1 := hdr_lim.add hsin_lim
    have hval : (r₁ ^ 2 - B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * ricciFlatTurningRadius B r₁ φ₀ θ₁ ^ 2)) +
        B * φ₀ ^ 2 * sin θ₁ ^ 2 / (4 * ricciFlatTurningRadius B r₁ φ₀ θ₁ ^ 2) = r₁ ^ 2 := by ring
    rw [hval] at h1
    exact h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s _ ↦ by
      dsimp only [E]; ring))
  -- Step 3: Cubic velocity identity `(r τ² - u₂)(r τ² - u₃)(r τ² - u₄) = (r τ³ ε r'(τ) / r₁)²`.
  have hcubic_sq (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁) =
        (coordCurveOf γ τ 0 ^ 3 * (ε * deriv (fun s ↦ coordCurveOf γ s 0) τ) / r₁) ^ 2 := by
    rcases hdom τ hτ with ⟨hrp, hfp, _⟩
    exact ricciFlat_cubic_vel_sq hB hr₁.ne' hφ hε_sq hrp hfp (hE_eq τ hτ)
  have hrm_le : ricciFlatRootU3 B r₁ φ₀ θ₁ ≤ √B := by
    by_cases hθ_eq : θ₁ = π / 2
    · rw [hθ_eq]
      exact (ricciFlat_equatorial_rootU3_eq_sqrt hB hr₁ hφ (by rwa [← hθ_eq])).le
    · exact (ricciFlat_off_equatorial_rootU3_lt_sqrt hB hr₁ hθ_mem hθ_eq hφ hr_bar).le
  have hr_gt_bar : ∀ τ ∈ Ioo a b, ricciFlatTurningRadius B r₁ φ₀ θ₁ < coordCurveOf γ τ 0 := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hrp, _, hr_gt_r0⟩
    have hrhs_pos : 0 < (coordCurveOf γ τ 0 ^ 3 *
        (ε * deriv (fun s ↦ coordCurveOf γ s 0) τ) / r₁) ^ 2 :=
      sq_pos_of_pos (div_pos (mul_pos (pow_pos hrp 3) (hε_dr τ hτ)) hr₁)
    have hprod_pos : 0 < (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
        (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
        (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁) := by
      rwa [hcubic_sq τ hτ]
    have hu4_lt : ricciFlatRootU4 B r₁ φ₀ θ₁ < coordCurveOf γ τ 0 ^ 2 :=
      hu4_neg.trans (sq_pos_of_pos hrp)
    have hB_lt_r2 : √B < coordCurveOf γ τ 0 ^ 2 := by
      rw [← ricciFlatRadius_sq hB.le]
      exact sq_lt_sq.mpr (by rw [abs_of_pos hr₀_pos, abs_of_pos hrp]; exact hr_gt_r0)
    have hu3_lt : ricciFlatRootU3 B r₁ φ₀ θ₁ < coordCurveOf γ τ 0 ^ 2 :=
      hrm_le.trans_lt hB_lt_r2
    have hu_lt_2 : coordCurveOf γ τ 0 ^ 2 ≤ ricciFlatRootU2 B r₁ φ₀ θ₁ → False := by
      intro hle
      have hfac2 : 0 < (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁) :=
        mul_pos (sub_pos.mpr hu3_lt) (sub_pos.mpr hu4_lt)
      have hle0 : (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hfac2.le
      exact hle0.not_gt hprod_pos
    have hu2_lt : ricciFlatRootU2 B r₁ φ₀ θ₁ < coordCurveOf γ τ 0 ^ 2 := lt_of_not_ge hu_lt_2
    rw [← hu2_eq] at hu2_lt
    exact lt_of_pow_lt_pow_left₀ 2 hrp.le hu2_lt
  have hcubic_sqrt (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      √((coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU2 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU3 B r₁ φ₀ θ₁) *
          (coordCurveOf γ τ 0 ^ 2 - ricciFlatRootU4 B r₁ φ₀ θ₁)) =
        coordCurveOf γ τ 0 ^ 3 * (ε * deriv (fun s ↦ coordCurveOf γ s 0) τ) / r₁ := by
    have hrp := (hdom τ hτ).1
    have hrhs_pos : 0 < coordCurveOf γ τ 0 ^ 3 *
        (ε * deriv (fun s ↦ coordCurveOf γ s 0) τ) / r₁ :=
      div_pos (mul_pos (pow_pos hrp 3) (hε_dr τ hτ)) hr₁
    rw [hcubic_sq τ hτ, sqrt_sq hrhs_pos.le]
  have htφ := ricciFlat_const_theta_t_phi_sol hB hr₁ hθ_mem hφ hr_bar hε hab ht₁ hr_c2 hφ_c2
    (fun τ hτ ↦ (hdom τ hτ).1) hε_dr hdφ_eq hr_lim hφ_lim hr_gt_bar hcubic_sqrt
  have hψsol := ricciFlat_const_theta_psi_sol hB hr₁ hθ_mem hφ hr_bar hε hab ht₁ hr_c2 hψ_c2
    (fun τ hτ ↦ ⟨(hdom τ hτ).1, (hdom τ hτ).2.1⟩) hε_dr hdφ_eq hψ_rel hr_lim hψ_lim hr_gt_bar
    hcubic_sqrt
  intro t ht
  rcases htφ t ht with ⟨ht_eq, hφ_eq⟩
  have hrt_gt := hr_gt_bar t ht
  refine ⟨hrt_gt, ?_, ?_, ?_⟩
  · have hval := ricciFlat_prim2_eval hB hr₁ hθ_mem hφ hr_bar hε hrt_gt
    refine ht_eq.trans ?_
    dsimp only
    rw [hval, ← add_assoc, ← add_sub_assoc]
  · have hamp_eq := ricciFlat_ellipticAmplitude_eq (B := B) (φ₀ := φ₀) (θ₁ := θ₁)
      (rt := coordCurveOf γ t 0) hr₁
    have hsdiff := ricciFlat_sqrt_diff_u2_u4 hB hr₁ hη (θ₁ := θ₁)
    dsimp only at hamp_eq hsdiff
    have hQ_pos : 0 < (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4) :=
      rpow_pos_of_pos (by positivity) _
    have hsin_pos : 0 < sin (ricciFlatEta B r₁ φ₀ θ₁ / 3 + π / 3) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hη.1, pi_pos]) (by linarith [hη.2, pi_pos])
    have hs_sin_ne : √(sin (ricciFlatEta B r₁ φ₀ θ₁ / 3 + π / 3)) ≠ 0 :=
      (sqrt_pos.mpr hsin_pos).ne'
    have hs2_ne : (√2 : ℝ) ≠ 0 := by positivity
    have hsqrt2B : √(2 * B) = √2 * √B := sqrt_mul (by norm_num) B
    refine hφ_eq.trans ?_
    dsimp only
    rw [ellipticCubicPrim1_def, hamp_eq, hsdiff, hsqrt2B]
    field_simp [hr₁.ne', hQ_pos.ne', hs_sin_ne, hs2_ne]
  · have hψ_eq := hψsol t ht
    dsimp only at hψ_eq ⊢
    split_ifs with hθ_eq
    · simpa only [hθ_eq, ↓reduceIte] using hψ_eq
    · simp only [hθ_eq, ↓reduceIte] at hψ_eq
      have hval := ricciFlat_primQuad_eval (ε := ε) (rt := coordCurveOf γ t 0)
        hB hr₁ hθ_mem hθ_eq hφ hr_bar
      refine hψ_eq.trans ?_
      rw [hval, ← add_assoc, ← add_sub_assoc]

end Papers.arxiv_2305_18621
