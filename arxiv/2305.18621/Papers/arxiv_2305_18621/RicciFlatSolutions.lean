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
public import Papers.arxiv_2305_18621.RicciFlatGeodesics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ClusterPt

/-!
# Closed-Form Constant-`θ` Geodesic Solutions on Ricci-Flat Eguchi-Hanson Metrics

This module completes the formalization of Section 4 ("Geodesics for constant `θ` on
Eguchi-Hanson metrics") of `arXiv:2305.18621v1`:

1. **Turning-point parameters and trigonometric cubic roots**: `ricciFlatParamT`, `ricciFlatEta`,
   `ricciFlatTurningRadius`, and the three cubic roots `ricciFlatRootU2`, `ricciFlatRootU3`,
   `ricciFlatRootU4`, together with `ricciFlatTurningRadius_sq`.
2. **Lemma 4.2 (`\ref{lemm4-1}`)**: the turning-point lower bound `ricciFlatTurningRadius_ge` and
   repaired equality characterization `ricciFlatTurningRadius_eq_iff`.
3. **Cubic factorization**: `ricciFlatCubic_eq_prod_roots` via trigonometric Vieta identities.
4. **Theorem 4.1 (`\ref{thm6}`, repaired)**: closed-form geodesic solution
   `ricciFlat_geodesic_const_theta` for `r̄₀ > B^(1/4)` in terms of `legendreF`, `legendreE`,
   and `legendrePi` with repaired reciprocal modulus `k ^ 2 = sin(π/3 - η/3) / sin(η/3 + π/3)`,
   repaired `1 / (2 * √2 * r₁ ^ 2)` prefactors on the `Π(h₁)` and `Π(h₂)` terms of `ψ(r)`, and
   equatorial specialization (`θ₁ = π / 2 → ψ = ψ₁`).
5. **Theorem 4.2 (repaired)**: closed-form solution `ricciFlat_geodesic_const_theta_through_r0`
   for constant-`θ` geodesics passing through `B^(1/4)`, deducing `θ₁ = π / 2` and `ψ = ψ₁`
   with repaired `|φ₀|` bound and repaired `B * φ₀ ^ 2` denominator.

## Source correspondence

* Section 4 of `arXiv:2305.18621v1`: Lemma 4.2 (`\ref{lemm4-1}`), Theorem 4.1 (`\ref{thm6}`),
  and Theorem 4.2 (unlabeled theorem at the end of Section 4).

## Formalization Notes

* Theorem 4.1 (`\ref{thm6}`): repaired reciprocal elliptic parameter
  `k ^ 2 = sin (π / 3 - η / 3) / sin (η / 3 + π / 3) ∈ (0, 1)`, repaired `1 / (2 * √2 * r₁ ^ 2)`
  prefactor on the `Π(h₁)` and `Π(h₂)` terms of `ψ(r)`, and explicit equatorial case split
  (`ψ(t) = ψ₁` when `θ₁ = π / 2`, where `r_- = √B`).
* Theorem 4.2: repaired `|φ₀|` bound `r₁ > B^(1/4) * |φ₀| / 2` and repaired `B * φ₀ ^ 2` and
  `ricciFlatRadius B` in `t(r)` (source had copy-paste `r₀ ^ 4 * θ₀ ^ 2` and undefined `r₀`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-! ### Parameters, Turning Radius, and Trigonometric Cubic Roots -/

/-- Auxiliary cubic-angle parameter `T = ricciFlatAuxT θ (√B * φ₀ ^ 2 / (4 * r₁ ^ 2))` associated
with the constant-`θ` radial turning-point cubic. -/
def ricciFlatParamT (B r₁ φ₀ θ : ℝ) : ℝ :=
  ricciFlatAuxT θ (√B * φ₀ ^ 2 / (4 * r₁ ^ 2))

/-- Unfolding lemma for `ricciFlatParamT`. -/
theorem ricciFlatParamT_def (B r₁ φ₀ θ : ℝ) :
    ricciFlatParamT B r₁ φ₀ θ = ricciFlatAuxT θ (√B * φ₀ ^ 2 / (4 * r₁ ^ 2)) :=
  (rfl)

/-- Rationalized form of `ricciFlatParamT`:
`√B * φ₀² * (216 * r₁⁴ * sin² θ - B * φ₀⁴ - 72 * r₁⁴) / √((B * φ₀⁴ + 48 * r₁⁴)³)`. -/
theorem ricciFlatParamT_eq {B r₁ φ₀ θ : ℝ} (hB : 0 ≤ B) (hr₁ : r₁ ≠ 0) :
    ricciFlatParamT B r₁ φ₀ θ =
      √B * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) /
        √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) := by
  rw [ricciFlatParamT_def, ricciFlatAuxT_def]
  have hr4_pos : 0 < r₁ ^ 4 := by positivity
  have hsum_pos : 0 < B * φ₀ ^ 4 + 48 * r₁ ^ 4 := by positivity
  have hx2_eq : (√B * φ₀ ^ 2 / (4 * r₁ ^ 2)) ^ 2 + 3 =
      (B * φ₀ ^ 4 + 48 * r₁ ^ 4) / (16 * r₁ ^ 4) := by
    rw [div_pow, mul_pow, sq_sqrt hB]
    field_simp [hr₁]
    ring
  have hpow32 : ((√B * φ₀ ^ 2 / (4 * r₁ ^ 2)) ^ 2 + 3) ^ (3 / 2 : ℝ) =
      √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) / (64 * r₁ ^ 6) := by
    rw [hx2_eq, div_rpow hsum_pos.le (by positivity)]
    have hnum : (B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ (3 / 2 : ℝ) =
        √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) := by
      rw [sqrt_eq_rpow, ← rpow_natCast (B * φ₀ ^ 4 + 48 * r₁ ^ 4) 3,
        ← rpow_mul hsum_pos.le]
      norm_num
    have hden : (16 * r₁ ^ 4) ^ (3 / 2 : ℝ) = 64 * r₁ ^ 6 := by
      have hsq : 16 * r₁ ^ 4 = (4 * r₁ ^ 2) ^ 2 := by ring
      rw [hsq, ← rpow_natCast (4 * r₁ ^ 2) 2, ← rpow_mul (by positivity)]
      norm_num
      ring
    rw [hnum, hden]
  have hnum_eq : √B * φ₀ ^ 2 / (4 * r₁ ^ 2) *
      (27 * sin θ ^ 2 - 2 * (√B * φ₀ ^ 2 / (4 * r₁ ^ 2)) ^ 2 - 9) =
      √B * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) /
        (32 * r₁ ^ 6) := by
    rw [div_pow, mul_pow, sq_sqrt hB]
    field_simp [hr₁]
    ring
  have hsqrt_ne : √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) ≠ 0 :=
    (sqrt_pos.mpr (pow_pos hsum_pos 3)).ne'
  rw [hpow32, hnum_eq]
  field_simp [hr₁, hsqrt_ne]
  ring

/-- Trigonometric angle `η = arccos T` associated with the depressed radial cubic. -/
def ricciFlatEta (B r₁ φ₀ θ : ℝ) : ℝ :=
  arccos (ricciFlatParamT B r₁ φ₀ θ)

/-- Unfolding lemma for `ricciFlatEta`. -/
theorem ricciFlatEta_def (B r₁ φ₀ θ : ℝ) :
    ricciFlatEta B r₁ φ₀ θ = arccos (ricciFlatParamT B r₁ φ₀ θ) :=
  (rfl)

/-- Radial turning point `r̄₀` for constant-`θ` Ricci-flat geodesics. -/
def ricciFlatTurningRadius (B r₁ φ₀ θ : ℝ) : ℝ :=
  (1 / (2 * √3)) *
    √(B * φ₀ ^ 2 / r₁ ^ 2 -
      2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3))

/-- Unfolding lemma for `ricciFlatTurningRadius`. -/
theorem ricciFlatTurningRadius_def (B r₁ φ₀ θ : ℝ) :
    ricciFlatTurningRadius B r₁ φ₀ θ =
      (1 / (2 * √3)) *
        √(B * φ₀ ^ 2 / r₁ ^ 2 -
          2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
            cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3)) :=
  (rfl)

/-- Largest real root `u₂ = r̄₀²` of the radial cubic `P(u)`. -/
def ricciFlatRootU2 (B r₁ φ₀ θ : ℝ) : ℝ :=
  (1 / (12 * r₁ ^ 2)) *
    (B * φ₀ ^ 2 -
      2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3))

/-- Unfolding lemma for `ricciFlatRootU2`. -/
theorem ricciFlatRootU2_def (B r₁ φ₀ θ : ℝ) :
    ricciFlatRootU2 B r₁ φ₀ θ =
      (1 / (12 * r₁ ^ 2)) *
        (B * φ₀ ^ 2 -
          2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) *
            cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3)) :=
  (rfl)

/-- Middle real root `u₃ = r_-` of the radial cubic `P(u)`. -/
def ricciFlatRootU3 (B r₁ φ₀ θ : ℝ) : ℝ :=
  (1 / (12 * r₁ ^ 2)) *
    (B * φ₀ ^ 2 -
      2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 - 2 * π / 3))

/-- Unfolding lemma for `ricciFlatRootU3`. -/
theorem ricciFlatRootU3_def (B r₁ φ₀ θ : ℝ) :
    ricciFlatRootU3 B r₁ φ₀ θ =
      (1 / (12 * r₁ ^ 2)) *
        (B * φ₀ ^ 2 -
          2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) *
            cos (ricciFlatEta B r₁ φ₀ θ / 3 - 2 * π / 3)) :=
  (rfl)

/-- Smallest real root `u₄` of the radial cubic `P(u)`. -/
def ricciFlatRootU4 (B r₁ φ₀ θ : ℝ) : ℝ :=
  (1 / (12 * r₁ ^ 2)) *
    (B * φ₀ ^ 2 -
      2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (ricciFlatEta B r₁ φ₀ θ / 3))

/-- Unfolding lemma for `ricciFlatRootU4`. -/
theorem ricciFlatRootU4_def (B r₁ φ₀ θ : ℝ) :
    ricciFlatRootU4 B r₁ φ₀ θ =
      (1 / (12 * r₁ ^ 2)) *
        (B * φ₀ ^ 2 -
          2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (ricciFlatEta B r₁ φ₀ θ / 3)) :=
  (rfl)

private lemma cos_eta_add_two_pi_div_three_le (x : ℝ) :
    cos (arccos x / 3 + 2 * π / 3) ≤ -1 / 2 := by
  have h0 : 0 ≤ arccos x := arccos_nonneg x
  have hpi : arccos x ≤ π := arccos_le_pi x
  have hle : cos (arccos x / 3 + 2 * π / 3) ≤ cos (2 * π / 3) :=
    strictAntiOn_cos.antitoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith)
  have hval : cos (2 * π / 3) = -1 / 2 := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    ring
  linarith

/-- The turning radius satisfies `r̄₀ ^ 2 = u₂` for `B ≥ 0` and `r₁ ≠ 0`. -/
theorem ricciFlatTurningRadius_sq {B r₁ φ₀ θ : ℝ} (hB : 0 ≤ B) (hr₁ : r₁ ≠ 0) :
    ricciFlatTurningRadius B r₁ φ₀ θ ^ 2 = ricciFlatRootU2 B r₁ φ₀ θ := by
  rw [ricciFlatTurningRadius_def, ricciFlatRootU2_def]
  have hcos : cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) ≤ -1 / 2 :=
    cos_eta_add_two_pi_div_three_le _
  have hrad_nn : 0 ≤ B * φ₀ ^ 2 / r₁ ^ 2 -
      2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) := by
    have h1 : 0 ≤ B * φ₀ ^ 2 / r₁ ^ 2 := by positivity
    have h2 : 0 ≤ -2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) := by
      have heq : -2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
          cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) =
          2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
            (-cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3)) := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (by linarith)
    linarith
  have hsqrt_div : √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) =
      √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / r₁ ^ 2 := by
    have heq : B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B =
        (B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (r₁ ^ 2) ^ 2 := by
      field_simp [hr₁]
    rw [heq, sqrt_div (by positivity), sqrt_sq (sq_nonneg r₁)]
  rw [mul_pow, sq_sqrt hrad_nn, div_pow, one_pow, mul_pow, sq_sqrt (by positivity),
    hsqrt_div]
  field_simp [hr₁]
  ring

/-! ### Lemma 4.2 (`\ref{lemm4-1}`) and Cubic Factorization -/

private lemma one_le_paramX_of_le_abs_phi0 {B r₁ φ₀ : ℝ} (hB : 0 < B)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) :
    1 ≤ √B * φ₀ ^ 2 / (4 * r₁ ^ 2) ∨ r₁ = 0 := by
  by_cases hr₁ : r₁ = 0
  · exact Or.inr hr₁
  · left
    have hr0_pos : 0 < ricciFlatRadius B := ricciFlatRadius_pos hB
    have hmul : 2 * |r₁| ≤ |φ₀| * ricciFlatRadius B := (div_le_iff₀ hr0_pos).mp hφ
    have hsq : (2 * |r₁|) ^ 2 ≤ (|φ₀| * ricciFlatRadius B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs, ricciFlatRadius_sq hB.le] at hsq
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma four_sqrtB_le_param {B r₁ φ₀ : ℝ} (hB : 0 < B) (hr₁ : r₁ ≠ 0)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) :
    4 * √B ≤ B * φ₀ ^ 2 / r₁ ^ 2 := by
  have hx : 1 ≤ √B * φ₀ ^ 2 / (4 * r₁ ^ 2) :=
    (one_le_paramX_of_le_abs_phi0 hB hφ).resolve_right hr₁
  have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * √B)
  have hsq : √B * √B = B := mul_self_sqrt hB.le
  calc
    4 * √B = 4 * √B * 1 := by ring
    _ ≤ 4 * √B * (√B * φ₀ ^ 2 / (4 * r₁ ^ 2)) := hmul
    _ = (√B * √B) * φ₀ ^ 2 / r₁ ^ 2 := by ring
    _ = B * φ₀ ^ 2 / r₁ ^ 2 := by rw [hsq]

private lemma paramT_mem_Ioc {B r₁ φ₀ θ : ℝ} (hB : 0 < B) (hr₁ : r₁ ≠ 0)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) :
    ricciFlatParamT B r₁ φ₀ θ ∈ Ioc (-1) 1 := by
  have hx : 1 ≤ √B * φ₀ ^ 2 / (4 * r₁ ^ 2) :=
    (one_le_paramX_of_le_abs_phi0 hB hφ).resolve_right hr₁
  exact ⟨ricciFlatAuxT_gt_neg_one θ hx, ricciFlatAuxT_le_one θ hx⟩

private lemma sqrt_disc_div_r1_sq {B r₁ φ₀ : ℝ} (hB : 0 ≤ B) (hr₁ : r₁ ≠ 0) :
    √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / r₁ ^ 2 =
      √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) := by
  have heq : B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B =
      (B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (r₁ ^ 2) ^ 2 := by
    field_simp [hr₁]
  rw [heq, sqrt_div (by positivity), sqrt_sq (sq_nonneg r₁)]

private lemma eight_sqrtB_le_sqrt_disc {B r₁ φ₀ : ℝ} (hB : 0 < B) (hr₁ : r₁ ≠ 0)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) :
    8 * √B ≤ √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) := by
  have hle : 4 * √B ≤ B * φ₀ ^ 2 / r₁ ^ 2 := four_sqrtB_le_param hB hr₁ hφ
  have hsq : (4 * √B) ^ 2 ≤ (B * φ₀ ^ 2 / r₁ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, sq_sqrt hB.le, div_pow, mul_pow] at hsq
  have hpow' : B ^ 2 * (φ₀ ^ 2) ^ 2 / (r₁ ^ 2) ^ 2 = B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 := by ring
  rw [hpow'] at hsq
  have hrad1 : 16 * B ≤ B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 := by linarith
  have h64 : √(64 * B) = 8 * √B := by
    rw [show (64 : ℝ) * B = 8 ^ 2 * B by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
  rw [← h64]
  exact sqrt_le_sqrt (by linarith)

/-- Lower bound on the Ricci-flat turning radius: under `2 * |r₁| / B^(1/4) ≤ |φ₀|`,
`B^(1/4) ≤ r̄₀`. -/
theorem ricciFlatTurningRadius_ge {B r₁ φ₀ θ : ℝ} (hB : 0 < B) (hr₁ : r₁ ≠ 0)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) :
    ricciFlatRadius B ≤ ricciFlatTurningRadius B r₁ φ₀ θ := by
  have hle : 4 * √B ≤ B * φ₀ ^ 2 / r₁ ^ 2 := four_sqrtB_le_param hB hr₁ hφ
  have hcos : cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) ≤ -1 / 2 :=
    cos_eta_add_two_pi_div_three_le _
  have hsqrt_ge : 8 * √B ≤ √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) :=
    eight_sqrtB_le_sqrt_disc hB hr₁ hφ
  have hterm : √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) ≤
      -2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) := by
    nlinarith [sqrt_nonneg (B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B)]
  have hrt : ricciFlatRootU2 B r₁ φ₀ θ = (1 / 12) * (B * φ₀ ^ 2 / r₁ ^ 2 -
      2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3)) := by
    rw [ricciFlatRootU2_def, ← sqrt_disc_div_r1_sq (B := B) (φ₀ := φ₀) hB.le hr₁]
    field_simp [hr₁]
  have hsq_ge : ricciFlatRadius B ^ 2 ≤ ricciFlatTurningRadius B r₁ φ₀ θ ^ 2 := by
    rw [ricciFlatTurningRadius_sq hB.le hr₁, ricciFlatRadius_sq hB.le, hrt]
    linarith
  have hnn : 0 ≤ ricciFlatTurningRadius B r₁ φ₀ θ := by
    rw [ricciFlatTurningRadius_def]
    exact mul_nonneg (by positivity) (sqrt_nonneg _)
  nlinarith [ricciFlatRadius_pos hB]

/-- Repaired equality characterization for the Ricci-flat turning radius: for `θ ∈ (0, π)` and
`2 * |r₁| / B^(1/4) ≤ |φ₀|`, `r̄₀ = B^(1/4)` iff `|φ₀| = 2 * |r₁| / B^(1/4)` and `θ = π / 2`. -/
theorem ricciFlatTurningRadius_eq_iff {B r₁ φ₀ θ : ℝ} (hB : 0 < B) (hr₁ : r₁ ≠ 0)
    (hθ : θ ∈ Ioo 0 π) (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) :
    ricciFlatTurningRadius B r₁ φ₀ θ = ricciFlatRadius B ↔
      |φ₀| = 2 * |r₁| / ricciFlatRadius B ∧ θ = π / 2 := by
  have hr0_pos : 0 < ricciFlatRadius B := ricciFlatRadius_pos hB
  constructor
  · intro heq
    have hsq_eq : ricciFlatTurningRadius B r₁ φ₀ θ ^ 2 = ricciFlatRadius B ^ 2 := by
      rw [heq]
    rw [ricciFlatTurningRadius_sq hB.le hr₁, ricciFlatRootU2_def, ricciFlatRadius_sq hB.le]
      at hsq_eq
    have h12 : B * φ₀ ^ 2 / r₁ ^ 2 -
        2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
          cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) = 12 * √B := by
      rw [← sqrt_disc_div_r1_sq (B := B) (φ₀ := φ₀) hB.le hr₁]
      have hmul := congrArg (12 * r₁ ^ 2 * ·) hsq_eq
      field_simp [hr₁] at hmul ⊢
      linarith
    have hle : 4 * √B ≤ B * φ₀ ^ 2 / r₁ ^ 2 := four_sqrtB_le_param hB hr₁ hφ
    have hcos : cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) ≤ -1 / 2 :=
      cos_eta_add_two_pi_div_three_le _
    have hsqrt_ge : 8 * √B ≤ √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) :=
      eight_sqrtB_le_sqrt_disc hB hr₁ hφ
    have hsqrt_pos : 0 < √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) := by positivity
    have hterm : √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) ≤
        -2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
          cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) := by
      nlinarith
    have hterm_eq : -2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) =
        √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) := by
      linarith
    have hcos_eq : cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) = -1 / 2 := by
      have hfac : √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
          (2 * cos (ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3) + 1) = 0 := by
        linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left hsqrt_pos.ne']
    have harg_eq : ricciFlatEta B r₁ φ₀ θ / 3 + 2 * π / 3 = 2 * π / 3 := by
      have h23 : cos (2 * π / 3) = -1 / 2 := by
        rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
        ring
      have h0 : 0 ≤ ricciFlatEta B r₁ φ₀ θ := arccos_nonneg _
      have hpi : ricciFlatEta B r₁ φ₀ θ ≤ π := arccos_le_pi _
      exact strictAntiOn_cos.injOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (hcos_eq.trans h23.symm)
    have heta0 : ricciFlatEta B r₁ φ₀ θ = 0 := by linarith
    have hT_ge : 1 ≤ ricciFlatParamT B r₁ φ₀ θ := arccos_eq_zero.mp heta0
    have hT_mem : ricciFlatParamT B r₁ φ₀ θ ∈ Ioc (-1) 1 := paramT_mem_Ioc hB hr₁ hφ
    have hT_eq : ricciFlatParamT B r₁ φ₀ θ = 1 := le_antisymm hT_mem.2 hT_ge
    have hx : 1 ≤ √B * φ₀ ^ 2 / (4 * r₁ ^ 2) :=
      (one_le_paramX_of_le_abs_phi0 hB hφ).resolve_right hr₁
    rw [ricciFlatParamT_def] at hT_eq
    obtain ⟨hx1, hθ_eq⟩ := (ricciFlatAuxT_eq_one_iff hθ hx).mp hT_eq
    have hphi_sq : φ₀ ^ 2 = (2 * |r₁| / ricciFlatRadius B) ^ 2 := by
      have hx1' : √B * φ₀ ^ 2 = 4 * r₁ ^ 2 := (div_eq_one_iff_eq (by positivity)).mp hx1
      rw [div_pow, mul_pow, sq_abs, ricciFlatRadius_sq hB.le]
      field_simp [hr₁, (sqrt_pos.mpr hB).ne']
      linarith
    have habs : |φ₀| = 2 * |r₁| / ricciFlatRadius B := by
      have hnn1 : 0 ≤ |φ₀| := abs_nonneg φ₀
      have hnn2 : 0 ≤ 2 * |r₁| / ricciFlatRadius B := by positivity
      have hsq' : |φ₀| ^ 2 = (2 * |r₁| / ricciFlatRadius B) ^ 2 := by
        rwa [sq_abs]
      nlinarith
    exact ⟨habs, hθ_eq⟩
  · rintro ⟨habs, rfl⟩
    have hx : √B * φ₀ ^ 2 / (4 * r₁ ^ 2) = 1 := by
      have hsq : |φ₀| ^ 2 = (2 * |r₁| / ricciFlatRadius B) ^ 2 := by rw [habs]
      rw [sq_abs, div_pow, mul_pow, sq_abs, ricciFlatRadius_sq hB.le] at hsq
      have h1 : √B * φ₀ ^ 2 = 4 * r₁ ^ 2 := by
        field_simp [(sqrt_pos.mpr hB).ne'] at hsq
        linarith
      rw [h1, div_self (by positivity)]
    have hT : ricciFlatParamT B r₁ φ₀ (π / 2) = 1 := by
      rw [ricciFlatParamT_def, hx, ricciFlatAuxT_one, sin_pi_div_two]
      norm_num
    have heta : ricciFlatEta B r₁ φ₀ (π / 2) = 0 := by
      rw [ricciFlatEta_def, hT, arccos_one]
    have hcos : cos (ricciFlatEta B r₁ φ₀ (π / 2) / 3 + 2 * π / 3) = -1 / 2 := by
      rw [heta, zero_div, zero_add, show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub,
        cos_pi_div_three]
      ring
    have hpar : B * φ₀ ^ 2 / r₁ ^ 2 = 4 * √B := by
      have hmul : √B * φ₀ ^ 2 = 4 * r₁ ^ 2 := (div_eq_one_iff_eq (by positivity)).mp hx
      have hmul2 := congrArg (√B * ·) hmul
      have hsqB : √B * √B = B := mul_self_sqrt hB.le
      have hBphi : B * φ₀ ^ 2 = 4 * √B * r₁ ^ 2 := by
        calc
          B * φ₀ ^ 2 = √B * (√B * φ₀ ^ 2) := by rw [← mul_assoc, hsqB]
          _ = √B * (4 * r₁ ^ 2) := hmul2
          _ = 4 * √B * r₁ ^ 2 := by ring
      rw [hBphi]
      field_simp [hr₁]
    have hsqrt_val : √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) = 8 * √B := by
      have hsq : B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 = (B * φ₀ ^ 2 / r₁ ^ 2) ^ 2 := by ring
      rw [hsq, hpar, mul_pow, sq_sqrt hB.le]
      rw [show (4 : ℝ) ^ 2 * B + 48 * B = 8 ^ 2 * B by ring, sqrt_mul (by positivity),
        sqrt_sq (by positivity)]
    rw [ricciFlatTurningRadius_def, hpar, hsqrt_val, hcos]
    have h12 : 4 * √B - 2 * (8 * √B) * (-1 / 2) = 12 * √B := by ring
    rw [h12, sqrt_mul (by positivity), show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      sqrt_mul (by positivity), sqrt_sq (by positivity)]
    have h3_ne : √3 ≠ 0 := by positivity
    have hsqrt_r0 : √(√B) = ricciFlatRadius B := by
      rw [ricciFlatRadius_def, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hB.le]
      norm_num
    calc
      1 / (2 * √3) * (2 * √3 * √(√B)) = √(√B) := by
        field_simp [h3_ne]
      _ = ricciFlatRadius B := hsqrt_r0

/-- Factorization of the radial cubic polynomial `P(u)` into its three trigonometric real roots
`u₂, u₃, u₄`. -/
theorem ricciFlatCubic_eq_prod_roots {B r₁ φ₀ θ : ℝ} (hB : 0 < B) (hr₁ : r₁ ≠ 0)
    (hφ : 2 * |r₁| / ricciFlatRadius B ≤ |φ₀|) (u : ℝ) :
    (u - ricciFlatRootU2 B r₁ φ₀ θ) * (u - ricciFlatRootU3 B r₁ φ₀ θ) *
        (u - ricciFlatRootU4 B r₁ φ₀ θ) =
      u ^ 3 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2)) * u ^ 2 - B * u +
        (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ ^ 2 := by
  let η := ricciFlatEta B r₁ φ₀ θ
  let S := √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4)
  let a₀ := B * φ₀ ^ 2 / (12 * r₁ ^ 2)
  let A := S / (6 * r₁ ^ 2)
  let c₁ := cos (η / 3 + 2 * π / 3)
  let c₂ := cos (η / 3 - 2 * π / 3)
  let c₃ := cos (η / 3)
  have hu2 : ricciFlatRootU2 B r₁ φ₀ θ = a₀ - A * c₁ := by
    rw [ricciFlatRootU2_def]; dsimp only [a₀, A, S, η, c₁]; ring
  have hu3 : ricciFlatRootU3 B r₁ φ₀ θ = a₀ - A * c₂ := by
    rw [ricciFlatRootU3_def]; dsimp only [a₀, A, S, η, c₂]; ring
  have hu4 : ricciFlatRootU4 B r₁ φ₀ θ = a₀ - A * c₃ := by
    rw [ricciFlatRootU4_def]; dsimp only [a₀, A, S, η, c₃]; ring
  have hsum : c₁ + c₂ + c₃ = 0 := by
    have h := cos_div_three_add_cos_sub_add_cos_add η
    dsimp only [c₁, c₂, c₃]
    linarith
  have hpair : c₁ * c₂ + c₂ * c₃ + c₃ * c₁ = -3 / 4 := by
    have h := cos_div_three_mul_cos_sub_add η
    dsimp only [c₁, c₂, c₃]
    linarith
  have hprod : c₁ * c₂ * c₃ = cos η / 4 := by
    have h := cos_div_three_mul_cos_sub_mul_cos_add η
    dsimp only [c₁, c₂, c₃]
    linarith
  have hT_mem : ricciFlatParamT B r₁ φ₀ θ ∈ Ioc (-1) 1 := paramT_mem_Ioc hB hr₁ hφ
  have hcos_eta : cos η = ricciFlatParamT B r₁ φ₀ θ := by
    dsimp only [η]
    rw [ricciFlatEta_def]
    exact cos_arccos hT_mem.1.le hT_mem.2
  have hS_sq : S ^ 2 = B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4 := by
    dsimp only [S]
    exact sq_sqrt (by positivity)
  have hS_cube : S ^ 3 * ricciFlatParamT B r₁ φ₀ θ =
      B ^ 2 * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) := by
    rw [ricciFlatParamT_eq hB.le hr₁]
    have hsum_pos : 0 < B * φ₀ ^ 4 + 48 * r₁ ^ 4 := by positivity
    have hS_eq : S = √B * √(B * φ₀ ^ 4 + 48 * r₁ ^ 4) := by
      dsimp only [S]
      rw [show B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4 = B * (B * φ₀ ^ 4 + 48 * r₁ ^ 4) by ring,
        sqrt_mul hB.le]
    have hcube_sqrt : √(B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3 =
        √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) := by
      let x := B * φ₀ ^ 4 + 48 * r₁ ^ 4
      change √x ^ 3 = √(x ^ 3)
      have hx_nn : 0 ≤ x := hsum_pos.le
      rw [show x ^ 3 = x ^ 2 * x by ring, sqrt_mul (sq_nonneg x), sqrt_sq hx_nn]
      calc
        √x ^ 3 = √x ^ 2 * √x := by ring
        _ = x * √x := by rw [sq_sqrt hx_nn]
    have hsqrt_ne : √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) ≠ 0 :=
      (sqrt_pos.mpr (pow_pos hsum_pos 3)).ne'
    have hsqB : √B * √B = B := mul_self_sqrt hB.le
    rw [hS_eq, mul_pow, hcube_sqrt]
    calc
      √B ^ 3 * √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3) *
          (√B * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) /
            √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3))
        = (√B * √B) * (√B * √B) * φ₀ ^ 2 *
            (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) := by
          field_simp [hsqrt_ne]
      _ = B ^ 2 * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) := by
          rw [hsqB]; ring
  have hs1 : (a₀ - A * c₁) + (a₀ - A * c₂) + (a₀ - A * c₃) = B * φ₀ ^ 2 / (4 * r₁ ^ 2) := by
    calc
      (a₀ - A * c₁) + (a₀ - A * c₂) + (a₀ - A * c₃) = 3 * a₀ - A * (c₁ + c₂ + c₃) := by ring
      _ = 3 * a₀ := by rw [hsum, mul_zero, sub_zero]
      _ = B * φ₀ ^ 2 / (4 * r₁ ^ 2) := by dsimp only [a₀]; field_simp [hr₁]; ring
  have hA2 : A ^ 2 = (B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (36 * r₁ ^ 4) := by
    dsimp only [A]
    rw [div_pow, hS_sq]
    ring
  have hA3 : A ^ 3 = S ^ 3 / (216 * r₁ ^ 6) := by
    dsimp only [A]
    rw [div_pow]
    ring
  have hs2 : (a₀ - A * c₁) * (a₀ - A * c₂) + (a₀ - A * c₂) * (a₀ - A * c₃) +
      (a₀ - A * c₃) * (a₀ - A * c₁) = -B := by
    calc
      (a₀ - A * c₁) * (a₀ - A * c₂) + (a₀ - A * c₂) * (a₀ - A * c₃) +
          (a₀ - A * c₃) * (a₀ - A * c₁)
        = 3 * a₀ ^ 2 - 2 * a₀ * A * (c₁ + c₂ + c₃) +
            A ^ 2 * (c₁ * c₂ + c₂ * c₃ + c₃ * c₁) := by ring
      _ = 3 * a₀ ^ 2 - (3 / 4) * A ^ 2 := by rw [hsum, hpair]; ring
      _ = -B := by
        rw [hA2]
        dsimp only [a₀]
        field_simp [hr₁]
        ring
  have hs3 : (a₀ - A * c₁) * (a₀ - A * c₂) * (a₀ - A * c₃) =
      -(B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ ^ 2 := by
    calc
      (a₀ - A * c₁) * (a₀ - A * c₂) * (a₀ - A * c₃)
        = a₀ ^ 3 - a₀ ^ 2 * A * (c₁ + c₂ + c₃) +
            a₀ * A ^ 2 * (c₁ * c₂ + c₂ * c₃ + c₃ * c₁) - A ^ 3 * (c₁ * c₂ * c₃) := by ring
      _ = a₀ ^ 3 - (3 / 4) * a₀ * A ^ 2 - A ^ 3 * (ricciFlatParamT B r₁ φ₀ θ / 4) := by
          rw [hsum, hpair, hprod, hcos_eta]
          ring
      _ = -(B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ ^ 2 := by
          rw [hA2, hA3]
          dsimp only [a₀]
          have heq : (B * φ₀ ^ 2 / (12 * r₁ ^ 2)) ^ 3 -
              3 / 4 * (B * φ₀ ^ 2 / (12 * r₁ ^ 2)) *
                ((B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) / (36 * r₁ ^ 4)) -
              S ^ 3 / (216 * r₁ ^ 6) * (ricciFlatParamT B r₁ φ₀ θ / 4) =
              (B ^ 2 * φ₀ ^ 2 * (-B * φ₀ ^ 4 - 72 * r₁ ^ 4) -
                S ^ 3 * ricciFlatParamT B r₁ φ₀ θ) / (864 * r₁ ^ 6) := by
            field_simp [hr₁]
            ring
          rw [heq, hS_cube]
          field_simp [hr₁]
          ring
  rw [hu2, hu3, hu4]
  calc
    (u - (a₀ - A * c₁)) * (u - (a₀ - A * c₂)) * (u - (a₀ - A * c₃))
      = u ^ 3 - ((a₀ - A * c₁) + (a₀ - A * c₂) + (a₀ - A * c₃)) * u ^ 2 +
          ((a₀ - A * c₁) * (a₀ - A * c₂) + (a₀ - A * c₂) * (a₀ - A * c₃) +
            (a₀ - A * c₃) * (a₀ - A * c₁)) * u -
          (a₀ - A * c₁) * (a₀ - A * c₂) * (a₀ - A * c₃) := by ring
    _ = u ^ 3 - (B * φ₀ ^ 2 / (4 * r₁ ^ 2)) * u ^ 2 - B * u +
          (B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2)) * sin θ ^ 2 := by
        rw [hs1, hs2, hs3]
        ring

end Papers.arxiv_2305_18621
