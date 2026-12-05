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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_18621.Christoffel

import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Counterexample Witnesses for Source Discrepancies in `arXiv:2305.18621v1`

This module formalizes concrete counterexample witnesses on canonical Riemannian manifold and
special-function carriers (`scalarFlatSpace`, `ricciFlatSpace`, `IsGeodesicCurveOn`, `Real`,
`TauCeti.Real.legendreF`, `TauCeti.Real.legendrePi`, `Real.ellipticCubicPrimQuad`, and
`Real.ellipticCubicPrimSqBilinear`) for every mathematical discrepancy and omitted hypothesis
documented in `README.md#formalization-notes` for `arXiv:2305.18621v1`.

## Main declarations

* `Papers.arxiv_2305_18621.erratum_sec3_5_linear_psi_not_geodesic`: Section 3.5 (`\ref{Eq44}` /
  Theorem 3.5 `\ref{thm4}`) — a curve with constant `r = 2 > r₀ = 1`, constant `θ = π / 2`,
  constant `φ = 0`, and nonconstant linear `ψ(t) = t` on `scalarFlatSpace 2 1` fails
  `IsGeodesicCurveOn` on `(-1, 1)`.
* `Papers.arxiv_2305_18621.erratum_thm4_1_printed_modulus_gt_one`: Section 4 Theorem 4.1
  (`\ref{thm6}`, line 650) — for every `η ∈ (0, π)`, the printed elliptic parameter
  `sin (η / 3 + π / 3) / sin (π / 3 - η / 3)` strictly exceeds `1`, while its reciprocal lies in
  `(0, 1)`.
* `Papers.arxiv_2305_18621.erratumThm41PrintedPsi` and
  `Papers.arxiv_2305_18621.erratum_thm4_1_psi_prefactor_discrepancy`: Section 4 Theorem 4.1
  (`\ref{thm6}`, lines 642 and 644) — the printed `√2` prefactor in the `Π(h₁)` and `Π(h₂)` terms
  of `ψ(r)` differs from `1 / (2 √2 r₁²)`, and the derivative of the printed formula at `u = u₂ + 1`
  disagrees with the ODE `\ref{106}`.
* `Papers.arxiv_2305_18621.erratum_thm4_1_equatorial_r_minus_eq_sqrt_B`: Section 4 Theorem 4.1
  (`\ref{thm6}`, lines 639–642) — at `B = 1`, `r₁ = 1`, `φ₀ = 3`, `θ = π / 2`, the root `r_-`
  equals `√B = 1` while `r̄₀ > B^(1/4)`, causing `r_- - √B = 0` and `r_-² - B = 0` in the printed
  denominators of `ψ(r)`.
* `Papers.arxiv_2305_18621.erratum_lem4_1_biconditional_false`: Section 4 Lemma 4.1 (`\ref{T0-2}`,
  line 569) — at `x = 1` and `θ = π / 3 ∈ (0, π)`, `x = 1` holds while `θ ≠ π / 2` and
  `T(1) = 37 / 64 ≠ 1`.
* `Papers.arxiv_2305_18621.erratum_missing_abs_negative_velocity`: Theorems 3.2, 3.4, and 4.2 —
  without absolute values on `r₁ > r₀ θ₀ / 2`, `(r₀, r₁, θ₀) = (1, 1, -4)` satisfies the printed
  inequality while `r₁² - r₀² θ₀² / 4 = -3 < 0` and `k² = 5 / 2 > 1`.
* `Papers.arxiv_2305_18621.erratum_conserved_momentum_sign`: Sections 3.2 (line 328), 3.3
  (line 405), and 4 (line 661) — with `ε = -1`, `ε r₀² θ₀ / r²` tends to `-θ₀ ≠ θ₀` as `r → r₀⁺`.
* `Papers.arxiv_2305_18621.erratum_thm3_4_and_4_2_radical_typos`: Theorem 3.4 (line 486) and
  Theorem 4.2 (line 740) — copy-paste replacement of `φ₀` by `θ₀` in `√(4 r₁² r² - r₀⁴ θ₀²)` changes
  the radicand from `15` to `16` at `(n, B, r₁, φ₀, θ₀, r) = (2, 1, 1, 1, 0, 2)`.
* `Papers.arxiv_2305_18621.erratum_prop5_3_omitted_pole_hypotheses` and
  `Papers.arxiv_2305_18621.erratum_prop5_4_omitted_pole_hypotheses`: Appendix Propositions 5.3 and
  5.4 — explicit parameter tuples satisfying all printed inequalities where omitted pole exclusions
  (`b ≠ ±d`, `d ≠ 0`, `a + d ≠ 0`, `a₄ ≠ a₅`, `a₂ ≠ a₄`) fail and both denominators and
  antiderivative relations break down.
* `Papers.arxiv_2305_18621.erratum_thm3_1_3_3_1_4_1_negative_r1`: Theorems 3.1, 3.3.1, 3.3.2,
  and 4.1 — sign mismatches from `ε = -1` without `|dr/dt|` / `0 < r₁` (Theorems 3.1 and 3.3.2) and
  from `r₁ < 0` under `r₁ ≠ 0` (Theorems 3.3.1 and 4.1).
* `Papers.arxiv_2305_18621.erratum_prop5_3_d_lt_neg_a`: Appendix Proposition 5.3 — for
  `(a, b, c, d, x) = (2, 1, 0, -3, 10)`, `d < -a` places a non-integrable pole at `-d = 3 ∈ (a, x)`
  and yields `h₂ = 2 > 1`.

## Source correspondence

* Counterexample witnesses for `arXiv:2305.18621v1` (`main.tex`): Section 3.5 (`\ref{Eq44}`,
  `\ref{thm4}`), Theorems 3.1 (`\ref{thm3-1}`), 3.2 (`\ref{thm3-2}`), 3.3.1 (`\ref{thm3-3-1}`),
  3.3.2 (`\ref{thm3-3-2}`), 3.4 (`\ref{thm3-4}`), Section 4 Lemma 4.1 (`\ref{T0-2}`), Theorem 4.1
  (`\ref{thm6}`), Theorem 4.2, and Appendix Propositions 5.3–5.4.

## Formalization Notes

* Every counterexample corresponds one-to-one with the 10 errata entries logged in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Manifold Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-! ### 1. Section 3.5 (`\ref{Eq44}` and Theorem 3.5 `\ref{thm4}`): Non-Geodesic Linear `ψ(t)` -/

private theorem mem_domain_sec3_5 (t : ℝ) :
    mkCoord 2 (π / 2) 0 t ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
  rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
  refine ⟨by norm_num, div_pos pi_pos two_pos, by linarith [pi_pos], ?_⟩
  rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
  norm_num

/-- Concrete basepoint `(r, θ, φ, ψ) = (2, π / 2, 0, 0)` in `scalarFlatSpace 2 1`. -/
def erratumSec35Basepoint : scalarFlatSpace 2 1 :=
  mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 1) (mkCoord 2 (π / 2) 0 0)
    (mem_domain_sec3_5 0)

/-- Counterexample showing that on `scalarFlatSpace 2 1` (`r₀ = 1`), the lifted curve
`γ(t) = (2, π / 2, 0, t)` has constant `r = 2 > r₀`, constant `θ = π / 2 ∈ (0, π)`, constant
`φ = 0`, and nonconstant linear `ψ(t) = t` (`ψ₀ = 1 ≠ 0`), yet is not a geodesic on `(-1, 1)`
because the radial geodesic equation retains the nonzero term `-(f (r² f)' / 8) (ψ')²`. -/
theorem erratum_sec3_5_linear_psi_not_geodesic :
    scalarFlatRadius 2 1 < 2 ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1,
        coordCurveOf
            (mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 1) erratumSec35Basepoint
              (fun _ ↦ 2) (fun _ ↦ π / 2) (fun _ ↦ 0) (fun t ↦ t)) t =
          mkCoord 2 (π / 2) 0 t) ∧
      ¬ TauCeti.Manifold.IsGeodesicCurveOn coordModel
        (mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 1) erratumSec35Basepoint
          (fun _ ↦ 2) (fun _ ↦ π / 2) (fun _ ↦ 0) (fun t ↦ t))
        (Ioo (-1 : ℝ) 1) := by
  have hr0 : scalarFlatRadius 2 1 = 1 := by
    rw [scalarFlatRadius_two, ricciFlatRadius_def]
    norm_num
  refine ⟨by linarith, fun t _ ↦ coordCurveOf_mkEguchiHansonCurve _ _ (mem_domain_sec3_5 t), ?_⟩
  intro hgeo
  rw [mkEguchiHansonCurve_isGeodesicCurveOn_iff (contDiffOn_scalarFlatPotential 2 1)
    erratumSec35Basepoint isOpen_Ioo (fun t _ ↦ mem_domain_sec3_5 t)] at hgeo
  have heq := hgeo.2.2.2.2.eq_r 0 ⟨by norm_num, by norm_num⟩
  dsimp only at heq
  have hdr : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 := by ext; exact deriv_const _ 2
  have hddr : deriv (deriv (fun _ : ℝ ↦ (2 : ℝ))) 0 = 0 := by
    rw [hdr]; exact deriv_const 0 (0 : ℝ)
  have hdθ : deriv (fun _ : ℝ ↦ π / 2) 0 = 0 := deriv_const 0 (π / 2)
  have hdφ : deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := deriv_const 0 0
  have hdψ : deriv (fun t : ℝ ↦ t) 0 = 1 := deriv_id 0
  have hf2 : scalarFlatPotential 2 1 2 = 15 / 16 := by
    rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
    norm_num
  have hdf2 : deriv (scalarFlatPotential 2 1) 2 = 1 / 8 := by
    rw [deriv_scalarFlatPotential 2 1 (by norm_num), scalarFlatCoeffA_two]
    norm_num
  rw [hddr, hdr, hdθ, hdφ, hdψ, hf2, hdf2] at heq
  norm_num at heq

/-! ### 2. Section 4 Theorem 4.1 (`\ref{thm6}`, Line 650): Inverted Elliptic Modulus `k² > 1` -/

/-- Counterexample showing that for every `η ∈ (0, π)`, the ratio
`sin (η / 3 + π / 3) / sin (π / 3 - η / 3)` strictly exceeds `1`, whereas its reciprocal
`sin (π / 3 - η / 3) / sin (η / 3 + π / 3)` lies in `(0, 1)`. -/
theorem erratum_thm4_1_printed_modulus_gt_one {η : ℝ} (hη : η ∈ Ioo 0 π) :
    1 < sin (η / 3 + π / 3) / sin (π / 3 - η / 3) ∧
      sin (π / 3 - η / 3) / sin (η / 3 + π / 3) ∈ Ioo 0 1 := by
  rcases hη with ⟨h0, hpi⟩
  have hlt := sin_pi_div_three_sub_div_sin_add_lt_one h0 hpi
  have hpos := sin_pi_div_three_sub_div_sin_add_pos h0 hpi
  have hsin_sub : 0 < sin (π / 3 - η / 3) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_add : 0 < sin (η / 3 + π / 3) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_lt_one hsin_add] at hlt
  exact ⟨(one_lt_div hsin_sub).mpr hlt, hpos, (div_lt_one hsin_add).mpr hlt⟩

/-! ### 3. Section 4 Theorem 4.1 (`\ref{thm6}`, Lines 642 & 644): `Π`-Term Prefactor Discrepancy -/

private def erratumThm41T : ℝ :=
  √1 * 3 ^ 2 * (216 * 1 ^ 4 * sin (π / 3) ^ 2 - 1 * 3 ^ 4 - 72 * 1 ^ 4) /
    √((1 * 3 ^ 4 + 48 * 1 ^ 4) ^ 3)

private def erratumThm41Eta : ℝ := arccos erratumThm41T

private def erratumThm41S : ℝ := √((1 : ℝ) ^ 2 * 3 ^ 4 + 48 * 1 * 1 ^ 4)

private def erratumThm41RBar0 : ℝ :=
  (1 / (2 * √3)) *
    √(1 * 3 ^ 2 / 1 ^ 2 -
      2 * √((1 : ℝ) ^ 2 * 3 ^ 4 / 1 ^ 4 + 48 * 1) * cos (erratumThm41Eta / 3 + 2 * π / 3))

private def erratumThm41RMinus : ℝ :=
  (1 / (12 * (1 : ℝ) ^ 2)) *
    (1 * 3 ^ 2 - 2 * erratumThm41S * cos (erratumThm41Eta / 3 - 2 * π / 3))

private def erratumThm41U4 : ℝ :=
  (1 / (12 * (1 : ℝ) ^ 2)) * (1 * 3 ^ 2 - 2 * erratumThm41S * cos (erratumThm41Eta / 3))

private def erratumThm41Q : ℝ :=
  (16 * (1 : ℝ) * 1 ^ 4 + 1 ^ 2 * 3 ^ 4 / 3) ^ ((1 : ℝ) / 4)

/-- Candidate `ψ`-expression with `√2` prefactors on the `legendrePi` terms as a function of
`u = r²`, specialized to `B = 1`, `r₁ = 1`, `φ₀ = 3`, `θ = π / 3`, `ε = 1`, `ψ₁ = 0` and evaluated
with the valid modulus `k = ellipticModulus u₂ u₃ u₄ ∈ (0, 1)` so that `legendreF` and
`legendrePi` are smooth on `(u₂, ∞)`. -/
def erratumThm41PrintedPsi (u : ℝ) : ℝ :=
  let B : ℝ := 1
  let r₁ : ℝ := 1
  let φ₀ : ℝ := 3
  let θ : ℝ := π / 3
  let η := erratumThm41Eta
  let S := erratumThm41S
  let rBar0 := erratumThm41RBar0
  let rMinus := erratumThm41RMinus
  let u₄ := erratumThm41U4
  let k := ellipticModulus (rBar0 ^ 2) rMinus u₄
  let α := arcsin √((12 * r₁ ^ 2 * u - B * φ₀ ^ 2 + 2 * S * cos (η / 3 + 2 * π / 3)) /
    (12 * r₁ ^ 2 * u - B * φ₀ ^ 2 + 2 * S * cos (η / 3 - 2 * π / 3)))
  let h₁ := (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3) - 12 * √B * r₁ ^ 2) /
    (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3) - 12 * √B * r₁ ^ 2)
  let h₂ := (B * φ₀ ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3) + 12 * √B * r₁ ^ 2) /
    (B * φ₀ ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3) + 12 * √B * r₁ ^ 2)
  let Q := erratumThm41Q
  √2 * B ^ ((3 : ℝ) / 2) * φ₀ * cos θ * TauCeti.Real.legendreF α k /
      ((rMinus ^ 2 - B) * Q * √(sin (η / 3 + π / 3))) -
    √2 * B * φ₀ * Q * cos θ * sin (η / 3) * TauCeti.Real.legendrePi α k h₁ /
      ((rMinus - √B) * (rBar0 ^ 2 - √B) * √(sin (η / 3 + π / 3))) +
    √2 * B * φ₀ * Q * cos θ * sin (η / 3) * TauCeti.Real.legendrePi α k h₂ /
      ((rMinus + √B) * (rBar0 ^ 2 + √B) * √(sin (η / 3 + π / 3)))

private def erratumThm41C1 : ℝ := cos (erratumThm41Eta / 3 + 2 * π / 3)

private def erratumThm41C2 : ℝ := cos (erratumThm41Eta / 3 - 2 * π / 3)

private def erratumThm41C3 : ℝ := cos (erratumThm41Eta / 3)

private def erratumThm41U2 : ℝ := (9 - 2 * √129 * erratumThm41C1) / 12

private def erratumThm41U3 : ℝ := (9 - 2 * √129 * erratumThm41C2) / 12

private def erratumThm41U4' : ℝ := (9 - 2 * √129 * erratumThm41C3) / 12

private def erratumThm41K : ℝ :=
  ellipticModulus erratumThm41U2 erratumThm41U3 erratumThm41U4'

private def erratumThm41Q0 : ℝ := √(√43)

private lemma sqrt_129_pow_three : (√(129 : ℝ)) ^ 3 = √((129 : ℝ) ^ 3) := by
  rw [pow_succ, sq_sqrt (by norm_num), show (129 : ℝ) ^ 3 = 129 ^ 2 * 129 by norm_num,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

private lemma thm41_cubic_factorization {T : ℝ} (hT1 : -1 ≤ T) (hT2 : T ≤ 1)
    (hT_eq : T = 81 / √((129 : ℝ) ^ 3)) (z : ℝ) :
    let η := arccos T
    let u₂ := (9 - 2 * √129 * cos (η / 3 + 2 * π / 3)) / 12
    let u₃ := (9 - 2 * √129 * cos (η / 3 - 2 * π / 3)) / 12
    let u₄ := (9 - 2 * √129 * cos (η / 3)) / 12
    (z - u₂) * (z - u₃) * (z - u₄) = z ^ 3 - 9 / 4 * z ^ 2 - z + 27 / 16 := by
  intro η u₂ u₃ u₄
  have hsum := cos_div_three_add_cos_sub_add_cos_add η
  have hquad := cos_div_three_mul_cos_sub_add η
  have hprod := cos_div_three_mul_cos_sub_mul_cos_add η
  rw [cos_arccos hT1 hT2] at hprod
  have hsq : (√(129 : ℝ)) ^ 2 = 129 := sq_sqrt (by norm_num)
  have hcube : (√(129 : ℝ)) ^ 3 * T = 81 := by
    rw [sqrt_129_pow_three, hT_eq]
    have hpos : (0 : ℝ) < √((129 : ℝ) ^ 3) := by positivity
    field_simp [hpos.ne']
  calc
    (z - u₂) * (z - u₃) * (z - u₄)
      = (z - 3 / 4) ^ 3 +
          (√129 / 6) * (cos (η / 3) + cos (η / 3 - 2 * π / 3) + cos (η / 3 + 2 * π / 3)) *
            (z - 3 / 4) ^ 2 +
          ((√129) ^ 2 / 36) *
            (cos (η / 3) * cos (η / 3 - 2 * π / 3) +
              cos (η / 3 - 2 * π / 3) * cos (η / 3 + 2 * π / 3) +
              cos (η / 3 + 2 * π / 3) * cos (η / 3)) * (z - 3 / 4) +
          ((√129) ^ 3 / 216) *
            (cos (η / 3) * cos (η / 3 - 2 * π / 3) * cos (η / 3 + 2 * π / 3)) := by
        dsimp only [u₂, u₃, u₄]; ring
    _ = (z - 3 / 4) ^ 3 + (√129 / 6) * 0 * (z - 3 / 4) ^ 2 +
          (129 / 36) * (-3 / 4) * (z - 3 / 4) + ((√129) ^ 3 * T) / 864 := by
        rw [hsum, hsq, hquad, hprod]; ring
    _ = z ^ 3 - 9 / 4 * z ^ 2 - z + 27 / 16 := by
        rw [hcube]; ring

private lemma sqrt_mul_sq_div_two {q s : ℝ} (hq : 0 ≤ q) :
    √((q ^ 2 / 2) * s) = (q / √2) * √s := by
  have hq2 : q ^ 2 / 2 = (q / √2) ^ 2 := by rw [div_pow, sq_sqrt (by norm_num)]
  have hq_nn : 0 ≤ q / √2 := div_nonneg hq (sqrt_nonneg _)
  rw [hq2, sqrt_mul (sq_nonneg _), sqrt_sq hq_nn]

private lemma thm41_psi_lincomb_algebra {u₂ u₃ Q sinAdd sinEta F P₁ P₂ : ℝ}
    (hQ : Q ≠ 0) (hs : sinAdd ≠ 0) (hu3m : u₃ - 1 ≠ 0) (hu3p : u₃ + 1 ≠ 0)
    (hu2m : u₂ - 1 ≠ 0) (hu2p : u₂ + 1 ≠ 0) :
    √2 * 1 * 3 * (1 / 2) * F / ((u₃ ^ 2 - 1) * Q * sinAdd) -
        √2 * 1 * 3 * Q * (1 / 2) * sinEta * P₁ / ((u₃ - 1) * (u₂ - 1) * sinAdd) +
        √2 * 1 * 3 * Q * (1 / 2) * sinEta * P₂ / ((u₃ + 1) * (u₂ + 1) * sinAdd) =
      3 * (2 * F / ((u₃ ^ 2 - 1 ^ 2) * ((Q / √2) * sinAdd)) -
          ((Q ^ 2 / 2) * sinEta) * P₁ / (1 * (u₃ - 1) * (u₂ - 1) * ((Q / √2) * sinAdd)) +
          ((Q ^ 2 / 2) * sinEta) * P₂ / (1 * (u₃ + 1) * (u₂ + 1) * ((Q / √2) * sinAdd))) -
        (9 / (4 * (u₃ ^ 2 - 1))) * ((2 / ((Q / √2) * sinAdd)) * F) := by
  have hu3sq : u₃ ^ 2 - 1 ≠ 0 := by
    have : u₃ ^ 2 - 1 = (u₃ - 1) * (u₃ + 1) := by ring
    rw [this]
    exact mul_ne_zero hu3m hu3p
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  norm_num only [one_pow, one_mul]
  field_simp [hQ, hs, hu3m, hu3p, hu2m, hu2p, hu3sq, hs2]
  ring

private lemma erratumThm41T_eq : erratumThm41T = 81 / √((129 : ℝ) ^ 3) := by
  unfold erratumThm41T
  rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num), sqrt_one]
  norm_num

private lemma erratumThm41S_eq : erratumThm41S = √129 := by
  unfold erratumThm41S
  norm_num

private lemma erratumThm41Q_eq : erratumThm41Q = erratumThm41Q0 := by
  unfold erratumThm41Q erratumThm41Q0
  rw [show (16 * (1 : ℝ) * 1 ^ 4 + 1 ^ 2 * 3 ^ 4 / 3) = 43 by norm_num,
    sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (by norm_num)]
  norm_num

private lemma erratumThm41_eta_bounds :
    0 < erratumThm41Eta ∧ erratumThm41Eta < π ∧ -1 ≤ erratumThm41T ∧ erratumThm41T ≤ 1 := by
  have hT_eq : erratumThm41T = 81 / √((129 : ℝ) ^ 3) := erratumThm41T_eq
  have hT_pos : 0 < erratumThm41T := by rw [hT_eq]; positivity
  have hT_lt : erratumThm41T < 1 := by
    rw [hT_eq, div_lt_one (by positivity), show (81 : ℝ) = √(81 ^ 2) by
      rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨arccos_pos.mpr hT_lt, arccos_lt_pi.mpr (by linarith), by linarith, hT_lt.le⟩

private lemma erratumThm41_cubic_eq (z : ℝ) :
    (z - erratumThm41U2) * (z - erratumThm41U3) * (z - erratumThm41U4') =
      z ^ 3 - 9 / 4 * z ^ 2 - z + 27 / 16 := by
  rcases erratumThm41_eta_bounds with ⟨_, _, hT1, hT2⟩
  simpa [erratumThm41Eta, erratumThm41C1, erratumThm41C2, erratumThm41C3,
    erratumThm41U2, erratumThm41U3, erratumThm41U4'] using
    thm41_cubic_factorization hT1 hT2 erratumThm41T_eq z

private lemma erratumThm41_roots_order :
    erratumThm41U4' < 0 ∧ 0 < erratumThm41U3 ∧ erratumThm41U3 < 1 ∧ 1 < erratumThm41U2 := by
  rcases erratumThm41_eta_bounds with ⟨hη0, hηπ, _, _⟩
  have hs129 : (0 : ℝ) < √129 := by positivity
  have hc12 : erratumThm41C1 < erratumThm41C2 := cos_add_two_pi_div_three_lt_cos_sub hη0 hηπ
  have hc23 : erratumThm41C2 < erratumThm41C3 := cos_sub_two_pi_div_three_lt_cos hη0 hηπ
  have hu43 : erratumThm41U4' < erratumThm41U3 := by
    unfold erratumThm41U4' erratumThm41U3; nlinarith
  have hu32 : erratumThm41U3 < erratumThm41U2 := by
    unfold erratumThm41U3 erratumThm41U2; nlinarith
  have hf1 : (1 - erratumThm41U2) * (1 - erratumThm41U3) * (1 - erratumThm41U4') = -9 / 16 :=
    (erratumThm41_cubic_eq 1).trans (by norm_num)
  have hf0 : (0 - erratumThm41U2) * (0 - erratumThm41U3) * (0 - erratumThm41U4') = 27 / 16 :=
    (erratumThm41_cubic_eq 0).trans (by norm_num)
  have hu2_gt1 : 1 < erratumThm41U2 := by
    by_contra! hle
    have h1 : 0 ≤ 1 - erratumThm41U2 := by linarith
    have h2 : 0 < (1 - erratumThm41U3) * (1 - erratumThm41U4') :=
      mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg h1 h2.le]
  have hu34 : erratumThm41U4' < 0 ∧ 0 < erratumThm41U3 := by
    have hprod : erratumThm41U3 * erratumThm41U4' < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod with ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨by assumption, by assumption⟩
    · exfalso; linarith
  have hu3_lt1 : erratumThm41U3 < 1 := by
    have h14 : 0 < 1 - erratumThm41U4' := by linarith [hu34.1]
    have h12 : 1 - erratumThm41U2 < 0 := by linarith
    have hprod : 0 < (1 - erratumThm41U3) * (1 - erratumThm41U4') := by nlinarith
    nlinarith
  exact ⟨hu34.1, hu34.2, hu3_lt1, hu2_gt1⟩

private lemma erratumThm41RBar0_sq : erratumThm41RBar0 ^ 2 = erratumThm41U2 := by
  have hu2_pos : 0 < erratumThm41U2 := by linarith [erratumThm41_roots_order.2.2.2]
  have hrad : (1 : ℝ) * 3 ^ 2 / 1 ^ 2 -
      2 * √((1 : ℝ) ^ 2 * 3 ^ 4 / 1 ^ 4 + 48 * 1) * erratumThm41C1 = 12 * erratumThm41U2 := by
    unfold erratumThm41U2
    norm_num
    ring
  rw [erratumThm41RBar0, mul_pow, div_pow, mul_pow, sq_sqrt (by norm_num)]
  change (1 ^ 2 / (2 ^ 2 * 3)) *
      (√((1 : ℝ) * 3 ^ 2 / 1 ^ 2 -
        2 * √((1 : ℝ) ^ 2 * 3 ^ 4 / 1 ^ 4 + 48 * 1) * erratumThm41C1)) ^ 2 = erratumThm41U2
  rw [hrad, sq_sqrt (by linarith)]
  ring

private lemma erratumThm41RMinus_eq : erratumThm41RMinus = erratumThm41U3 := by
  unfold erratumThm41RMinus erratumThm41U3
  rw [erratumThm41S_eq]
  change (1 / (12 * (1 : ℝ) ^ 2)) * (1 * 3 ^ 2 - 2 * √129 * erratumThm41C2) =
    (9 - 2 * √129 * erratumThm41C2) / 12
  ring

private lemma erratumThm41U4_eq : erratumThm41U4 = erratumThm41U4' := by
  unfold erratumThm41U4 erratumThm41U4'
  rw [erratumThm41S_eq]
  change (1 / (12 * (1 : ℝ) ^ 2)) * (1 * 3 ^ 2 - 2 * √129 * erratumThm41C3) =
    (9 - 2 * √129 * erratumThm41C3) / 12
  ring

private lemma erratumThm41PrintedPsi_eq (z : ℝ) :
    erratumThm41PrintedPsi z =
      3 * ellipticCubicPrimQuad erratumThm41U2 erratumThm41U3 erratumThm41U4' 1 erratumThm41K z -
        (9 / (4 * (erratumThm41U3 ^ 2 - 1))) *
          ellipticCubicPrim1 erratumThm41U2 erratumThm41U3 erratumThm41U4' erratumThm41K z := by
  rcases erratumThm41_eta_bounds with ⟨hη0, hηπ, _, _⟩
  rcases erratumThm41_roots_order with ⟨_, hu3_pos, hu3_lt1, hu2_gt1⟩
  have hQ_pos : 0 < erratumThm41Q0 := by unfold erratumThm41Q0; positivity
  have hQ_sq : erratumThm41Q0 ^ 2 = √43 := sq_sqrt (sqrt_nonneg 43)
  have h129_split : √(129 : ℝ) = √3 * √43 := by
    rw [show (129 : ℝ) = 3 * 43 by norm_num, sqrt_mul (by norm_num)]
  have hsin_add_pos : 0 < sin (erratumThm41Eta / 3 + π / 3) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu24_eq : erratumThm41U2 - erratumThm41U4' =
      (erratumThm41Q0 ^ 2 / 2) * sin (erratumThm41Eta / 3 + π / 3) := by
    have hd := cos_div_three_sub_cos_add_two_pi_div_three erratumThm41Eta
    have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    have hdiff : erratumThm41U2 - erratumThm41U4' =
        (√129 / 6) * (erratumThm41C3 - erratumThm41C1) := by
      unfold erratumThm41U2 erratumThm41U4'; ring
    rw [hdiff, h129_split]
    change (√3 * √43 / 6) * (cos (erratumThm41Eta / 3) - cos (erratumThm41Eta / 3 + 2 * π / 3)) = _
    rw [hd]
    calc
      (√3 * √43 / 6) * (√3 * sin (erratumThm41Eta / 3 + π / 3))
        = ((√3) ^ 2 * √43 / 6) * sin (erratumThm41Eta / 3 + π / 3) := by ring
      _ = (erratumThm41Q0 ^ 2 / 2) * sin (erratumThm41Eta / 3 + π / 3) := by
        rw [h3, hQ_sq]; ring
  have hsqrt_u24 : √(erratumThm41U2 - erratumThm41U4') =
      (erratumThm41Q0 / √2) * √(sin (erratumThm41Eta / 3 + π / 3)) := by
    rw [hu24_eq]
    exact sqrt_mul_sq_div_two hQ_pos.le
  have hu23_eq : erratumThm41U2 - erratumThm41U3 =
      (erratumThm41Q0 ^ 2 / 2) * sin (erratumThm41Eta / 3) := by
    have hd := cos_sub_two_pi_div_three_sub_cos_add_two_pi_div_three erratumThm41Eta
    have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
    have hdiff : erratumThm41U2 - erratumThm41U3 =
        (√129 / 6) * (erratumThm41C2 - erratumThm41C1) := by
      unfold erratumThm41U2 erratumThm41U3; ring
    rw [hdiff, h129_split]
    change (√3 * √43 / 6) *
      (cos (erratumThm41Eta / 3 - 2 * π / 3) - cos (erratumThm41Eta / 3 + 2 * π / 3)) = _
    rw [hd]
    calc
      (√3 * √43 / 6) * (√3 * sin (erratumThm41Eta / 3))
        = ((√3) ^ 2 * √43 / 6) * sin (erratumThm41Eta / 3) := by ring
      _ = (erratumThm41Q0 ^ 2 / 2) * sin (erratumThm41Eta / 3) := by
        rw [h3, hQ_sq]; ring
  have hamp : arcsin √((12 * (1 : ℝ) ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C1) /
      (12 * (1 : ℝ) ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C2)) =
      ellipticAmplitude z erratumThm41U2 erratumThm41U3 := by
    rw [ellipticAmplitude_def]
    congr 2
    have hnum : 12 * (1 : ℝ) ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C1 =
        12 * (z - erratumThm41U2) := by
      unfold erratumThm41U2; ring
    have hden : 12 * (1 : ℝ) ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C2 =
        12 * (z - erratumThm41U3) := by
      unfold erratumThm41U3; ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  have hh1 : ((1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C2 - 12 * 1 * 1 ^ 2) /
      ((1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C1 - 12 * 1 * 1 ^ 2) =
      (erratumThm41U3 - 1) / (erratumThm41U2 - 1) := by
    have hnum : (1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C2 - 12 * 1 * 1 ^ 2 =
        12 * (erratumThm41U3 - 1) := by
      unfold erratumThm41U3; ring
    have hden : (1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C1 - 12 * 1 * 1 ^ 2 =
        12 * (erratumThm41U2 - 1) := by
      unfold erratumThm41U2; ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  have hh2 : ((1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C2 + 12 * 1 * 1 ^ 2) /
      ((1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C1 + 12 * 1 * 1 ^ 2) =
      (erratumThm41U3 + 1) / (erratumThm41U2 + 1) := by
    have hnum : (1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C2 + 12 * 1 * 1 ^ 2 =
        12 * (erratumThm41U3 + 1) := by
      unfold erratumThm41U3; ring
    have hden : (1 : ℝ) * 3 ^ 2 - 2 * √129 * erratumThm41C1 + 12 * 1 * 1 ^ 2 =
        12 * (erratumThm41U2 + 1) := by
      unfold erratumThm41U2; ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  have hamp_lhs : erratumThm41PrintedPsi z =
      √2 * (1 : ℝ) * 3 * (1 / 2) *
          TauCeti.Real.legendreF (ellipticAmplitude z erratumThm41U2 erratumThm41U3) erratumThm41K /
          ((erratumThm41U3 ^ 2 - 1) * erratumThm41Q0 * √(sin (erratumThm41Eta / 3 + π / 3))) -
        √2 * 1 * 3 * erratumThm41Q0 * (1 / 2) * sin (erratumThm41Eta / 3) *
            TauCeti.Real.legendrePi (ellipticAmplitude z erratumThm41U2 erratumThm41U3)
              erratumThm41K ((erratumThm41U3 - 1) / (erratumThm41U2 - 1)) /
          ((erratumThm41U3 - 1) * (erratumThm41U2 - 1) * √(sin (erratumThm41Eta / 3 + π / 3))) +
        √2 * 1 * 3 * erratumThm41Q0 * (1 / 2) * sin (erratumThm41Eta / 3) *
            TauCeti.Real.legendrePi (ellipticAmplitude z erratumThm41U2 erratumThm41U3)
              erratumThm41K ((erratumThm41U3 + 1) / (erratumThm41U2 + 1)) /
          ((erratumThm41U3 + 1) * (erratumThm41U2 + 1) * √(sin (erratumThm41Eta / 3 + π / 3))) := by
    unfold erratumThm41PrintedPsi
    dsimp only
    rw [erratumThm41S_eq, erratumThm41Q_eq, erratumThm41RMinus_eq, erratumThm41U4_eq,
      erratumThm41RBar0_sq]
    rw [show (1 : ℝ) ^ ((3 : ℝ) / 2) = 1 by norm_num, cos_pi_div_three, sqrt_one]
    change √2 * 1 * 3 * (1 / 2) * TauCeti.Real.legendreF
        (arcsin √((12 * 1 ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C1) /
          (12 * 1 ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C2)))
        erratumThm41K /
          ((erratumThm41U3 ^ 2 - 1) * erratumThm41Q0 * √(sin (erratumThm41Eta / 3 + π / 3))) -
      √2 * 1 * 3 * erratumThm41Q0 * (1 / 2) * sin (erratumThm41Eta / 3) *
          TauCeti.Real.legendrePi
            (arcsin √((12 * 1 ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C1) /
              (12 * 1 ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C2)))
            erratumThm41K
            ((1 * 3 ^ 2 - 2 * √129 * erratumThm41C2 - 12 * 1 * 1 ^ 2) /
              (1 * 3 ^ 2 - 2 * √129 * erratumThm41C1 - 12 * 1 * 1 ^ 2)) /
        ((erratumThm41U3 - 1) * (erratumThm41U2 - 1) * √(sin (erratumThm41Eta / 3 + π / 3))) +
      √2 * 1 * 3 * erratumThm41Q0 * (1 / 2) * sin (erratumThm41Eta / 3) *
          TauCeti.Real.legendrePi
            (arcsin √((12 * 1 ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C1) /
              (12 * 1 ^ 2 * z - 1 * 3 ^ 2 + 2 * √129 * erratumThm41C2)))
            erratumThm41K
            ((1 * 3 ^ 2 - 2 * √129 * erratumThm41C2 + 12 * 1 * 1 ^ 2) /
              (1 * 3 ^ 2 - 2 * √129 * erratumThm41C1 + 12 * 1 * 1 ^ 2)) /
        ((erratumThm41U3 + 1) * (erratumThm41U2 + 1) * √(sin (erratumThm41Eta / 3 + π / 3))) = _
    rw [hamp, hh1, hh2]
  rw [hamp_lhs, ellipticCubicPrimQuad_def, ellipticCubicPrim1_def, hu23_eq, hsqrt_u24]
  exact thm41_psi_lincomb_algebra hQ_pos.ne' (sqrt_pos.mpr hsin_add_pos).ne'
    (by linarith) (by linarith) (by linarith) (by linarith)

private lemma erratumThm41PrintedPsi_deriv_ne (u P : ℝ)
    (hu : u = erratumThm41RBar0 ^ 2 + 1)
    (hP : P = u ^ 3 - 1 * 3 ^ 2 / (4 * 1 ^ 2) * u ^ 2 - 1 * u +
      1 ^ 2 * 3 ^ 2 / (4 * 1 ^ 2) * sin (π / 3) ^ 2) :
    |3| ≥ 2 * |1| / ricciFlatRadius 1 ∧
      ricciFlatRadius 1 < erratumThm41RBar0 ∧
      (√2 : ℝ) ≠ 1 / (2 * √2 * (1 : ℝ) ^ 2) ∧
      deriv erratumThm41PrintedPsi u ≠
        (1 : ℝ) ^ ((3 : ℝ) / 2) * 3 * cos (π / 3) / (2 * 1 * (u ^ 2 - 1) * √P) := by
  have hr0 : ricciFlatRadius 1 = 1 := by
    rw [ricciFlatRadius_def]
    norm_num
  have hφ_hyp : |(3 : ℝ)| ≥ 2 * |(1 : ℝ)| / ricciFlatRadius 1 := by
    rw [hr0]
    norm_num
  rcases erratumThm41_roots_order with ⟨hu4_neg, hu3_pos, hu3_lt1, hu2_gt1⟩
  have hrBar_gt : ricciFlatRadius 1 < erratumThm41RBar0 := by
    rw [hr0]
    have hpos : 0 ≤ erratumThm41RBar0 := by unfold erratumThm41RBar0; positivity
    nlinarith [erratumThm41RBar0_sq, hu2_gt1]
  have hpref : (√2 : ℝ) ≠ 1 / (2 * √2 * (1 : ℝ) ^ 2) := by
    intro h
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    have hp2 : (0 : ℝ) < √2 := by positivity
    field_simp [hp2.ne'] at h
    nlinarith
  have hu_eq : u = erratumThm41U2 + 1 := by rw [hu, erratumThm41RBar0_sq]
  have hu32 : erratumThm41U3 < erratumThm41U2 := by linarith
  have hu43 : erratumThm41U4' < erratumThm41U3 := by linarith
  have hk_sq : erratumThm41K ^ 2 =
      (erratumThm41U3 - erratumThm41U4') / (erratumThm41U2 - erratumThm41U4') :=
    ellipticModulus_sq hu43.le (hu43.trans hu32)
  have hd_quad := hasDerivAt_ellipticCubicPrimQuad (z := u) (by linarith) hu32 hu43 one_ne_zero
    (by linarith) hu2_gt1 hu3_lt1.ne' (by linarith) hk_sq
  have hd_prim1 := hasDerivAt_ellipticCubicPrim1 (z := u) (by linarith) hu32 hu43 hk_sq
  have hd_psi : HasDerivAt erratumThm41PrintedPsi
      (3 * (1 / ((u ^ 2 - 1 ^ 2) * √((u - erratumThm41U2) * (u - erratumThm41U3) *
          (u - erratumThm41U4')))) -
        (9 / (4 * (erratumThm41U3 ^ 2 - 1))) *
          (1 / √((u - erratumThm41U2) * (u - erratumThm41U3) * (u - erratumThm41U4')))) u := by
    have hsub := (hd_quad.const_mul 3).sub
      (hd_prim1.const_mul (9 / (4 * (erratumThm41U3 ^ 2 - 1))))
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall erratumThm41PrintedPsi_eq)
  have hsin_sq : sin (π / 3) ^ 2 = 3 / 4 := by
    rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hP_eq : (u - erratumThm41U2) * (u - erratumThm41U3) * (u - erratumThm41U4') = P := by
    refine (erratumThm41_cubic_eq u).trans ?_
    rw [hP, hsin_sq]
    ring
  have hP_pos : 0 < P := by
    rw [← hP_eq]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine ⟨hφ_hyp, hrBar_gt, hpref, ?_⟩
  rw [hd_psi.deriv, hP_eq, show (1 : ℝ) ^ ((3 : ℝ) / 2) = 1 by norm_num, cos_pi_div_three]
  have hsqrtP : 0 < √P := sqrt_pos.mpr hP_pos
  have hu_pos : 1 < u := by linarith
  have hu_sq_gt : 0 < u ^ 2 - 1 := by nlinarith only [hu_pos]
  have hu3_sq_lt : erratumThm41U3 ^ 2 - 1 < 0 := by nlinarith only [hu3_pos, hu3_lt1]
  intro heq
  have hpos1 : 0 < 1 / (u ^ 2 - 1) := div_pos one_pos hu_sq_gt
  have hneg2 : 1 / (erratumThm41U3 ^ 2 - 1) < 0 := div_neg_of_pos_of_neg one_pos hu3_sq_lt
  have hmul := congrArg (· * √P) heq
  field_simp [hsqrtP.ne', hu_sq_gt.ne', hu3_sq_lt.ne] at hmul
  nlinarith only [hpos1, hneg2, hmul, hu_sq_gt, hu3_sq_lt]

/-- Counterexample showing that at `B = 1`, `r₁ = 1`, `φ₀ = 3`, `θ = π / 3`, the parameter
hypotheses `|φ₀| ≥ 2 |r₁| / B^(1/4)` and `r̄₀ > B^(1/4)` hold, the `√2` prefactor differs from
`1 / (2 √2 r₁²)`, and the derivative of `erratumThm41PrintedPsi` at `u = r̄₀² + 1` disagrees with
the radial `ψ`-ODE right-hand side `B^(3/2) φ₀ cos θ / (2 r₁ (u² - B) √P(u))`. -/
theorem erratum_thm4_1_psi_prefactor_discrepancy :
    let B : ℝ := 1
    let r₁ : ℝ := 1
    let φ₀ : ℝ := 3
    let θ : ℝ := π / 3
    let T := √B * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) /
      √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3)
    let η := arccos T
    let rBar0 := (1 / (2 * √3)) *
      √(B * φ₀ ^ 2 / r₁ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) * cos (η / 3 + 2 * π / 3))
    let u := rBar0 ^ 2 + 1
    let P := u ^ 3 - B * φ₀ ^ 2 / (4 * r₁ ^ 2) * u ^ 2 - B * u +
      B ^ 2 * φ₀ ^ 2 / (4 * r₁ ^ 2) * sin θ ^ 2
    |φ₀| ≥ 2 * |r₁| / ricciFlatRadius B ∧
      ricciFlatRadius B < rBar0 ∧
      (√2 : ℝ) ≠ 1 / (2 * √2 * r₁ ^ 2) ∧
      deriv erratumThm41PrintedPsi u ≠
        B ^ ((3 : ℝ) / 2) * φ₀ * cos θ / (2 * r₁ * (u ^ 2 - B) * √P) := by
  intro B r₁ φ₀ θ T η rBar0 u P
  have hrBar0_eq : rBar0 = erratumThm41RBar0 := rfl
  have hu_eq : u = erratumThm41RBar0 ^ 2 + 1 := by rw [← hrBar0_eq]
  have hP_eq : P = u ^ 3 - 1 * 3 ^ 2 / (4 * 1 ^ 2) * u ^ 2 - 1 * u +
      1 ^ 2 * 3 ^ 2 / (4 * 1 ^ 2) * sin (π / 3) ^ 2 := rfl
  simpa only [B, r₁, φ₀, θ, hrBar0_eq] using
    erratumThm41PrintedPsi_deriv_ne u P hu_eq hP_eq

/-! ### 4. Section 4 Theorem 4.1 (`\ref{thm6}`): Equatorial `0 / 0` Degeneracy `r_- = √B` -/

/-- Counterexample showing equatorial root collision for `θ = π / 2 ∈ (0, π)`: at `B = 1`,
`r₁ = 1`, `φ₀ = 3`, `θ = π / 2`, both `|φ₀| ≥ 2 |r₁| / B^(1/4)` and `r̄₀ = 3 / 2 > 1 = B^(1/4)`
hold, yet `r_- = √B = 1`, so `r_- - √B = 0` and `r_-² - B = 0` vanish in the `legendreF` and
`legendrePi` denominators while `cos (π / 2) = 0`. -/
theorem erratum_thm4_1_equatorial_r_minus_eq_sqrt_B :
    let B : ℝ := 1
    let r₁ : ℝ := 1
    let φ₀ : ℝ := 3
    let θ : ℝ := π / 2
    let T := √B * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) /
      √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3)
    let η := arccos T
    let rBar0 := (1 / (2 * √3)) *
      √(B * φ₀ ^ 2 / r₁ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) * cos (η / 3 + 2 * π / 3))
    let rMinus := (1 / (12 * r₁ ^ 2)) *
      (B * φ₀ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 + 48 * B * r₁ ^ 4) * cos (η / 3 - 2 * π / 3))
    |φ₀| ≥ 2 * |r₁| / ricciFlatRadius B ∧
      ricciFlatRadius B < rBar0 ∧
      η ∈ Ioo 0 π ∧
      rMinus = √B ∧
      rMinus - √B = 0 ∧
      rMinus ^ 2 - B = 0 := by
  intro B r₁ φ₀ θ T η rBar0 rMinus
  have hr0 : ricciFlatRadius B = 1 := by
    dsimp only [B]; rw [ricciFlatRadius_def]; norm_num
  have hT_eq : T = 567 / √((129 : ℝ) ^ 3) := by
    dsimp only [T, B, r₁, φ₀, θ]
    rw [sin_pi_div_two, sqrt_one]
    norm_num
  have hT_pos : 0 < T := by rw [hT_eq]; positivity
  have hT_lt : T < 1 := by
    rw [hT_eq, div_lt_one (by positivity), show (567 : ℝ) = √(567 ^ 2) by
      rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hη0 : 0 < η := arccos_pos.mpr hT_lt
  have hηπ : η < π := arccos_lt_pi.mpr (by linarith)
  let u₂ := (9 - 2 * √129 * cos (η / 3 + 2 * π / 3)) / 12
  let u₄ := (9 - 2 * √129 * cos (η / 3)) / 12
  have hs129 : (0 : ℝ) < √129 := by positivity
  have hu43 : u₄ < rMinus := by
    dsimp only [u₄, rMinus, B, r₁, φ₀]
    norm_num
    nlinarith [cos_sub_two_pi_div_three_lt_cos hη0 hηπ]
  have hu32 : rMinus < u₂ := by
    dsimp only [rMinus, u₂, B, r₁, φ₀]
    norm_num
    nlinarith [cos_add_two_pi_div_three_lt_cos_sub hη0 hηπ]
  have hcubic (z : ℝ) : (z - u₂) * (z - rMinus) * (z - u₄) = (z - 9 / 4) * (z - 1) * (z + 1) := by
    have hsum := cos_div_three_add_cos_sub_add_cos_add η
    have hquad := cos_div_three_mul_cos_sub_add η
    have hprod := cos_div_three_mul_cos_sub_mul_cos_add η
    rw [cos_arccos (by linarith) hT_lt.le] at hprod
    have hsq : (√(129 : ℝ)) ^ 2 = 129 := sq_sqrt (by norm_num)
    have hcube : (√(129 : ℝ)) ^ 3 * T = 567 := by
      rw [sqrt_129_pow_three, hT_eq]
      have hpos : (0 : ℝ) < √((129 : ℝ) ^ 3) := by positivity
      field_simp [hpos.ne']
    have hrM : rMinus = (9 - 2 * √129 * cos (η / 3 - 2 * π / 3)) / 12 := by
      dsimp only [rMinus, B, r₁, φ₀]; norm_num; ring
    calc
      (z - u₂) * (z - rMinus) * (z - u₄)
        = (z - 3 / 4) ^ 3 +
            (√129 / 6) * (cos (η / 3) + cos (η / 3 - 2 * π / 3) + cos (η / 3 + 2 * π / 3)) *
              (z - 3 / 4) ^ 2 +
            ((√129) ^ 2 / 36) *
              (cos (η / 3) * cos (η / 3 - 2 * π / 3) +
                cos (η / 3 - 2 * π / 3) * cos (η / 3 + 2 * π / 3) +
                cos (η / 3 + 2 * π / 3) * cos (η / 3)) * (z - 3 / 4) +
            ((√129) ^ 3 / 216) *
              (cos (η / 3) * cos (η / 3 - 2 * π / 3) * cos (η / 3 + 2 * π / 3)) := by
          rw [hrM]; dsimp only [u₂, u₄]; ring
      _ = (z - 3 / 4) ^ 3 + (√129 / 6) * 0 * (z - 3 / 4) ^ 2 +
            (129 / 36) * (-3 / 4) * (z - 3 / 4) + ((√129) ^ 3 * T) / 864 := by
          rw [hsum, hsq, hquad, hprod]; ring
      _ = (z - 9 / 4) * (z - 1) * (z + 1) := by
          rw [hcube]; ring
  have hr94 : 9 / 4 - u₂ = 0 ∨ 9 / 4 - rMinus = 0 ∨ 9 / 4 - u₄ = 0 := by
    have h := hcubic (9 / 4)
    simp only [sub_self, zero_mul] at h
    rcases mul_eq_zero.mp h with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  have hr1 : 1 - u₂ = 0 ∨ 1 - rMinus = 0 ∨ 1 - u₄ = 0 := by
    have h := hcubic 1
    simp only [sub_self, mul_zero, zero_mul] at h
    rcases mul_eq_zero.mp h with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  have hrm1 : -1 - u₂ = 0 ∨ -1 - rMinus = 0 ∨ -1 - u₄ = 0 := by
    have h := hcubic (-1)
    simp only [neg_add_cancel, mul_zero] at h
    rcases mul_eq_zero.mp h with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  have hroots : u₂ = 9 / 4 ∧ rMinus = 1 := by
    rcases hr94 with h1 | h1 | h1 <;> rcases hr1 with h2 | h2 | h2 <;>
      rcases hrm1 with h3 | h3 | h3 <;> constructor <;> linarith
  have hrBar_eq : rBar0 = 3 / 2 := by
    have hrad : B * φ₀ ^ 2 / r₁ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) *
        cos (η / 3 + 2 * π / 3) = 12 * u₂ := by
      dsimp only [B, r₁, φ₀, u₂]; norm_num; ring
    dsimp only [rBar0]
    rw [hrad, hroots.1, show (12 : ℝ) * (9 / 4) = (3 * √3) ^ 2 by
      rw [mul_pow, sq_sqrt (by norm_num)]; norm_num, sqrt_sq (by positivity)]
    field_simp
  refine ⟨by rw [hr0]; dsimp only [φ₀, r₁]; norm_num, by linarith, ⟨hη0, hηπ⟩, ?_, ?_, ?_⟩
  · dsimp only [B]; rw [hroots.2, sqrt_one]
  · dsimp only [B]; rw [hroots.2, sqrt_one, sub_self]
  · dsimp only [B]; rw [hroots.2]; norm_num

/-! ### 5. Section 4 Lemma 4.1 (`\ref{T0-2}`, Line 569): Misstated `x = 1 ↔ θ = π / 2` -/

/-- Counterexample showing that at `x = 1 ≥ 1` and `θ = π / 3 ∈ (0, π)`, `x = 1` holds while
`θ ≠ π / 2` and `T(1) = 37 / 64 ≠ 1`, demonstrating that `T(x) = 1` requires the conjunction
`x = 1 ∧ θ = π / 2` rather than the equivalence `x = 1 ↔ θ = π / 2`. -/
theorem erratum_lem4_1_biconditional_false :
    (1 : ℝ) ≥ 1 ∧
      π / 3 ∈ Ioo 0 π ∧
      π / 3 ≠ π / 2 ∧
      ¬ ((1 : ℝ) = 1 ↔ π / 3 = π / 2) ∧
      (1 : ℝ) * (27 * sin (π / 3) ^ 2 - 2 * (1 : ℝ) ^ 2 - 9) /
          (2 * ((1 : ℝ) ^ 2 + 3) ^ ((3 : ℝ) / 2)) = 37 / 64 ∧
      (37 / 64 : ℝ) ≠ 1 := by
  have hpi : 0 < π := pi_pos
  have hpow : ((1 : ℝ) ^ 2 + 3) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (1 : ℝ) ^ 2 + 3 = (2 : ℝ) ^ 2 by norm_num, ← rpow_natCast (2 : ℝ) 2,
      ← rpow_mul (by norm_num)]
    norm_num
  refine ⟨le_rfl, ⟨by linarith, by linarith⟩, by linarith, ?_, ?_, by norm_num⟩
  · intro hiff
    have := hiff.mp rfl
    linarith
  · rw [sin_pi_div_three, hpow, div_pow, sq_sqrt (by norm_num)]
    norm_num

/-! ### 6. Theorems 3.2, 3.4, and 4.2: Missing Absolute Values on Angular Velocity -/

/-- Counterexample showing why `r₁ > r₀ θ₀ / 2` requires absolute values on `θ₀`: at `n = 2`,
`B = 1` (`r₀ = 1`), `r₁ = 1`, and `θ₀ = -4`, `r₁ > r₀ θ₀ / 2` holds while
`r₁² - r₀² θ₀² / 4 = -3 < 0`, `k² = 5 / 2 > 1`, and the energy equation
`(f r)⁻¹ v² + r₀⁴ θ₀² / (4 r²) = r₁²` has no real solution `v` at `r = 3 / 2 > r₀`. -/
theorem erratum_missing_abs_negative_velocity :
    scalarFlatRadius 2 1 * (-4) / 2 < (1 : ℝ) ∧
      (1 : ℝ) ^ 2 - scalarFlatRadius 2 1 ^ 2 * (-4) ^ 2 / 4 = -3 ∧
      (1 : ℝ) ^ 2 - scalarFlatRadius 2 1 ^ 2 * (-4) ^ 2 / 4 < 0 ∧
      1 < 1 - 1 / (2 : ℝ) + scalarFlatRadius 2 1 ^ 2 * (-4) ^ 2 / (4 * 2 * (1 : ℝ) ^ 2) ∧
      ∀ v : ℝ,
        (scalarFlatPotential 2 1 (3 / 2))⁻¹ * v ^ 2 +
          scalarFlatRadius 2 1 ^ 4 * (-4) ^ 2 / (4 * (3 / 2) ^ 2) ≠ (1 : ℝ) ^ 2 := by
  have hr0 : scalarFlatRadius 2 1 = 1 := by
    rw [scalarFlatRadius_two, ricciFlatRadius_def]
    norm_num
  rw [hr0]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun v hv ↦ ?_⟩
  have hf_pos : 0 < scalarFlatPotential 2 1 (3 / 2) :=
    scalarFlatPotential_pos (by norm_num) one_pos (by linarith)
  have hnonneg : 0 ≤ (scalarFlatPotential 2 1 (3 / 2))⁻¹ * v ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hf_pos.le) (sq_nonneg v)
  nlinarith

/-! ### 7. Sections 3.2, 3.3, and 4: Extraneous Sign `ε` in Conserved Angular Momentum -/

/-- Counterexample showing that the conserved angular-momentum expression `ε r₀² θ₀ / r²`
reverses sign when `ε = -1`: for `r₀ = scalarFlatRadius 2 1 = 1` and `θ₀ = 1`, evaluating at
`r = 1` gives `-1 ≠ 1 = θ₀`, and `r ↦ ε r₀² θ₀ / r²` fails to converge to `θ₀ = 1` as
`r → r₀⁺`. -/
theorem erratum_conserved_momentum_sign :
    (-1 : ℝ) * scalarFlatRadius 2 1 ^ 2 * 1 / (1 : ℝ) ^ 2 = -1 ∧
      (-1 : ℝ) ≠ 1 ∧
      Tendsto (fun r : ℝ ↦ (-1 : ℝ) * scalarFlatRadius 2 1 ^ 2 * 1 / r ^ 2)
        (𝓝[>] (scalarFlatRadius 2 1)) (𝓝 (-1)) ∧
      ¬ Tendsto (fun r : ℝ ↦ (-1 : ℝ) * scalarFlatRadius 2 1 ^ 2 * 1 / r ^ 2)
        (𝓝[>] (scalarFlatRadius 2 1)) (𝓝 1) := by
  have hr0 : scalarFlatRadius 2 1 = 1 := by
    rw [scalarFlatRadius_two, ricciFlatRadius_def]
    norm_num
  rw [hr0]
  have htend : Tendsto (fun r : ℝ ↦ (-1 : ℝ) * 1 ^ 2 * 1 / r ^ 2) (𝓝[>] 1) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (-1 : ℝ) * 1 ^ 2 * 1 / r ^ 2) 1 :=
      continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨by norm_num, by norm_num, htend, fun h1 ↦ ?_⟩
  have hne : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  linarith [tendsto_nhds_unique htend h1]

/-! ### 8. Theorems 3.4 and 4.2: Radical Denominator Copy-Paste Typos -/

/-- Counterexample distinguishing `√(4 r₁² r² - r₀⁴ θ₀²)` from `√(4 r₁² r² - r₀⁴ φ₀²)`: for an
equatorial geodesic (`θ = π / 2`, so `θ₀ = 0`) on `scalarFlatSpace 2 1` (`r₀ = 1`) with `r₁ = 1`,
`φ₀ = 1`, and `r = 2 > r₀`, the first radicand evaluates to `16` whereas `4 r₁² r² - r₀⁴ φ₀²`
(`= 4 r₁² r² - B φ₀²` for `n = 2`) evaluates to `15 ≠ 16`. -/
theorem erratum_thm3_4_and_4_2_radical_typos :
    scalarFlatRadius 2 1 < 2 ∧
      |scalarFlatRadius 2 1 * 1 / 2| < (1 : ℝ) ∧
      4 * (1 : ℝ) ^ 2 * 2 ^ 2 - scalarFlatRadius 2 1 ^ 4 * 0 ^ 2 = 16 ∧
      4 * (1 : ℝ) ^ 2 * 2 ^ 2 - scalarFlatRadius 2 1 ^ 4 * 1 ^ 2 = 15 ∧
      (16 : ℝ) ≠ 15 ∧
      √(4 * (1 : ℝ) ^ 2 * 2 ^ 2 - scalarFlatRadius 2 1 ^ 4 * 0 ^ 2) ≠
        √(4 * (1 : ℝ) ^ 2 * 2 ^ 2 - scalarFlatRadius 2 1 ^ 4 * 1 ^ 2) := by
  have hr0 : scalarFlatRadius 2 1 = 1 := by
    rw [scalarFlatRadius_two, ricciFlatRadius_def]
    norm_num
  rw [hr0]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro hsq_eq
  have h := congrArg (· ^ 2) hsq_eq
  rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num)] at h
  norm_num at h

/-! ### 9. Appendix Propositions 5.3 and 5.4: Omitted Pole-Exclusion Hypotheses -/

/-- Counterexamples showing why reducing `∫ dz / ((z² - d²) √((z - a)(z - b)(z - c)))` under only
`x > a > b > c` and `a > d` requires the pole exclusions `b ≠ ±d`, `d ≠ 0`, and `-a < d`:
1. `(a, b, c, d, x) = (2, 1, 0, 1, 3)` has `b - d = 0` and `b² - d² = 0`, and the derivative of
   `ellipticCubicPrimQuad` at `z = 5 / 2 ∈ (a, x)` disagrees with the integrand;
2. `(a, b, c, d, x) = (2, 1, 0, 0, 3)` has `d = 0`, and the derivative of `ellipticCubicPrimQuad`
   at `z = 5 / 2` disagrees with the integrand;
3. `(a, b, c, d, x) = (2, 1, 0, -2, 3)` has `a + d = 0`, and the derivative of
   `ellipticCubicPrimQuad` at `z = 5 / 2` disagrees with the integrand. -/
theorem erratum_prop5_3_omitted_pole_hypotheses :
    ((3 : ℝ) > 2 ∧ (2 : ℝ) > 1 ∧ (1 : ℝ) > 0 ∧ (2 : ℝ) > 1 ∧
      (1 : ℝ) - 1 = 0 ∧ (1 : ℝ) ^ 2 - 1 ^ 2 = 0 ∧
      deriv (ellipticCubicPrimQuad 2 1 0 1 (ellipticModulus 2 1 0)) (5 / 2) ≠
        1 / (((5 / 2 : ℝ) ^ 2 - 1 ^ 2) * √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0)))) ∧
    ((3 : ℝ) > 2 ∧ (2 : ℝ) > 1 ∧ (1 : ℝ) > 0 ∧ (2 : ℝ) > 0 ∧
      (0 : ℝ) = 0 ∧
      deriv (ellipticCubicPrimQuad 2 1 0 0 (ellipticModulus 2 1 0)) (5 / 2) ≠
        1 / (((5 / 2 : ℝ) ^ 2 - 0 ^ 2) * √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0)))) ∧
    ((3 : ℝ) > 2 ∧ (2 : ℝ) > 1 ∧ (1 : ℝ) > 0 ∧ (2 : ℝ) > -2 ∧
      (2 : ℝ) + (-2) = 0 ∧
      deriv (ellipticCubicPrimQuad 2 1 0 (-2) (ellipticModulus 2 1 0)) (5 / 2) ≠
        1 / (((5 / 2 : ℝ) ^ 2 - (-2) ^ 2) * √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0)))) := by
  let k := ellipticModulus 2 1 0
  have hk_sq : k ^ 2 = (1 - 0) / (2 - 0) := ellipticModulus_sq (by norm_num) (by norm_num)
  have hk_lt : k ^ 2 < 1 := ellipticModulus_sq_lt_one (by norm_num) (by norm_num)
  have hs_pos : (0 : ℝ) < √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0)) :=
    sqrt_pos.mpr (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · have hfun (z : ℝ) : ellipticCubicPrimQuad 2 1 0 1 k z =
        -(1 / 2) * ellipticCubicPrimPole 2 1 0 (-1) k z +
          (1 / 4) * ellipticCubicPrim1 2 1 0 k z := by
      rw [ellipticCubicPrimQuad_def, ellipticCubicPrimPole_def, ellipticCubicPrim1_def]
      norm_num
      have hs2 : (√2 : ℝ) ≠ 0 := by positivity
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp [hs2]
      rw [hsq2]
      ring
    have hp := hasDerivAt_ellipticCubicPrimPole (a := 2) (b := 1) (c := 0) (p := -1) (k := k)
      (z := 5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_sq
    have h1 := hasDerivAt_ellipticCubicPrim1 (a := 2) (b := 1) (c := 0) (k := k) (z := 5 / 2)
      (by norm_num) (by norm_num) (by norm_num) hk_sq
    have hd := ((hp.const_mul (-(1 / 2))).add (h1.const_mul (1 / 4))).congr_of_eventuallyEq
      (Eventually.of_forall hfun)
    rw [hd.deriv]
    intro heq
    have hm := congrArg (· * √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0))) heq
    field_simp [hs_pos.ne'] at hm
    norm_num at hm
  · have hfun (z : ℝ) : ellipticCubicPrimQuad 2 1 0 0 k z = ellipticCubicPrim1 2 1 0 k z := by
      rw [ellipticCubicPrimQuad_def, ellipticCubicPrim1_def]
      norm_num
      have hs2 : (√2 : ℝ) ≠ 0 := by positivity
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp [hs2]
      rw [hsq2]
      ring
    have h1 := hasDerivAt_ellipticCubicPrim1 (a := 2) (b := 1) (c := 0) (k := k) (z := 5 / 2)
      (by norm_num) (by norm_num) (by norm_num) hk_sq
    have hd := h1.congr_of_eventuallyEq (Eventually.of_forall hfun)
    rw [hd.deriv]
    intro heq
    have hm := congrArg (· * √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0))) heq
    field_simp [hs_pos.ne'] at hm
    norm_num at hm
  · have hfun (z : ℝ) : ellipticCubicPrimQuad 2 1 0 (-2) k z =
        -(1 / 4) * ellipticCubicPrimPole 2 1 0 (-2) k z -
          (1 / 4) * ellipticCubicPrim1 2 1 0 k z := by
      rw [ellipticCubicPrimQuad_def, ellipticCubicPrimPole_def, ellipticCubicPrim1_def]
      norm_num
      have hs2 : (√2 : ℝ) ≠ 0 := by positivity
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp [hs2]
      rw [hsq2]
      ring
    have hp := hasDerivAt_ellipticCubicPrimPole (a := 2) (b := 1) (c := 0) (p := -2) (k := k)
      (z := 5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk_sq
    have h1 := hasDerivAt_ellipticCubicPrim1 (a := 2) (b := 1) (c := 0) (k := k) (z := 5 / 2)
      (by norm_num) (by norm_num) (by norm_num) hk_sq
    have hd := ((hp.const_mul (-(1 / 4))).sub (h1.const_mul (1 / 4))).congr_of_eventuallyEq
      (Eventually.of_forall hfun)
    rw [hd.deriv]
    intro heq
    have hm := congrArg (· * √((5 / 2 - 2) * (5 / 2 - 1) * (5 / 2 - 0))) heq
    field_simp [hs_pos.ne'] at hm
    norm_num at hm

/-- Counterexamples showing why reducing `∫ z² dz / ((z - a₄)(z - a₅) √((z - a₁)(z - a₂)(z - a₃)))`
under `x > a₁ > a₂ > a₃` and `a₁ > a₄ ≥ a₅` requires the strict pole exclusions `a₅ < a₄` and
`a₄ ≠ a₂`:
1. `(a₁, a₂, a₃, a₄, a₅, x) = (3, 1, 0, 2, 2, 4)` has `a₄ - a₅ = 0`, and the derivative of
   `ellipticCubicPrimSqBilinear` at `z = 7 / 2 ∈ (a₁, x)` disagrees with the integrand;
2. `(a₁, a₂, a₃, a₄, a₅, x) = (3, 1, 0, 1, 0, 4)` has `a₂ - a₄ = 0`, and the derivative of
   `ellipticCubicPrimSqBilinear` at `z = 7 / 2` disagrees with the integrand. -/
theorem erratum_prop5_4_omitted_pole_hypotheses :
    ((4 : ℝ) > 3 ∧ (3 : ℝ) > 1 ∧ (1 : ℝ) > 0 ∧ (3 : ℝ) > 2 ∧ (2 : ℝ) ≥ 2 ∧
      (2 : ℝ) - 2 = 0 ∧
      deriv (ellipticCubicPrimSqBilinear 3 1 0 2 2 (ellipticModulus 3 1 0)) (7 / 2) ≠
        (7 / 2 : ℝ) ^ 2 / (((7 / 2) - 2) * ((7 / 2) - 2) *
          √((7 / 2 - 3) * (7 / 2 - 1) * (7 / 2 - 0)))) ∧
    ((4 : ℝ) > 3 ∧ (3 : ℝ) > 1 ∧ (1 : ℝ) > 0 ∧ (3 : ℝ) > 1 ∧ (1 : ℝ) ≥ 0 ∧
      (1 : ℝ) - 1 = 0 ∧
      deriv (ellipticCubicPrimSqBilinear 3 1 0 1 0 (ellipticModulus 3 1 0)) (7 / 2) ≠
        (7 / 2 : ℝ) ^ 2 / (((7 / 2) - 1) * ((7 / 2) - 0) *
          √((7 / 2 - 3) * (7 / 2 - 1) * (7 / 2 - 0)))) := by
  let k := ellipticModulus 3 1 0
  have hk_sq : k ^ 2 = (1 - 0) / (3 - 0) := ellipticModulus_sq (by norm_num) (by norm_num)
  have hs_pos : (0 : ℝ) < √((7 / 2 - 3) * (7 / 2 - 1) * (7 / 2 - 0)) :=
    sqrt_pos.mpr (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · have hfun (z : ℝ) :
        ellipticCubicPrimSqBilinear 3 1 0 2 2 k z = ellipticCubicPrim1 3 1 0 k z := by
      rw [ellipticCubicPrimSqBilinear_def, ellipticCubicPrim1_def]
      norm_num
    have h1 := hasDerivAt_ellipticCubicPrim1 (a := 3) (b := 1) (c := 0) (k := k) (z := 7 / 2)
      (by norm_num) (by norm_num) (by norm_num) hk_sq
    have hd := h1.congr_of_eventuallyEq (Eventually.of_forall hfun)
    rw [hd.deriv]
    intro heq
    have hm := congrArg (· * √((7 / 2 - 3) * (7 / 2 - 1) * (7 / 2 - 0))) heq
    field_simp [hs_pos.ne'] at hm
    norm_num at hm
  · have hfun : ellipticCubicPrimSqBilinear 3 1 0 1 0 k = fun _ ↦ 0 := by
      funext z
      rw [ellipticCubicPrimSqBilinear_def]
      norm_num
    rw [hfun, deriv_const]
    exact (div_pos (by norm_num) (mul_pos (by norm_num) hs_pos)).ne

/-! ### 10. Theorems 3.1, 3.3.1, 3.3.2, and 4.1: Sign Failures for `ε = -1` and `r₁ < 0` -/

/-- Counterexamples demonstrating why the elliptic trajectory formulas require `0 < r₁` and
`|dr/dt| / √f → r₁`:
1. Without `|dr/dt|`, at `(n, B, r₁, ε) = (2, 1, 1, -1)` the derivative of
   `(ε / r₁) * (1 / 2) * ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r²)` at `r = 2 > 1` is negative
   and disagrees with the outgoing branch `1 / (r₁ √f) > 0`;
2. When `r₁ = -1 < 0` in the scalar-flat Hopf trajectory with
   `(n, B, r₁, ψ₀, ε) = (2, 1, -1, 1, 1)`, the fourth-root factor
   `((4 (2 - n) r₀² r₁² + ψ₀²)² + 64 B r₁⁴)^(1/4) = 65^(1/4)` matches
   `|r₁| = 1`, giving opposite signs between `2 ε r₊² / 65^(1/4) > 0` (resp.
   `2 ε ψ₀ r₊² / ((2 (r₊² - r₀²)) 65^(1/4)) > 0`) and `1 / (ε r₁) = -1 < 0` (resp.
   `ε ψ₀ / (2 r₁) = -1 / 2 < 0`);
3. When `r₁ = -1 < 0` in the Ricci-flat constant-`θ` trajectory with
   `(B, r₁, φ₀, θ, ε) = (1, -1, 3, π / 3, 1)`, the `legendreF` coefficients of `φ(r)` and `t(r)`
   are strictly positive whereas `ε √B φ₀ / (2 r₁) = -3 / 2 < 0` and `1 / (ε r₁) = -1 < 0`. -/
theorem erratum_thm3_1_3_3_1_4_1_negative_r1 :
    (let r₁ : ℝ := 1
     let ε : ℝ := -1
     0 < scalarFlatPotential 2 1 2 ∧
       0 < (1 / 2 : ℝ) * deriv (fun r : ℝ ↦ ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r ^ 2)) 2 ∧
       deriv (fun r : ℝ ↦ (ε / r₁) * ((1 / 2 : ℝ) *
         ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r ^ 2))) 2 =
         -1 / √(scalarFlatPotential 2 1 2) ∧
       deriv (fun r : ℝ ↦ (ε / r₁) * ((1 / 2 : ℝ) *
         ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r ^ 2))) 2 ≠
         1 / (r₁ * √(scalarFlatPotential 2 1 2))) ∧
    (let r₁ : ℝ := -1
     let ψ₀ : ℝ := 1
     let ε : ℝ := 1
     let r₀ : ℝ := scalarFlatRadius 2 1
     let r_plus_sq : ℝ := (1 + √65) / 8
     let s4 : ℝ := ((4 * (2 - (2 : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2) ^ 2 +
       64 * 1 * r₁ ^ 4) ^ ((1 : ℝ) / 4)
     r₁ ≠ 0 ∧ 1 < r_plus_sq ∧ 0 < s4 ∧
       1 / (ε * r₁) < 0 ∧ 0 < 2 * ε * r_plus_sq / s4 ∧
       0 < 2 * ε * ψ₀ * r_plus_sq / ((2 : ℝ) * (r_plus_sq - r₀ ^ 2) * s4) ∧
       ε * ψ₀ / (2 * r₁) < 0) ∧
    (let B : ℝ := 1
     let r₁ : ℝ := -1
     let φ₀ : ℝ := 3
     let θ : ℝ := π / 3
     let ε : ℝ := 1
     let T := √B * φ₀ ^ 2 * (216 * r₁ ^ 4 * sin θ ^ 2 - B * φ₀ ^ 4 - 72 * r₁ ^ 4) /
       √((B * φ₀ ^ 4 + 48 * r₁ ^ 4) ^ 3)
     let η := arccos T
     let Q : ℝ := (16 * B * r₁ ^ 4 + B ^ 2 * φ₀ ^ 4 / 3) ^ ((1 : ℝ) / 4)
     let rBar0 := (1 / (2 * √3)) *
       √(B * φ₀ ^ 2 / r₁ ^ 2 - 2 * √(B ^ 2 * φ₀ ^ 4 / r₁ ^ 4 + 48 * B) * cos (η / 3 + 2 * π / 3))
     r₁ ≠ 0 ∧ 2 * |r₁| / ricciFlatRadius B ≤ |φ₀| ∧
       0 < Q * √(sin (η / 3 + π / 3)) ∧
       0 < ε * √(2 * B) * φ₀ / (Q * √(sin (η / 3 + π / 3))) ∧
       ε * √B * φ₀ / (2 * r₁) < 0 ∧
       1 / (ε * r₁) < 0 ∧ 0 < ε * √2 * rBar0 ^ 2 / (Q * √(sin (η / 3 + π / 3)))) := by
  have hr0 : scalarFlatRadius 2 1 = 1 := by
    rw [scalarFlatRadius_two, ricciFlatRadius_def]
    norm_num
  have hB1 : ricciFlatRadius 1 = 1 := by
    rw [ricciFlatRadius_def]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hf2_eq : scalarFlatPotential 2 1 2 = 15 / 16 := by
      rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
      norm_num
    have hf2_pos : 0 < scalarFlatPotential 2 1 2 := by rw [hf2_eq]; norm_num
    have hk_sq : (√(1 / 2 : ℝ)) ^ 2 = (0 - -1) / (1 - -1) := by
      rw [sq_sqrt (by norm_num)]
      norm_num
    have hsq2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * 2) 2 := by
      simpa using (hasDerivAt_id' (2 : ℝ)).fun_pow 2
    have hp := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) 2
      (hasDerivAt_ellipticCubicPrim2 (a := 1) (b := 0) (c := -1) (k := √(1 / 2))
        (by norm_num) (by norm_num) (by norm_num) hk_sq) hsq2
    have hd_pos : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) *
        ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r ^ 2)) (1 / √(scalarFlatPotential 2 1 2)) 2 := by
      refine (hp.const_mul (1 / 2)).congr_deriv ?_
      rw [hf2_eq]
      norm_num
      have h60 : √(60 : ℝ) = 2 * √15 := by
        rw [show (60 : ℝ) = 2 ^ 2 * 15 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      have h16 : √(16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      have h15 : (√15 : ℝ) ≠ 0 := by positivity
      rw [h60, h16]
      field_simp [h15]
      norm_num
    have hd_neg : HasDerivAt (fun r : ℝ ↦ (-1 / 1 : ℝ) * ((1 / 2 : ℝ) *
        ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r ^ 2))) (-1 / √(scalarFlatPotential 2 1 2)) 2 := by
      refine (hd_pos.const_mul (-1 / 1 : ℝ)).congr_deriv ?_
      ring
    refine ⟨hf2_pos, ?_, hd_neg.deriv, ?_⟩
    · change 0 < 1 / 2 * deriv (ellipticCubicPrim2 1 0 (-1) √(1 / 2) ∘ fun x : ℝ ↦ x ^ 2) 2
      rw [hp.deriv]
      positivity
    · rw [hd_neg.deriv, one_mul]
      intro h
      have : -1 / √(scalarFlatPotential 2 1 2) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (sqrt_pos.mpr hf2_pos)
      have : 0 < 1 / √(scalarFlatPotential 2 1 2) := div_pos one_pos (sqrt_pos.mpr hf2_pos)
      linarith
  · rw [hr0]
    have h65 : (1 : ℝ) < (1 + √65) / 8 := by
      have h7 : (7 : ℝ) < √65 := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
        exact sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hs4 : 0 < ((4 * (2 - (2 : ℝ)) * 1 ^ 2 * (-1) ^ 2 + 1 ^ 2) ^ 2 +
        64 * 1 * (-1) ^ 4) ^ ((1 : ℝ) / 4) := by positivity
    refine ⟨by norm_num, h65, hs4, by norm_num, by positivity, ?_, by norm_num⟩
    have hden : 0 < (2 : ℝ) * ((1 + √65) / 8 - 1 ^ 2) *
        ((4 * (2 - (2 : ℝ)) * 1 ^ 2 * (-1) ^ 2 + 1 ^ 2) ^ 2 +
          64 * 1 * (-1) ^ 4) ^ ((1 : ℝ) / 4) := by nlinarith
    exact div_pos (by linarith) hden
  · intro B r₁ φ₀ θ ε T η Q rBar0
    have hT_eq : T = erratumThm41T := by
      dsimp only [T, B, r₁, φ₀, θ]
      unfold erratumThm41T
      norm_num
    have hη_eq : η = erratumThm41Eta := by
      dsimp only [η]
      rw [hT_eq]
      rfl
    have hrBar_eq : rBar0 = erratumThm41RBar0 := by
      dsimp only [rBar0, B, r₁, φ₀]
      rw [hη_eq]
      unfold erratumThm41RBar0
      norm_num
    rw [hB1, hη_eq, hrBar_eq]
    rcases erratumThm41_eta_bounds with ⟨hη0, hηπ, _, _⟩
    have hsin_pos : 0 < sin (erratumThm41Eta / 3 + π / 3) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hu2_gt1 : 1 < erratumThm41U2 := erratumThm41_roots_order.2.2.2
    have hrBar_sq : erratumThm41RBar0 ^ 2 = erratumThm41U2 := erratumThm41RBar0_sq
    rw [hrBar_sq]
    dsimp only [B, r₁, φ₀, ε, Q]
    refine ⟨by norm_num, by norm_num, by positivity, by positivity, by norm_num, by norm_num, ?_⟩
    exact div_pos (by positivity) (by positivity)

/-! ### 11. Appendix Proposition 5.3: Pole at `-d ∈ (a, x)` and `h₂ > 1` When `d < -a` -/

/-- Counterexample showing non-integrability and `h₂ > 1` when `d < -a` in
`∫ dz / ((z² - d²) √((z - a)(z - b)(z - c)))`: for `(a, b, c, d, x) = (2, 1, 0, -3, 10)`,
`x > a > b > c` and `a > d` hold, yet:
1. the pole `-d = 3` lies inside the integration interval `(a, x) = (2, 10)`, so
   `(z² - d²) √((z - a)(z - b)(z - c))` vanishes at `z = 3`;
2. the third elliptic parameter evaluates to `h₂ = (b + d) / (a + d) = 2 > 1`;
3. at `z = 3`, `ellipticAmplitude 3 2 1 ∈ (0, ellipticAmplitude 10 2 1)` and
   `1 - h₂ sin²(ellipticAmplitude 3 2 1) = 0`, placing a singularity inside the `Π(h₂, α, k²)`
   integration interval `(0, α)`;
4. `f₃(z) = 1 / ((z² - d²) √((z - a)(z - b)(z - c)))` is not `IntervalIntegrable` on `[2, 10]`. -/
theorem erratum_prop5_3_d_lt_neg_a :
    let a : ℝ := 2
    let b : ℝ := 1
    let c : ℝ := 0
    let d : ℝ := -3
    let x : ℝ := 10
    x > a ∧ a > b ∧ b > c ∧ a > d ∧
      (-d) ∈ Ioo a x ∧
      ((-d) ^ 2 - d ^ 2) * √((-d - a) * (-d - b) * (-d - c)) = 0 ∧
      (b + d) / (a + d) = 2 ∧
      (1 : ℝ) < (b + d) / (a + d) ∧
      ellipticAmplitude (-d) a b ∈ Ioo 0 (ellipticAmplitude x a b) ∧
      1 - ((b + d) / (a + d)) * sin (ellipticAmplitude (-d) a b) ^ 2 = 0 ∧
      ¬ IntervalIntegrable
        (fun z : ℝ ↦ 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c))))
        MeasureTheory.volume a x := by
  intro a b c d x
  have hd_neg : -d = 3 := by dsimp only [d]; norm_num
  have hh2 : (b + d) / (a + d) = 2 := by dsimp only [a, b, d]; norm_num
  have hamp3_pos : 0 < ellipticAmplitude 3 2 1 := by
    rw [ellipticAmplitude_def]
    exact arcsin_pos.mpr (sqrt_pos.mpr (by norm_num))
  have hamp3_lt : ellipticAmplitude 3 2 1 < ellipticAmplitude 10 2 1 := by
    rw [ellipticAmplitude_def, ellipticAmplitude_def]
    refine strictMonoOn_arcsin ?_ ?_ (sqrt_lt_sqrt (by norm_num) (by norm_num))
    · refine ⟨by linarith [sqrt_nonneg (((3 : ℝ) - 2) / (3 - 1))], ?_⟩
      rw [sqrt_le_one]
      norm_num
    · refine ⟨by linarith [sqrt_nonneg (((10 : ℝ) - 2) / (10 - 1))], ?_⟩
      rw [sqrt_le_one]
      norm_num
  have hsin3 : sin (ellipticAmplitude 3 2 1) ^ 2 = 1 / 2 := by
    rw [sin_sq_ellipticAmplitude (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, hh2, by norm_num, ?_, ?_, ?_⟩
  · simpa only [hd_neg, a, b, x] using ⟨hamp3_pos, hamp3_lt⟩
  · rw [hd_neg, hh2]
    dsimp only [a, b]
    rw [hsin3]
    norm_num
  · intro hint
    have h34 : IntervalIntegrable
        (fun z : ℝ ↦ 1 / ((z ^ 2 - (-3 : ℝ) ^ 2) * √((z - 2) * (z - 1) * (z - 0))))
        MeasureTheory.volume 3 4 :=
      hint.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
    let g : ℝ → ℝ := fun z ↦ (z + 3) * √((z - 2) * (z - 1) * (z - 0))
    have hg_cont : ContinuousOn g (uIcc (3 : ℝ) 4) :=
      ((continuous_id.add continuous_const).mul
        (((continuous_id.sub continuous_const).mul
          (continuous_id.sub continuous_const)).mul
          (continuous_id.sub continuous_const)).sqrt).continuousOn
    have hmul := h34.continuousOn_mul hg_cont
    have hcongr : EqOn
        (fun z ↦ g z * (1 / ((z ^ 2 - (-3 : ℝ) ^ 2) * √((z - 2) * (z - 1) * (z - 0)))))
        (fun z ↦ (z - 3)⁻¹) (uIoo 3 4) := by
      intro z hz
      rw [uIoo_of_lt (by norm_num : (3 : ℝ) < 4)] at hz
      have hz3_pos : 0 < z - 3 := by linarith [hz.1]
      have hz_add : 0 < z + 3 := by linarith [hz.1]
      have hcub_pos : 0 < (z - 2) * (z - 1) * (z - 0) :=
        mul_pos (mul_pos (by linarith [hz.1]) (by linarith [hz.1])) (by linarith [hz.1])
      have hsq_ne : √((z - 2) * (z - 1) * (z - 0)) ≠ 0 := (sqrt_pos.mpr hcub_pos).ne'
      dsimp only [g]
      have hfac : z ^ 2 - (-3 : ℝ) ^ 2 = (z - 3) * (z + 3) := by ring
      rw [hfac]
      field_simp [hz3_pos.ne', hz_add.ne', hsq_ne]
    have hinv : IntervalIntegrable (fun z : ℝ ↦ (z - 3)⁻¹) MeasureTheory.volume 3 4 :=
      hmul.congr_uIoo hcongr
    have hiff := intervalIntegrable_sub_inv_iff.mp hinv
    rcases hiff with heq | hnot
    · norm_num at heq
    · exact hnot left_mem_uIcc

end Papers.arxiv_2305_18621

