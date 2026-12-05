module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_06343.KuramotoSivashinsky

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Coupled Kuramoto--Sivashinsky Modulation Equations, Co-Moving Coordinates, and Charts

Formalization of the order-`1` quadratic particular solution, exact cubic coefficients `γ₁, γ₂`,
conjugation-symmetry erratum, composite and co-moving modulation equations, chart `K₁`/`K₂`/`K₃`
specializations, and entry-chart spectral gap of Section 5.3 of Samuel Jelbart and Christian Kuehn,
*A Formal Geometric Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_06343.ksV2`, `ksV3`, `ksV4`, `ksEta2`, `ksEta3`, `ksEta4`, `ksPsi1Quad`,
  `ks_order1_quad_eq`: explicit order-`1` quadratic particular solution solving
  `(∂_t - L^(0)) ψ_quad^(1) = N^(1)(ψ^(0))` pointwise everywhere.
- `Papers.arxiv_2302_06343.ksGamma1`, `ksGamma2`, `ksGamma1_eq`, `ksGamma2_eq`,
  `ksGamma1_conj_eq`, `ksGamma2_conj_eq`, `ksGamma1_ne_conj`, `ksGamma2_ne_conj`,
  `not_unconjugated_ks_eq2`, `ksPrintedGamma1_ne_conj`: exact cubic coefficients and conjugation
  asymmetry between the `(1, -1)` and `(1, 1)` solvability conditions.
- `Papers.arxiv_2302_06343.ksOrder2RHS`, `ksOrder2CompositeRHS`, `IsKSCompositeModulation`,
  `thm_modulation_equations_ks_composite`, `IsKSComovingModulation`,
  `thm_modulation_equations_ks_comoving`, `isKSComovingModulation_left_only`,
  `isKSComovingModulation_right_only`: composite and co-moving coupled complex Ginzburg--Landau
  modulation equations and invariant single-wave subspaces.
- `Papers.arxiv_2302_06343.ksComoving_chartK1`, `ksComoving_chartK2`, `ksComoving_chartK3`,
  `ksChartK1Dispersion`, `ksChartK1_spectralGap`, `exists_nonzero_ks_modulation`: chart
  specializations (`β = 2`), chart-`K₁` spectral gap, and explicit traveling-wave non-vacuity
  witness.

## Source correspondence

- `arXiv_version.tex` L1953--1960: `ksV2`--`ksEta4`, `ksPsi1Quad`, `ks_order1_quad_eq`.
- `\label{thm:modulation_equations_ks}`, `\eqref{eq:solvability_ks}`,
  `\eqref{eq:modulation_eqn_global_ii}`--`\eqref{eq:modulation_eqn_ks_2}` (L1806--1893,
  L1964--2001): `ksGamma1`, `ksGamma2`, `ksOrder2CompositeRHS`, `IsKSCompositeModulation`,
  `thm_modulation_equations_ks_composite`, `IsKSComovingModulation`,
  `thm_modulation_equations_ks_comoving`, `ksComoving_chartK1`--`ksComoving_chartK3`.
- `\label{rem:hyperbolicity_3}` (L2084--2087): `ksChartK1Dispersion`, `ksChartK1_spectralGap`.

## Formalization Notes

- In `arXiv:2302.06343v1` L1976, the polarized quadratic cross-term drops the factors of `2` on
  `ψ₁^(0) ψ₁^(1)` and `ψ₂^(0) ψ₂^(1)` (leading to `i(v₂ + η₂)` on L1988 instead of
  `i(2 v₂ + η₂)`). In `\eqref{eq:modulation_eqn_global_ii}`--`\eqref{eq:modulation_eqn_ks_2}`
  (L1845--1890, L1988--1991), the second modulation equation uses the same `(γ₁, γ₂)` as the first,
  whereas the exact `(1, 1)` Fourier solvability condition produces the complex conjugates
  `(conj γ₁, conj γ₂)` (`ksGamma1_conj_eq`, `ksGamma2_conj_eq`, `not_unconjugated_ks_eq2`); the
  same conjugation asymmetry holds even with the printed `v₂ + η₂` vs. `v₄ + η₄`
  (`ksPrintedGamma1_ne_conj`).
-/

public section

namespace Papers.arxiv_2302_06343

open Filter Finset Function MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-! ### Order-1 Quadratic Particular Solution -/

section Order1Quadratic

/-- Order-`1` first-component `(2, -2)` harmonic coefficient `v₂ = 2i / 9`. -/
noncomputable def ksV2 : ℂ := 2 * Complex.I / 9

/-- Order-`1` first-component `(2, 0)` harmonic coefficient `v₃ = 2i / (9 + 2i)`. -/
noncomputable def ksV3 : ℂ := 2 * Complex.I / (9 + 2 * Complex.I)

/-- Order-`1` first-component `(2, 2)` harmonic coefficient `v₄ = 2i / (9 + 4i)`. -/
noncomputable def ksV4 : ℂ := 2 * Complex.I / (9 + 4 * Complex.I)

/-- Order-`1` second-component `(2, -2)` harmonic coefficient `η₂ = 2i / (9 - 4i)`. -/
noncomputable def ksEta2 : ℂ := 2 * Complex.I / (9 - 4 * Complex.I)

/-- Order-`1` second-component `(2, 0)` harmonic coefficient `η₃ = 2i / (9 - 2i)`. -/
noncomputable def ksEta3 : ℂ := 2 * Complex.I / (9 - 2 * Complex.I)

/-- Order-`1` second-component `(2, 2)` harmonic coefficient `η₄ = 2i / 9`. -/
noncomputable def ksEta4 : ℂ := 2 * Complex.I / 9

/-- Definitional equation for `ksV2`. -/
theorem ksV2_def : ksV2 = 2 * Complex.I / 9 := by rfl
/-- Definitional equation for `ksV3`. -/
theorem ksV3_def : ksV3 = 2 * Complex.I / (9 + 2 * Complex.I) := by rfl
/-- Definitional equation for `ksV4`. -/
theorem ksV4_def : ksV4 = 2 * Complex.I / (9 + 4 * Complex.I) := by rfl
/-- Definitional equation for `ksEta2`. -/
theorem ksEta2_def : ksEta2 = 2 * Complex.I / (9 - 4 * Complex.I) := by rfl
/-- Definitional equation for `ksEta3`. -/
theorem ksEta3_def : ksEta3 = 2 * Complex.I / (9 - 2 * Complex.I) := by rfl
/-- Definitional equation for `ksEta4`. -/
theorem ksEta4_def : ksEta4 = 2 * Complex.I / 9 := by rfl

/-- Explicit quadratic particular solution `ψ_quad^(1)` solving
`(∂_t - L^(0)) ψ_quad^(1) = N^(1)(ψ^(0))` pointwise everywhere. -/
noncomputable def ksPsi1Quad (A₁ A₂ : ℝ → ℝ → ℂ) : TwoScaleField 1 1 2 :=
  fun x t xbar tbar ↦
    let a := A₁ (xbar 0) tbar
    let b := A₂ (xbar 0) tbar
    ![ksHarm 2 (-2) (ksV2 * a ^ 2) (x 0) t + ksHarm 2 0 (ksV3 * a * b) (x 0) t +
        ksHarm 2 2 (ksV4 * b ^ 2) (x 0) t,
      ksHarm 2 (-2) (ksEta2 * a ^ 2) (x 0) t + ksHarm 2 0 (ksEta3 * a * b) (x 0) t +
        ksHarm 2 2 (ksEta4 * b ^ 2) (x 0) t]

/-- First component of `ksPsi1Quad`. -/
@[simp] theorem ksPsi1Quad_apply_zero (A₁ A₂ : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksPsi1Quad A₁ A₂ x t xbar tbar 0 =
      ksHarm 2 (-2) (ksV2 * A₁ (xbar 0) tbar ^ 2) (x 0) t +
        ksHarm 2 0 (ksV3 * A₁ (xbar 0) tbar * A₂ (xbar 0) tbar) (x 0) t +
        ksHarm 2 2 (ksV4 * A₂ (xbar 0) tbar ^ 2) (x 0) t := by rfl

/-- Second component of `ksPsi1Quad`. -/
@[simp] theorem ksPsi1Quad_apply_one (A₁ A₂ : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksPsi1Quad A₁ A₂ x t xbar tbar 1 =
      ksHarm 2 (-2) (ksEta2 * A₁ (xbar 0) tbar ^ 2) (x 0) t +
        ksHarm 2 0 (ksEta3 * A₁ (xbar 0) tbar * A₂ (xbar 0) tbar) (x 0) t +
        ksHarm 2 2 (ksEta4 * A₂ (xbar 0) tbar ^ 2) (x 0) t := by rfl

private lemma ksHarm_fast_hasDerivAt_x (p₁ p₂ : ℤ) (Z : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ksHarm p₁ p₂ Z y t)
      (ksHarm p₁ p₂ (Complex.I * (p₁ : ℂ) * Z) x t) x :=
  (((contDiff_ksHarm_fast p₁ p₂ Z).comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp) x).hasDerivAt.congr_deriv (deriv_ksHarm_x p₁ p₂ Z x t)

private lemma ksHarm_fast_hasDerivAt_t (p₁ p₂ : ℤ) (Z : ℂ) (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ksHarm p₁ p₂ Z x τ)
      (ksHarm p₁ p₂ (Complex.I * (p₂ : ℂ) * Z) x t) t :=
  (((contDiff_ksHarm_fast p₁ p₂ Z).comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp) t).hasDerivAt.congr_deriv (deriv_ksHarm_t p₁ p₂ Z x t)

private lemma ksHarm_fast_contDiff_x (p₁ p₂ : ℤ) (Z : ℂ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ ksHarm p₁ p₂ Z y t) :=
  (contDiff_ksHarm_fast p₁ p₂ Z).comp (contDiff_id.prodMk contDiff_const)

private lemma ks_linear_op_harm (s : ℝ) (p₁ p₂ : ℤ) (Z : ℂ) (x t : ℝ) :
    ksHarm p₁ p₂ (Complex.I * (p₂ : ℂ) * Z) x t -
      (-ksHarm p₁ p₂ Z x t + s * ksHarm p₁ p₂ (Complex.I * (p₁ : ℂ) * Z) x t -
        2 * ksHarm p₁ p₂ ((Complex.I * (p₁ : ℂ)) ^ 2 * Z) x t -
        ksHarm p₁ p₂ ((Complex.I * (p₁ : ℂ)) ^ 4 * Z) x t) =
      ksHarm p₁ p₂ ((((1 - (p₁ : ℂ) ^ 2) ^ 2) +
        Complex.I * ((p₂ : ℂ) - (s : ℂ) * (p₁ : ℂ))) * Z) x t := by
  have h1 := (ksHarm_real_mul p₁ p₂ s (Complex.I * (p₁ : ℂ) * Z) x t).symm
  have h2 := (ksHarm_real_mul p₁ p₂ 2 ((Complex.I * (p₁ : ℂ)) ^ 2 * Z) x t).symm
  rw [h1, h2,
    show ksHarm p₁ p₂ (Complex.I * (p₂ : ℂ) * Z) x t -
        (-ksHarm p₁ p₂ Z x t + ksHarm p₁ p₂ ((s : ℂ) * (Complex.I * (p₁ : ℂ) * Z)) x t -
          ksHarm p₁ p₂ ((2 : ℝ) * ((Complex.I * (p₁ : ℂ)) ^ 2 * Z)) x t -
          ksHarm p₁ p₂ ((Complex.I * (p₁ : ℂ)) ^ 4 * Z) x t) =
        ksHarm p₁ p₂ (Complex.I * (p₂ : ℂ) * Z) x t -
          ksHarm p₁ p₂ ((s : ℂ) * (Complex.I * (p₁ : ℂ) * Z)) x t + ksHarm p₁ p₂ Z x t +
          ksHarm p₁ p₂ ((2 : ℝ) * ((Complex.I * (p₁ : ℂ)) ^ 2 * Z)) x t +
          ksHarm p₁ p₂ ((Complex.I * (p₁ : ℂ)) ^ 4 * Z) x t by ring,
    ← ksHarm_sub, ← ksHarm_add, ← ksHarm_add, ← ksHarm_add]
  congr 1; push_cast
  linear_combination (2 * (p₁ : ℂ) ^ 2 + (Complex.I ^ 2 - 1) * (p₁ : ℂ) ^ 4) * Z * Complex.I_sq

private lemma ks_linear_op_triple (s : ℝ) (Z1 Z2 Z3 : ℂ) (x t : ℝ) :
    let u (y τ : ℝ) := ksHarm 2 (-2) Z1 y τ + ksHarm 2 0 Z2 y τ + ksHarm 2 2 Z3 y τ
    (ksHarm 2 (-2) (Complex.I * ((-2 : ℤ) : ℂ) * Z1) x t +
      ksHarm 2 0 (Complex.I * ((0 : ℤ) : ℂ) * Z2) x t +
      ksHarm 2 2 (Complex.I * ((2 : ℤ) : ℂ) * Z3) x t) -
    (-u x t + s * deriv (fun y ↦ u y t) x - 2 * iteratedDeriv 2 (fun y ↦ u y t) x -
      iteratedDeriv 4 (fun y ↦ u y t) x) =
      ksHarm 2 (-2) ((9 + Complex.I * (-2 - 2 * (s : ℂ))) * Z1) x t +
      ksHarm 2 0 ((9 + Complex.I * (-2 * (s : ℂ))) * Z2) x t +
      ksHarm 2 2 ((9 + Complex.I * (2 - 2 * (s : ℂ))) * Z3) x t := by
  intro u
  have hit (d : ℕ) : iteratedDeriv d (fun y ↦ u y t) x =
      ksHarm 2 (-2) ((Complex.I * ((2 : ℤ) : ℂ)) ^ d * Z1) x t +
      ksHarm 2 0 ((Complex.I * ((2 : ℤ) : ℂ)) ^ d * Z2) x t +
      ksHarm 2 2 ((Complex.I * ((2 : ℤ) : ℂ)) ^ d * Z3) x t := by
    have hc1 : ContDiff ℝ (d : WithTop ℕ∞) (fun y ↦ ksHarm 2 (-2) Z1 y t) :=
      (ksHarm_fast_contDiff_x 2 (-2) Z1 t).of_le (by simp)
    have hc2 : ContDiff ℝ (d : WithTop ℕ∞) (fun y ↦ ksHarm 2 0 Z2 y t) :=
      (ksHarm_fast_contDiff_x 2 0 Z2 t).of_le (by simp)
    have hc3 : ContDiff ℝ (d : WithTop ℕ∞) (fun y ↦ ksHarm 2 2 Z3 y t) :=
      (ksHarm_fast_contDiff_x 2 2 Z3 t).of_le (by simp)
    exact ((iteratedDeriv_add (n := d) (x := x) (hc1.add hc2).contDiffAt hc3.contDiffAt).trans
      (congrArg (· + _) (iteratedDeriv_add (n := d) (x := x) hc1.contDiffAt hc2.contDiffAt))).trans
      (by simp only [iteratedDeriv_ksHarm_x])
  have h1 : deriv (fun y ↦ u y t) x =
      ksHarm 2 (-2) (Complex.I * ((2 : ℤ) : ℂ) * Z1) x t +
      ksHarm 2 0 (Complex.I * ((2 : ℤ) : ℂ) * Z2) x t +
      ksHarm 2 2 (Complex.I * ((2 : ℤ) : ℂ) * Z3) x t := by simpa [iteratedDeriv_one] using hit 1
  rw [h1, hit 2, hit 4]
  calc _ = (ksHarm 2 (-2) (Complex.I * ((-2 : ℤ) : ℂ) * Z1) x t -
              (-ksHarm 2 (-2) Z1 x t + s * ksHarm 2 (-2) (Complex.I * ((2 : ℤ) : ℂ) * Z1) x t -
                2 * ksHarm 2 (-2) ((Complex.I * ((2 : ℤ) : ℂ)) ^ 2 * Z1) x t -
                ksHarm 2 (-2) ((Complex.I * ((2 : ℤ) : ℂ)) ^ 4 * Z1) x t)) +
            (ksHarm 2 0 (Complex.I * ((0 : ℤ) : ℂ) * Z2) x t -
              (-ksHarm 2 0 Z2 x t + s * ksHarm 2 0 (Complex.I * ((2 : ℤ) : ℂ) * Z2) x t -
                2 * ksHarm 2 0 ((Complex.I * ((2 : ℤ) : ℂ)) ^ 2 * Z2) x t -
                ksHarm 2 0 ((Complex.I * ((2 : ℤ) : ℂ)) ^ 4 * Z2) x t)) +
            (ksHarm 2 2 (Complex.I * ((2 : ℤ) : ℂ) * Z3) x t -
              (-ksHarm 2 2 Z3 x t + s * ksHarm 2 2 (Complex.I * ((2 : ℤ) : ℂ) * Z3) x t -
                2 * ksHarm 2 2 ((Complex.I * ((2 : ℤ) : ℂ)) ^ 2 * Z3) x t -
                ksHarm 2 2 ((Complex.I * ((2 : ℤ) : ℂ)) ^ 4 * Z3) x t)) := by dsimp only [u]; ring
    _ = _ := by
      rw [ks_linear_op_harm s, ks_linear_op_harm s, ks_linear_op_harm s]
      congr 1 <;> [congr 1; skip] <;> congr 1 <;> push_cast <;> ring

private lemma ks_denom_ne_zero (a b : ℝ) (ha : a ≠ 0) : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = 0 := by rw [h, Complex.zero_re]
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
  exact ha hre

private lemma ks_conj_div_nat (p q : ℕ) : starRingEnd ℂ ((p : ℂ) / (q : ℂ)) = p / q := by
  rw [map_div₀, map_natCast, map_natCast]

/-- Pointwise order-`1` particular solution identity:
`(∂_t - L^(0)) (ksPsi1Quad A₁ A₂) = N^(1)(ksPsi0 A₁ A₂)` everywhere in `(x, t, x̄, t̄)`. -/
theorem ks_order1_quad_eq (A₁ A₂ : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    matchingLHS 0 ksDiffOp le_rfl (ksPsi1Quad A₁ A₂) x t xbar tbar =
      ksNonlin1 (ksPsi0 A₁ A₂) x t xbar tbar := by
  set a := A₁ (xbar 0) tbar; set b := A₂ (xbar 0) tbar
  have hcd (Z1 Z2 Z3 : ℂ) : ContDiff ℝ 4 (fun y ↦
      ksHarm 2 (-2) Z1 y t + ksHarm 2 0 Z2 y t + ksHarm 2 2 Z3 y t) :=
    (((ksHarm_fast_contDiff_x 2 (-2) Z1 t).add (ksHarm_fast_contDiff_x 2 0 Z2 t)).add
      (ksHarm_fast_contDiff_x 2 2 Z3 t)).of_le (by simp)
  have hdt : HasDerivAt (fun τ ↦ ksPsi1Quad A₁ A₂ x τ xbar tbar)
      ![ksHarm 2 (-2) (Complex.I * ((-2 : ℤ) : ℂ) * (ksV2 * a ^ 2)) (x 0) t +
          ksHarm 2 0 (Complex.I * ((0 : ℤ) : ℂ) * (ksV3 * a * b)) (x 0) t +
          ksHarm 2 2 (Complex.I * ((2 : ℤ) : ℂ) * (ksV4 * b ^ 2)) (x 0) t,
        ksHarm 2 (-2) (Complex.I * ((-2 : ℤ) : ℂ) * (ksEta2 * a ^ 2)) (x 0) t +
          ksHarm 2 0 (Complex.I * ((0 : ℤ) : ℂ) * (ksEta3 * a * b)) (x 0) t +
          ksHarm 2 2 (Complex.I * ((2 : ℤ) : ℂ) * (ksEta4 * b ^ 2)) (x 0) t] t := by
    rw [hasDerivAt_pi]; intro j; fin_cases j <;>
      exact ((ksHarm_fast_hasDerivAt_t 2 (-2) _ (x 0) t).fun_add
        (ksHarm_fast_hasDerivAt_t 2 0 _ (x 0) t)).fun_add (ksHarm_fast_hasDerivAt_t 2 2 _ (x 0) t)
  have happly := ksDiffOp_apply_eq (hcd (ksV2 * a ^ 2) (ksV3 * a * b) (ksV4 * b ^ 2))
    (hcd (ksEta2 * a ^ 2) (ksEta3 * a * b) (ksEta4 * b ^ 2)) (x 0)
  rw [ksCoord1_eta x] at happly
  have hfun : (fun y ↦ ksPsi1Quad A₁ A₂ y t xbar tbar) = fun y ↦
      ![ksHarm 2 (-2) (ksV2 * a ^ 2) (y 0) t + ksHarm 2 0 (ksV3 * a * b) (y 0) t +
          ksHarm 2 2 (ksV4 * b ^ 2) (y 0) t,
        ksHarm 2 (-2) (ksEta2 * a ^ 2) (y 0) t + ksHarm 2 0 (ksEta3 * a * b) (y 0) t +
          ksHarm 2 2 (ksEta4 * b ^ 2) (y 0) t] := rfl
  rw [matchingLHS_def, Matrix.zero_mulVec, sub_zero, multiScaleDiffOp_zero, hdt.deriv, hfun,
    happly, ksNonlin1_ksPsi0]
  have h9p2 : (9 : ℂ) + 2 * Complex.I ≠ 0 := by simpa using ks_denom_ne_zero 9 2 (by norm_num)
  have h9p4 : (9 : ℂ) + 4 * Complex.I ≠ 0 := by simpa using ks_denom_ne_zero 9 4 (by norm_num)
  have h9m2 : (9 : ℂ) - 2 * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ks_denom_ne_zero 9 (-2) (by norm_num)
  have h9m4 : (9 : ℂ) - 4 * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ks_denom_ne_zero 9 (-4) (by norm_num)
  ext j; fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Pi.sub_apply, Matrix.cons_val_zero]
    have h0 := ks_linear_op_triple (-1) (ksV2 * a ^ 2) (ksV3 * a * b) (ksV4 * b ^ 2) (x 0) t
    dsimp only at h0
    rw [show -(ksHarm 2 (-2) (ksV2 * a ^ 2) (x 0) t + ksHarm 2 0 (ksV3 * a * b) (x 0) t +
          ksHarm 2 2 (ksV4 * b ^ 2) (x 0) t) - deriv _ (x 0) =
        -(ksHarm 2 (-2) (ksV2 * a ^ 2) (x 0) t + ksHarm 2 0 (ksV3 * a * b) (x 0) t +
          ksHarm 2 2 (ksV4 * b ^ 2) (x 0) t) + (-1 : ℝ) * deriv _ (x 0) by ring, h0]
    congr 1
    · congr 1
      · congr 1; rw [ksV2_def]; push_cast; ring
      · congr 1; rw [ksV3_def]
        calc _ = ((9 + 2 * Complex.I) * (2 * Complex.I / (9 + 2 * Complex.I))) * a * b := by
              push_cast; ring
          _ = _ := by rw [mul_div_cancel₀ _ h9p2]
    · congr 1; rw [ksV4_def]
      calc _ = ((9 + 4 * Complex.I) * (2 * Complex.I / (9 + 4 * Complex.I))) * b ^ 2 := by
            push_cast; ring
        _ = _ := by rw [mul_div_cancel₀ _ h9p4]
  · simp only [Fin.isValue, Fin.mk_one, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := ks_linear_op_triple 1 (ksEta2 * a ^ 2) (ksEta3 * a * b) (ksEta4 * b ^ 2) (x 0) t
    dsimp only at h1
    rw [show -(ksHarm 2 (-2) (ksEta2 * a ^ 2) (x 0) t + ksHarm 2 0 (ksEta3 * a * b) (x 0) t +
          ksHarm 2 2 (ksEta4 * b ^ 2) (x 0) t) + deriv _ (x 0) =
        -(ksHarm 2 (-2) (ksEta2 * a ^ 2) (x 0) t + ksHarm 2 0 (ksEta3 * a * b) (x 0) t +
          ksHarm 2 2 (ksEta4 * b ^ 2) (x 0) t) + (1 : ℝ) * deriv _ (x 0) by ring, h1]
    congr 1
    · congr 1
      · congr 1; rw [ksEta2_def]
        calc _ = ((9 - 4 * Complex.I) * (2 * Complex.I / (9 - 4 * Complex.I))) * a ^ 2 := by
              push_cast; ring
          _ = _ := by rw [mul_div_cancel₀ _ h9m4]
      · congr 1; rw [ksEta3_def]
        calc _ = ((9 - 2 * Complex.I) * (2 * Complex.I / (9 - 2 * Complex.I))) * a * b := by
              push_cast; ring
          _ = _ := by rw [mul_div_cancel₀ _ h9m2]
    · congr 1; rw [ksEta4_def]; push_cast; ring

end Order1Quadratic

/-! ### Exact Cubic Coefficients and Conjugation Asymmetry -/

section CubicCoefficients

/-- Self-interaction cubic coefficient
`γ₁ = -i(2 v₂ + η₂) = 4/9 + 2/(9 - 4i) = 550/873 + (8/97)i`. -/
noncomputable def ksGamma1 : ℂ := -Complex.I * (2 * ksV2 + ksEta2)

/-- Cross-interaction cubic coefficient
`γ₂ = -i(v₃ + 2 η₃) = 2/(9 + 2i) + 4/(9 - 2i) = 54/85 + (4/85)i`. -/
noncomputable def ksGamma2 : ℂ := -Complex.I * (ksV3 + 2 * ksEta3)

/-- Definitional equation for `ksGamma1`. -/
theorem ksGamma1_def : ksGamma1 = -Complex.I * (2 * ksV2 + ksEta2) := by rfl
/-- Definitional equation for `ksGamma2`. -/
theorem ksGamma2_def : ksGamma2 = -Complex.I * (ksV3 + 2 * ksEta3) := by rfl

/-- Exact closed form `γ₁ = 550 / 873 + (8 / 97) i = 4 / 9 + 2 / (9 - 4i)`. -/
theorem ksGamma1_eq : ksGamma1 = (550 / 873 : ℂ) + (8 / 97 : ℂ) * Complex.I := by
  have h9m4 : (9 : ℂ) - 4 * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ks_denom_ne_zero 9 (-4) (by norm_num)
  rw [ksGamma1_def, ksV2_def, ksEta2_def]
  apply mul_right_cancel₀ h9m4
  calc -Complex.I * (2 * (2 * Complex.I / 9) + 2 * Complex.I / (9 - 4 * Complex.I)) *
          (9 - 4 * Complex.I)
      = -Complex.I * (2 * (2 * Complex.I / 9)) * (9 - 4 * Complex.I) -
          Complex.I * (2 * Complex.I / (9 - 4 * Complex.I) * (9 - 4 * Complex.I)) := by ring
    _ = -Complex.I * (2 * (2 * Complex.I / 9)) * (9 - 4 * Complex.I) -
          Complex.I * (2 * Complex.I) := by rw [div_mul_cancel₀ _ h9m4]
    _ = ((550 / 873 : ℂ) + (8 / 97 : ℂ) * Complex.I) * (9 - 4 * Complex.I) := by
          linear_combination (-6 + (16 / 9 : ℂ) * Complex.I + (32 / 97 : ℂ)) * Complex.I_sq

/-- Exact closed form `γ₂ = 54 / 85 + (4 / 85) i = 2 / (9 + 2i) + 4 / (9 - 2i)`. -/
theorem ksGamma2_eq : ksGamma2 = (54 / 85 : ℂ) + (4 / 85 : ℂ) * Complex.I := by
  have h9p2 : (9 : ℂ) + 2 * Complex.I ≠ 0 := by simpa using ks_denom_ne_zero 9 2 (by norm_num)
  have h9m2 : (9 : ℂ) - 2 * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ks_denom_ne_zero 9 (-2) (by norm_num)
  rw [ksGamma2_def, ksV3_def, ksEta3_def]
  apply mul_right_cancel₀ (mul_ne_zero h9p2 h9m2)
  calc -Complex.I * (2 * Complex.I / (9 + 2 * Complex.I) +
          2 * (2 * Complex.I / (9 - 2 * Complex.I))) * ((9 + 2 * Complex.I) * (9 - 2 * Complex.I))
      = -Complex.I * (2 * Complex.I / (9 + 2 * Complex.I) * (9 + 2 * Complex.I)) *
          (9 - 2 * Complex.I) -
        2 * Complex.I * (2 * Complex.I / (9 - 2 * Complex.I) * (9 - 2 * Complex.I)) *
          (9 + 2 * Complex.I) := by ring
    _ = -Complex.I * (2 * Complex.I) * (9 - 2 * Complex.I) -
        2 * Complex.I * (2 * Complex.I) * (9 + 2 * Complex.I) := by
          rw [div_mul_cancel₀ _ h9p2, div_mul_cancel₀ _ h9m2]
    _ = ((54 / 85 : ℂ) + (4 / 85 : ℂ) * Complex.I) *
          ((9 + 2 * Complex.I) * (9 - 2 * Complex.I)) := by
          linear_combination (-54 + (216 / 85 : ℂ) - (4 - (16 / 85 : ℂ)) * Complex.I) *
            Complex.I_sq

/-- The `(1, 1)` self-interaction cubic coefficient is `conj γ₁`. -/
theorem ksGamma1_conj_eq : -Complex.I * (ksV4 + 2 * ksEta4) = starRingEnd ℂ ksGamma1 := by
  have h9p4 : (9 : ℂ) + 4 * Complex.I ≠ 0 := by simpa using ks_denom_ne_zero 9 4 (by norm_num)
  rw [ksGamma1_eq, ksV4_def, ksEta4_def, map_add, map_mul, Complex.conj_I,
    show starRingEnd ℂ (550 / 873 : ℂ) = 550 / 873 by simpa using ks_conj_div_nat 550 873,
    show starRingEnd ℂ (8 / 97 : ℂ) = 8 / 97 by simpa using ks_conj_div_nat 8 97]
  apply mul_right_cancel₀ h9p4
  calc -Complex.I * (2 * Complex.I / (9 + 4 * Complex.I) + 2 * (2 * Complex.I / 9)) *
          (9 + 4 * Complex.I)
      = -Complex.I * (2 * Complex.I / (9 + 4 * Complex.I) * (9 + 4 * Complex.I)) -
          Complex.I * (2 * (2 * Complex.I / 9)) * (9 + 4 * Complex.I) := by ring
    _ = -Complex.I * (2 * Complex.I) -
          Complex.I * (2 * (2 * Complex.I / 9)) * (9 + 4 * Complex.I) := by
            rw [div_mul_cancel₀ _ h9p4]
    _ = ((550 / 873 : ℂ) + (8 / 97 : ℂ) * -Complex.I) * (9 + 4 * Complex.I) := by
          linear_combination (-6 - (16 / 9 : ℂ) * Complex.I + (32 / 97 : ℂ)) * Complex.I_sq

/-- The `(1, 1)` cross-interaction cubic coefficient is `conj γ₂`. -/
theorem ksGamma2_conj_eq : -Complex.I * (2 * ksV3 + ksEta3) = starRingEnd ℂ ksGamma2 := by
  have h9p2 : (9 : ℂ) + 2 * Complex.I ≠ 0 := by simpa using ks_denom_ne_zero 9 2 (by norm_num)
  have h9m2 : (9 : ℂ) - 2 * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ks_denom_ne_zero 9 (-2) (by norm_num)
  rw [ksGamma2_eq, ksV3_def, ksEta3_def, map_add, map_mul, Complex.conj_I,
    show starRingEnd ℂ (54 / 85 : ℂ) = 54 / 85 by simpa using ks_conj_div_nat 54 85,
    show starRingEnd ℂ (4 / 85 : ℂ) = 4 / 85 by simpa using ks_conj_div_nat 4 85]
  apply mul_right_cancel₀ (mul_ne_zero h9p2 h9m2)
  calc -Complex.I * (2 * (2 * Complex.I / (9 + 2 * Complex.I)) +
          2 * Complex.I / (9 - 2 * Complex.I)) * ((9 + 2 * Complex.I) * (9 - 2 * Complex.I))
      = -2 * Complex.I * (2 * Complex.I / (9 + 2 * Complex.I) * (9 + 2 * Complex.I)) *
          (9 - 2 * Complex.I) -
        Complex.I * (2 * Complex.I / (9 - 2 * Complex.I) * (9 - 2 * Complex.I)) *
          (9 + 2 * Complex.I) := by ring
    _ = -2 * Complex.I * (2 * Complex.I) * (9 - 2 * Complex.I) -
        Complex.I * (2 * Complex.I) * (9 + 2 * Complex.I) := by
          rw [div_mul_cancel₀ _ h9p2, div_mul_cancel₀ _ h9m2]
    _ = ((54 / 85 : ℂ) + (4 / 85 : ℂ) * -Complex.I) *
          ((9 + 2 * Complex.I) * (9 - 2 * Complex.I)) := by
          linear_combination (-54 + (216 / 85 : ℂ) + (4 - (16 / 85 : ℂ)) * Complex.I) *
            Complex.I_sq

/-- `γ₁` has nonzero imaginary part `8 / 97`, so `γ₁ ≠ conj γ₁`. -/
theorem ksGamma1_ne_conj : ksGamma1 ≠ starRingEnd ℂ ksGamma1 := by
  intro h; have him := congrArg Complex.im h; rw [ksGamma1_eq, Complex.conj_im] at him
  have him1 : ((550 / 873 : ℂ) + (8 / 97 : ℂ) * Complex.I).im = 8 / 97 := by
    norm_num [Complex.add_im, Complex.mul_im]
  rw [him1] at him; norm_num at him

/-- `γ₂` has nonzero imaginary part `4 / 85`, so `γ₂ ≠ conj γ₂`. -/
theorem ksGamma2_ne_conj : ksGamma2 ≠ starRingEnd ℂ ksGamma2 := by
  intro h; have him := congrArg Complex.im h; rw [ksGamma2_eq, Complex.conj_im] at him
  have him2 : ((54 / 85 : ℂ) + (4 / 85 : ℂ) * Complex.I).im = 4 / 85 := by
    norm_num [Complex.add_im, Complex.mul_im]
  rw [him2] at him; norm_num at him

/-- Even with the unpolarized quadratic coefficients `-i(v₂ + η₂)` and `-i(v₄ + η₄)`, the two
cubic self-interaction constants remain distinct complex conjugates (`356 / 873 ± (8 / 97) i`). -/
theorem ksPrintedGamma1_ne_conj :
    -Complex.I * (ksV4 + ksEta4) = starRingEnd ℂ (-Complex.I * (ksV2 + ksEta2)) ∧
      -Complex.I * (ksV2 + ksEta2) ≠ -Complex.I * (ksV4 + ksEta4) := by
  have h9p4 : (9 : ℂ) + 4 * Complex.I ≠ 0 := by simpa using ks_denom_ne_zero 9 4 (by norm_num)
  have h9m4 : (9 : ℂ) - 4 * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ks_denom_ne_zero 9 (-4) (by norm_num)
  have hval1 : -Complex.I * (ksV2 + ksEta2) = (356 / 873 : ℂ) + (8 / 97 : ℂ) * Complex.I := by
    rw [ksV2_def, ksEta2_def]; apply mul_right_cancel₀ h9m4
    calc -Complex.I * (2 * Complex.I / 9 + 2 * Complex.I / (9 - 4 * Complex.I)) *
            (9 - 4 * Complex.I)
        = -Complex.I * (2 * Complex.I / 9) * (9 - 4 * Complex.I) -
            Complex.I * (2 * Complex.I / (9 - 4 * Complex.I) * (9 - 4 * Complex.I)) := by ring
      _ = -Complex.I * (2 * Complex.I / 9) * (9 - 4 * Complex.I) -
            Complex.I * (2 * Complex.I) := by rw [div_mul_cancel₀ _ h9m4]
      _ = ((356 / 873 : ℂ) + (8 / 97 : ℂ) * Complex.I) * (9 - 4 * Complex.I) := by
            linear_combination (-4 + (8 / 9 : ℂ) * Complex.I + (32 / 97 : ℂ)) * Complex.I_sq
  have hval2 : -Complex.I * (ksV4 + ksEta4) = (356 / 873 : ℂ) - (8 / 97 : ℂ) * Complex.I := by
    rw [ksV4_def, ksEta4_def]; apply mul_right_cancel₀ h9p4
    calc -Complex.I * (2 * Complex.I / (9 + 4 * Complex.I) + 2 * Complex.I / 9) *
            (9 + 4 * Complex.I)
        = -Complex.I * (2 * Complex.I / (9 + 4 * Complex.I) * (9 + 4 * Complex.I)) -
            Complex.I * (2 * Complex.I / 9) * (9 + 4 * Complex.I) := by ring
      _ = -Complex.I * (2 * Complex.I) -
            Complex.I * (2 * Complex.I / 9) * (9 + 4 * Complex.I) := by rw [div_mul_cancel₀ _ h9p4]
      _ = ((356 / 873 : ℂ) - (8 / 97 : ℂ) * Complex.I) * (9 + 4 * Complex.I) := by
            linear_combination (-4 - (8 / 9 : ℂ) * Complex.I + (32 / 97 : ℂ)) * Complex.I_sq
  refine ⟨?_, ?_⟩
  · rw [hval1, hval2, map_add, map_mul, Complex.conj_I,
      show starRingEnd ℂ (356 / 873 : ℂ) = 356 / 873 by simpa using ks_conj_div_nat 356 873,
      show starRingEnd ℂ (8 / 97 : ℂ) = 8 / 97 by simpa using ks_conj_div_nat 8 97]; ring
  · intro h; have him := congrArg Complex.im h; rw [hval1, hval2] at him
    have hi1 : ((356 / 873 : ℂ) + (8 / 97 : ℂ) * Complex.I).im = 8 / 97 := by
      norm_num [Complex.add_im, Complex.mul_im]
    have hi2 : ((356 / 873 : ℂ) - (8 / 97 : ℂ) * Complex.I).im = -(8 / 97) := by
      norm_num [Complex.sub_im, Complex.mul_im]
    rw [hi1, hi2] at him; norm_num at him

end CubicCoefficients

/-! ### Order-2 Solvability, Composite and Co-Moving Modulation Equations -/

section ModulationTheorem

/-- Order-`2` Kuramoto--Sivashinsky forcing right-hand side
`B^(2) = -(∂_{t̄} + r⁻¹ ∂_{t̄} r) ψ^(0) + L^(2) ψ^(0) + N^(2)(ψ^(0), ψ_quad^(1))`. -/
noncomputable def ksOrder2RHS (μbar inv_r_dr : ℝ → ℝ) (A₁ A₂ : ℝ → ℝ → ℂ) :
    TwoScaleField 1 1 2 :=
  fun x t xbar tbar ↦
    -(deriv (fun s ↦ ksPsi0 A₁ A₂ x t xbar s) tbar + inv_r_dr tbar • ksPsi0 A₁ A₂ x t xbar tbar) +
      multiScaleDiffOp ksDiffOp le_rfl 2 (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar) x xbar +
      ksNonlin2 μbar (ksPsi0 A₁ A₂) (ksPsi1Quad A₁ A₂) x t xbar tbar

/-- Composite Kuramoto--Sivashinsky forcing right-hand side `B^(2) + L^(1) ψ^(0)` combining the
`O(r)` convective drift `L^(1) ψ^(0)` with the `O(r^2)` order-`2` forcing `ksOrder2RHS`. -/
noncomputable def ksOrder2CompositeRHS (μbar inv_r_dr : ℝ → ℝ) (A₁ A₂ : ℝ → ℝ → ℂ) :
    TwoScaleField 1 1 2 :=
  fun x t xbar tbar ↦
    ksOrder2RHS μbar inv_r_dr A₁ A₂ x t xbar tbar +
      multiScaleDiffOp ksDiffOp le_rfl 1 (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar) x xbar

/-- Pointwise evaluation of `ksOrder2RHS`. -/
theorem ksOrder2RHS_apply (μbar inv_r_dr : ℝ → ℝ) (A₁ A₂ : ℝ → ℝ → ℂ)
    (x : TauCeti.CoordinateSpace 1) (t : ℝ) (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksOrder2RHS μbar inv_r_dr A₁ A₂ x t xbar tbar =
      -(deriv (fun s ↦ ksPsi0 A₁ A₂ x t xbar s) tbar +
          inv_r_dr tbar • ksPsi0 A₁ A₂ x t xbar tbar) +
        multiScaleDiffOp ksDiffOp le_rfl 2 (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar) x xbar +
        ksNonlin2 μbar (ksPsi0 A₁ A₂) (ksPsi1Quad A₁ A₂) x t xbar tbar := by rfl

/-- Pointwise evaluation of `ksOrder2CompositeRHS`. -/
theorem ksOrder2CompositeRHS_apply (μbar inv_r_dr : ℝ → ℝ) (A₁ A₂ : ℝ → ℝ → ℂ)
    (x : TauCeti.CoordinateSpace 1) (t : ℝ) (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ x t xbar tbar =
      ksOrder2RHS μbar inv_r_dr A₁ A₂ x t xbar tbar +
        multiScaleDiffOp ksDiffOp le_rfl 1 (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar) x xbar := by rfl

/-- Composite coupled complex Ginzburg--Landau modulation system with convective terms `∓ ∂_{x̄}`
and exact conjugated cubic coefficients `conj γ₁, conj γ₂` in the second equation. -/
def IsKSCompositeModulation (μbar inv_r_dr : ℝ → ℝ) (A₁ A₂ : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry A₁) ∧ ContDiff ℝ ∞ (Function.uncurry A₂) ∧
    ∀ xbar tbar,
      deriv (fun s ↦ A₁ xbar s) tbar =
        -deriv (fun y ↦ A₁ y tbar) xbar + 4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar +
          ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₁ xbar tbar -
          ksGamma1 * (Complex.normSq (A₁ xbar tbar) : ℂ) * A₁ xbar tbar -
          ksGamma2 * A₁ xbar tbar * (Complex.normSq (A₂ xbar tbar) : ℂ) ∧
      deriv (fun s ↦ A₂ xbar s) tbar =
        deriv (fun y ↦ A₂ y tbar) xbar + 4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar +
          ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₂ xbar tbar -
          starRingEnd ℂ ksGamma1 * (Complex.normSq (A₂ xbar tbar) : ℂ) * A₂ xbar tbar -
          starRingEnd ℂ ksGamma2 * A₂ xbar tbar * (Complex.normSq (A₁ xbar tbar) : ℂ)

/-- Characterization of `IsKSCompositeModulation`. -/
@[simp, grind =] theorem isKSCompositeModulation_iff (μbar inv_r_dr : ℝ → ℝ)
    (A₁ A₂ : ℝ → ℝ → ℂ) :
    IsKSCompositeModulation μbar inv_r_dr A₁ A₂ ↔
      ContDiff ℝ ∞ (Function.uncurry A₁) ∧ ContDiff ℝ ∞ (Function.uncurry A₂) ∧
        ∀ xbar tbar,
          deriv (fun s ↦ A₁ xbar s) tbar =
            -deriv (fun y ↦ A₁ y tbar) xbar + 4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar +
              ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₁ xbar tbar -
              ksGamma1 * (Complex.normSq (A₁ xbar tbar) : ℂ) * A₁ xbar tbar -
              ksGamma2 * A₁ xbar tbar * (Complex.normSq (A₂ xbar tbar) : ℂ) ∧
          deriv (fun s ↦ A₂ xbar s) tbar =
            deriv (fun y ↦ A₂ y tbar) xbar + 4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar +
              ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₂ xbar tbar -
              starRingEnd ℂ ksGamma1 * (Complex.normSq (A₂ xbar tbar) : ℂ) * A₂ xbar tbar -
              starRingEnd ℂ ksGamma2 * A₂ xbar tbar * (Complex.normSq (A₁ xbar tbar) : ℂ) := by
  rfl

/-- Co-moving coupled complex Ginzburg--Landau modulation system in coordinates
`x̄_L = x̄ - t̄` and `x̄_R = x̄ + t̄`, with exact conjugated cubic coefficients in the right-moving
wave equation, coupled at the same physical slow point `(x̄, t̄)`. -/
def IsKSComovingModulation (μbar inv_r_dr : ℝ → ℝ) (AL AR : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry AL) ∧ ContDiff ℝ ∞ (Function.uncurry AR) ∧
    ∀ xbar tbar,
      deriv (fun s ↦ AL (xbar - tbar) s) tbar =
        4 * iteratedDeriv 2 (fun y ↦ AL y tbar) (xbar - tbar) +
          ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * AL (xbar - tbar) tbar -
          ksGamma1 * (Complex.normSq (AL (xbar - tbar) tbar) : ℂ) * AL (xbar - tbar) tbar -
          ksGamma2 * AL (xbar - tbar) tbar * (Complex.normSq (AR (xbar + tbar) tbar) : ℂ) ∧
      deriv (fun s ↦ AR (xbar + tbar) s) tbar =
        4 * iteratedDeriv 2 (fun y ↦ AR y tbar) (xbar + tbar) +
          ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * AR (xbar + tbar) tbar -
          starRingEnd ℂ ksGamma1 * (Complex.normSq (AR (xbar + tbar) tbar) : ℂ) *
            AR (xbar + tbar) tbar -
          starRingEnd ℂ ksGamma2 * AR (xbar + tbar) tbar *
            (Complex.normSq (AL (xbar - tbar) tbar) : ℂ)

/-- Characterization of `IsKSComovingModulation`. -/
@[simp, grind =] theorem isKSComovingModulation_iff (μbar inv_r_dr : ℝ → ℝ)
    (AL AR : ℝ → ℝ → ℂ) :
    IsKSComovingModulation μbar inv_r_dr AL AR ↔
      ContDiff ℝ ∞ (Function.uncurry AL) ∧ ContDiff ℝ ∞ (Function.uncurry AR) ∧
        ∀ xbar tbar,
          deriv (fun s ↦ AL (xbar - tbar) s) tbar =
            4 * iteratedDeriv 2 (fun y ↦ AL y tbar) (xbar - tbar) +
              ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * AL (xbar - tbar) tbar -
              ksGamma1 * (Complex.normSq (AL (xbar - tbar) tbar) : ℂ) * AL (xbar - tbar) tbar -
              ksGamma2 * AL (xbar - tbar) tbar * (Complex.normSq (AR (xbar + tbar) tbar) : ℂ) ∧
          deriv (fun s ↦ AR (xbar + tbar) s) tbar =
            4 * iteratedDeriv 2 (fun y ↦ AR y tbar) (xbar + tbar) +
              ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * AR (xbar + tbar) tbar -
              starRingEnd ℂ ksGamma1 * (Complex.normSq (AR (xbar + tbar) tbar) : ℂ) *
                AR (xbar + tbar) tbar -
              starRingEnd ℂ ksGamma2 * AR (xbar + tbar) tbar *
                (Complex.normSq (AL (xbar - tbar) tbar) : ℂ) := by rfl

private lemma ks_deriv_tbar_ksPsi0 {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂))
    (x : TauCeti.CoordinateSpace 1) (t : ℝ) (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    deriv (fun s ↦ ksPsi0 A₁ A₂ x t xbar s) tbar =
      ![ksHarm 1 (-1) (deriv (fun s ↦ A₁ (xbar 0) s) tbar) (x 0) t,
        ksHarm 1 1 (deriv (fun s ↦ A₂ (xbar 0) s) tbar) (x 0) t] := by
  have h1 : ContDiff ℝ ∞ (fun s ↦ A₁ (xbar 0) s) :=
    hA₁.comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun s ↦ A₂ (xbar 0) s) :=
    hA₂.comp (contDiff_const.prodMk contDiff_id)
  have hpi : HasDerivAt (fun s ↦ ksPsi0 A₁ A₂ x t xbar s)
      ![ksHarm 1 (-1) (deriv (fun s ↦ A₁ (xbar 0) s) tbar) (x 0) t,
        ksHarm 1 1 (deriv (fun s ↦ A₂ (xbar 0) s) tbar) (x 0) t] tbar := by
    rw [funext fun s ↦ ksPsi0_eq_ksHarm A₁ A₂ x t xbar s, hasDerivAt_pi]
    intro j; fin_cases j
    · refine ((hasDerivAt_deriv_iff.mpr ?_).congr_deriv ?_)
      · exact ((((2 : ℝ) • Complex.reCLM).comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
          (ksExp 1 (-1) (x 0) t)).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt tbar
          (h1.differentiable (by simp) tbar).hasDerivAt).differentiableAt
      · simpa [iteratedDeriv_one] using
          iteratedDeriv_ksHarm_param 1 1 (-1) (x 0) t (h1.of_le (by simp)) tbar
    · refine ((hasDerivAt_deriv_iff.mpr ?_).congr_deriv ?_)
      · exact ((((2 : ℝ) • Complex.reCLM).comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
          (ksExp 1 1 (x 0) t)).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt tbar
          (h2.differentiable (by simp) tbar).hasDerivAt).differentiableAt
      · simpa [iteratedDeriv_one] using
          iteratedDeriv_ksHarm_param 1 1 1 (x 0) t (h2.of_le (by simp)) tbar
  exact hpi.deriv

private lemma ks_L1_ksPsi0 {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂))
    (x t xbar tbar : ℝ) :
    multiScaleDiffOp ksDiffOp le_rfl 1 (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar)
        (ksCoord1 x) (ksCoord1 xbar) =
      ![ksHarm 1 (-1) (-deriv (fun y ↦ A₁ y tbar) xbar) x t,
        ksHarm 1 1 (deriv (fun y ↦ A₂ y tbar) xbar) x t] := by
  have h1 : ContDiff ℝ ∞ (fun y ↦ A₁ y tbar) := hA₁.comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun y ↦ A₂ y tbar) := hA₂.comp (contDiff_id.prodMk contDiff_const)
  have hfun : (fun y yb : TauCeti.CoordinateSpace 1 ↦ ksPsi0 A₁ A₂ y t yb tbar) =
      fun y yb ↦ ![ksHarm 1 (-1) (A₁ (yb 0) tbar) (y 0) t,
        ksHarm 1 1 (A₂ (yb 0) tbar) (y 0) t] :=
    funext fun y ↦ funext fun yb ↦ ksPsi0_eq_ksHarm A₁ A₂ y t yb tbar
  rw [hfun, multiScaleDiffOp_ks_one (contDiff_ksHarm_twoScale 1 (-1) h1 t)
    (contDiff_ksHarm_twoScale 1 1 h2 t)]
  have hd1 (y : ℝ) : deriv (fun xb ↦ ksHarm 1 (-1) (A₁ xb tbar) y t) xbar =
      ksHarm 1 (-1) (deriv (fun xb ↦ A₁ xb tbar) xbar) y t := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_ksHarm_param 1 1 (-1) y t (h1.of_le (by simp)) xbar
  have hd2 (y : ℝ) : deriv (fun xb ↦ ksHarm 1 1 (A₂ xb tbar) y t) xbar =
      ksHarm 1 1 (deriv (fun xb ↦ A₂ xb tbar) xbar) y t := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_ksHarm_param 1 1 1 y t (h2.of_le (by simp)) xbar
  have hkill (k₂ : ℤ) (Z : ℂ) :
      ksHarm 1 k₂ (Complex.I * ((1 : ℤ) : ℂ) * Z) x t +
        ksHarm 1 k₂ ((Complex.I * ((1 : ℤ) : ℂ)) ^ 3 * Z) x t = 0 := by
    rw [← ksHarm_add]; convert ksHarm_zero 1 k₂ x t using 2
    push_cast; linear_combination Complex.I * Z * Complex.I_sq
  ext j; fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, hd1, deriv_ksHarm_x,
      iteratedDeriv_ksHarm_x, hkill, mul_zero, sub_zero]
    simpa using (ksHarm_real_mul 1 (-1) (-1) (deriv (fun y ↦ A₁ y tbar) xbar) x t).symm
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hd2,
      deriv_ksHarm_x, iteratedDeriv_ksHarm_x, hkill, mul_zero, sub_zero]

private lemma ks_L2_ksPsi0 {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂))
    (x t xbar tbar : ℝ) :
    multiScaleDiffOp ksDiffOp le_rfl 2 (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar)
        (ksCoord1 x) (ksCoord1 xbar) =
      ![ksHarm 1 (-1) (4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar) x t,
        ksHarm 1 1 (4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar) x t] := by
  have h1 : ContDiff ℝ ∞ (fun y ↦ A₁ y tbar) := hA₁.comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun y ↦ A₂ y tbar) := hA₂.comp (contDiff_id.prodMk contDiff_const)
  have hfun : (fun y yb : TauCeti.CoordinateSpace 1 ↦ ksPsi0 A₁ A₂ y t yb tbar) =
      fun y yb ↦ ![ksHarm 1 (-1) (A₁ (yb 0) tbar) (y 0) t,
        ksHarm 1 1 (A₂ (yb 0) tbar) (y 0) t] :=
    funext fun y ↦ funext fun yb ↦ ksPsi0_eq_ksHarm A₁ A₂ y t yb tbar
  rw [hfun, multiScaleDiffOp_ks_two (contDiff_ksHarm_twoScale 1 (-1) h1 t)
    (contDiff_ksHarm_twoScale 1 1 h2 t)]
  have hd1 (y : ℝ) : iteratedDeriv 2 (fun xb ↦ ksHarm 1 (-1) (A₁ xb tbar) y t) xbar =
      ksHarm 1 (-1) (iteratedDeriv 2 (fun xb ↦ A₁ xb tbar) xbar) y t :=
    iteratedDeriv_ksHarm_param 2 1 (-1) y t (h1.of_le (by simp)) xbar
  have hd2 (y : ℝ) : iteratedDeriv 2 (fun xb ↦ ksHarm 1 1 (A₂ xb tbar) y t) xbar =
      ksHarm 1 1 (iteratedDeriv 2 (fun xb ↦ A₂ xb tbar) xbar) y t :=
    iteratedDeriv_ksHarm_param 2 1 1 y t (h2.of_le (by simp)) xbar
  have hcomb (k₂ : ℤ) (Z : ℂ) :
      -2 * (ksHarm 1 k₂ Z x t + 3 * ksHarm 1 k₂ ((Complex.I * ((1 : ℤ) : ℂ)) ^ 2 * Z) x t) =
        ksHarm 1 k₂ (4 * Z) x t := by
    have hsq : (Complex.I * ((1 : ℤ) : ℂ)) ^ 2 * Z = ((-1 : ℝ) : ℂ) * Z := by
      push_cast; linear_combination Z * Complex.I_sq
    rw [hsq, ksHarm_real_mul 1 k₂ (-1),
      show -2 * (ksHarm 1 k₂ Z x t + 3 * (-1 * ksHarm 1 k₂ Z x t)) =
        (4 : ℝ) * ksHarm 1 k₂ Z x t by ring,
      ← ksHarm_real_mul 1 k₂ 4]
    norm_cast
  ext j; fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, hd1, iteratedDeriv_ksHarm_x]
    exact hcomb (-1) _
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hd2,
      iteratedDeriv_ksHarm_x]
    exact hcomb 1 _

private lemma ks_qbar_expand {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂))
    (x t xbar tbar : ℝ) :
    deriv (fun yb : ℝ ↦
      (ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 0) ^ 2 +
        ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 0 *
          ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 1 +
        (ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 1) ^ 2) xbar =
      ksHarm 2 (-2) (deriv (fun yb ↦ A₁ yb tbar ^ 2) xbar) x t +
        ksHarm 2 0 (deriv (fun yb ↦ A₁ yb tbar * A₂ yb tbar) xbar) x t +
        ksHarm 2 2 (deriv (fun yb ↦ A₂ yb tbar ^ 2) xbar) x t +
        ksHarm 0 (-2) (deriv (fun yb ↦ A₁ yb tbar * starRingEnd ℂ (A₂ yb tbar)) xbar) x t +
        ksHarm 0 0 (deriv (fun yb ↦ A₁ yb tbar * starRingEnd ℂ (A₁ yb tbar) +
          A₂ yb tbar * starRingEnd ℂ (A₂ yb tbar)) xbar) x t := by
  have h1 : ContDiff ℝ ∞ (fun yb ↦ A₁ yb tbar) := hA₁.comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun yb ↦ A₂ yb tbar) := hA₂.comp (contDiff_id.prodMk contDiff_const)
  have h1c : ContDiff ℝ ∞ (fun yb ↦ starRingEnd ℂ (A₁ yb tbar)) :=
    Complex.conjCLE.contDiff.comp h1
  have h2c : ContDiff ℝ ∞ (fun yb ↦ starRingEnd ℂ (A₂ yb tbar)) :=
    Complex.conjCLE.contDiff.comp h2
  have hQ : ∀ yb : ℝ,
      (ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 0) ^ 2 +
        ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 0 *
          ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 1 +
        (ksPsi0 A₁ A₂ (ksCoord1 x) t (ksCoord1 yb) tbar 1) ^ 2 =
      (((ksHarm 2 (-2) (A₁ yb tbar ^ 2) x t + ksHarm 2 0 (A₁ yb tbar * A₂ yb tbar) x t) +
          ksHarm 2 2 (A₂ yb tbar ^ 2) x t) +
        ksHarm 0 (-2) (A₁ yb tbar * starRingEnd ℂ (A₂ yb tbar)) x t) +
        ksHarm 0 0 (A₁ yb tbar * starRingEnd ℂ (A₁ yb tbar) +
          A₂ yb tbar * starRingEnd ℂ (A₂ yb tbar)) x t := fun yb ↦ by
    rw [ksPsi0_eq_ksHarm]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ksCoord1_apply, sq]
    rw [ksHarm_mul, ksHarm_mul, ksHarm_mul]
    simp only [sub_self, show (1 : ℤ) + 1 = 2 from rfl, show (-1 : ℤ) + -1 = -2 from rfl,
      show (-1 : ℤ) + 1 = 0 from rfl, show (-1 : ℤ) - 1 = -2 from rfl, ksHarm_add]
    ring
  have hd_h (p₁ p₂ : ℤ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
      HasDerivAt (fun yb ↦ ksHarm p₁ p₂ (G yb) x t) (ksHarm p₁ p₂ (deriv G xbar) x t) xbar := by
    have hcd : ContDiff ℝ ∞ (fun yb ↦ ksHarm p₁ p₂ (G yb) x t) :=
      (((2 : ℝ) • Complex.reCLM).comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
        (ksExp p₁ p₂ x t)).restrictScalars ℝ)).contDiff.comp hG
    exact (hcd.differentiable (by simp) xbar).hasDerivAt.congr_deriv
      (by simpa [iteratedDeriv_one] using
        iteratedDeriv_ksHarm_param 1 p₁ p₂ x t (hG.of_le (by simp)) xbar)
  rw [funext hQ]
  exact ((((hd_h 2 (-2) (h1.pow 2)).fun_add (hd_h 2 0 (h1.mul h2))).fun_add
    (hd_h 2 2 (h2.pow 2))).fun_add (hd_h 0 (-2) (h1.mul h2c))).fun_add
    (hd_h 0 0 ((h1.mul h1c).add (h2.mul h2c))) |>.deriv

private lemma ks_qcross_expand (A₁ A₂ : ℝ → ℝ → ℂ) (x t xbar tbar : ℝ) :
    let a := A₁ xbar tbar
    let b := A₂ xbar tbar
    deriv (fun y : ℝ ↦
      2 * ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 *
          ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 +
        ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 *
          ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 +
        ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 *
          ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 +
        2 * ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 *
          ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1) x =
      ksHarm 1 (-1) (-ksGamma1 * (Complex.normSq a : ℂ) * a -
          ksGamma2 * a * (Complex.normSq b : ℂ)) x t +
      ksHarm 1 1 (-starRingEnd ℂ ksGamma1 * (Complex.normSq b : ℂ) * b -
          starRingEnd ℂ ksGamma2 * b * (Complex.normSq a : ℂ)) x t +
      ksHarm 1 3 (Complex.I * (2 * ksV4 + ksEta4) * (b ^ 2 * starRingEnd ℂ a)) x t +
      ksHarm 1 (-3) (Complex.I * (ksV2 + 2 * ksEta2) * (a ^ 2 * starRingEnd ℂ b)) x t +
      ksHarm 3 (-3) (3 * Complex.I * (2 * ksV2 + ksEta2) * a ^ 3) x t +
      ksHarm 3 (-1) (3 * Complex.I * ((2 * ksV3 + ksEta3) + (ksV2 + 2 * ksEta2)) *
          (a ^ 2 * b)) x t +
      ksHarm 3 1 (3 * Complex.I * ((2 * ksV4 + ksEta4) + (ksV3 + 2 * ksEta3)) *
          (a * b ^ 2)) x t +
      ksHarm 3 3 (3 * Complex.I * (ksV4 + 2 * ksEta4) * b ^ 3) x t := by
  intro a b
  let c1 : ℂ := (2 * ksV2 + ksEta2) * (Complex.normSq a : ℂ) * a +
    (ksV3 + 2 * ksEta3) * a * (Complex.normSq b : ℂ)
  let c2 : ℂ := (ksV4 + 2 * ksEta4) * (Complex.normSq b : ℂ) * b +
    (2 * ksV3 + ksEta3) * b * (Complex.normSq a : ℂ)
  let c3 : ℂ := (2 * ksV4 + ksEta4) * (b ^ 2 * starRingEnd ℂ a)
  let c4 : ℂ := (ksV2 + 2 * ksEta2) * (a ^ 2 * starRingEnd ℂ b)
  let c5 : ℂ := (2 * ksV2 + ksEta2) * a ^ 3
  let c6 : ℂ := ((2 * ksV3 + ksEta3) + (ksV2 + 2 * ksEta2)) * (a ^ 2 * b)
  let c7 : ℂ := ((2 * ksV4 + ksEta4) + (ksV3 + 2 * ksEta3)) * (a * b ^ 2)
  let c8 : ℂ := (ksV4 + 2 * ksEta4) * b ^ 3
  have hpoly : ∀ y : ℝ,
      2 * ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 *
          ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 +
        ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 *
          ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 +
        ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 0 *
          ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 +
        2 * ksPsi0 A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 *
          ksPsi1Quad A₁ A₂ (ksCoord1 y) t (ksCoord1 xbar) tbar 1 =
      ((((((ksHarm 1 (-1) c1 y t + ksHarm 1 1 c2 y t) + ksHarm 1 3 c3 y t) +
          ksHarm 1 (-3) c4 y t) + ksHarm 3 (-3) c5 y t) +
          ksHarm 3 (-1) c6 y t) + ksHarm 3 1 c7 y t) + ksHarm 3 3 c8 y t := fun y ↦ by
    rw [ksPsi0_eq_ksHarm]
    simp only [ksPsi1Quad_apply_zero, ksPsi1Quad_apply_one, ksCoord1_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul_sum (p₁ p₂ : ℤ) (w₁ w₂ : ℂ) :
        ksHarm p₁ p₂ (2 * w₁ + w₂) y t = 2 * ksHarm p₁ p₂ w₁ y t + ksHarm p₁ p₂ w₂ y t := by
      rw [ksHarm_add, show (2 : ℂ) * w₁ = ((2 : ℝ) : ℂ) * w₁ by norm_cast, ksHarm_real_mul]
    have hmul_sum' (p₁ p₂ : ℤ) (w₁ w₂ : ℂ) :
        ksHarm p₁ p₂ (w₁ + 2 * w₂) y t = ksHarm p₁ p₂ w₁ y t + 2 * ksHarm p₁ p₂ w₂ y t := by
      rw [ksHarm_add, show (2 : ℂ) * w₂ = ((2 : ℝ) : ℂ) * w₂ by norm_cast, ksHarm_real_mul]
    have hfactor :
        2 * ksHarm 1 (-1) a y t *
            (ksHarm 2 (-2) (ksV2 * a ^ 2) y t + ksHarm 2 0 (ksV3 * a * b) y t +
              ksHarm 2 2 (ksV4 * b ^ 2) y t) +
          ksHarm 1 (-1) a y t *
            (ksHarm 2 (-2) (ksEta2 * a ^ 2) y t + ksHarm 2 0 (ksEta3 * a * b) y t +
              ksHarm 2 2 (ksEta4 * b ^ 2) y t) +
          (ksHarm 2 (-2) (ksV2 * a ^ 2) y t + ksHarm 2 0 (ksV3 * a * b) y t +
            ksHarm 2 2 (ksV4 * b ^ 2) y t) * ksHarm 1 1 b y t +
          2 * ksHarm 1 1 b y t *
            (ksHarm 2 (-2) (ksEta2 * a ^ 2) y t + ksHarm 2 0 (ksEta3 * a * b) y t +
              ksHarm 2 2 (ksEta4 * b ^ 2) y t) =
        ksHarm 2 (-2) ((2 * ksV2 + ksEta2) * a ^ 2) y t * ksHarm 1 (-1) a y t +
        ksHarm 2 0 ((2 * ksV3 + ksEta3) * a * b) y t * ksHarm 1 (-1) a y t +
        ksHarm 2 2 ((2 * ksV4 + ksEta4) * b ^ 2) y t * ksHarm 1 (-1) a y t +
        ksHarm 2 (-2) ((ksV2 + 2 * ksEta2) * a ^ 2) y t * ksHarm 1 1 b y t +
        ksHarm 2 0 ((ksV3 + 2 * ksEta3) * a * b) y t * ksHarm 1 1 b y t +
        ksHarm 2 2 ((ksV4 + 2 * ksEta4) * b ^ 2) y t * ksHarm 1 1 b y t := by
      rw [show (2 * ksV2 + ksEta2) * a ^ 2 = 2 * (ksV2 * a ^ 2) + ksEta2 * a ^ 2 by ring,
        show (2 * ksV3 + ksEta3) * a * b = 2 * (ksV3 * a * b) + ksEta3 * a * b by ring,
        show (2 * ksV4 + ksEta4) * b ^ 2 = 2 * (ksV4 * b ^ 2) + ksEta4 * b ^ 2 by ring,
        show (ksV2 + 2 * ksEta2) * a ^ 2 = ksV2 * a ^ 2 + 2 * (ksEta2 * a ^ 2) by ring,
        show (ksV3 + 2 * ksEta3) * a * b = ksV3 * a * b + 2 * (ksEta3 * a * b) by ring,
        show (ksV4 + 2 * ksEta4) * b ^ 2 = ksV4 * b ^ 2 + 2 * (ksEta4 * b ^ 2) by ring,
        hmul_sum, hmul_sum, hmul_sum, hmul_sum', hmul_sum', hmul_sum']; ring
    rw [hfactor, ksHarm_mul, ksHarm_mul, ksHarm_mul, ksHarm_mul, ksHarm_mul, ksHarm_mul]
    simp only [show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
      show (-2 : ℤ) + -1 = -3 from rfl, show (-2 : ℤ) - -1 = -1 from rfl,
      show (0 : ℤ) + -1 = -1 from rfl, show (0 : ℤ) - -1 = 1 from rfl,
      show (2 : ℤ) + -1 = 1 from rfl, show (2 : ℤ) - -1 = 3 from rfl,
      show (-2 : ℤ) + 1 = -1 from rfl, show (-2 : ℤ) - 1 = -3 from rfl,
      show (0 : ℤ) + 1 = 1 from rfl, show (0 : ℤ) - 1 = -1 from rfl]
    have ha2 : a ^ 2 * starRingEnd ℂ a = (Complex.normSq a : ℂ) * a := by
      rw [← Complex.mul_conj]; ring
    have hb2 : b ^ 2 * starRingEnd ℂ b = (Complex.normSq b : ℂ) * b := by
      rw [← Complex.mul_conj]; ring
    have hab_a : a * b * starRingEnd ℂ a = b * (Complex.normSq a : ℂ) := by
      rw [← Complex.mul_conj]; ring
    have hab_b : a * b * starRingEnd ℂ b = a * (Complex.normSq b : ℂ) := by
      rw [← Complex.mul_conj]; ring
    dsimp only [c1, c2, c3, c4, c5, c6, c7, c8]
    rw [show (2 * ksV2 + ksEta2) * a ^ 2 * starRingEnd ℂ a =
          (2 * ksV2 + ksEta2) * (Complex.normSq a : ℂ) * a by
            calc _ = (2 * ksV2 + ksEta2) * (a ^ 2 * starRingEnd ℂ a) := by ring
              _ = _ := by rw [ha2]; ring,
      show (ksV3 + 2 * ksEta3) * a * b * starRingEnd ℂ b =
          (ksV3 + 2 * ksEta3) * a * (Complex.normSq b : ℂ) by
            calc _ = (ksV3 + 2 * ksEta3) * (a * b * starRingEnd ℂ b) := by ring
              _ = _ := by rw [hab_b]; ring,
      show (ksV4 + 2 * ksEta4) * b ^ 2 * starRingEnd ℂ b =
          (ksV4 + 2 * ksEta4) * (Complex.normSq b : ℂ) * b by
            calc _ = (ksV4 + 2 * ksEta4) * (b ^ 2 * starRingEnd ℂ b) := by ring
              _ = _ := by rw [hb2]; ring,
      show (2 * ksV3 + ksEta3) * a * b * starRingEnd ℂ a =
          (2 * ksV3 + ksEta3) * b * (Complex.normSq a : ℂ) by
            calc _ = (2 * ksV3 + ksEta3) * (a * b * starRingEnd ℂ a) := by ring
              _ = _ := by rw [hab_a]; ring,
      show (2 * ksV2 + ksEta2) * a ^ 2 * a = (2 * ksV2 + ksEta2) * a ^ 3 by ring,
      show (2 * ksV3 + ksEta3) * a * b * a = (2 * ksV3 + ksEta3) * (a ^ 2 * b) by ring,
      show (ksV2 + 2 * ksEta2) * a ^ 2 * b = (ksV2 + 2 * ksEta2) * (a ^ 2 * b) by ring,
      show (2 * ksV4 + ksEta4) * b ^ 2 * a = (2 * ksV4 + ksEta4) * (a * b ^ 2) by ring,
      show (ksV3 + 2 * ksEta3) * a * b * b = (ksV3 + 2 * ksEta3) * (a * b ^ 2) by ring,
      show (ksV4 + 2 * ksEta4) * b ^ 2 * b = (ksV4 + 2 * ksEta4) * b ^ 3 by ring,
      show (2 * ksV4 + ksEta4) * b ^ 2 * starRingEnd ℂ a =
        (2 * ksV4 + ksEta4) * (b ^ 2 * starRingEnd ℂ a) by ring,
      show (ksV2 + 2 * ksEta2) * a ^ 2 * starRingEnd ℂ b =
        (ksV2 + 2 * ksEta2) * (a ^ 2 * starRingEnd ℂ b) by ring]
    simp only [ksHarm_add, add_mul]; ring
  rw [funext hpoly]
  have hd := ((((((ksHarm_fast_hasDerivAt_x 1 (-1) c1 x t).fun_add
    (ksHarm_fast_hasDerivAt_x 1 1 c2 x t)).fun_add
    (ksHarm_fast_hasDerivAt_x 1 3 c3 x t)).fun_add
    (ksHarm_fast_hasDerivAt_x 1 (-3) c4 x t)).fun_add
    (ksHarm_fast_hasDerivAt_x 3 (-3) c5 x t)).fun_add
    (ksHarm_fast_hasDerivAt_x 3 (-1) c6 x t)).fun_add
    (ksHarm_fast_hasDerivAt_x 3 1 c7 x t) |>.fun_add (ksHarm_fast_hasDerivAt_x 3 3 c8 x t)
  rw [hd.deriv]
  rw [show Complex.I * ((1 : ℤ) : ℂ) * c1 = -ksGamma1 * (Complex.normSq a : ℂ) * a -
        ksGamma2 * a * (Complex.normSq b : ℂ) by
          dsimp only [c1]; rw [ksGamma1_def, ksGamma2_def]; push_cast; ring,
    show Complex.I * ((1 : ℤ) : ℂ) * c2 = -starRingEnd ℂ ksGamma1 * (Complex.normSq b : ℂ) * b -
        starRingEnd ℂ ksGamma2 * b * (Complex.normSq a : ℂ) by
          dsimp only [c2]; rw [← ksGamma1_conj_eq, ← ksGamma2_conj_eq]; push_cast; ring,
    show Complex.I * ((1 : ℤ) : ℂ) * c3 = Complex.I * (2 * ksV4 + ksEta4) *
        (b ^ 2 * starRingEnd ℂ a) by dsimp only [c3]; push_cast; ring,
    show Complex.I * ((1 : ℤ) : ℂ) * c4 = Complex.I * (ksV2 + 2 * ksEta2) *
        (a ^ 2 * starRingEnd ℂ b) by dsimp only [c4]; push_cast; ring,
    show Complex.I * ((3 : ℤ) : ℂ) * c5 = 3 * Complex.I * (2 * ksV2 + ksEta2) * a ^ 3 by
      dsimp only [c5]; push_cast; ring,
    show Complex.I * ((3 : ℤ) : ℂ) * c6 = 3 * Complex.I *
        ((2 * ksV3 + ksEta3) + (ksV2 + 2 * ksEta2)) * (a ^ 2 * b) by
      dsimp only [c6]; push_cast; ring,
    show Complex.I * ((3 : ℤ) : ℂ) * c7 = 3 * Complex.I *
        ((2 * ksV4 + ksEta4) + (ksV3 + 2 * ksEta3)) * (a * b ^ 2) by
      dsimp only [c7]; push_cast; ring,
    show Complex.I * ((3 : ℤ) : ℂ) * c8 = 3 * Complex.I * (ksV4 + 2 * ksEta4) * b ^ 3 by
      dsimp only [c8]; push_cast; ring]

private lemma ksNonlin2_apply_local (μbar : ℝ → ℝ) (ψ₀ ψ₁ : TwoScaleField 1 1 2)
    (x : TauCeti.CoordinateSpace 1) (t : ℝ) (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksNonlin2 μbar ψ₀ ψ₁ x t xbar tbar =
      let qbar := deriv (fun yb : ℝ ↦
        (ψ₀ x t (ksCoord1 yb) tbar 0) ^ 2 +
          ψ₀ x t (ksCoord1 yb) tbar 0 * ψ₀ x t (ksCoord1 yb) tbar 1 +
          (ψ₀ x t (ksCoord1 yb) tbar 1) ^ 2) (xbar 0)
      let qcross := deriv (fun y : ℝ ↦
        2 * ψ₀ (ksCoord1 y) t xbar tbar 0 * ψ₁ (ksCoord1 y) t xbar tbar 0 +
          ψ₀ (ksCoord1 y) t xbar tbar 0 * ψ₁ (ksCoord1 y) t xbar tbar 1 +
          ψ₁ (ksCoord1 y) t xbar tbar 0 * ψ₀ (ksCoord1 y) t xbar tbar 1 +
          2 * ψ₀ (ksCoord1 y) t xbar tbar 1 * ψ₁ (ksCoord1 y) t xbar tbar 1) (x 0)
      ![μbar tbar * ψ₀ x t xbar tbar 0 + qbar + qcross,
        μbar tbar * ψ₀ x t xbar tbar 1 + qbar + qcross] := rfl

private lemma ksFourierCoeff2D_composite_eq {μbar inv_r_dr : ℝ → ℝ} {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂))
    (xbar tbar : ℝ) :
    ksFourierCoeff2D 1 (-1) (fun x t ↦
        ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 0) =
      -deriv (fun s ↦ A₁ xbar s) tbar - deriv (fun y ↦ A₁ y tbar) xbar +
        4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₁ xbar tbar -
        ksGamma1 * (Complex.normSq (A₁ xbar tbar) : ℂ) * A₁ xbar tbar -
        ksGamma2 * A₁ xbar tbar * (Complex.normSq (A₂ xbar tbar) : ℂ) ∧
    ksFourierCoeff2D 1 1 (fun x t ↦
        ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 1) =
      -deriv (fun s ↦ A₂ xbar s) tbar + deriv (fun y ↦ A₂ y tbar) xbar +
        4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₂ xbar tbar -
        starRingEnd ℂ ksGamma1 * (Complex.normSq (A₂ xbar tbar) : ℂ) * A₂ xbar tbar -
        starRingEnd ℂ ksGamma2 * A₂ xbar tbar * (Complex.normSq (A₁ xbar tbar) : ℂ) := by
  set a := A₁ xbar tbar; set b := A₂ xbar tbar
  let R₁ : ℂ := -deriv (fun s ↦ A₁ xbar s) tbar - deriv (fun y ↦ A₁ y tbar) xbar +
    4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar + ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * a -
    ksGamma1 * (Complex.normSq a : ℂ) * a - ksGamma2 * a * (Complex.normSq b : ℂ)
  let R₂ : ℂ := -deriv (fun s ↦ A₂ xbar s) tbar + deriv (fun y ↦ A₂ y tbar) xbar +
    4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar + ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * b -
    starRingEnd ℂ ksGamma1 * (Complex.normSq b : ℂ) * b -
    starRingEnd ℂ ksGamma2 * b * (Complex.normSq a : ℂ)
  let p₁ : Fin 13 → ℤ := ![1, 1, 1, 1, 3, 3, 3, 3, 2, 2, 2, 0, 0]
  let p₂ : Fin 13 → ℤ := ![-1, 1, 3, -3, -3, -1, 1, 3, -2, 0, 2, -2, 0]
  let tail : Fin 11 → ℂ := ![
    Complex.I * (2 * ksV4 + ksEta4) * (b ^ 2 * starRingEnd ℂ a),
    Complex.I * (ksV2 + 2 * ksEta2) * (a ^ 2 * starRingEnd ℂ b),
    3 * Complex.I * (2 * ksV2 + ksEta2) * a ^ 3,
    3 * Complex.I * ((2 * ksV3 + ksEta3) + (ksV2 + 2 * ksEta2)) * (a ^ 2 * b),
    3 * Complex.I * ((2 * ksV4 + ksEta4) + (ksV3 + 2 * ksEta3)) * (a * b ^ 2),
    3 * Complex.I * (ksV4 + 2 * ksEta4) * b ^ 3,
    deriv (fun yb ↦ A₁ yb tbar ^ 2) xbar,
    deriv (fun yb ↦ A₁ yb tbar * A₂ yb tbar) xbar,
    deriv (fun yb ↦ A₂ yb tbar ^ 2) xbar,
    deriv (fun yb ↦ A₁ yb tbar * starRingEnd ℂ (A₂ yb tbar)) xbar,
    deriv (fun yb ↦ A₁ yb tbar * starRingEnd ℂ (A₁ yb tbar) +
      A₂ yb tbar * starRingEnd ℂ (A₂ yb tbar)) xbar]
  let mkZ (z0 z1 : ℂ) : Fin 13 → ℂ := Matrix.vecCons z0 (Matrix.vecCons z1 tail)
  let Z1 := mkZ R₁ (-starRingEnd ℂ ksGamma1 * (Complex.normSq b : ℂ) * b -
      starRingEnd ℂ ksGamma2 * b * (Complex.normSq a : ℂ))
  let Z2 := mkZ (-ksGamma1 * (Complex.normSq a : ℂ) * a -
      ksGamma2 * a * (Complex.normSq b : ℂ)) R₂
  have hp1_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 13)), 0 ≤ p₁ i := fun i _ ↦ by
    fin_cases i <;> decide
  have hcombine (k₂ : ℤ) (dt dx d2 w cub : ℂ) (x t : ℝ) :
      ksHarm 1 k₂ (-dt + dx + d2 + ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * w + cub) x t =
      -(ksHarm 1 k₂ dt x t + inv_r_dr tbar * ksHarm 1 k₂ w x t) + ksHarm 1 k₂ d2 x t +
        μbar tbar * ksHarm 1 k₂ w x t + ksHarm 1 k₂ cub x t + ksHarm 1 k₂ dx x t := by
    have hneg : ksHarm 1 k₂ (-dt) x t = -ksHarm 1 k₂ dt x t := by
      simpa using ksHarm_real_mul 1 k₂ (-1) dt x t
    rw [ksHarm_add, ksHarm_add, ksHarm_add, ksHarm_add, hneg, ksHarm_real_mul]; ring
  have hsum_eq1 : (fun x t ↦
      ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 0) =
      fun x t ↦ ∑ i : Fin 13, ksHarm (p₁ i) (p₂ i) (Z1 i) x t := by
    funext x t
    rw [ksOrder2CompositeRHS_apply, ksOrder2RHS_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ks_deriv_tbar_ksPsi0 hA₁ hA₂, ks_L1_ksPsi0 hA₁ hA₂, ks_L2_ksPsi0 hA₁ hA₂,
      ksNonlin2_apply_local]
    dsimp only
    rw [ksPsi0_eq_ksHarm, ks_qbar_expand hA₁ hA₂, ks_qcross_expand A₁ A₂]
    simp only [Fin.isValue, Matrix.cons_val_zero, ksCoord1_apply]
    rw [Fin.sum_univ_def]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.isValue, add_zero, p₁, p₂, Z1, mkZ, tail,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hR1 := hcombine (-1) (deriv (fun s ↦ A₁ xbar s) tbar) (-deriv (fun y ↦ A₁ y tbar) xbar)
      (4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar) a
      (-ksGamma1 * (Complex.normSq a : ℂ) * a - ksGamma2 * a * (Complex.normSq b : ℂ)) x t
    rw [show R₁ = -deriv (fun s ↦ A₁ xbar s) tbar + (-deriv (fun y ↦ A₁ y tbar) xbar) +
        4 * iteratedDeriv 2 (fun y ↦ A₁ y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * a +
        (-ksGamma1 * (Complex.normSq a : ℂ) * a - ksGamma2 * a * (Complex.normSq b : ℂ)) by
          dsimp only [R₁]; ring, hR1]; ring
  have hsum_eq2 : (fun x t ↦
      ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 1) =
      fun x t ↦ ∑ i : Fin 13, ksHarm (p₁ i) (p₂ i) (Z2 i) x t := by
    funext x t
    rw [ksOrder2CompositeRHS_apply, ksOrder2RHS_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ks_deriv_tbar_ksPsi0 hA₁ hA₂, ks_L1_ksPsi0 hA₁ hA₂, ks_L2_ksPsi0 hA₁ hA₂,
      ksNonlin2_apply_local]
    dsimp only
    rw [ksPsi0_eq_ksHarm, ks_qbar_expand hA₁ hA₂, ks_qcross_expand A₁ A₂]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ksCoord1_apply]
    rw [Fin.sum_univ_def]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.isValue, add_zero, p₁, p₂, Z2, mkZ, tail,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hR2 := hcombine 1 (deriv (fun s ↦ A₂ xbar s) tbar) (deriv (fun y ↦ A₂ y tbar) xbar)
      (4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar) b
      (-starRingEnd ℂ ksGamma1 * (Complex.normSq b : ℂ) * b -
        starRingEnd ℂ ksGamma2 * b * (Complex.normSq a : ℂ)) x t
    rw [show R₂ = -deriv (fun s ↦ A₂ xbar s) tbar + deriv (fun y ↦ A₂ y tbar) xbar +
        4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * b +
        (-starRingEnd ℂ ksGamma1 * (Complex.normSq b : ℂ) * b -
          starRingEnd ℂ ksGamma2 * b * (Complex.normSq a : ℂ)) by dsimp only [R₂]; ring, hR2]; ring
  refine ⟨?_, ?_⟩
  · rw [hsum_eq1, ksFourierCoeff2D_sum_ksHarm Finset.univ p₁ p₂ hp1_nonneg (-1) Z1,
      Finset.sum_eq_single (0 : Fin 13)]
    · rfl
    · intro i _ hi
      fin_cases i
      · exact (hi rfl).elim
      all_goals rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [hsum_eq2, ksFourierCoeff2D_sum_ksHarm Finset.univ p₁ p₂ hp1_nonneg 1 Z2,
      Finset.sum_eq_single (1 : Fin 13)]
    · rfl
    · intro i _ hi
      fin_cases i
      · rfl
      · exact (hi rfl).elim
      all_goals rfl
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- For smooth modulation envelopes `A₁, A₂`, the `(1, -1)` and `(1, 1)` two-dimensional Fourier
solvability conditions applied to the composite forcing `B^(2) + L^(1) ψ^(0)` (which combines the
`O(r)` convective drift `L^(1) ψ^(0)` supplying `∓ ∂_{x̄} A_j` with the `O(r^2)` forcing `B^(2)`)
hold if and only if `(A₁, A₂)` satisfies `IsKSCompositeModulation μbar inv_r_dr A₁ A₂` (with
`(conj γ₁, conj γ₂)` in the second equation). -/
theorem thm_modulation_equations_ks_composite {μbar inv_r_dr : ℝ → ℝ} {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂)) :
    (∀ xbar tbar,
        ksFourierCoeff2D 1 (-1) (fun x t ↦
          ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 0) = 0 ∧
        ksFourierCoeff2D 1 1 (fun x t ↦
          ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 1) = 0) ↔
      IsKSCompositeModulation μbar inv_r_dr A₁ A₂ := by
  rw [isKSCompositeModulation_iff]
  refine ⟨fun h ↦ ⟨hA₁, hA₂, fun xbar tbar ↦ ?_⟩, fun ⟨_, _, h⟩ xbar tbar ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h xbar tbar
    obtain ⟨hc1, hc2⟩ := ksFourierCoeff2D_composite_eq (μbar := μbar) (inv_r_dr := inv_r_dr)
      hA₁ hA₂ xbar tbar
    rw [hc1] at h1; rw [hc2] at h2
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · obtain ⟨heq1, heq2⟩ := h xbar tbar
    obtain ⟨hc1, hc2⟩ := ksFourierCoeff2D_composite_eq (μbar := μbar) (inv_r_dr := inv_r_dr)
      hA₁ hA₂ xbar tbar
    rw [hc1, hc2, heq1, heq2]
    exact ⟨by ring, by ring⟩

/-- Conjugation-asymmetry witness: whenever `A₂(x̄, t̄) ≠ 0` and `A₁(x̄, t̄) = 0`, the exact
`(1, 1)` Fourier solvability condition `ksFourierCoeff2D 1 1 (ksOrder2CompositeRHS ... 1) = 0`
contradicts the unconjugated `γ₁` equation for `A₂`. -/
theorem not_unconjugated_ks_eq2 {μbar inv_r_dr : ℝ → ℝ} {A₁ A₂ : ℝ → ℝ → ℂ}
    (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁)) (hA₂ : ContDiff ℝ ∞ (Function.uncurry A₂))
    {xbar tbar : ℝ} (hA1_zero : A₁ xbar tbar = 0) (hA2_ne : A₂ xbar tbar ≠ 0)
    (hsolv : ksFourierCoeff2D 1 1 (fun x t ↦
      ksOrder2CompositeRHS μbar inv_r_dr A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar 1) = 0) :
    deriv (fun s ↦ A₂ xbar s) tbar ≠
      deriv (fun y ↦ A₂ y tbar) xbar + 4 * iteratedDeriv 2 (fun y ↦ A₂ y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A₂ xbar tbar -
        ksGamma1 * (Complex.normSq (A₂ xbar tbar) : ℂ) * A₂ xbar tbar -
        ksGamma2 * A₂ xbar tbar * (Complex.normSq (A₁ xbar tbar) : ℂ) := by
  intro hbad
  have hc2 := (ksFourierCoeff2D_composite_eq (μbar := μbar) (inv_r_dr := inv_r_dr)
    hA₁ hA₂ xbar tbar).2
  rw [hc2, hbad, hA1_zero] at hsolv
  simp only [map_zero, Complex.ofReal_zero, mul_zero, sub_zero] at hsolv
  have hfac : (ksGamma1 - starRingEnd ℂ ksGamma1) *
      ((Complex.normSq (A₂ xbar tbar) : ℂ) * A₂ xbar tbar) = 0 := by
    linear_combination hsolv
  have hnsq_ne : (Complex.normSq (A₂ xbar tbar) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hA2_ne).ne'
  exact ksGamma1_ne_conj (sub_eq_zero.mp
    ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hnsq_ne hA2_ne)))

private lemma ks_comoving_deriv_tbar {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (s : ℝ) (xbar tbar : ℝ) :
    deriv (fun τ ↦ F (xbar + s * τ) τ) tbar =
      (s : ℂ) * deriv (fun y ↦ F y tbar) (xbar + s * tbar) +
        deriv (fun τ ↦ F (xbar + s * tbar) τ) tbar := by
  have hd : DifferentiableAt ℝ (Function.uncurry F) (xbar + s * tbar, tbar) :=
    (hF.differentiable (by simp)) _
  have hγ : HasDerivAt (fun τ : ℝ ↦ (xbar + s * τ, τ)) (s, (1 : ℝ)) tbar := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ xbar + s * τ) s tbar := by
      simpa using ((hasDerivAt_id tbar).const_mul s).const_add xbar
    exact h1.prodMk (hasDerivAt_id tbar)
  have hcomp : HasDerivAt (fun τ ↦ F (xbar + s * τ) τ)
      (fderiv ℝ (Function.uncurry F) (xbar + s * tbar, tbar) (s, (1 : ℝ))) tbar := by
    have hc := (HasFDerivAt.comp (f := fun τ : ℝ ↦ (xbar + s * τ, τ)) tbar hd.hasFDerivAt
      hγ.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using hc
  have hx : HasDerivAt (fun y : ℝ ↦ F y tbar)
      (fderiv ℝ (Function.uncurry F) (xbar + s * tbar, tbar) ((1 : ℝ), (0 : ℝ)))
      (xbar + s * tbar) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y, tbar)) ((1 : ℝ), (0 : ℝ)) (xbar + s * tbar) :=
      (hasDerivAt_id (xbar + s * tbar)).prodMk (hasDerivAt_const (xbar + s * tbar) tbar)
    have hc := (HasFDerivAt.comp (f := fun y : ℝ ↦ (y, tbar)) (xbar + s * tbar) hd.hasFDerivAt
      h1.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using hc
  have ht : HasDerivAt (fun τ : ℝ ↦ F (xbar + s * tbar) τ)
      (fderiv ℝ (Function.uncurry F) (xbar + s * tbar, tbar) ((0 : ℝ), (1 : ℝ))) tbar := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (xbar + s * tbar, τ)) ((0 : ℝ), (1 : ℝ)) tbar :=
      (hasDerivAt_const tbar (xbar + s * tbar)).prodMk (hasDerivAt_id tbar)
    have hc := (HasFDerivAt.comp (f := fun τ : ℝ ↦ (xbar + s * tbar, τ)) tbar hd.hasFDerivAt
      h1.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using hc
  have hvec : (s, (1 : ℝ)) = s • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hcomp.deriv, hvec, map_add, map_smul, ← hx.deriv, ← ht.deriv]
  simp [Complex.real_smul]

/-- Under the co-moving wave-train transformation `A₁(x̄, t̄) = A_L(x̄ - t̄, t̄)` and
`A₂(x̄, t̄) = A_R(x̄ + t̄, t̄)` (`x̄_L = x̄ - t̄`, `x̄_R = x̄ + t̄`), the composite system
`IsKSCompositeModulation` is equivalent to `IsKSComovingModulation`. -/
theorem thm_modulation_equations_ks_comoving (μbar inv_r_dr : ℝ → ℝ) (AL AR : ℝ → ℝ → ℂ) :
    IsKSCompositeModulation μbar inv_r_dr (fun xbar tbar ↦ AL (xbar - tbar) tbar)
        (fun xbar tbar ↦ AR (xbar + tbar) tbar) ↔
      IsKSComovingModulation μbar inv_r_dr AL AR := by
  have hsmooth_iff :
      (ContDiff ℝ ∞ (Function.uncurry fun xbar tbar ↦ AL (xbar - tbar) tbar) ∧
        ContDiff ℝ ∞ (Function.uncurry fun xbar tbar ↦ AR (xbar + tbar) tbar)) ↔
      (ContDiff ℝ ∞ (Function.uncurry AL) ∧ ContDiff ℝ ∞ (Function.uncurry AR)) := by
    refine ⟨fun ⟨hL, hR⟩ ↦ ⟨?_, ?_⟩, fun ⟨hL, hR⟩ ↦ ⟨?_, ?_⟩⟩
    · have heq : Function.uncurry AL =
          (Function.uncurry fun xbar tbar ↦ AL (xbar - tbar) tbar) ∘
            fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2) := by ext ⟨x, t⟩; simp
      rw [heq]; exact hL.comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)
    · have heq : Function.uncurry AR =
          (Function.uncurry fun xbar tbar ↦ AR (xbar + tbar) tbar) ∘
            fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2) := by ext ⟨x, t⟩; simp
      rw [heq]; exact hR.comp ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)
    · exact hL.comp ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)
    · exact hR.comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)
  have hderivs (hLs : ContDiff ℝ ∞ (Function.uncurry AL))
      (hRs : ContDiff ℝ ∞ (Function.uncurry AR)) (xbar tbar : ℝ) :
      (deriv (fun s ↦ AL (xbar - s) s) tbar =
          -deriv (fun y ↦ AL y tbar) (xbar - tbar) + deriv (fun s ↦ AL (xbar - tbar) s) tbar) ∧
      (deriv (fun s ↦ AR (xbar + s) s) tbar =
          deriv (fun y ↦ AR y tbar) (xbar + tbar) + deriv (fun s ↦ AR (xbar + tbar) s) tbar) ∧
      (deriv (fun y ↦ AL (y - tbar) tbar) xbar = deriv (fun y ↦ AL y tbar) (xbar - tbar)) ∧
      (deriv (fun y ↦ AR (y + tbar) tbar) xbar = deriv (fun y ↦ AR y tbar) (xbar + tbar)) ∧
      (iteratedDeriv 2 (fun y ↦ AL (y - tbar) tbar) xbar =
          iteratedDeriv 2 (fun y ↦ AL y tbar) (xbar - tbar)) ∧
      (iteratedDeriv 2 (fun y ↦ AR (y + tbar) tbar) xbar =
          iteratedDeriv 2 (fun y ↦ AR y tbar) (xbar + tbar)) := by
    refine ⟨by simpa [sub_eq_add_neg, neg_one_mul] using ks_comoving_deriv_tbar hLs (-1) xbar tbar,
      by simpa [one_mul] using ks_comoving_deriv_tbar hRs 1 xbar tbar,
      by simpa [sub_eq_add_neg, iteratedDeriv_one] using
        congrFun (iteratedDeriv_comp_add_const 1 (fun y ↦ AL y tbar) (-tbar)) xbar,
      by simpa [iteratedDeriv_one] using
        congrFun (iteratedDeriv_comp_add_const 1 (fun y ↦ AR y tbar) tbar) xbar,
      by simpa [sub_eq_add_neg] using
        congrFun (iteratedDeriv_comp_add_const 2 (fun y ↦ AL y tbar) (-tbar)) xbar,
      congrFun (iteratedDeriv_comp_add_const 2 (fun y ↦ AR y tbar) tbar) xbar⟩
  rw [isKSCompositeModulation_iff, isKSComovingModulation_iff]
  refine ⟨fun ⟨h1s, h2s, heq⟩ ↦ ?_, fun ⟨hLs, hRs, heq⟩ ↦ ?_⟩
  · obtain ⟨hLs, hRs⟩ := hsmooth_iff.mp ⟨h1s, h2s⟩
    refine ⟨hLs, hRs, fun xbar tbar ↦ ?_⟩
    obtain ⟨hE1, hE2⟩ := heq xbar tbar
    obtain ⟨hdtL, hdtR, hdxL, hdxR, hd2L, hd2R⟩ := hderivs hLs hRs xbar tbar
    rw [hdtL, hdxL, hd2L] at hE1; rw [hdtR, hdxR, hd2R] at hE2
    exact ⟨by linear_combination hE1, by linear_combination hE2⟩
  · obtain ⟨h1s, h2s⟩ := hsmooth_iff.mpr ⟨hLs, hRs⟩
    refine ⟨h1s, h2s, fun xbar tbar ↦ ?_⟩
    obtain ⟨hEL, hER⟩ := heq xbar tbar
    obtain ⟨hdtL, hdtR, hdxL, hdxR, hd2L, hd2R⟩ := hderivs hLs hRs xbar tbar
    rw [hdtL, hdxL, hd2L, hEL]; rw [hdtR, hdxR, hd2R, hER]
    exact ⟨by ring, by ring⟩

/-- Single-wave invariant subspace `A_R = 0`: `IsKSComovingModulation` reduces to a single complex
Ginzburg--Landau equation for `A_L` with cubic coefficient `ksGamma1`. -/
theorem isKSComovingModulation_left_only (μbar inv_r_dr : ℝ → ℝ) (AL : ℝ → ℝ → ℂ) :
    IsKSComovingModulation μbar inv_r_dr AL (fun _ _ ↦ 0) ↔
      ContDiff ℝ ∞ (Function.uncurry AL) ∧
        ∀ xL tbar, deriv (fun s ↦ AL xL s) tbar =
          4 * iteratedDeriv 2 (fun y ↦ AL y tbar) xL +
            ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * AL xL tbar -
            ksGamma1 * (Complex.normSq (AL xL tbar) : ℂ) * AL xL tbar := by
  rw [isKSComovingModulation_iff]
  refine ⟨fun ⟨hL, _, heq⟩ ↦ ⟨hL, fun xL tbar ↦ ?_⟩, fun ⟨hL, heq⟩ ↦ ⟨hL, contDiff_const, ?_⟩⟩
  · simpa [add_sub_cancel_right] using (heq (xL + tbar) tbar).1
  · intro xbar tbar; exact ⟨by simpa using heq (xbar - tbar) tbar, by simp⟩

/-- Single-wave invariant subspace `A_L = 0`: `IsKSComovingModulation` reduces to a single complex
Ginzburg--Landau equation for `A_R` with cubic coefficient `conj ksGamma1`. -/
theorem isKSComovingModulation_right_only (μbar inv_r_dr : ℝ → ℝ) (AR : ℝ → ℝ → ℂ) :
    IsKSComovingModulation μbar inv_r_dr (fun _ _ ↦ 0) AR ↔
      ContDiff ℝ ∞ (Function.uncurry AR) ∧
        ∀ xR tbar, deriv (fun s ↦ AR xR s) tbar =
          4 * iteratedDeriv 2 (fun y ↦ AR y tbar) xR +
            ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * AR xR tbar -
            starRingEnd ℂ ksGamma1 * (Complex.normSq (AR xR tbar) : ℂ) * AR xR tbar := by
  rw [isKSComovingModulation_iff]
  refine ⟨fun ⟨_, hR, heq⟩ ↦ ⟨hR, fun xR tbar ↦ ?_⟩, fun ⟨hR, heq⟩ ↦ ⟨contDiff_const, hR, ?_⟩⟩
  · simpa [sub_add_cancel] using (heq (xR - tbar) tbar).2
  · intro xbar tbar; exact ⟨by simp, by simpa using heq (xbar + tbar) tbar⟩

end ModulationTheorem

/-! ### Chart Specializations (`K₁`, `K₂`, `K₃`), Spectral Gap, and Non-Vacuity -/

section ChartsAndSpectralGap

/-- Entry chart `K₁` (`μ̄ = -1`, `β = 2`) specialization of `IsKSComovingModulation`, with exact
conjugated cubic coefficients in the right-moving equation. -/
theorem ksComoving_chartK1 {r₀ ε₀ : ℝ} (hr₀ : 0 < r₀) {AL AR : ℝ → ℝ → ℂ}
    (hmod : IsKSComovingModulation (fun _ ↦ -1)
      (fun t₁ ↦ (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁) AL AR)
    {x₁ t₁ : ℝ} (hpos : 0 < 2 - 4 * ε₀ * t₁) :
    deriv (fun s ↦ AL (x₁ - t₁) s) t₁ =
        4 * iteratedDeriv 2 (fun y ↦ AL y t₁) (x₁ - t₁) +
          ((-1 + eps1Sol 2 ε₀ t₁ / 2 : ℝ) : ℂ) * AL (x₁ - t₁) t₁ -
          ksGamma1 * (Complex.normSq (AL (x₁ - t₁) t₁) : ℂ) * AL (x₁ - t₁) t₁ -
          ksGamma2 * AL (x₁ - t₁) t₁ * (Complex.normSq (AR (x₁ + t₁) t₁) : ℂ) ∧
      deriv (fun s ↦ AR (x₁ + t₁) s) t₁ =
        4 * iteratedDeriv 2 (fun y ↦ AR y t₁) (x₁ + t₁) +
          ((-1 + eps1Sol 2 ε₀ t₁ / 2 : ℝ) : ℂ) * AR (x₁ + t₁) t₁ -
          starRingEnd ℂ ksGamma1 * (Complex.normSq (AR (x₁ + t₁) t₁) : ℂ) * AR (x₁ + t₁) t₁ -
          starRingEnd ℂ ksGamma2 * AR (x₁ + t₁) t₁ * (Complex.normSq (AL (x₁ - t₁) t₁) : ℂ) := by
  have hpos' : 0 < 2 - (2 + (2 : ℕ) : ℝ) * ε₀ * t₁ := by push_cast; linarith
  have hdrift : (-1 : ℝ) - (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁ =
      -1 + eps1Sol 2 ε₀ t₁ / 2 := by
    rw [(hasDerivAt_r1Sol 2 r₀ ε₀ t₁ hpos').deriv, chartK1DriftCoeff_eq 2 hr₀ hpos',
      chartK1DriftCoeff_apply]
  obtain ⟨h1, h2⟩ := hmod.2.2 x₁ t₁
  rw [hdrift] at h1 h2; exact ⟨h1, h2⟩

/-- Rescaling chart `K₂` (`ε̄ = 1`, `ṙ₂ = 0`, `μ₂ = mu2Sol μ₀`) specialization of
`IsKSComovingModulation`. -/
theorem ksComoving_chartK2 (μ₀ : ℝ) (AL AR : ℝ → ℝ → ℂ) :
    IsKSComovingModulation (mu2Sol μ₀) (fun _ ↦ 0) AL AR ↔
      ContDiff ℝ ∞ (Function.uncurry AL) ∧ ContDiff ℝ ∞ (Function.uncurry AR) ∧
        ∀ x₂ t₂,
          deriv (fun s ↦ AL (x₂ - t₂) s) t₂ =
            4 * iteratedDeriv 2 (fun y ↦ AL y t₂) (x₂ - t₂) +
              (chartK2DriftCoeff μ₀ t₂ : ℂ) * AL (x₂ - t₂) t₂ -
              ksGamma1 * (Complex.normSq (AL (x₂ - t₂) t₂) : ℂ) * AL (x₂ - t₂) t₂ -
              ksGamma2 * AL (x₂ - t₂) t₂ * (Complex.normSq (AR (x₂ + t₂) t₂) : ℂ) ∧
          deriv (fun s ↦ AR (x₂ + t₂) s) t₂ =
            4 * iteratedDeriv 2 (fun y ↦ AR y t₂) (x₂ + t₂) +
              (chartK2DriftCoeff μ₀ t₂ : ℂ) * AR (x₂ + t₂) t₂ -
              starRingEnd ℂ ksGamma1 * (Complex.normSq (AR (x₂ + t₂) t₂) : ℂ) *
                AR (x₂ + t₂) t₂ -
              starRingEnd ℂ ksGamma2 * AR (x₂ + t₂) t₂ *
                (Complex.normSq (AL (x₂ - t₂) t₂) : ℂ) := by
  simp

/-- Exit chart `K₃` (`μ̄ = 1`, `β = 2`) specialization of `IsKSComovingModulation`, with exact
conjugated cubic coefficients in the right-moving equation. -/
theorem ksComoving_chartK3 {r₀ ε₀ : ℝ} (hr₀ : 0 < r₀) {AL AR : ℝ → ℝ → ℂ}
    (hmod : IsKSComovingModulation (fun _ ↦ 1)
      (fun t₃ ↦ (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃) AL AR)
    {x₃ t₃ : ℝ} (hpos : 0 < 2 + 4 * ε₀ * t₃) :
    deriv (fun s ↦ AL (x₃ - t₃) s) t₃ =
        4 * iteratedDeriv 2 (fun y ↦ AL y t₃) (x₃ - t₃) +
          ((1 - eps3Sol 2 ε₀ t₃ / 2 : ℝ) : ℂ) * AL (x₃ - t₃) t₃ -
          ksGamma1 * (Complex.normSq (AL (x₃ - t₃) t₃) : ℂ) * AL (x₃ - t₃) t₃ -
          ksGamma2 * AL (x₃ - t₃) t₃ * (Complex.normSq (AR (x₃ + t₃) t₃) : ℂ) ∧
      deriv (fun s ↦ AR (x₃ + t₃) s) t₃ =
        4 * iteratedDeriv 2 (fun y ↦ AR y t₃) (x₃ + t₃) +
          ((1 - eps3Sol 2 ε₀ t₃ / 2 : ℝ) : ℂ) * AR (x₃ + t₃) t₃ -
          starRingEnd ℂ ksGamma1 * (Complex.normSq (AR (x₃ + t₃) t₃) : ℂ) * AR (x₃ + t₃) t₃ -
          starRingEnd ℂ ksGamma2 * AR (x₃ + t₃) t₃ * (Complex.normSq (AL (x₃ - t₃) t₃) : ℂ) := by
  have hpos' : 0 < 2 + (2 + (2 : ℕ) : ℝ) * ε₀ * t₃ := by push_cast; linarith
  have hdrift : (1 : ℝ) - (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃ =
      1 - eps3Sol 2 ε₀ t₃ / 2 := by
    rw [(hasDerivAt_r3Sol 2 r₀ ε₀ t₃ hpos').deriv, chartK3DriftCoeff_eq 2 hr₀ hpos',
      chartK3DriftCoeff_apply]
  obtain ⟨h1, h2⟩ := hmod.2.2 x₃ t₃
  rw [hdrift] at h1 h2; exact ⟨h1, h2⟩

/-- Continuous essential spectrum curve `λ(ξ) = -1 - 4 ξ^2` along the trivial branch
`{A_{L,1} = 0, A_{R,1} = 0, ε₁ = 0}` in chart `K₁`. -/
def ksChartK1Dispersion (ξ : ℝ) : ℝ := -1 - 4 * ξ ^ 2

/-- Evaluation of `ksChartK1Dispersion`. -/
@[simp] theorem ksChartK1Dispersion_apply (ξ : ℝ) :
    ksChartK1Dispersion ξ = -1 - 4 * ξ ^ 2 := by rfl

/-- Uniform entry-chart spectral gap: the linearized operator `4 ∂_x^2 - 1` acting on plane waves
`x ↦ e^{i ξ x}` has real eigenvalue `ksChartK1Dispersion ξ = -1 - 4 ξ^2 ≤ -1 < 0` uniformly in
`ξ ∈ ℝ`. -/
theorem ksChartK1_spectralGap (ξ x₁ : ℝ) :
    ksChartK1Dispersion ξ ≤ -1 ∧ ksChartK1Dispersion ξ < 0 ∧
      4 * iteratedDeriv 2 (fun y : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) x₁ -
          Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) =
        (ksChartK1Dispersion ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) := by
  have hle : ksChartK1Dispersion ξ ≤ -1 := by
    rw [ksChartK1Dispersion_apply]; nlinarith [sq_nonneg ξ]
  refine ⟨hle, by linarith, ?_⟩
  have hd1 (y : ℝ) : HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)))
      (Complex.I * (ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) y := by
    have hphase : HasDerivAt (fun z : ℝ ↦ Complex.I * (ξ : ℂ) * (z : ℂ))
        (Complex.I * (ξ : ℂ)) y := by
      simpa [mul_one] using
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).const_mul (Complex.I * (ξ : ℂ))
    exact ((Complex.hasDerivAt_exp _).comp y hphase).congr_deriv (by ring)
  have hd2 : deriv (fun y : ℝ ↦ Complex.I * (ξ : ℂ) *
      Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) x₁ =
      -(ξ : ℂ) ^ 2 * Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) :=
    (((hd1 x₁).const_mul (Complex.I * (ξ : ℂ))).congr_deriv (by
      linear_combination (ξ : ℂ) ^ 2 * Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) *
        Complex.I_sq)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun y ↦ (hd1 y).deriv, hd2,
    ksChartK1Dispersion_apply]
  push_cast; ring

/-- Non-vacuity witness: explicit nonzero periodic traveling-wave envelope
`A₁(x̄, t̄) = √(873/550) e^{-i (36/275) t̄}`, `A₂ = 0` solving both the static (`μ̄ ≡ 1`,
`r⁻¹ ṙ ≡ 0`) composite modulation system `IsKSCompositeModulation` and the co-moving system
`IsKSComovingModulation`, as well as the order-`1` quadratic equation `ks_order1_quad_eq` and
the order-`2` composite 2D Fourier solvability conditions. -/
theorem exists_nonzero_ks_modulation :
    ∃ A₁ A₂ : ℝ → ℝ → ℂ,
      A₁ 0 0 ≠ 0 ∧
      IsKSCompositeModulation (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂ ∧
      IsKSComovingModulation (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂ ∧
      (∀ x t xbar tbar,
        matchingLHS 0 ksDiffOp le_rfl (ksPsi1Quad A₁ A₂) x t xbar tbar =
          ksNonlin1 (ksPsi0 A₁ A₂) x t xbar tbar) ∧
      (∀ xbar tbar,
        ksFourierCoeff2D 1 (-1) (fun x t ↦
          ksOrder2CompositeRHS (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar
            0) = 0 ∧
        ksFourierCoeff2D 1 1 (fun x t ↦
          ksOrder2CompositeRHS (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂ (ksCoord1 x) t (ksCoord1 xbar) tbar
            1) = 0) := by
  let r₀ : ℝ := Real.sqrt (873 / 550 : ℝ)
  let omega : ℝ := -(36 / 275 : ℝ)
  let A₁ : ℝ → ℝ → ℂ := fun _ tbar ↦ (r₀ : ℂ) * Complex.exp (Complex.I * ((omega * tbar : ℝ) : ℂ))
  let A₂ : ℝ → ℝ → ℂ := fun _ _ ↦ 0
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by norm_num)
  have hr₀_sq : r₀ ^ 2 = 873 / 550 := Real.sq_sqrt (by norm_num)
  have hA₁_ne : A₁ 0 0 ≠ 0 := by
    simp only [A₁, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hA₁_smooth : ContDiff ℝ ∞ (Function.uncurry A₁) :=
    contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))))
  have hdt (xbar tbar : ℝ) :
      deriv (fun s ↦ A₁ xbar s) tbar = Complex.I * (omega : ℂ) * A₁ xbar tbar := by
    have hp : HasDerivAt (fun s : ℝ ↦ Complex.I * ((omega * s : ℝ) : ℂ))
        (Complex.I * (omega : ℂ)) tbar := by
      have h1 : HasDerivAt (fun s : ℝ ↦ omega * s) omega tbar := by
        simpa [mul_one] using (hasDerivAt_id tbar).const_mul omega
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt tbar h1).const_mul Complex.I
    exact (((Complex.hasDerivAt_exp _).comp tbar hp).const_mul (r₀ : ℂ)).congr_deriv
      (by dsimp [A₁]; ring) |>.deriv
  have hnorm (xbar tbar : ℝ) : Complex.normSq (A₁ xbar tbar) = 873 / 550 := by
    dsimp only [A₁]
    rw [map_mul, Complex.normSq_ofReal, ← sq, hr₀_sq,
      Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_I_mul_ofReal]
    norm_num
  have hcom : IsKSComovingModulation (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂ := by
    rw [isKSComovingModulation_left_only]
    refine ⟨hA₁_smooth, fun xL tbar ↦ ?_⟩
    have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ A₁ y tbar) xL = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; simp [A₁]
    rw [hdt xL tbar, hd2, hnorm xL tbar, ksGamma1_eq]
    dsimp only [omega]; push_cast; ring
  have hcomp : IsKSCompositeModulation (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂ := by
    simpa [A₁, A₂] using (thm_modulation_equations_ks_comoving (fun _ ↦ 1) (fun _ ↦ 0) A₁ A₂).mpr
      hcom
  exact ⟨A₁, A₂, hA₁_ne, hcomp, hcom, ks_order1_quad_eq A₁ A₂,
    (thm_modulation_equations_ks_composite hA₁_smooth contDiff_const).mpr hcomp⟩

end ChartsAndSpectralGap

end Papers.arxiv_2302_06343
