/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Exact 1D Time-Spectral Convection-Diffusion Solution

Formalization of the one-dimensional time-spectral convection-diffusion model problem and its
closed-form analytical solution for uniform convective velocity $a \in \mathbb{R}$, diffusivity
$\kappa > 0$, oscillation frequency $\omega \in \mathbb{R}$, and domain length $L > 0$.
BVP uniqueness and time-domain PDE lift are formalized in
`Papers.arxiv_2305_12038.OneDimExactBVP`.

## Main declarations

- **Dimensionless numbers**: `Papers.arxiv_2305_12038.pecletNumber`,
  `Papers.arxiv_2305_12038.pecletNumber_def`,
  `Papers.arxiv_2305_12038.pecletNumber_zero_left`,
  `Papers.arxiv_2305_12038.pecletNumber_eq_zero_iff`,
  `Papers.arxiv_2305_12038.womersleySq`,
  `Papers.arxiv_2305_12038.womersleySq_def`,
  `Papers.arxiv_2305_12038.womersleySq_zero_left`,
  `Papers.arxiv_2305_12038.womersleySq_eq_zero_iff`,
  `Papers.arxiv_2305_12038.womersleyNumber`,
  `Papers.arxiv_2305_12038.womersleyNumber_def`,
  `Papers.arxiv_2305_12038.womersleyNumber_zero_left`,
  `Papers.arxiv_2305_12038.womersleyNumber_sq`.
- **Characteristic roots**: `Papers.arxiv_2305_12038.charRootPlus`,
  `Papers.arxiv_2305_12038.charRootPlus_def`,
  `Papers.arxiv_2305_12038.charRootMinus`,
  `Papers.arxiv_2305_12038.charRootMinus_def`,
  `Papers.arxiv_2305_12038.charRootPlus_sq_sub`,
  `Papers.arxiv_2305_12038.charRootMinus_sq_sub`,
  `Papers.arxiv_2305_12038.charRootPlus_dim_char_eq`,
  `Papers.arxiv_2305_12038.charRootMinus_dim_char_eq`,
  `Papers.arxiv_2305_12038.charRootPlus_add_charRootMinus`,
  `Papers.arxiv_2305_12038.charRootPlus_mul_charRootMinus`,
  `Papers.arxiv_2305_12038.charRootPlus_sub_charRootMinus`,
  `Papers.arxiv_2305_12038.cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero`,
  `Papers.arxiv_2305_12038.charRootPlus_ne_charRootMinus`.
- **Exact 1D frequency-domain solution**:
  `Papers.arxiv_2305_12038.exactSol1D`,
  `Papers.arxiv_2305_12038.exactSol1D_def`,
  `Papers.arxiv_2305_12038.exactSol1D_zero`,
  `Papers.arxiv_2305_12038.exactSol1D_L`,
  `Papers.arxiv_2305_12038.contDiff_exactSol1D`,
  `Papers.arxiv_2305_12038.hasDerivAt_exactSol1D`,
  `Papers.arxiv_2305_12038.deriv_exactSol1D`,
  `Papers.arxiv_2305_12038.hasDerivAt_deriv_exactSol1D`,
  `Papers.arxiv_2305_12038.deriv_deriv_exactSol1D`,
  `Papers.arxiv_2305_12038.exactSol1D_ode`.

## Source correspondence

`main.tex` (Sections 2.1–2.2, ):
- , : `pecletNumber`, `womersleySq`, `womersleyNumber`,
  `womersleyNumber_sq` (using `womersleySq = ω L^2 / κ` so Eq. `r12` applies for all
  $\omega \in \mathbb{R}$, matching $W^2$ when $\omega \ge 0$).
- : `charRootPlus`, `charRootMinus`, characteristic equations (`charRootPlus_sq_sub`,
  `charRootMinus_sq_sub`, `charRootPlus_dim_char_eq`, `charRootMinus_dim_char_eq`), Vieta
  identities, and denominator non-degeneracy (`cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero`
  for $L > 0$, $\kappa > 0$, and $a \ne 0 \vee \omega \ne 0$).
-  and : `exactSol1D`, `exactSol1D_zero`, `exactSol1D_L`,
  `contDiff_exactSol1D`, derivative formulas, and `exactSol1D_ode`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Dimensionless Parameters -/

/-- Péclet number $P = \frac{a L}{2 \kappa}$ weighing convection relative to diffusion. -/
def pecletNumber (a L κ : ℝ) : ℝ := a * L / (2 * κ)

/-- Unfolding lemma for `pecletNumber`. -/
lemma pecletNumber_def (a L κ : ℝ) : pecletNumber a L κ = a * L / (2 * κ) := rfl

/-- At zero convective velocity, the Péclet number vanishes. -/
@[simp]
lemma pecletNumber_zero_left (L κ : ℝ) : pecletNumber 0 L κ = 0 := by
  simp [pecletNumber]

/-- For nonzero domain size `L` and diffusivity `κ`, `pecletNumber a L κ = 0` iff `a = 0`. -/
lemma pecletNumber_eq_zero_iff {a L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) :
    pecletNumber a L κ = 0 ↔ a = 0 := by
  rw [pecletNumber_def, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp [hL, hκ]

/-- Squared Womersley number $W^2 = \frac{\omega L^2}{\kappa}$ for all $\omega \in \mathbb{R}$. -/
def womersleySq (ω L κ : ℝ) : ℝ := ω * L ^ 2 / κ

/-- Unfolding lemma for `womersleySq`. -/
lemma womersleySq_def (ω L κ : ℝ) : womersleySq ω L κ = ω * L ^ 2 / κ := rfl

/-- At zero frequency, `womersleySq` vanishes. -/
@[simp]
lemma womersleySq_zero_left (L κ : ℝ) : womersleySq 0 L κ = 0 := by
  simp [womersleySq]

/-- For nonzero domain size `L` and diffusivity `κ`, `womersleySq ω L κ = 0` iff `ω = 0`. -/
lemma womersleySq_eq_zero_iff {ω L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) :
    womersleySq ω L κ = 0 ↔ ω = 0 := by
  rw [womersleySq_def, div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  simp [hL, hκ]

/-- Womersley number $W = L \sqrt{\omega / \kappa}$ measuring unsteady against diffusive effects. -/
def womersleyNumber (ω L κ : ℝ) : ℝ := L * Real.sqrt (ω / κ)

/-- Unfolding lemma for `womersleyNumber`. -/
lemma womersleyNumber_def (ω L κ : ℝ) : womersleyNumber ω L κ = L * Real.sqrt (ω / κ) := rfl

/-- At zero frequency, the Womersley number vanishes. -/
@[simp]
lemma womersleyNumber_zero_left (L κ : ℝ) : womersleyNumber 0 L κ = 0 := by
  simp [womersleyNumber]

/-- When `0 ≤ ω` and `0 < κ`, `(womersleyNumber ω L κ) ^ 2 = womersleySq ω L κ`. -/
lemma womersleyNumber_sq {ω L κ : ℝ} (hω : 0 ≤ ω) (hκ : 0 < κ) :
    (womersleyNumber ω L κ) ^ 2 = womersleySq ω L κ := by
  rw [womersleyNumber_def, womersleySq_def, mul_pow, Real.sq_sqrt (div_nonneg hω hκ.le)]
  ring

/-! ### 2. Characteristic Roots -/

/-- Upper characteristic root $r_1 = P + \sqrt{P^2 + i W^2}$. -/
def charRootPlus (a ω L κ : ℝ) : ℂ :=
  (pecletNumber a L κ : ℂ) +
    Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ))

/-- Unfolding lemma for `charRootPlus`. -/
lemma charRootPlus_def (a ω L κ : ℝ) :
    charRootPlus a ω L κ =
      (pecletNumber a L κ : ℂ) +
        Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) :=
  rfl

/-- Lower characteristic root $r_2 = P - \sqrt{P^2 + i W^2}$. -/
def charRootMinus (a ω L κ : ℝ) : ℂ :=
  (pecletNumber a L κ : ℂ) -
    Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ))

/-- Unfolding lemma for `charRootMinus`. -/
lemma charRootMinus_def (a ω L κ : ℝ) :
    charRootMinus a ω L κ =
      (pecletNumber a L κ : ℂ) -
        Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) :=
  rfl

/-- `charRootPlus` satisfies the dimensionless characteristic equation $r^2 - 2 P r - i W^2 = 0$. -/
theorem charRootPlus_sq_sub (a ω L κ : ℝ) :
    charRootPlus a ω L κ ^ 2 - 2 * (pecletNumber a L κ : ℂ) * charRootPlus a ω L κ -
        Complex.I * (womersleySq ω L κ : ℂ) =
      0 := by
  rw [charRootPlus_def]
  set P : ℂ := (pecletNumber a L κ : ℂ)
  set W2 : ℂ := (womersleySq ω L κ : ℂ)
  have hsq : Complex.sqrt (P ^ 2 + Complex.I * W2) ^ 2 = P ^ 2 + Complex.I * W2 :=
    Complex.sq_sqrt _
  linear_combination hsq

/-- `charRootMinus` satisfies the dimensionless characteristic equation
$r^2 - 2 P r - i W^2 = 0$. -/
theorem charRootMinus_sq_sub (a ω L κ : ℝ) :
    charRootMinus a ω L κ ^ 2 - 2 * (pecletNumber a L κ : ℂ) * charRootMinus a ω L κ -
        Complex.I * (womersleySq ω L κ : ℂ) =
      0 := by
  rw [charRootMinus_def]
  set P : ℂ := (pecletNumber a L κ : ℂ)
  set W2 : ℂ := (womersleySq ω L κ : ℂ)
  have hsq : Complex.sqrt (P ^ 2 + Complex.I * W2) ^ 2 = P ^ 2 + Complex.I * W2 :=
    Complex.sq_sqrt _
  linear_combination hsq

private lemma dim_char_poly_eq_mul_nondim {a ω L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) (r : ℂ) :
    (κ : ℂ) * (r / L) ^ 2 - (a : ℂ) * (r / L) - Complex.I * (ω : ℂ) =
      (κ : ℂ) / (L : ℂ) ^ 2 *
        (r ^ 2 - 2 * (pecletNumber a L κ : ℂ) * r - Complex.I * (womersleySq ω L κ : ℂ)) := by
  rw [pecletNumber_def, womersleySq_def]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  push_cast
  field_simp

/-- `charRootPlus / L` satisfies the dimensional characteristic equation
$\kappa (r / L)^2 - a (r / L) - i \omega = 0$ when `L ≠ 0` and `κ ≠ 0`. -/
theorem charRootPlus_dim_char_eq {a ω L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) :
    (κ : ℂ) * (charRootPlus a ω L κ / L) ^ 2 - (a : ℂ) * (charRootPlus a ω L κ / L) -
        Complex.I * (ω : ℂ) =
      0 := by
  rw [dim_char_poly_eq_mul_nondim hL hκ, charRootPlus_sq_sub, mul_zero]

/-- `charRootMinus / L` satisfies the dimensional characteristic equation
$\kappa (r / L)^2 - a (r / L) - i \omega = 0$ when `L ≠ 0` and `κ ≠ 0`. -/
theorem charRootMinus_dim_char_eq {a ω L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) :
    (κ : ℂ) * (charRootMinus a ω L κ / L) ^ 2 - (a : ℂ) * (charRootMinus a ω L κ / L) -
        Complex.I * (ω : ℂ) =
      0 := by
  rw [dim_char_poly_eq_mul_nondim hL hκ, charRootMinus_sq_sub, mul_zero]

/-- Vieta sum relation: `charRootPlus + charRootMinus = 2 * P`. -/
theorem charRootPlus_add_charRootMinus (a ω L κ : ℝ) :
    charRootPlus a ω L κ + charRootMinus a ω L κ = 2 * (pecletNumber a L κ : ℂ) := by
  rw [charRootPlus_def, charRootMinus_def]
  ring

/-- Vieta product relation: `charRootPlus * charRootMinus = -I * W^2`. -/
theorem charRootPlus_mul_charRootMinus (a ω L κ : ℝ) :
    charRootPlus a ω L κ * charRootMinus a ω L κ = -Complex.I * (womersleySq ω L κ : ℂ) := by
  rw [charRootPlus_def, charRootMinus_def]
  set P : ℂ := (pecletNumber a L κ : ℂ)
  set W2 : ℂ := (womersleySq ω L κ : ℂ)
  have hsq : Complex.sqrt (P ^ 2 + Complex.I * W2) ^ 2 = P ^ 2 + Complex.I * W2 :=
    Complex.sq_sqrt _
  linear_combination -hsq

/-- Difference of the characteristic roots: `r₁ - r₂ = 2 * √(P² + i W²)`. -/
theorem charRootPlus_sub_charRootMinus (a ω L κ : ℝ) :
    charRootPlus a ω L κ - charRootMinus a ω L κ =
      2 * Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) := by
  rw [charRootPlus_def, charRootMinus_def]
  ring

/-- Non-degeneracy of the denominator `exp r₁ - exp r₂` whenever `0 < L`, `0 < κ`, and
`a ≠ 0 ∨ ω ≠ 0`. -/
theorem cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero {a ω L κ : ℝ} (hL : 0 < L)
    (hκ : 0 < κ) (h : a ≠ 0 ∨ ω ≠ 0) :
    Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ) ≠ 0 := by
  intro hzero
  have hexp : Complex.exp (charRootPlus a ω L κ) = Complex.exp (charRootMinus a ω L κ) :=
    sub_eq_zero.mp hzero
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiff :
      2 * Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← charRootPlus_sub_charRootMinus, hn]
    ring
  have hsqrt :
      Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) =
        (n : ℂ) * Real.pi * Complex.I := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    linear_combination hdiff
  have hsq :
      (pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ) =
        -(((((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ)) := by
    calc
      (pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)
        = Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) ^ 2 :=
          (Complex.sq_sqrt _).symm
      _ = ((n : ℂ) * Real.pi * Complex.I) ^ 2 := by rw [hsqrt]
      _ = -(((((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ)) := by
          push_cast
          rw [mul_pow, mul_pow, Complex.I_sq]
          ring
  have him : womersleySq ω L κ = 0 := by
    have h := congr_arg Complex.im hsq
    simpa [← Complex.ofReal_pow] using h
  have hre : pecletNumber a L κ ^ 2 = -((n : ℝ) * Real.pi) ^ 2 := by
    have h := congr_arg Complex.re hsq
    simpa [← Complex.ofReal_pow] using h
  have hP0 : pecletNumber a L κ = 0 := by
    have hsq0 : pecletNumber a L κ ^ 2 ≤ 0 := by
      rw [hre]
      exact neg_nonpos.mpr (sq_nonneg _)
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have ha0 : a = 0 := (pecletNumber_eq_zero_iff hL.ne' hκ.ne').mp hP0
  have hω0 : ω = 0 := (womersleySq_eq_zero_iff hL.ne' hκ.ne').mp him
  rcases h with ha | hω
  · exact ha ha0
  · exact hω hω0

/-- Distinctness of the two characteristic roots when `0 < L`, `0 < κ`, and `a ≠ 0 ∨ ω ≠ 0`. -/
theorem charRootPlus_ne_charRootMinus {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) : charRootPlus a ω L κ ≠ charRootMinus a ω L κ := by
  intro heq
  apply cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero hL hκ h
  rw [heq, sub_self]

/-! ### 3. Exact 1D Frequency-Domain Solution -/

/-- Exact 1D frequency-domain solution
$\phi(x) = \frac{\exp(r_1 x / L) - \exp(r_2 x / L)}{\exp(r_1) - \exp(r_2)}$. -/
def exactSol1D (a ω L κ : ℝ) (x : ℝ) : ℂ :=
  (Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ)) -
      Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) /
    (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ))

/-- Unfolding lemma for `exactSol1D`. -/
lemma exactSol1D_def (a ω L κ x : ℝ) :
    exactSol1D a ω L κ x =
      (Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ)) -
          Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) /
        (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)) :=
  rfl

/-- Left Dirichlet boundary condition $\phi(0) = 0$. -/
@[simp]
theorem exactSol1D_zero (a ω L κ : ℝ) : exactSol1D a ω L κ 0 = 0 := by
  simp [exactSol1D_def]

/-- Right Dirichlet boundary condition $\phi(L) = 1$ under `0 < L`, `0 < κ`, and
`a ≠ 0 ∨ ω ≠ 0`. -/
theorem exactSol1D_L {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (h : a ≠ 0 ∨ ω ≠ 0) :
    exactSol1D a ω L κ L = 1 := by
  rw [exactSol1D_def, div_self hL.ne', Complex.ofReal_one, mul_one, mul_one]
  exact div_self (cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero hL hκ h)

private lemma hasDerivAt_cexp_root_div (r : ℂ) (L x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (r * ((y / L : ℝ) : ℂ)))
      ((r / L) * Complex.exp (r * ((x / L : ℝ) : ℂ))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ r * ((y / L : ℝ) : ℂ)) (r / L) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / L) (1 / L) x := (hasDerivAt_id x).div_const L
    have hco : HasDerivAt (fun y : ℝ ↦ ((y / L : ℝ) : ℂ)) ((1 / L : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiv
    simpa [← div_eq_mul_inv, mul_one_div, Complex.ofReal_div, Complex.ofReal_one] using
      hco.const_mul r
  simpa [mul_comm (Complex.exp _)] using hlin.cexp

/-- `exactSol1D` is `C^n` on `ℝ` for every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiff_exactSol1D (a ω L κ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (exactSol1D a ω L κ) := by
  have hlin : ContDiff ℝ n (fun x : ℝ ↦ ((x / L : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const L)
  have h1 : ContDiff ℝ n (fun x : ℝ ↦ Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ))) :=
    (contDiff_const.mul hlin).cexp
  have h2 : ContDiff ℝ n (fun x : ℝ ↦ Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) :=
    (contDiff_const.mul hlin).cexp
  exact (h1.sub h2).div_const _

/-- First derivative of `exactSol1D` via `HasDerivAt`. -/
theorem hasDerivAt_exactSol1D (a ω L κ x : ℝ) :
    HasDerivAt (exactSol1D a ω L κ)
      (((charRootPlus a ω L κ / L) *
            Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ)) -
          (charRootMinus a ω L κ / L) *
            Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) /
        (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)))
      x := by
  have h := ((hasDerivAt_cexp_root_div (charRootPlus a ω L κ) L x).sub
    (hasDerivAt_cexp_root_div (charRootMinus a ω L κ) L x)).div_const
    (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ))
  convert h using 1
  ext y; rfl

/-- Explicit formula for `deriv (exactSol1D a ω L κ) x`. -/
theorem deriv_exactSol1D (a ω L κ x : ℝ) :
    deriv (exactSol1D a ω L κ) x =
      ((charRootPlus a ω L κ / L) *
            Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ)) -
          (charRootMinus a ω L κ / L) *
            Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) /
        (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)) :=
  (hasDerivAt_exactSol1D a ω L κ x).deriv

/-- Second derivative of `exactSol1D` via `HasDerivAt`. -/
theorem hasDerivAt_deriv_exactSol1D (a ω L κ x : ℝ) :
    HasDerivAt (deriv (exactSol1D a ω L κ))
      (((charRootPlus a ω L κ / L) ^ 2 *
            Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ)) -
          (charRootMinus a ω L κ / L) ^ 2 *
            Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) /
        (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)))
      x := by
  have hfun : deriv (exactSol1D a ω L κ) = fun y ↦
      ((charRootPlus a ω L κ / L) *
            Complex.exp (charRootPlus a ω L κ * ((y / L : ℝ) : ℂ)) -
          (charRootMinus a ω L κ / L) *
            Complex.exp (charRootMinus a ω L κ * ((y / L : ℝ) : ℂ))) /
        (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)) := by
    ext y
    exact deriv_exactSol1D a ω L κ y
  rw [hfun]
  have h1 := ((hasDerivAt_cexp_root_div (charRootPlus a ω L κ) L x).const_mul
    (charRootPlus a ω L κ / L))
  have h2 := ((hasDerivAt_cexp_root_div (charRootMinus a ω L κ) L x).const_mul
    (charRootMinus a ω L κ / L))
  convert (h1.sub h2).div_const
    (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)) using 1
  simp [sq, mul_assoc]

/-- Explicit formula for `deriv (deriv (exactSol1D a ω L κ)) x`. -/
theorem deriv_deriv_exactSol1D (a ω L κ x : ℝ) :
    deriv (deriv (exactSol1D a ω L κ)) x =
      ((charRootPlus a ω L κ / L) ^ 2 *
            Complex.exp (charRootPlus a ω L κ * ((x / L : ℝ) : ℂ)) -
          (charRootMinus a ω L κ / L) ^ 2 *
            Complex.exp (charRootMinus a ω L κ * ((x / L : ℝ) : ℂ))) /
        (Complex.exp (charRootPlus a ω L κ) - Complex.exp (charRootMinus a ω L κ)) :=
  (hasDerivAt_deriv_exactSol1D a ω L κ x).deriv

/-- `exactSol1D` satisfies the frequency-domain convection-diffusion ODE
$i \omega \phi + a \phi' = \kappa \phi''$ everywhere on $\mathbb{R}$ for `0 < L` and `0 < κ`. -/
theorem exactSol1D_ode {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (x : ℝ) :
    Complex.I * (ω : ℂ) * exactSol1D a ω L κ x + (a : ℂ) * deriv (exactSol1D a ω L κ) x =
      (κ : ℂ) * deriv (deriv (exactSol1D a ω L κ)) x := by
  rw [exactSol1D_def, deriv_exactSol1D a ω L κ x, deriv_deriv_exactSol1D a ω L κ x]
  set r₁ := charRootPlus a ω L κ
  set r₂ := charRootMinus a ω L κ
  set e₁ := Complex.exp (r₁ * ((x / L : ℝ) : ℂ))
  set e₂ := Complex.exp (r₂ * ((x / L : ℝ) : ℂ))
  set D := Complex.exp r₁ - Complex.exp r₂
  have hc₁ : (κ : ℂ) * (r₁ / L) ^ 2 - (a : ℂ) * (r₁ / L) - Complex.I * (ω : ℂ) = 0 :=
    charRootPlus_dim_char_eq hL.ne' hκ.ne'
  have hc₂ : (κ : ℂ) * (r₂ / L) ^ 2 - (a : ℂ) * (r₂ / L) - Complex.I * (ω : ℂ) = 0 :=
    charRootMinus_dim_char_eq hL.ne' hκ.ne'
  have hnum :
      (κ : ℂ) * ((r₁ / L) ^ 2 * e₁ - (r₂ / L) ^ 2 * e₂) -
          (a : ℂ) * ((r₁ / L) * e₁ - (r₂ / L) * e₂) -
          Complex.I * (ω : ℂ) * (e₁ - e₂) =
        0 := by
    linear_combination e₁ * hc₁ - e₂ * hc₂
  have hdiff :
      (κ : ℂ) * (((r₁ / L) ^ 2 * e₁ - (r₂ / L) ^ 2 * e₂) / D) -
          (a : ℂ) * (((r₁ / L) * e₁ - (r₂ / L) * e₂) / D) -
          Complex.I * (ω : ℂ) * ((e₁ - e₂) / D) =
        0 := by
    calc
      (κ : ℂ) * (((r₁ / L) ^ 2 * e₁ - (r₂ / L) ^ 2 * e₂) / D) -
            (a : ℂ) * (((r₁ / L) * e₁ - (r₂ / L) * e₂) / D) -
            Complex.I * (ω : ℂ) * ((e₁ - e₂) / D)
        = ((κ : ℂ) * ((r₁ / L) ^ 2 * e₁ - (r₂ / L) ^ 2 * e₂) -
              (a : ℂ) * ((r₁ / L) * e₁ - (r₂ / L) * e₂) -
              Complex.I * (ω : ℂ) * (e₁ - e₂)) / D := by
            ring
      _ = 0 := by rw [hnum, zero_div]
  linear_combination -hdiff

end Papers.arxiv_2305_12038
