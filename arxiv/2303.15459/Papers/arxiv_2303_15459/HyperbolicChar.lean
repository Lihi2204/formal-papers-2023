module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic Quadratic and Hyperbolicity Discriminant for 2D Monge–Ampère

Lightweight algebraic and one-variable calculus identities for the characteristic slope quadratic
and hyperbolicity discriminant of the two-dimensional hyperbolic Monge–Ampère symbol
`F(r, s, t) = r t - s² + f²` (`arXiv:2303.15459`, Section 1), under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2303_15459.charQuadratic`: characteristic slope quadratic `t μ² + 2 s μ + r`.
* `Papers.arxiv_2303_15459.charDiscriminant`: characteristic discriminant
  `discrim t (2 * s) r = 4 s² - 4 t r`.
* `Papers.arxiv_2303_15459.deriv_symbol_partial_r`, `deriv_symbol_partial_s`,
  `deriv_symbol_partial_t`, and `symbol_characteristic_eq`: partial-derivative derivation of
  `F_r μ² - F_s μ + F_t = charQuadratic r s t μ`.
* `Papers.arxiv_2303_15459.charDiscriminant_eq_four_f_sq`, `charDiscriminant_pos_of_ne_zero`,
  `charQuadratic_eq_zero_iff_roots`, and `charRoots_ne`: strict positivity of the discriminant
  `4 f² > 0` when `f ≠ 0` and distinct real characteristic roots `(-s ± f) / t`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

/-! ### Characteristic equation and hyperbolicity discriminant -/

section Characteristics

/-- The characteristic slope quadratic `t μ² + 2 s μ + r` associated with the two-dimensional
Monge–Ampère symbol `F(r, s, t) = r t - s² + f²`, namely `F_r μ² - F_s μ + F_t`. -/
def charQuadratic (r s t μ : ℝ) : ℝ :=
  t * (μ * μ) + (2 * s) * μ + r

/-- Function-level unfolding equality for `charQuadratic`. -/
theorem charQuadratic_def :
    charQuadratic = fun r s t μ : ℝ ↦ t * (μ * μ) + (2 * s) * μ + r := by
  ext r s t μ
  rw [charQuadratic]

/-- Pointwise evaluation of `charQuadratic`. -/
@[simp, grind =]
theorem charQuadratic_apply (r s t μ : ℝ) :
    charQuadratic r s t μ = t * (μ * μ) + (2 * s) * μ + r := by
  rw [charQuadratic]

/-- The characteristic discriminant `discrim t (2 * s) r = (2 s)² - 4 t r`. -/
def charDiscriminant (r s t : ℝ) : ℝ :=
  discrim t (2 * s) r

/-- Function-level unfolding equality for `charDiscriminant`. -/
theorem charDiscriminant_def :
    charDiscriminant = fun r s t : ℝ ↦ discrim t (2 * s) r := by
  ext r s t
  rw [charDiscriminant]

/-- Pointwise evaluation of `charDiscriminant`. -/
@[simp, grind =]
theorem charDiscriminant_apply (r s t : ℝ) :
    charDiscriminant r s t = discrim t (2 * s) r := by
  rw [charDiscriminant]

/-- Explicit polynomial expansion `4 s² - 4 t r` of `charDiscriminant r s t`. -/
theorem charDiscriminant_eq (r s t : ℝ) :
    charDiscriminant r s t = 4 * s ^ 2 - 4 * t * r := by
  rw [charDiscriminant_apply, discrim]
  ring

/-- Partial derivative of the Monge–Ampère symbol `r t - s² + f²` with respect to `r`. -/
theorem deriv_symbol_partial_r (s t f r₀ : ℝ) :
    deriv (fun r : ℝ ↦ r * t - s ^ 2 + f ^ 2) r₀ = t := by
  have hd : HasDerivAt (fun r : ℝ ↦ r * t - s ^ 2 + f ^ 2) t r₀ := by
    simpa using (((hasDerivAt_id r₀).mul_const t).sub_const (s ^ 2)).add_const (f ^ 2)
  exact hd.deriv

/-- Partial derivative of the Monge–Ampère symbol `r t - s² + f²` with respect to `s`. -/
theorem deriv_symbol_partial_s (r t f s₀ : ℝ) :
    deriv (fun s : ℝ ↦ r * t - s ^ 2 + f ^ 2) s₀ = -(2 * s₀) := by
  have hfn : (fun s : ℝ ↦ r * t - s ^ 2 + f ^ 2) = fun s ↦ r * t - s * s + f ^ 2 := by
    ext s
    ring
  have hd : HasDerivAt (fun s : ℝ ↦ r * t - s * s + f ^ 2) (-(2 * s₀)) s₀ := by
    have hp : HasDerivAt (fun s : ℝ ↦ s * s) (1 * s₀ + s₀ * 1) s₀ :=
      (hasDerivAt_id s₀).mul (hasDerivAt_id s₀)
    simpa [two_mul] using ((hasDerivAt_const s₀ (r * t)).sub hp).add_const (f ^ 2)
  rw [hfn]
  exact hd.deriv

/-- Partial derivative of the Monge–Ampère symbol `r t - s² + f²` with respect to `t`. -/
theorem deriv_symbol_partial_t (r s f t₀ : ℝ) :
    deriv (fun t : ℝ ↦ r * t - s ^ 2 + f ^ 2) t₀ = r := by
  have hd : HasDerivAt (fun t : ℝ ↦ r * t - s ^ 2 + f ^ 2) r t₀ := by
    simpa using (((hasDerivAt_const t₀ r).mul (hasDerivAt_id t₀)).sub_const (s ^ 2)).add_const
      (f ^ 2)
  exact hd.deriv

/-- The PDE characteristic expression `F_r μ² - F_s μ + F_t` computed from partial derivatives of
`r t - s² + f²` equals `charQuadratic r s t μ`. -/
theorem symbol_characteristic_eq (r s t f μ : ℝ) :
    deriv (fun r' ↦ r' * t - s ^ 2 + f ^ 2) r * (μ * μ) -
        deriv (fun s' ↦ r * t - s' ^ 2 + f ^ 2) s * μ +
        deriv (fun t' ↦ r * t' - s ^ 2 + f ^ 2) t =
      charQuadratic r s t μ := by
  rw [deriv_symbol_partial_r, deriv_symbol_partial_s, deriv_symbol_partial_t, charQuadratic_apply]
  ring

/-- When `r t - s² + f² = 0`, the characteristic discriminant equals `4 f²`. -/
theorem charDiscriminant_eq_four_f_sq {r s t f : ℝ} (h : r * t - s ^ 2 + f ^ 2 = 0) :
    charDiscriminant r s t = 4 * f ^ 2 := by
  rw [charDiscriminant_eq]
  linarith

/-- When `r t - s² + f² = 0` and `f ≠ 0`, the characteristic discriminant is strictly positive. -/
theorem charDiscriminant_pos_of_ne_zero {r s t f : ℝ} (h : r * t - s ^ 2 + f ^ 2 = 0)
    (hf : f ≠ 0) : 0 < charDiscriminant r s t := by
  rw [charDiscriminant_eq_four_f_sq h]
  positivity

/-- When `r t - s² + f² = 0` and `t ≠ 0`, the characteristic quadratic vanishes if and only if
`μ = (-s + f) / t` or `μ = (-s - f) / t`. -/
theorem charQuadratic_eq_zero_iff_roots {r s t f : ℝ} (h : r * t - s ^ 2 + f ^ 2 = 0)
    (ht : t ≠ 0) (μ : ℝ) :
    charQuadratic r s t μ = 0 ↔ μ = (-s + f) / t ∨ μ = (-s - f) / t := by
  have hd : discrim t (2 * s) r = (2 * f) * (2 * f) := by
    rw [← charDiscriminant_apply, charDiscriminant_eq_four_f_sq h]
    ring
  rw [charQuadratic_apply, quadratic_eq_zero_iff ht hd μ]
  constructor <;> rintro (hμ | hμ)
  · left; rw [hμ]; field_simp
  · right; rw [hμ]; field_simp
  · left; rw [hμ]; field_simp
  · right; rw [hμ]; field_simp

/-- The two characteristic slope roots `(-s + f) / t` and `(-s - f) / t` are distinct whenever
`t ≠ 0` and `f ≠ 0`. -/
theorem charRoots_ne {s t f : ℝ} (ht : t ≠ 0) (hf : f ≠ 0) :
    (-s + f) / t ≠ (-s - f) / t := by
  intro heq
  have hdiff : ((-s + f) / t) - ((-s - f) / t) = 0 := sub_eq_zero.mpr heq
  have h2f : 2 * f / t = 0 := by
    calc
      2 * f / t = (-s + f) / t - (-s - f) / t := by field_simp; ring
      _ = 0 := hdiff
  rcases div_eq_zero_iff.mp h2f with hnum | ht0
  · exact hf (by linarith)
  · exact ht ht0

end Characteristics

end Papers.arxiv_2303_15459
