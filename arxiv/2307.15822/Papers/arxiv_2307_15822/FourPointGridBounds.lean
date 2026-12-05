module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.FourPointSmallA
public import Papers.arxiv_2307_15822.LinearizationLemma

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Large-Parameter Four-Point Auxiliary Functions and Subrectangle Boundary Checks

Formalizes the large-parameter (`a ≥ 21`) auxiliary interpolants, truncated potential lower bound,
endpoint slope estimates, parameter-convexity reduction, and rigorous interval/quadratic boundary
verifications on the three subrectangles `R₁`, `R₂`, `R₃` of `[-1, cos(2π√3 / 4)] × [1 / 2, 1]`
from Section 4.1.2 and Appendix D.3 of Hardin and Tenpas, *Universally Optimal Periodic
Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms:

* Large-parameter interpolant `g4Large`, coefficient bounds `b1FourLargeLower` and
  `b1FourLargeUpper` (`\eqref{b1bounds}`, `b1FourLarge_bounds`), bilinear upper linearization
  `g4Linearized` (`\eqref{linearizedg}`), `a`-linearized envelope `g4Star` (`\eqref{gfinal}`,
  `g4Large_le_g4Linearized_and_g4Star`), and three-Gaussian potential lower bound `tildeFT4`
  (`\eqref{FtLB4pt}`, `tildeFT4_lt_tildeFA2`).
* Parameter convexity and initial-value / `a`-derivative verification (`\eqref{partialaCond21}`) at
  `a = 21`, `m₁ = 4` on the right and bottom boundary segments of
  `R₁ = [-1, cos(2π√3 / 4)] × [7 / 10, 1]` (`four_pt_partialaCond_R1`),
  `R₂ = [-1, cos(2π√3 / 4)] × [3 / 5, 7 / 10]` (`four_pt_partialaCond_R2`), and
  `R₃ = [-1, cos(2π√3 / 4)] × [1 / 2, 3 / 5]` (`four_pt_partialaCond_R3`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 4.1.2 (`\eqref{linearizedg}`, `\eqref{FtLB4pt}`, `\eqref{partialaCond21}`):
  `g4Large`, `g4Linearized`, `tildeFT4`, `tildeFT4_lt_tildeFA2`.
* Appendix D.3 (`\eqref{b1bounds}`, `\eqref{gfinal}`, `\eqref{examplepartialacond}`):
  `b1FourLargeLower`, `b1FourLargeUpper`, `b1FourLarge_bounds`, `g4Star`,
  `g4Large_le_g4Linearized_and_g4Star`, `four_pt_partialaCond_R1`, `four_pt_partialaCond_R2`,
  `four_pt_partialaCond_R3`.
-/

public section

namespace Papers.arxiv_2307_15822

open Set

/-! ### 1. Large-`a` Four-Point Auxiliary Functions -/

/-- Large-parameter (`a ≥ 21`) four-point magic interpolant
`g̃(t₁, t₂) = F̃_a(-1, 1) + ∂₂ F̃_a(-1, 1) t₂ (t₁ + t₂)`. -/
noncomputable def g4Large (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  tildeFA2 a (-1, 1) + deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * p.2 * (p.1 + p.2)

/-- Definitional unfolding of `g4Large`. -/
theorem g4Large_def (a : ℝ) (p : ℝ × ℝ) :
    g4Large a p =
      tildeFA2 a (-1, 1) + deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * p.2 * (p.1 + p.2) := by
  rw [g4Large]

/-- Exact interpolation value of `g4Large a` at `(-1, 1)`. -/
@[simp] theorem g4Large_neg_one_one (a : ℝ) : g4Large a (-1, 1) = tildeFA2 a (-1, 1) := by
  rw [g4Large_def]; ring

/-- Agreement `g4Magic a p = g4Large a p` in the regime `21 < a`. -/
theorem g4Magic_eq_g4Large_of_gt_twentyOne {a : ℝ} (ha : 21 < a) (p : ℝ × ℝ) :
    g4Magic a p = g4Large a p := by
  rw [g4Magic_def, g4Large_def, b1FourPoint_of_gt_twentyOne ha]

/-- Explicit lower bound `b₁^l = 3 (2 - 4 ε) a e^{-a / 4} / (2 π²)` on `∂₂ F̃_a(-1, 1)`. -/
noncomputable def b1FourLargeLower (a : ℝ) : ℝ :=
  3 * (2 - 4 * epsLarge) * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)

/-- Definitional unfolding of `b1FourLargeLower`. -/
theorem b1FourLargeLower_def (a : ℝ) :
    b1FourLargeLower a =
      3 * (2 - 4 * epsLarge) * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2) := by
  rw [b1FourLargeLower]

/-- Explicit upper bound `b₁^u = 3 (1 + ε) a e^{-a / 4} / π²` on `∂₂ F̃_a(-1, 1)`. -/
noncomputable def b1FourLargeUpper (a : ℝ) : ℝ :=
  3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2

/-- Definitional unfolding of `b1FourLargeUpper`. -/
theorem b1FourLargeUpper_def (a : ℝ) :
    b1FourLargeUpper a = 3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2 := by
  rw [b1FourLargeUpper]

/-- Bilinear-term upper linearization `g̃_{c, d}` on a rectangle with upper-left vertex
`(c, d)`. -/
noncomputable def g4Linearized (a c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  g4Large a p - deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * p.1 * p.2 +
    deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * (c * p.2 + d * p.1 - c * d)

/-- Definitional unfolding of `g4Linearized`. -/
theorem g4Linearized_def (a c d : ℝ) (p : ℝ × ℝ) :
    g4Linearized a c d p =
      g4Large a p - deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * p.1 * p.2 +
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * (c * p.2 + d * p.1 - c * d) := by
  rw [g4Linearized]

/-- Envelope `g̃_{c, d}^*` whose rescaling `e^{a / 4} g̃_{c, d}^*` is affine in `a`. -/
noncomputable def g4Star (a c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) +
    b1FourLargeLower a * p.2 * (p.2 + c) + b1FourLargeLower a * (d * p.1) -
    c * d * b1FourLargeUpper a

/-- Definitional unfolding of `g4Star`. -/
theorem g4Star_def (a c d : ℝ) (p : ℝ × ℝ) :
    g4Star a c d p =
      2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) +
        b1FourLargeLower a * p.2 * (p.2 + c) + b1FourLargeLower a * (d * p.1) -
        c * d * b1FourLargeUpper a := by
  rw [g4Star]

/-- Three-Gaussian truncated potential lower bound `F̃_T` on `[-1, 1]²`. -/
noncomputable def tildeFT4 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := Real.arccos p.1 / (2 * Real.pi)
  let u := Real.arccos p.2 / (2 * Real.pi)
  (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) * Real.exp (-3 * a * u ^ 2) +
    Real.exp (-a * ((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2))

/-- Definitional unfolding of `tildeFT4`. -/
theorem tildeFT4_def (a : ℝ) (p : ℝ × ℝ) :
    tildeFT4 a p =
      let x := Real.arccos p.1 / (2 * Real.pi)
      let u := Real.arccos p.2 / (2 * Real.pi)
      (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) * Real.exp (-3 * a * u ^ 2) +
        Real.exp (-a * ((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2)) := by
  rw [tildeFT4]

/-! ### 2. Rational Exponential and Trigonometric Enclosures -/

@[irreducible] private noncomputable def expRatLo (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24
  else if -4 ≤ r then
    let y := -r / 2
    1 / (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 12) ^ 2
  else 0

private lemma expRatLo_def (r : ℝ) :
    expRatLo r =
      if 0 ≤ r then 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24
      else if -4 ≤ r then
        let y := -r / 2
        1 / (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 12) ^ 2
      else 0 := by
  unfold expRatLo; rfl

private lemma expRatLo_nonneg (r : ℝ) : 0 ≤ expRatLo r := by
  rw [expRatLo_def]; split_ifs with h0 h4
  · positivity
  · have hy : 0 ≤ -r / 2 := by linarith
    positivity
  · rfl

@[irreducible] private noncomputable def expRatHi (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 12
  else
    let y := -r / 2
    1 / (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) ^ 2

private lemma expRatHi_def (r : ℝ) :
    expRatHi r =
      if 0 ≤ r then 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 12
      else
        let y := -r / 2
        1 / (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) ^ 2 := by
  unfold expRatHi; rfl

private lemma nonneg_of_deriv_nonneg_Ici0 (f f' : ℝ → ℝ) (h0 : f 0 = 0)
    (hdf : ∀ s, HasDerivAt f (f' s) s) (hnn : ∀ s ≥ 0, 0 ≤ f' s) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ f θ := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hdf s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hdf s).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by rw [(hdf s).deriv]; exact hnn s (interior_subset hs)
  have hle := hm le_rfl hθ hθ
  rwa [h0] at hle

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
  ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)

private lemma deg4_le_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma exp_le_deg4_of_mem_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 12 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12) * Real.exp (-t)
  have hdg : ∀ t : ℝ, HasDerivAt g ((t ^ 3 * (2 - t) / 12) * Real.exp (-t)) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 12)
        (1 + t + t ^ 2 / 2 + t ^ 3 / 3) t :=
      ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 6) |>.add
        ((hasDerivAt_pow 4 t).div_const 12)).congr_deriv (by ring)
    exact (hp.mul (hasDerivAt_exp_neg t)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Icc 0 2) := monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hdg t).deriv]
      exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (interior_subset ht).1 3)
        (by linarith [(interior_subset ht).2])) (by norm_num)) (Real.exp_pos _).le
  have h0y : 1 ≤ g y := by simpa [g] using hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy2⟩ hy0
  have hmul := mul_le_mul_of_nonneg_right h0y (Real.exp_pos y).le
  rwa [one_mul, show g y * Real.exp y = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 12 by
    dsimp [g]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]] at hmul

private lemma expRatLo_le_exp (r : ℝ) : expRatLo r ≤ Real.exp r := by
  rw [expRatLo_def]; split_ifs with hr0 hr4
  · exact deg4_le_exp_of_nonneg hr0
  · set y : ℝ := -r / 2
    have hle := exp_le_deg4_of_mem_Icc (y := y) (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    have hsq : Real.exp (-r) ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 12) ^ 2 := by
      rw [show Real.exp (-r) = Real.exp y ^ 2 by rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; ring]
      exact pow_le_pow_left₀ (Real.exp_pos y).le hle 2
    rw [show Real.exp r = 1 / Real.exp (-r) by rw [Real.exp_neg, one_div, inv_inv]]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hsq
  · exact (Real.exp_pos r).le

private lemma exp_le_expRatHi {r : ℝ} (hr : r ≤ 2) : Real.exp r ≤ expRatHi r := by
  rw [expRatHi_def]; split_ifs with hr0
  · exact exp_le_deg4_of_mem_Icc hr0 hr
  · set y : ℝ := -r / 2
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hpos_p : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by positivity
    have hsq : (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) ^ 2 ≤ Real.exp (-r) := by
      rw [show Real.exp (-r) = Real.exp y ^ 2 by rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; ring]
      exact pow_le_pow_left₀ hpos_p.le (deg4_le_exp_of_nonneg hy0.le) 2
    rw [show Real.exp r = 1 / Real.exp (-r) by rw [Real.exp_neg, one_div, inv_inv]]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hpos_p) hsq

private lemma exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h0y : 0 ≤ (1 - y + y ^ 2 / 2) * Real.exp y - 1 :=
    nonneg_of_deriv_nonneg_Ici0 (fun t ↦ (1 - t + t ^ 2 / 2) * Real.exp t - 1)
      (fun t ↦ (t ^ 2 / 2) * Real.exp t) (by norm_num)
      (fun t ↦ by
        have hp : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
        exact ((hp.mul (Real.hasDerivAt_exp t)).sub (hasDerivAt_const t 1)).congr_deriv (by ring))
      (fun t _ ↦ by positivity) hy
  have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y)
    (Real.exp_pos (-y)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

private lemma exp_add_exp_neg_ge_two (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private lemma two_mul_le_exp_sub_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    2 * y ≤ Real.exp y - Real.exp (-y) := by
  have h := nonneg_of_deriv_nonneg_Ici0 (fun t ↦ Real.exp t - Real.exp (-t) - 2 * t)
    (fun t ↦ Real.exp t + Real.exp (-t) - 2) (by norm_num)
    (fun t ↦ (((Real.hasDerivAt_exp t).sub (hasDerivAt_exp_neg t)).sub
      ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring))
    (fun t _ ↦ by linarith [exp_add_exp_neg_ge_two t]) hy
  linarith

private lemma two_add_sq_le_exp_add_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
  have h := nonneg_of_deriv_nonneg_Ici0 (fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2)
    (fun t ↦ Real.exp t - Real.exp (-t) - 2 * t) (by norm_num)
    (fun t ↦ ((((Real.hasDerivAt_exp t).add (hasDerivAt_exp_neg t)).sub
      (hasDerivAt_const t 2)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring))
    (fun t ht ↦ by linarith [two_mul_le_exp_sub_exp_neg ht]) hy
  linarith

private lemma exp_add_exp_neg_le_quad {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 3 / 2) :
    Real.exp y + Real.exp (-y) ≤ 2 + (23 / 16 : ℝ) * y ^ 2 := by
  have h1 := exp_le_deg4_of_mem_Icc hy0 (by linarith)
  have h2 := exp_neg_le_quad hy0
  have hsub : 0 ≤ y ^ 2 * (7 / 16 - y / 6 - y ^ 2 / 12) :=
    mul_nonneg (sq_nonneg y) (by nlinarith)
  have hid : (7 / 16 : ℝ) * y ^ 2 - (y ^ 3 / 6 + y ^ 4 / 12) =
      y ^ 2 * (7 / 16 - y / 6 - y ^ 2 / 12) := by ring
  linarith

private lemma cos_sin_taylor_bounds {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - θ ^ 2 / 2 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 ∧
      1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 ≤ Real.cos θ := by
  have h0 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := fun t ht ↦ nonneg_of_deriv_nonneg_Ici0 _ _ (by simp)
    (fun s ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
    (fun s _ ↦ by linarith [Real.cos_le_one s]) ht
  have h1 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici0 _ (fun s ↦ s - Real.sin s) (by norm_num)
      (fun s ↦ ((Real.hasDerivAt_cos s).sub
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv
        (by ring)) h0 ht
  have h2 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici0 _ (fun s ↦ Real.cos s - (1 - s ^ 2 / 2)) (by norm_num)
      (fun s ↦ ((Real.hasDerivAt_sin s).sub
        ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)) h1 ht
  have h3 : ∀ t ≥ 0, 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici0 _ (fun s ↦ Real.sin s - (s - s ^ 3 / 6)) (by norm_num)
      (fun s ↦ ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv
        (by ring)) h2 ht
  have h4 : ∀ t ≥ 0, 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici0 _ (fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (by norm_num)
      (fun s ↦ ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv
        (by ring)) h3 ht
  have h5 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici0 _ (fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) (by norm_num)
      (fun s ↦ ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
        ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
        ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv (by ring)) h4 ht
  exact ⟨by linarith [h1 θ hθ], by linarith [h3 θ hθ], by linarith [h5 θ hθ]⟩

private lemma pi_rat_bounds :
    (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < (31416 / 10000 : ℝ) ∧
      (9869 / 1000 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < (9870 / 1000 : ℝ) := by
  have h1 : (31415 / 10000 : ℝ) < Real.pi := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d4
  have h2 : Real.pi < (31416 / 10000 : ℝ) := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  exact ⟨h1, h2, lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero),
    lt_trans (pow_lt_pow_left₀ h2 Real.pi_pos.le two_ne_zero) (by norm_num)⟩

private lemma b1_coeff_rat_bounds :
    (499 / 1645 : ℝ) < 3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2) ∧
      3 * (1 + epsLarge) / Real.pi ^ 2 < (3003 / 9869 : ℝ) := by
  obtain ⟨-, -, hpi2_lo, hpi2_hi⟩ := pi_rat_bounds
  rw [epsLarge_def]
  refine ⟨?_, ?_⟩
  · have hlt : 3 * (2 - 4 * (1 / 1000 : ℝ)) / (2 * (9870 / 1000 : ℝ)) <
        3 * (2 - 4 * (1 / 1000 : ℝ)) / (2 * Real.pi ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    exact lt_of_eq_of_lt (by norm_num) hlt
  · have hlt : 3 * (1 + (1 / 1000 : ℝ)) / Real.pi ^ 2 <
        3 * (1 + (1 / 1000 : ℝ)) / (9869 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi2_lo
    exact lt_of_lt_of_eq hlt (by norm_num)

private lemma x0_and_t1max_bounds :
    (43301 / 100000 : ℝ) < Real.sqrt 3 / 4 ∧ Real.sqrt 3 / 4 < (43302 / 100000 : ℝ) ∧
      Real.cos (2 * Real.pi * Real.sqrt 3 / 4) < -(9127 / 10000 : ℝ) ∧
      -1 < Real.cos (2 * Real.pi * Real.sqrt 3 / 4) := by
  have hx_lo : (43301 / 100000 : ℝ) < Real.sqrt 3 / 4 := by
    rw [lt_div_iff₀ (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43301 / 100000 * 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx_hi : Real.sqrt 3 / 4 < (43302 / 100000 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43302 / 100000 * 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨_, hpi_hi, -, -⟩ := pi_rat_bounds
  have hcos_eq : Real.cos (2 * Real.pi * Real.sqrt 3 / 4) =
      -Real.cos (Real.pi * (1 - Real.sqrt 3 / 2)) := by
    rw [show 2 * Real.pi * Real.sqrt 3 / 4 = Real.pi - Real.pi * (1 - Real.sqrt 3 / 2) by ring,
      Real.cos_pi_sub]
  set y : ℝ := Real.pi * (1 - Real.sqrt 3 / 2)
  have hy_pos : 0 < y := mul_pos Real.pi_pos (by linarith)
  set y_ub : ℝ := (31416 / 10000 : ℝ) * (1 - 2 * (43301 / 100000 : ℝ))
  have hy_hi : y < y_ub := mul_lt_mul'' hpi_hi (by linarith) Real.pi_pos.le (by linarith)
  have hcos_ge : Real.cos y_ub ≤ Real.cos y :=
    Real.cos_le_cos_of_nonneg_of_le_pi hy_pos.le (by dsimp [y_ub]; linarith) hy_hi.le
  have hcos_gt : (9127 / 10000 : ℝ) < Real.cos y_ub := lt_of_lt_of_le (by dsimp [y_ub]; norm_num)
    (cos_sin_taylor_bounds (θ := y_ub) (by dsimp [y_ub]; norm_num)).2.2
  have hgt_neg1 : -1 < Real.cos (2 * Real.pi * Real.sqrt 3 / 4) := by
    rw [hcos_eq, neg_lt_neg_iff]
    have hlt1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hy_pos.le, by dsimp [y_ub] at hy_hi; linarith⟩ hy_pos
    rwa [Real.cos_zero] at hlt1
  exact ⟨hx_lo, hx_hi, by rw [hcos_eq]; exact neg_lt_neg (lt_of_lt_of_le hcos_gt hcos_ge),
    hgt_neg1⟩

/-! ### 3. Endpoint Slope Bounds, Truncation Lower Bound, and Linearization Envelope -/

private lemma exp_neg_21_div_2_lt : Real.exp (-(21 / 2 : ℝ)) < 1 / 33000 := by
  have hpow : (33000 : ℝ) < Real.exp (21 / 2) := by
    rw [show (21 / 2 : ℝ) = (8 : ℕ) * (21 / 16 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (deg4_le_exp_of_nonneg (by norm_num)) 8)
  rwa [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]

private lemma mul_exp_neg_half_antitone {a : ℝ} (ha : 21 ≤ a) :
    a * Real.exp (-a / 2) ≤ 21 * Real.exp (-(21 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun s ↦ -s * Real.exp (-s / 2)
  have hdg : ∀ s : ℝ, HasDerivAt g ((s / 2 - 1) * Real.exp (-s / 2)) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2 : ℝ) s := (hasDerivAt_neg s).div_const 2
    have hc : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
        (Real.exp (-s / 2) * (-1 / 2 : ℝ)) s := hlin.exp
    exact ((hasDerivAt_neg s).mul hc).congr_deriv (by ring)
  have hm : MonotoneOn g (Ici 21) := monotoneOn_of_deriv_nonneg (convex_Ici 21)
    (fun s _ ↦ (hdg s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hdg s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hdg s).deriv]
      have hs21 : 21 ≤ s := interior_subset hs
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hle := hm le_rfl ha ha
  dsimp [g] at hle; linarith

/-- Explicit lower and upper bounds `\eqref{b1bounds}` on `∂₂ F̃_a(-1, 1)` for `21 ≤ a`. -/
theorem b1FourLarge_bounds {a : ℝ} (ha : 21 ≤ a) :
    0 < b1FourLargeLower a ∧
      b1FourLargeLower a < deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 ∧
      deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 < b1FourLargeUpper a := by
  have ha0 : 0 < a := by linarith
  have ha96 : 96 / 10 ≤ a := by linarith
  have h3a21 : 21 ≤ 3 * a := by linarith
  have h3a96 : 96 / 10 ≤ 3 * a := by linarith
  have h3a2_pos : 0 < 3 * a - 2 := by linarith
  have hderiv_eq : deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 =
      f1Large a (-1) * deriv (f2Large a) 1 - f1Large a 1 * deriv (f2Large a) (-1) := by
    rw [funext fun s₂ ↦ tildeFA2_eq_potA2Large ha0 (-1, s₂), deriv_potA2Large_snd ha0 (-1) 1,
      neg_neg]
  rw [hderiv_eq, f2Large_eq_f1Large_fun]
  have hf1_neg1 := f1Large_neg_one_bounds ha96
  have hf1_1 := f1Large_one_bounds ha96
  have hdf2_1 := deriv_f1Large_one_bounds_ge_21 h3a21
  have hdf2_neg1 := deriv_f1Large_neg_one_bounds h3a96
  have hd_neg1_pos : 0 < deriv (f1Large (3 * a)) (-1) := lt_trans (by positivity) hdf2_neg1.1
  refine ⟨by rw [b1FourLargeLower_def, epsLarge_def]; positivity, ?_, ?_⟩
  · have hprod1 : 2 * Real.exp (-a / 4) * ((1 - epsLarge) * (3 * a) / (2 * Real.pi ^ 2)) <
        f1Large a (-1) * deriv (f1Large (3 * a)) 1 :=
      lt_trans (mul_lt_mul_of_pos_right hf1_neg1.1 (by rw [epsLarge_def]; positivity))
        (mul_lt_mul_of_pos_left hdf2_1.1 (lt_trans (by positivity) hf1_neg1.1))
    have hprod2 : f1Large a 1 * deriv (f1Large (3 * a)) (-1) < (1 + epsLarge) *
        ((3 * a) / (2 * Real.pi ^ 2) * (3 * a - 2 + epsLarge) * Real.exp (-(3 * a) / 4)) :=
      lt_trans (mul_lt_mul_of_pos_right hf1_1.2 hd_neg1_pos)
        (mul_lt_mul_of_pos_left hdf2_neg1.2 (by rw [epsLarge_def]; positivity))
    have htail_small : (1 + epsLarge) * (3 * a - 2 + epsLarge) * Real.exp (-a / 2) <
        2 * epsLarge := by
      have h2 : (1 + epsLarge) * (3 * a - 2 + epsLarge) * Real.exp (-a / 2) ≤
          3 * (1 + epsLarge) * (a * Real.exp (-a / 2)) := by
        have h1 : 3 * a - 2 + epsLarge ≤ 3 * a := by rw [epsLarge_def]; linarith
        have hnn : 0 ≤ (1 + epsLarge) * Real.exp (-a / 2) := by rw [epsLarge_def]; positivity
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left (mul_exp_neg_half_antitone ha)
        (show 0 ≤ 3 * (1 + epsLarge) by rw [epsLarge_def]; positivity)
      have h4 := exp_neg_21_div_2_lt
      rw [epsLarge_def] at h2 h3 ⊢; linarith
    rw [show Real.exp (-(3 * a) / 4) = Real.exp (-a / 4) * Real.exp (-a / 2) by
      rw [← Real.exp_add]; congr 1; ring] at hprod2
    rw [b1FourLargeLower_def]
    have hlow_step : 3 * (2 - 4 * epsLarge) * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2) <
        2 * Real.exp (-a / 4) * ((1 - epsLarge) * (3 * a) / (2 * Real.pi ^ 2)) -
          (1 + epsLarge) * ((3 * a) / (2 * Real.pi ^ 2) * (3 * a - 2 + epsLarge) *
            (Real.exp (-a / 4) * Real.exp (-a / 2))) := by
      rw [show 3 * (2 - 4 * epsLarge) * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2) =
          (3 * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) * (2 - 4 * epsLarge) by ring,
        show 2 * Real.exp (-a / 4) * ((1 - epsLarge) * (3 * a) / (2 * Real.pi ^ 2)) -
            (1 + epsLarge) * ((3 * a) / (2 * Real.pi ^ 2) * (3 * a - 2 + epsLarge) *
              (Real.exp (-a / 4) * Real.exp (-a / 2))) =
          (3 * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) * (2 * (1 - epsLarge) -
            (1 + epsLarge) * (3 * a - 2 + epsLarge) * Real.exp (-a / 2)) by ring]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  · have hneg_pos : 0 < f1Large a 1 * deriv (f1Large (3 * a)) (-1) :=
      mul_pos (lt_trans zero_lt_one hf1_1.1) hd_neg1_pos
    have hprod_up : f1Large a (-1) * deriv (f1Large (3 * a)) 1 <
        (2 * (1 + epsLarge) * Real.exp (-a / 4)) * ((3 * a) / (2 * Real.pi ^ 2)) :=
      lt_trans (mul_lt_mul_of_pos_right hf1_neg1.2 (lt_trans (by rw [epsLarge_def]; positivity)
        hdf2_1.1)) (mul_lt_mul_of_pos_left hdf2_1.2 (by rw [epsLarge_def]; positivity))
    rw [b1FourLargeUpper_def]
    have hid : (2 * (1 + epsLarge) * Real.exp (-a / 4)) * ((3 * a) / (2 * Real.pi ^ 2)) =
        3 * (1 + epsLarge) * a * Real.exp (-a / 4) / Real.pi ^ 2 := by ring
    linarith

/-- Strict lower bound `tildeFT4 a p < tildeFA2 a p` (`\eqref{FtLB4pt}`) on `[-1, 1]²` for
`9.6 ≤ a`. -/
theorem tildeFT4_lt_tildeFA2 {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet (-1) 1 (-1) 1) : tildeFT4 a p < tildeFA2 a p := by
  obtain ⟨hp1, hp2⟩ := mem_rectSet_iff.mp hp
  have ha0 : 0 < a := by linarith
  have h3a : 96 / 10 ≤ 3 * a := by linarith
  have hnp1 : -p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
  have hnp2 : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
  rw [tildeFT4_def, tildeFA2_eq_potA2Large ha0, potA2Large_def, f2Large_eq_f1Large_fun]
  dsimp only
  set x : ℝ := Real.arccos p.1 / (2 * Real.pi)
  set u : ℝ := Real.arccos p.2 / (2 * Real.pi)
  have hx_neg : Real.arccos (-p.1) / (2 * Real.pi) = 1 / 2 - x := by
    rw [Real.arccos_neg]; dsimp [x]; field_simp [Real.pi_ne_zero]
  have hu_neg : Real.arccos (-p.2) / (2 * Real.pi) = 1 / 2 - u := by
    rw [Real.arccos_neg]; dsimp [u]; field_simp [Real.pi_ne_zero]
  have hb1 := (basicvalues ha hp1).1
  have hb2 := (basicvalues h3a hp2).2.2.2.1
  have hb3 := (basicvalues ha hnp1).2.2.2.1
  have hb4 := (basicvalues h3a hnp2).2.2.2.1
  change _ < _ at hb1 hb2 hb3 hb4; rw [hx_neg] at hb3; rw [hu_neg] at hb4
  have hterm1 : (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) *
      Real.exp (-3 * a * u ^ 2) < f1Large a p.1 * f1Large (3 * a) p.2 := by
    rw [show -3 * a * u ^ 2 = -(3 * a) * u ^ 2 by ring]
    exact lt_trans (mul_lt_mul_of_pos_right hb1 (Real.exp_pos _))
      (mul_lt_mul_of_pos_left hb2 (lt_trans (add_pos (Real.exp_pos _) (Real.exp_pos _)) hb1))
  have hterm2 : Real.exp (-a * ((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2)) <
      f1Large a (-p.1) * f1Large (3 * a) (-p.2) := by
    rw [show -a * ((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2) =
      -a * (1 / 2 - x) ^ 2 + -(3 * a) * (1 / 2 - u) ^ 2 by ring, Real.exp_add]
    exact lt_trans (mul_lt_mul_of_pos_right hb3 (Real.exp_pos _))
      (mul_lt_mul_of_pos_left hb4 (lt_trans (Real.exp_pos _) hb3))
  linarith

/-- Envelope chain `g4Large ≤ g4Linearized ≤ g4Star` (`\eqref{gfinal}`) verifying assumption
`(1)` of Lemma `linearizationlemma` on `[-1, c'] × [d', d]` for `c' ≤ 0`, `0 ≤ d' ≤ d ≤ 1`,
and `21 ≤ a`. -/
theorem g4Large_le_g4Linearized_and_g4Star {c' d' d a : ℝ} (hc' : c' ≤ 0)
    (hd'0 : 0 ≤ d') (hdd : d' ≤ d) (_hd1 : d ≤ 1) (ha : 21 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet (-1) c' d' d) :
    g4Large a p ≤ g4Linearized a (-1) d p ∧
      g4Linearized a (-1) d p ≤ g4Star a (-1) d p ∧
      (g4Large a p = g4Linearized a (-1) d p ↔ p.1 = -1 ∨ p.2 = d) := by
  obtain ⟨hp1, hp2⟩ := mem_rectSet_iff.mp hp
  have ha0 : 0 < a := by linarith
  have ha96 : 96 / 10 ≤ a := by linarith
  obtain ⟨hbL_pos, hbL, hbU⟩ := b1FourLarge_bounds ha
  set b₁ : ℝ := deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1
  have hb₁_pos : 0 < b₁ := lt_trans hbL_pos hbL
  have hdiff : g4Linearized a (-1) d p - g4Large a p = b₁ * (p.1 + 1) * (d - p.2) := by
    rw [g4Linearized_def]; dsimp [b₁]; ring
  have h1 : g4Large a p ≤ g4Linearized a (-1) d p := by
    have hnn : 0 ≤ b₁ * (p.1 + 1) * (d - p.2) :=
      mul_nonneg (mul_nonneg hb₁_pos.le (by linarith [hp1.1])) (by linarith [hp2.2])
    linarith
  have hiff : g4Large a p = g4Linearized a (-1) d p ↔ p.1 = -1 ∨ p.2 = d := by
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hz : b₁ * ((p.1 + 1) * (d - p.2)) = 0 := by linarith
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb₁_pos.ne') with h1' | h2'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h1' | h2')
      · rw [h1', show (-1 : ℝ) + 1 = 0 by ring, mul_zero, zero_mul] at hdiff; linarith
      · rw [h2', sub_self, mul_zero] at hdiff; linarith
  refine ⟨h1, ?_, hiff⟩
  have hf_val : tildeFA2 a (-1, 1) < 2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) := by
    rw [tildeFA2_eq_potA2Large ha0, potA2Large_def, neg_neg]
    have hp_a : f1Large a (-1) * f2Large a 1 <
        (2 * (1 + epsLarge) * Real.exp (-a / 4)) * (1 + epsLarge) :=
      lt_trans (mul_lt_mul_of_pos_right (f1Large_neg_one_bounds ha96).2
          (f2Large_pos ha0 (by norm_num)))
        (mul_lt_mul_of_pos_left (f2Large_one_bounds ha96).2 (by rw [epsLarge_def]; positivity))
    have hp_b : f1Large a 1 * f2Large a (-1) <
        (1 + epsLarge) * (2 * (1 + epsLarge) * Real.exp (-3 * a / 4)) :=
      lt_trans (mul_lt_mul_of_pos_right (f1Large_one_bounds ha96).2 (f2Large_pos ha0 le_rfl))
        (mul_lt_mul_of_pos_left (f2Large_neg_one_bounds ha96).2
          (by rw [epsLarge_def]; positivity))
    have hexp_eps : Real.exp (-a / 2) < epsLarge :=
      lt_trans (lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_21_div_2_lt)
        (by rw [epsLarge_def]; norm_num)
    rw [show Real.exp (-3 * a / 4) = Real.exp (-a / 4) * Real.exp (-a / 2) by
      rw [← Real.exp_add]; congr 1; ring] at hp_b
    calc f1Large a (-1) * f2Large a 1 + f1Large a 1 * f2Large a (-1)
        < 2 * (1 + epsLarge) ^ 2 * Real.exp (-a / 4) * (1 + Real.exp (-a / 2)) := by linarith
      _ < 2 * (1 + epsLarge) ^ 2 * Real.exp (-a / 4) * (1 + epsLarge) :=
          mul_lt_mul_of_pos_left (by linarith) (by rw [epsLarge_def]; positivity)
      _ = 2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) := by ring
  rw [show g4Linearized a (-1) d p =
      tildeFA2 a (-1, 1) + b₁ * p.2 * (p.2 - 1) + b₁ * (d * p.1) + d * b₁ by
      rw [g4Linearized_def, g4Large_def]; dsimp [b₁]; ring,
    show g4Star a (-1) d p = 2 * (1 + epsLarge) ^ 3 * Real.exp (-a / 4) +
      b1FourLargeLower a * p.2 * (p.2 - 1) + b1FourLargeLower a * (d * p.1) +
      d * b1FourLargeUpper a by rw [g4Star_def]; ring]
  have hm1 : b₁ * (p.2 * (p.2 - 1)) ≤ b1FourLargeLower a * (p.2 * (p.2 - 1)) :=
    mul_le_mul_of_nonpos_right hbL.le
      (mul_nonpos_of_nonneg_of_nonpos (le_trans hd'0 hp2.1) (by linarith [hp2.2]))
  have hm2 : b₁ * (d * p.1) ≤ b1FourLargeLower a * (d * p.1) :=
    mul_le_mul_of_nonpos_right hbL.le
      (mul_nonpos_of_nonneg_of_nonpos (le_trans hd'0 hdd) (le_trans hp1.2 hc'))
  have hm3 : d * b₁ ≤ d * b1FourLargeUpper a :=
    mul_le_mul_of_nonneg_left hbU.le (le_trans hd'0 hdd)
  linarith

/-! ### 4. Parameter Convexity and Universal Segment Reduction (`\eqref{partialaCond21}`) -/

private noncomputable def g4StarSlope (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2)) * p.2 * (p.2 - 1) +
    (3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2)) * (d * p.1) +
    d * (3 * (1 + epsLarge) / Real.pi ^ 2)

private lemma exp_quarter_mul_diff_eq (a d : ℝ) (p : ℝ × ℝ) :
    let x := Real.arccos p.1 / (2 * Real.pi)
    let u := Real.arccos p.2 / (2 * Real.pi)
    let E₁ := x ^ 2 + 3 * u ^ 2 - 1 / 4
    let E₂ := (x - 1) ^ 2 + 3 * u ^ 2 - 1 / 4
    let E₃ := (1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4
    Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p) =
      Real.exp (-E₁ * a) + Real.exp (-E₂ * a) + Real.exp (-E₃ * a) -
        (2 * (1 + epsLarge) ^ 3 + g4StarSlope d p * a) := by
  dsimp only
  set x := Real.arccos p.1 / (2 * Real.pi)
  set u := Real.arccos p.2 / (2 * Real.pi)
  have hft : Real.exp (a / 4) * tildeFT4 a p =
      Real.exp (-(x ^ 2 + 3 * u ^ 2 - 1 / 4) * a) +
        Real.exp (-((x - 1) ^ 2 + 3 * u ^ 2 - 1 / 4) * a) +
        Real.exp (-((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4) * a) := by
    rw [tildeFT4_def]; dsimp only
    change Real.exp (a / 4) * ((Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) *
      Real.exp (-3 * a * u ^ 2) + Real.exp (-a * ((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2))) = _
    rw [mul_add, add_mul, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  have hgs : Real.exp (a / 4) * g4Star a (-1) d p =
      2 * (1 + epsLarge) ^ 3 + g4StarSlope d p * a := by
    rw [g4Star_def, b1FourLargeLower_def, b1FourLargeUpper_def, g4StarSlope]
    have hexp1 : Real.exp (a / 4) * Real.exp (-a / 4) = 1 := by
      rw [← Real.exp_add, show a / 4 + -a / 4 = 0 by ring, Real.exp_zero]
    calc Real.exp (a / 4) * _
        = (Real.exp (a / 4) * Real.exp (-a / 4)) * (2 * (1 + epsLarge) ^ 3 +
            ((3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2)) * p.2 * (p.2 - 1) +
              (3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2)) * (d * p.1) +
              d * (3 * (1 + epsLarge) / Real.pi ^ 2)) * a) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = _ := by rw [hexp1, one_mul]
  rw [mul_sub, hft, hgs]

private def partialaCondAt (d : ℝ) (p : ℝ × ℝ) : Prop :=
  ConvexOn ℝ (Ici 21) (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p)) ∧
    0 ≤ tildeFT4 21 p - g4Star 21 (-1) d p ∧
    ∃ d₀ ≥ 0, HasDerivAt (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p)) d₀ 21

private lemma partialaCond_of_exp_bounds {d : ℝ} {p : ℝ × ℝ}
    (hval :
      let x := Real.arccos p.1 / (2 * Real.pi)
      let u := Real.arccos p.2 / (2 * Real.pi)
      2 * (1 + epsLarge) ^ 3 + 21 * g4StarSlope d p ≤
        Real.exp (-21 * (x ^ 2 + 3 * u ^ 2 - 1 / 4)) +
          Real.exp (-21 * ((x - 1) ^ 2 + 3 * u ^ 2 - 1 / 4)) +
          Real.exp (-21 * ((1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4)))
    (hder :
      let x := Real.arccos p.1 / (2 * Real.pi)
      let u := Real.arccos p.2 / (2 * Real.pi)
      let E₁ := x ^ 2 + 3 * u ^ 2 - 1 / 4
      let E₂ := (x - 1) ^ 2 + 3 * u ^ 2 - 1 / 4
      let E₃ := (1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4
      g4StarSlope d p ≤
        -E₁ * Real.exp (-21 * E₁) - E₂ * Real.exp (-21 * E₂) - E₃ * Real.exp (-21 * E₃)) :
    partialaCondAt d p := by
  dsimp only at hval hder
  set x := Real.arccos p.1 / (2 * Real.pi)
  set u := Real.arccos p.2 / (2 * Real.pi)
  set E₁ := x ^ 2 + 3 * u ^ 2 - 1 / 4
  set E₂ := (x - 1) ^ 2 + 3 * u ^ 2 - 1 / 4
  set E₃ := (1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4
  have hfun : (fun a : ℝ ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p)) =
      fun a : ℝ ↦ Real.exp (-E₁ * a) + Real.exp (-E₂ * a) + Real.exp (-E₃ * a) +
        (-2 * (1 + epsLarge) ^ 3 + -g4StarSlope d p * a) := funext fun a ↦ by
    have h := exp_quarter_mul_diff_eq a d p; dsimp only at h
    change Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) d p) = _; linarith
  have hc1 : ConvexOn ℝ (Ici 21) (fun a : ℝ ↦ Real.exp (-E₁ * a)) := by
    simpa only [one_mul] using convexOn_Ici_const_mul_exp zero_le_one (-E₁) 21
  have hc2 : ConvexOn ℝ (Ici 21) (fun a : ℝ ↦ Real.exp (-E₂ * a)) := by
    simpa only [one_mul] using convexOn_Ici_const_mul_exp zero_le_one (-E₂) 21
  have hc3 : ConvexOn ℝ (Ici 21) (fun a : ℝ ↦ Real.exp (-E₃ * a)) := by
    simpa only [one_mul] using convexOn_Ici_const_mul_exp zero_le_one (-E₃) 21
  have hc_aff : ConvexOn ℝ (Ici 21) (fun a : ℝ ↦ -2 * (1 + epsLarge) ^ 3 + -g4StarSlope d p * a) :=
    ⟨convex_Ici 21, fun a _ b _ α β _ _ hαβ ↦ by
      simp only [smul_eq_mul]; exact le_of_eq (by linear_combination 2 * (1 + epsLarge) ^ 3 * hαβ)⟩
  refine ⟨by rw [hfun]; exact ((hc1.add hc2).add hc3).add hc_aff, ?_, ?_⟩
  · have h21 := exp_quarter_mul_diff_eq 21 d p; dsimp only at h21
    have hnn : 0 ≤ Real.exp (21 / 4 : ℝ) * (tildeFT4 21 p - g4Star 21 (-1) d p) := by
      rw [h21, show -E₁ * 21 = -21 * E₁ by ring, show -E₂ * 21 = -21 * E₂ by ring,
        show -E₃ * 21 = -21 * E₃ by ring]; linarith
    exact nonneg_of_mul_nonneg_right hnn (Real.exp_pos _)
  · refine ⟨-E₁ * Real.exp (-21 * E₁) - E₂ * Real.exp (-21 * E₂) - E₃ * Real.exp (-21 * E₃) -
        g4StarSlope d p, by linarith, ?_⟩
    rw [hfun]
    have hd (E : ℝ) : HasDerivAt (fun a : ℝ ↦ Real.exp (-E * a)) (-E * Real.exp (-21 * E)) 21 :=
      ((Real.hasDerivAt_exp (-E * 21)).comp 21 ((hasDerivAt_id 21).const_mul (-E))).congr_deriv
        (by rw [show -E * 21 = -21 * E by ring]; ring)
    have hd4 : HasDerivAt (fun a : ℝ ↦ -2 * (1 + epsLarge) ^ 3 + -g4StarSlope d p * a)
        (-g4StarSlope d p) 21 :=
      ((hasDerivAt_const (21 : ℝ) (-2 * (1 + epsLarge) ^ 3)).add
        ((hasDerivAt_id 21).const_mul (-g4StarSlope d p))).congr_deriv (by ring)
    exact ((((hd E₁).add (hd E₂)).add (hd E₃)).add hd4).congr_deriv (by ring)

/-! ### 5. Universal Vertical-Subinterval and Horizontal-Segment Lemmas -/

private lemma neg_mul_exp_ge_rat {E lo hi : ℝ} (hlo : lo ≤ E) (hhi : E ≤ hi)
    (hlo_range : -21 * lo ≤ 2) :
    (if hi ≤ 0 then -hi * expRatLo (-21 * hi) else -hi * expRatHi (-21 * lo)) ≤
      -E * Real.exp (-21 * E) := by
  split_ifs with hsign
  · exact le_trans (mul_le_mul_of_nonneg_left
      (le_trans (expRatLo_le_exp _) (Real.exp_le_exp.mpr (by linarith))) (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have h1 : Real.exp (-21 * E) ≤ expRatHi (-21 * lo) :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) (exp_le_expRatHi hlo_range)
    exact le_trans (mul_le_mul_of_nonpos_left h1 (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

private lemma arccos_div_two_pi_enclosure {t u_lo u_hi : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hlo0 : 0 ≤ u_lo) (hord : u_lo ≤ u_hi) (hhi : u_hi ≤ 1 / 4)
    (hcos_lo : t < 1 - (2 * (31416 / 10000 : ℝ) * u_lo) ^ 2 / 2 +
      (2 * (31416 / 10000 : ℝ) * u_lo) ^ 4 / 24 - (2 * (31416 / 10000 : ℝ) * u_lo) ^ 6 / 720)
    (hcos_hi : 1 - (2 * (31415 / 10000 : ℝ) * u_hi) ^ 2 / 2 +
      (2 * (31415 / 10000 : ℝ) * u_hi) ^ 4 / 24 < t) :
    Real.arccos t / (2 * Real.pi) ∈ Icc u_lo u_hi := by
  obtain ⟨hpi_lo, hpi_hi, -, -⟩ := pi_rat_bounds
  have hu_hi0 : 0 ≤ u_hi := le_trans hlo0 hord
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), mul_comm u_lo]
    have h_ang_le : 2 * Real.pi * u_lo ≤ 2 * (31416 / 10000 : ℝ) * u_lo :=
      mul_le_mul_of_nonneg_right (by linarith) hlo0
    have hc_lt : Real.cos (Real.arccos t) < Real.cos (2 * Real.pi * u_lo) := by
      rw [Real.cos_arccos ht.1 ht.2]
      have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h_ang_le
      have hc2 := (cos_sin_taylor_bounds (θ := 2 * (31416 / 10000 : ℝ) * u_lo) (by positivity)).2.2
      linarith
    by_contra hlt; push Not at hlt
    linarith [Real.strictAntiOn_cos ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
      ⟨by positivity, by linarith⟩ hlt]
  · rw [div_le_iff₀ (by positivity), mul_comm u_hi]
    have h_ang_ge : 2 * (31415 / 10000 : ℝ) * u_hi ≤ 2 * Real.pi * u_hi :=
      mul_le_mul_of_nonneg_right (by linarith) hu_hi0
    have hu_pi : 2 * Real.pi * u_hi ≤ Real.pi := by
      have h := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    have hc_gt : Real.cos (2 * Real.pi * u_hi) < Real.cos (Real.arccos t) := by
      rw [Real.cos_arccos ht.1 ht.2]
      have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hu_pi h_ang_ge
      have hc2 := (cos_sin_taylor_bounds (θ := 2 * (31415 / 10000 : ℝ) * u_hi) (by positivity)).2.1
      linarith
    by_contra hgt; push Not at hgt
    linarith [Real.strictAntiOn_cos ⟨by positivity, hu_pi⟩
      ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩ hgt]

@[irreducible] private noncomputable def vertCheckHyp (d u_a u_b : ℝ) : Prop :=
  let E1_lo := 3 * u_a ^ 2 - 1 / 16
  let E1_hi := 3 * u_b ^ 2 - 1 / 16
  let E2_lo := 15 / 16 - 2 * (43302 / 100000 : ℝ) + 3 * u_a ^ 2
  let E2_hi := 15 / 16 - 2 * (43301 / 100000 : ℝ) + 3 * u_b ^ 2
  let E3_lo := 3 / 16 - (43302 / 100000 : ℝ) + 3 * (1 / 2 - u_b) ^ 2
  let E3_hi := 3 / 16 - (43301 / 100000 : ℝ) + 3 * (1 / 2 - u_a) ^ 2
  let t2_hi := 1 - (2 * (31415 / 10000 : ℝ) * u_a) ^ 2 / 2 +
    (2 * (31415 / 10000 : ℝ) * u_a) ^ 4 / 24
  let g_lin_hi := (499 / 1645 : ℝ) * t2_hi * (t2_hi - 1) -
    (499 / 1645 : ℝ) * d * (9127 / 10000 : ℝ) + d * (3003 / 9869 : ℝ)
  2 * (1 + 1 / 1000 : ℝ) ^ 3 + 21 * g_lin_hi ≤
      expRatLo (-21 * E1_hi) + expRatLo (-21 * E2_hi) + expRatLo (-21 * E3_hi) ∧
    g_lin_hi ≤
      (if E1_hi ≤ 0 then -E1_hi * expRatLo (-21 * E1_hi) else -E1_hi * expRatHi (-21 * E1_lo)) +
      (if E2_hi ≤ 0 then -E2_hi * expRatLo (-21 * E2_hi) else -E2_hi * expRatHi (-21 * E2_lo)) +
      (if E3_hi ≤ 0 then -E3_hi * expRatLo (-21 * E3_hi) else -E3_hi * expRatHi (-21 * E3_lo))

private lemma vertCheckHyp_def (d u_a u_b : ℝ) :
    vertCheckHyp d u_a u_b =
      let E1_lo := 3 * u_a ^ 2 - 1 / 16
      let E1_hi := 3 * u_b ^ 2 - 1 / 16
      let E2_lo := 15 / 16 - 2 * (43302 / 100000 : ℝ) + 3 * u_a ^ 2
      let E2_hi := 15 / 16 - 2 * (43301 / 100000 : ℝ) + 3 * u_b ^ 2
      let E3_lo := 3 / 16 - (43302 / 100000 : ℝ) + 3 * (1 / 2 - u_b) ^ 2
      let E3_hi := 3 / 16 - (43301 / 100000 : ℝ) + 3 * (1 / 2 - u_a) ^ 2
      let t2_hi := 1 - (2 * (31415 / 10000 : ℝ) * u_a) ^ 2 / 2 +
        (2 * (31415 / 10000 : ℝ) * u_a) ^ 4 / 24
      let g_lin_hi := (499 / 1645 : ℝ) * t2_hi * (t2_hi - 1) -
        (499 / 1645 : ℝ) * d * (9127 / 10000 : ℝ) + d * (3003 / 9869 : ℝ)
      (2 * (1 + 1 / 1000 : ℝ) ^ 3 + 21 * g_lin_hi ≤
          expRatLo (-21 * E1_hi) + expRatLo (-21 * E2_hi) + expRatLo (-21 * E3_hi) ∧
        g_lin_hi ≤
          (if E1_hi ≤ 0 then -E1_hi * expRatLo (-21 * E1_hi)
            else -E1_hi * expRatHi (-21 * E1_lo)) +
          (if E2_hi ≤ 0 then -E2_hi * expRatLo (-21 * E2_hi)
            else -E2_hi * expRatHi (-21 * E2_lo)) +
          (if E3_hi ≤ 0 then -E3_hi * expRatLo (-21 * E3_hi)
            else -E3_hi * expRatHi (-21 * E3_lo))) := by
  unfold vertCheckHyp; rfl

private lemma two_pi_sqrt3_div_4_le_pi : 2 * Real.pi * Real.sqrt 3 / 4 ≤ Real.pi := by
  have hx_hi := x0_and_t1max_bounds.2.1
  have h := mul_le_mul_of_nonneg_left
    (le_trans hx_hi.le (by norm_num : (43302 / 100000 : ℝ) ≤ 1 / 2))
    (by positivity : 0 ≤ 2 * Real.pi)
  linarith

private lemma vert_subinterval_check (d u_a u_b : ℝ) {t₂ : ℝ} (hd0 : 0 ≤ d) (hua0 : 0 ≤ u_a)
    (hub_max : u_b ≤ 1 / 6) (ht₂ : t₂ ∈ Icc (1 / 2 : ℝ) 1)
    (hu : Real.arccos t₂ / (2 * Real.pi) ∈ Icc u_a u_b) (hnum : vertCheckHyp d u_a u_b) :
    partialaCondAt d (Real.cos (2 * Real.pi * Real.sqrt 3 / 4), t₂) := by
  set c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
  obtain ⟨hx_lo, hx_hi, hc'_ub, -⟩ := x0_and_t1max_bounds
  obtain ⟨hpi_lo, -, -, -⟩ := pi_rat_bounds
  obtain ⟨hcL_lo, hcU_hi⟩ := b1_coeff_rat_bounds
  have hx_eq : Real.arccos c' / (2 * Real.pi) = Real.sqrt 3 / 4 := by
    dsimp [c']; rw [Real.arccos_cos (by positivity) two_pi_sqrt3_div_4_le_pi]
    field_simp [Real.pi_ne_zero]
  have hx_sq : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set u := Real.arccos t₂ / (2 * Real.pi)
  have hu_sq_lo : u_a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hua0 hu.1 2
  have hu_sq_hi : u ^ 2 ≤ u_b ^ 2 := pow_le_pow_left₀ (le_trans hua0 hu.1) hu.2 2
  have h12u_lo : (1 / 2 - u_b) ^ 2 ≤ (1 / 2 - u) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [hu.2]) 2
  have h12u_hi : (1 / 2 - u) ^ 2 ≤ (1 / 2 - u_a) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hu.2]) (by linarith [hu.1]) 2
  set E₁ := (Real.sqrt 3 / 4) ^ 2 + 3 * u ^ 2 - 1 / 4
  set E₂ := (Real.sqrt 3 / 4 - 1) ^ 2 + 3 * u ^ 2 - 1 / 4
  set E₃ := (1 / 2 - Real.sqrt 3 / 4) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4
  have hE1 : 3 * u_a ^ 2 - 1 / 16 ≤ E₁ ∧ E₁ ≤ 3 * u_b ^ 2 - 1 / 16 := by
    dsimp [E₁]; rw [hx_sq]; exact ⟨by linarith, by linarith⟩
  have hE2 : 15 / 16 - 2 * (43302 / 100000 : ℝ) + 3 * u_a ^ 2 ≤ E₂ ∧
      E₂ ≤ 15 / 16 - 2 * (43301 / 100000 : ℝ) + 3 * u_b ^ 2 := by
    have hid : (Real.sqrt 3 / 4 - 1) ^ 2 - 1 / 4 = 15 / 16 - 2 * (Real.sqrt 3 / 4) := by
      linear_combination hx_sq
    dsimp [E₂]; exact ⟨by linarith, by linarith⟩
  have hE3 : 3 / 16 - (43302 / 100000 : ℝ) + 3 * (1 / 2 - u_b) ^ 2 ≤ E₃ ∧
      E₃ ≤ 3 / 16 - (43301 / 100000 : ℝ) + 3 * (1 / 2 - u_a) ^ 2 := by
    have hid : (1 / 2 - Real.sqrt 3 / 4) ^ 2 - 1 / 4 = 3 / 16 - Real.sqrt 3 / 4 := by
      linear_combination hx_sq
    dsimp [E₃]; exact ⟨by linarith, by linarith⟩
  generalize ht2_hi_def :
      1 - (2 * (31415 / 10000 : ℝ) * u_a) ^ 2 / 2 + (2 * (31415 / 10000 : ℝ) * u_a) ^ 4 / 24 =
      t2_hi
  have ht2_le_hi : t₂ ≤ t2_hi := by
    rw [← ht2_hi_def]
    have ht₂_eq : t₂ = Real.cos (2 * Real.pi * u) := by
      dsimp [u]
      rw [mul_div_cancel₀ _ (by positivity), Real.cos_arccos (by linarith [ht₂.1]) ht₂.2]
    have hang_le : 2 * (31415 / 10000 : ℝ) * u_a ≤ 2 * Real.pi * u :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hua0)
        (mul_le_mul_of_nonneg_left hu.1 (by positivity))
    have hu_pi : 2 * Real.pi * u ≤ Real.pi := by
      have h := mul_le_mul_of_nonneg_left (le_trans hu.2 hub_max) (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hu_pi hang_le
    have hc2 := (cos_sin_taylor_bounds (θ := 2 * (31415 / 10000 : ℝ) * u_a) (by positivity)).2.1
    rw [ht₂_eq]; exact le_trans hc1 hc2
  have ht2_hi_le_one : t2_hi ≤ 1 := by
    rw [← ht2_hi_def]
    set θ := 2 * (31415 / 10000 : ℝ) * u_a
    have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ : θ ≤ 31415 / 30000 := by dsimp [θ]; linarith [hu.1, hu.2, hub_max]
    have hθ2 : θ ^ 2 ≤ 2 := le_trans (pow_le_pow_left₀ hθ0 hθ 2) (by norm_num)
    have h0 : 0 ≤ θ ^ 2 * (12 - θ ^ 2) := mul_nonneg (sq_nonneg θ) (by linarith)
    have hid : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 = 1 - θ ^ 2 * (12 - θ ^ 2) / 24 := by ring
    linarith
  have ht2_quad_le : t₂ * (t₂ - 1) ≤ t2_hi * (t2_hi - 1) ∧ t2_hi * (t2_hi - 1) ≤ 0 := by
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (by linarith [ht₂.1]) (by linarith)⟩
    have hnn : 0 ≤ (t2_hi - t₂) * (t2_hi + t₂ - 1) :=
      mul_nonneg (by linarith) (by linarith [ht₂.1])
    have hid : t2_hi * (t2_hi - 1) - t₂ * (t₂ - 1) = (t2_hi - t₂) * (t2_hi + t₂ - 1) := by ring
    linarith
  have hslope_le : g4StarSlope d (c', t₂) ≤ (499 / 1645 : ℝ) * t2_hi * (t2_hi - 1) -
      (499 / 1645 : ℝ) * d * (9127 / 10000 : ℝ) + d * (3003 / 9869 : ℝ) := by
    rw [g4StarSlope]; dsimp only
    have hcL_pos : 0 < 3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2) := lt_trans (by norm_num) hcL_lo
    have hm1 : (3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2)) * (t₂ * (t₂ - 1)) ≤
        (499 / 1645 : ℝ) * (t2_hi * (t2_hi - 1)) :=
      le_trans (mul_le_mul_of_nonneg_left ht2_quad_le.1 hcL_pos.le)
        (mul_le_mul_of_nonpos_right hcL_lo.le ht2_quad_le.2)
    have hm2 : (3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2)) * (d * c') ≤
        -(499 / 1645 : ℝ) * d * (9127 / 10000 : ℝ) := by
      have hdc' : d * c' ≤ d * -(9127 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hc'_ub.le hd0
      have hd_np : d * -(9127 / 10000 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd0 (by norm_num)
      linarith [le_trans (mul_le_mul_of_nonneg_left hdc' hcL_pos.le)
        (mul_le_mul_of_nonpos_right hcL_lo.le hd_np)]
    linarith [mul_le_mul_of_nonneg_left hcU_hi.le hd0]
  have he1 : expRatLo (-21 * (3 * u_b ^ 2 - 1 / 16)) ≤ Real.exp (-21 * E₁) :=
    le_trans (expRatLo_le_exp _) (Real.exp_le_exp.mpr (by linarith [hE1.2]))
  have he2 : expRatLo (-21 * (15 / 16 - 2 * (43301 / 100000 : ℝ) + 3 * u_b ^ 2)) ≤
      Real.exp (-21 * E₂) :=
    le_trans (expRatLo_le_exp _) (Real.exp_le_exp.mpr (by linarith [hE2.2]))
  have he3 : expRatLo (-21 * (3 / 16 - (43301 / 100000 : ℝ) + 3 * (1 / 2 - u_a) ^ 2)) ≤
      Real.exp (-21 * E₃) :=
    le_trans (expRatLo_le_exp _) (Real.exp_le_exp.mpr (by linarith [hE3.2]))
  have h13_ub : (1 / 3 : ℝ) ^ 2 ≤ (1 / 2 - u_b) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hub_max]) 2
  have hd1 := neg_mul_exp_ge_rat hE1.1 hE1.2 (by linarith [sq_nonneg u_a])
  have hd2 := neg_mul_exp_ge_rat hE2.1 hE2.2 (by linarith [sq_nonneg u_a])
  have hd3 := neg_mul_exp_ge_rat hE3.1 hE3.2 (by linarith [h13_ub])
  rw [vertCheckHyp_def] at hnum; dsimp only at hnum; rw [ht2_hi_def] at hnum
  obtain ⟨hval_num, hder_num⟩ := hnum
  refine partialaCond_of_exp_bounds ?_ ?_
  · dsimp only; rw [hx_eq, epsLarge_def]
    change 2 * (1 + 1 / 1000 : ℝ) ^ 3 + 21 * g4StarSlope d (c', t₂) ≤
      Real.exp (-21 * E₁) + Real.exp (-21 * E₂) + Real.exp (-21 * E₃)
    exact le_trans (by linarith only [hslope_le])
      (le_trans hval_num (add_le_add (add_le_add he1 he2) he3))
  · dsimp only; rw [hx_eq]
    change g4StarSlope d (c', t₂) ≤
      -E₁ * Real.exp (-21 * E₁) - E₂ * Real.exp (-21 * E₂) - E₃ * Real.exp (-21 * E₃)
    have hsum := add_le_add (add_le_add hd1 hd2) hd3
    exact le_trans (le_trans hslope_le hder_num) (le_of_le_of_eq hsum (by ring))

private lemma concave_quad_nonneg_on_Icc {A B C z_max z : ℝ} (hA : A ≤ 0)
    (h0 : 0 ≤ C) (hz_max : 0 ≤ A * z_max ^ 2 + B * z_max + C) (hz : z ∈ Icc 0 z_max) :
    0 ≤ A * z ^ 2 + B * z + C := by
  rcases eq_or_lt_of_le (le_trans hz.1 hz.2) with hzm0 | hzm_pos
  · rw [le_antisymm (hz.2.trans hzm0.symm.le) hz.1]; ring_nf; exact h0
  · set t := z / z_max
    have ht0 : 0 ≤ t := div_nonneg hz.1 hzm_pos.le
    have ht1 : t ≤ 1 := (div_le_one hzm_pos).mpr hz.2
    rw [show z = t * z_max by dsimp [t]; rw [div_mul_cancel₀ _ hzm_pos.ne'],
      show A * (t * z_max) ^ 2 + B * (t * z_max) + C =
        (1 - t) * C + t * (A * z_max ^ 2 + B * z_max + C) + (-A) * z_max ^ 2 * t * (1 - t) by ring]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg ht0 hz_max))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg z_max)) ht0) (by linarith))

@[irreducible] private noncomputable def horizCheckHyp (d t₂ u_lo u_hi : ℝ) : Prop :=
  let z_max : ℝ := 9 / 2000
  let A_lo := expRatLo (-63 * u_hi ^ 2)
  let B_lo := expRatLo (-21 * (3 * (1 / 2 - u_lo) ^ 2 - 1 / 4))
  let A_hi := expRatHi (-63 * u_lo ^ 2)
  let E3_lo := 3 * (1 / 2 - u_hi) ^ 2 - 1 / 4
  let E3_hi := z_max + 3 * (1 / 2 - u_lo) ^ 2 - 1 / 4
  2 * (1 + 1 / 1000 : ℝ) ^ 3 +
      21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d + d * (3003 / 9869 : ℝ)) ≤
    2 * A_lo + B_lo ∧
  2 * (1 + 1 / 1000 : ℝ) ^ 3 +
      21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
        (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * z_max) + d * (3003 / 9869 : ℝ)) ≤
    (1 - 21 * z_max) * (A_lo * (2 + 441 * z_max) + B_lo) ∧
  -6 * u_hi ^ 2 + max 0 (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) * z_max ≤ 0 ∧
  (499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d + d * (3003 / 9869 : ℝ) ≤
    A_hi * (-6 * u_hi ^ 2) - E3_hi * expRatHi (-21 * E3_lo) ∧
  (499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
      (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * z_max) + d * (3003 / 9869 : ℝ) ≤
    A_hi * (42 * z_max - (3 * u_hi ^ 2 + z_max) * (2 + (23 / 16 : ℝ) * 441 * z_max)) -
      E3_hi * expRatHi (-21 * E3_lo)

private lemma horizCheckHyp_def (d t₂ u_lo u_hi : ℝ) :
    horizCheckHyp d t₂ u_lo u_hi =
      let z_max : ℝ := 9 / 2000
      let A_lo := expRatLo (-63 * u_hi ^ 2)
      let B_lo := expRatLo (-21 * (3 * (1 / 2 - u_lo) ^ 2 - 1 / 4))
      let A_hi := expRatHi (-63 * u_lo ^ 2)
      let E3_lo := 3 * (1 / 2 - u_hi) ^ 2 - 1 / 4
      let E3_hi := z_max + 3 * (1 / 2 - u_lo) ^ 2 - 1 / 4
      (2 * (1 + 1 / 1000 : ℝ) ^ 3 + 21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) -
            (499 / 1645 : ℝ) * d + d * (3003 / 9869 : ℝ)) ≤ 2 * A_lo + B_lo ∧
        2 * (1 + 1 / 1000 : ℝ) ^ 3 + 21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
            (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * z_max) +
            d * (3003 / 9869 : ℝ)) ≤ (1 - 21 * z_max) * (A_lo * (2 + 441 * z_max) + B_lo) ∧
        -6 * u_hi ^ 2 + max 0 (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) * z_max ≤ 0 ∧
        (499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d + d * (3003 / 9869 : ℝ) ≤
          A_hi * (-6 * u_hi ^ 2) - E3_hi * expRatHi (-21 * E3_lo) ∧
        (499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
            (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * z_max) +
            d * (3003 / 9869 : ℝ) ≤
          A_hi * (42 * z_max - (3 * u_hi ^ 2 + z_max) * (2 + (23 / 16 : ℝ) * 441 * z_max)) -
            E3_hi * expRatHi (-21 * E3_lo)) := by
  unfold horizCheckHyp; rfl

private lemma horiz_segment_check (d t₂ u_lo u_hi : ℝ) {t₁ : ℝ} (hd0 : 0 ≤ d)
    (ht₂ : t₂ ∈ Icc (1 / 2 : ℝ) 1) (hulo0 : 0 ≤ u_lo) (huhi_max : u_hi ≤ 1 / 6)
    (ht₁ : t₁ ∈ Icc (-1 : ℝ) (Real.cos (2 * Real.pi * Real.sqrt 3 / 4)))
    (hu : Real.arccos t₂ / (2 * Real.pi) ∈ Icc u_lo u_hi)
    (hnum : horizCheckHyp d t₂ u_lo u_hi) :
    partialaCondAt d (t₁, t₂) := by
  obtain ⟨hx0_lo, _, -, _⟩ := x0_and_t1max_bounds
  obtain ⟨-, -, -, hpi2_hi⟩ := pi_rat_bounds
  obtain ⟨hcL_lo, hcU_hi⟩ := b1_coeff_rat_bounds
  set x := Real.arccos t₁ / (2 * Real.pi)
  set u := Real.arccos t₂ / (2 * Real.pi)
  have hx_range : Real.sqrt 3 / 4 ≤ x ∧ x ≤ 1 / 2 := by
    refine ⟨?_, by rw [div_le_iff₀ (by positivity)]; linarith [Real.arccos_le_pi t₁]⟩
    rw [le_div_iff₀ (by positivity)]
    have harc := Real.strictAntiOn_arccos.antitoneOn ⟨ht₁.1, le_trans ht₁.2 (Real.cos_le_one _)⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ht₁.2
    rw [Real.arccos_cos (by positivity) two_pi_sqrt3_div_4_le_pi] at harc; linarith
  set s := 1 / 2 - x
  set z := s ^ 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [hx_range.2]
  have hs_hi : s ≤ 67 / 1000 := by dsimp [s]; linarith [hx_range.1, hx0_lo]
  have hz_mem : z ∈ Icc 0 (9 / 2000 : ℝ) :=
    ⟨sq_nonneg s, le_trans (pow_le_pow_left₀ hs0 hs_hi 2) (by norm_num)⟩
  have ht1_ub : t₁ ≤ -1 + 2 * (9870 / 1000 : ℝ) * z ∧ -1 + 2 * (9870 / 1000 : ℝ) * z ≤ 0 := by
    refine ⟨?_, by linarith [hz_mem.2]⟩
    have hc : Real.cos (2 * Real.pi * x) = t₁ := by
      dsimp [x]; rw [mul_div_cancel₀ _ (by positivity),
        Real.cos_arccos ht₁.1 (le_trans ht₁.2 (Real.cos_le_one _))]
    have ht1_eq : t₁ = -Real.cos (2 * Real.pi * s) := by
      rw [show 2 * Real.pi * s = Real.pi - 2 * Real.pi * x by dsimp [s]; ring, Real.cos_pi_sub, hc,
        neg_neg]
    have hcos_lb := (cos_sin_taylor_bounds (θ := 2 * Real.pi * s) (by positivity)).1
    have hsq_eq : (2 * Real.pi * s) ^ 2 / 2 = 2 * Real.pi ^ 2 * z := by dsimp [z]; ring
    have hpi2_z := mul_le_mul_of_nonneg_right (by linarith [hpi2_hi] : 2 * Real.pi ^ 2 ≤
      2 * (9870 / 1000 : ℝ)) hz_mem.1
    rw [ht1_eq]; linarith
  have ht₂_quad_np : t₂ * (t₂ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [ht₂.1]) (by linarith [ht₂.2])
  have hslope_ub : g4StarSlope d (t₁, t₂) ≤ (499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
      (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * z) + d * (3003 / 9869 : ℝ) := by
    rw [g4StarSlope]; dsimp only
    have hcL_pos : 0 < 3 * (2 - 4 * epsLarge) / (2 * Real.pi ^ 2) := lt_trans (by norm_num) hcL_lo
    have hm1 := mul_le_mul_of_nonpos_right hcL_lo.le ht₂_quad_np
    have hm2 := le_trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1_ub.1 hd0) hcL_pos.le)
      (mul_le_mul_of_nonpos_right hcL_lo.le (mul_nonpos_of_nonneg_of_nonpos hd0 ht1_ub.2))
    linarith [mul_le_mul_of_nonneg_left hcU_hi.le hd0]
  set E₁ := x ^ 2 + 3 * u ^ 2 - 1 / 4
  set E₂ := (x - 1) ^ 2 + 3 * u ^ 2 - 1 / 4
  set E₃ := (1 / 2 - x) ^ 2 + 3 * (1 / 2 - u) ^ 2 - 1 / 4
  have hE1_eq : E₁ = 3 * u ^ 2 + z - s := by dsimp [E₁, z, s]; ring
  have hE2_eq : E₂ = 3 * u ^ 2 + z + s := by dsimp [E₂, z, s]; ring
  have hE3_eq : E₃ = z + 3 * (1 / 2 - u) ^ 2 - 1 / 4 := by dsimp [E₃, z, s]
  have hu_sq : u_lo ^ 2 ≤ u ^ 2 ∧ u ^ 2 ≤ u_hi ^ 2 :=
    ⟨pow_le_pow_left₀ hulo0 hu.1 2, pow_le_pow_left₀ (le_trans hulo0 hu.1) hu.2 2⟩
  have h12u_sq : (1 / 2 - u_hi) ^ 2 ≤ (1 / 2 - u) ^ 2 ∧ (1 / 2 - u) ^ 2 ≤ (1 / 2 - u_lo) ^ 2 :=
    ⟨pow_le_pow_left₀ (by linarith) (by linarith [hu.2]) 2,
      pow_le_pow_left₀ (by linarith [hu.2]) (by linarith [hu.1]) 2⟩
  have hft_split : Real.exp (-21 * E₁) + Real.exp (-21 * E₂) + Real.exp (-21 * E₃) =
      Real.exp (-21 * z) * (Real.exp (-63 * u ^ 2) * (Real.exp (21 * s) + Real.exp (-(21 * s))) +
        Real.exp (-21 * (3 * (1 / 2 - u) ^ 2 - 1 / 4))) := by
    have he1 : Real.exp (-21 * E₁) =
        Real.exp (-21 * z) * Real.exp (-63 * u ^ 2) * Real.exp (21 * s) := by
      rw [hE1_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-21 * E₂) =
        Real.exp (-21 * z) * Real.exp (-63 * u ^ 2) * Real.exp (-(21 * s)) := by
      rw [hE2_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-21 * E₃) =
        Real.exp (-21 * z) * Real.exp (-21 * (3 * (1 / 2 - u) ^ 2 - 1 / 4)) := by
      rw [hE3_eq, ← Real.exp_add]; congr 1; ring
    rw [he1, he2, he3]; ring
  have hexp_z : 1 - 21 * z ≤ Real.exp (-21 * z) := by linarith [Real.add_one_le_exp (-21 * z)]
  have hcosh : 2 + 441 * z ≤ Real.exp (21 * s) + Real.exp (-(21 * s)) := by
    have h := two_add_sq_le_exp_add_exp_neg (y := 21 * s) (by positivity)
    dsimp [z]; linarith
  have hd12_split : -E₁ * Real.exp (-21 * E₁) - E₂ * Real.exp (-21 * E₂) =
      Real.exp (-63 * u ^ 2 - 21 * z) *
        (s * (Real.exp (21 * s) - Real.exp (-(21 * s))) -
          (3 * u ^ 2 + z) * (Real.exp (21 * s) + Real.exp (-(21 * s)))) := by
    rw [hE1_eq, hE2_eq,
      show Real.exp (-21 * (3 * u ^ 2 + z - s)) =
        Real.exp (-63 * u ^ 2 - 21 * z) * Real.exp (21 * s) by rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-21 * (3 * u ^ 2 + z + s)) =
        Real.exp (-63 * u ^ 2 - 21 * z) * Real.exp (-(21 * s)) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hsinh : 42 * z ≤ s * (Real.exp (21 * s) - Real.exp (-(21 * s))) := by
    have hm := mul_le_mul_of_nonneg_left
      (two_mul_le_exp_sub_exp_neg (y := 21 * s) (by positivity)) hs0
    dsimp [z]; linarith
  have hcosh_ub : Real.exp (21 * s) + Real.exp (-(21 * s)) ≤ 2 + (23 / 16 : ℝ) * 441 * z := by
    have h := exp_add_exp_neg_le_quad (y := 21 * s) (by positivity) (by linarith)
    dsimp [z]; linarith
  have hprod_ub : (3 * u ^ 2 + z) * (Real.exp (21 * s) + Real.exp (-(21 * s))) ≤
      (3 * u_hi ^ 2 + z) * (2 + (23 / 16 : ℝ) * 441 * z) :=
    le_trans (mul_le_mul_of_nonneg_left hcosh_ub (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith [hu_sq.2]) (by linarith [hz_mem.1]))
  set E3_lo := 3 * (1 / 2 - u_hi) ^ 2 - 1 / 4
  set E3_hi := (9 / 2000 : ℝ) + 3 * (1 / 2 - u_lo) ^ 2 - 1 / 4
  have hE3_pos : 0 < E3_hi := by
    have h13 := pow_le_pow_left₀ (a := (1 / 3 : ℝ)) (b := 1 / 2 - u_lo) (by norm_num)
      (by linarith [hu.1, hu.2, huhi_max]) 2
    dsimp [E3_hi]; linarith
  have h13_hi : (1 / 3 : ℝ) ^ 2 ≤ (1 / 2 - u_hi) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [huhi_max]) 2
  have hd3_raw : -E3_hi * expRatHi (-21 * E3_lo) ≤ -E₃ * Real.exp (-21 * E₃) := by
    have h := neg_mul_exp_ge_rat (lo := E3_lo) (hi := E3_hi) (E := E₃)
      (by rw [hE3_eq]; dsimp [E3_lo]; linarith only [hz_mem.1, h12u_sq.1])
      (by rw [hE3_eq]; dsimp [E3_hi]; linarith only [hz_mem.2, h12u_sq.2])
      (by dsimp [E3_lo]; linarith only [h13_hi])
    rwa [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hE3_pos)] at h
  have hlin_max : (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) * z ≤
      max 0 (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) * (9 / 2000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz_mem.1)
      (mul_le_mul_of_nonneg_left hz_mem.2 (le_max_left _ _))
  rw [horizCheckHyp_def] at hnum; dsimp only at hnum
  generalize hAlo_def : expRatLo (-63 * u_hi ^ 2) = A_lo at hnum
  generalize hBlo_def : expRatLo (-21 * (3 * (1 / 2 - u_lo) ^ 2 - 1 / 4)) = B_lo at hnum
  generalize hAhi_def : expRatHi (-63 * u_lo ^ 2) = A_hi at hnum
  generalize hRhi_def : expRatHi (-21 * (3 * (1 / 2 - u_hi) ^ 2 - 1 / 4)) = R_hi at hnum hd3_raw
  generalize hM_def : max 0 (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) = M at hnum hlin_max
  obtain ⟨hval0, hval_end, hbr_neg, hder0, hder_end⟩ := hnum
  refine partialaCond_of_exp_bounds ?_ ?_
  · dsimp only
    change 2 * (1 + epsLarge) ^ 3 + 21 * g4StarSlope d (t₁, t₂) ≤
      Real.exp (-21 * E₁) + Real.exp (-21 * E₂) + Real.exp (-21 * E₃)
    have hA_lo : A_lo ≤ Real.exp (-63 * u ^ 2) := by
      rw [← hAlo_def]
      exact le_trans (expRatLo_le_exp _) (Real.exp_le_exp.mpr (by linarith only [hu_sq.2]))
    have hA_lo_nn : 0 ≤ A_lo := by rw [← hAlo_def]; exact expRatLo_nonneg _
    have hB_lo : B_lo ≤ Real.exp (-21 * (3 * (1 / 2 - u) ^ 2 - 1 / 4)) := by
      rw [← hBlo_def]
      exact le_trans (expRatLo_le_exp _) (Real.exp_le_exp.mpr (by linarith only [h12u_sq.2]))
    have hB_lo_nn : 0 ≤ B_lo := by rw [← hBlo_def]; exact expRatLo_nonneg _
    have hinner : A_lo * (2 + 441 * z) + B_lo ≤
        Real.exp (-63 * u ^ 2) * (Real.exp (21 * s) + Real.exp (-(21 * s))) +
          Real.exp (-21 * (3 * (1 / 2 - u) ^ 2 - 1 / 4)) := by
      have hm := le_trans (mul_le_mul_of_nonneg_right hA_lo (by linarith only [hz_mem.1]))
        (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le)
      linarith only [hm, hB_lo]
    have hft_ge : (1 - 21 * z) * (A_lo * (2 + 441 * z) + B_lo) ≤
        Real.exp (-21 * E₁) + Real.exp (-21 * E₂) + Real.exp (-21 * E₃) := by
      rw [hft_split]
      exact le_trans (mul_le_mul_of_nonneg_right hexp_z
          (add_nonneg (mul_nonneg hA_lo_nn (by linarith only [hz_mem.1])) hB_lo_nn))
        (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le)
    have hid_val_end : (-9261 * A_lo) * (9 / 2000 : ℝ) ^ 2 +
        (399 * A_lo - 21 * B_lo - 42 * (499 / 1645 : ℝ) * d * (9870 / 1000 : ℝ)) *
          (9 / 2000 : ℝ) +
        (2 * A_lo + B_lo - (2 * (1 + 1 / 1000 : ℝ) ^ 3 +
          21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d +
            d * (3003 / 9869 : ℝ)))) =
        (1 - 21 * (9 / 2000 : ℝ)) * (A_lo * (2 + 441 * (9 / 2000 : ℝ)) + B_lo) -
          (2 * (1 + 1 / 1000 : ℝ) ^ 3 +
            21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
              (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * (9 / 2000 : ℝ)) +
              d * (3003 / 9869 : ℝ))) := by ring
    have hquad_nn : 0 ≤ (-9261 * A_lo) * z ^ 2 +
        (399 * A_lo - 21 * B_lo - 42 * (499 / 1645 : ℝ) * d * (9870 / 1000 : ℝ)) * z +
        (2 * A_lo + B_lo - (2 * (1 + 1 / 1000 : ℝ) ^ 3 +
          21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d +
            d * (3003 / 9869 : ℝ)))) :=
      concave_quad_nonneg_on_Icc (by linarith only [hA_lo_nn]) (by linarith only [hval0])
        (by linarith only [hval_end, hid_val_end]) hz_mem
    have hid_z : (-9261 * A_lo) * z ^ 2 +
        (399 * A_lo - 21 * B_lo - 42 * (499 / 1645 : ℝ) * d * (9870 / 1000 : ℝ)) * z +
        (2 * A_lo + B_lo - (2 * (1 + 1 / 1000 : ℝ) ^ 3 +
          21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d +
            d * (3003 / 9869 : ℝ)))) =
        (1 - 21 * z) * (A_lo * (2 + 441 * z) + B_lo) -
          (2 * (1 + 1 / 1000 : ℝ) ^ 3 +
            21 * ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
              (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * z) +
              d * (3003 / 9869 : ℝ))) := by ring
    rw [epsLarge_def]
    linarith only [hslope_ub, hft_ge, hquad_nn, hid_z]
  · dsimp only
    change g4StarSlope d (t₁, t₂) ≤
      -E₁ * Real.exp (-21 * E₁) - E₂ * Real.exp (-21 * E₂) - E₃ * Real.exp (-21 * E₃)
    set br := 42 * z - (3 * u_hi ^ 2 + z) * (2 + (23 / 16 : ℝ) * 441 * z)
    have hbr_le0 : br ≤ 0 := by
      have hid : br = -6 * u_hi ^ 2 + (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) * z -
          (23 / 16 : ℝ) * 441 * z ^ 2 := by dsimp [br]; ring
      linarith only [hid, hlin_max, hbr_neg, sq_nonneg z]
    have hexp_ub : Real.exp (-63 * u ^ 2 - 21 * z) ≤ A_hi := by
      rw [← hAhi_def]
      exact le_trans (Real.exp_le_exp.mpr (by linarith only [hu_sq.1, hz_mem.1]))
        (exp_le_expRatHi (by linarith only [sq_nonneg u_lo]))
    have hd12_ge : A_hi * br ≤ -E₁ * Real.exp (-21 * E₁) - E₂ * Real.exp (-21 * E₂) := by
      rw [hd12_split]
      exact le_trans (mul_le_mul_of_nonpos_right hexp_ub hbr_le0)
        (mul_le_mul_of_nonneg_left (by dsimp only [br]; linarith only [hsinh, hprod_ub])
          (Real.exp_pos _).le)
    have hA_hi_nn : 0 ≤ A_hi := le_trans (Real.exp_pos _).le hexp_ub
    have hid_der_end : (-A_hi * (23 / 16 : ℝ) * 441) * (9 / 2000 : ℝ) ^ 2 +
        (A_hi * (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) -
          2 * (499 / 1645 : ℝ) * d * (9870 / 1000 : ℝ)) * (9 / 2000 : ℝ) +
        (A_hi * (-6 * u_hi ^ 2) - E3_hi * R_hi -
          ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d + d * (3003 / 9869 : ℝ))) =
        A_hi * (42 * (9 / 2000 : ℝ) -
          (3 * u_hi ^ 2 + 9 / 2000) * (2 + (23 / 16 : ℝ) * 441 * (9 / 2000 : ℝ))) -
          E3_hi * R_hi -
          ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) +
            (499 / 1645 : ℝ) * d * (-1 + 2 * (9870 / 1000 : ℝ) * (9 / 2000 : ℝ)) +
            d * (3003 / 9869 : ℝ)) := by dsimp [E3_hi]; ring
    have hquad_nn : 0 ≤ (-A_hi * (23 / 16 : ℝ) * 441) * z ^ 2 +
        (A_hi * (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) -
          2 * (499 / 1645 : ℝ) * d * (9870 / 1000 : ℝ)) * z +
        (A_hi * (-6 * u_hi ^ 2) - E3_hi * R_hi -
          ((499 / 1645 : ℝ) * t₂ * (t₂ - 1) - (499 / 1645 : ℝ) * d + d * (3003 / 9869 : ℝ))) :=
      concave_quad_nonneg_on_Icc (by linarith only [hA_hi_nn])
        (by dsimp only [E3_hi]; linarith only [hder0])
        (by dsimp only [E3_hi] at hid_der_end ⊢; linarith only [hder_end, hid_der_end]) hz_mem
    have hbr_expand : A_hi * br = (-A_hi * (23 / 16 : ℝ) * 441) * z ^ 2 +
        A_hi * (40 - 3 * u_hi ^ 2 * (23 / 16 : ℝ) * 441) * z + A_hi * (-6 * u_hi ^ 2) := by
      dsimp [br]; ring
    linarith only [hslope_ub, hd12_ge, hd3_raw, hquad_nn, hbr_expand]

/-! ### 6. Subrectangle Boundary Verifications on `R₁`, `R₂`, and `R₃` -/

private lemma u_07_enclosure :
    Real.arccos (7 / 10) / (2 * Real.pi) ∈ Icc (63 / 500 : ℝ) (127 / 1000 : ℝ) :=
  arccos_div_two_pi_enclosure ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma u_06_enclosure :
    Real.arccos (3 / 5) / (2 * Real.pi) ∈ Icc (147 / 1000 : ℝ) (37 / 250 : ℝ) :=
  arccos_div_two_pi_enclosure ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma u_05_eq : Real.arccos (1 / 2) / (2 * Real.pi) = 1 / 6 := by
  rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]; norm_num

private lemma u_mem_of_t2_Icc {t₂ a_t b_t u_lo u_hi : ℝ}
    (ha_t : -1 ≤ a_t) (hb_t : b_t ≤ 1) (ht₂ : t₂ ∈ Icc a_t b_t)
    (hu_hi : Real.arccos a_t / (2 * Real.pi) ≤ u_hi)
    (hu_lo : u_lo ≤ Real.arccos b_t / (2 * Real.pi)) :
    Real.arccos t₂ / (2 * Real.pi) ∈ Icc u_lo u_hi := by
  have ht₂_all : t₂ ∈ Icc (-1 : ℝ) 1 := ⟨le_trans ha_t ht₂.1, le_trans ht₂.2 hb_t⟩
  exact ⟨le_trans hu_lo (div_le_div_of_nonneg_right
      (Real.strictAntiOn_arccos.antitoneOn ht₂_all ⟨le_trans ha_t (le_trans ht₂.1 ht₂.2), hb_t⟩
        ht₂.2) (by positivity)),
    le_trans (div_le_div_of_nonneg_right
      (Real.strictAntiOn_arccos.antitoneOn ⟨ha_t, le_trans (le_trans ht₂.1 ht₂.2) hb_t⟩ ht₂_all
        ht₂.1) (by positivity)) hu_hi⟩

private lemma vert_step (d u_a u_m u_b : ℝ) {t₂ : ℝ} (hd0 : 0 ≤ d) (hua0 : 0 ≤ u_a)
    (humb : u_m ≤ u_b) (hub_max : u_b ≤ 1 / 6) (ht₂ : t₂ ∈ Icc (1 / 2 : ℝ) 1)
    (h1 : vertCheckHyp d u_a u_m)
    (hrest : Real.arccos t₂ / (2 * Real.pi) ∈ Icc u_m u_b →
      partialaCondAt d (Real.cos (2 * Real.pi * Real.sqrt 3 / 4), t₂))
    (hu : Real.arccos t₂ / (2 * Real.pi) ∈ Icc u_a u_b) :
    partialaCondAt d (Real.cos (2 * Real.pi * Real.sqrt 3 / 4), t₂) := by
  by_cases hm : Real.arccos t₂ / (2 * Real.pi) ≤ u_m
  · exact vert_subinterval_check d u_a u_m hd0 hua0 (le_trans humb hub_max) ht₂ ⟨hu.1, hm⟩ h1
  · exact hrest ⟨le_of_not_ge hm, hu.2⟩

private lemma rectBdry_right_bottom_dispatch {d' d : ℝ}
    (hright : ∀ t₂ ∈ Icc d' d, partialaCondAt d (Real.cos (2 * Real.pi * Real.sqrt 3 / 4), t₂))
    (hbot : ∀ t₁ ∈ Icc (-1 : ℝ) (Real.cos (2 * Real.pi * Real.sqrt 3 / 4)),
      partialaCondAt d (t₁, d')) :
    let c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
    let R' := {p ∈ rectBdry (-1) c' d' d | p.1 = -1 ∨ p.2 = d}
    ∀ p ∈ rectBdry (-1) c' d' d \ R', partialaCondAt d p := by
  dsimp only
  rintro ⟨t₁, t₂⟩ hp
  obtain ⟨hbd_mem, hnot⟩ := hp
  obtain ⟨hrect_mem, hbd⟩ := mem_rectBdry_iff.mp hbd_mem
  obtain ⟨ht₁, ht₂⟩ := mem_rectSet_iff.mp hrect_mem
  rcases hbd with h1 | h1 | h2 | h2
  · exact absurd ⟨mem_rectBdry_iff.mpr ⟨hrect_mem, Or.inl h1⟩, Or.inl h1⟩ hnot
  · dsimp only at h1; subst h1; exact hright t₂ ht₂
  · dsimp only at h2; subst h2; exact hbot t₁ ht₁
  · exact absurd ⟨mem_rectBdry_iff.mpr ⟨hrect_mem, Or.inr (Or.inr (Or.inr h2))⟩, Or.inr h2⟩ hnot

/-- Verification of `\eqref{partialaCond21}` (`a' = 21`, `m₁ = 4`, `d = 1`) on the right and bottom
edges of `R₁ = [-1, cos(2π√3 / 4)] × [7 / 10, 1]`. -/
theorem four_pt_partialaCond_R1 :
    let c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
    let R' := {p ∈ rectBdry (-1) c' (7 / 10) 1 | p.1 = -1 ∨ p.2 = 1}
    ∀ p ∈ rectBdry (-1) c' (7 / 10) 1 \ R',
      ConvexOn ℝ (Ici 21) (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) 1 p)) ∧
        0 ≤ tildeFT4 21 p - g4Star 21 (-1) 1 p ∧
        ∃ d₀ ≥ 0,
          HasDerivAt (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) 1 p)) d₀ 21 := by
  refine rectBdry_right_bottom_dispatch (fun t₂ ht₂ ↦ ?_) (fun t₁ ht₁ ↦ ?_)
  · have ht₂_all : t₂ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht₂.1], ht₂.2⟩
    refine vert_step 1 0 (1 / 40) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
      (u_mem_of_t2_Icc (by norm_num) le_rfl ht₂ u_07_enclosure.2 (by rw [Real.arccos_one]; simp))
    refine vert_step 1 (1 / 40) (1 / 20) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
    refine vert_step 1 (1 / 20) (7 / 100) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
    refine vert_step 1 (7 / 100) (17 / 200) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
    refine vert_step 1 (17 / 200) (1 / 10) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
    refine vert_step 1 (1 / 10) (11 / 100) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
    refine vert_step 1 (11 / 100) (29 / 250) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
    refine vert_step 1 (29 / 250) (61 / 500) (127 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num)
      (fun hu ↦ vert_subinterval_check 1 (61 / 500) (127 / 1000) (by norm_num) (by norm_num)
        (by norm_num) ht₂_all hu
        (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num))
  · exact horiz_segment_check 1 (7 / 10) (63 / 500) (127 / 1000) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ht₁ u_07_enclosure
      (by rw [horizCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num)

/-- Verification of `\eqref{partialaCond21}` (`a' = 21`, `m₁ = 4`, `d = 7 / 10`) on the right and
bottom edges of `R₂ = [-1, cos(2π√3 / 4)] × [3 / 5, 7 / 10]`. -/
theorem four_pt_partialaCond_R2 :
    let c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
    let R' := {p ∈ rectBdry (-1) c' (3 / 5) (7 / 10) | p.1 = -1 ∨ p.2 = 7 / 10}
    ∀ p ∈ rectBdry (-1) c' (3 / 5) (7 / 10) \ R',
      ConvexOn ℝ (Ici 21)
          (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) (7 / 10) p)) ∧
        0 ≤ tildeFT4 21 p - g4Star 21 (-1) (7 / 10) p ∧
        ∃ d₀ ≥ 0, HasDerivAt
          (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) (7 / 10) p)) d₀ 21 := by
  refine rectBdry_right_bottom_dispatch (fun t₂ ht₂ ↦ ?_) (fun t₁ ht₁ ↦ ?_)
  · have ht₂_all : t₂ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    refine vert_step (7 / 10) (63 / 500) (133 / 1000) (37 / 250) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
      (u_mem_of_t2_Icc (by norm_num) (by norm_num) ht₂ u_06_enclosure.2 u_07_enclosure.1)
    refine vert_step (7 / 10) (133 / 1000) (7 / 50) (37 / 250) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num)
      (fun hu ↦ vert_subinterval_check (7 / 10) (7 / 50) (37 / 250) (by norm_num) (by norm_num)
        (by norm_num) ht₂_all hu
        (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num))
  · exact horiz_segment_check (7 / 10) (3 / 5) (147 / 1000) (37 / 250) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ht₁ u_06_enclosure
      (by rw [horizCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num)

/-- Verification of `\eqref{partialaCond21}` (`a' = 21`, `m₁ = 4`, `d = 3 / 5`) on the right and
bottom edges of `R₃ = [-1, cos(2π√3 / 4)] × [1 / 2, 3 / 5]`. -/
theorem four_pt_partialaCond_R3 :
    let c' := Real.cos (2 * Real.pi * Real.sqrt 3 / 4)
    let R' := {p ∈ rectBdry (-1) c' (1 / 2) (3 / 5) | p.1 = -1 ∨ p.2 = 3 / 5}
    ∀ p ∈ rectBdry (-1) c' (1 / 2) (3 / 5) \ R',
      ConvexOn ℝ (Ici 21)
          (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) (3 / 5) p)) ∧
        0 ≤ tildeFT4 21 p - g4Star 21 (-1) (3 / 5) p ∧
        ∃ d₀ ≥ 0, HasDerivAt
          (fun a ↦ Real.exp (a / 4) * (tildeFT4 a p - g4Star a (-1) (3 / 5) p)) d₀ 21 := by
  refine rectBdry_right_bottom_dispatch (fun t₂ ht₂ ↦ ?_) (fun t₁ ht₁ ↦ ?_)
  · have ht₂_all : t₂ ∈ Icc (1 / 2 : ℝ) 1 := ⟨ht₂.1, by linarith [ht₂.2]⟩
    refine vert_step (3 / 5) (147 / 1000) (31 / 200) (1 / 6) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num) ?_
      (u_mem_of_t2_Icc (by norm_num) (by norm_num) ht₂ u_05_eq.le u_06_enclosure.1)
    refine vert_step (3 / 5) (31 / 200) (4 / 25) (1 / 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht₂_all
      (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num)
      (fun hu ↦ vert_subinterval_check (3 / 5) (4 / 25) (1 / 6) (by norm_num) (by norm_num)
        (by norm_num) ht₂_all hu
        (by rw [vertCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num))
  · exact horiz_segment_check (3 / 5) (1 / 2) (1 / 6) (1 / 6) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ht₁ ⟨u_05_eq.symm.le, u_05_eq.le⟩
      (by rw [horizCheckHyp_def]; simp only [expRatLo_def, expRatHi_def]; norm_num)

end Papers.arxiv_2307_15822
