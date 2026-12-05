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

public import Papers.arxiv_2307_15822.LinearizationLemma

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2307_15822.SixPointLinearizationGrid

/-!
# Six-Point Large-`a` Linearization Estimates (Appendix D.5.3)

Formalizes the truncated Gaussian potential `tildeFT6`, the upper-left rectangle linearization
`g6Linearized`, the linear-in-`e^{a/3}` coefficient majorants `g6StarPos` and `g6StarNeg`,
parameter convexity in `a ≥ 96 / 10`, and all ten boundary-segment initial-value and initial-slope
verifications from Section 5.3 and Appendix D.5.3 of Hardin and Tenpas, *Universally Optimal
Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.tildeFT6`, `Papers.arxiv_2307_15822.tildeFT6_lt_tildeFL`:
  truncated six-point Gaussian sum `(e^{-a x²} + e^{-a (x - 1)²}) e^{-3 a u²}` and strict lower
  bound below `tildeFL` on `[-1, 1] × [-1/2, 1]` for `a ≥ 96 / 10`.
* `Papers.arxiv_2307_15822.g6Linearized`, `Papers.arxiv_2307_15822.g6Large_le_g6Linearized`,
  `Papers.arxiv_2307_15822.contDiff_tildeFL_sub_g6Linearized`,
  `Papers.arxiv_2307_15822.hessianDet_tildeFL_sub_g6Linearized_neg`: linearized quadratic
  upper bound on `[c, c'] × [d', d]` and universal Hessian determinant negativity.
* `Papers.arxiv_2307_15822.g6StarPos`, `Papers.arxiv_2307_15822.g6Linearized_le_g6StarPos`,
  `Papers.arxiv_2307_15822.g6StarNeg`, `Papers.arxiv_2307_15822.g6Linearized_le_g6StarNeg`,
  `Papers.arxiv_2307_15822.convexOn_exp_mul_tildeFT6_sub_g6StarPos`,
  `Papers.arxiv_2307_15822.convexOn_exp_mul_tildeFT6_sub_g6StarNeg`: sound majorants whose
  products with `e^{a/3}` are affine in `a`, and convexity of `e^{a/3} (tildeFT6 - g6Star*)`.
* `Papers.arxiv_2307_15822.has4_linearization1_upper`,
  `Papers.arxiv_2307_15822.has4_linearization1_lower`,
  `Papers.arxiv_2307_15822.has4_linearization2_upper`,
  `Papers.arxiv_2307_15822.has4_linearization2_lower`: complete boundary condition packages
  ready for `linearizationlemma` on subregions `A` and `D`.
* `Papers.arxiv_2307_15822.g6StarPos_printed_counterexample`: genuine-carrier counterexample to
  the printed `c < 0 < d` majorant in `main.tex` lines 3170–3172.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`), Appendix D.5.3, lines
3170–3172 and 3175:
* Lines 3170 and 3175 omit `+` between `a_{1,0}^l t_1` and `a_{0,1}^u t_2` (resp. `a_{0,1}^l t_2`).
* Even after restoring `+`, line 3170 multiplies the entire linear combination `d t_1 + c t_2 - c d`
  by the lower bound `a_{0,2}^l` when `c < 0 < d` and claims
  `g̃_{c,d}(t_1, t_2) ≤ g̃_{c,d}^*(t_1, t_2)` for all `c < t_1 < 0` and `0 < t_2 < d` (line 3172).
  Because `-c d > 0` when `c < 0 < d`, `d t_1 + c t_2 - c d > 0` near `(0, 0)`, so
  `a_{0,2}^l (d t_1 + c t_2 - c d)` underestimates `a_{0,2} (d t_1 + c t_2 - c d)`;
  `g6StarPos_printed_counterexample` refutes line 3172 at `a = 500`, `(c, d) = (-1, 1/2)`,
  `(t_1, t_2) = (-1/1000, 1/1000)`. Bounding `-c d a_{0,2}` above by `-c d a_{0,2}^u` (matching
  `\eqref{gfinal}` in line 2908) yields `g6StarPos` and restores the inequality everywhere on
  `{t_1 ≤ 0, t_2 ≥ 0}`.
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

open scoped ContDiff

/-! ### 1. Truncated Potential, Linearized Quadratic, and `g6Star*` Majorants -/

/-- Six-point truncated Gaussian sum `(e^{-a x²} + e^{-a (x - 1)²}) e^{-3 a u²}` in cosine
coordinates `x = arccos p.1 / (2π)`, `u = arccos p.2 / (2π)`. -/
def tildeFT6 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := Real.arccos p.1 / (2 * Real.pi)
  let u := Real.arccos p.2 / (2 * Real.pi)
  (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) * Real.exp (-3 * a * u ^ 2)

/-- Unapplied definitional unfolding of `tildeFT6`. -/
theorem tildeFT6_def : tildeFT6 = fun a p ↦
    let x := Real.arccos p.1 / (2 * Real.pi)
    let u := Real.arccos p.2 / (2 * Real.pi)
    (Real.exp (-a * x ^ 2) + Real.exp (-a * (x - 1) ^ 2)) * Real.exp (-3 * a * u ^ 2) := by rfl

@[simp] theorem tildeFT6_apply (a : ℝ) (p : ℝ × ℝ) :
    tildeFT6 a p =
      (Real.exp (-a * (Real.arccos p.1 / (2 * Real.pi)) ^ 2) +
        Real.exp (-a * (Real.arccos p.1 / (2 * Real.pi) - 1) ^ 2)) *
        Real.exp (-3 * a * (Real.arccos p.2 / (2 * Real.pi)) ^ 2) := by rfl

/-- Strict lower bound `tildeFT6 a p < tildeFL a p` on `[-1, 1] × [-1/2, 1]` for `a ≥ 96 / 10`. -/
theorem tildeFT6_lt_tildeFL {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    tildeFT6 a p < tildeFL a p := by
  rw [tildeFT6_apply, tildeFL_eq_f1Large_mul_f2Large (by linarith)]
  have h1 := (basicvalues ha hp1).1
  have h2 := (f2Large_bounds_of_mem_Icc ha hp2).1
  exact lt_trans (mul_lt_mul_of_pos_left h2 (add_pos (Real.exp_pos _) (Real.exp_pos _)))
    (mul_lt_mul_of_pos_right h1 (lt_trans (Real.exp_pos _) h2))

/-- Non-strict lower bound `tildeFT6 a p ≤ tildeFL a p` on `[-1, 1] × [-1/2, 1]` for `a ≥ 96 / 10`.
-/
theorem tildeFT6_le_tildeFL {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    tildeFT6 a p ≤ tildeFL a p :=
  (tildeFT6_lt_tildeFL ha hp1 hp2).le

/-- Upper-left corner linearization of `g6Large` eliminating the bilinear term `t₁ t₂`. -/
def g6Linearized (a c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  g6Large a p + a02Large a * (-p.1 * p.2 + c * p.2 + d * p.1 - c * d)

/-- Unapplied definitional unfolding of `g6Linearized`. -/
theorem g6Linearized_def : g6Linearized = fun a c d p ↦
    g6Large a p + a02Large a * (-p.1 * p.2 + c * p.2 + d * p.1 - c * d) := by rfl

@[simp] theorem g6Linearized_apply (a c d : ℝ) (p : ℝ × ℝ) :
    g6Linearized a c d p =
      g6Large a p + a02Large a * (-p.1 * p.2 + c * p.2 + d * p.1 - c * d) := by rfl

/-- Separable quadratic expansion of `g6Linearized` in terms of `b00Large`, `a10Large`, `a01Large`,
and `a02Large`. -/
theorem g6Linearized_eq_quad (a c d : ℝ) (p : ℝ × ℝ) :
    g6Linearized a c d p =
      (b00Large a - c * d * a02Large a) + (a10Large a + d * a02Large a) * p.1 +
        (a01Large a + c * a02Large a) * p.2 + a02Large a * p.2 ^ 2 := by
  rw [g6Linearized_apply, g6Large_def, b00Large_def]; ring

private lemma a02Large_pos {a : ℝ} (ha : 96 / 10 ≤ a) : 0 < a02Large a := by
  have ha02_lo : 0 < a02Lower a := by
    rw [a02Lower_def, epsLarge_def]
    have hgt : (1 + 1 / 1000 : ℝ) < Real.sqrt 3 * a * (1 - 1 / 1000) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [sqrt_three_bounds_d4.1, pi_bounds_d4.2]
    linarith
  exact pos_of_mul_pos_right (lt_of_lt_of_le ha02_lo (abounds ha).2.2.2.1.2.1)
    (Real.exp_pos _).le

/-- On `[c, c'] × [d', d]`, `g6Large a p ≤ g6Linearized a c d p` for `a ≥ 96 / 10`, with equality
if and only if `p.1 = c ∨ p.2 = d`. -/
theorem g6Large_le_g6Linearized {a c c' d' d : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet c c' d' d) :
    g6Large a p ≤ g6Linearized a c d p ∧
      (g6Large a p = g6Linearized a c d p ↔ p.1 = c ∨ p.2 = d) := by
  have ha02 : 0 < a02Large a := a02Large_pos ha
  have hfac : -p.1 * p.2 + c * p.2 + d * p.1 - c * d = (p.1 - c) * (d - p.2) := by ring
  have hnn : 0 ≤ (p.1 - c) * (d - p.2) :=
    mul_nonneg (sub_nonneg.mpr hp.1.1) (sub_nonneg.mpr hp.2.2)
  rw [g6Linearized_apply, hfac]
  refine ⟨by linarith [mul_nonneg ha02.le hnn], ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hmul : a02Large a * ((p.1 - c) * (d - p.2)) = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha02.ne') with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2).symm
  · rintro (h1 | h2) <;> [rw [h1]; rw [h2]] <;> ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `tildeFL a - g6Linearized a c d` for `0 < a`. -/
theorem contDiff_tildeFL_sub_g6Linearized {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ tildeFL a p - g6Linearized a c d p) := by
  rw [show (fun p : ℝ × ℝ ↦ tildeFL a p - g6Linearized a c d p) = _ from
    funext fun p ↦ by rw [g6Linearized_eq_quad]]
  exact contDiff_tildeFL_sub_quad ha _ _ _ _

/-- Negative Hessian determinant of `tildeFL a - g6Linearized a c d` throughout `[-1, 1]²` for
`a ≥ 96 / 10`. -/
theorem hessianDet_tildeFL_sub_g6Linearized_neg {a : ℝ} (ha : 96 / 10 ≤ a) (c d : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ rectSet (-1) 1 (-1) 1) :
    hessianDet (fun q ↦ tildeFL a q - g6Linearized a c d q) p < 0 := by
  rw [show (fun q : ℝ × ℝ ↦ tildeFL a q - g6Linearized a c d q) = _ from
    funext fun q ↦ by rw [g6Linearized_eq_quad]]
  exact hessianDet_tildeFL_sub_quad_neg (by linarith) (a02Large_pos ha).le hp.1 hp.2

/-- Sound upper bound on `g6Linearized a c d p` for `c ≤ 0 ≤ d` and `p.1 ≤ 0 ≤ p.2`, whose product
with `e^{a/3}` is affine in `a`. -/
def g6StarPos (a c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-a / 3) *
    (b00Upper a + a10Lower a * p.1 + a01Upper a * p.2 + a02Upper a * p.2 ^ 2 +
      a02Lower a * (d * p.1 + c * p.2) - c * d * a02Upper a)

/-- Unapplied definitional unfolding of `g6StarPos`. -/
theorem g6StarPos_def : g6StarPos = fun a c d p ↦
    Real.exp (-a / 3) *
      (b00Upper a + a10Lower a * p.1 + a01Upper a * p.2 + a02Upper a * p.2 ^ 2 +
        a02Lower a * (d * p.1 + c * p.2) - c * d * a02Upper a) := by rfl

@[simp] theorem g6StarPos_apply (a c d : ℝ) (p : ℝ × ℝ) :
    g6StarPos a c d p =
      Real.exp (-a / 3) *
        (b00Upper a + a10Lower a * p.1 + a01Upper a * p.2 + a02Upper a * p.2 ^ 2 +
          a02Lower a * (d * p.1 + c * p.2) - c * d * a02Upper a) := by rfl

/-- Majorization `g6Linearized a c d p ≤ g6StarPos a c d p` when `a ≥ 96 / 10`, `c ≤ 0 ≤ d`, and
`p.1 ≤ 0 ≤ p.2`. -/
theorem g6Linearized_le_g6StarPos {a c d : ℝ} (ha : 96 / 10 ≤ a) (hc : c ≤ 0) (hd : 0 ≤ d)
    {p : ℝ × ℝ} (hp1 : p.1 ≤ 0) (hp2 : 0 ≤ p.2) :
    g6Linearized a c d p ≤ g6StarPos a c d p := by
  obtain ⟨ha01, ha10, -, ha02, hb00⟩ := abounds ha
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (a / 3))
  rw [g6StarPos_apply, exp_third_mul_neg_third, g6Linearized_eq_quad]
  have h_lin_np : d * p.1 + c * p.2 ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd hp1) (mul_nonpos_of_nonpos_of_nonneg hc hp2)
  have h1 := mul_le_mul_of_nonpos_right ha10.2.1 hp1
  have h2 := mul_le_mul_of_nonneg_right ha01.2.2 hp2
  have h3 := mul_le_mul_of_nonneg_right ha02.2.2 (sq_nonneg p.2)
  have h4 := mul_le_mul_of_nonpos_right ha02.2.1 h_lin_np
  have h5 := mul_le_mul_of_nonneg_left ha02.2.2 (mul_nonneg (neg_nonneg.mpr hc) hd)
  linarith [hb00.2.2]

/-- Sound upper bound on `g6Linearized a c d p` for `c ≤ 0`, `d ≤ 0`, `c ≤ p.1 ≤ 0`, and `p.2 ≤ d`,
whose product with `e^{a/3}` is affine in `a`. -/
def g6StarNeg (a c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-a / 3) *
    (b00Upper a + a10Lower a * p.1 + a01Lower a * p.2 + a02Upper a * p.2 ^ 2 +
      a02Upper a * (d * p.1 + c * p.2 - c * d))

/-- Unapplied definitional unfolding of `g6StarNeg`. -/
theorem g6StarNeg_def : g6StarNeg = fun a c d p ↦
    Real.exp (-a / 3) *
      (b00Upper a + a10Lower a * p.1 + a01Lower a * p.2 + a02Upper a * p.2 ^ 2 +
        a02Upper a * (d * p.1 + c * p.2 - c * d)) := by rfl

@[simp] theorem g6StarNeg_apply (a c d : ℝ) (p : ℝ × ℝ) :
    g6StarNeg a c d p =
      Real.exp (-a / 3) *
        (b00Upper a + a10Lower a * p.1 + a01Lower a * p.2 + a02Upper a * p.2 ^ 2 +
          a02Upper a * (d * p.1 + c * p.2 - c * d)) := by rfl

/-- Majorization `g6Linearized a c d p ≤ g6StarNeg a c d p` when `a ≥ 96 / 10`, `c ≤ 0`, `d ≤ 0`,
`c ≤ p.1 ≤ 0`, and `p.2 ≤ d`. -/
theorem g6Linearized_le_g6StarNeg {a c d : ℝ} (ha : 96 / 10 ≤ a) (hc : c ≤ 0) (hd : d ≤ 0)
    {p : ℝ × ℝ} (_hp1_lo : c ≤ p.1) (hp1_hi : p.1 ≤ 0) (hp2_hi : p.2 ≤ d) :
    g6Linearized a c d p ≤ g6StarNeg a c d p := by
  obtain ⟨ha01, ha10, -, ha02, hb00⟩ := abounds ha
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (a / 3))
  rw [g6StarNeg_apply, exp_third_mul_neg_third, g6Linearized_eq_quad]
  have h_lin_nn : 0 ≤ d * p.1 + c * p.2 - c * d := by
    rw [show d * p.1 + c * p.2 - c * d = d * p.1 + c * (p.2 - d) by ring]
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hd hp1_hi)
      (mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hp2_hi))
  have h1 := mul_le_mul_of_nonpos_right ha10.2.1 hp1_hi
  have h2 := mul_le_mul_of_nonpos_right ha01.2.1 (le_trans hp2_hi hd)
  have h3 := mul_le_mul_of_nonneg_right ha02.2.2 (sq_nonneg p.2)
  have h4 := mul_le_mul_of_nonneg_right ha02.2.2 h_lin_nn
  linarith [hb00.2.2]

private lemma exp_third_mul_tildeFT6 (a : ℝ) (p : ℝ × ℝ) :
    Real.exp (a / 3) * tildeFT6 a p =
      Real.exp ((1 / 3 - (Real.arccos p.1 / (2 * Real.pi)) ^ 2 -
          3 * (Real.arccos p.2 / (2 * Real.pi)) ^ 2) * a) +
        Real.exp ((1 / 3 - (Real.arccos p.1 / (2 * Real.pi) - 1) ^ 2 -
          3 * (Real.arccos p.2 / (2 * Real.pi)) ^ 2) * a) := by
  rw [tildeFT6_apply, add_mul, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 2 <;> ring

private lemma convexOn_Ici_affine (c₀ c₁ a' : ℝ) :
    ConvexOn ℝ (Set.Ici a') (fun a : ℝ ↦ c₀ + c₁ * a) := by
  have hd : ∀ a : ℝ, HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ a := fun a ↦
    ((hasDerivAt_const a c₀).add ((hasDerivAt_id a).const_mul c₁)).congr_deriv (by ring)
  exact MonotoneOn.convexOn_of_deriv (convex_Ici a')
    (fun a _ ↦ (hd a).continuousAt.continuousWithinAt)
    (fun a _ ↦ (hd a).differentiableAt.differentiableWithinAt)
    fun x _ y _ _ ↦ by rw [(hd x).deriv, (hd y).deriv]

private lemma exp_mul_g6StarPos_eq_affine (c d : ℝ) (p : ℝ × ℝ) (a : ℝ) :
    Real.exp (a / 3) * g6StarPos a c d p =
      ((3 / 2 : ℝ) * (1 + 3 * epsLarge) + (1 / 4 : ℝ) * eps2Large -
        (2 / 9 : ℝ) * (1 + epsLarge) + (1 / 2 : ℝ) * (-1 - 6 * epsLarge) * p.1 +
        (8 / 9 : ℝ) * -(1 + epsLarge) * (d * p.1 + c * p.2) +
        (8 / 9 : ℝ) * ((9 / 8 : ℝ) * eps2Large - (1 + epsLarge)) * (p.2 ^ 2 - c * d)) +
      (Real.sqrt 3 * (1 + epsLarge) / (9 * Real.pi) +
        (1 - epsLarge) / (Real.sqrt 3 * Real.pi) * p.1 +
        2 * (1 + epsLarge) / (Real.sqrt 3 * Real.pi) * p.2 +
        (8 / 9 : ℝ) * (Real.sqrt 3 * (1 + epsLarge) / (2 * Real.pi)) * (p.2 ^ 2 - c * d) +
        (8 / 9 : ℝ) * (Real.sqrt 3 * (1 - epsLarge) / (2 * Real.pi)) *
          (d * p.1 + c * p.2)) * a := by
  rw [g6StarPos_apply, exp_third_mul_neg_third, b00Upper_def, a10Lower_def, a01Upper_def,
    a02Upper_def, a02Lower_def]
  ring

private lemma exp_mul_g6StarNeg_eq_affine (c d : ℝ) (p : ℝ × ℝ) (a : ℝ) :
    Real.exp (a / 3) * g6StarNeg a c d p =
      ((3 / 2 : ℝ) * (1 + 3 * epsLarge) + (1 / 4 : ℝ) * eps2Large -
        (2 / 9 : ℝ) * (1 + epsLarge) + (1 / 2 : ℝ) * (-1 - 6 * epsLarge) * p.1 +
        (8 / 9 : ℝ) * ((9 / 8 : ℝ) * eps2Large - (1 + epsLarge)) *
          (p.2 ^ 2 + (d * p.1 + c * p.2 - c * d))) +
      (Real.sqrt 3 * (1 + epsLarge) / (9 * Real.pi) +
        (1 - epsLarge) / (Real.sqrt 3 * Real.pi) * p.1 +
        2 * (1 - epsLarge) / (Real.sqrt 3 * Real.pi) * p.2 +
        (8 / 9 : ℝ) * (Real.sqrt 3 * (1 + epsLarge) / (2 * Real.pi)) *
          (p.2 ^ 2 + (d * p.1 + c * p.2 - c * d))) * a := by
  rw [g6StarNeg_apply, exp_third_mul_neg_third, b00Upper_def, a10Lower_def, a01Lower_def,
    a02Upper_def]
  ring

private lemma convexOn_exp_mul_tildeFT6_sub_of_affine {g : ℝ → ℝ} {c₀ c₁ : ℝ} (p : ℝ × ℝ)
    (hg : ∀ a, Real.exp (a / 3) * g a = c₀ + c₁ * a) :
    ConvexOn ℝ (Set.Ici (96 / 10)) (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g a)) := by
  let r₁ := 1 / 3 - (Real.arccos p.1 / (2 * Real.pi)) ^ 2 -
    3 * (Real.arccos p.2 / (2 * Real.pi)) ^ 2
  let r₂ := 1 / 3 - (Real.arccos p.1 / (2 * Real.pi) - 1) ^ 2 -
    3 * (Real.arccos p.2 / (2 * Real.pi)) ^ 2
  have heq : (fun a : ℝ ↦ Real.exp (a / 3) * (tildeFT6 a p - g a)) =
      fun a : ℝ ↦ (1 * Real.exp (r₁ * a) + 1 * Real.exp (r₂ * a)) + (-c₀ + -c₁ * a) := by
    ext a; rw [mul_sub, exp_third_mul_tildeFT6, hg a]; dsimp only [r₁, r₂]; ring
  rw [heq]
  exact ((convexOn_Ici_const_mul_exp zero_le_one r₁ (96 / 10)).add
    (convexOn_Ici_const_mul_exp zero_le_one r₂ (96 / 10))).add
    (convexOn_Ici_affine (-c₀) (-c₁) (96 / 10))

/-- Convexity of `a ↦ e^{a/3} (tildeFT6 a p - g6StarPos a c d p)` on `[96 / 10, ∞)`. -/
theorem convexOn_exp_mul_tildeFT6_sub_g6StarPos (c d : ℝ) (p : ℝ × ℝ) :
    ConvexOn ℝ (Set.Ici (96 / 10))
      (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a c d p)) :=
  convexOn_exp_mul_tildeFT6_sub_of_affine p (exp_mul_g6StarPos_eq_affine c d p)

/-- Convexity of `a ↦ e^{a/3} (tildeFT6 a p - g6StarNeg a c d p)` on `[96 / 10, ∞)`. -/
theorem convexOn_exp_mul_tildeFT6_sub_g6StarNeg (c d : ℝ) (p : ℝ × ℝ) :
    ConvexOn ℝ (Set.Ici (96 / 10))
      (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarNeg a c d p)) :=
  convexOn_exp_mul_tildeFT6_sub_of_affine p (exp_mul_g6StarNeg_eq_affine c d p)

/-! ### 2. Errata Counterexample for the Printed `c < 0 < d` Majorant -/

/-- **Counterexample to the Printed `c < 0 < d` Majorant**:
at `a = 500 ≥ 96 / 10`, `(c, d) = (-1, 1 / 2)`, and `p = (-1 / 1000, 1 / 1000)` satisfying
`c < p.1 < 0` and `0 < p.2 < d`, the printed formula
`e^{-a/3} (b00Upper a + a10Lower a p.1 + a01Upper a p.2 + a02Upper a p.2² +
  a02Lower a (d p.1 + c p.2 - c d))`
is strictly less than `g6Linearized a c d p`. -/
theorem g6StarPos_printed_counterexample :
    let a : ℝ := 500; let c : ℝ := -1; let d : ℝ := 1 / 2
    let p : ℝ × ℝ := (-1 / 1000, 1 / 1000)
    (96 / 10 : ℝ) ≤ a ∧ c < 0 ∧ 0 < d ∧ c < p.1 ∧ p.1 < 0 ∧ 0 < p.2 ∧ p.2 < d ∧
      Real.exp (-a / 3) *
        (b00Upper a + a10Lower a * p.1 + a01Upper a * p.2 + a02Upper a * p.2 ^ 2 +
          a02Lower a * (d * p.1 + c * p.2 - c * d)) <
        g6Linearized a c d p := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have ha : (96 / 10 : ℝ) ≤ 500 := by norm_num
  obtain ⟨ha01, ha10, ha00, -, -⟩ := abounds ha
  obtain ⟨hinv_sp_lo, hinv_sp_hi, hs3_pi_lo, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
  have hbd := (basicderivs (by norm_num : (96 / 10 : ℝ) ≤ 1500)
    (t₁ := 1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [arccos_half_div_two_pi, show 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at hbd
  have hexp_1000 : Real.exp (-1000 : ℝ) < 1 / 500000 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1000 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hdf2 : Real.exp (-500 / 12 : ℝ) *
      (500 * Real.sqrt 3 * (1 - 1 / 100000) / (3 * Real.pi)) ≤ deriv (f2Large 500) (1 / 2) := by
    rw [f2Large_eq_f1Large_fun, show (3 : ℝ) * 500 = 1500 by norm_num]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hnum : (1 / 6 : ℝ) * (1 - 1 / 100000) ≤
        1 / 6 - (1 - 1 / 6) * Real.exp (-1500 * (1 - 2 * (1 / 6 : ℝ))) := by
      rw [show -1500 * (1 - 2 * (1 / 6 : ℝ)) = (-1000 : ℝ) by norm_num]; linarith
    refine le_trans (le_of_eq ?_) (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)) hbd)
    rw [show -1500 * (1 / 6 : ℝ) ^ 2 = -500 / 12 by norm_num]
    field_simp [Real.pi_ne_zero, hs3_ne]; rw [hsq3]; ring
  have ha02_sharp : (8 / 9 : ℝ) *
      (-(1 + epsLarge) + Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi)) ≤
      Real.exp (500 / 3) * a02Large 500 := by
    have hf1 := (f1Large_neg_one_bounds ha).1
    have hf2_half := (f2Large_half_bounds ha).2
    have hf2_neg1 : 0 < f2Large 500 (-1) := f2Large_pos (by norm_num) le_rfl
    have hinner_pos : 0 <
        -(1 + epsLarge) + Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi) := by
      rw [epsLarge_def]
      have : (2 : ℝ) < Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith [sqrt_three_bounds_d4.1, pi_bounds_d4.2]
      linarith
    have h32 : Real.exp (-500 / 12 : ℝ) *
        (-(1 + epsLarge) + Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi)) =
        -(1 + epsLarge) * Real.exp (-500 / 12) +
          (3 / 2) * (Real.exp (-500 / 12) *
            (500 * Real.sqrt 3 * (1 - 1 / 100000) / (3 * Real.pi))) := by ring
    have hprod : (4 / 9 : ℝ) * (2 * Real.exp (-500 / 4)) *
        (Real.exp (-500 / 12) *
          (-(1 + epsLarge) + Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi))) <
        a02Large 500 := by
      rw [a02Large_def]
      exact mul_lt_mul'' (mul_lt_mul_of_pos_left hf1 (by norm_num)) (by linarith)
        (by positivity) (mul_pos (Real.exp_pos _) hinner_pos).le
    have hm := mul_lt_mul_of_pos_left hprod (Real.exp_pos (500 / 3))
    refine (le_of_eq ?_).trans hm.le
    have hexp : Real.exp (500 / 3 : ℝ) * (Real.exp (-500 / 4) * Real.exp (-500 / 12)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show (500 / 3 : ℝ) + (-500 / 4 + -500 / 12) = 0 by norm_num, Real.exp_zero]
    linear_combination (8 / 9 : ℝ) *
      (-(1 + epsLarge) + Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi)) * hexp.symm
  refine lt_of_mul_lt_mul_left ?_ (Real.exp_pos (500 / 3)).le
  rw [exp_third_mul_neg_third, g6Linearized_eq_quad, b00Large_def]
  have ha00_val : (3 / 2 : ℝ) ≤ Real.exp (500 / 3) * a00Large 500 := by
    have := ha00.2.1; rwa [a00Lower_def] at this
  have ha10_u := ha10.2.2
  rw [a10Upper_def, epsLarge_def, show (1 + 1 / 1000 : ℝ) * 500 / (Real.sqrt 3 * Real.pi) =
    ((1 + 1 / 1000) * 500) * (1 / (Real.sqrt 3 * Real.pi)) by ring] at ha10_u
  have ha01_l := ha01.2.1
  rw [a01Lower_def, epsLarge_def, show 2 * (1 - 1 / 1000 : ℝ) * 500 / (Real.sqrt 3 * Real.pi) =
    (2 * (1 - 1 / 1000) * 500) * (1 / (Real.sqrt 3 * Real.pi)) by ring] at ha01_l
  rw [epsLarge_def, show Real.sqrt 3 * 500 * (1 - 1 / 100000) / (2 * Real.pi) =
    (250 * (1 - 1 / 100000)) * (Real.sqrt 3 / Real.pi) by ring] at ha02_sharp
  rw [b00Upper_def, a10Lower_def, a01Upper_def, a02Upper_def, a02Lower_def, epsLarge_def,
    eps2Large_def]
  have hr1 : (1 - 1 / 1000 : ℝ) * 500 / (Real.sqrt 3 * Real.pi) =
      ((1 - 1 / 1000) * 500) * (1 / (Real.sqrt 3 * Real.pi)) := by ring
  have hr2 : 2 * (1 + 1 / 1000 : ℝ) * 500 / (Real.sqrt 3 * Real.pi) =
      (2 * (1 + 1 / 1000) * 500) * (1 / (Real.sqrt 3 * Real.pi)) := by ring
  have hr3 : ∀ c k : ℝ, Real.sqrt 3 * 500 * c / (k * Real.pi) =
      (500 * c / k) * (Real.sqrt 3 / Real.pi) := fun _ _ ↦ by ring
  rw [hr1, hr2, hr3, hr3, hr3]
  nlinarith

/-! ### 3. Boundary Segment Quadratic Enclosures and Certificates -/

private lemma u_quarter_mem :
    Real.arccos (1 / 4) / (2 * Real.pi) ∈ Set.Icc (2097 / 10000 : ℝ) (2098 / 10000) :=
  arccos_div_two_pi_enclosure ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by rw [cosLb_apply]; norm_num) (by rw [cosUb_apply]; norm_num)

private lemma u_neg_tenth_mem :
    Real.arccos (-1 / 10) / (2 * Real.pi) ∈ Set.Icc (2659 / 10000 : ℝ) (2660 / 10000) :=
  arccos_div_two_pi_enclosure ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by rw [cosLb_apply]; norm_num) (by rw [cosUb_apply]; norm_num)

private lemma u_neg_fifth_mem :
    Real.arccos (-1 / 5) / (2 * Real.pi) ∈ Set.Icc (2820 / 10000 : ℝ) (2821 / 10000) :=
  arccos_div_two_pi_enclosure ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by rw [cosLb_apply]; norm_num) (by rw [cosUb_apply]; norm_num)

private def gPosValUb (d t1_hi t2_hi : ℝ) : ℝ :=
  let pi_lo : ℝ := 31415 / 10000; let pi_hi : ℝ := 31416 / 10000
  let s3_lo : ℝ := 17320 / 10000; let s3_hi : ℝ := 17321 / 10000
  let eps : ℝ := 1 / 1000; let eps2 : ℝ := 1 / 100; let a0 : ℝ := 96 / 10
  let a01U_hi := 2 * (1 + eps) * a0 * (1 / (s3_lo * pi_lo))
  let a10L_lo := (1 / 2) * (-1 - 6 * eps) + (1 - eps) * a0 * (1 / (s3_hi * pi_hi))
  let a02L_lo := (8 / 9) * (-(1 + eps) + s3_lo * a0 * (1 - eps) / (2 * pi_hi))
  let a02U_hi := (8 / 9) * ((9 / 8) * eps2 - (1 + eps) + s3_hi * a0 * (1 + eps) / (2 * pi_lo))
  let b00U_hi := (3 / 2) * (1 + 3 * eps) + (1 / 4) * eps2 - (2 / 9) * (1 + eps) +
    s3_hi * a0 * (1 + eps) / (9 * pi_lo)
  b00U_hi + (a10L_lo + d * a02L_lo) * t1_hi + (a01U_hi - a02L_lo) * t2_hi +
    a02U_hi * t2_hi ^ 2 + d * a02U_hi

private def gPosDerUb (d t1_hi t2_hi : ℝ) : ℝ :=
  let pi_lo : ℝ := 31415 / 10000; let pi_hi : ℝ := 31416 / 10000
  let s3_lo : ℝ := 17320 / 10000; let s3_hi : ℝ := 17321 / 10000
  let eps : ℝ := 1 / 1000
  let da01U_hi := 2 * (1 + eps) * (1 / (s3_lo * pi_lo))
  let da10L_lo := (1 - eps) * (1 / (s3_hi * pi_hi))
  let da02L_lo := 4 * s3_lo * (1 - eps) / (9 * pi_hi)
  let da02U_hi := 4 * s3_hi * (1 + eps) / (9 * pi_lo)
  let db00U_hi := s3_hi * (1 + eps) / (9 * pi_lo)
  db00U_hi + (da10L_lo + d * da02L_lo) * t1_hi + (da01U_hi - da02L_lo) * t2_hi +
    da02U_hi * t2_hi ^ 2 + d * da02U_hi

private def gNegValUb (d t1_hi t2_hi : ℝ) : ℝ :=
  let pi_lo : ℝ := 31415 / 10000; let pi_hi : ℝ := 31416 / 10000
  let s3_hi : ℝ := 17321 / 10000; let s2_hi : ℝ := 14143 / 10000
  let eps : ℝ := 1 / 1000; let eps2 : ℝ := 1 / 100; let a0 : ℝ := 96 / 10
  let a01L_lo := 2 * (1 - eps) * a0 * (1 / (s3_hi * pi_hi))
  let a10L_lo := (1 / 2) * (-1 - 6 * eps) + (1 - eps) * a0 * (1 / (s3_hi * pi_hi))
  let a02U_hi := (8 / 9) * ((9 / 8) * eps2 - (1 + eps) + s3_hi * a0 * (1 + eps) / (2 * pi_lo))
  let b00U_hi := (3 / 2) * (1 + 3 * eps) + (1 / 4) * eps2 - (2 / 9) * (1 + eps) +
    s3_hi * a0 * (1 + eps) / (9 * pi_lo)
  let c_term_hi := d * t1_hi + (-(s2_hi / 2)) * (t2_hi - d)
  b00U_hi + a10L_lo * t1_hi + a01L_lo * t2_hi + a02U_hi * (t2_hi ^ 2 + c_term_hi)

private def gNegDerUb (d t1_hi t2_hi : ℝ) : ℝ :=
  let pi_lo : ℝ := 31415 / 10000; let pi_hi : ℝ := 31416 / 10000
  let s3_hi : ℝ := 17321 / 10000; let s2_hi : ℝ := 14143 / 10000
  let eps : ℝ := 1 / 1000
  let da01L_lo := 2 * (1 - eps) * (1 / (s3_hi * pi_hi))
  let da10L_lo := (1 - eps) * (1 / (s3_hi * pi_hi))
  let da02U_hi := 4 * s3_hi * (1 + eps) / (9 * pi_lo)
  let db00U_hi := s3_hi * (1 + eps) / (9 * pi_lo)
  let c_term_hi := d * t1_hi + (-(s2_hi / 2)) * (t2_hi - d)
  db00U_hi + da10L_lo * t1_hi + da01L_lo * t2_hi + da02U_hi * (t2_hi ^ 2 + c_term_hi)

private lemma pos_quad_form_le {b b_hi a10 a10_lo a01 a01_hi a02L a02L_lo a02U a02U_hi d : ℝ}
    {p : ℝ × ℝ} {t1_hi t2_hi : ℝ} (hd : 0 ≤ d) (ht1 : p.1 ≤ t1_hi) (ht1_np : t1_hi ≤ 0)
    (ht2_nn : 0 ≤ p.2) (ht2 : p.2 ≤ t2_hi)
    (hb : b ≤ b_hi) (ha10 : a10_lo ≤ a10) (ha01 : a01 ≤ a01_hi) (ha02L : a02L_lo ≤ a02L)
    (ha02U : a02U ≤ a02U_hi) (hslope1 : 0 ≤ a10_lo + d * a02L_lo)
    (hslope2 : 0 ≤ a01_hi - a02L_lo) (ha02U_nn : 0 ≤ a02U_hi) :
    b + a10 * p.1 + a01 * p.2 + a02U * (p.2 ^ 2 + d) + a02L * (d * p.1 - p.2) ≤
      b_hi + (a10_lo + d * a02L_lo) * t1_hi + (a01_hi - a02L_lo) * t2_hi +
        a02U_hi * t2_hi ^ 2 + d * a02U_hi := by
  have hp1_np : p.1 ≤ 0 := le_trans ht1 ht1_np
  have ht2_sq : p.2 ^ 2 ≤ t2_hi ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonpos_right ha10 hp1_np
  have h2 := mul_le_mul_of_nonneg_right ha01 ht2_nn
  have h3 := mul_le_mul_of_nonneg_right ha02U (by positivity : 0 ≤ p.2 ^ 2 + d)
  have h4 := mul_le_mul_of_nonpos_right ha02L
    (by linarith [mul_nonpos_of_nonneg_of_nonpos hd hp1_np] : d * p.1 - p.2 ≤ 0)
  have h5 := mul_le_mul_of_nonneg_left ht1 hslope1
  have h6 := mul_le_mul_of_nonneg_left ht2 hslope2
  have h7 := mul_le_mul_of_nonneg_left ht2_sq ha02U_nn
  linarith

private lemma hasDerivAt_affine_val (c₀ c₁ a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ a :=
  ((hasDerivAt_const a c₀).add ((hasDerivAt_id a).const_mul c₁)).congr_deriv (by ring)

private lemma hasDerivAt_phi_pos {d : ℝ} (hd : 0 ≤ d) {p : ℝ × ℝ} {t1_hi t2_hi : ℝ}
    (ht1 : p.1 ≤ t1_hi) (ht1_np : t1_hi ≤ 0) (ht2_nn : 0 ≤ p.2) (ht2 : p.2 ≤ t2_hi) :
    Real.exp ((96 / 10) / 3) * g6StarPos (96 / 10) (-1) d p ≤ gPosValUb d t1_hi t2_hi ∧
      ∃ dG ≤ gPosDerUb d t1_hi t2_hi,
        HasDerivAt (fun a ↦ Real.exp (a / 3) * g6StarPos a (-1) d p) dG (96 / 10) := by
  obtain ⟨hsp_lo, hsp_hi, hrat_lo, hrat_hi⟩ := coeff_pi_sqrt3_bounds
  let c₁ := Real.sqrt 3 * (1 + epsLarge) / (9 * Real.pi) +
    (1 - epsLarge) / (Real.sqrt 3 * Real.pi) * p.1 +
    2 * (1 + epsLarge) / (Real.sqrt 3 * Real.pi) * p.2 +
    (8 / 9 : ℝ) * (Real.sqrt 3 * (1 + epsLarge) / (2 * Real.pi)) * (p.2 ^ 2 - (-1) * d) +
    (8 / 9 : ℝ) * (Real.sqrt 3 * (1 - epsLarge) / (2 * Real.pi)) * (d * p.1 + (-1) * p.2)
  have hder : HasDerivAt (fun a : ℝ ↦ Real.exp (a / 3) * g6StarPos a (-1) d p) c₁ (96 / 10) :=
    (hasDerivAt_affine_val _ c₁ (96 / 10)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (exp_mul_g6StarPos_eq_affine (-1) d p))
  refine ⟨?_, c₁, ?_, hder⟩
  · rw [g6StarPos_apply, exp_third_mul_neg_third,
      show b00Upper (96 / 10) + a10Lower (96 / 10) * p.1 + a01Upper (96 / 10) * p.2 +
        a02Upper (96 / 10) * p.2 ^ 2 + a02Lower (96 / 10) * (d * p.1 + -1 * p.2) -
        -1 * d * a02Upper (96 / 10) =
        b00Upper (96 / 10) + a10Lower (96 / 10) * p.1 + a01Upper (96 / 10) * p.2 +
          a02Upper (96 / 10) * (p.2 ^ 2 + d) + a02Lower (96 / 10) * (d * p.1 - p.2) by ring]
    dsimp only [gPosValUb]
    refine pos_quad_form_le hd ht1 ht1_np ht2_nn ht2 ?_ ?_ ?_ ?_ ?_
      (by positivity) (by norm_num) (by norm_num)
    · rw [b00Upper_def, epsLarge_def, eps2Large_def,
        show Real.sqrt 3 * (96 / 10 : ℝ) * (1 + 1 / 1000) / (9 * Real.pi) =
          ((96 / 10 : ℝ) * (1 + 1 / 1000) / 9) * (Real.sqrt 3 / Real.pi) by ring]; linarith
    · rw [a10Lower_def, epsLarge_def,
        show (1 - 1 / 1000 : ℝ) * (96 / 10) / (Real.sqrt 3 * Real.pi) =
          ((1 - 1 / 1000 : ℝ) * (96 / 10)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [a01Upper_def, epsLarge_def,
        show 2 * (1 + 1 / 1000 : ℝ) * (96 / 10) / (Real.sqrt 3 * Real.pi) =
          (2 * (1 + 1 / 1000 : ℝ) * (96 / 10)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [a02Lower_def, epsLarge_def,
        show Real.sqrt 3 * (96 / 10 : ℝ) * (1 - 1 / 1000) / (2 * Real.pi) =
          ((96 / 10 : ℝ) * (1 - 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith
    · rw [a02Upper_def, epsLarge_def, eps2Large_def,
        show Real.sqrt 3 * (96 / 10 : ℝ) * (1 + 1 / 1000) / (2 * Real.pi) =
          ((96 / 10 : ℝ) * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith
  · dsimp only [c₁, gPosDerUb]
    rw [show p.2 ^ 2 - (-1 : ℝ) * d = p.2 ^ 2 + d by ring,
      show d * p.1 + (-1 : ℝ) * p.2 = d * p.1 - p.2 by ring]
    refine pos_quad_form_le hd ht1 ht1_np ht2_nn ht2 ?_ ?_ ?_ ?_ ?_
      (by positivity) (by norm_num) (by norm_num)
    · rw [epsLarge_def, show Real.sqrt 3 * (1 + 1 / 1000 : ℝ) / (9 * Real.pi) =
        ((1 + 1 / 1000 : ℝ) / 9) * (Real.sqrt 3 / Real.pi) by ring]; linarith
    · rw [epsLarge_def, show (1 - 1 / 1000 : ℝ) / (Real.sqrt 3 * Real.pi) =
        (1 - 1 / 1000 : ℝ) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [epsLarge_def, show 2 * (1 + 1 / 1000 : ℝ) / (Real.sqrt 3 * Real.pi) =
        (2 * (1 + 1 / 1000 : ℝ)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [epsLarge_def, show Real.sqrt 3 * (1 - 1 / 1000 : ℝ) / (2 * Real.pi) =
        ((1 - 1 / 1000 : ℝ) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith
    · rw [epsLarge_def, show Real.sqrt 3 * (1 + 1 / 1000 : ℝ) / (2 * Real.pi) =
        ((1 + 1 / 1000 : ℝ) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith

private lemma neg_quad_form_le {b b_hi a10 a10_lo a01 a01_lo a02 a02_hi d : ℝ}
    {p : ℝ × ℝ} {t1_hi t2_hi : ℝ} (hd_lo : -1 / 5 ≤ d) (hd_hi : d ≤ 0)
    (ht1 : p.1 ≤ t1_hi) (ht1_np : t1_hi ≤ 0) (ht2_lo : -1 / 5 ≤ p.2) (ht2 : p.2 ≤ t2_hi)
    (ht2_d : t2_hi ≤ d) (hb : b ≤ b_hi) (ha10 : a10_lo ≤ a10) (ha01 : a01_lo ≤ a01)
    (ha02_nn : 0 ≤ a02) (ha02 : a02 ≤ a02_hi)
    (hslope1 : 0 ≤ a10_lo - (1 / 5) * a02_hi)
    (hslope2 : 0 ≤ a01_lo + a02_hi * (-2 / 5 - (14143 / 10000) / 2)) :
    let c := -Real.sqrt 2 / 2
    b + a10 * p.1 + a01 * p.2 + a02 * (p.2 ^ 2 + (d * p.1 + c * p.2 - c * d)) ≤
      b_hi + a10_lo * t1_hi + a01_lo * t2_hi +
        a02_hi * (t2_hi ^ 2 + (d * t1_hi + (-(14143 / 10000 / 2)) * (t2_hi - d))) := by
  dsimp only
  have hs2 := sqrt_two_bounds
  have hc_lo : -(14143 / 10000 / 2 : ℝ) ≤ -Real.sqrt 2 / 2 := by linarith [hs2.2]
  have ht2_hi_np : t2_hi ≤ 0 := le_trans ht2_d hd_hi
  have ht2_hi_lo : -1 / 5 ≤ t2_hi := le_trans ht2_lo ht2
  have hslope1_d : 0 ≤ a10 + d * a02 := by
    linarith [mul_le_mul_of_nonneg_right hd_lo ha02_nn]
  have hdiff_t1 := mul_le_mul_of_nonneg_left ht1 hslope1_d
  have hsum_lo : -2 / 5 - (14143 / 10000 : ℝ) / 2 ≤ p.2 + t2_hi + (-Real.sqrt 2 / 2) := by linarith
  have hslope2_act : 0 ≤ a01 + a02 * (p.2 + t2_hi + (-Real.sqrt 2 / 2)) := by
    have hm1 := mul_le_mul_of_nonneg_left hsum_lo ha02_nn
    have hm2 := mul_le_mul_of_nonpos_right ha02 (by norm_num :
      -2 / 5 - (14143 / 10000 : ℝ) / 2 ≤ 0)
    linarith
  have hdiff_t2 : a01 * p.2 + a02 * (p.2 ^ 2 + (-Real.sqrt 2 / 2) * p.2) ≤
      a01 * t2_hi + a02 * (t2_hi ^ 2 + (-Real.sqrt 2 / 2) * t2_hi) := by
    have hid : (a01 * t2_hi + a02 * (t2_hi ^ 2 + (-Real.sqrt 2 / 2) * t2_hi)) -
        (a01 * p.2 + a02 * (p.2 ^ 2 + (-Real.sqrt 2 / 2) * p.2)) =
        (t2_hi - p.2) * (a01 + a02 * (p.2 + t2_hi + (-Real.sqrt 2 / 2))) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr ht2) hslope2_act]
  have hc_step : (-Real.sqrt 2 / 2) * (t2_hi - d) ≤ (-(14143 / 10000 / 2)) * (t2_hi - d) :=
    mul_le_mul_of_nonpos_right hc_lo (by linarith)
  have hquad_nn : 0 ≤ t2_hi ^ 2 + (d * t1_hi + (-(14143 / 10000 / 2)) * (t2_hi - d)) :=
    add_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg_of_nonpos_of_nonpos hd_hi ht1_np)
      (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by linarith)))
  have h1 := mul_le_mul_of_nonpos_right ha10 ht1_np
  have h2 := mul_le_mul_of_nonpos_right ha01 ht2_hi_np
  have h3 := le_trans (mul_le_mul_of_nonneg_left
      (show t2_hi ^ 2 + (d * t1_hi + (-Real.sqrt 2 / 2) * t2_hi - (-Real.sqrt 2 / 2) * d) ≤
        t2_hi ^ 2 + (d * t1_hi + (-(14143 / 10000 / 2)) * (t2_hi - d)) by linarith) ha02_nn)
    (mul_le_mul_of_nonneg_right ha02 hquad_nn)
  linarith

private lemma hasDerivAt_phi_neg {d : ℝ} (hd_lo : -1 / 5 ≤ d) (hd_hi : d ≤ 0) {p : ℝ × ℝ}
    {t1_hi t2_hi : ℝ} (ht1 : p.1 ≤ t1_hi) (ht1_np : t1_hi ≤ 0) (ht2_lo : -1 / 5 ≤ p.2)
    (ht2 : p.2 ≤ t2_hi) (ht2_d : t2_hi ≤ d) :
    Real.exp ((96 / 10) / 3) * g6StarNeg (96 / 10) (-Real.sqrt 2 / 2) d p ≤
        gNegValUb d t1_hi t2_hi ∧
      ∃ dG ≤ gNegDerUb d t1_hi t2_hi,
        HasDerivAt (fun a ↦ Real.exp (a / 3) * g6StarNeg a (-Real.sqrt 2 / 2) d p)
          dG (96 / 10) := by
  obtain ⟨hsp_lo, -, hrat_lo, hrat_hi⟩ := coeff_pi_sqrt3_bounds
  let c := -Real.sqrt 2 / 2
  let c₁ := Real.sqrt 3 * (1 + epsLarge) / (9 * Real.pi) +
    (1 - epsLarge) / (Real.sqrt 3 * Real.pi) * p.1 +
    2 * (1 - epsLarge) / (Real.sqrt 3 * Real.pi) * p.2 +
    (8 / 9 : ℝ) * (Real.sqrt 3 * (1 + epsLarge) / (2 * Real.pi)) *
      (p.2 ^ 2 + (d * p.1 + c * p.2 - c * d))
  have hder : HasDerivAt (fun a ↦ Real.exp (a / 3) * g6StarNeg a c d p) c₁ (96 / 10) :=
    (hasDerivAt_affine_val _ c₁ (96 / 10)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (exp_mul_g6StarNeg_eq_affine c d p))
  have ha02_ub : a02Upper (96 / 10) ≤ (8 / 9) *
      ((9 / 8) * (1 / 100) - (1 + 1 / 1000) +
        (17321 / 10000) * (96 / 10) * (1 + 1 / 1000) / (2 * (31415 / 10000))) := by
    rw [a02Upper_def, epsLarge_def, eps2Large_def,
      show Real.sqrt 3 * (96 / 10 : ℝ) * (1 + 1 / 1000) / (2 * Real.pi) =
        ((96 / 10 : ℝ) * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith
  refine ⟨?_, c₁, ?_, hder⟩
  · rw [g6StarNeg_apply, exp_third_mul_neg_third,
      show b00Upper (96 / 10) + a10Lower (96 / 10) * p.1 + a01Lower (96 / 10) * p.2 +
        a02Upper (96 / 10) * p.2 ^ 2 + a02Upper (96 / 10) * (d * p.1 + c * p.2 - c * d) =
        b00Upper (96 / 10) + a10Lower (96 / 10) * p.1 + a01Lower (96 / 10) * p.2 +
          a02Upper (96 / 10) * (p.2 ^ 2 + (d * p.1 + c * p.2 - c * d)) by ring]
    dsimp only [c, gNegValUb]
    refine neg_quad_form_le hd_lo hd_hi ht1 ht1_np ht2_lo ht2 ht2_d ?_ ?_ ?_
      (le_of_lt ?_) ha02_ub (by norm_num) (by norm_num)
    · rw [b00Upper_def, epsLarge_def, eps2Large_def,
        show Real.sqrt 3 * (96 / 10 : ℝ) * (1 + 1 / 1000) / (9 * Real.pi) =
          ((96 / 10 : ℝ) * (1 + 1 / 1000) / 9) * (Real.sqrt 3 / Real.pi) by ring]; linarith
    · rw [a10Lower_def, epsLarge_def,
        show (1 - 1 / 1000 : ℝ) * (96 / 10) / (Real.sqrt 3 * Real.pi) =
          ((1 - 1 / 1000 : ℝ) * (96 / 10)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [a01Lower_def, epsLarge_def,
        show 2 * (1 - 1 / 1000 : ℝ) * (96 / 10) / (Real.sqrt 3 * Real.pi) =
          (2 * (1 - 1 / 1000 : ℝ) * (96 / 10)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [a02Upper_def, epsLarge_def, eps2Large_def,
        show Real.sqrt 3 * (96 / 10 : ℝ) * (1 + 1 / 1000) / (2 * Real.pi) =
          ((96 / 10 : ℝ) * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith
  · dsimp only [c₁, c, gNegDerUb]
    refine neg_quad_form_le hd_lo hd_hi ht1 ht1_np ht2_lo ht2 ht2_d ?_ ?_ ?_
      (by rw [epsLarge_def]; positivity) ?_ (by norm_num) (by norm_num)
    · rw [epsLarge_def, show Real.sqrt 3 * (1 + 1 / 1000 : ℝ) / (9 * Real.pi) =
        ((1 + 1 / 1000 : ℝ) / 9) * (Real.sqrt 3 / Real.pi) by ring]; linarith
    · rw [epsLarge_def, show (1 - 1 / 1000 : ℝ) / (Real.sqrt 3 * Real.pi) =
        (1 - 1 / 1000 : ℝ) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [epsLarge_def, show 2 * (1 - 1 / 1000 : ℝ) / (Real.sqrt 3 * Real.pi) =
        (2 * (1 - 1 / 1000 : ℝ)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; linarith
    · rw [epsLarge_def, show Real.sqrt 3 * (1 + 1 / 1000 : ℝ) / (2 * Real.pi) =
        ((1 + 1 / 1000 : ℝ) / 2) * (Real.sqrt 3 / Real.pi) by ring]; linarith

private lemma hasDerivAt_exp_const_mul (r a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (a * r)) a :=
  ((Real.hasDerivAt_exp (r * a)).comp a ((hasDerivAt_id a).const_mul r)).congr_deriv
    (by rw [mul_comm r a]; ring)

private lemma hasDerivAt_exp_third_mul_tildeFT6 (p : ℝ × ℝ) :
    let x := Real.arccos p.1 / (2 * Real.pi); let u := Real.arccos p.2 / (2 * Real.pi)
    let r₁ := 1 / 3 - x ^ 2 - 3 * u ^ 2; let r₂ := 1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2
    HasDerivAt (fun a ↦ Real.exp (a / 3) * tildeFT6 a p)
      (r₁ * Real.exp ((96 / 10) * r₁) + r₂ * Real.exp ((96 / 10) * r₂)) (96 / 10) := by
  dsimp only
  exact ((hasDerivAt_exp_const_mul _ (96 / 10)).add
    (hasDerivAt_exp_const_mul _ (96 / 10))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a ↦ exp_third_mul_tildeFT6 a p)

private def Has4Cond (gStar : ℝ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici (96 / 10)) (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - gStar a p)) ∧
    0 ≤ tildeFT6 (96 / 10) p - gStar (96 / 10) p ∧
    ∃ d₀ ≥ 0, HasDerivAt (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - gStar a p)) d₀ (96 / 10)

private lemma has4_pos_of_box {d x_lo x_hi u_lo u_hi t1_hi t2_hi : ℝ} {p : ℝ × ℝ}
    (hd : 0 ≤ d) (hx_sub : x_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) (hx_hi_le : x_hi ≤ 1 / 2)
    (hx : Real.arccos p.1 / (2 * Real.pi) ∈ Set.Icc x_lo x_hi)
    (hu_lo_ge : 1 / 6 ≤ u_lo) (hu_hi_le : u_hi ≤ 3 / 10)
    (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi)
    (hsum : x_hi ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16)
    (ht1 : p.1 ≤ t1_hi) (ht1_np : t1_hi ≤ 0) (ht2_nn : 0 ≤ p.2) (ht2 : p.2 ≤ t2_hi)
    (hval_cert : gPosValUb d t1_hi t2_hi ≤ ftValLb x_hi u_hi)
    (hder_cert : gPosDerUb d t1_hi t2_hi ≤ ftDerLb x_hi u_lo u_hi) :
    Has4Cond (fun a q ↦ g6StarPos a (-1) d q) p := by
  obtain ⟨hft_val, hft_der⟩ := ft_box_bounds hx_sub hx_hi_le hx hu_lo_ge hu_hi_le hu hsum
  obtain ⟨hg_val, dG, hdG_le, hder_G⟩ := hasDerivAt_phi_pos hd ht1 ht1_np ht2_nn ht2
  have hder_F := hasDerivAt_exp_third_mul_tildeFT6 p; dsimp only at hder_F
  refine ⟨convexOn_exp_mul_tildeFT6_sub_g6StarPos (-1) d p, ?_, _, by linarith,
    (hder_F.sub hder_G).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a ↦ by simp only [Pi.sub_apply]; ring)⟩
  refine nonneg_of_mul_nonneg_right ?_ (Real.exp_pos ((96 / 10) / 3))
  rw [mul_sub, exp_third_mul_tildeFT6]
  have hid : ∀ r : ℝ, r * (96 / 10) = (96 / 10) * r := fun r ↦ mul_comm r _
  rw [hid, hid]; linarith

private lemma has4_neg_of_box {d x_lo x_hi u_lo u_hi t1_hi t2_hi : ℝ} {p : ℝ × ℝ}
    (hd_lo : -1 / 5 ≤ d) (hd_hi : d ≤ 0)
    (hx_sub : x_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) (hx_hi_le : x_hi ≤ 1 / 2)
    (hx : Real.arccos p.1 / (2 * Real.pi) ∈ Set.Icc x_lo x_hi)
    (hu_lo_ge : 1 / 6 ≤ u_lo) (hu_hi_le : u_hi ≤ 3 / 10)
    (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi)
    (hsum : x_hi ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16)
    (ht1 : p.1 ≤ t1_hi) (ht1_np : t1_hi ≤ 0) (ht2_lo : -1 / 5 ≤ p.2)
    (ht2 : p.2 ≤ t2_hi) (ht2_d : t2_hi ≤ d)
    (hval_cert : gNegValUb d t1_hi t2_hi ≤ ftValLb x_hi u_hi)
    (hder_cert : gNegDerUb d t1_hi t2_hi ≤ ftDerLb x_hi u_lo u_hi) :
    Has4Cond (fun a q ↦ g6StarNeg a (-Real.sqrt 2 / 2) d q) p := by
  obtain ⟨hft_val, hft_der⟩ := ft_box_bounds hx_sub hx_hi_le hx hu_lo_ge hu_hi_le hu hsum
  obtain ⟨hg_val, dG, hdG_le, hder_G⟩ :=
    hasDerivAt_phi_neg hd_lo hd_hi ht1 ht1_np ht2_lo ht2 ht2_d
  have hder_F := hasDerivAt_exp_third_mul_tildeFT6 p; dsimp only at hder_F
  refine ⟨convexOn_exp_mul_tildeFT6_sub_g6StarNeg (-Real.sqrt 2 / 2) d p, ?_, _, by linarith,
    (hder_F.sub hder_G).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a ↦ by simp only [Pi.sub_apply]; ring)⟩
  refine nonneg_of_mul_nonneg_right ?_ (Real.exp_pos ((96 / 10) / 3))
  rw [mul_sub, exp_third_mul_tildeFT6]
  have hid : ∀ r : ℝ, r * (96 / 10) = (96 / 10) * r := fun r ↦ mul_comm r _
  rw [hid, hid]; linarith

/-! ### 4. All Four Six-Point Boundary Segment Verifications -/

private lemma step_pos_u {d x_ex t1_hi u_lo u_hi : ℝ} {p : ℝ × ℝ}
    (hx : Real.arccos p.1 / (2 * Real.pi) = x_ex) (ht1 : p.1 ≤ t1_hi)
    (hp2_mem : p.2 ∈ Set.Icc (0 : ℝ) d) (hp2_one : p.2 ≤ 1)
    (hcert : 0 ≤ d ∧ x_ex ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧
      u_lo ∈ Set.Icc (1 / 6 : ℝ) (1 / 2) ∧ u_hi ≤ 3 / 10 ∧
      x_ex ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16 ∧ t1_hi ≤ 0 ∧
      gPosValUb d t1_hi (min d (cosUb u_lo)) ≤ ftValLb x_ex u_hi ∧
      gPosDerUb d t1_hi (min d (cosUb u_lo)) ≤ ftDerLb x_ex u_lo u_hi)
    (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi) :
    Has4Cond (fun a q ↦ g6StarPos a (-1) d q) p := by
  obtain ⟨hd, hx_in, hu_in, huhi, hsum, ht1_np, hv, hder⟩ := hcert
  exact has4_pos_of_box hd hx_in hx_in.2 ⟨hx.symm.le, hx.le⟩ hu_in.1 huhi hu hsum ht1 ht1_np
    hp2_mem.1 (le_min hp2_mem.2
      (cos_le_cosUb_of_arccos_ge ⟨by linarith [hp2_mem.1], hp2_one⟩ hu_in hu.1)) hv hder

private lemma step_pos_x {d u_lo u_hi t2_ex t1_rt x_lo x_hi : ℝ} {p : ℝ × ℝ}
    (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi) (ht2_eq : p.2 = t2_ex)
    (hp1_mem : p.1 ∈ Set.Icc (-1 : ℝ) t1_rt)
    (hcert : 0 ≤ d ∧ 0 ≤ t2_ex ∧ t1_rt ≤ 0 ∧
      x_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x_hi ≤ 1 / 2 ∧
      1 / 6 ≤ u_lo ∧ u_hi ≤ 3 / 10 ∧ x_hi ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16 ∧
      gPosValUb d (min t1_rt (cosUb x_lo)) t2_ex ≤ ftValLb x_hi u_hi ∧
      gPosDerUb d (min t1_rt (cosUb x_lo)) t2_ex ≤ ftDerLb x_hi u_lo u_hi)
    (hx : Real.arccos p.1 / (2 * Real.pi) ∈ Set.Icc x_lo x_hi) :
    Has4Cond (fun a q ↦ g6StarPos a (-1) d q) p := by
  obtain ⟨hd, ht2_nn, ht1_rt_np, hx_in, hx_hi, hu_lo, huhi, hsum, hv, hder⟩ := hcert
  exact has4_pos_of_box hd hx_in hx_hi hx hu_lo huhi hu hsum
    (le_min hp1_mem.2 (cos_le_cosUb_of_arccos_ge ⟨hp1_mem.1, by linarith [hp1_mem.2]⟩
      ⟨by linarith [hx_in.1], hx_in.2⟩ hx.1))
    (le_trans (min_le_left _ _) ht1_rt_np) (ht2_eq ▸ ht2_nn) ht2_eq.le hv hder

private lemma step_neg_u {d x_ex t1_hi u_lo u_hi : ℝ} {p : ℝ × ℝ}
    (hx : Real.arccos p.1 / (2 * Real.pi) = x_ex) (ht1 : p.1 ≤ t1_hi)
    (hp2_mem : p.2 ∈ Set.Icc (-1 / 5 : ℝ) d)
    (hcert : -1 / 5 ≤ d ∧ d ≤ 0 ∧ x_ex ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧
      u_lo ∈ Set.Icc (1 / 6 : ℝ) (1 / 2) ∧ u_hi ≤ 3 / 10 ∧
      x_ex ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16 ∧ t1_hi ≤ 0 ∧
      gNegValUb d t1_hi (min d (cosUb u_lo)) ≤ ftValLb x_ex u_hi ∧
      gNegDerUb d t1_hi (min d (cosUb u_lo)) ≤ ftDerLb x_ex u_lo u_hi)
    (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi) :
    Has4Cond (fun a q ↦ g6StarNeg a (-Real.sqrt 2 / 2) d q) p := by
  obtain ⟨hd_lo, hd_hi, hx_in, hu_in, huhi, hsum, ht1_np, hv, hder⟩ := hcert
  exact has4_neg_of_box hd_lo hd_hi hx_in hx_in.2 ⟨hx.symm.le, hx.le⟩ hu_in.1 huhi hu hsum
    ht1 ht1_np hp2_mem.1 (le_min hp2_mem.2 (cos_le_cosUb_of_arccos_ge
      ⟨by linarith [hp2_mem.1], by linarith [hp2_mem.2]⟩ hu_in hu.1)) (min_le_left _ _) hv hder

private lemma step_neg_x {d u_lo u_hi t2_ex x_lo x_hi : ℝ} {p : ℝ × ℝ}
    (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi) (ht2_eq : p.2 = t2_ex)
    (hp1_mem : p.1 ∈ Set.Icc (-1 : ℝ) 0)
    (hcert : -1 / 5 ≤ d ∧ d ≤ 0 ∧ -1 / 5 ≤ t2_ex ∧ t2_ex ≤ d ∧
      x_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x_hi ≤ 1 / 2 ∧
      1 / 6 ≤ u_lo ∧ u_hi ≤ 3 / 10 ∧ x_hi ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16 ∧
      gNegValUb d (min 0 (cosUb x_lo)) t2_ex ≤ ftValLb x_hi u_hi ∧
      gNegDerUb d (min 0 (cosUb x_lo)) t2_ex ≤ ftDerLb x_hi u_lo u_hi)
    (hx : Real.arccos p.1 / (2 * Real.pi) ∈ Set.Icc x_lo x_hi) :
    Has4Cond (fun a q ↦ g6StarNeg a (-Real.sqrt 2 / 2) d q) p := by
  obtain ⟨hd_lo, hd_hi, ht2_lo, ht2_d, hx_in, hx_hi, hu_lo, huhi, hsum, hv, hder⟩ := hcert
  exact has4_neg_of_box hd_lo hd_hi hx_in hx_hi hx hu_lo huhi hu hsum
    (le_min hp1_mem.2 (cos_le_cosUb_of_arccos_ge ⟨hp1_mem.1, by linarith [hp1_mem.2]⟩
      ⟨by linarith [hx_in.1], hx_in.2⟩ hx.1))
    (min_le_left _ _) (ht2_eq ▸ ht2_lo) ht2_eq.le ht2_d hv hder

private lemma x_mem_of_Icc_neg_one_neg_sqrt2 {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (-Real.sqrt 2 / 2)) :
    Real.arccos t / (2 * Real.pi) ∈ Set.Icc (3 / 8 : ℝ) (1 / 2) := by
  have hs2 := sqrt_two_bounds
  rw [← arccos_neg_sqrt2_div_two_pi, ← arccos_neg_one_div_two_pi]
  exact ⟨arccos_div_two_pi_antitone ⟨ht.1, by linarith [ht.2, hs2.1]⟩
      ⟨by linarith [hs2.2], by linarith [hs2.1]⟩ ht.2,
    arccos_div_two_pi_antitone ⟨by norm_num, by norm_num⟩ ⟨ht.1, by linarith [ht.2, hs2.1]⟩ ht.1⟩

private lemma x_mem_of_Icc_neg_sqrt2_zero {t : ℝ} (ht : t ∈ Set.Icc (-Real.sqrt 2 / 2) 0) :
    Real.arccos t / (2 * Real.pi) ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
  have hs2 := sqrt_two_bounds
  rw [← arccos_zero_div_two_pi, ← arccos_neg_sqrt2_div_two_pi]
  exact ⟨arccos_div_two_pi_antitone ⟨by linarith [ht.1, hs2.2], by linarith [ht.2]⟩
      ⟨by norm_num, by norm_num⟩ ht.2,
    arccos_div_two_pi_antitone ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
      ⟨by linarith [ht.1, hs2.2], by linarith [ht.2]⟩ ht.1⟩

/-- Boundary condition package (`\eqref{partialaCond}` + parameter convexity) for `g6StarPos` with
`(c, d) = (-1, 1 / 2)` on the lower-right boundary of `[-1, -√2 / 2] × [1 / 4, 1 / 2]`. -/
theorem has4_linearization1_upper {p : ℝ × ℝ}
    (hp : p ∈ rectBdry (-1) (-Real.sqrt 2 / 2) (1 / 4) (1 / 2) \
      {q ∈ rectBdry (-1) (-Real.sqrt 2 / 2) (1 / 4) (1 / 2) | q.1 = -1 ∨ q.2 = 1 / 2}) :
    ConvexOn ℝ (Set.Ici (96 / 10))
        (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a (-1) (1 / 2) p)) ∧
      0 ≤ tildeFT6 (96 / 10) p - g6StarPos (96 / 10) (-1) (1 / 2) p ∧
      ∃ d₀ ≥ 0, HasDerivAt
        (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a (-1) (1 / 2) p)) d₀ (96 / 10) := by
  change Has4Cond (fun a q ↦ g6StarPos a (-1) (1 / 2) q) p
  rcases hp with ⟨⟨⟨hp1, hp2⟩, hbd⟩, hnot⟩; have hs2 := sqrt_two_bounds
  rcases hbd with h1 | h1 | h2 | h2
  · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inl h1⟩, Or.inl h1⟩ hnot
  · have hx : Real.arccos p.1 / (2 * Real.pi) = 3 / 8 := by rw [h1, arccos_neg_sqrt2_div_two_pi]
    have ht1 : p.1 ≤ -(14142 / 10000) / 2 := by rw [h1]; linarith [hs2.1]
    have hp2' : p.2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hp2.1], hp2.2⟩
    have hu_mem : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc (1 / 6 : ℝ) (2098 / 10000) :=
      ⟨arccos_half_div_two_pi ▸ arccos_div_two_pi_antitone
          ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ ⟨by norm_num, by norm_num⟩ hp2.2,
        le_trans (arccos_div_two_pi_antitone ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hp2.1) u_quarter_mem.2⟩
    refine cover_steps (1 / 6) (183 / 1000) [195 / 1000, 204 / 1000, 2098 / 10000]
      (2098 / 10000) rfl ?_ hu_mem
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_pos_u hx ht1 hp2' (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2' (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2' (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2' (by linarith [hp2.2]) ?_, trivial⟩ <;>
      · dsimp only [gPosValUb, gPosDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · have hu := h2 ▸ u_quarter_mem
    have hp1_rt : p.1 ∈ Set.Icc (-1 : ℝ) (-(14142 / 10000) / 2) :=
      ⟨hp1.1, by linarith [hp1.2, hs2.1]⟩
    refine cover_steps (3 / 8) (387 / 1000)
      [398 / 1000, 408 / 1000, 417 / 1000, 426 / 1000, 434 / 1000, 442 / 1000,
        449 / 1000, 456 / 1000, 464 / 1000, 472 / 1000, 482 / 1000, 493 / 1000, 1 / 2]
      (1 / 2) rfl ?_ (x_mem_of_Icc_neg_one_neg_sqrt2 hp1)
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_,
      step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_,
      step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_,
      step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_,
      step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, trivial⟩ <;>
      · dsimp only [gPosValUb, gPosDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inr (Or.inr (Or.inr h2))⟩, Or.inr h2⟩ hnot

/-- Boundary condition package (`\eqref{partialaCond}` + parameter convexity) for `g6StarPos` with
`(c, d) = (-1, 1 / 4)` on the lower-right boundary of `[-1, -√2 / 2] × [0, 1 / 4]`. -/
theorem has4_linearization1_lower {p : ℝ × ℝ}
    (hp : p ∈ rectBdry (-1) (-Real.sqrt 2 / 2) 0 (1 / 4) \
      {q ∈ rectBdry (-1) (-Real.sqrt 2 / 2) 0 (1 / 4) | q.1 = -1 ∨ q.2 = 1 / 4}) :
    ConvexOn ℝ (Set.Ici (96 / 10))
        (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a (-1) (1 / 4) p)) ∧
      0 ≤ tildeFT6 (96 / 10) p - g6StarPos (96 / 10) (-1) (1 / 4) p ∧
      ∃ d₀ ≥ 0, HasDerivAt
        (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a (-1) (1 / 4) p)) d₀ (96 / 10) := by
  change Has4Cond (fun a q ↦ g6StarPos a (-1) (1 / 4) q) p
  rcases hp with ⟨⟨⟨hp1, hp2⟩, hbd⟩, hnot⟩; have hs2 := sqrt_two_bounds
  rcases hbd with h1 | h1 | h2 | h2
  · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inl h1⟩, Or.inl h1⟩ hnot
  · have hx : Real.arccos p.1 / (2 * Real.pi) = 3 / 8 := by rw [h1, arccos_neg_sqrt2_div_two_pi]
    have ht1 : p.1 ≤ -(14142 / 10000) / 2 := by rw [h1]; linarith [hs2.1]
    have hu_mem : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc (2097 / 10000 : ℝ) (1 / 4) :=
      ⟨le_trans u_quarter_mem.1 (arccos_div_two_pi_antitone
          ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ ⟨by norm_num, by norm_num⟩ hp2.2),
        arccos_zero_div_two_pi ▸ arccos_div_two_pi_antitone ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hp2.1⟩
    refine cover_steps (2097 / 10000) (219 / 1000)
      [227 / 1000, 234 / 1000, 240 / 1000, 245 / 1000, 249 / 1000, 1 / 4] (1 / 4) rfl ?_ hu_mem
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_,
      step_pos_u hx ht1 hp2 (by linarith [hp2.2]) ?_, trivial⟩ <;>
      · dsimp only [gPosValUb, gPosDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · have hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc (1 / 4 : ℝ) (1 / 4) := by
      rw [h2, arccos_zero_div_two_pi]; exact ⟨le_rfl, le_rfl⟩
    have hp1_rt : p.1 ∈ Set.Icc (-1 : ℝ) (-(14142 / 10000) / 2) :=
      ⟨hp1.1, by linarith [hp1.2, hs2.1]⟩
    refine cover_steps (3 / 8) (383 / 1000)
      [392 / 1000, 403 / 1000, 418 / 1000, 440 / 1000, 477 / 1000, 1 / 2]
      (1 / 2) rfl ?_ (x_mem_of_Icc_neg_one_neg_sqrt2 hp1)
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_,
      step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_, step_pos_x hu h2 hp1_rt ?_,
      step_pos_x hu h2 hp1_rt ?_, trivial⟩ <;>
      · dsimp only [gPosValUb, gPosDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inr (Or.inr (Or.inr h2))⟩, Or.inr h2⟩ hnot

/-- Boundary condition package (`\eqref{partialaCond}` + parameter convexity) for `g6StarNeg` with
`(c, d) = (-√2 / 2, 0)` on the left, right, and bottom edges of `[-√2 / 2, 0] × [-1 / 10, 0]`. -/
theorem has4_linearization2_upper {p : ℝ × ℝ}
    (hp : p ∈ rectBdry (-Real.sqrt 2 / 2) 0 (-1 / 10) 0 \
      {q ∈ rectBdry (-Real.sqrt 2 / 2) 0 (-1 / 10) 0 | q.2 = 0}) :
    ConvexOn ℝ (Set.Ici (96 / 10))
        (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarNeg a (-Real.sqrt 2 / 2) 0 p)) ∧
      0 ≤ tildeFT6 (96 / 10) p - g6StarNeg (96 / 10) (-Real.sqrt 2 / 2) 0 p ∧
      ∃ d₀ ≥ 0, HasDerivAt
        (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarNeg a (-Real.sqrt 2 / 2) 0 p))
        d₀ (96 / 10) := by
  change Has4Cond (fun a q ↦ g6StarNeg a (-Real.sqrt 2 / 2) 0 q) p
  rcases hp with ⟨⟨⟨hp1, hp2⟩, hbd⟩, hnot⟩; have hs2 := sqrt_two_bounds
  have hp2_ext : p.2 ∈ Set.Icc (-1 / 5 : ℝ) 0 := ⟨by linarith [hp2.1], hp2.2⟩
  have hu_seg : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc (1 / 4 : ℝ) (266 / 1000) :=
    ⟨arccos_zero_div_two_pi ▸ arccos_div_two_pi_antitone ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
        ⟨by norm_num, by norm_num⟩ hp2.2,
      le_trans (arccos_div_two_pi_antitone ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hp2.1) (by linarith [u_neg_tenth_mem.2])⟩
  rcases hbd with h1 | h1 | h2 | h2
  · have hx : Real.arccos p.1 / (2 * Real.pi) = 3 / 8 := by rw [h1, arccos_neg_sqrt2_div_two_pi]
    have ht1 : p.1 ≤ -(14142 / 10000) / 2 := by rw [h1]; linarith [hs2.1]
    refine cover_steps (1 / 4) (26 / 100) [266 / 1000] (266 / 1000) rfl ?_ hu_seg
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_neg_u hx ht1 hp2_ext ?_, step_neg_u hx ht1 hp2_ext ?_, trivial⟩ <;>
      · dsimp only [gNegValUb, gNegDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · have hx : Real.arccos p.1 / (2 * Real.pi) = 1 / 4 := by rw [h1, arccos_zero_div_two_pi]
    refine cover_steps (1 / 4) (262 / 1000) [266 / 1000] (266 / 1000) rfl ?_ hu_seg
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_neg_u hx h1.le hp2_ext ?_, step_neg_u hx h1.le hp2_ext ?_, trivial⟩ <;>
      · dsimp only [gNegValUb, gNegDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · have hu := h2 ▸ u_neg_tenth_mem
    have hp1_ext : p.1 ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hp1.1, hs2.2], hp1.2⟩
    refine cover_steps (1 / 4) (265 / 1000)
      [280 / 1000, 295 / 1000, 311 / 1000, 329 / 1000, 349 / 1000, 374 / 1000, 3 / 8]
      (3 / 8) rfl ?_ (x_mem_of_Icc_neg_sqrt2_zero hp1)
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_,
      step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_,
      step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, trivial⟩ <;>
      · dsimp only [gNegValUb, gNegDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inr (Or.inr (Or.inr h2))⟩, h2⟩ hnot

/-- Boundary condition package (`\eqref{partialaCond}` + parameter convexity) for `g6StarNeg` with
`(c, d) = (-√2 / 2, -1 / 10)` on the left, right, and bottom edges of
`[-√2 / 2, 0] × [-1 / 5, -1 / 10]`. -/
theorem has4_linearization2_lower {p : ℝ × ℝ}
    (hp : p ∈ rectBdry (-Real.sqrt 2 / 2) 0 (-1 / 5) (-1 / 10) \
      {q ∈ rectBdry (-Real.sqrt 2 / 2) 0 (-1 / 5) (-1 / 10) | q.2 = -1 / 10}) :
    ConvexOn ℝ (Set.Ici (96 / 10))
        (fun a ↦ Real.exp (a / 3) *
          (tildeFT6 a p - g6StarNeg a (-Real.sqrt 2 / 2) (-1 / 10) p)) ∧
      0 ≤ tildeFT6 (96 / 10) p - g6StarNeg (96 / 10) (-Real.sqrt 2 / 2) (-1 / 10) p ∧
      ∃ d₀ ≥ 0, HasDerivAt
        (fun a ↦ Real.exp (a / 3) *
          (tildeFT6 a p - g6StarNeg a (-Real.sqrt 2 / 2) (-1 / 10) p)) d₀ (96 / 10) := by
  change Has4Cond (fun a q ↦ g6StarNeg a (-Real.sqrt 2 / 2) (-1 / 10) q) p
  rcases hp with ⟨⟨⟨hp1, hp2⟩, hbd⟩, hnot⟩; have hs2 := sqrt_two_bounds
  have hu_seg : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc (2659 / 10000 : ℝ) (2821 / 10000) :=
    ⟨le_trans u_neg_tenth_mem.1 (arccos_div_two_pi_antitone
        ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ ⟨by norm_num, by norm_num⟩ hp2.2),
      le_trans (arccos_div_two_pi_antitone ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hp2.1) u_neg_fifth_mem.2⟩
  rcases hbd with h1 | h1 | h2 | h2
  · have hx : Real.arccos p.1 / (2 * Real.pi) = 3 / 8 := by rw [h1, arccos_neg_sqrt2_div_two_pi]
    have ht1 : p.1 ≤ -(14142 / 10000) / 2 := by rw [h1]; linarith [hs2.1]
    refine cover_steps (2659 / 10000) (277 / 1000) [2821 / 10000] (2821 / 10000) rfl ?_ hu_seg
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_neg_u hx ht1 hp2 ?_, step_neg_u hx ht1 hp2 ?_, trivial⟩ <;>
      · dsimp only [gNegValUb, gNegDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · have hx : Real.arccos p.1 / (2 * Real.pi) = 1 / 4 := by rw [h1, arccos_zero_div_two_pi]
    refine cover_steps (2659 / 10000) (275 / 1000) [28 / 100, 2821 / 10000] (2821 / 10000) rfl
      ?_ hu_seg
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_neg_u hx h1.le hp2 ?_, step_neg_u hx h1.le hp2 ?_,
      step_neg_u hx h1.le hp2 ?_, trivial⟩ <;>
      · dsimp only [gNegValUb, gNegDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · have hu := h2 ▸ u_neg_fifth_mem
    have hp1_ext : p.1 ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hp1.1, hs2.2], hp1.2⟩
    refine cover_steps (1 / 4) (255 / 1000)
      [261 / 1000, 268 / 1000, 276 / 1000, 285 / 1000, 295 / 1000, 307 / 1000,
        322 / 1000, 341 / 1000, 367 / 1000, 3 / 8]
      (3 / 8) rfl ?_ (x_mem_of_Icc_neg_sqrt2_zero hp1)
    simp only [coverList_cons, coverList_nil]
    refine ⟨step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_,
      step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_,
      step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_,
      step_neg_x hu h2 hp1_ext ?_, step_neg_x hu h2 hp1_ext ?_, trivial⟩ <;>
      · dsimp only [gNegValUb, gNegDerUb]
        simp only [ftValLb_apply, ftDerLb_apply, expLb_apply, expUb_apply, cosUb_apply]; norm_num
  · exact absurd ⟨⟨⟨hp1, hp2⟩, Or.inr (Or.inr (Or.inr h2))⟩, h2⟩ hnot

end

end Papers.arxiv_2307_15822
