module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Partha Pratim Roy, Molla
   Basir Ahamed, "Sharp bounds for second Hankel determinant of logarithmic coefficients for
   certain classes of univalent functions", arXiv:2305.12500, https://arxiv.org/abs/2305.12500v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial and Bernstein Optimization Bounds for `arXiv:2305.12500`

Establishes the explicit real polynomial optimization inequalities underlying `Theorem 2.1`,
its sharp Schur refinement (`1 / 8`), and `Theorem 2.3` in Mandal–Roy–Ahamed (`arXiv:2305.12500`):

- `Papers.arxiv_2305_12500.starlikeSymmPolyM` (`M(x, y)` on `Ω`) and its sharp upper bound
  `starlikeSymmPolyMax = 12 * (1272 + 113 * Real.sqrt 678) / 1369`, plus the boundary inequalities
  `M(x, 0) ≤ 18`, `M(0, y) ≤ 36`, and `M(x, 1 - x²) ≤ M_max`.
- `Papers.arxiv_2305_12500.schurModBound`: the fourth-order Schur modulus upper bound
  `r₀(x, y) + u * r₁(x, y) + u² * r₂(x, y) + (1 - u²) * r₄b(x, y) ≤ 36`, proved via exact
  33-term degree-`(6, 4)` Bernstein polynomial certificates `P₁, P₂ ≥ 0`.
- `Papers.arxiv_2305_12500.convexSymmPolyN` (`N(x, y)` on `Ω`) and its sharp upper bound `3328`,
  plus the boundary inequalities `N(x, 0) ≤ 1080`, `N(0, y) ≤ 3328`, and `N(x, 1 - x²) ≤ 3328`.
-/

public section

namespace Papers.arxiv_2305_12500

/-! ### Starlike symmetric-point optimization polynomial `M(x, y)` -/

section StarlikePoly

/-- The explicit upper-bound expression `M(x, y)` from the proof of `Theorem 2.1`
(`\label{th-2.1}`, `main.tex:364`) on `Ω = {(x, y) : 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 - x²}`. -/
noncomputable def starlikeSymmPolyM (x y : ℝ) : ℝ :=
  x ^ 6 + 30 * x ^ 4 * y + 6 * x ^ 3 * (1 - x ^ 2 - y ^ 2 / (1 + x)) + 72 * x ^ 2 * y ^ 2 +
    18 * x ^ 2 * (1 - x ^ 2 - y ^ 2) + 36 * y ^ 3 +
    18 * (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 + 36 * y * (1 - x ^ 2 - y ^ 2)

/-- Definitional formula for `starlikeSymmPolyM`. -/
theorem starlikeSymmPolyM_def (x y : ℝ) :
    starlikeSymmPolyM x y =
      x ^ 6 + 30 * x ^ 4 * y + 6 * x ^ 3 * (1 - x ^ 2 - y ^ 2 / (1 + x)) + 72 * x ^ 2 * y ^ 2 +
        18 * x ^ 2 * (1 - x ^ 2 - y ^ 2) + 36 * y ^ 3 +
        18 * (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 + 36 * y * (1 - x ^ 2 - y ^ 2) := by
  rw [starlikeSymmPolyM]

/-- The upper bound `(1272 + 113 * Real.sqrt 678) / 32856` asserted in `Theorem 2.1`. -/
noncomputable def starlikeSymmBound : ℝ :=
  (1272 + 113 * Real.sqrt 678) / 32856

/-- The scaled maximum `288 * starlikeSymmBound = 12 * (1272 + 113 * Real.sqrt 678) / 1369`. -/
noncomputable def starlikeSymmPolyMax : ℝ :=
  12 * (1272 + 113 * Real.sqrt 678) / 1369

/-- `288 * starlikeSymmBound = starlikeSymmPolyMax`. -/
theorem two_eighty_eight_mul_starlikeSymmBound :
    288 * starlikeSymmBound = starlikeSymmPolyMax := by
  simp only [starlikeSymmBound, starlikeSymmPolyMax]
  ring

/-- Strict comparison `1 / 8 < (1272 + 113 * Real.sqrt 678) / 32856` (`Example 1` and the
strict gap between the true sharp bound `1 / 8` and the paper's bound). -/
theorem one_eighth_lt_starlikeSymmBound : (1 / 8 : ℝ) < starlikeSymmBound := by
  have hsq : Real.sqrt 678 ^ 2 = 678 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 678 := Real.sqrt_nonneg 678
  have hlt : (2835 : ℝ) < 113 * Real.sqrt 678 := by nlinarith
  simp only [starlikeSymmBound]
  linarith

/-- Boundary inequality `M(x, 0) ≤ 18` for `0 ≤ x ≤ 1` (`main.tex:380`). -/
theorem starlikeSymmPolyM_zero_right {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    starlikeSymmPolyM x 0 ≤ 18 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h6x : 0 ≤ 6 - x := by linarith
  have hdiff :
      18 - starlikeSymmPolyM x 0 =
        x ^ 2 * (12 + 6 * (1 - x) + x ^ 3 * (6 - x)) := by
    simp only [starlikeSymmPolyM]
    ring
  have hnonneg : 0 ≤ x ^ 2 * (12 + 6 * (1 - x) + x ^ 3 * (6 - x)) := by positivity
  linarith

/-- Boundary inequality `M(0, y) ≤ 36` for `0 ≤ y ≤ 1` (`main.tex:380`). -/
theorem starlikeSymmPolyM_zero_left {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    starlikeSymmPolyM 0 y ≤ 36 := by
  have h1y2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hdiff : 36 - starlikeSymmPolyM 0 y = 18 * ((1 - y) ^ 2 + y ^ 2 * (1 - y ^ 2)) := by
    simp only [starlikeSymmPolyM]
    ring
  have hnonneg : 0 ≤ 18 * ((1 - y) ^ 2 + y ^ 2 * (1 - y ^ 2)) := by positivity
  linarith

/-- Boundary formula `M(x, 1 - x²) = 37 x⁶ - 90 x⁴ + 18 x² + 36` for `0 ≤ x` (`main.tex:384`). -/
theorem starlikeSymmPolyM_bd_eq {x : ℝ} (hx0 : 0 ≤ x) :
    starlikeSymmPolyM x (1 - x ^ 2) = 37 * x ^ 6 - 90 * x ^ 4 + 18 * x ^ 2 + 36 := by
  have h1x_ne : 1 + x ≠ 0 := by linarith
  have hquot : (1 - x ^ 2) ^ 2 / (1 + x) = (1 - x) * (1 - x ^ 2) := by
    have hfac : (1 - x ^ 2) ^ 2 = (1 - x) * (1 - x ^ 2) * (1 + x) := by ring
    rw [hfac, mul_div_cancel_right₀ _ h1x_ne]
  simp only [starlikeSymmPolyM, hquot]
  ring

/-- Boundary upper bound `M(x, 1 - x²) ≤ starlikeSymmPolyMax` for `0 ≤ x ≤ 1`. -/
theorem starlikeSymmPolyM_bd_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    starlikeSymmPolyM x (1 - x ^ 2) ≤ starlikeSymmPolyMax := by
  rw [starlikeSymmPolyM_bd_eq hx0]
  set s : ℝ := Real.sqrt 678
  have hs2 : s ^ 2 = 678 := Real.sq_sqrt (by norm_num)
  have hs_gt : (7 : ℝ) < s := by nlinarith [Real.sqrt_nonneg 678]
  set t₀ : ℝ := (30 - s) / 37
  set t₁ : ℝ := (30 + 2 * s) / 37
  have ht1 : x ^ 2 ≤ t₁ := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have : (1 : ℝ) ≤ t₁ := by simp only [t₁]; linarith
    linarith
  have hident :
      37 * x ^ 6 - 90 * x ^ 4 + 18 * x ^ 2 + 36 - starlikeSymmPolyMax =
        -37 * (x ^ 2 - t₀) ^ 2 * (t₁ - x ^ 2) := by
    simp only [starlikeSymmPolyMax, t₀, t₁]
    linear_combination ((2 * s + 111 * x ^ 2 - 90) / 1369) * hs2
  have hnonpos : -37 * (x ^ 2 - t₀) ^ 2 * (t₁ - x ^ 2) ≤ 0 := by
    have h1 : 0 ≤ (x ^ 2 - t₀) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ t₁ - x ^ 2 := sub_nonneg.mpr ht1
    nlinarith
  linarith

private noncomputable def bernQM (x s : ℝ) : ℝ :=
  18 * (1 - x) ^ 4 * (1 - s) ^ 3 + 36 * (1 - x) ^ 4 * s * (1 - s) ^ 2 +
    36 * (1 - x) ^ 4 * s ^ 2 * (1 - s) + 36 * (1 - x) ^ 4 * s ^ 3 +
    72 * x * (1 - x) ^ 3 * (1 - s) ^ 3 + 144 * x * (1 - x) ^ 3 * s * (1 - s) ^ 2 +
    108 * x * (1 - x) ^ 3 * s ^ 2 * (1 - s) + 72 * x * (1 - x) ^ 3 * s ^ 3 +
    162 * x ^ 2 * (1 - x) ^ 2 * (1 - s) ^ 3 +
    468 * x ^ 2 * (1 - x) ^ 2 * s * (1 - s) ^ 2 +
    450 * x ^ 2 * (1 - x) ^ 2 * s ^ 2 * (1 - s) +
    144 * x ^ 2 * (1 - x) ^ 2 * s ^ 3 + 174 * x ^ 3 * (1 - x) * (1 - s) ^ 3 +
    624 * x ^ 3 * (1 - x) * s * (1 - s) ^ 2 + 726 * x ^ 3 * (1 - x) * s ^ 2 * (1 - s) +
    276 * x ^ 3 * (1 - x) * s ^ 3 + 30 * x ^ 4 * (1 - s) ^ 3 +
    90 * x ^ 4 * s * (1 - s) ^ 2 + 90 * x ^ 4 * s ^ 2 * (1 - s) + 30 * x ^ 4 * s ^ 3

private lemma bernQM_nonneg {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ bernQM x s := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  dsimp only [bernQM]
  positivity

/-- Full-domain bound `M(x, y) ≤ starlikeSymmPolyMax` for `(x, y) ∈ Ω` (`main.tex:388`). -/
theorem starlikeSymmPolyM_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy_bd : y ≤ 1 - x ^ 2) :
    starlikeSymmPolyM x y ≤ starlikeSymmPolyMax := by
  rcases hx1.eq_or_lt with rfl | hx_lt
  · have hy_zero : y = 0 := by nlinarith
    rw [hy_zero]
    have hbd := starlikeSymmPolyM_zero_right hx0 hx1
    have h36 : (36 : ℝ) < starlikeSymmPolyMax := by
      have h1 := one_eighth_lt_starlikeSymmBound
      have h2 := two_eighty_eight_mul_starlikeSymmBound
      linarith
    linarith
  · have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith
    have h1x_ne : 1 + x ≠ 0 := by linarith
    set s : ℝ := y / (1 - x ^ 2)
    have hs0 : 0 ≤ s := div_nonneg hy0 h1x2_pos.le
    have hs1 : s ≤ 1 := (div_le_one h1x2_pos).mpr hy_bd
    have hy_eq : y = (1 - x ^ 2) * s := (mul_div_cancel₀ y h1x2_pos.ne').symm
    have hq_sub :
        y ^ 2 / (1 + x) = (1 - x) ^ 2 * (1 + x) * s ^ 2 := by
      rw [hy_eq]
      have hfac : ((1 - x ^ 2) * s) ^ 2 = (1 - x) ^ 2 * (1 + x) * s ^ 2 * (1 + x) := by ring
      rw [hfac, mul_div_cancel_right₀ _ h1x_ne]
    have hdiff :
        starlikeSymmPolyM x (1 - x ^ 2) - starlikeSymmPolyM x y =
          (1 - x ^ 2) * (1 - s) * bernQM x s := by
      rw [starlikeSymmPolyM_bd_eq hx0]
      simp only [starlikeSymmPolyM, hq_sub]
      rw [hy_eq]
      dsimp only [bernQM]
      ring
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have hbern := bernQM_nonneg hx0 hx1 hs0 hs1
    have hdiff_nn : 0 ≤ (1 - x ^ 2) * (1 - s) * bernQM x s := by positivity
    have hbd := starlikeSymmPolyM_bd_le hx0 hx1
    linarith

end StarlikePoly

/-! ### Fourth-order Schur modulus upper bound `≤ 36` (sharp `1 / 8` bound) -/

section SchurBoundPoly

/-- Constant-$t_3$ polynomial piece $r_0(x, y)$ in the fourth-order Schur expansion of
$288 H_{2,2}(F_f / 2)$ for $f \in \mathcal{S}^*_S$. -/
def schurR0 (x y : ℝ) : ℝ :=
  x ^ 6 + 30 * (1 - x ^ 2) * x ^ 4 * y + 6 * (1 - x ^ 2) * (12 - 11 * x ^ 2) * x ^ 2 * y ^ 2 +
    18 * (1 - x ^ 2) * (2 - 4 * x ^ 2 + 3 * x ^ 4) * y ^ 3 + 18 * (1 - x ^ 2) ^ 2 * x ^ 2 * y ^ 4

/-- Linear-$t_3$ polynomial piece $r_1(x, y)$ in the fourth-order Schur expansion of
$288 H_{2,2}(F_f / 2)$ for $f \in \mathcal{S}^*_S$. -/
def schurR1 (x y : ℝ) : ℝ :=
  6 * (1 - x ^ 2) * (1 - y ^ 2) * (x ^ 3 + 6 * x ^ 3 * y + 6 * (1 - x ^ 2) * x * y ^ 2)

/-- Quadratic-$t_3$ polynomial piece $r_2(x, y)$ in the fourth-order Schur expansion of
$288 H_{2,2}(F_f / 2)$ for $f \in \mathcal{S}^*_S$. -/
def schurR2 (x y : ℝ) : ℝ :=
  18 * (1 - x ^ 2) * (1 - y ^ 2) * ((1 - x ^ 2) * (1 + y ^ 2) + x ^ 2 * y)

/-- Linear-$t_4$ polynomial piece $r_{4b}(x, y)$ in the fourth-order Schur expansion of
$288 H_{2,2}(F_f / 2)$ for $f \in \mathcal{S}^*_S$. -/
def schurR4b (x y : ℝ) : ℝ :=
  18 * (1 - x ^ 2) * (1 - y ^ 2) * (x ^ 2 + 2 * (1 - x ^ 2) * y)

/-- Combined Schur modulus bound `r₀(x, y) + u * r₁(x, y) + u² * r₂(x, y) + (1 - u²) * r₄b(x, y)`
on `[0, 1]³`. -/
def schurModBound (x y u : ℝ) : ℝ :=
  schurR0 x y + u * schurR1 x y + u ^ 2 * schurR2 x y + (1 - u ^ 2) * schurR4b x y

/-- Definitional formula for `schurR0`. -/
theorem schurR0_def (x y : ℝ) :
    schurR0 x y =
      x ^ 6 + 30 * (1 - x ^ 2) * x ^ 4 * y +
        6 * (1 - x ^ 2) * (12 - 11 * x ^ 2) * x ^ 2 * y ^ 2 +
        18 * (1 - x ^ 2) * (2 - 4 * x ^ 2 + 3 * x ^ 4) * y ^ 3 +
        18 * (1 - x ^ 2) ^ 2 * x ^ 2 * y ^ 4 := by
  rw [schurR0]

/-- Definitional formula for `schurR1`. -/
theorem schurR1_def (x y : ℝ) :
    schurR1 x y =
      6 * (1 - x ^ 2) * (1 - y ^ 2) * (x ^ 3 + 6 * x ^ 3 * y + 6 * (1 - x ^ 2) * x * y ^ 2) := by
  rw [schurR1]

/-- Definitional formula for `schurR2`. -/
theorem schurR2_def (x y : ℝ) :
    schurR2 x y = 18 * (1 - x ^ 2) * (1 - y ^ 2) * ((1 - x ^ 2) * (1 + y ^ 2) + x ^ 2 * y) := by
  rw [schurR2]

/-- Definitional formula for `schurR4b`. -/
theorem schurR4b_def (x y : ℝ) :
    schurR4b x y = 18 * (1 - x ^ 2) * (1 - y ^ 2) * (x ^ 2 + 2 * (1 - x ^ 2) * y) := by
  rw [schurR4b]

/-- Definitional formula for `schurModBound`. -/
theorem schurModBound_def (x y u : ℝ) :
    schurModBound x y u =
      schurR0 x y + u * schurR1 x y + u ^ 2 * schurR2 x y + (1 - u ^ 2) * schurR4b x y := by
  rw [schurModBound]

private def bernP1 (x y : ℝ) : ℝ :=
  18 * (1 - x) ^ 6 * (1 - y) ^ 4 + 72 * (1 - x) ^ 6 * y * (1 - y) ^ 3 +
    108 * (1 - x) ^ 6 * y ^ 2 * (1 - y) ^ 2 + 36 * (1 - x) ^ 6 * y ^ 3 * (1 - y) +
    108 * x * (1 - x) ^ 5 * (1 - y) ^ 4 + 432 * x * (1 - x) ^ 5 * y * (1 - y) ^ 3 +
    612 * x * (1 - x) ^ 5 * y ^ 2 * (1 - y) ^ 2 + 144 * x * (1 - x) ^ 5 * y ^ 3 * (1 - y) +
    306 * x ^ 2 * (1 - x) ^ 4 * (1 - y) ^ 4 + 1206 * x ^ 2 * (1 - x) ^ 4 * y * (1 - y) ^ 3 +
    1530 * x ^ 2 * (1 - x) ^ 4 * y ^ 2 * (1 - y) ^ 2 +
    252 * x ^ 2 * (1 - x) ^ 4 * y ^ 3 * (1 - y) + 18 * x ^ 2 * (1 - x) ^ 4 * y ^ 4 +
    498 * x ^ 3 * (1 - x) ^ 3 * (1 - y) ^ 4 + 1884 * x ^ 3 * (1 - x) ^ 3 * y * (1 - y) ^ 3 +
    2094 * x ^ 3 * (1 - x) ^ 3 * y ^ 2 * (1 - y) ^ 2 +
    348 * x ^ 3 * (1 - x) ^ 3 * y ^ 3 * (1 - y) + 72 * x ^ 3 * (1 - x) ^ 3 * y ^ 4 +
    450 * x ^ 4 * (1 - x) ^ 2 * (1 - y) ^ 4 + 1572 * x ^ 4 * (1 - x) ^ 2 * y * (1 - y) ^ 3 +
    1596 * x ^ 4 * (1 - x) ^ 2 * y ^ 2 * (1 - y) ^ 2 +
    456 * x ^ 4 * (1 - x) ^ 2 * y ^ 3 * (1 - y) + 126 * x ^ 4 * (1 - x) ^ 2 * y ^ 4 +
    204 * x ^ 5 * (1 - x) * (1 - y) ^ 4 + 648 * x ^ 5 * (1 - x) * y * (1 - y) ^ 3 +
    720 * x ^ 5 * (1 - x) * y ^ 2 * (1 - y) ^ 2 + 384 * x ^ 5 * (1 - x) * y ^ 3 * (1 - y) +
    108 * x ^ 5 * (1 - x) * y ^ 4 + 35 * x ^ 6 * (1 - y) ^ 4 + 140 * x ^ 6 * y * (1 - y) ^ 3 +
    210 * x ^ 6 * y ^ 2 * (1 - y) ^ 2 + 140 * x ^ 6 * y ^ 3 * (1 - y) + 35 * x ^ 6 * y ^ 4

private def bernP2 (x y : ℝ) : ℝ :=
  36 * (1 - x) ^ 6 * (1 - y) ^ 4 + 108 * (1 - x) ^ 6 * y * (1 - y) ^ 3 +
    108 * (1 - x) ^ 6 * y ^ 2 * (1 - y) ^ 2 + 36 * (1 - x) ^ 6 * y ^ 3 * (1 - y) +
    216 * x * (1 - x) ^ 5 * (1 - y) ^ 4 + 648 * x * (1 - x) ^ 5 * y * (1 - y) ^ 3 +
    612 * x * (1 - x) ^ 5 * y ^ 2 * (1 - y) ^ 2 + 144 * x * (1 - x) ^ 5 * y ^ 3 * (1 - y) +
    522 * x ^ 2 * (1 - x) ^ 4 * (1 - y) ^ 4 + 1620 * x ^ 2 * (1 - x) ^ 4 * y * (1 - y) ^ 3 +
    1494 * x ^ 2 * (1 - x) ^ 4 * y ^ 2 * (1 - y) ^ 2 +
    252 * x ^ 2 * (1 - x) ^ 4 * y ^ 3 * (1 - y) + 18 * x ^ 2 * (1 - x) ^ 4 * y ^ 4 +
    642 * x ^ 3 * (1 - x) ^ 3 * (1 - y) ^ 4 + 2100 * x ^ 3 * (1 - x) ^ 3 * y * (1 - y) ^ 3 +
    1950 * x ^ 3 * (1 - x) ^ 3 * y ^ 2 * (1 - y) ^ 2 +
    348 * x ^ 3 * (1 - x) ^ 3 * y ^ 3 * (1 - y) + 72 * x ^ 3 * (1 - x) ^ 3 * y ^ 4 +
    432 * x ^ 4 * (1 - x) ^ 2 * (1 - y) ^ 4 + 1446 * x ^ 4 * (1 - x) ^ 2 * y * (1 - y) ^ 3 +
    1416 * x ^ 4 * (1 - x) ^ 2 * y ^ 2 * (1 - y) ^ 2 +
    456 * x ^ 4 * (1 - x) ^ 2 * y ^ 3 * (1 - y) + 126 * x ^ 4 * (1 - x) ^ 2 * y ^ 4 +
    168 * x ^ 5 * (1 - x) * (1 - y) ^ 4 + 540 * x ^ 5 * (1 - x) * y * (1 - y) ^ 3 +
    648 * x ^ 5 * (1 - x) * y ^ 2 * (1 - y) ^ 2 + 384 * x ^ 5 * (1 - x) * y ^ 3 * (1 - y) +
    108 * x ^ 5 * (1 - x) * y ^ 4 + 35 * x ^ 6 * (1 - y) ^ 4 + 140 * x ^ 6 * y * (1 - y) ^ 3 +
    210 * x ^ 6 * y ^ 2 * (1 - y) ^ 2 + 140 * x ^ 6 * y ^ 3 * (1 - y) + 35 * x ^ 6 * y ^ 4

/-- Key polynomial bound `r₀(x, y) + r₁(x, y) + r₂(x, y) ≤ 36` on `[0, 1]²`. -/
theorem schurR0_add_schurR1_add_schurR2_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    schurR0 x y + schurR1 x y + schurR2 x y ≤ 36 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hid : 36 - (schurR0 x y + schurR1 x y + schurR2 x y) = bernP1 x y := by
    dsimp only [schurR0, schurR1, schurR2, bernP1]
    ring
  have hnn : 0 ≤ bernP1 x y := by
    dsimp only [bernP1]
    positivity
  linarith

/-- Key polynomial bound `r₀(x, y) + r₁(x, y) + r₄b(x, y) ≤ 36` on `[0, 1]²`. -/
theorem schurR0_add_schurR1_add_schurR4b_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    schurR0 x y + schurR1 x y + schurR4b x y ≤ 36 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hid : 36 - (schurR0 x y + schurR1 x y + schurR4b x y) = bernP2 x y := by
    dsimp only [schurR0, schurR1, schurR4b, bernP2]
    ring
  have hnn : 0 ≤ bernP2 x y := by
    dsimp only [bernP2]
    positivity
  linarith

/-- Sharp Schur modulus bound `schurModBound x y u ≤ 36` for all `x, y, u ∈ [0, 1]`. -/
theorem schurModBound_le_thirty_six {x y u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    schurModBound x y u ≤ 36 := by
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1y2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hr1 : 0 ≤ schurR1 x y := by
    dsimp only [schurR1]
    positivity
  have hP1 := schurR0_add_schurR1_add_schurR2_le hx0 hx1 hy0 hy1
  have hP2 := schurR0_add_schurR1_add_schurR4b_le hx0 hx1 hy0 hy1
  have hconv :
      u ^ 2 * schurR2 x y + (1 - u ^ 2) * schurR4b x y ≤
        36 - (schurR0 x y + schurR1 x y) := by
    nlinarith [sq_nonneg u]
  have hu1_r1 : u * schurR1 x y ≤ schurR1 x y := by nlinarith
  dsimp only [schurModBound]
  linarith

end SchurBoundPoly

/-! ### Convex symmetric-point optimization polynomial `N(x, y)` -/

section ConvexPoly

/-- The explicit upper-bound expression `N(x, y)` from the proof of `Theorem 2.3`
(`\label{th-2.3}`, `main.tex:463`) on `Ω = {(x, y) : 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 - x²}`. -/
noncomputable def convexSymmPolyN (x y : ℝ) : ℝ :=
  175 * x ^ 6 + 2508 * x ^ 4 * y + 180 * x ^ 3 * (1 - x ^ 2 - y ^ 2 / (1 + x)) +
    5640 * x ^ 2 * y ^ 2 + 432 * x * y * (1 - x ^ 2 - y ^ 2 / (1 + x)) +
    1440 * x ^ 2 * (1 - x ^ 2 - y ^ 2) + 3328 * y ^ 3 +
    2304 * y * (1 - x ^ 2 - y ^ 2) + 1080 * (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2

/-- Definitional formula for `convexSymmPolyN`. -/
theorem convexSymmPolyN_def (x y : ℝ) :
    convexSymmPolyN x y =
      175 * x ^ 6 + 2508 * x ^ 4 * y + 180 * x ^ 3 * (1 - x ^ 2 - y ^ 2 / (1 + x)) +
        5640 * x ^ 2 * y ^ 2 + 432 * x * y * (1 - x ^ 2 - y ^ 2 / (1 + x)) +
        1440 * x ^ 2 * (1 - x ^ 2 - y ^ 2) + 3328 * y ^ 3 +
        2304 * y * (1 - x ^ 2 - y ^ 2) + 1080 * (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 := by
  rw [convexSymmPolyN]

/-- Boundary inequality `N(x, 0) ≤ 1080` for `0 ≤ x ≤ 1` (`main.tex:476`). -/
theorem convexSymmPolyN_zero_right {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    convexSymmPolyN x 0 ≤ 1080 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h36 : 0 ≤ 36 - 35 * x := by linarith
  have hdiff :
      1080 - convexSymmPolyN x 0 =
        x ^ 2 * (540 + 180 * (1 - x) + 360 * x ^ 2 + 5 * x ^ 3 * (36 - 35 * x)) := by
    simp only [convexSymmPolyN]
    ring
  have hnn :
      0 ≤ x ^ 2 * (540 + 180 * (1 - x) + 360 * x ^ 2 + 5 * x ^ 3 * (36 - 35 * x)) := by
    positivity
  linarith

/-- Boundary inequality `N(0, y) ≤ 3328` for `0 ≤ y ≤ 1` (`main.tex:476`). -/
theorem convexSymmPolyN_zero_left {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    convexSymmPolyN 0 y ≤ 3328 := by
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hdiff :
      3328 - convexSymmPolyN 0 y =
        (1 - y) * (2192 + 56 * (1 - y) + 2104 * y ^ 2 + 1080 * y ^ 3) := by
    simp only [convexSymmPolyN]
    ring
  have hnn : 0 ≤ (1 - y) * (2192 + 56 * (1 - y) + 2104 * y ^ 2 + 1080 * y ^ 3) := by positivity
  linarith

/-- Boundary formula `N(x, 1 - x²) = 2175 x⁶ - 4800 x⁴ - 528 x² + 3328` (`main.tex:480`). -/
theorem convexSymmPolyN_bd_eq {x : ℝ} (hx0 : 0 ≤ x) :
    convexSymmPolyN x (1 - x ^ 2) = 2175 * x ^ 6 - 4800 * x ^ 4 - 528 * x ^ 2 + 3328 := by
  have h1x_ne : 1 + x ≠ 0 := by linarith
  have hquot : (1 - x ^ 2) ^ 2 / (1 + x) = (1 - x) * (1 - x ^ 2) := by
    have hfac : (1 - x ^ 2) ^ 2 = (1 - x) * (1 - x ^ 2) * (1 + x) := by ring
    rw [hfac, mul_div_cancel_right₀ _ h1x_ne]
  simp only [convexSymmPolyN, hquot]
  ring

/-- Boundary upper bound `N(x, 1 - x²) ≤ 3328` for `0 ≤ x ≤ 1` (`main.tex:480`). -/
theorem convexSymmPolyN_bd_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    convexSymmPolyN x (1 - x ^ 2) ≤ 3328 := by
  rw [convexSymmPolyN_bd_eq hx0]
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hdiff :
      3328 - (2175 * x ^ 6 - 4800 * x ^ 4 - 528 * x ^ 2 + 3328) =
        3 * x ^ 2 * (176 + 875 * x ^ 2 + 725 * x ^ 2 * (1 - x ^ 2)) := by ring
  have hnn : 0 ≤ 3 * x ^ 2 * (176 + 875 * x ^ 2 + 725 * x ^ 2 * (1 - x ^ 2)) := by positivity
  linarith

private noncomputable def bernQN (x s : ℝ) : ℝ :=
  2248 * (1 - x) ^ 4 * (1 - s) ^ 3 + 6688 * (1 - x) ^ 4 * s * (1 - s) ^ 2 +
    8736 * (1 - x) ^ 4 * s ^ 2 * (1 - s) + 5376 * (1 - x) ^ 4 * s ^ 3 +
    8992 * x * (1 - x) ^ 3 * (1 - s) ^ 3 + 26320 * x * (1 - x) ^ 3 * s * (1 - s) ^ 2 +
    31488 * x * (1 - x) ^ 3 * s ^ 2 * (1 - s) + 16320 * x * (1 - x) ^ 3 * s ^ 3 +
    15928 * x ^ 2 * (1 - x) ^ 2 * (1 - s) ^ 3 +
    50896 * x ^ 2 * (1 - x) ^ 2 * s * (1 - s) ^ 2 +
    57240 * x ^ 2 * (1 - x) ^ 2 * s ^ 2 * (1 - s) +
    22272 * x ^ 2 * (1 - x) ^ 2 * s ^ 3 + 13692 * x ^ 3 * (1 - x) * (1 - s) ^ 3 +
    49296 * x ^ 3 * (1 - x) * s * (1 - s) ^ 2 + 57516 * x ^ 3 * (1 - x) * s ^ 2 * (1 - s) +
    21912 * x ^ 3 * (1 - x) * s ^ 3 + 2508 * x ^ 4 * (1 - s) ^ 3 +
    7524 * x ^ 4 * s * (1 - s) ^ 2 + 7524 * x ^ 4 * s ^ 2 * (1 - s) + 2508 * x ^ 4 * s ^ 3

private lemma bernQN_nonneg {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ bernQN x s := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  dsimp only [bernQN]
  positivity

/-- Full-domain bound `N(x, y) ≤ 3328` for `(x, y) ∈ Ω` (`main.tex:484`). -/
theorem convexSymmPolyN_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy_bd : y ≤ 1 - x ^ 2) :
    convexSymmPolyN x y ≤ 3328 := by
  rcases hx1.eq_or_lt with rfl | hx_lt
  · have hy_zero : y = 0 := by nlinarith
    rw [hy_zero]
    exact (convexSymmPolyN_zero_right hx0 hx1).trans (by norm_num)
  · have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith
    have h1x_ne : 1 + x ≠ 0 := by linarith
    set s : ℝ := y / (1 - x ^ 2)
    have hs0 : 0 ≤ s := div_nonneg hy0 h1x2_pos.le
    have hs1 : s ≤ 1 := (div_le_one h1x2_pos).mpr hy_bd
    have hy_eq : y = (1 - x ^ 2) * s := (mul_div_cancel₀ y h1x2_pos.ne').symm
    have hq_sub :
        y ^ 2 / (1 + x) = (1 - x) ^ 2 * (1 + x) * s ^ 2 := by
      rw [hy_eq]
      have hfac : ((1 - x ^ 2) * s) ^ 2 = (1 - x) ^ 2 * (1 + x) * s ^ 2 * (1 + x) := by ring
      rw [hfac, mul_div_cancel_right₀ _ h1x_ne]
    have hdiff :
        convexSymmPolyN x (1 - x ^ 2) - convexSymmPolyN x y =
          (1 - x ^ 2) * (1 - s) * bernQN x s := by
      rw [convexSymmPolyN_bd_eq hx0]
      simp only [convexSymmPolyN, hq_sub]
      rw [hy_eq]
      dsimp only [bernQN]
      ring
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have hbern := bernQN_nonneg hx0 hx1 hs0 hs1
    have hdiff_nn : 0 ≤ (1 - x ^ 2) * (1 - s) * bernQN x s := by positivity
    have hbd := convexSymmPolyN_bd_le hx0 hx1
    linarith

end ConvexPoly

end Papers.arxiv_2305_12500
