module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Growth Analysis for the 3-Strand Positive Singular Braid Monoid

Analytic, algebraic, and asymptotic properties of any nonnegative integer sequence whose ordinary
generating series has reciprocal $(1 - t)(1 - 3t - t^2 + 2t^3)$, as arises for the 3-strand
positive singular braid monoid $SB_3^+$.

## Main declarations

- **Denominator polynomial, cubic factor, depressed cubic, and Cardano discriminant**:
  - `Papers.arxiv_2311_00881.sb3DenomPoly`, `Papers.arxiv_2311_00881.sb3DenomPoly_expanded`.
  - `Papers.arxiv_2311_00881.sb3Cubic`, `Papers.arxiv_2311_00881.sb3DepressedCubic`,
    `Papers.arxiv_2311_00881.sb3Cubic_depressed`.
  - `Papers.arxiv_2311_00881.sb3CardanoDiscr`, `Papers.arxiv_2311_00881.sb3CardanoDiscr_eq`,
    `Papers.arxiv_2311_00881.sb3CardanoDiscr_neg`.
- **Exact trigonometric roots, ordering, and rational enclosures**:
  - `Papers.arxiv_2311_00881.sb3Angle`, `Papers.arxiv_2311_00881.sb3Root₁`,
    `Papers.arxiv_2311_00881.sb3Root₂`, `Papers.arxiv_2311_00881.sb3Root₃`.
  - `Papers.arxiv_2311_00881.sb3Cubic_sb3Root₁`, `Papers.arxiv_2311_00881.sb3Cubic_sb3Root₂`,
    `Papers.arxiv_2311_00881.sb3Cubic_sb3Root₃`.
  - `Papers.arxiv_2311_00881.sb3Root₁_lt_neg_one`, `Papers.arxiv_2311_00881.sb3Root₂_pos`,
    `Papers.arxiv_2311_00881.sb3Root₂_lt_one`, `Papers.arxiv_2311_00881.one_lt_sb3Root₃`,
    `Papers.arxiv_2311_00881.sb3Root₁_lt_sb3Root₂`,
    `Papers.arxiv_2311_00881.sb3Root₂_lt_sb3Root₃`,
    `Papers.arxiv_2311_00881.one_lt_abs_sb3Root₁`,
    `Papers.arxiv_2311_00881.one_lt_abs_sb3Root₃`.
  - `Papers.arxiv_2311_00881.sb3Root₁_bounds`, `Papers.arxiv_2311_00881.sb3Root₂_bounds`,
    `Papers.arxiv_2311_00881.sb3Root₃_bounds`,
    `Papers.arxiv_2311_00881.sb3Root₂_inv_bounds_tight`,
    `Papers.arxiv_2311_00881.sb3Root₂_inv_bounds`,
    `Papers.arxiv_2311_00881.goldenRatio_lt_sb3Root₂_inv`.
- **Vieta identities, cubic factorization, and partial fractions**:
  - `Papers.arxiv_2311_00881.sb3Root_sum`, `Papers.arxiv_2311_00881.sb3Root_pair_sum`,
    `Papers.arxiv_2311_00881.sb3Root_mul`, `Papers.arxiv_2311_00881.sb3Cubic_eq_prod`,
    `Papers.arxiv_2311_00881.sb3Rational_eq_neg_prod`.
  - `Papers.arxiv_2311_00881.sb3Coeff₀`, `Papers.arxiv_2311_00881.sb3Coeff₁`,
    `Papers.arxiv_2311_00881.sb3Coeff₂`, `Papers.arxiv_2311_00881.sb3Coeff₃`,
    `Papers.arxiv_2311_00881.sb3Coeff₁_def`, `Papers.arxiv_2311_00881.sb3Coeff₂_def`,
    `Papers.arxiv_2311_00881.sb3Coeff₃_def`,
    `Papers.arxiv_2311_00881.sb3Rational_eq_partialFractions`,
    `Papers.arxiv_2311_00881.sb3Coeff₂_pos`, `Papers.arxiv_2311_00881.sb3Coeff₃_pos`,
    `Papers.arxiv_2311_00881.sb3Coeff₁_bounds`, `Papers.arxiv_2311_00881.sb3Coeff₂_bounds`,
    `Papers.arxiv_2311_00881.sb3Coeff₃_bounds`.
  - `Papers.arxiv_2311_00881.erratum_sysx2_sign_counterexample`,
    `Papers.arxiv_2311_00881.erratum_a3_sign_counterexample`.
- **Recurrences, Binet formula, analytic series, and exponential growth rate**:
  - `Papers.arxiv_2311_00881.seqExt`, `Papers.arxiv_2311_00881.seq_zero_of_denomPoly`,
    `Papers.arxiv_2311_00881.seq_rec_four_of_denomPoly`,
    `Papers.arxiv_2311_00881.seq_rec_three_of_denomPoly`,
    `Papers.arxiv_2311_00881.seq_values_of_denomPoly`.
  - `Papers.arxiv_2311_00881.seq_binet_of_denomPoly`,
    `Papers.arxiv_2311_00881.hasSum_seq_of_denomPoly`,
    `Papers.arxiv_2311_00881.tendsto_seq_mul_root₂_pow_of_denomPoly`,
    `Papers.arxiv_2311_00881.tendsto_growthRate_of_denomPoly`.

## Source correspondence

Corresponds to Section 2 and Section 4 of A. L. Anisimov, G. A. Kameneva, and V. V. Vershinin,
*On the generating function and growth of the positive singular braid monoid* (`arXiv:2311.00881`).

## Formalization Notes

Two sign discrepancies in Section 4 of the source preprint are recorded and witnessed explicitly:
1. In `\label{sysx2}`, the denominator factorization omits an overall minus sign because
   $2t^3 - t^2 - 3t + 1 = -2(r_1 - t)(r_2 - t)(r_3 - t)$; at $t = 0$ the left-hand side is $1$
   while the unsigned right-hand side evaluates to $-1$
   (`Papers.arxiv_2311_00881.erratum_sysx2_sign_counterexample`).
2. In the displayed formula for $a_3$, an extra leading minus sign makes the formula evaluate to
   $-a_3 < 0$ (disagreeing with the stated positive approximation $0.5752399310$ and with the
   partial fraction identity at $t = 0$); the corrected formula without the leading minus sign is
   used in `Papers.arxiv_2311_00881.sb3Coeff₃`
   (`Papers.arxiv_2311_00881.erratum_a3_sign_counterexample`).
-/

namespace Papers.arxiv_2311_00881

@[expose] public section

/-! ### Denominator polynomial, cubic factor, depressed form, and discriminant -/

/-- The integer denominator polynomial $(1 - X)(1 - 3X - X^2 + 2X^3)$ of the generating series
for the 3-strand positive singular braid monoid. -/
noncomputable def sb3DenomPoly : Polynomial ℤ :=
  (1 - Polynomial.X) * (1 - 3 * Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3)

/-- Unfolding lemma for `sb3DenomPoly`. -/
theorem sb3DenomPoly_def :
    sb3DenomPoly =
      (1 - Polynomial.X) * (1 - 3 * Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) :=
  rfl

/-- Expanded form of `sb3DenomPoly`:
$(1 - X)(1 - 3X - X^2 + 2X^3) = 1 - 4X + 2X^2 + 3X^3 - 2X^4$. -/
theorem sb3DenomPoly_expanded :
    sb3DenomPoly =
      1 - 4 * Polynomial.X + 2 * Polynomial.X ^ 2 +
        3 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 := by
  rw [sb3DenomPoly_def]
  ring

/-- The cubic factor $2t^3 - t^2 - 3t + 1$ of the denominator polynomial, viewed on `ℝ`. -/
def sb3Cubic (t : ℝ) : ℝ :=
  2 * t ^ 3 - t ^ 2 - 3 * t + 1

/-- Functional unfolding lemma for `sb3Cubic`. -/
theorem sb3Cubic_def : sb3Cubic = fun t : ℝ ↦ 2 * t ^ 3 - t ^ 2 - 3 * t + 1 :=
  rfl

@[simp, grind =]
theorem sb3Cubic_apply (t : ℝ) : sb3Cubic t = 2 * t ^ 3 - t ^ 2 - 3 * t + 1 :=
  rfl

/-- The depressed cubic $y^3 - \frac{19}{12} y + \frac{13}{54}$ associated to `sb3Cubic` via
$t = y + \frac{1}{6}$. -/
noncomputable def sb3DepressedCubic (y : ℝ) : ℝ :=
  y ^ 3 - (19 / 12 : ℝ) * y + (13 / 54 : ℝ)

/-- Functional unfolding lemma for `sb3DepressedCubic`. -/
theorem sb3DepressedCubic_def :
    sb3DepressedCubic = fun y : ℝ ↦ y ^ 3 - (19 / 12 : ℝ) * y + (13 / 54 : ℝ) :=
  rfl

@[simp, grind =]
theorem sb3DepressedCubic_apply (y : ℝ) :
    sb3DepressedCubic y = y ^ 3 - (19 / 12 : ℝ) * y + (13 / 54 : ℝ) :=
  rfl

/-- Shifting $t = y + \frac{1}{6}$ converts `sb3Cubic` into twice `sb3DepressedCubic`. -/
theorem sb3Cubic_depressed (y : ℝ) : sb3Cubic (y + 1 / 6) = 2 * sb3DepressedCubic y := by
  simp only [sb3Cubic_apply, sb3DepressedCubic_apply]
  ring

/-- The Cardano discriminant $\Delta = \frac{q^2}{4} + \frac{p^3}{27}$ of `sb3DepressedCubic`,
where $p = -\frac{19}{12}$ and $q = \frac{13}{54}$. -/
noncomputable def sb3CardanoDiscr : ℝ :=
  (1 / 4 : ℝ) * (13 / 54) ^ 2 + (1 / 27 : ℝ) * (-19 / 12) ^ 3

/-- Unfolding lemma for `sb3CardanoDiscr`. -/
theorem sb3CardanoDiscr_def :
    sb3CardanoDiscr = (1 / 4 : ℝ) * (13 / 54) ^ 2 + (1 / 27 : ℝ) * (-19 / 12) ^ 3 :=
  rfl

/-- Exact rational value of the Cardano discriminant: $\Delta = -\frac{229}{1728}$. -/
@[simp, grind =]
theorem sb3CardanoDiscr_eq : sb3CardanoDiscr = -229 / 1728 := by
  rw [sb3CardanoDiscr_def]
  norm_num

/-- The Cardano discriminant is strictly negative, corresponding to three distinct real roots. -/
theorem sb3CardanoDiscr_neg : sb3CardanoDiscr < 0 := by
  rw [sb3CardanoDiscr_eq]
  norm_num

/-! ### Exact trigonometric roots, location, ordering, and rational bounds -/

/-- The trisection angle $\theta = \frac{1}{3} \arccos\!\left(\frac{26\sqrt{19}}{361}\right)$
used in the trigonometric representation of the three real roots of `sb3Cubic`. -/
noncomputable def sb3Angle : ℝ :=
  Real.arccos (26 * Real.sqrt 19 / 361) / 3

/-- Unfolding lemma for `sb3Angle`. -/
theorem sb3Angle_def : sb3Angle = Real.arccos (26 * Real.sqrt 19 / 361) / 3 :=
  rfl

/-- The smallest real root $r_1 = -\frac{\sqrt{19}\cos\theta}{3} + \frac{1}{6}$ of `sb3Cubic`. -/
noncomputable def sb3Root₁ : ℝ :=
  -(Real.sqrt 19 * Real.cos sb3Angle) / 3 + 1 / 6

/-- Unfolding lemma for `sb3Root₁`. -/
theorem sb3Root₁_def : sb3Root₁ = -(Real.sqrt 19 * Real.cos sb3Angle) / 3 + 1 / 6 :=
  rfl

/-- The middle real root $r_2 = \frac{\sqrt{19}\cos(\theta + \pi/3)}{3} + \frac{1}{6}$ of
`sb3Cubic`, whose reciprocal $r_2^{-1}$ is the exponential growth rate. -/
noncomputable def sb3Root₂ : ℝ :=
  Real.sqrt 19 * Real.cos (sb3Angle + Real.pi / 3) / 3 + 1 / 6

/-- Unfolding lemma for `sb3Root₂`. -/
theorem sb3Root₂_def : sb3Root₂ = Real.sqrt 19 * Real.cos (sb3Angle + Real.pi / 3) / 3 + 1 / 6 :=
  rfl

/-- The largest real root $r_3 = \frac{\sqrt{19}\cos(\pi/3 - \theta)}{3} + \frac{1}{6}$ of
`sb3Cubic`. -/
noncomputable def sb3Root₃ : ℝ :=
  Real.sqrt 19 * Real.cos (Real.pi / 3 - sb3Angle) / 3 + 1 / 6

/-- Unfolding lemma for `sb3Root₃`. -/
theorem sb3Root₃_def : sb3Root₃ = Real.sqrt 19 * Real.cos (Real.pi / 3 - sb3Angle) / 3 + 1 / 6 :=
  rfl

private lemma arccosArg_bounds :
    0 < 26 * Real.sqrt 19 / 361 ∧ 26 * Real.sqrt 19 / 361 < 1 / 2 := by
  have hpos : 0 < Real.sqrt 19 := by positivity
  have hsq : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  refine ⟨by positivity, ?_⟩
  nlinarith

private lemma cos_three_mul_sb3Angle :
    Real.cos (3 * sb3Angle) = 26 * Real.sqrt 19 / 361 := by
  have harg := arccosArg_bounds
  rw [sb3Angle_def, mul_div_cancel₀ _ (by norm_num)]
  exact Real.cos_arccos (by linarith) (by linarith)

private lemma sb3Angle_bounds : Real.pi / 9 < sb3Angle ∧ sb3Angle < Real.pi / 6 := by
  have harg := arccosArg_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]
  have hgt : Real.pi / 3 < Real.arccos (26 * Real.sqrt 19 / 361) := by
    rw [← hhalf]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ harg.2
  have hlt : Real.arccos (26 * Real.sqrt 19 / 361) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ harg.1
  rw [sb3Angle_def]
  constructor <;> linarith

private lemma sb3Cubic_trig_root {φ : ℝ}
    (hφ : Real.cos (3 * φ) = -(26 * Real.sqrt 19 / 361)) :
    sb3Cubic (Real.sqrt 19 * Real.cos φ / 3 + 1 / 6) = 0 := by
  rw [sb3Cubic_depressed, sb3DepressedCubic_apply]
  have hsq : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have h3 : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ = -(26 * Real.sqrt 19 / 361) := by
    rw [← Real.cos_three_mul, hφ]
  have hdep :
      (Real.sqrt 19 * Real.cos φ / 3) ^ 3 - (19 / 12 : ℝ) * (Real.sqrt 19 * Real.cos φ / 3) +
        (13 / 54 : ℝ) =
      (19 * Real.sqrt 19 / 108) * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) + 13 / 54 := by
    linear_combination (Real.cos φ ^ 3 * Real.sqrt 19 / 27) * hsq
  rw [hdep, h3]
  have hsq' : (19 * Real.sqrt 19 / 108) * -(26 * Real.sqrt 19 / 361) + 13 / 54 =
      -(13 / 1026 : ℝ) * (Real.sqrt 19 ^ 2) + 13 / 54 := by ring
  rw [hsq', hsq]
  norm_num

/-- `sb3Root₁` is a root of `sb3Cubic`. -/
theorem sb3Cubic_sb3Root₁ : sb3Cubic sb3Root₁ = 0 := by
  have hrew : sb3Root₁ = Real.sqrt 19 * Real.cos (sb3Angle + Real.pi) / 3 + 1 / 6 := by
    rw [sb3Root₁_def, Real.cos_add_pi]
    ring
  rw [hrew]
  apply sb3Cubic_trig_root
  have hangle : 3 * (sb3Angle + Real.pi) = 3 * sb3Angle + Real.pi + 2 * Real.pi := by ring
  rw [hangle, Real.cos_add_two_pi, Real.cos_add_pi, cos_three_mul_sb3Angle]

/-- `sb3Root₂` is a root of `sb3Cubic`. -/
theorem sb3Cubic_sb3Root₂ : sb3Cubic sb3Root₂ = 0 := by
  rw [sb3Root₂_def]
  apply sb3Cubic_trig_root
  have hangle : 3 * (sb3Angle + Real.pi / 3) = 3 * sb3Angle + Real.pi := by ring
  rw [hangle, Real.cos_add_pi, cos_three_mul_sb3Angle]

/-- `sb3Root₃` is a root of `sb3Cubic`. -/
theorem sb3Cubic_sb3Root₃ : sb3Cubic sb3Root₃ = 0 := by
  rw [sb3Root₃_def]
  apply sb3Cubic_trig_root
  have hangle : 3 * (Real.pi / 3 - sb3Angle) = Real.pi - 3 * sb3Angle := by ring
  rw [hangle, Real.cos_pi_sub, cos_three_mul_sb3Angle]

/-- The smallest root satisfies $r_1 < -1$. -/
theorem sb3Root₁_lt_neg_one : sb3Root₁ < -1 := by
  have hθ := sb3Angle_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.sqrt 3 / 2 < Real.cos sb3Angle := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ.2
  have h19 : 0 < Real.sqrt 19 := by positivity
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hsq19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod : 7 < Real.sqrt 19 * Real.sqrt 3 := by nlinarith
  rw [sb3Root₁_def]
  nlinarith

/-- The middle root is strictly positive: $0 < r_2$. -/
theorem sb3Root₂_pos : 0 < sb3Root₂ := by
  have hθ := sb3Angle_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : 0 < Real.cos (sb3Angle + Real.pi / 3) := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have h19 : 0 < Real.sqrt 19 := by positivity
  rw [sb3Root₂_def]
  nlinarith

/-- The middle root satisfies $r_2 < 1$. -/
theorem sb3Root₂_lt_one : sb3Root₂ < 1 := by
  have hθ := sb3Angle_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos (sb3Angle + Real.pi / 3) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have h19 : 0 < Real.sqrt 19 := by positivity
  have hsq19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have h19lt : Real.sqrt 19 < 5 := by nlinarith
  rw [sb3Root₂_def]
  nlinarith

/-- The largest root satisfies $1 < r_3$. -/
theorem one_lt_sb3Root₃ : 1 < sb3Root₃ := by
  have hθ := sb3Angle_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.sqrt 2 / 2 < Real.cos (Real.pi / 3 - sb3Angle) := by
    rw [← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have h19 : 0 < Real.sqrt 19 := by positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hsq19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : 6 < Real.sqrt 19 * Real.sqrt 2 := by nlinarith
  rw [sb3Root₃_def]
  nlinarith

/-- Strict ordering $r_1 < r_2$. -/
theorem sb3Root₁_lt_sb3Root₂ : sb3Root₁ < sb3Root₂ :=
  lt_trans sb3Root₁_lt_neg_one (lt_trans (by norm_num) sb3Root₂_pos)

/-- Strict ordering $r_2 < r_3$. -/
theorem sb3Root₂_lt_sb3Root₃ : sb3Root₂ < sb3Root₃ :=
  lt_trans sb3Root₂_lt_one one_lt_sb3Root₃

/-- Strict ordering $r_1 < r_3$. -/
theorem sb3Root₁_lt_sb3Root₃ : sb3Root₁ < sb3Root₃ :=
  lt_trans sb3Root₁_lt_sb3Root₂ sb3Root₂_lt_sb3Root₃

/-- The smallest root lies strictly outside the closed unit disk: $1 < |r_1|$. -/
theorem one_lt_abs_sb3Root₁ : 1 < |sb3Root₁| := by
  have h := sb3Root₁_lt_neg_one
  rw [abs_of_neg (by linarith)]
  linarith

/-- The largest root lies strictly outside the closed unit disk: $1 < |r_3|$. -/
theorem one_lt_abs_sb3Root₃ : 1 < |sb3Root₃| := by
  have h := one_lt_sb3Root₃
  rw [abs_of_pos (by linarith)]
  exact h

/-- Pairwise distinctness $r_1 \ne r_2$. -/
theorem sb3Root₁_ne_sb3Root₂ : sb3Root₁ ≠ sb3Root₂ :=
  ne_of_lt sb3Root₁_lt_sb3Root₂

/-- Pairwise distinctness $r_1 \ne r_3$. -/
theorem sb3Root₁_ne_sb3Root₃ : sb3Root₁ ≠ sb3Root₃ :=
  ne_of_lt sb3Root₁_lt_sb3Root₃

/-- Pairwise distinctness $r_2 \ne r_3$. -/
theorem sb3Root₂_ne_sb3Root₃ : sb3Root₂ ≠ sb3Root₃ :=
  ne_of_lt sb3Root₂_lt_sb3Root₃

/-- The root $r_1$ is nonzero. -/
theorem sb3Root₁_ne_zero : sb3Root₁ ≠ 0 :=
  ne_of_lt (lt_trans sb3Root₁_lt_neg_one (by norm_num))

/-- The root $r_2$ is nonzero. -/
theorem sb3Root₂_ne_zero : sb3Root₂ ≠ 0 :=
  ne_of_gt sb3Root₂_pos

/-- The root $r_3$ is nonzero. -/
theorem sb3Root₃_ne_zero : sb3Root₃ ≠ 0 :=
  ne_of_gt (lt_trans (by norm_num) one_lt_sb3Root₃)

private lemma sb3Cubic_strictMono_Iic : StrictMonoOn sb3Cubic (Set.Iic (-3 / 5 : ℝ)) := by
  intro a ha b hb hab
  have ha' : a ≤ -3 / 5 := ha
  have hb' : b ≤ -3 / 5 := hb
  have hdiff : sb3Cubic b - sb3Cubic a = (b - a) * (2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3) := by
    simp only [sb3Cubic_apply]
    ring
  have hq : 0 < 2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3 := by
    let u : ℝ := -3 / 5 - a
    let v : ℝ := -3 / 5 - b
    have hu : 0 ≤ u := sub_nonneg.mpr ha'
    have hv : 0 ≤ v := sub_nonneg.mpr hb'
    have hid :
        2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3 =
          9 / 25 + (23 / 5) * (u + v) + 2 * (u ^ 2 + u * v + v ^ 2) := by
      dsimp [u, v]
      ring
    have hsq2 : 0 ≤ u ^ 2 + u * v + v ^ 2 := by
      have hid2 : u ^ 2 + u * v + v ^ 2 = (u + v / 2) ^ 2 + 3 / 4 * v ^ 2 := by ring
      rw [hid2]
      positivity
    rw [hid]
    linarith
  nlinarith

private lemma sb3Cubic_strictAnti_Icc : StrictAntiOn sb3Cubic (Set.Icc (0 : ℝ) (4 / 5)) := by
  intro a ha b hb hab
  have hdiff : sb3Cubic b - sb3Cubic a = (b - a) * (2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3) := by
    simp only [sb3Cubic_apply]
    ring
  have hq : 2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3 < 0 := by
    have hid :
        2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3 =
          (a - 4 / 5) * (2 * a + 3 / 5) + (b - 4 / 5) * (2 * b + 3 / 5) +
            2 * (a * b - 16 / 25) - 19 / 25 := by
      ring
    rw [hid]
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  nlinarith

private lemma sb3Cubic_strictMono_Ici : StrictMonoOn sb3Cubic (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  have ha' : 1 ≤ a := ha
  have hb' : 1 ≤ b := hb
  have hdiff : sb3Cubic b - sb3Cubic a = (b - a) * (2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3) := by
    simp only [sb3Cubic_apply]
    ring
  have hq : 0 < 2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3 := by
    let u : ℝ := a - 1
    let v : ℝ := b - 1
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hid :
        2 * (a ^ 2 + a * b + b ^ 2) - (a + b) - 3 =
          1 + 5 * (u + v) + 2 * (u ^ 2 + u * v + v ^ 2) := by
      dsimp [u, v]
      ring
    rw [hid]
    nlinarith
  nlinarith

private lemma sb3Root₂_lt_four_fifths : sb3Root₂ < 4 / 5 := by
  by_contra h
  push Not at h
  have hlt1 : sb3Root₂ < 1 := sb3Root₂_lt_one
  have hzero : sb3Cubic sb3Root₂ = 0 := sb3Cubic_sb3Root₂
  simp only [sb3Cubic_apply] at hzero
  have hid :
      2 * sb3Root₂ ^ 3 - sb3Root₂ ^ 2 - 3 * sb3Root₂ + 1 =
        (sb3Root₂ - 1) * (2 * sb3Root₂ ^ 2 + sb3Root₂ - 2) - 1 := by ring
  have hq : 2 * sb3Root₂ ^ 2 + sb3Root₂ - 2 > 0 := by nlinarith
  have hneg1 : sb3Root₂ - 1 < 0 := by linarith
  have hmul : (sb3Root₂ - 1) * (2 * sb3Root₂ ^ 2 + sb3Root₂ - 2) < 0 :=
    mul_neg_of_neg_of_pos hneg1 hq
  linarith

private lemma root_mem_of_strictMonoOn {s : Set ℝ} (hs : StrictMonoOn sb3Cubic s)
    {x lo hi : ℝ} (hx : x ∈ s) (hlo_mem : lo ∈ s) (hhi_mem : hi ∈ s)
    (hxz : sb3Cubic x = 0) (hlo : sb3Cubic lo < 0) (hhi : 0 < sb3Cubic hi) :
    lo < x ∧ x < hi := by
  rw [← hxz] at hlo hhi
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact lt_irrefl _ hlo
    · exact not_lt_of_gt hlo (hs hx hlo_mem hlt)
  · by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact lt_irrefl _ hhi
    · exact not_lt_of_gt hhi (hs hhi_mem hx hlt)

/-- Nine-digit rational enclosure of the smallest root:
$-1.161702139 < r_1 < -1.161702138$. -/
theorem sb3Root₁_bounds : -1.161702139 < sb3Root₁ ∧ sb3Root₁ < -1.161702138 :=
  root_mem_of_strictMonoOn sb3Cubic_strictMono_Iic
    (by change sb3Root₁ ≤ -3 / 5; linarith [sb3Root₁_lt_neg_one])
    (by norm_num) (by norm_num) sb3Cubic_sb3Root₁
    (by simp only [sb3Cubic_apply]; norm_num) (by simp only [sb3Cubic_apply]; norm_num)

/-- Nine-digit rational enclosure of the middle root:
$0.321036816 < r_2 < 0.321036817$. -/
theorem sb3Root₂_bounds : 0.321036816 < sb3Root₂ ∧ sb3Root₂ < 0.321036817 := by
  have hlo : 0 < sb3Cubic 0.321036816 := by simp only [sb3Cubic_apply]; norm_num
  have hhi : sb3Cubic 0.321036817 < 0 := by simp only [sb3Cubic_apply]; norm_num
  have hr : sb3Root₂ ∈ Set.Icc (0 : ℝ) (4 / 5) :=
    ⟨le_of_lt sb3Root₂_pos, le_of_lt sb3Root₂_lt_four_fifths⟩
  rw [← sb3Cubic_sb3Root₂] at hlo hhi
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · exact lt_irrefl _ (heq ▸ hlo)
    · exact not_lt_of_gt hlo (sb3Cubic_strictAnti_Icc hr ⟨by norm_num, by norm_num⟩ hlt)
  · by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · exact lt_irrefl _ (heq ▸ hhi)
    · exact not_lt_of_gt hhi (sb3Cubic_strictAnti_Icc ⟨by norm_num, by norm_num⟩ hr hlt)

/-- Nine-digit rational enclosure of the largest root:
$1.340665321 < r_3 < 1.340665322$. -/
theorem sb3Root₃_bounds : 1.340665321 < sb3Root₃ ∧ sb3Root₃ < 1.340665322 :=
  root_mem_of_strictMonoOn sb3Cubic_strictMono_Ici
    (le_of_lt one_lt_sb3Root₃) (by norm_num) (by norm_num) sb3Cubic_sb3Root₃
    (by simp only [sb3Cubic_apply]; norm_num) (by simp only [sb3Cubic_apply]; norm_num)

/-- Tight four-decimal enclosure of the growth rate $r_2^{-1}$:
$3.1149 < r_2^{-1} < 3.1150$. -/
theorem sb3Root₂_inv_bounds_tight : 3.1149 < sb3Root₂⁻¹ ∧ sb3Root₂⁻¹ < 3.1150 := by
  have hr := sb3Root₂_bounds
  have hpos : 0 < sb3Root₂ := sb3Root₂_pos
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hpos]
    linarith [hr.2]
  · rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith [hr.1]

/-- Two-decimal enclosure of the growth rate $r_2^{-1}$: $3.11 < r_2^{-1} < 3.12$. -/
theorem sb3Root₂_inv_bounds : 3.11 < sb3Root₂⁻¹ ∧ sb3Root₂⁻¹ < 3.12 := by
  have h := sb3Root₂_inv_bounds_tight
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The growth rate $r_2^{-1}$ of $SB_3^+$ strictly exceeds the golden ratio
$\frac{1 + \sqrt{5}}{2}$ (the growth rate of the classical positive braid monoid $B_3^+$). -/
theorem goldenRatio_lt_sb3Root₂_inv : (1 + Real.sqrt 5) / 2 < sb3Root₂⁻¹ := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5 : Real.sqrt 5 < 3 := by nlinarith
  linarith [sb3Root₂_inv_bounds_tight.1]

/-! ### Vieta identities, cubic factorization, and partial fractions -/

private lemma quad_eq_zero_of_three_roots {A B C x₁ x₂ x₃ : ℝ}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hz1 : A * x₁ ^ 2 + B * x₁ + C = 0)
    (hz2 : A * x₂ ^ 2 + B * x₂ + C = 0)
    (hz3 : A * x₃ ^ 2 + B * x₃ + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hlin12 : A * (x₁ + x₂) + B = 0 := by
    have hmul : (x₁ - x₂) * (A * (x₁ + x₂) + B) = 0 := by linear_combination hz1 - hz2
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h12)
  have hlin13 : A * (x₁ + x₃) + B = 0 := by
    have hmul : (x₁ - x₃) * (A * (x₁ + x₃) + B) = 0 := by linear_combination hz1 - hz3
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h13)
  have hA : A = 0 := by
    have hmul : A * (x₂ - x₃) = 0 := by linear_combination hlin12 - hlin13
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h23)
  have hB : B = 0 := by linear_combination hlin12 - (x₁ + x₂) * hA
  have hC : C = 0 := by linear_combination hz1 - x₁ ^ 2 * hA - x₁ * hB
  exact ⟨hA, hB, hC⟩

private lemma sb3Root_vieta :
    2 * (sb3Root₁ + sb3Root₂ + sb3Root₃) - 1 = 0 ∧
      -2 * (sb3Root₁ * sb3Root₂ + sb3Root₁ * sb3Root₃ + sb3Root₂ * sb3Root₃) - 3 = 0 ∧
      2 * (sb3Root₁ * sb3Root₂ * sb3Root₃) + 1 = 0 := by
  have h1 : sb3Cubic sb3Root₁ = 0 := sb3Cubic_sb3Root₁
  have h2 : sb3Cubic sb3Root₂ = 0 := sb3Cubic_sb3Root₂
  have h3 : sb3Cubic sb3Root₃ = 0 := sb3Cubic_sb3Root₃
  simp only [sb3Cubic_apply] at h1 h2 h3
  apply quad_eq_zero_of_three_roots sb3Root₁_ne_sb3Root₂ sb3Root₁_ne_sb3Root₃
    sb3Root₂_ne_sb3Root₃
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

/-- First Vieta identity: $r_1 + r_2 + r_3 = \frac{1}{2}$. -/
theorem sb3Root_sum : sb3Root₁ + sb3Root₂ + sb3Root₃ = 1 / 2 := by
  linarith [sb3Root_vieta.1]

/-- Second Vieta identity: $r_1 r_2 + r_1 r_3 + r_2 r_3 = -\frac{3}{2}$. -/
theorem sb3Root_pair_sum :
    sb3Root₁ * sb3Root₂ + sb3Root₁ * sb3Root₃ + sb3Root₂ * sb3Root₃ = -3 / 2 := by
  linarith [sb3Root_vieta.2.1]

/-- Third Vieta identity: $r_1 r_2 r_3 = -\frac{1}{2}$. -/
theorem sb3Root_mul : sb3Root₁ * sb3Root₂ * sb3Root₃ = -1 / 2 := by
  linarith [sb3Root_vieta.2.2]

/-- Root factorization of `sb3Cubic`:
$2t^3 - t^2 - 3t + 1 = 2(t - r_1)(t - r_2)(t - r_3)$. -/
theorem sb3Cubic_eq_prod (t : ℝ) :
    sb3Cubic t = 2 * (t - sb3Root₁) * (t - sb3Root₂) * (t - sb3Root₃) := by
  simp only [sb3Cubic_apply]
  linear_combination
    2 * t ^ 2 * sb3Root_sum - 2 * t * sb3Root_pair_sum + 2 * sb3Root_mul

/-- Factored form of the generating rational function with the correct sign:
$$\frac{1}{(1 - t)(1 - 3t - t^2 + 2t^3)} = -\frac{1}{2(1 - t)(r_1 - t)(r_2 - t)(r_3 - t)}.$$ -/
theorem sb3Rational_eq_neg_prod {t : ℝ}
    (ht1 : t ≠ 1) (hr1 : t ≠ sb3Root₁) (hr2 : t ≠ sb3Root₂) (hr3 : t ≠ sb3Root₃) :
    1 / ((1 - t) * (1 - 3 * t - t ^ 2 + 2 * t ^ 3)) =
      -1 / (2 * (1 - t) * (sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t)) := by
  have hfac :
      1 - 3 * t - t ^ 2 + 2 * t ^ 3 =
        -(2 * (sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t)) := by
    have hc := sb3Cubic_eq_prod t
    simp only [sb3Cubic_apply] at hc
    linear_combination hc
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  have h2 : sb3Root₁ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have h3 : sb3Root₂ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hr2)
  have h4 : sb3Root₃ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hr3)
  rw [hfac]
  field_simp

/-- Counterexample at $t = 0$ witnessing the omitted minus sign in the denominator factorization:
the left-hand side equals $1$, whereas the unsigned right-hand side evaluates to $-1$. -/
theorem erratum_sysx2_sign_counterexample :
    (1 : ℝ) / ((1 - 0) * (1 - 3 * 0 - 0 ^ 2 + 2 * 0 ^ 3)) ≠
      1 / (2 * (1 - 0) * (sb3Root₁ - 0) * (sb3Root₂ - 0) * (sb3Root₃ - 0)) := by
  have hprod : 2 * (1 - 0) * (sb3Root₁ - 0) * (sb3Root₂ - 0) * (sb3Root₃ - 0) = -1 := by
    linear_combination 2 * sb3Root_mul
  rw [hprod]
  norm_num

/-- Partial fraction coefficient $a_0 = -1$ at the pole $t = 1$. -/
def sb3Coeff₀ : ℝ :=
  -1

/-- Evaluation lemma for `sb3Coeff₀`. -/
@[simp, grind =]
theorem sb3Coeff₀_eq : sb3Coeff₀ = -1 :=
  rfl

/-- Partial fraction coefficient $a_1$ at the pole $t = r_1$. -/
noncomputable def sb3Coeff₁ : ℝ :=
  (1 / 2 : ℝ) * (2 * sb3Root₁ ^ 2 + sb3Root₁ - 2) /
    ((sb3Root₁ - sb3Root₂) * (sb3Root₁ - sb3Root₃))

/-- Unfolding lemma for `sb3Coeff₁`. -/
theorem sb3Coeff₁_def :
    sb3Coeff₁ =
      (1 / 2 : ℝ) * (2 * sb3Root₁ ^ 2 + sb3Root₁ - 2) /
        ((sb3Root₁ - sb3Root₂) * (sb3Root₁ - sb3Root₃)) :=
  rfl

/-- Partial fraction coefficient $a_2$ at the dominant pole $t = r_2$. -/
noncomputable def sb3Coeff₂ : ℝ :=
  (1 / 2 : ℝ) * (2 * sb3Root₂ ^ 2 + sb3Root₂ - 2) /
    ((sb3Root₂ - sb3Root₁) * (sb3Root₂ - sb3Root₃))

/-- Unfolding lemma for `sb3Coeff₂`. -/
theorem sb3Coeff₂_def :
    sb3Coeff₂ =
      (1 / 2 : ℝ) * (2 * sb3Root₂ ^ 2 + sb3Root₂ - 2) /
        ((sb3Root₂ - sb3Root₁) * (sb3Root₂ - sb3Root₃)) :=
  rfl

/-- Partial fraction coefficient $a_3$ at the pole $t = r_3$ (with the corrected positive sign). -/
noncomputable def sb3Coeff₃ : ℝ :=
  (1 / 2 : ℝ) * (2 * sb3Root₃ ^ 2 + sb3Root₃ - 2) /
    ((sb3Root₃ - sb3Root₁) * (sb3Root₃ - sb3Root₂))

/-- Unfolding lemma for `sb3Coeff₃`. -/
theorem sb3Coeff₃_def :
    sb3Coeff₃ =
      (1 / 2 : ℝ) * (2 * sb3Root₃ ^ 2 + sb3Root₃ - 2) /
        ((sb3Root₃ - sb3Root₁) * (sb3Root₃ - sb3Root₂)) :=
  rfl

/-- Partial fraction decomposition of the generating rational function:
$$\frac{1}{(1 - t)(1 - 3t - t^2 + 2t^3)} =
  \frac{a_0}{1 - t} + \frac{a_1}{r_1 - t} + \frac{a_2}{r_2 - t} + \frac{a_3}{r_3 - t}.$$ -/
theorem sb3Rational_eq_partialFractions {t : ℝ}
    (ht1 : t ≠ 1) (hr1 : t ≠ sb3Root₁) (hr2 : t ≠ sb3Root₂) (hr3 : t ≠ sb3Root₃) :
    1 / ((1 - t) * (1 - 3 * t - t ^ 2 + 2 * t ^ 3)) =
      sb3Coeff₀ / (1 - t) + sb3Coeff₁ / (sb3Root₁ - t) +
        sb3Coeff₂ / (sb3Root₂ - t) + sb3Coeff₃ / (sb3Root₃ - t) := by
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  have h2 : sb3Root₁ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have h3 : sb3Root₂ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hr2)
  have h4 : sb3Root₃ - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hr3)
  have h12 : sb3Root₁ - sb3Root₂ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₂
  have h13 : sb3Root₁ - sb3Root₃ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₃
  have h21 : sb3Root₂ - sb3Root₁ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₂.symm
  have h23 : sb3Root₂ - sb3Root₃ ≠ 0 := sub_ne_zero.mpr sb3Root₂_ne_sb3Root₃
  have h31 : sb3Root₃ - sb3Root₁ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₃.symm
  have h32 : sb3Root₃ - sb3Root₂ ≠ 0 := sub_ne_zero.mpr sb3Root₂_ne_sb3Root₃.symm
  have hcub : 1 - 3 * t - t ^ 2 + 2 * t ^ 3 =
      -(2 * (sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t)) := by
    have hc := sb3Cubic_eq_prod t
    simp only [sb3Cubic_apply] at hc
    linear_combination hc
  have hquad :
      1 + (1 - 3 * t - t ^ 2 + 2 * t ^ 3) = -(1 - t) * (2 * t ^ 2 + t - 2) := by ring
  have hstep :
      1 / ((1 - t) * (1 - 3 * t - t ^ 2 + 2 * t ^ 3)) - (-1) / (1 - t) =
        (1 / 2 : ℝ) * (2 * t ^ 2 + t - 2) /
          ((sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t)) := by
    rw [hcub]
    field_simp
    calc
      -1 - -(2 * (sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t)) =
          -(1 + -(2 * (sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t))) := by ring
      _ = -(1 + (1 - 3 * t - t ^ 2 + 2 * t ^ 3)) := by rw [hcub]
      _ = -(-(1 - t) * (2 * t ^ 2 + t - 2)) := by rw [hquad]
      _ = (1 - t) * (t * (t * 2 + 1) - 2) := by ring
  have hlagr :
      (1 / 2 : ℝ) * (2 * t ^ 2 + t - 2) /
          ((sb3Root₁ - t) * (sb3Root₂ - t) * (sb3Root₃ - t)) =
        sb3Coeff₁ / (sb3Root₁ - t) + sb3Coeff₂ / (sb3Root₂ - t) + sb3Coeff₃ / (sb3Root₃ - t) := by
    rw [sb3Coeff₁_def, sb3Coeff₂_def, sb3Coeff₃_def]
    field_simp
    ring
  rw [sb3Coeff₀_eq]
  linarith

private lemma sb3Coeff_eq_inv_deriv {x y z : ℝ}
    (hx : sb3Cubic x = 0)
    (hsum : x + y + z = 1 / 2)
    (hpair : x * y + x * z + y * z = -3 / 2)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    (1 / 2 : ℝ) * (2 * x ^ 2 + x - 2) / ((x - y) * (x - z)) =
      1 / ((x - 1) * (6 * x ^ 2 - 2 * x - 3)) := by
  have hnum : (x - 1) * (2 * x ^ 2 + x - 2) = 1 := by
    simp only [sb3Cubic_apply] at hx
    linear_combination hx
  have hden : 2 * (x - y) * (x - z) = 6 * x ^ 2 - 2 * x - 3 := by
    linear_combination 2 * hpair - 4 * x * hsum
  have hx1 : x - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnum
    exact zero_ne_one hnum
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hxz' : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hder : 6 * x ^ 2 - 2 * x - 3 ≠ 0 := by
    rw [← hden]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hxy') hxz'
  have hnum' : (x - 1) * (2 * x ^ 2 + x - 2) = 1 := hnum
  have hden' : 2 * (x - y) * (x - z) = 6 * x ^ 2 - 2 * x - 3 := hden
  rw [← hden']
  field_simp
  linear_combination hnum'

private lemma sb3Coeff₁_eq_inv_deriv :
    sb3Coeff₁ = 1 / ((sb3Root₁ - 1) * (6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3)) := by
  rw [sb3Coeff₁_def]
  exact sb3Coeff_eq_inv_deriv sb3Cubic_sb3Root₁ sb3Root_sum sb3Root_pair_sum
    sb3Root₁_ne_sb3Root₂ sb3Root₁_ne_sb3Root₃

private lemma sb3Coeff₂_eq_inv_deriv :
    sb3Coeff₂ = 1 / ((sb3Root₂ - 1) * (6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3)) := by
  rw [sb3Coeff₂_def]
  exact sb3Coeff_eq_inv_deriv sb3Cubic_sb3Root₂
    (by linarith [sb3Root_sum])
    (by linarith [sb3Root_pair_sum])
    sb3Root₁_ne_sb3Root₂.symm sb3Root₂_ne_sb3Root₃

private lemma sb3Coeff₃_eq_inv_deriv :
    sb3Coeff₃ = 1 / ((sb3Root₃ - 1) * (6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3)) := by
  rw [sb3Coeff₃_def]
  exact sb3Coeff_eq_inv_deriv sb3Cubic_sb3Root₃
    (by linarith [sb3Root_sum])
    (by linarith [sb3Root_pair_sum])
    sb3Root₁_ne_sb3Root₃.symm sb3Root₂_ne_sb3Root₃.symm

/-- Four-decimal rational enclosure of $a_1$: $-0.0624 < a_1 < -0.0623$. -/
theorem sb3Coeff₁_bounds : -0.0624 < sb3Coeff₁ ∧ sb3Coeff₁ < -0.0623 := by
  have hr := sb3Root₁_bounds
  have hd_lo : -16.042 < (sb3Root₁ - 1) * (6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3) := by
    have ha1 : -2.161702139 < sb3Root₁ - 1 := by linarith [hr.1]
    have ha2 : sb3Root₁ - 1 < -2.161702138 := by linarith [hr.2]
    have hb1 : 7.4207 < 6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3 := by nlinarith [hr.1, hr.2]
    have hb2 : 6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3 < 7.4208 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hd_hi : (sb3Root₁ - 1) * (6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3) < -16.040 := by
    have ha1 : -2.161702139 < sb3Root₁ - 1 := by linarith [hr.1]
    have ha2 : sb3Root₁ - 1 < -2.161702138 := by linarith [hr.2]
    have hb1 : 7.4207 < 6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3 := by nlinarith [hr.1, hr.2]
    have hb2 : 6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3 < 7.4208 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hd_neg : (sb3Root₁ - 1) * (6 * sb3Root₁ ^ 2 - 2 * sb3Root₁ - 3) < 0 := by linarith
  rw [sb3Coeff₁_eq_inv_deriv]
  constructor
  · rw [lt_div_iff_of_neg hd_neg]
    nlinarith
  · rw [div_lt_iff_of_neg hd_neg]
    nlinarith

/-- Four-decimal rational enclosure of $a_2$: $0.4870 < a_2 < 0.4872$. -/
theorem sb3Coeff₂_bounds : 0.4870 < sb3Coeff₂ ∧ sb3Coeff₂ < 0.4872 := by
  have hr := sb3Root₂_bounds
  have hd_lo : 2.0528 < (sb3Root₂ - 1) * (6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3) := by
    have ha1 : -0.678963184 < sb3Root₂ - 1 := by linarith [hr.1]
    have ha2 : sb3Root₂ - 1 < -0.678963183 := by linarith [hr.2]
    have hb1 : -3.0237 < 6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3 := by nlinarith [hr.1, hr.2]
    have hb2 : 6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3 < -3.0236 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hd_hi : (sb3Root₂ - 1) * (6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3) < 2.0531 := by
    have ha1 : -0.678963184 < sb3Root₂ - 1 := by linarith [hr.1]
    have ha2 : sb3Root₂ - 1 < -0.678963183 := by linarith [hr.2]
    have hb1 : -3.0237 < 6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3 := by nlinarith [hr.1, hr.2]
    have hb2 : 6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3 < -3.0236 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hd_pos : 0 < (sb3Root₂ - 1) * (6 * sb3Root₂ ^ 2 - 2 * sb3Root₂ - 3) := by linarith
  rw [sb3Coeff₂_eq_inv_deriv]
  constructor
  · rw [lt_div_iff₀ hd_pos]
    nlinarith
  · rw [div_lt_iff₀ hd_pos]
    nlinarith

/-- Four-decimal rational enclosure of $a_3$: $0.5752 < a_3 < 0.5753$. -/
theorem sb3Coeff₃_bounds : 0.5752 < sb3Coeff₃ ∧ sb3Coeff₃ < 0.5753 := by
  have hr := sb3Root₃_bounds
  have hd_lo : 1.7383 < (sb3Root₃ - 1) * (6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3) := by
    have ha1 : 0.340665321 < sb3Root₃ - 1 := by linarith [hr.1]
    have ha2 : sb3Root₃ - 1 < 0.340665322 := by linarith [hr.2]
    have hb1 : 5.1029 < 6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3 := by nlinarith [hr.1, hr.2]
    have hb2 : 6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3 < 5.1030 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hd_hi : (sb3Root₃ - 1) * (6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3) < 1.7385 := by
    have ha1 : 0.340665321 < sb3Root₃ - 1 := by linarith [hr.1]
    have ha2 : sb3Root₃ - 1 < 0.340665322 := by linarith [hr.2]
    have hb1 : 5.1029 < 6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3 := by nlinarith [hr.1, hr.2]
    have hb2 : 6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3 < 5.1030 := by nlinarith [hr.1, hr.2]
    nlinarith
  have hd_pos : 0 < (sb3Root₃ - 1) * (6 * sb3Root₃ ^ 2 - 2 * sb3Root₃ - 3) := by linarith
  rw [sb3Coeff₃_eq_inv_deriv]
  constructor
  · rw [lt_div_iff₀ hd_pos]
    nlinarith
  · rw [div_lt_iff₀ hd_pos]
    nlinarith

/-- The dominant partial fraction coefficient $a_2$ is strictly positive. -/
theorem sb3Coeff₂_pos : 0 < sb3Coeff₂ := by
  linarith [sb3Coeff₂_bounds.1]

/-- The partial fraction coefficient $a_3$ is strictly positive. -/
theorem sb3Coeff₃_pos : 0 < sb3Coeff₃ := by
  linarith [sb3Coeff₃_bounds.1]

/-- Counterexample witnessing the extra minus sign in the displayed formula for $a_3$: the negated
expression is strictly negative (disagreeing with the stated approximation $0.5752399310$), and
substituting it into the partial fraction sum at $t = 0$ fails to recover the value $1$ of the
generating function. -/
theorem erratum_a3_sign_counterexample :
    -(1 / 2 : ℝ) * (2 * sb3Root₃ ^ 2 + sb3Root₃ - 2) /
        ((sb3Root₃ - sb3Root₁) * (sb3Root₃ - sb3Root₂)) < 0 ∧
      sb3Coeff₀ / (1 - 0) + sb3Coeff₁ / (sb3Root₁ - 0) + sb3Coeff₂ / (sb3Root₂ - 0) +
        (-(1 / 2 : ℝ) * (2 * sb3Root₃ ^ 2 + sb3Root₃ - 2) /
          ((sb3Root₃ - sb3Root₁) * (sb3Root₃ - sb3Root₂))) / (sb3Root₃ - 0) ≠
      1 / ((1 - 0) * (1 - 3 * 0 - 0 ^ 2 + 2 * 0 ^ 3)) := by
  have hneg :
      -(1 / 2 : ℝ) * (2 * sb3Root₃ ^ 2 + sb3Root₃ - 2) /
          ((sb3Root₃ - sb3Root₁) * (sb3Root₃ - sb3Root₂)) = -sb3Coeff₃ := by
    rw [sb3Coeff₃_def]
    ring
  have hpf := sb3Rational_eq_partialFractions (t := 0) (by norm_num)
    sb3Root₁_ne_zero.symm sb3Root₂_ne_zero.symm sb3Root₃_ne_zero.symm
  have hr3_pos : 0 < sb3Root₃ := lt_trans (by norm_num) one_lt_sb3Root₃
  have hdiff : 0 < 2 * sb3Coeff₃ / sb3Root₃ := div_pos (by linarith [sb3Coeff₃_pos]) hr3_pos
  rw [hneg]
  refine ⟨by linarith [sb3Coeff₃_pos], ?_⟩
  intro heq
  have hzero : 2 * sb3Coeff₃ / sb3Root₃ = 0 := by
    have hcomb :
        sb3Coeff₀ / (1 - 0) + sb3Coeff₁ / (sb3Root₁ - 0) + sb3Coeff₂ / (sb3Root₂ - 0) +
            sb3Coeff₃ / (sb3Root₃ - 0) =
          sb3Coeff₀ / (1 - 0) + sb3Coeff₁ / (sb3Root₁ - 0) + sb3Coeff₂ / (sb3Root₂ - 0) +
            (-sb3Coeff₃) / (sb3Root₃ - 0) :=
      hpf.symm.trans heq.symm
    have hsub : sb3Coeff₃ / (sb3Root₃ - 0) - (-sb3Coeff₃) / (sb3Root₃ - 0) =
        2 * sb3Coeff₃ / sb3Root₃ := by ring
    linarith
  linarith

/-! ### Recurrences, Binet formula, analytic series, and exponential growth rate -/

/-- Zero-padded extension of a sequence `b : ℕ → ℕ` to `ℤ`, setting values at negative indices to
$0$. -/
def seqExt (b : ℕ → ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (b k.toNat : ℤ) else 0

/-- Unfolding lemma for `seqExt`. -/
theorem seqExt_def (b : ℕ → ℕ) (k : ℤ) :
    seqExt b k = if 0 ≤ k then (b k.toNat : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem seqExt_ofNat (b : ℕ → ℕ) (n : ℕ) : seqExt b (n : ℤ) = (b n : ℤ) := by
  simp [seqExt_def]

@[simp, grind =]
theorem seqExt_zero (b : ℕ → ℕ) : seqExt b 0 = (b 0 : ℤ) := by
  simp [seqExt_def]

@[simp, grind =]
theorem seqExt_of_neg (b : ℕ → ℕ) {k : ℤ} (hk : k < 0) : seqExt b k = 0 := by
  rw [seqExt_def, ite_eq_right (fun h ↦ False.elim (not_le.mpr hk h))]

private lemma coeff_X_pow_mul_mk {b : ℕ → ℕ} (m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ m * PowerSeries.mk (fun k ↦ (b k : ℤ))) =
      seqExt b ((n : ℤ) - m) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hmn : m ≤ n
  · have htoNat : ((n : ℤ) - m).toNat = n - m := by omega
    simp [seqExt_def, hmn, htoNat]
  · have hlt : (n : ℤ) - m < 0 := by omega
    simp [seqExt_of_neg b hlt, hmn]

private lemma coe_nat_polynomial (n : ℕ) :
    (((n : Polynomial ℤ)) : PowerSeries ℤ) = (n : PowerSeries ℤ) := by
  induction n with
  | zero => simp
  | succ m ih => simp [Nat.cast_succ, Polynomial.coe_add, Polynomial.coe_one, ih]

private lemma denomPoly_coe_powerSeries :
    (sb3DenomPoly : PowerSeries ℤ) =
      1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 +
        3 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 := by
  rw [sb3DenomPoly_expanded]
  have h2 := coe_nat_polynomial 2
  have h3 := coe_nat_polynomial 3
  have h4 := coe_nat_polynomial 4
  norm_num at h2 h3 h4
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_one, h2, h3, h4]

private lemma denomPoly_mul_coeff {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1) (n : ℕ) :
    seqExt b n - 4 * seqExt b ((n : ℤ) - 1) + 2 * seqExt b ((n : ℤ) - 2) +
        3 * seqExt b ((n : ℤ) - 3) - 2 * seqExt b ((n : ℤ) - 4) =
      if n = 0 then 1 else 0 := by
  let F : PowerSeries ℤ := PowerSeries.mk (fun k ↦ (b k : ℤ))
  have hmul :
      F - 4 * (PowerSeries.X ^ 1 * F) + 2 * (PowerSeries.X ^ 2 * F) +
        3 * (PowerSeries.X ^ 3 * F) - 2 * (PowerSeries.X ^ 4 * F) = 1 := by
    have h1 : (sb3DenomPoly : PowerSeries ℤ) * F = 1 := hb
    rw [denomPoly_coe_powerSeries] at h1
    linear_combination h1
  have hcoeff := congrArg (PowerSeries.coeff n) hmul
  simp only [map_sub, map_add, PowerSeries.coeff_one] at hcoeff
  have hc0 : PowerSeries.coeff n F = seqExt b n := by
    simp [F]
  have hc1 : PowerSeries.coeff n (4 * (PowerSeries.X ^ 1 * F)) =
      4 * seqExt b ((n : ℤ) - 1) := by
    rw [show (4 : PowerSeries ℤ) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul]
    exact congrArg (4 * ·) (coeff_X_pow_mul_mk (b := b) 1 n)
  have hc2 : PowerSeries.coeff n (2 * (PowerSeries.X ^ 2 * F)) =
      2 * seqExt b ((n : ℤ) - 2) := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    exact congrArg (2 * ·) (coeff_X_pow_mul_mk (b := b) 2 n)
  have hc3 : PowerSeries.coeff n (3 * (PowerSeries.X ^ 3 * F)) =
      3 * seqExt b ((n : ℤ) - 3) := by
    rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
    exact congrArg (3 * ·) (coeff_X_pow_mul_mk (b := b) 3 n)
  have hc4 : PowerSeries.coeff n (2 * (PowerSeries.X ^ 4 * F)) =
      2 * seqExt b ((n : ℤ) - 4) := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    exact congrArg (2 * ·) (coeff_X_pow_mul_mk (b := b) 4 n)
  linarith [hcoeff, hc0, hc1, hc2, hc3, hc4]

/-- Initial value $b_0 = 1$ for any sequence whose generating series has reciprocal
`sb3DenomPoly`. -/
theorem seq_zero_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1) :
    b 0 = 1 := by
  have h0 := denomPoly_mul_coeff hb 0
  simp only [Nat.cast_zero, zero_sub, ↓reduceIte, seqExt_zero] at h0
  rw [seqExt_of_neg b (by norm_num), seqExt_of_neg b (by norm_num),
    seqExt_of_neg b (by norm_num), seqExt_of_neg b (by norm_num)] at h0
  omega

/-- Homogeneous four-term recurrence for any sequence whose generating series has reciprocal
`sb3DenomPoly`:
$$b_k = 4 b_{k-1} - 2 b_{k-2} - 3 b_{k-3} + 2 b_{k-4} \qquad (k \ge 1).$$ -/
theorem seq_rec_four_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1)
    {k : ℤ} (hk : 1 ≤ k) :
    seqExt b k =
      4 * seqExt b (k - 1) - 2 * seqExt b (k - 2) - 3 * seqExt b (k - 3) +
        2 * seqExt b (k - 4) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  have hn : n ≠ 0 := by omega
  have h := denomPoly_mul_coeff hb n
  rw [ite_eq_right (fun h0 ↦ False.elim (hn h0))] at h
  linarith

/-- Inhomogeneous three-term recurrence for any sequence whose generating series has reciprocal
`sb3DenomPoly`:
$$b_k = 3 b_{k-1} + b_{k-2} - 2 b_{k-3} + 1 \qquad (k \ge 1).$$ -/
theorem seq_rec_three_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1)
    {k : ℤ} (hk : 1 ≤ k) :
    seqExt b k =
      3 * seqExt b (k - 1) + seqExt b (k - 2) - 2 * seqExt b (k - 3) + 1 := by
  have haux : ∀ n : ℕ,
      seqExt b n - 3 * seqExt b ((n : ℤ) - 1) - seqExt b ((n : ℤ) - 2) +
        2 * seqExt b ((n : ℤ) - 3) = 1 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, seqExt_zero]
      rw [seqExt_of_neg b (by norm_num), seqExt_of_neg b (by norm_num),
        seqExt_of_neg b (by norm_num), seq_zero_of_denomPoly hb]
      norm_num
    | succ m ih =>
      have h4 := seq_rec_four_of_denomPoly hb (k := (m + 1 : ℕ)) (by omega)
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      rw [hcast] at h4 ⊢
      have hsub1 : ((m : ℤ) + 1) - 1 = (m : ℤ) := by ring
      have hsub2 : ((m : ℤ) + 1) - 2 = (m : ℤ) - 1 := by ring
      have hsub3 : ((m : ℤ) + 1) - 3 = (m : ℤ) - 2 := by ring
      have hsub4 : ((m : ℤ) + 1) - 4 = (m : ℤ) - 3 := by ring
      rw [hsub1, hsub2, hsub3, hsub4] at h4
      rw [hsub1, hsub2, hsub3]
      linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  linarith [haux n]

/-- First five nontrivial values $b_1 = 4, b_2 = 14, b_3 = 45, b_4 = 142, b_5 = 444$ for any
sequence whose generating series has reciprocal `sb3DenomPoly`. -/
theorem seq_values_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1) :
    b 1 = 4 ∧ b 2 = 14 ∧ b 3 = 45 ∧ b 4 = 142 ∧ b 5 = 444 := by
  have hb0 : b 0 = 1 := seq_zero_of_denomPoly hb
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (b k : ℤ) = 3 * seqExt b (k - 1) + seqExt b (k - 2) - 2 * seqExt b (k - 3) + 1 := by
    intro k hk
    simpa [seqExt_ofNat] using seq_rec_three_of_denomPoly hb (k := (k : ℤ)) (by omega)
  have hb1 : b 1 = 4 := by
    have h := hstep 1 (by omega); norm_num [seqExt_def, hb0] at h; omega
  have hb2 : b 2 = 14 := by
    have h := hstep 2 (by omega); norm_num [seqExt_def, hb0, hb1] at h; omega
  have hb3 : b 3 = 45 := by
    have h := hstep 3 (by omega); norm_num [seqExt_def, hb0, hb1, hb2] at h; omega
  have hb4 : b 4 = 142 := by
    have h := hstep 4 (by omega); norm_num [seqExt_def, hb0, hb1, hb2, hb3] at h; omega
  have hb5 : b 5 = 444 := by
    have h := hstep 5 (by omega); norm_num [seqExt_def, hb0, hb1, hb2, hb3, hb4] at h; omega
  exact ⟨hb1, hb2, hb3, hb4, hb5⟩

private lemma linear_mul_invPow_powerSeries {r : ℝ} (hr : r ≠ 0) :
    (PowerSeries.C r - PowerSeries.X) *
        PowerSeries.mk (fun k : ℕ ↦ r ^ (-(k + 1 : ℤ))) = 1 := by
  ext n
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, sub_zero]
    simp [zpow_neg, mul_inv_cancel₀ hr]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ite_eq_right (fun h ↦ False.elim (Nat.succ_ne_zero m h))]
    have hexp : -(↑(m + 1) + 1 : ℤ) = -(↑m + 1 : ℤ) - 1 := by push_cast; ring
    rw [hexp, zpow_sub₀ hr, zpow_one]
    field_simp
    ring

private lemma realDenom_eq_prod_powerSeries :
    (1 - PowerSeries.X : PowerSeries ℝ) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) =
      -(PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) *
        (PowerSeries.C sb3Root₁ - PowerSeries.X) *
        (PowerSeries.C sb3Root₂ - PowerSeries.X) *
        (PowerSeries.C sb3Root₃ - PowerSeries.X)) := by
  have hsum : PowerSeries.C sb3Root₁ + PowerSeries.C sb3Root₂ + PowerSeries.C sb3Root₃ =
      PowerSeries.C (1 / 2 : ℝ) := by
    rw [← map_add, ← map_add, sb3Root_sum]
  have hpair :
      PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₂ +
        PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₃ +
        PowerSeries.C sb3Root₂ * PowerSeries.C sb3Root₃ =
      PowerSeries.C (-3 / 2 : ℝ) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, sb3Root_pair_sum]
  have hmul :
      PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₂ * PowerSeries.C sb3Root₃ =
      PowerSeries.C (-1 / 2 : ℝ) := by
    rw [← map_mul, ← map_mul, sb3Root_mul]
  have h2half : PowerSeries.C (2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
    rw [← map_mul]; norm_num
  have h2pair : PowerSeries.C (2 : ℝ) * PowerSeries.C (-3 / 2 : ℝ) = -3 := by
    rw [← map_mul]
    rw [show (2 : ℝ) * (-3 / 2) = -3 by norm_num]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, map_neg, map_natCast]
    norm_num
  have h2mul : PowerSeries.C (2 : ℝ) * PowerSeries.C (-1 / 2 : ℝ) = -1 := by
    rw [← map_mul]; norm_num
  have h2eq : PowerSeries.C (2 : ℝ) = 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, map_natCast]
    norm_num
  have hcub :
      (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : PowerSeries ℝ) =
        -(PowerSeries.C (2 : ℝ) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
          (PowerSeries.C sb3Root₂ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) := by
    calc
      (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : PowerSeries ℝ) =
          -(PowerSeries.C (2 : ℝ) * PowerSeries.C (-1 / 2 : ℝ)) +
          PowerSeries.C (2 : ℝ) * PowerSeries.C (-3 / 2 : ℝ) * PowerSeries.X -
          PowerSeries.C (2 : ℝ) * PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 +
          PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 3 := by
        rw [h2mul, h2pair, h2half, h2eq]
        ring
      _ = -(PowerSeries.C (2 : ℝ) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
          (PowerSeries.C sb3Root₂ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) := by
        rw [← hmul, ← hpair, ← hsum]
        ring
  rw [hcub]
  ring

private lemma partialFraction_num_powerSeries :
    -(PowerSeries.C (2 : ℝ) *
      (PowerSeries.C sb3Coeff₀ * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
          (PowerSeries.C sb3Root₂ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
        PowerSeries.C sb3Coeff₁ * (1 - PowerSeries.X) *
          (PowerSeries.C sb3Root₂ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
        PowerSeries.C sb3Coeff₂ * (1 - PowerSeries.X) *
          (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
        PowerSeries.C sb3Coeff₃ * (1 - PowerSeries.X) *
          (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₂ - PowerSeries.X))) =
      1 := by
  let D : ℝ := (sb3Root₁ - sb3Root₂) * (sb3Root₁ - sb3Root₃) * (sb3Root₂ - sb3Root₃)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr sb3Root₁_ne_sb3Root₂)
    (sub_ne_zero.mpr sb3Root₁_ne_sb3Root₃)) (sub_ne_zero.mpr sb3Root₂_ne_sb3Root₃)
  have hlagr_real : ∀ t : ℝ,
      2 * (D * sb3Coeff₁ * (sb3Root₂ - t) * (sb3Root₃ - t) +
          D * sb3Coeff₂ * (sb3Root₁ - t) * (sb3Root₃ - t) +
          D * sb3Coeff₃ * (sb3Root₁ - t) * (sb3Root₂ - t)) =
        D * (2 * t ^ 2 + t - 2) := by
    intro t
    dsimp [D]
    rw [sb3Coeff₁_def, sb3Coeff₂_def, sb3Coeff₃_def]
    have h12 : sb3Root₁ - sb3Root₂ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₂
    have h13 : sb3Root₁ - sb3Root₃ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₃
    have h21 : sb3Root₂ - sb3Root₁ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₂.symm
    have h23 : sb3Root₂ - sb3Root₃ ≠ 0 := sub_ne_zero.mpr sb3Root₂_ne_sb3Root₃
    have h31 : sb3Root₃ - sb3Root₁ ≠ 0 := sub_ne_zero.mpr sb3Root₁_ne_sb3Root₃.symm
    have h32 : sb3Root₃ - sb3Root₂ ≠ 0 := sub_ne_zero.mpr sb3Root₂_ne_sb3Root₃.symm
    field_simp
    ring
  have hc0 :
      2 * (D * sb3Coeff₁ * sb3Root₂ * sb3Root₃ + D * sb3Coeff₂ * sb3Root₁ * sb3Root₃ +
          D * sb3Coeff₃ * sb3Root₁ * sb3Root₂) = -2 * D := by
    have h0 := hlagr_real 0; linarith
  have hc1 :
      -2 * (D * sb3Coeff₁ * (sb3Root₂ + sb3Root₃) + D * sb3Coeff₂ * (sb3Root₁ + sb3Root₃) +
          D * sb3Coeff₃ * (sb3Root₁ + sb3Root₂)) = D := by
    have h1 := hlagr_real 1; have hm1 := hlagr_real (-1); linarith
  have hc2 : 2 * (D * sb3Coeff₁ + D * sb3Coeff₂ + D * sb3Coeff₃) = 2 * D := by
    have h1 := hlagr_real 1; have hm1 := hlagr_real (-1); linarith
  have hC0 : PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ *
      PowerSeries.C sb3Root₂ * PowerSeries.C sb3Root₃ +
      PowerSeries.C D * PowerSeries.C sb3Coeff₂ * PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₃ +
      PowerSeries.C D * PowerSeries.C sb3Coeff₃ * PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₂) =
      -2 * PowerSeries.C D := by
    simp only [← map_mul, ← map_add, hc0]
    rw [show (-2 * D : ℝ) = -(((2 : ℕ) : ℝ) * D) by norm_num, map_neg, map_mul, map_natCast]
    ring
  have hC1 : -(PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ *
      (PowerSeries.C sb3Root₂ + PowerSeries.C sb3Root₃) +
      PowerSeries.C D * PowerSeries.C sb3Coeff₂ *
        (PowerSeries.C sb3Root₁ + PowerSeries.C sb3Root₃) +
      PowerSeries.C D * PowerSeries.C sb3Coeff₃ *
        (PowerSeries.C sb3Root₁ + PowerSeries.C sb3Root₂))) = PowerSeries.C D := by
    simp only [← map_mul, ← map_add, ← map_neg]; congr 1; linarith [hc1]
  have hC2 : PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ +
      PowerSeries.C D * PowerSeries.C sb3Coeff₂ + PowerSeries.C D * PowerSeries.C sb3Coeff₃) =
      2 * PowerSeries.C D := by
    simp only [← map_mul, ← map_add, hc2]
    rw [show (2 * D : ℝ) = ((2 : ℕ) : ℝ) * D by norm_num, map_mul, map_natCast]; ring
  have hlagr :
      PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ *
          (PowerSeries.C sb3Root₂ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
        PowerSeries.C D * PowerSeries.C sb3Coeff₂ *
          (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
        PowerSeries.C D * PowerSeries.C sb3Coeff₃ *
          (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₂ - PowerSeries.X)) =
        PowerSeries.C D * (2 * PowerSeries.X ^ 2 + PowerSeries.X - 2) := by
    calc _ =
          PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ *
              PowerSeries.C sb3Root₂ * PowerSeries.C sb3Root₃ +
            PowerSeries.C D * PowerSeries.C sb3Coeff₂ *
              PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₃ +
            PowerSeries.C D * PowerSeries.C sb3Coeff₃ *
              PowerSeries.C sb3Root₁ * PowerSeries.C sb3Root₂) +
          -(PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ *
              (PowerSeries.C sb3Root₂ + PowerSeries.C sb3Root₃) +
            PowerSeries.C D * PowerSeries.C sb3Coeff₂ *
              (PowerSeries.C sb3Root₁ + PowerSeries.C sb3Root₃) +
            PowerSeries.C D * PowerSeries.C sb3Coeff₃ *
              (PowerSeries.C sb3Root₁ + PowerSeries.C sb3Root₂))) * PowerSeries.X +
          PowerSeries.C (2 : ℝ) * (PowerSeries.C D * PowerSeries.C sb3Coeff₁ +
            PowerSeries.C D * PowerSeries.C sb3Coeff₂ +
            PowerSeries.C D * PowerSeries.C sb3Coeff₃) * PowerSeries.X ^ 2 := by ring
      _ = (-2 * PowerSeries.C D) + PowerSeries.C D * PowerSeries.X +
            (2 * PowerSeries.C D) * PowerSeries.X ^ 2 := by rw [hC0, hC1, hC2]
      _ = PowerSeries.C D * (2 * PowerSeries.X ^ 2 + PowerSeries.X - 2) := by ring
  have hcub :
      -(PowerSeries.C (2 : ℝ) * PowerSeries.C sb3Coeff₀ *
          (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₂ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) =
        -(1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) := by
    have hfac := realDenom_eq_prod_powerSeries
    have h1X : PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) * (1 - PowerSeries.X) = 1 := by
      simpa [mul_comm] using linear_mul_invPow_powerSeries (r := 1) one_ne_zero
    have h0 := congrArg (PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) * ·) hfac
    have hcub' :
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : PowerSeries ℝ) =
          -(PowerSeries.C (2 : ℝ) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
            (PowerSeries.C sb3Root₂ - PowerSeries.X) *
            (PowerSeries.C sb3Root₃ - PowerSeries.X)) := by
      have hL : (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 :
          PowerSeries ℝ) = (PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) * (1 - PowerSeries.X)) *
            (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) := by
        rw [h1X, one_mul]
      have hR : -(PowerSeries.C (2 : ℝ) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
          (PowerSeries.C sb3Root₂ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) =
          (PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) * (1 - PowerSeries.X)) *
            -(PowerSeries.C (2 : ℝ) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
              (PowerSeries.C sb3Root₂ - PowerSeries.X) *
              (PowerSeries.C sb3Root₃ - PowerSeries.X)) := by rw [h1X, one_mul]
      rw [hL, hR]
      calc _ = PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) * ((1 - PowerSeries.X) *
              (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)) := by ring
        _ = PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ)) * -(PowerSeries.C (2 : ℝ) *
              (1 - PowerSeries.X) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
              (PowerSeries.C sb3Root₂ - PowerSeries.X) *
              (PowerSeries.C sb3Root₃ - PowerSeries.X)) := h0
        _ = _ := by ring
    rw [sb3Coeff₀_eq, map_neg, map_one, hcub']
    ring
  have hscaled :
      PowerSeries.C D * (-(PowerSeries.C (2 : ℝ) *
          (PowerSeries.C sb3Coeff₀ * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
              (PowerSeries.C sb3Root₂ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
            PowerSeries.C sb3Coeff₁ * (1 - PowerSeries.X) *
              (PowerSeries.C sb3Root₂ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
            PowerSeries.C sb3Coeff₂ * (1 - PowerSeries.X) *
              (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₃ - PowerSeries.X) +
            PowerSeries.C sb3Coeff₃ * (1 - PowerSeries.X) *
              (PowerSeries.C sb3Root₁ - PowerSeries.X) *
              (PowerSeries.C sb3Root₂ - PowerSeries.X)))) = PowerSeries.C D := by
    linear_combination PowerSeries.C D * hcub - (1 - PowerSeries.X) * hlagr
  have hinv := congrArg (PowerSeries.C D⁻¹ * ·) hscaled
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD, map_one, one_mul] at hinv
  exact hinv

/-- Binet-type closed formula for any sequence whose generating series has reciprocal
`sb3DenomPoly`:
$$b_k = a_0 + a_1 r_1^{-(k+1)} + a_2 r_2^{-(k+1)} + a_3 r_3^{-(k+1)}.$$ -/
theorem seq_binet_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1) (k : ℕ) :
    (b k : ℝ) =
      sb3Coeff₀ + sb3Coeff₁ * sb3Root₁ ^ (-(k + 1 : ℤ)) +
        sb3Coeff₂ * sb3Root₂ ^ (-(k + 1 : ℤ)) + sb3Coeff₃ * sb3Root₃ ^ (-(k + 1 : ℤ)) := by
  let D : PowerSeries ℝ :=
    (1 - PowerSeries.X) * (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)
  let B : PowerSeries ℝ := PowerSeries.mk (fun n ↦ (b n : ℝ))
  let G₀ : PowerSeries ℝ := PowerSeries.mk (fun _ : ℕ ↦ (1 : ℝ))
  let G₁ : PowerSeries ℝ := PowerSeries.mk (fun n : ℕ ↦ sb3Root₁ ^ (-(n + 1 : ℤ)))
  let G₂ : PowerSeries ℝ := PowerSeries.mk (fun n : ℕ ↦ sb3Root₂ ^ (-(n + 1 : ℤ)))
  let G₃ : PowerSeries ℝ := PowerSeries.mk (fun n : ℕ ↦ sb3Root₃ ^ (-(n + 1 : ℤ)))
  let U : PowerSeries ℝ :=
    PowerSeries.C sb3Coeff₀ * G₀ + PowerSeries.C sb3Coeff₁ * G₁ +
      PowerSeries.C sb3Coeff₂ * G₂ + PowerSeries.C sb3Coeff₃ * G₃
  have hDB : D * B = 1 := by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℝ)) hb
    rw [map_mul, map_one] at hmap
    have hDmap : PowerSeries.map (Int.castRingHom ℝ) (sb3DenomPoly : PowerSeries ℤ) = D := by
      have hc2 := coe_nat_polynomial 2
      have hc3 := coe_nat_polynomial 3
      norm_num at hc2 hc3
      rw [sb3DenomPoly_def]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_one, hc2, hc3, map_mul, map_sub, map_add,
        map_pow, PowerSeries.map_X, map_one, map_ofNat]
      rfl
    have hBmap :
        PowerSeries.map (Int.castRingHom ℝ) (PowerSeries.mk (fun n ↦ (b n : ℤ))) = B := by
      ext n
      simp [B]
    rwa [hDmap, hBmap] at hmap
  have hG0 : (1 - PowerSeries.X) * G₀ = 1 := by
    simpa [G₀] using linear_mul_invPow_powerSeries (r := 1) one_ne_zero
  have hG1 : (PowerSeries.C sb3Root₁ - PowerSeries.X) * G₁ = 1 :=
    linear_mul_invPow_powerSeries sb3Root₁_ne_zero
  have hG2 : (PowerSeries.C sb3Root₂ - PowerSeries.X) * G₂ = 1 :=
    linear_mul_invPow_powerSeries sb3Root₂_ne_zero
  have hG3 : (PowerSeries.C sb3Root₃ - PowerSeries.X) * G₃ = 1 :=
    linear_mul_invPow_powerSeries sb3Root₃_ne_zero
  have hDU : D * U = 1 := by
    dsimp only [D, U]
    rw [realDenom_eq_prod_powerSeries]
    linear_combination
      -(PowerSeries.C (2 : ℝ) * PowerSeries.C sb3Coeff₀ *
          (PowerSeries.C sb3Root₁ - PowerSeries.X) * (PowerSeries.C sb3Root₂ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) * hG0 -
      (PowerSeries.C (2 : ℝ) * PowerSeries.C sb3Coeff₁ *
          (1 - PowerSeries.X) * (PowerSeries.C sb3Root₂ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) * hG1 -
      (PowerSeries.C (2 : ℝ) * PowerSeries.C sb3Coeff₂ *
          (1 - PowerSeries.X) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
          (PowerSeries.C sb3Root₃ - PowerSeries.X)) * hG2 -
      (PowerSeries.C (2 : ℝ) * PowerSeries.C sb3Coeff₃ *
          (1 - PowerSeries.X) * (PowerSeries.C sb3Root₁ - PowerSeries.X) *
          (PowerSeries.C sb3Root₂ - PowerSeries.X)) * hG3 +
      partialFraction_num_powerSeries
  have hBU : B = U := by
    calc
      B = 1 * B := (one_mul B).symm
      _ = (U * D) * B := by rw [mul_comm U D, hDU]
      _ = U * (D * B) := mul_assoc U D B
      _ = U := by rw [hDB, mul_one]
  have hk := congrArg (PowerSeries.coeff k) hBU
  simp only [B, U, G₀, G₁, G₂, G₃, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    mul_one] at hk
  exact hk

private lemma hasSum_pole_term {a r t : ℝ} (hr : r ≠ 0) (ht : |t| < |r|) :
    HasSum (fun k : ℕ ↦ a * r ^ (-(k + 1 : ℤ)) * t ^ k) (a / (r - t)) := by
  have habs : |t / r| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hr)]
    exact ht
  have hgeom := (hasSum_geometric_of_abs_lt_one habs).mul_left (a / r)
  have hval : (a / r) * (1 - t / r)⁻¹ = a / (r - t) := by
    have hrt : r - t ≠ 0 := by
      intro h0
      have heq : t = r := by linarith
      rw [heq] at ht
      exact lt_irrefl _ ht
    field_simp
  rw [hval] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  rw [div_pow, zpow_neg, zpow_add₀ hr, zpow_natCast, zpow_one, mul_inv]
  field_simp

/-- Analytic power-series convergence inside the disk of convergence $|t| < r_2$:
$$\sum_{k=0}^{\infty} b_k t^k = \frac{1}{(1 - t)(1 - 3t - t^2 + 2t^3)}.$$ -/
theorem hasSum_seq_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1)
    {t : ℝ} (ht : |t| < sb3Root₂) :
    HasSum (fun k : ℕ ↦ (b k : ℝ) * t ^ k)
      (1 / ((1 - t) * (1 - 3 * t - t ^ 2 + 2 * t ^ 3))) := by
  have ht1 : |t| < |1| := by
    rw [abs_one]
    exact lt_trans ht sb3Root₂_lt_one
  have htr1 : |t| < |sb3Root₁| :=
    lt_trans ht (lt_trans sb3Root₂_lt_one one_lt_abs_sb3Root₁)
  have htr2 : |t| < |sb3Root₂| := by
    rwa [abs_of_pos sb3Root₂_pos]
  have htr3 : |t| < |sb3Root₃| :=
    lt_trans ht (lt_trans sb3Root₂_lt_one one_lt_abs_sb3Root₃)
  have hs0 : HasSum (fun k : ℕ ↦ sb3Coeff₀ * t ^ k) (sb3Coeff₀ / (1 - t)) := by
    simpa [one_zpow] using hasSum_pole_term (a := sb3Coeff₀) (r := 1) one_ne_zero ht1
  have hs1 := hasSum_pole_term (a := sb3Coeff₁) sb3Root₁_ne_zero htr1
  have hs2 := hasSum_pole_term (a := sb3Coeff₂) sb3Root₂_ne_zero htr2
  have hs3 := hasSum_pole_term (a := sb3Coeff₃) sb3Root₃_ne_zero htr3
  have hsum := ((hs0.add hs1).add hs2).add hs3
  have hne1 : t ≠ 1 := by
    intro heq; rw [heq, abs_one] at ht1; exact lt_irrefl _ ht1
  have hner1 : t ≠ sb3Root₁ := by
    intro heq; rw [heq] at htr1; exact lt_irrefl _ htr1
  have hner2 : t ≠ sb3Root₂ := by
    intro heq; rw [heq] at htr2; exact lt_irrefl _ htr2
  have hner3 : t ≠ sb3Root₃ := by
    intro heq; rw [heq] at htr3; exact lt_irrefl _ htr3
  rw [← sb3Rational_eq_partialFractions hne1 hner1 hner2 hner3] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [seq_binet_of_denomPoly hb k]
  ring

/-- Sharp leading asymptotic for any sequence whose generating series has reciprocal
`sb3DenomPoly`: $b_k r_2^{k+1} \to a_2$ as $k \to \infty$. -/
theorem tendsto_seq_mul_root₂_pow_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1) :
    Filter.Tendsto (fun k : ℕ ↦ (b k : ℝ) * sb3Root₂ ^ (k + 1))
      Filter.atTop (nhds sb3Coeff₂) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ sb3Coeff₀ * sb3Root₂ ^ (k + 1)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ sb3Root₂ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt sb3Root₂_pos) sb3Root₂_lt_one
    have hshift := hpow.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [mul_zero] using hshift.const_mul sb3Coeff₀
  have h1 : Filter.Tendsto (fun k : ℕ ↦ sb3Coeff₁ * (sb3Root₂ / sb3Root₁) ^ (k + 1))
      Filter.atTop (nhds 0) := by
    have habs : |sb3Root₂ / sb3Root₁| < 1 := by
      rw [abs_div, abs_of_pos sb3Root₂_pos, div_lt_one (abs_pos.mpr sb3Root₁_ne_zero)]
      exact lt_trans sb3Root₂_lt_one one_lt_abs_sb3Root₁
    have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [mul_zero] using hpow.const_mul sb3Coeff₁
  have h3 : Filter.Tendsto (fun k : ℕ ↦ sb3Coeff₃ * (sb3Root₂ / sb3Root₃) ^ (k + 1))
      Filter.atTop (nhds 0) := by
    have habs : |sb3Root₂ / sb3Root₃| < 1 := by
      rw [abs_div, abs_of_pos sb3Root₂_pos, div_lt_one (abs_pos.mpr sb3Root₃_ne_zero)]
      exact lt_trans sb3Root₂_lt_one one_lt_abs_sb3Root₃
    have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [mul_zero] using hpow.const_mul sb3Coeff₃
  have hsum := ((h0.add h1).add (tendsto_const_nhds (x := sb3Coeff₂))).add h3
  simp only [zero_add, add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [seq_binet_of_denomPoly hb k]
  have hp1 : sb3Root₁ ^ (-(k + 1 : ℤ)) * sb3Root₂ ^ (k + 1) =
      (sb3Root₂ / sb3Root₁) ^ (k + 1) := by
    rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      div_pow, div_eq_mul_inv]
    ring
  have hp2 : sb3Root₂ ^ (-(k + 1 : ℤ)) * sb3Root₂ ^ (k + 1) = 1 := by
    rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ sb3Root₂_ne_zero)]
  have hp3 : sb3Root₃ ^ (-(k + 1 : ℤ)) * sb3Root₂ ^ (k + 1) =
      (sb3Root₂ / sb3Root₃) ^ (k + 1) := by
    rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      div_pow, div_eq_mul_inv]
    ring
  calc
    sb3Coeff₀ * sb3Root₂ ^ (k + 1) + sb3Coeff₁ * (sb3Root₂ / sb3Root₁) ^ (k + 1) + sb3Coeff₂ +
        sb3Coeff₃ * (sb3Root₂ / sb3Root₃) ^ (k + 1) =
      sb3Coeff₀ * sb3Root₂ ^ (k + 1) +
        sb3Coeff₁ * (sb3Root₁ ^ (-(k + 1 : ℤ)) * sb3Root₂ ^ (k + 1)) +
        sb3Coeff₂ * (sb3Root₂ ^ (-(k + 1 : ℤ)) * sb3Root₂ ^ (k + 1)) +
        sb3Coeff₃ * (sb3Root₃ ^ (-(k + 1 : ℤ)) * sb3Root₂ ^ (k + 1)) := by
      rw [hp1, hp2, hp3, mul_one]
    _ = (sb3Coeff₀ + sb3Coeff₁ * sb3Root₁ ^ (-(k + 1 : ℤ)) +
          sb3Coeff₂ * sb3Root₂ ^ (-(k + 1 : ℤ)) + sb3Coeff₃ * sb3Root₃ ^ (-(k + 1 : ℤ))) *
          sb3Root₂ ^ (k + 1) := by ring

/-- Exponential growth rate for any sequence whose generating series has reciprocal
`sb3DenomPoly`: $b_k^{1/k} \to r_2^{-1}$ as $k \to \infty$. -/
theorem tendsto_growthRate_of_denomPoly {b : ℕ → ℕ}
    (hb : (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (b k : ℤ)) = 1) :
    Filter.Tendsto (fun k : ℕ ↦ (b k : ℝ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds sb3Root₂⁻¹) := by
  have hlead := tendsto_seq_mul_root₂_pow_of_denomPoly hb
  have hc : Filter.Tendsto (fun k : ℕ ↦ (b k : ℝ) * sb3Root₂ ^ (k + 1) / sb3Root₂)
      Filter.atTop (nhds (sb3Coeff₂ / sb3Root₂)) :=
    hlead.div_const sb3Root₂
  have hinv_nat : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLpos : 0 < sb3Coeff₂ / sb3Root₂ := div_pos sb3Coeff₂_pos sb3Root₂_pos
  have hrpow :
      Filter.Tendsto (fun k : ℕ ↦ ((b k : ℝ) * sb3Root₂ ^ (k + 1) / sb3Root₂) ^ ((k : ℝ)⁻¹))
        Filter.atTop (nhds ((sb3Coeff₂ / sb3Root₂) ^ (0 : ℝ))) :=
    hc.rpow hinv_nat (Or.inl (ne_of_gt hLpos))
  rw [Real.rpow_zero] at hrpow
  have hprod :
      Filter.Tendsto
        (fun k : ℕ ↦ ((b k : ℝ) * sb3Root₂ ^ (k + 1) / sb3Root₂) ^ ((k : ℝ)⁻¹) * sb3Root₂⁻¹)
        Filter.atTop (nhds sb3Root₂⁻¹) := by
    simpa [one_mul] using hrpow.mul_const sb3Root₂⁻¹
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr2 : sb3Root₂ ≠ 0 := sb3Root₂_ne_zero
  have hr2_pos : 0 < sb3Root₂ := sb3Root₂_pos
  have hbase_nn : 0 ≤ (b k : ℝ) * sb3Root₂ ^ (k + 1) / sb3Root₂ := by positivity
  have hpow_nn : 0 ≤ (sb3Root₂⁻¹) ^ k := by positivity
  have hbk : (b k : ℝ) = ((b k : ℝ) * sb3Root₂ ^ (k + 1) / sb3Root₂) * (sb3Root₂⁻¹) ^ k := by
    rw [pow_succ, inv_pow]
    field_simp
  conv_rhs => rw [hbk]
  rw [Real.mul_rpow hbase_nn hpow_nn, ← Real.rpow_natCast (sb3Root₂⁻¹) k,
    ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hr2_pos)), mul_inv_cancel₀ hk0, Real.rpow_one]

end

end Papers.arxiv_2311_00881
