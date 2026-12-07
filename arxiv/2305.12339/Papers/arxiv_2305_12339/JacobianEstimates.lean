module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Shaozhen Xu, "On
   the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and
   some related lower Jacobian estimates", arXiv:2305.12339, https://arxiv.org/abs/2305.12339v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalMetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2305_12339.ElementaryInequalities

/-!
# Lower Jacobian Estimates via Interpolation and Deformed Chordal Distances

This module formalizes Section 6 of Chen, Huang, and Xu (`arXiv:2305.12339`):
1. The chordal distance $\chi(\xi_1, \xi_2)$, the Klein–Gordon Jacobian determinant
   $J(\xi_1, \xi_2)$, and the one-parameter family of deformed chordal distances
   $\sigma_\alpha(\xi_1, \xi_2)$ for $\alpha \in [1, 2]$ on both $\mathbb{R}$ and the extended
   real line $\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$ (`EReal`), together with their upper
   bounds, embedding into `OnePoint ℂ` (`Complex.onePointChordalDist`), and limit consistency at
   $\pm\infty$.
2. The non-trigonometric interpolation and Jacobian-reformulation proof of the Ozawa–Rogers
   lower Jacobian estimate:
   $$\sigma_\alpha(\xi_1, \xi_2) \leq 2^{\alpha - 1} J(\xi_1, \xi_2), \qquad
   \alpha \in [1, 2],\; \xi_1, \xi_2 \in \mathbb{R}^*.$$

Remarks 6.2–6.5 of Section 6 are formalized in `Papers.arxiv_2305_12339.JacobianRemarks`.

## Main declarations

* `chordalDistReal`, `chordalDistEReal`: chordal distance $\chi(\xi_1, \xi_2)$.
* `erealToOnePoint`, `chordalDistEReal_eq_chordalDist`: embedding of `EReal` into `OnePoint ℂ`
  identifying $\chi$ on $\mathbb{R}^*$ with `Complex.onePointChordalDist`.
* `kgJacobianReal`, `kgJacobianEReal`: Klein–Gordon Jacobian determinant $J(\xi_1, \xi_2)$.
* `deformedChordalDistReal`, `deformedChordalDistEReal`: deformed chordal distance $\sigma_\alpha$.
* `deformedChordalDistReal_le_rpow_chordalDistReal`,
  `deformedChordalDistEReal_le_rpow_chordalDistEReal`: upper bound $\sigma_\alpha \leq \chi^\alpha$
  for $\alpha \leq 2$.
* `ozawa_rogers_lower_jacobian_real`, `ozawa_rogers_lower_jacobian_ereal`: Lemma `lem:elem` /
  .

## Source correspondence (`main.tex`, Section 6 )

* Chordal distance $\chi$, Jacobian $J$, upper bounds $\chi \leq 1$, $J \leq 2$, and Definition 6.1
  ($\sigma_\alpha$): `chordalDistReal`, `kgJacobianReal`, `chordalDistReal_le_one`,
  `kgJacobianReal_le_two`, `chordalDistEReal`, `erealToOnePoint`, `chordalDist_ofReal_eq`,
  `chordalDistEReal_eq_chordalDist`, `kgJacobianEReal`, `chordalDistEReal_le_one`,
  `kgJacobianEReal_le_two`, `deformedChordalDistReal`, `deformedChordalDistEReal`,
  `deformedChordalDistReal_le_rpow_chordalDistReal`, `deformedChordalDistReal_two`,
  `deformedChordalDistEReal_two`, `deformedChordalDistEReal_le_rpow_chordalDistEReal`,
  `deformedChordalDistEReal_le_one`, `tendsto_chordalDistReal_atTop`,
  `tendsto_chordalDistReal_atBot`, `tendsto_kgJacobianReal_atTop`, `tendsto_kgJacobianReal_atBot`,
  `tendsto_deformedChordalDistReal_atTop`, `tendsto_deformedChordalDistReal_atBot`.
* Lemma `lem:elem` and Equation : `deformedChordalDistReal_interpolation`,
  `kgJacobianReal_eq_div`, `deformedChordalDistReal_two_le_of_same_sign`,
  `deformedChordalDistReal_two_le_of_opp_sign`, `alpha_one_reduction`,
  `ozawa_rogers_lower_jacobian_real`,
  `ozawa_rogers_lower_jacobian_ereal`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set
open scoped OnePoint

namespace Papers.arxiv_2305_12339

/-- Embedding of $\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$ (`EReal`) into the Riemann sphere
$\widehat{\mathbb{C}} =
  \mathrm{OnePoint}\,\mathbb{C}$, identifying both $\pm\infty$ with $\infty$. -/
def erealToOnePoint : EReal → OnePoint ℂ
  | ⊥ => ∞
  | (x : ℝ) => ((x : ℂ) : OnePoint ℂ)
  | ⊤ => ∞

@[simp] theorem erealToOnePoint_bot : erealToOnePoint ⊥ = ∞ := rfl
@[simp] theorem erealToOnePoint_coe (x : ℝ) :
    erealToOnePoint (x : EReal) = ((x : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem erealToOnePoint_top : erealToOnePoint ⊤ = ∞ := rfl

section RealDefinitions

/-- The chordal distance
$\chi(\xi_1, \xi_2) = |\xi_1 - \xi_2| / (\sqrt{1+\xi_1^2}\sqrt{1+\xi_2^2})$
for real frequencies $\xi_1, \xi_2 \in \mathbb{R}$, realized via `Complex.onePointChordalDist`. -/
abbrev chordalDistReal (ξ₁ ξ₂ : ℝ) : ℝ :=
  Complex.onePointChordalDist ((ξ₁ : ℂ) : OnePoint ℂ) ((ξ₂ : ℂ) : OnePoint ℂ)

/-- Definitional unfolding of `chordalDistReal`. -/
theorem chordalDistReal_def (ξ₁ ξ₂ : ℝ) : chordalDistReal ξ₁ ξ₂ =
    |ξ₁ - ξ₂| / (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by
  dsimp only [chordalDistReal]
  rw [Complex.chordalDist_coe_coe, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The Klein–Gordon Jacobian determinant
$J(\xi_1, \xi_2) = |g(\xi_1) - g(\xi_2)| = |\xi_1/\sqrt{1+\xi_1^2} - \xi_2/\sqrt{1+\xi_2^2}|$. -/
def kgJacobianReal (ξ₁ ξ₂ : ℝ) : ℝ :=
  |unitSlope ξ₁ - unitSlope ξ₂|

/-- Definitional unfolding of `kgJacobianReal`. -/
theorem kgJacobianReal_def (ξ₁ ξ₂ : ℝ) :
    kgJacobianReal ξ₁ ξ₂ = |unitSlope ξ₁ - unitSlope ξ₂| := rfl

/-- The deformed chordal distance of order $\alpha$:
$$\sigma_\alpha(\xi_1, \xi_2) = \frac{|\xi_1 - \xi_2|^\alpha}
{(1+\xi_1^2)^{\frac{1}{2}+\frac{\alpha}{4}}(1+\xi_2^2)^{\frac{1}{2}+\frac{\alpha}{4}}}.$$ -/
def deformedChordalDistReal (α ξ₁ ξ₂ : ℝ) : ℝ :=
  |ξ₁ - ξ₂| ^ α /
    ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4))

/-- Definitional unfolding of `deformedChordalDistReal`. -/
theorem deformedChordalDistReal_def (α ξ₁ ξ₂ : ℝ) : deformedChordalDistReal α ξ₁ ξ₂ =
    |ξ₁ - ξ₂| ^ α /
      ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4)) := rfl

theorem chordalDistReal_self (ξ : ℝ) : chordalDistReal ξ ξ = 0 :=
  Complex.onePointChordalDist_self _

theorem chordalDistReal_comm (ξ₁ ξ₂ : ℝ) : chordalDistReal ξ₁ ξ₂ = chordalDistReal ξ₂ ξ₁ :=
  Complex.onePointChordalDist_comm _ _

theorem chordalDistReal_nonneg (ξ₁ ξ₂ : ℝ) : 0 ≤ chordalDistReal ξ₁ ξ₂ :=
  Complex.onePointChordalDist_nonneg _ _

/-- Upper bound $\chi(\xi_1, \xi_2) \leq 1$ on $\mathbb{R}$. -/
theorem chordalDistReal_le_one (ξ₁ ξ₂ : ℝ) : chordalDistReal ξ₁ ξ₂ ≤ 1 :=
  Complex.onePointChordalDist_le_one _ _

@[simp]
theorem kgJacobianReal_self (ξ : ℝ) : kgJacobianReal ξ ξ = 0 := by
  simp [kgJacobianReal]

theorem kgJacobianReal_comm (ξ₁ ξ₂ : ℝ) : kgJacobianReal ξ₁ ξ₂ = kgJacobianReal ξ₂ ξ₁ := by
  simp only [kgJacobianReal, abs_sub_comm]

theorem kgJacobianReal_nonneg (ξ₁ ξ₂ : ℝ) : 0 ≤ kgJacobianReal ξ₁ ξ₂ :=
  abs_nonneg _

theorem kgJacobianReal_pos_iff {ξ₁ ξ₂ : ℝ} : 0 < kgJacobianReal ξ₁ ξ₂ ↔ ξ₁ ≠ ξ₂ := by
  simp only [kgJacobianReal, abs_pos, sub_ne_zero, strictMono_unitSlope.injective.ne_iff]

/-- Upper bound $J(\xi_1, \xi_2) \leq 2$ on $\mathbb{R}$. -/
theorem kgJacobianReal_le_two (ξ₁ ξ₂ : ℝ) : kgJacobianReal ξ₁ ξ₂ ≤ 2 := by
  unfold kgJacobianReal
  calc |unitSlope ξ₁ - unitSlope ξ₂|
      ≤ |unitSlope ξ₁| + |unitSlope ξ₂| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_unitSlope_lt_one ξ₁).le (abs_unitSlope_lt_one ξ₂).le
    _ = 2 := by norm_num

@[simp]
theorem deformedChordalDistReal_self {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    deformedChordalDistReal α ξ ξ = 0 := by
  simp [deformedChordalDistReal, Real.zero_rpow hα.ne']

theorem deformedChordalDistReal_comm (α ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal α ξ₁ ξ₂ = deformedChordalDistReal α ξ₂ ξ₁ := by
  simp only [deformedChordalDistReal, abs_sub_comm, mul_comm]

theorem deformedChordalDistReal_nonneg (α ξ₁ ξ₂ : ℝ) :
    0 ≤ deformedChordalDistReal α ξ₁ ξ₂ := by
  unfold deformedChordalDistReal; positivity

/-- Factorization $\sigma_\alpha(\xi_1, \xi_2) =
[\chi(\xi_1, \xi_2)]^\alpha / ((1+\xi_1^2)^{1/2-\alpha/4}(1+\xi_2^2)^{1/2-\alpha/4})$. -/
theorem deformedChordalDistReal_eq_chordalDistReal_div (α ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal α ξ₁ ξ₂ =
      chordalDistReal ξ₁ ξ₂ ^ α /
        ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 - α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 - α / 4)) := by
  have hp1 : 0 < 1 + ξ₁ ^ 2 := one_add_sq_pos ξ₁
  have hp2 : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
  have hs1 : 0 < Real.sqrt (1 + ξ₁ ^ 2) := sqrt_one_add_sq_pos ξ₁
  have hs2 : 0 < Real.sqrt (1 + ξ₂ ^ 2) := sqrt_one_add_sq_pos ξ₂
  unfold deformedChordalDistReal
  rw [chordalDistReal_def]
  rw [Real.div_rpow (abs_nonneg _) (mul_pos hs1 hs2).le, Real.mul_rpow hs1.le hs2.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp2.le, div_div]
  congr 1
  rw [show (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) =
      (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 * α) * (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 - α / 4) by
      rw [← Real.rpow_add hp1]; congr 1; ring,
    show (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) =
      (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 * α) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 - α / 4) by
      rw [← Real.rpow_add hp2]; congr 1; ring]
  ring

/-- For $\alpha \leq 2$, $\sigma_\alpha(\xi_1, \xi_2) \leq [\chi(\xi_1, \xi_2)]^\alpha$. -/
theorem deformedChordalDistReal_le_rpow_chordalDistReal {α : ℝ} (hα : α ≤ 2) (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal α ξ₁ ξ₂ ≤ chordalDistReal ξ₁ ξ₂ ^ α := by
  rw [deformedChordalDistReal_eq_chordalDistReal_div]
  have hexp : 0 ≤ (1 : ℝ) / 2 - α / 4 := by linarith
  exact div_le_self (Real.rpow_nonneg (chordalDistReal_nonneg ξ₁ ξ₂) _)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith [sq_nonneg ξ₁]) hexp)
      (Real.one_le_rpow (by linarith [sq_nonneg ξ₂]) hexp))

/-- For $\alpha \in [1, 2]$, $\sigma_\alpha(\xi_1, \xi_2) \leq 1$. -/
theorem deformedChordalDistReal_le_one {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal α ξ₁ ξ₂ ≤ 1 := by
  calc deformedChordalDistReal α ξ₁ ξ₂
      ≤ chordalDistReal ξ₁ ξ₂ ^ α := deformedChordalDistReal_le_rpow_chordalDistReal hα₂ ξ₁ ξ₂
    _ ≤ 1 ^ α := Real.rpow_le_rpow (chordalDistReal_nonneg ξ₁ ξ₂)
      (chordalDistReal_le_one ξ₁ ξ₂) (by linarith)
    _ = 1 := Real.one_rpow α

/-- At $\alpha = 2$, $\sigma_2(\xi_1, \xi_2) = [\chi(\xi_1, \xi_2)]^2$. -/
theorem deformedChordalDistReal_two (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal 2 ξ₁ ξ₂ = chordalDistReal ξ₁ ξ₂ ^ 2 := by
  rw [deformedChordalDistReal_eq_chordalDistReal_div]; norm_num

/-- At $\alpha = 1$,
$\sigma_1(\xi_1, \xi_2) = |\xi_1 - \xi_2| / ((1+\xi_1^2)^{3/4}(1+\xi_2^2)^{3/4})$. -/
theorem deformedChordalDistReal_one (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal 1 ξ₁ ξ₂ =
      |ξ₁ - ξ₂| / ((1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4) * (1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4)) := by
  unfold deformedChordalDistReal; norm_num

end RealDefinitions

section InterpolationAndCases

/-- **Interpolation identity (Section 6)**:
For $\alpha \in [1, 2]$,
$$\sigma_\alpha(\xi_1, \xi_2) =
  [\sigma_1(\xi_1, \xi_2)]^{2-\alpha} [\sigma_2(\xi_1, \xi_2)]^{\alpha-1}.$$ -/
theorem deformedChordalDistReal_interpolation {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal α ξ₁ ξ₂ =
      deformedChordalDistReal 1 ξ₁ ξ₂ ^ (2 - α) * deformedChordalDistReal 2 ξ₁ ξ₂ ^ (α - 1) := by
  have hp1 : 0 < 1 + ξ₁ ^ 2 := one_add_sq_pos ξ₁
  have hp2 : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
  have hd1 : 0 < (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + 1 / 4) *
      (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + 1 / 4) := by positivity
  have hd2 : 0 < (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + 2 / 4) *
      (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + 2 / 4) := by positivity
  unfold deformedChordalDistReal
  rw [Real.rpow_one, Real.div_rpow (abs_nonneg _) hd1.le,
    Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hd2.le,
    div_mul_div_comm, ← Real.rpow_mul (abs_nonneg _),
    ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by linarith),
    show (2 - α) + 2 * (α - 1) = α by ring]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp2.le, ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp2.le,
    ← show (1 + ξ₁ ^ 2) ^ (((1 : ℝ) / 2 + 1 / 4) * (2 - α)) *
        (1 + ξ₁ ^ 2) ^ (((1 : ℝ) / 2 + 2 / 4) * (α - 1)) =
        (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) by rw [← Real.rpow_add hp1]; congr 1; ring,
    ← show (1 + ξ₂ ^ 2) ^ (((1 : ℝ) / 2 + 1 / 4) * (2 - α)) *
        (1 + ξ₂ ^ 2) ^ (((1 : ℝ) / 2 + 2 / 4) * (α - 1)) =
        (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) by rw [← Real.rpow_add hp2]; congr 1; ring]
  ring

/-- Antisymmetric diagonal bound ($\xi_1 = -\xi_2$):
$\sigma_\alpha(-\xi, \xi) \leq 2^{\alpha - 1} J(-\xi, \xi)$ for $\alpha \geq 1$. -/
theorem deformedChordalDistReal_neg_self {α : ℝ} (hα : 1 ≤ α) (ξ : ℝ) :
    deformedChordalDistReal α (-ξ) ξ ≤ 2 ^ (α - 1) * kgJacobianReal (-ξ) ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ, deformedChordalDistReal, Real.zero_rpow (by linarith : α ≠ 0)]
  · have hpos : 0 < 1 + ξ ^ 2 := one_add_sq_pos ξ
    have hs : 0 < Real.sqrt (1 + ξ ^ 2) := sqrt_one_add_sq_pos ξ
    have hdiff : |-ξ - ξ| = 2 * |ξ| := by
      rw [show -ξ - ξ = -(2 * ξ) by ring, abs_neg, abs_mul, abs_of_pos two_pos]
    have hJ : kgJacobianReal (-ξ) ξ = 2 * |ξ| / Real.sqrt (1 + ξ ^ 2) := by
      rw [kgJacobianReal, unitSlope_neg,
        show -unitSlope ξ - unitSlope ξ = -(2 * unitSlope ξ) by ring,
        abs_neg, abs_mul, abs_of_pos two_pos, unitSlope_def, abs_div, abs_of_pos hs, mul_div_assoc]
    have h1 : (1 + (-ξ) ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) =
        (1 + ξ ^ 2) ^ (1 + α / 2) := by
      rw [neg_sq, ← Real.rpow_add hpos]; congr 1; ring
    have hsl : 0 < |ξ| / Real.sqrt (1 + ξ ^ 2) := div_pos (abs_pos.mpr hξ) hs
    have hpow_le : (|ξ| / Real.sqrt (1 + ξ ^ 2)) ^ α ≤ |ξ| / Real.sqrt (1 + ξ ^ 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hsl
        ((div_le_one hs).mpr (abs_lt_sqrt_one_add_sq ξ).le) hα
    have habs_pow : |ξ| ^ α = (|ξ| / Real.sqrt (1 + ξ ^ 2)) ^ α * (1 + ξ ^ 2) ^ (α / 2) := by
      have hsp : |ξ| = (|ξ| / Real.sqrt (1 + ξ ^ 2)) * (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; field_simp [hs.ne']
      conv_lhs => rw [hsp]
      rw [Real.mul_rpow hsl.le (by positivity), ← Real.rpow_mul hpos.le]
      congr 2; ring
    have hden_ge : (1 + ξ ^ 2) ^ (α / 2) ≤ (1 + ξ ^ 2) ^ (1 + α / 2) := by
      rw [show (1 : ℝ) + α / 2 = α / 2 + 1 by ring, Real.rpow_add_one (by positivity), mul_comm]
      exact le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg ξ])
    have hfrac : |ξ| ^ α / (1 + ξ ^ 2) ^ (1 + α / 2) ≤ |ξ| / Real.sqrt (1 + ξ ^ 2) :=
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq
        (by rw [habs_pow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos _).ne'])).trans
        hpow_le
    calc deformedChordalDistReal α (-ξ) ξ
        = (2 ^ (α - 1) * 2) * (|ξ| ^ α / (1 + ξ ^ 2) ^ (1 + α / 2)) := by
            unfold deformedChordalDistReal
            rw [hdiff, h1, Real.mul_rpow two_pos.le (abs_nonneg ξ),
              show (2 : ℝ) ^ α = 2 ^ (α - 1) * 2 by
                rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring]
            ring
      _ ≤ (2 ^ (α - 1) * 2) * (|ξ| / Real.sqrt (1 + ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 ^ (α - 1) * kgJacobianReal (-ξ) ξ := by rw [hJ]; ring

private lemma mul_sqrt_add_mul_sqrt_ne_zero {ξ₁ ξ₂ : ℝ} (hne₁ : ξ₁ ≠ ξ₂) (hne₂ : ξ₁ ≠ -ξ₂) :
    ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2) ≠ 0 := by
  have hconj : (ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) - ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)) *
      (ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)) = ξ₁ ^ 2 - ξ₂ ^ 2 := by
    linear_combination ξ₁ ^ 2 * Real.sq_sqrt (one_add_sq_pos ξ₂).le -
      ξ₂ ^ 2 * Real.sq_sqrt (one_add_sq_pos ξ₁).le
  intro h0
  rw [h0, mul_zero] at hconj
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hconj.symm) with h | h
  · exact hne₁ h
  · exact hne₂ h

/-- **Equation **: for $\xi_1 \neq \pm \xi_2$,
$$J(\xi_1, \xi_2) = \frac{|\xi_1^2 - \xi_2^2|}
{|\xi_1\sqrt{1+\xi_2^2} + \xi_2\sqrt{1+\xi_1^2}|
\sqrt{1+\xi_1^2}\sqrt{1+\xi_2^2}}.$$ -/
theorem kgJacobianReal_eq_div {ξ₁ ξ₂ : ℝ} (hne₁ : ξ₁ ≠ ξ₂) (hne₂ : ξ₁ ≠ -ξ₂) :
    kgJacobianReal ξ₁ ξ₂ =
      |ξ₁ ^ 2 - ξ₂ ^ 2| /
        (|ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
          (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2))) := by
  have hs1 : 0 < Real.sqrt (1 + ξ₁ ^ 2) := sqrt_one_add_sq_pos ξ₁
  have hs2 : 0 < Real.sqrt (1 + ξ₂ ^ 2) := sqrt_one_add_sq_pos ξ₂
  have hconj : (ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) - ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)) *
      (ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)) = ξ₁ ^ 2 - ξ₂ ^ 2 := by
    linear_combination ξ₁ ^ 2 * Real.sq_sqrt (one_add_sq_pos ξ₂).le -
      ξ₂ ^ 2 * Real.sq_sqrt (one_add_sq_pos ξ₁).le
  have hplus_ne : |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| ≠ 0 :=
    abs_ne_zero.mpr (mul_sqrt_add_mul_sqrt_ne_zero hne₁ hne₂)
  unfold kgJacobianReal
  rw [unitSlope_def, unitSlope_def, div_sub_div _ _ hs1.ne' hs2.ne', abs_div,
    abs_of_pos (mul_pos hs1 hs2)]
  have habs := congrArg abs hconj
  rw [abs_mul] at habs
  rw [← habs]
  field_simp [hplus_ne, hs1.ne', hs2.ne']

/-- **Case 1 for $\alpha = 2$**:
when $\xi_1$ and $\xi_2$ have the same sign ($\xi_1 \xi_2 \geq 0$),
$\sigma_2(\xi_1, \xi_2) \leq 2 J(\xi_1, \xi_2)$. -/
theorem deformedChordalDistReal_two_le_of_same_sign {ξ₁ ξ₂ : ℝ} (hsign : 0 ≤ ξ₁ * ξ₂) :
    deformedChordalDistReal 2 ξ₁ ξ₂ ≤ 2 * kgJacobianReal ξ₁ ξ₂ := by
  by_cases h1 : ξ₁ = ξ₂
  · simp [h1]
  by_cases h2 : ξ₁ = -ξ₂
  · subst h2
    have h := deformedChordalDistReal_neg_self (by norm_num : (1 : ℝ) ≤ 2) ξ₂
    norm_num at h
    exact h
  have hs1 : 0 < Real.sqrt (1 + ξ₁ ^ 2) := sqrt_one_add_sq_pos ξ₁
  have hs2 : 0 < Real.sqrt (1 + ξ₂ ^ 2) := sqrt_one_add_sq_pos ξ₂
  have hdiff_le : |ξ₁ - ξ₂| ≤ |ξ₁ + ξ₂| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; nlinarith
  have hplus_le : |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| ≤
      2 * (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by
    have htri : |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| ≤
        |ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2) :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hs2, abs_of_pos hs1])
    have hslope : (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) /
        (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) ≤ 2 := by
      have hrew : (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) /
          (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) =
          |unitSlope ξ₁| + |unitSlope ξ₂| := by
        simp only [unitSlope_def, abs_div, abs_of_pos hs1, abs_of_pos hs2]
        field_simp [hs1.ne', hs2.ne']
      rw [hrew]; linarith [(abs_unitSlope_lt_one ξ₁).le, (abs_unitSlope_lt_one ξ₂).le]
    exact htri.trans ((div_le_iff₀ (mul_pos hs1 hs2)).mp hslope)
  rw [deformedChordalDistReal_two, kgJacobianReal_eq_div h1 h2, chordalDistReal_def]
  rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (one_add_sq_pos ξ₁).le,
    Real.sq_sqrt (one_add_sq_pos ξ₂).le,
    show |ξ₁ ^ 2 - ξ₂ ^ 2| = |ξ₁ - ξ₂| * |ξ₁ + ξ₂| by
      rw [show ξ₁ ^ 2 - ξ₂ ^ 2 = (ξ₁ - ξ₂) * (ξ₁ + ξ₂) by ring, abs_mul]]
  have hden2 : 0 < |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
      (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) :=
    mul_pos (abs_pos.mpr (mul_sqrt_add_mul_sqrt_ne_zero h1 h2)) (mul_pos hs1 hs2)
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (one_add_sq_pos ξ₁) (one_add_sq_pos ξ₂)) hden2]
  have hsqrt_sq : (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) ^ 2 =
      (1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (one_add_sq_pos ξ₁).le, Real.sq_sqrt (one_add_sq_pos ξ₂).le]
  have h1' : |ξ₁ - ξ₂| ^ 2 ≤ |ξ₁ - ξ₂| * |ξ₁ + ξ₂| := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
  calc (ξ₁ - ξ₂) ^ 2 * (|ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
        (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)))
      = |ξ₁ - ξ₂| ^ 2 * |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
          (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by rw [sq_abs]; ring
    _ ≤ (|ξ₁ - ξ₂| * |ξ₁ + ξ₂|) * (2 * (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2))) *
          (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by gcongr
    _ = 2 * (|ξ₁ - ξ₂| * |ξ₁ + ξ₂|) *
          (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) ^ 2 := by ring
    _ = 2 * (|ξ₁ - ξ₂| * |ξ₁ + ξ₂|) * ((1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2)) := by rw [hsqrt_sq]

/-- Elementary inequality used in Case 2 of Section 6: for $A, B \geq 0$ not both zero,
$$\frac{A + B}{A\sqrt{1 + B^2} + B\sqrt{1 + A^2}} \leq 1.$$ -/
theorem add_div_mul_sqrt_le_one {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hne : A ≠ 0 ∨ B ≠ 0) :
    (A + B) / (A * Real.sqrt (1 + B ^ 2) + B * Real.sqrt (1 + A ^ 2)) ≤ 1 := by
  have hsA : 1 ≤ Real.sqrt (1 + A ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg A])
  have hsB : 1 ≤ Real.sqrt (1 + B ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg B])
  have hden : 0 < A * Real.sqrt (1 + B ^ 2) + B * Real.sqrt (1 + A ^ 2) := by
    rcases hne with hA0 | hB0
    · have : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0); positivity
    · have : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0); positivity
  rw [div_le_one hden]; nlinarith

/-- **Case 2 for $\alpha = 2$ (Section 6)**:
when $\xi_1$ and $\xi_2$ have opposite signs ($\xi_1 \xi_2 \leq 0$),
$\sigma_2(\xi_1, \xi_2) \leq J(\xi_1, \xi_2)$. -/
theorem deformedChordalDistReal_two_le_of_opp_sign {ξ₁ ξ₂ : ℝ} (hsign : ξ₁ * ξ₂ ≤ 0) :
    deformedChordalDistReal 2 ξ₁ ξ₂ ≤ kgJacobianReal ξ₁ ξ₂ := by
  by_cases h1 : ξ₁ = ξ₂
  · simp [h1]
  by_cases h2 : ξ₁ = -ξ₂
  · subst h2
    have hpos : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
    have hs : 0 < Real.sqrt (1 + ξ₂ ^ 2) := sqrt_one_add_sq_pos ξ₂
    have hsq : Real.sqrt (1 + ξ₂ ^ 2) ^ 2 = 1 + ξ₂ ^ 2 := Real.sq_sqrt hpos.le
    rw [deformedChordalDistReal_two, chordalDistReal_def]
    unfold kgJacobianReal
    rw [unitSlope_neg, show -unitSlope ξ₂ - unitSlope ξ₂ = -(2 * unitSlope ξ₂) by ring,
      abs_neg, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), unitSlope_def,
      show -ξ₂ - ξ₂ = -(2 * ξ₂) by ring, abs_neg, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      neg_sq, ← sq, hsq, div_pow, mul_pow, abs_div, abs_of_pos hs, mul_div_assoc]
    have hs_ge_one : 1 ≤ Real.sqrt (1 + ξ₂ ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ξ₂])
    have h2abs_le : 2 * |ξ₂| ≤ 1 + ξ₂ ^ 2 := by nlinarith [sq_nonneg (|ξ₂| - 1), sq_abs ξ₂]
    have hfactor_le : 2 * |ξ₂| / ((1 + ξ₂ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) ≤ 1 := by
      rw [div_le_one (mul_pos hpos hs)]; nlinarith
    calc 2 ^ 2 * (|ξ₂| ^ 2 / (1 + ξ₂ ^ 2) ^ 2)
        = (2 * |ξ₂| / Real.sqrt (1 + ξ₂ ^ 2)) *
            (2 * |ξ₂| / ((1 + ξ₂ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2))) := by
          field_simp [hs.ne', hpos.ne']; rw [hsq]
      _ ≤ (2 * |ξ₂| / Real.sqrt (1 + ξ₂ ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hfactor_le (by positivity)
      _ = 2 * (|ξ₂| / Real.sqrt (1 + ξ₂ ^ 2)) := by ring
  have hs1 : 0 < Real.sqrt (1 + ξ₁ ^ 2) := sqrt_one_add_sq_pos ξ₁
  have hs2 : 0 < Real.sqrt (1 + ξ₂ ^ 2) := sqrt_one_add_sq_pos ξ₂
  have hs1_sq : Real.sqrt (1 + ξ₁ ^ 2) ^ 2 = 1 + ξ₁ ^ 2 := Real.sq_sqrt (one_add_sq_pos ξ₁).le
  have hs2_sq : Real.sqrt (1 + ξ₂ ^ 2) ^ 2 = 1 + ξ₂ ^ 2 := Real.sq_sqrt (one_add_sq_pos ξ₂).le
  have hprod : |ξ₁| * |ξ₂| = -(ξ₁ * ξ₂) := by rw [← abs_mul, abs_of_nonpos hsign]
  have hdiff_abs : |ξ₁ - ξ₂| = |ξ₁| + |ξ₂| := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    nlinarith [sq_abs ξ₁, sq_abs ξ₂]
  have hplus_le : |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| ≤ |ξ₁ + ξ₂| := by
    have h1_abs : |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| =
        abs (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) - |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
      have hsub : (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) - |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) ^ 2 =
          |ξ₁| ^ 2 * Real.sqrt (1 + ξ₂ ^ 2) ^ 2 + |ξ₂| ^ 2 * Real.sqrt (1 + ξ₁ ^ 2) ^ 2 -
            2 * Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2) * (|ξ₁| * |ξ₂|) := by ring
      have hadd : (ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)) ^ 2 =
          ξ₁ ^ 2 * Real.sqrt (1 + ξ₂ ^ 2) ^ 2 + ξ₂ ^ 2 * Real.sqrt (1 + ξ₁ ^ 2) ^ 2 +
            2 * Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2) * (ξ₁ * ξ₂) := by ring
      rw [hadd, hsub, hs1_sq, hs2_sq, sq_abs, sq_abs]
      linear_combination (2 * Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) * hprod
    have hconj : |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
        (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) =
        |ξ₁ - ξ₂| * |ξ₁ + ξ₂| := by
      have halg : (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) - |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) *
          (|ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2)) = ξ₁ ^ 2 - ξ₂ ^ 2 := by
        calc _ = |ξ₁| ^ 2 * Real.sqrt (1 + ξ₂ ^ 2) ^ 2 -
              |ξ₂| ^ 2 * Real.sqrt (1 + ξ₁ ^ 2) ^ 2 := by ring
          _ = ξ₁ ^ 2 - ξ₂ ^ 2 := by rw [hs1_sq, hs2_sq, sq_abs, sq_abs]; ring
      rw [h1_abs]
      conv_lhs => rw [← abs_of_nonneg (by positivity :
        0 ≤ |ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2))]
      rw [← abs_mul, halg, show ξ₁ ^ 2 - ξ₂ ^ 2 = (ξ₁ - ξ₂) * (ξ₁ + ξ₂) by ring, abs_mul]
    have hne : |ξ₁| ≠ 0 ∨ |ξ₂| ≠ 0 :=
      if hx1 : ξ₁ = 0 then Or.inr (abs_ne_zero.mpr fun h ↦ h1 (hx1.trans h.symm))
      else Or.inl (abs_ne_zero.mpr hx1)
    have hbound := add_div_mul_sqrt_le_one (abs_nonneg ξ₁) (abs_nonneg ξ₂) hne
    rw [sq_abs, sq_abs] at hbound
    have hden_pos : 0 < |ξ₁| * Real.sqrt (1 + ξ₂ ^ 2) + |ξ₂| * Real.sqrt (1 + ξ₁ ^ 2) := by
      rcases hne with hA | hB <;>
        [have : 0 < |ξ₁| := abs_pos.mpr (abs_ne_zero.mp hA);
         have : 0 < |ξ₂| := abs_pos.mpr (abs_ne_zero.mp hB)] <;> positivity
    rw [div_le_one hden_pos, ← hdiff_abs] at hbound
    nlinarith [abs_nonneg (ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)),
      abs_nonneg (ξ₁ + ξ₂)]
  rw [deformedChordalDistReal_two, kgJacobianReal_eq_div h1 h2, chordalDistReal_def]
  rw [div_pow, sq_abs, mul_pow, hs1_sq, hs2_sq,
    show |ξ₁ ^ 2 - ξ₂ ^ 2| = |ξ₁ - ξ₂| * |ξ₁ + ξ₂| by
      rw [show ξ₁ ^ 2 - ξ₂ ^ 2 = (ξ₁ - ξ₂) * (ξ₁ + ξ₂) by ring, abs_mul]]
  have hden2 : 0 < |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
      (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) :=
    mul_pos (abs_pos.mpr (mul_sqrt_add_mul_sqrt_ne_zero h1 h2)) (mul_pos hs1 hs2)
  rw [div_le_div_iff₀ (mul_pos (one_add_sq_pos ξ₁) (one_add_sq_pos ξ₂)) hden2]
  have hchi : |ξ₁ - ξ₂| ≤ Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2) := by
    have hle := chordalDistReal_le_one ξ₁ ξ₂
    rwa [chordalDistReal_def, div_le_one (mul_pos hs1 hs2)] at hle
  calc (ξ₁ - ξ₂) ^ 2 * (|ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
        (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)))
      = (|ξ₁ - ξ₂| * |ξ₁ - ξ₂|) *
          |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
          (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by rw [← sq, sq_abs]; ring
    _ ≤ (|ξ₁ - ξ₂| * (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2))) *
          |ξ₁ + ξ₂| * (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)) := by gcongr
    _ = |ξ₁ - ξ₂| * |ξ₁ + ξ₂| *
          (Real.sqrt (1 + ξ₁ ^ 2) ^ 2 * Real.sqrt (1 + ξ₂ ^ 2) ^ 2) := by ring
    _ = |ξ₁ - ξ₂| * |ξ₁ + ξ₂| * ((1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2)) := by rw [hs1_sq, hs2_sq]

/-- Complete bound at $\alpha = 2$: $\sigma_2(\xi_1, \xi_2) \leq 2 J(\xi_1, \xi_2)$ for all
$\xi_1, \xi_2 \in \mathbb{R}$. -/
theorem deformedChordalDistReal_two_le (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal 2 ξ₁ ξ₂ ≤ 2 * kgJacobianReal ξ₁ ξ₂ := by
  rcases le_total 0 (ξ₁ * ξ₂) with hpos | hneg
  · exact deformedChordalDistReal_two_le_of_same_sign hpos
  · calc deformedChordalDistReal 2 ξ₁ ξ₂
        ≤ kgJacobianReal ξ₁ ξ₂ := deformedChordalDistReal_two_le_of_opp_sign hneg
      _ ≤ 2 * kgJacobianReal ξ₁ ξ₂ := by linarith [kgJacobianReal_nonneg ξ₁ ξ₂]

/-- **Equation  (Section 6 reduction for $\alpha = 1$)**:
$$\left|\xi_1 \frac{(1+\xi_2^2)^{1/4}}{(1+\xi_1^2)^{1/4}} +
\xi_2 \frac{(1+\xi_1^2)^{1/4}}{(1+\xi_2^2)^{1/4}}\right| \leq |\xi_1 + \xi_2|.$$ -/
theorem alpha_one_reduction (ξ₁ ξ₂ : ℝ) :
    |ξ₁ * ((1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4) / (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 4)) +
        ξ₂ * ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 4) / (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4))| ≤
      |ξ₁ + ξ₂| := by
  wlog hle : |ξ₁| ≤ |ξ₂| generalizing ξ₁ ξ₂
  · push Not at hle; simpa only [add_comm] using this ξ₂ ξ₁ hle.le
  by_cases hξ₁ : ξ₁ = 0
  · subst hξ₁
    simp only [zero_mul, zero_add, abs_mul, abs_div]
    have hp : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
    have hge : 1 ≤ (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith [sq_nonneg ξ₂]) (by norm_num)
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.one_rpow, abs_one,
      abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ hge (by positivity))
  have hpos1 : 0 < 1 + ξ₁ ^ 2 := one_add_sq_pos ξ₁
  have hpos2 : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
  have hb_pos : 0 < (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4) / (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 4) := by positivity
  set β := (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4) / (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 4)
  rw [(inv_div ((1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4)) ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 4))).symm,
    ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  have hβ_sq : β ^ 2 = Real.sqrt ((1 + ξ₂ ^ 2) / (1 + ξ₁ ^ 2)) := by
    dsimp only [β]
    rw [div_pow, ← Real.rpow_mul_natCast hpos2.le, ← Real.rpow_mul_natCast hpos1.le,
      Real.sqrt_eq_rpow, Real.div_rpow hpos2.le hpos1.le]
    norm_num
  have hsq_le : ξ₁ ^ 2 ≤ ξ₂ ^ 2 := by
    nlinarith [sq_abs ξ₁, sq_abs ξ₂, abs_nonneg ξ₁, abs_nonneg ξ₂]
  have hβ_ge_one : 1 ≤ β ^ 2 := by
    rw [hβ_sq]; exact Real.one_le_sqrt.mpr ((one_le_div hpos1).mpr (by linarith))
  have hβ_le_ratio : β ^ 2 ≤ ξ₂ ^ 2 / ξ₁ ^ 2 := by
    have hξ₁_sq : 0 < ξ₁ ^ 2 := sq_pos_of_ne_zero hξ₁
    calc β ^ 2 ≤ (β ^ 2) ^ 2 := le_self_pow₀ hβ_ge_one (by norm_num)
      _ = (1 + ξ₂ ^ 2) / (1 + ξ₁ ^ 2) := by
          rw [hβ_sq, Real.sq_sqrt (div_nonneg hpos2.le hpos1.le)]
      _ ≤ ξ₂ ^ 2 / ξ₁ ^ 2 := by rw [div_le_div_iff₀ hpos1 hξ₁_sq]; nlinarith
  have hfactor : (ξ₁ ^ 2 * β ^ 2 - ξ₂ ^ 2) * (β ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (by linarith [(le_div_iff₀ (sq_pos_of_ne_zero hξ₁)).mp hβ_le_ratio])
      (sub_nonneg.mpr hβ_ge_one)
  have halg : (ξ₁ * β + ξ₂ * β⁻¹) ^ 2 - (ξ₁ + ξ₂) ^ 2 =
      (ξ₁ ^ 2 * β ^ 2 - ξ₂ ^ 2) * (β ^ 2 - 1) / β ^ 2 := by
    field_simp [hb_pos.ne']; ring
  linarith [div_nonpos_of_nonpos_of_nonneg hfactor (sq_nonneg β)]

/-- Bound at $\alpha = 1$: $\sigma_1(\xi_1, \xi_2) \leq J(\xi_1, \xi_2)$ for all
$\xi_1, \xi_2 \in \mathbb{R}$. -/
theorem deformedChordalDistReal_one_le (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal 1 ξ₁ ξ₂ ≤ kgJacobianReal ξ₁ ξ₂ := by
  by_cases h1 : ξ₁ = ξ₂
  · simp [h1]
  by_cases h2 : ξ₁ = -ξ₂
  · subst h2; simpa using deformedChordalDistReal_neg_self le_rfl ξ₂
  have hp1 : 0 < 1 + ξ₁ ^ 2 := one_add_sq_pos ξ₁
  have hp2 : 0 < 1 + ξ₂ ^ 2 := one_add_sq_pos ξ₂
  have hs1 : 0 < Real.sqrt (1 + ξ₁ ^ 2) := sqrt_one_add_sq_pos ξ₁
  have hs2 : 0 < Real.sqrt (1 + ξ₂ ^ 2) := sqrt_one_add_sq_pos ξ₂
  set q₁ := (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 4)
  set q₂ := (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 4)
  have hq1 : 0 < q₁ := Real.rpow_pos_of_pos hp1 _
  have hq2 : 0 < q₂ := Real.rpow_pos_of_pos hp2 _
  have hs1_eq : Real.sqrt (1 + ξ₁ ^ 2) = q₁ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp1.le]; norm_num
  have hs2_eq : Real.sqrt (1 + ξ₂ ^ 2) = q₂ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp2.le]; norm_num
  have h34_1 : (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 4) = q₁ ^ 3 := by
    rw [← Real.rpow_mul_natCast hp1.le]; norm_num
  have h34_2 : (1 + ξ₂ ^ 2) ^ ((3 : ℝ) / 4) = q₂ ^ 3 := by
    rw [← Real.rpow_mul_natCast hp2.le]; norm_num
  have hplus_pos : 0 < |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| :=
    abs_pos.mpr (mul_sqrt_add_mul_sqrt_ne_zero h1 h2)
  have hred_scaled :
      |ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| ≤ (q₁ * q₂) * |ξ₁ + ξ₂| := by
    have hred := alpha_one_reduction ξ₁ ξ₂
    change |ξ₁ * (q₂ / q₁) + ξ₂ * (q₁ / q₂)| ≤ |ξ₁ + ξ₂| at hred
    have hid : ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2) =
        (q₁ * q₂) * (ξ₁ * (q₂ / q₁) + ξ₂ * (q₁ / q₂)) := by
      rw [hs1_eq, hs2_eq]; field_simp [hq1.ne', hq2.ne']
    rw [hid, abs_mul, abs_of_pos (mul_pos hq1 hq2)]
    exact mul_le_mul_of_nonneg_left hred (mul_pos hq1 hq2).le
  rw [deformedChordalDistReal_one, kgJacobianReal_eq_div h1 h2,
    show |ξ₁ ^ 2 - ξ₂ ^ 2| = |ξ₁ - ξ₂| * |ξ₁ + ξ₂| by
      rw [show ξ₁ ^ 2 - ξ₂ ^ 2 = (ξ₁ - ξ₂) * (ξ₁ + ξ₂) by ring, abs_mul],
    div_le_div_iff₀ (by positivity) (mul_pos hplus_pos (mul_pos hs1 hs2)), h34_1, h34_2]
  calc |ξ₁ - ξ₂| * (|ξ₁ * Real.sqrt (1 + ξ₂ ^ 2) + ξ₂ * Real.sqrt (1 + ξ₁ ^ 2)| *
        (Real.sqrt (1 + ξ₁ ^ 2) * Real.sqrt (1 + ξ₂ ^ 2)))
      ≤ |ξ₁ - ξ₂| * (((q₁ * q₂) * |ξ₁ + ξ₂|) * (q₁ ^ 2 * q₂ ^ 2)) := by
        rw [hs1_eq, hs2_eq] at hred_scaled ⊢; gcongr
    _ = |ξ₁ - ξ₂| * |ξ₁ + ξ₂| * (q₁ ^ 3 * q₂ ^ 3) := by ring

/-- **Lemma `lem:elem` on $\mathbb{R}$**:
For all $\alpha \in [1, 2]$ and all $\xi_1, \xi_2 \in \mathbb{R}$,
$$\sigma_\alpha(\xi_1, \xi_2) \leq 2^{\alpha - 1} J(\xi_1, \xi_2).$$ -/
theorem ozawa_rogers_lower_jacobian_real {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal α ξ₁ ξ₂ ≤ 2 ^ (α - 1) * kgJacobianReal ξ₁ ξ₂ := by
  rw [deformedChordalDistReal_interpolation hα₁ hα₂]
  have hJ : 0 ≤ kgJacobianReal ξ₁ ξ₂ := kgJacobianReal_nonneg ξ₁ ξ₂
  calc deformedChordalDistReal 1 ξ₁ ξ₂ ^ (2 - α) * deformedChordalDistReal 2 ξ₁ ξ₂ ^ (α - 1)
      ≤ kgJacobianReal ξ₁ ξ₂ ^ (2 - α) * (2 * kgJacobianReal ξ₁ ξ₂) ^ (α - 1) :=
        mul_le_mul (Real.rpow_le_rpow (deformedChordalDistReal_nonneg 1 ξ₁ ξ₂)
            (deformedChordalDistReal_one_le ξ₁ ξ₂) (by linarith))
          (Real.rpow_le_rpow (deformedChordalDistReal_nonneg 2 ξ₁ ξ₂)
            (deformedChordalDistReal_two_le ξ₁ ξ₂) (by linarith))
          (Real.rpow_nonneg (deformedChordalDistReal_nonneg 2 ξ₁ ξ₂) _) (Real.rpow_nonneg hJ _)
    _ = 2 ^ (α - 1) * (kgJacobianReal ξ₁ ξ₂ ^ (2 - α) * kgJacobianReal ξ₁ ξ₂ ^ (α - 1)) := by
        rw [Real.mul_rpow two_pos.le hJ]; ring
    _ = 2 ^ (α - 1) * kgJacobianReal ξ₁ ξ₂ ^ ((2 - α) + (α - 1)) := by
        rw [← Real.rpow_add_of_nonneg hJ (by linarith) (by linarith)]
    _ = 2 ^ (α - 1) * kgJacobianReal ξ₁ ξ₂ := by
        rw [show (2 - α) + (α - 1) = 1 by ring, Real.rpow_one]

end InterpolationAndCases

section ExtendedReal

/-- Continuous extension of $\xi / \sqrt{1 + \xi^2}$ to
$\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$ (`EReal`). -/
def unitSlopeEReal : EReal → ℝ
  | ⊥ => -1
  | (x : ℝ) => unitSlope x
  | ⊤ => 1

/-- Continuous extension of $1 / \sqrt{1 + \xi^2}$ to
$\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$ (`EReal`). -/
def unitCosEReal : EReal → ℝ
  | ⊥ => 0
  | (x : ℝ) => 1 / Real.sqrt (1 + x ^ 2)
  | ⊤ => 0

@[simp] theorem unitSlopeEReal_bot : unitSlopeEReal ⊥ = -1 := rfl
@[simp] theorem unitSlopeEReal_coe (x : ℝ) : unitSlopeEReal (x : EReal) = unitSlope x := rfl
@[simp] theorem unitSlopeEReal_top : unitSlopeEReal ⊤ = 1 := rfl

@[simp] theorem unitCosEReal_bot : unitCosEReal ⊥ = 0 := rfl
@[simp] theorem unitCosEReal_coe (x : ℝ) :
    unitCosEReal (x : EReal) = 1 / Real.sqrt (1 + x ^ 2) := rfl
@[simp] theorem unitCosEReal_top : unitCosEReal ⊤ = 0 := rfl

/-- The chordal distance $\chi(\xi_1, \xi_2)$ on $\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$,
realized via `Complex.onePointChordalDist` under `erealToOnePoint`. -/
abbrev chordalDistEReal (ξ₁ ξ₂ : EReal) : ℝ :=
  Complex.onePointChordalDist (erealToOnePoint ξ₁) (erealToOnePoint ξ₂)

private lemma chordalDist_coe_inf_formula (x : ℝ) (η : EReal) (hη : erealToOnePoint η = ∞)
    (hc : unitCosEReal η = 0) (hs : |unitSlopeEReal η| = 1) :
    Complex.onePointChordalDist (erealToOnePoint (x : EReal)) (erealToOnePoint η) =
      |unitSlopeEReal (x : EReal) * unitCosEReal η -
        unitCosEReal (x : EReal) * unitSlopeEReal η| := by
  rw [erealToOnePoint_coe, hη, Complex.chordalDist_coe_infty, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  simp [hc, abs_mul, hs, abs_of_pos (sqrt_one_add_sq_pos x)]

/-- Definitional unfolding of `chordalDistEReal`. -/
theorem chordalDistEReal_def (ξ₁ ξ₂ : EReal) :
    chordalDistEReal ξ₁ ξ₂ =
      |unitSlopeEReal ξ₁ * unitCosEReal ξ₂ - unitCosEReal ξ₁ * unitSlopeEReal ξ₂| := by
  dsimp only [chordalDistEReal]
  induction ξ₁ using EReal.rec <;> induction ξ₂ using EReal.rec
  · simp
  · rw [Complex.onePointChordalDist_comm, abs_sub_comm]
    simpa [mul_comm] using
      chordalDist_coe_inf_formula _ ⊥ erealToOnePoint_bot unitCosEReal_bot (by simp)
  · simp
  · exact chordalDist_coe_inf_formula _ ⊥ erealToOnePoint_bot unitCosEReal_bot (by simp)
  · rename_i x₁ x₂
    have hs1 : 0 < Real.sqrt (1 + x₁ ^ 2) := sqrt_one_add_sq_pos x₁
    have hs2 : 0 < Real.sqrt (1 + x₂ ^ 2) := sqrt_one_add_sq_pos x₂
    rw [erealToOnePoint_coe, erealToOnePoint_coe, Complex.chordalDist_coe_coe,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [unitSlopeEReal_coe, unitCosEReal_coe, unitSlope_def]
    rw [show x₁ / Real.sqrt (1 + x₁ ^ 2) * (1 / Real.sqrt (1 + x₂ ^ 2)) -
        1 / Real.sqrt (1 + x₁ ^ 2) * (x₂ / Real.sqrt (1 + x₂ ^ 2)) =
        (x₁ - x₂) / (Real.sqrt (1 + x₁ ^ 2) * Real.sqrt (1 + x₂ ^ 2)) by
        field_simp [hs1.ne', hs2.ne'],
      abs_div, abs_of_pos (mul_pos hs1 hs2)]
  · exact chordalDist_coe_inf_formula _ ⊤ erealToOnePoint_top unitCosEReal_top (by simp)
  · simp
  · rw [Complex.onePointChordalDist_comm, abs_sub_comm]
    simpa [mul_comm] using
      chordalDist_coe_inf_formula _ ⊤ erealToOnePoint_top unitCosEReal_top (by simp)
  · simp

/-- Restriction of `Complex.onePointChordalDist` to real frequencies agrees with
`chordalDistReal`. -/
theorem chordalDist_ofReal_eq (x₁ x₂ : ℝ) :
    Complex.onePointChordalDist ((x₁ : ℂ) : OnePoint ℂ) ((x₂ : ℂ) : OnePoint ℂ) =
      chordalDistReal x₁ x₂ := rfl

/-- The Klein–Gordon Jacobian determinant $J(\xi_1, \xi_2)$ on
$\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$. -/
def kgJacobianEReal (ξ₁ ξ₂ : EReal) : ℝ :=
  |unitSlopeEReal ξ₁ - unitSlopeEReal ξ₂|

/-- The deformed chordal distance $\sigma_\alpha(\xi_1, \xi_2)$ on
$\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$. -/
def deformedChordalDistEReal (α : ℝ) (ξ₁ ξ₂ : EReal) : ℝ :=
  chordalDistEReal ξ₁ ξ₂ ^ α * (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 : ℝ) - α / 2)

/-- Definitional unfolding of `deformedChordalDistEReal`. -/
theorem deformedChordalDistEReal_def (α : ℝ) (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ =
      chordalDistEReal ξ₁ ξ₂ ^ α * (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 : ℝ) - α / 2) := rfl

@[simp]
theorem chordalDistEReal_coe (x₁ x₂ : ℝ) :
    chordalDistEReal (x₁ : EReal) (x₂ : EReal) = chordalDistReal x₁ x₂ := rfl

/-- Compatibility of `chordalDistEReal` with PaperLib's `Complex.onePointChordalDist` under
`erealToOnePoint`. -/
theorem chordalDistEReal_eq_chordalDist (ξ₁ ξ₂ : EReal) :
    chordalDistEReal ξ₁ ξ₂ =
      Complex.onePointChordalDist (erealToOnePoint ξ₁) (erealToOnePoint ξ₂) := rfl

@[simp]
theorem kgJacobianEReal_coe (x₁ x₂ : ℝ) :
    kgJacobianEReal (x₁ : EReal) (x₂ : EReal) = kgJacobianReal x₁ x₂ := rfl

@[simp]
theorem deformedChordalDistEReal_coe (α x₁ x₂ : ℝ) :
    deformedChordalDistEReal α (x₁ : EReal) (x₂ : EReal) = deformedChordalDistReal α x₁ x₂ := by
  have hp1 : 0 < 1 + x₁ ^ 2 := one_add_sq_pos x₁
  have hp2 : 0 < 1 + x₂ ^ 2 := one_add_sq_pos x₂
  have hs1 : 0 < Real.sqrt (1 + x₁ ^ 2) := sqrt_one_add_sq_pos x₁
  have hs2 : 0 < Real.sqrt (1 + x₂ ^ 2) := sqrt_one_add_sq_pos x₂
  simp only [deformedChordalDistEReal, chordalDistEReal_coe, unitCosEReal_coe]
  rw [deformedChordalDistReal_eq_chordalDistReal_div]
  have hcos : 1 / Real.sqrt (1 + x₁ ^ 2) * (1 / Real.sqrt (1 + x₂ ^ 2)) =
      ((1 + x₁ ^ 2) ^ ((1 : ℝ) / 2) * (1 + x₂ ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; field_simp [hs1.ne', hs2.ne']
  rw [hcos, Real.inv_rpow (mul_pos (Real.rpow_pos_of_pos hp1 _) (Real.rpow_pos_of_pos hp2 _)).le,
    Real.mul_rpow (Real.rpow_pos_of_pos hp1 _).le (Real.rpow_pos_of_pos hp2 _).le,
    ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp2.le, ← div_eq_mul_inv]
  congr 3 <;> ring

private theorem abs_unitSlopeEReal_le_one (ξ : EReal) : |unitSlopeEReal ξ| ≤ 1 := by
  induction ξ using EReal.rec <;> simp [(abs_unitSlope_lt_one _).le]

private theorem unitCosEReal_nonneg (ξ : EReal) : 0 ≤ unitCosEReal ξ := by
  induction ξ using EReal.rec <;> simp

private theorem unitCosEReal_le_one (ξ : EReal) : unitCosEReal ξ ≤ 1 := by
  induction ξ using EReal.rec with
  | bot | top => norm_num
  | coe x =>
    rw [unitCosEReal_coe, div_le_one (sqrt_one_add_sq_pos x)]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])

theorem chordalDistEReal_self (ξ : EReal) : chordalDistEReal ξ ξ = 0 :=
  Complex.onePointChordalDist_self _

theorem chordalDistEReal_comm (ξ₁ ξ₂ : EReal) :
    chordalDistEReal ξ₁ ξ₂ = chordalDistEReal ξ₂ ξ₁ :=
  Complex.onePointChordalDist_comm _ _

theorem chordalDistEReal_nonneg (ξ₁ ξ₂ : EReal) : 0 ≤ chordalDistEReal ξ₁ ξ₂ :=
  Complex.onePointChordalDist_nonneg _ _

/-- Upper bound $\chi(\xi_1, \xi_2) \leq 1$ on $\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$. -/
theorem chordalDistEReal_le_one (ξ₁ ξ₂ : EReal) : chordalDistEReal ξ₁ ξ₂ ≤ 1 :=
  Complex.onePointChordalDist_le_one _ _

@[simp]
theorem kgJacobianEReal_self (ξ : EReal) : kgJacobianEReal ξ ξ = 0 := by
  simp [kgJacobianEReal]

theorem kgJacobianEReal_comm (ξ₁ ξ₂ : EReal) :
    kgJacobianEReal ξ₁ ξ₂ = kgJacobianEReal ξ₂ ξ₁ := by
  simp only [kgJacobianEReal, abs_sub_comm]

theorem kgJacobianEReal_nonneg (ξ₁ ξ₂ : EReal) : 0 ≤ kgJacobianEReal ξ₁ ξ₂ :=
  abs_nonneg _

/-- Upper bound $J(\xi_1, \xi_2) \leq 2$ on $\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$. -/
theorem kgJacobianEReal_le_two (ξ₁ ξ₂ : EReal) : kgJacobianEReal ξ₁ ξ₂ ≤ 2 := by
  unfold kgJacobianEReal
  calc |unitSlopeEReal ξ₁ - unitSlopeEReal ξ₂|
      ≤ |unitSlopeEReal ξ₁| + |unitSlopeEReal ξ₂| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_unitSlopeEReal_le_one ξ₁) (abs_unitSlopeEReal_le_one ξ₂)
    _ = 2 := by norm_num

@[simp]
theorem deformedChordalDistEReal_self {α : ℝ} (hα : 0 < α) (ξ : EReal) :
    deformedChordalDistEReal α ξ ξ = 0 := by
  simp [deformedChordalDistEReal, Real.zero_rpow hα.ne']

theorem deformedChordalDistEReal_comm (α : ℝ) (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ = deformedChordalDistEReal α ξ₂ ξ₁ := by
  simp only [deformedChordalDistEReal, chordalDistEReal_comm, mul_comm]

theorem deformedChordalDistEReal_nonneg (α : ℝ) (ξ₁ ξ₂ : EReal) :
    0 ≤ deformedChordalDistEReal α ξ₁ ξ₂ :=
  mul_nonneg (Real.rpow_nonneg (chordalDistEReal_nonneg ξ₁ ξ₂) _)
    (Real.rpow_nonneg (mul_nonneg (unitCosEReal_nonneg ξ₁) (unitCosEReal_nonneg ξ₂)) _)

/-- At $\alpha = 2$, $\sigma_2(\xi_1, \xi_2) = [\chi(\xi_1, \xi_2)]^2$ on $\mathbb{R}^*$. -/
theorem deformedChordalDistEReal_two (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal 2 ξ₁ ξ₂ = chordalDistEReal ξ₁ ξ₂ ^ 2 := by
  unfold deformedChordalDistEReal
  rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, mul_one, Real.rpow_two]

/-- For $\alpha \leq 2$, $\sigma_\alpha(\xi_1, \xi_2) \leq [\chi(\xi_1, \xi_2)]^\alpha$ on
$\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$. -/
theorem deformedChordalDistEReal_le_rpow_chordalDistEReal {α : ℝ} (hα : α ≤ 2) (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ ≤ chordalDistEReal ξ₁ ξ₂ ^ α := by
  unfold deformedChordalDistEReal
  have hcos_nonneg : 0 ≤ unitCosEReal ξ₁ * unitCosEReal ξ₂ :=
    mul_nonneg (unitCosEReal_nonneg ξ₁) (unitCosEReal_nonneg ξ₂)
  have hcos_le : unitCosEReal ξ₁ * unitCosEReal ξ₂ ≤ 1 := by
    nlinarith [unitCosEReal_nonneg ξ₁, unitCosEReal_le_one ξ₁,
      unitCosEReal_nonneg ξ₂, unitCosEReal_le_one ξ₂]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (chordalDistEReal_nonneg ξ₁ ξ₂) _)
    (Real.rpow_le_one hcos_nonneg hcos_le (by linarith))

/-- For $\alpha \in [1, 2]$, $\sigma_\alpha(\xi_1, \xi_2) \leq 1$ on $\mathbb{R}^*$. -/
theorem deformedChordalDistEReal_le_one {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ ≤ 1 := by
  calc deformedChordalDistEReal α ξ₁ ξ₂
      ≤ chordalDistEReal ξ₁ ξ₂ ^ α := deformedChordalDistEReal_le_rpow_chordalDistEReal hα₂ ξ₁ ξ₂
    _ ≤ 1 ^ α := Real.rpow_le_rpow (chordalDistEReal_nonneg ξ₁ ξ₂) (chordalDistEReal_le_one ξ₁ ξ₂)
        (by linarith)
    _ = 1 := Real.one_rpow α

/-- At $\alpha = 1$,
$\sigma_1(\xi_1, \xi_2) = \chi(\xi_1, \xi_2) (u(\xi_1) u(\xi_2))^{1/2}$ on $\mathbb{R}^*$,
where $u(\xi) = (1 + \xi^2)^{-1/2}$ (`unitCosEReal`). -/
theorem deformedChordalDistEReal_one (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal 1 ξ₁ ξ₂ =
      chordalDistEReal ξ₁ ξ₂ * (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 : ℝ) / 2) := by
  unfold deformedChordalDistEReal
  rw [Real.rpow_one]
  norm_num

/-- **Interpolation identity on $\mathbb{R}^*$**:
For $\alpha \in [1, 2]$,
$$\sigma_\alpha(\xi_1, \xi_2) =
  [\sigma_1(\xi_1, \xi_2)]^{2-\alpha} [\sigma_2(\xi_1, \xi_2)]^{\alpha-1}.$$ -/
theorem deformedChordalDistEReal_interpolation {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ =
      deformedChordalDistEReal 1 ξ₁ ξ₂ ^ (2 - α) * deformedChordalDistEReal 2 ξ₁ ξ₂ ^ (α - 1) := by
  have hχ : 0 ≤ chordalDistEReal ξ₁ ξ₂ := chordalDistEReal_nonneg ξ₁ ξ₂
  have hcos : 0 ≤ unitCosEReal ξ₁ * unitCosEReal ξ₂ :=
    mul_nonneg (unitCosEReal_nonneg ξ₁) (unitCosEReal_nonneg ξ₂)
  rw [deformedChordalDistEReal_one, deformedChordalDistEReal_two, deformedChordalDistEReal_def,
    Real.mul_rpow hχ (Real.rpow_nonneg hcos _), ← Real.rpow_mul hcos, ← Real.rpow_two,
    ← Real.rpow_mul hχ,
    show chordalDistEReal ξ₁ ξ₂ ^ (2 - α) *
          (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 : ℝ) / 2 * (2 - α)) *
          chordalDistEReal ξ₁ ξ₂ ^ ((2 : ℝ) * (α - 1)) =
        (chordalDistEReal ξ₁ ξ₂ ^ (2 - α) * chordalDistEReal ξ₁ ξ₂ ^ ((2 : ℝ) * (α - 1))) *
          (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 : ℝ) / 2 * (2 - α)) by ring,
    ← Real.rpow_add_of_nonneg hχ (by linarith) (by linarith),
    show (2 - α) + (2 : ℝ) * (α - 1) = α by ring,
    show (1 : ℝ) / 2 * (2 - α) = 1 - α / 2 by ring]

private theorem tendsto_inv_sqrt_one_add_sq_atTop :
    Tendsto (fun y : ℝ ↦ 1 / Real.sqrt (1 + y ^ 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))))

private theorem tendsto_inv_sqrt_one_add_sq_atBot :
    Tendsto (fun y : ℝ ↦ 1 / Real.sqrt (1 + y ^ 2)) atBot (𝓝 0) :=
  (tendsto_inv_sqrt_one_add_sq_atTop.comp tendsto_neg_atBot_atTop).congr fun y ↦ by simp

/-- Limit consistency of $\chi(x, y)$ as $y \to +\infty$. -/
theorem tendsto_chordalDistReal_atTop (x : ℝ) :
    Tendsto (fun y : ℝ ↦ chordalDistReal x y) atTop (𝓝 (chordalDistEReal (x : EReal) ⊤)) := by
  simpa only [← chordalDistEReal_coe, chordalDistEReal_def, unitSlopeEReal_coe, unitCosEReal_coe,
    unitSlopeEReal_top, unitCosEReal_top] using
    ((tendsto_const_nhds.mul tendsto_inv_sqrt_one_add_sq_atTop).sub
      (tendsto_const_nhds.mul tendsto_unitSlope_atTop)).abs

/-- Limit consistency of $\chi(x, y)$ as $y \to -\infty$. -/
theorem tendsto_chordalDistReal_atBot (x : ℝ) :
    Tendsto (fun y : ℝ ↦ chordalDistReal x y) atBot (𝓝 (chordalDistEReal (x : EReal) ⊥)) := by
  simpa only [← chordalDistEReal_coe, chordalDistEReal_def, unitSlopeEReal_coe, unitCosEReal_coe,
    unitSlopeEReal_bot, unitCosEReal_bot] using
    ((tendsto_const_nhds.mul tendsto_inv_sqrt_one_add_sq_atBot).sub
      (tendsto_const_nhds.mul tendsto_unitSlope_atBot)).abs

/-- Limit consistency of $J(x, y)$ as $y \to +\infty$. -/
theorem tendsto_kgJacobianReal_atTop (x : ℝ) :
    Tendsto (fun y : ℝ ↦ kgJacobianReal x y) atTop (𝓝 (kgJacobianEReal (x : EReal) ⊤)) := by
  simpa only [← kgJacobianEReal_coe, kgJacobianEReal, unitSlopeEReal_coe,
    unitSlopeEReal_top] using (tendsto_const_nhds.sub tendsto_unitSlope_atTop).abs

/-- Limit consistency of $J(x, y)$ as $y \to -\infty$. -/
theorem tendsto_kgJacobianReal_atBot (x : ℝ) :
    Tendsto (fun y : ℝ ↦ kgJacobianReal x y) atBot (𝓝 (kgJacobianEReal (x : EReal) ⊥)) := by
  simpa only [← kgJacobianEReal_coe, kgJacobianEReal, unitSlopeEReal_coe,
    unitSlopeEReal_bot] using (tendsto_const_nhds.sub tendsto_unitSlope_atBot).abs

private lemma tendsto_deformedChordalDistReal_of_tendsto {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (x : ℝ) (f : Filter ℝ) (η : EReal)
    (hχ : Tendsto (fun y : ℝ ↦ chordalDistReal x y) f (𝓝 (chordalDistEReal (x : EReal) η)))
    (hcosy : Tendsto (fun y : ℝ ↦ unitCosEReal (y : EReal)) f (𝓝 (unitCosEReal η))) :
    Tendsto (fun y : ℝ ↦ deformedChordalDistReal α x y) f
      (𝓝 (deformedChordalDistEReal α (x : EReal) η)) := by
  by_cases hαeq : α = 2
  · subst hαeq
    simpa only [deformedChordalDistReal_two, deformedChordalDistEReal_two] using hχ.pow 2
  · have hαpos : 0 < α := by linarith
    have hexp_pos : 0 < (1 : ℝ) - α / 2 := by linarith [lt_of_le_of_ne hα₂ hαeq]
    have h1 : Tendsto (fun y : ℝ ↦ chordalDistReal x y ^ α) f
        (𝓝 (chordalDistEReal (x : EReal) η ^ α)) :=
      ((Real.continuous_rpow_const hαpos.le).tendsto _).comp hχ
    have h2 : Tendsto
        (fun y : ℝ ↦ (unitCosEReal (x : EReal) * unitCosEReal (y : EReal)) ^ ((1 : ℝ) - α / 2))
        f (𝓝 ((unitCosEReal (x : EReal) * unitCosEReal η) ^ ((1 : ℝ) - α / 2))) :=
      ((Real.continuous_rpow_const hexp_pos.le).tendsto _).comp (tendsto_const_nhds.mul hcosy)
    simpa only [← deformedChordalDistEReal_coe, deformedChordalDistEReal,
      chordalDistEReal_coe] using h1.mul h2

/-- Limit consistency of $\sigma_\alpha(x, y)$ as $y \to +\infty$ for $\alpha \in [1, 2]$. -/
theorem tendsto_deformedChordalDistReal_atTop {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ deformedChordalDistReal α x y) atTop
      (𝓝 (deformedChordalDistEReal α (x : EReal) ⊤)) :=
  tendsto_deformedChordalDistReal_of_tendsto hα₁ hα₂ x atTop ⊤
    (tendsto_chordalDistReal_atTop x) tendsto_inv_sqrt_one_add_sq_atTop

/-- Limit consistency of $\sigma_\alpha(x, y)$ as $y \to -\infty$ for $\alpha \in [1, 2]$. -/
theorem tendsto_deformedChordalDistReal_atBot {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ deformedChordalDistReal α x y) atBot
      (𝓝 (deformedChordalDistEReal α (x : EReal) ⊥)) :=
  tendsto_deformedChordalDistReal_of_tendsto hα₁ hα₂ x atBot ⊥
    (tendsto_chordalDistReal_atBot x) tendsto_inv_sqrt_one_add_sq_atBot

private theorem one_le_two_mul_one_sub_unitSlope_mul (x : ℝ) :
    1 ≤ 2 * (1 - unitSlope x) * (1 + x ^ 2) := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := sqrt_one_add_sq_pos x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
  have hle : x ≤ Real.sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
  have hprod : (Real.sqrt (1 + x ^ 2) - x) * (Real.sqrt (1 + x ^ 2) + x) = 1 := by
    linear_combination hsq
  rw [unitSlope_def, show 2 * (1 - x / Real.sqrt (1 + x ^ 2)) * (1 + x ^ 2) =
      (Real.sqrt (1 + x ^ 2) - x) * (2 * Real.sqrt (1 + x ^ 2)) by
      field_simp [hs.ne']; nlinarith [hsq]]
  exact hprod.symm.trans_le (mul_le_mul_of_nonneg_left
    ((add_le_add_right hle _).trans_eq (two_mul _).symm) (sub_nonneg.mpr hle))

private theorem one_le_two_mul_one_add_unitSlope_mul (x : ℝ) :
    1 ≤ 2 * (1 + unitSlope x) * (1 + x ^ 2) := by
  simpa [sub_neg_eq_add] using one_le_two_mul_one_sub_unitSlope_mul (-x)

private lemma ozawa_rogers_lower_jacobian_ereal_inf_coe {α : ℝ} (hα₂ : α ≤ 2) (η : EReal) (x : ℝ)
    (hcos : unitCosEReal η = 0) (habs : |unitSlopeEReal η| = 1)
    (hineq : 1 ≤ 2 * kgJacobianEReal η (x : EReal) * (1 + x ^ 2)) :
    deformedChordalDistEReal α η (x : EReal) ≤ 2 ^ (α - 1) * kgJacobianEReal η (x : EReal) := by
  have h2pos : (0 : ℝ) ≤ 2 ^ (α - 1) := by positivity
  by_cases hαeq : α = 2
  · subst hαeq
    rw [deformedChordalDistEReal, chordalDistEReal_def, hcos, zero_mul, sub_zero, abs_mul, habs,
      one_mul, unitCosEReal_coe, one_div, abs_inv, abs_of_pos (sqrt_one_add_sq_pos x)]
    norm_num; rw [Real.sq_sqrt (one_add_sq_pos x).le, inv_le_iff_one_le_mul₀ (one_add_sq_pos x)]
    exact hineq
  · have hexp : (1 : ℝ) - α / 2 ≠ 0 := by linarith [lt_of_le_of_ne hα₂ hαeq]
    simp only [deformedChordalDistEReal, hcos, zero_mul, Real.zero_rpow hexp, mul_zero]
    exact mul_nonneg h2pos (abs_nonneg _)

/-- **Lemma `lem:elem` / Equation  on $\mathbb{R}^* = \mathbb{R} \cup
\{\pm\infty\}$**: for $\alpha \in [1, 2]$, $\sigma_\alpha(\xi_1, \xi_2) \leq 2^{\alpha - 1}
J(\xi_1, \xi_2)$. -/
theorem ozawa_rogers_lower_jacobian_ereal {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ ≤ 2 ^ (α - 1) * kgJacobianEReal ξ₁ ξ₂ := by
  have hαpos : 0 < α := by linarith
  have hsymm : ∀ a b : EReal, deformedChordalDistEReal α a b = deformedChordalDistEReal α b a ∧
      kgJacobianEReal a b = kgJacobianEReal b a := fun a b ↦ by
    simp only [deformedChordalDistEReal, chordalDistEReal_comm, kgJacobianEReal, abs_sub_comm,
      mul_comm, and_self]
  have hbot : ∀ x : ℝ, deformedChordalDistEReal α ⊥ (x : EReal) ≤
      2 ^ (α - 1) * kgJacobianEReal ⊥ (x : EReal) :=
    fun x ↦ ozawa_rogers_lower_jacobian_ereal_inf_coe hα₂ ⊥ x unitCosEReal_bot (by simp) (by
      simp only [kgJacobianEReal, unitSlopeEReal_bot, unitSlopeEReal_coe]
      rw [abs_of_nonpos (by linarith [neg_one_lt_unitSlope x]), show -1 - unitSlope x =
        -(1 + unitSlope x) by ring, neg_neg]
      exact one_le_two_mul_one_add_unitSlope_mul x)
  have htop : ∀ x : ℝ, deformedChordalDistEReal α ⊤ (x : EReal) ≤
      2 ^ (α - 1) * kgJacobianEReal ⊤ (x : EReal) :=
    fun x ↦ ozawa_rogers_lower_jacobian_ereal_inf_coe hα₂ ⊤ x unitCosEReal_top (by simp) (by
      simp only [kgJacobianEReal, unitSlopeEReal_top, unitSlopeEReal_coe,
        abs_of_pos (by linarith [unitSlope_lt_one x] : 0 < 1 - unitSlope x)]
      exact one_le_two_mul_one_sub_unitSlope_mul x)
  have h0 : ∀ a b : EReal, unitCosEReal a = 0 → unitCosEReal b = 0 →
      deformedChordalDistEReal α a b ≤ 2 ^ (α - 1) * kgJacobianEReal a b := fun a b ha hb ↦ by
    rw [show deformedChordalDistEReal α a b = 0 by
      simp [deformedChordalDistEReal, chordalDistEReal_def, ha, hb, hαpos.ne'], kgJacobianEReal]
    positivity
  induction ξ₁ using EReal.rec <;> induction ξ₂ using EReal.rec
  · exact h0 _ _ rfl rfl
  · exact hbot _
  · exact h0 _ _ rfl rfl
  · rw [(hsymm _ ⊥).1, (hsymm _ ⊥).2]; exact hbot _
  · rw [deformedChordalDistEReal_coe, kgJacobianEReal_coe]
    exact ozawa_rogers_lower_jacobian_real hα₁ hα₂ _ _
  · rw [(hsymm _ ⊤).1, (hsymm _ ⊤).2]; exact htop _
  · exact h0 _ _ rfl rfl
  · exact htop _
  · exact h0 _ _ rfl rfl

end ExtendedReal

end Papers.arxiv_2305_12339
