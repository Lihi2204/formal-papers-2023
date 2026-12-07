module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v2), https://arxiv.org/abs/2305.13900v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2305_13900.PlanarCase

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Topology.Circle.AddCircle

/-!
# Two Coplanar Ellipses: Elimination, Non-Intersection Bound, and Ten-Point Witness

Formalizes the two-ellipses analysis in Section 7 of Gronchi, Baù, and
Grassi (`arXiv:2305.13900v2`) on `EuclideanGeometry.ConfocalPlanarConic`:

1. **Algebraic elimination for two coplanar ellipses**: `planarEqT1T2Par`, `planarEqR21Ort`,
   `planarEqSubtract`, `planarAlpha`, `planarBeta`, `planarMu`, `planarDelta`, reduced system
   `planarEqPlanell2`, `planarEqPlanell1`, `planarEqPlanell3`, and resultant `planarFinEq`.
2. **Degree-10 Weierstrass polynomial and Section 7 bounds**: non-intersection locus
   `planarNonInterCriticalSet` on `AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`, rotation
   invariance, `planarWeierstrassPoly` (`natDegree ≤ 10`), unconditional non-intersection bound
   `ncard ≤ 10` (`finite_and_ncard_planarNonInterCriticalSet_le_ten`), total critical-point bound
   `ncard ≤ 12` (`card_planar_two_ellipses_criticalPoints_le_twelve`), and conditional `≤ 10`
   bound under `ConfocalEllipsesTenCriticalPointsConjecture`
   (`card_planar_two_ellipses_criticalPoints_le_ten_of_conjecture`).
3. **Ten-critical-point orbital configurations**: `table2PlanarOrbit1`, `table2PlanarOrbit2`,
   and exact rational coaxial witness `tenCritOrbit1 = ⟨1 / 6, 5 / 6, 0⟩`,
   `tenCritOrbit2 = ⟨1, 1 / 5, 0⟩` admitting `10` critical points
   (`exists_ten_planarCriticalPoints`, `ten_le_ncard_torusCriticalPoints_tenCritOrbits`) under
   standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_13900.planarEqT1T2Par`, `Papers.arxiv_2305_13900.planarEqR21Ort`,
  `Papers.arxiv_2305_13900.planarEqSubtract`, `Papers.arxiv_2305_13900.planarFinEq`
* `Papers.arxiv_2305_13900.planarNonInterCriticalSet`,
  `Papers.arxiv_2305_13900.planarWeierstrassPoly`,
  `Papers.arxiv_2305_13900.finite_and_ncard_planarNonInterCriticalSet_le_ten`,
  `Papers.arxiv_2305_13900.card_planar_two_ellipses_criticalPoints_le_twelve`,
  `Papers.arxiv_2305_13900.card_planar_two_ellipses_criticalPoints_le_ten_of_conjecture`
* `Papers.arxiv_2305_13900.table2PlanarOrbit1`, `Papers.arxiv_2305_13900.table2PlanarOrbit2`,
  `Papers.arxiv_2305_13900.tenCritOrbit1`, `Papers.arxiv_2305_13900.tenCritOrbit2`,
  `Papers.arxiv_2305_13900.exists_ten_planarCriticalPoints`,
  `Papers.arxiv_2305_13900.ten_le_ncard_torusCriticalPoints_tenCritOrbits`

## Source correspondence

* `kepdist_new.tex`, Section 7, Equations
  `\eqref{eq:t1t2par}`–`\eqref{eq:fineq}` and Table `\ref{tab:10cpt}`
  (`kepdist_new.tex:1689-1852`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real Polynomial EuclideanGeometry

private lemma isElliptic_e_nonneg {c : ConfocalPlanarConic} (hc : c.IsElliptic) : 0 ≤ c.e :=
  ((ConfocalPlanarConic.isElliptic_iff c).mp hc).2.1

private lemma isElliptic_e_lt_one {c : ConfocalPlanarConic} (hc : c.IsElliptic) : c.e < 1 :=
  ((ConfocalPlanarConic.isElliptic_iff c).mp hc).2.2

private lemma isElliptic_rad_pos {c : ConfocalPlanarConic} (hc : c.IsElliptic) (f : ℝ) :
    0 < 1 + c.e * Real.cos f :=
  hc.one_add_e_mul_cos_pos f

/-! ### Two-Ellipses Critical-Point Equations and Elimination -/

/-- Tangent-parallelism polynomial equation for two coplanar conics when `c₁.argPeri = 0`. -/
def planarEqT1T2Par (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  (Real.cos f₁ + c₁.e) * (Real.sin (f₂ + c₂.argPeri) + c₂.e * Real.sin c₂.argPeri) -
    Real.sin f₁ * (Real.cos (f₂ + c₂.argPeri) + c₂.e * Real.cos c₂.argPeri)

theorem planarEqT1T2Par_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqT1T2Par c₁ c₂ f₁ f₂ =
      (Real.cos f₁ + c₁.e) * (Real.sin (f₂ + c₂.argPeri) + c₂.e * Real.sin c₂.argPeri) -
        Real.sin f₁ * (Real.cos (f₂ + c₂.argPeri) + c₂.e * Real.cos c₂.argPeri) := by rfl

/-- Orthogonality equation between the first scaled tangent vector and `X₂(f₂) - X₁(f₁)` when
`c₁.argPeri = 0`. -/
def planarEqR21Ort (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  let r₁ := c₁.param / (1 + c₁.e * Real.cos f₁)
  let r₂ := c₂.param / (1 + c₂.e * Real.cos f₂)
  (Real.cos f₁ + c₁.e) * (r₂ * Real.sin (f₂ + c₂.argPeri) - r₁ * Real.sin f₁) -
    Real.sin f₁ * (r₂ * Real.cos (f₂ + c₂.argPeri) - r₁ * Real.cos f₁)

theorem planarEqR21Ort_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqR21Ort c₁ c₂ f₁ f₂ =
      (Real.cos f₁ + c₁.e) *
          ((c₂.param / (1 + c₂.e * Real.cos f₂)) * Real.sin (f₂ + c₂.argPeri) -
            (c₁.param / (1 + c₁.e * Real.cos f₁)) * Real.sin f₁) -
        Real.sin f₁ *
          ((c₂.param / (1 + c₂.e * Real.cos f₂)) * Real.cos (f₂ + c₂.argPeri) -
            (c₁.param / (1 + c₁.e * Real.cos f₁)) * Real.cos f₁) := by rfl

/-- Numerator obtained after multiplying `planarEqT1T2Par` by `r₂`, subtracting `planarEqR21Ort`,
and clearing the radial denominators. -/
def planarEqSubtract (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  c₁.param * c₁.e * (1 + c₂.e * Real.cos f₂) * Real.sin f₁ +
    c₂.param * c₂.e * (1 + c₁.e * Real.cos f₁) *
      (Real.cos f₁ * Real.sin c₂.argPeri - Real.sin f₁ * Real.cos c₂.argPeri +
        c₁.e * Real.sin c₂.argPeri)

theorem planarEqSubtract_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqSubtract c₁ c₂ f₁ f₂ =
      c₁.param * c₁.e * (1 + c₂.e * Real.cos f₂) * Real.sin f₁ +
        c₂.param * c₂.e * (1 + c₁.e * Real.cos f₁) *
          (Real.cos f₁ * Real.sin c₂.argPeri - Real.sin f₁ * Real.cos c₂.argPeri +
            c₁.e * Real.sin c₂.argPeri) := by rfl

/-- Trigonometric coefficient `α(f₁) = sin(ω₂ - f₁) + e₁ sin ω₂`. -/
def planarAlpha (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) : ℝ :=
  Real.sin (c₂.argPeri - f₁) + c₁.e * Real.sin c₂.argPeri

theorem planarAlpha_def (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarAlpha c₁ c₂ f₁ = Real.sin (c₂.argPeri - f₁) + c₁.e * Real.sin c₂.argPeri := by rfl

/-- Trigonometric coefficient `β(f₁) = cos(ω₂ - f₁) + e₁ cos ω₂`. -/
def planarBeta (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) : ℝ :=
  Real.cos (c₂.argPeri - f₁) + c₁.e * Real.cos c₂.argPeri

theorem planarBeta_def (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarBeta c₁ c₂ f₁ = Real.cos (c₂.argPeri - f₁) + c₁.e * Real.cos c₂.argPeri := by rfl

/-- Trigonometric coefficient `μ(f₁) = p₁ e₁ e₂ sin f₁`. -/
def planarMu (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) : ℝ :=
  c₁.param * c₁.e * c₂.e * Real.sin f₁

theorem planarMu_def (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarMu c₁ c₂ f₁ = c₁.param * c₁.e * c₂.e * Real.sin f₁ := by rfl

/-- Trigonometric coefficient
`δ(f₁) = p₁ e₁ sin f₁ + p₂ e₂ (1 + e₁ cos f₁) (cos f₁ sin ω₂ - sin f₁ cos ω₂ + e₁ sin ω₂)`. -/
def planarDelta (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) : ℝ :=
  c₁.param * c₁.e * Real.sin f₁ +
    c₂.param * c₂.e * (1 + c₁.e * Real.cos f₁) *
      (Real.cos f₁ * Real.sin c₂.argPeri - Real.sin f₁ * Real.cos c₂.argPeri +
        c₁.e * Real.sin c₂.argPeri)

theorem planarDelta_def (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarDelta c₁ c₂ f₁ =
      c₁.param * c₁.e * Real.sin f₁ +
        c₂.param * c₂.e * (1 + c₁.e * Real.cos f₁) *
          (Real.cos f₁ * Real.sin c₂.argPeri - Real.sin f₁ * Real.cos c₂.argPeri +
            c₁.e * Real.sin c₂.argPeri) := by rfl

/-- Linear trigonometric equation `α cos f₂ + β sin f₂ + α e₂` in `(cos f₂, sin f₂)`. -/
def planarEqPlanell2 (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  planarAlpha c₁ c₂ f₁ * Real.cos f₂ + planarBeta c₁ c₂ f₁ * Real.sin f₂ +
    planarAlpha c₁ c₂ f₁ * c₂.e

theorem planarEqPlanell2_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqPlanell2 c₁ c₂ f₁ f₂ =
      planarAlpha c₁ c₂ f₁ * Real.cos f₂ + planarBeta c₁ c₂ f₁ * Real.sin f₂ +
        planarAlpha c₁ c₂ f₁ * c₂.e := by rfl

/-- Linear equation `μ cos f₂ + δ` for `cos f₂` in terms of `f₁`. -/
def planarEqPlanell1 (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  planarMu c₁ c₂ f₁ * Real.cos f₂ + planarDelta c₁ c₂ f₁

theorem planarEqPlanell1_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqPlanell1 c₁ c₂ f₁ f₂ =
      planarMu c₁ c₂ f₁ * Real.cos f₂ + planarDelta c₁ c₂ f₁ := by rfl

/-- Quadratic equation `(α² + β²) cos² f₂ + 2 α² e₂ cos f₂ + e₂² α² - β²` in `cos f₂`. -/
def planarEqPlanell3 (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) : ℝ :=
  (planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2) * Real.cos f₂ ^ 2 +
    2 * planarAlpha c₁ c₂ f₁ ^ 2 * c₂.e * Real.cos f₂ +
    c₂.e ^ 2 * planarAlpha c₁ c₂ f₁ ^ 2 - planarBeta c₁ c₂ f₁ ^ 2

theorem planarEqPlanell3_def (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqPlanell3 c₁ c₂ f₁ f₂ =
      (planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2) * Real.cos f₂ ^ 2 +
        2 * planarAlpha c₁ c₂ f₁ ^ 2 * c₂.e * Real.cos f₂ +
        c₂.e ^ 2 * planarAlpha c₁ c₂ f₁ ^ 2 - planarBeta c₁ c₂ f₁ ^ 2 := by rfl

/-- Univariate trigonometric polynomial `(α² + β²) δ² - 2 e₂ α² δ μ + μ² (e₂² α² - β²)` in
`f₁`. -/
def planarFinEq (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) : ℝ :=
  (planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2) * planarDelta c₁ c₂ f₁ ^ 2 -
    2 * c₂.e * planarAlpha c₁ c₂ f₁ ^ 2 * planarDelta c₁ c₂ f₁ * planarMu c₁ c₂ f₁ +
    planarMu c₁ c₂ f₁ ^ 2 *
      (c₂.e ^ 2 * planarAlpha c₁ c₂ f₁ ^ 2 - planarBeta c₁ c₂ f₁ ^ 2)

theorem planarFinEq_def (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarFinEq c₁ c₂ f₁ =
      (planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2) * planarDelta c₁ c₂ f₁ ^ 2 -
        2 * c₂.e * planarAlpha c₁ c₂ f₁ ^ 2 * planarDelta c₁ c₂ f₁ * planarMu c₁ c₂ f₁ +
        planarMu c₁ c₂ f₁ ^ 2 *
          (c₂.e ^ 2 * planarAlpha c₁ c₂ f₁ ^ 2 - planarBeta c₁ c₂ f₁ ^ 2) := by rfl

private lemma areParallel2D_planarTangent_iff_eqT1T2Par {c₁ c₂ : ConfocalPlanarConic}
    {f₁ f₂ : ℝ} (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic) :
    AreParallel2D (planarTangent c₁ f₁) (planarTangent c₂ f₂) ↔
      planarEqT1T2Par c₁ c₂ f₁ f₂ = 0 := by
  have hden₁ := isElliptic_rad_pos hc₁ f₁; have hden₂ := isElliptic_rad_pos hc₂ f₂
  set k₁ := c₁.param / (1 + c₁.e * Real.cos f₁) ^ 2
  set k₂ := c₂.param / (1 + c₂.e * Real.cos f₂) ^ 2
  have hk : k₁ * k₂ ≠ 0 :=
    mul_ne_zero (div_pos hc₁.isNondegenerate.param_pos (sq_pos_of_pos hden₁)).ne'
      (div_pos hc₂.isNondegenerate.param_pos (sq_pos_of_pos hden₂)).ne'
  rw [planarTangent_eq_smul_planarScaledTangent hden₁.ne',
    planarTangent_eq_smul_planarScaledTangent hden₂.ne', areParallel2D_iff, planarEqT1T2Par_def]
  simp only [PiLp.smul_apply, smul_eq_mul, planarScaledTangent_zero, planarScaledTangent_one,
    hω₁, add_zero, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, sub_zero]
  exact ⟨fun h ↦ mul_left_cancel₀ hk (by linear_combination h), fun h ↦ by
    linear_combination k₁ * k₂ * h⟩

private lemma inner_planarTangent_iff_eqR21Ort {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) :
    inner ℝ (planarTangent c₁ f₁) (c₁.pos f₁ - c₂.pos f₂) = 0 ↔
      planarEqR21Ort c₁ c₂ f₁ f₂ = 0 := by
  have hden₁ := isElliptic_rad_pos hc₁ f₁
  set k₁ := c₁.param / (1 + c₁.e * Real.cos f₁) ^ 2
  have hk₁ : k₁ ≠ 0 := (div_pos hc₁.isNondegenerate.param_pos (sq_pos_of_pos hden₁)).ne'
  rw [planarTangent_eq_smul_planarScaledTangent hden₁.ne', PiLp.inner_apply, Fin.sum_univ_two,
    planarEqR21Ort_def]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    planarScaledTangent_zero, planarScaledTangent_one, ConfocalPlanarConic.pos_zero,
    ConfocalPlanarConic.pos_one, hω₁, add_zero, Real.sin_zero, Real.cos_zero, mul_zero,
    mul_one, sub_zero]
  exact ⟨fun h ↦ mul_left_cancel₀ hk₁ (by linear_combination -h), fun h ↦ by
    linear_combination -k₁ * h⟩

/-- Sufficiency of `planarEqT1T2Par = 0` and `planarEqR21Ort = 0` for
`ConfocalPlanarConic.IsCriticalPoint` on elliptic coplanar conics with `c₁.argPeri = 0`. -/
theorem isCriticalPoint_of_eqT1T2Par_and_eqR21Ort {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    (hpar : planarEqT1T2Par c₁ c₂ f₁ f₂ = 0) (hort : planarEqR21Ort c₁ c₂ f₁ f₂ = 0) :
    ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ := by
  rw [isCriticalPoint_iff_inter_or_parallel_orthog_of_isElliptic hc₁ hc₂]
  exact Or.inr ⟨(areParallel2D_planarTangent_iff_eqT1T2Par hω₁ hc₁ hc₂).mpr hpar,
    (inner_planarTangent_iff_eqR21Ort hω₁ hc₁).mpr hort⟩

/-- Exact characterization of non-intersection critical points for two coplanar elliptic conics
in the normalized frame `c₁.argPeri = 0`. -/
theorem isCriticalPoint_iff_eqT1T2Par_and_eqR21Ort {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    (hd : ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ ≠ 0) :
    ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ ↔
      planarEqT1T2Par c₁ c₂ f₁ f₂ = 0 ∧ planarEqR21Ort c₁ c₂ f₁ f₂ = 0 := by
  rw [isCriticalPoint_iff_inter_or_parallel_orthog_of_isElliptic hc₁ hc₂,
    or_iff_right hd, areParallel2D_planarTangent_iff_eqT1T2Par hω₁ hc₁ hc₂,
    inner_planarTangent_iff_eqR21Ort hω₁ hc₁]

/-- Radial linear combination eliminating the `f₂ + ω₂` harmonics: multiplying `planarEqT1T2Par`
by `r₂` and subtracting `planarEqR21Ort` yields `planarEqSubtract` over the product of radial
denominators. -/
theorem planarEqT1T2Par_mul_sub_planarEqR21Ort {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hf₁ : 1 + c₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + c₂.e * Real.cos f₂ ≠ 0) :
    (c₂.param / (1 + c₂.e * Real.cos f₂)) * planarEqT1T2Par c₁ c₂ f₁ f₂ -
        planarEqR21Ort c₁ c₂ f₁ f₂ =
      planarEqSubtract c₁ c₂ f₁ f₂ /
        ((1 + c₁.e * Real.cos f₁) * (1 + c₂.e * Real.cos f₂)) := by
  rw [eq_div_iff (mul_ne_zero hf₁ hf₂), planarEqT1T2Par_def, planarEqR21Ort_def,
    planarEqSubtract_def]
  linear_combination
    (1 + c₂.e * Real.cos f₂) *
        ((Real.cos f₁ + c₁.e) * Real.sin f₁ - Real.sin f₁ * Real.cos f₁) *
        (div_mul_cancel₀ c₁.param hf₁) +
      (1 + c₁.e * Real.cos f₁) * ((Real.cos f₁ + c₁.e) * c₂.e * Real.sin c₂.argPeri -
        Real.sin f₁ * c₂.e * Real.cos c₂.argPeri) * (div_mul_cancel₀ c₂.param hf₂)

/-- Trigonometric expansion rewriting `planarEqT1T2Par` identically as `planarEqPlanell2`. -/
theorem planarEqT1T2Par_eq_planarEqPlanell2 (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqT1T2Par c₁ c₂ f₁ f₂ = planarEqPlanell2 c₁ c₂ f₁ f₂ := by
  rw [planarEqT1T2Par_def, planarEqPlanell2_def, planarAlpha_def, planarBeta_def,
    Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]; ring

/-- Algebraic reorganization rewriting `planarEqSubtract` identically as `planarEqPlanell1`. -/
theorem planarEqSubtract_eq_planarEqPlanell1 (c₁ c₂ : ConfocalPlanarConic) (f₁ f₂ : ℝ) :
    planarEqSubtract c₁ c₂ f₁ f₂ = planarEqPlanell1 c₁ c₂ f₁ f₂ := by
  rw [planarEqSubtract_def, planarEqPlanell1_def, planarMu_def, planarDelta_def]; ring

/-- Equivalence between `(planarEqT1T2Par = 0 ∧ planarEqR21Ort = 0)` and the reduced system
`(planarEqPlanell2 = 0 ∧ planarEqPlanell1 = 0)` whenever both radial denominators are nonzero. -/
theorem planarEqT1T2Par_and_eqR21Ort_iff_planell {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hf₁ : 1 + c₁.e * Real.cos f₁ ≠ 0) (hf₂ : 1 + c₂.e * Real.cos f₂ ≠ 0) :
    (planarEqT1T2Par c₁ c₂ f₁ f₂ = 0 ∧ planarEqR21Ort c₁ c₂ f₁ f₂ = 0) ↔
      (planarEqPlanell2 c₁ c₂ f₁ f₂ = 0 ∧ planarEqPlanell1 c₁ c₂ f₁ f₂ = 0) := by
  have hcomb := planarEqT1T2Par_mul_sub_planarEqR21Ort (c₁ := c₁) (c₂ := c₂) hf₁ hf₂
  rw [planarEqT1T2Par_eq_planarEqPlanell2, planarEqSubtract_eq_planarEqPlanell1] at hcomb
  rw [planarEqT1T2Par_eq_planarEqPlanell2]
  refine ⟨fun ⟨hp2, hort⟩ ↦ ?_, fun ⟨hp2, hp1⟩ ↦ ?_⟩
  · rw [hp2, hort, mul_zero, sub_zero, eq_comm, div_eq_zero_iff] at hcomb
    exact ⟨hp2, hcomb.resolve_right (mul_ne_zero hf₁ hf₂)⟩
  · rw [hp2, hp1, mul_zero, zero_sub, zero_div, neg_eq_zero] at hcomb
    exact ⟨hp2, hcomb⟩

/-- Squared-norm identity `α(f₁)² + β(f₁)² = 1 + e₁² + 2 e₁ cos f₁`. -/
theorem planarAlpha_sq_add_planarBeta_sq (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2 =
      1 + c₁.e ^ 2 + 2 * c₁.e * Real.cos f₁ := by
  rw [planarAlpha_def, planarBeta_def, Real.sin_sub, Real.cos_sub]
  linear_combination
    (Real.cos f₁ ^ 2 + Real.sin f₁ ^ 2 + 2 * c₁.e * Real.cos f₁ + c₁.e ^ 2) *
      Real.sin_sq_add_cos_sq c₂.argPeri + Real.cos_sq_add_sin_sq f₁

/-- Strict positivity `0 < α(f₁)² + β(f₁)²` for `0 ≤ e₁ < 1`. -/
theorem planarAlpha_sq_add_planarBeta_sq_pos {c₁ : ConfocalPlanarConic}
    (c₂ : ConfocalPlanarConic) (he₀ : 0 ≤ c₁.e) (he₁ : c₁.e < 1) (f₁ : ℝ) :
    0 < planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2 := by
  rw [planarAlpha_sq_add_planarBeta_sq]
  nlinarith [Real.neg_one_le_cos f₁, sq_pos_of_pos (sub_pos.mpr he₁)]

/-- Sum-of-terms decomposition `planarFinEq = α² (δ - e₂ μ)² + β² (δ² - μ²)`. -/
theorem planarFinEq_eq_sum_form (c₁ c₂ : ConfocalPlanarConic) (f₁ : ℝ) :
    planarFinEq c₁ c₂ f₁ =
      planarAlpha c₁ c₂ f₁ ^ 2 * (planarDelta c₁ c₂ f₁ - c₂.e * planarMu c₁ c₂ f₁) ^ 2 +
        planarBeta c₁ c₂ f₁ ^ 2 * (planarDelta c₁ c₂ f₁ ^ 2 - planarMu c₁ c₂ f₁ ^ 2) := by
  rw [planarFinEq_def]; ring

/-- Unconditional elimination of `sin f₂`: `planarEqPlanell2 = 0` implies `planarEqPlanell3 = 0`
without assuming `planarBeta ≠ 0`. -/
theorem planarEqPlanell3_eq_zero_of_planarEqPlanell2 {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (h2 : planarEqPlanell2 c₁ c₂ f₁ f₂ = 0) :
    planarEqPlanell3 c₁ c₂ f₁ f₂ = 0 := by
  rw [planarEqPlanell2_def] at h2; rw [planarEqPlanell3_def]
  linear_combination
    (planarAlpha c₁ c₂ f₁ * (Real.cos f₂ + c₂.e) - planarBeta c₁ c₂ f₁ * Real.sin f₂) * h2 +
      planarBeta c₁ c₂ f₁ ^ 2 * Real.cos_sq_add_sin_sq f₂

/-- Unconditional elimination of `cos f₂`: `planarEqPlanell3 = 0` and `planarEqPlanell1 = 0`
imply `planarFinEq = 0` without assuming `planarMu ≠ 0`. -/
theorem planarFinEq_eq_zero_of_planell3_and_planell1 {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (h3 : planarEqPlanell3 c₁ c₂ f₁ f₂ = 0) (h1 : planarEqPlanell1 c₁ c₂ f₁ f₂ = 0) :
    planarFinEq c₁ c₂ f₁ = 0 := by
  rw [planarEqPlanell3_def] at h3; rw [planarEqPlanell1_def] at h1; rw [planarFinEq_def]
  linear_combination
    planarMu c₁ c₂ f₁ ^ 2 * h3 +
      ((planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2) *
          (planarDelta c₁ c₂ f₁ - planarMu c₁ c₂ f₁ * Real.cos f₂) -
        2 * c₂.e * planarAlpha c₁ c₂ f₁ ^ 2 * planarMu c₁ c₂ f₁) * h1

/-- At every non-intersection critical point of two elliptic coplanar conics with
`c₁.argPeri = 0`, `f₁` satisfies `planarFinEq c₁ c₂ f₁ = 0`. -/
theorem planarFinEq_eq_zero_of_isCriticalPoint {c₁ c₂ : ConfocalPlanarConic} {f₁ f₂ : ℝ}
    (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    (hd : ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ ≠ 0)
    (hcrit : ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂) :
    planarFinEq c₁ c₂ f₁ = 0 := by
  have hp := (planarEqT1T2Par_and_eqR21Ort_iff_planell (isElliptic_rad_pos hc₁ f₁).ne'
    (isElliptic_rad_pos hc₂ f₂).ne').mp
      ((isCriticalPoint_iff_eqT1T2Par_and_eqR21Ort hω₁ hc₁ hc₂ hd).mp hcrit)
  exact planarFinEq_eq_zero_of_planell3_and_planell1
    (planarEqPlanell3_eq_zero_of_planarEqPlanell2 hp.1) hp.2

/-! ### Degree-10 Weierstrass Polynomial and Non-Intersection Critical-Point Bound -/

/-- Set of non-intersection critical points `(u₁, u₂)` of `ConfocalPlanarConic.distSq c₁ c₂`
on `AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)`. -/
def planarNonInterCriticalSet (c₁ c₂ : ConfocalPlanarConic) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \ ConfocalPlanarConic.torusIntersections c₁ c₂

theorem planarNonInterCriticalSet_def (c₁ c₂ : ConfocalPlanarConic) :
    planarNonInterCriticalSet c₁ c₂ =
      ConfocalPlanarConic.torusCriticalPoints c₁ c₂ \
        ConfocalPlanarConic.torusIntersections c₁ c₂ := by
  rfl

@[simp]
theorem mem_planarNonInterCriticalSet_iff (c₁ c₂ : ConfocalPlanarConic)
    (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    p ∈ planarNonInterCriticalSet c₁ c₂ ↔
      ∃ f₁ f₂ : ℝ, (f₁ : AddCircle (2 * Real.pi)) = p.1 ∧
        (f₂ : AddCircle (2 * Real.pi)) = p.2 ∧
        ConfocalPlanarConic.IsCriticalPoint c₁ c₂ f₁ f₂ ∧
        ConfocalPlanarConic.distSq c₁ c₂ f₁ f₂ ≠ 0 := by
  rw [planarNonInterCriticalSet_def, Set.mem_sdiff,
    ConfocalPlanarConic.torusCriticalPoints_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f₁, f₂, hf₁, hf₂, hcrit⟩, hinter⟩
    refine ⟨f₁, f₂, hf₁, hf₂, hcrit, fun hd ↦ hinter ?_⟩
    rw [ConfocalPlanarConic.mem_torusIntersections_iff, ← hf₁, ← hf₂,
      ConfocalPlanarConic.torusPos_coe, ConfocalPlanarConic.torusPos_coe]
    exact (distSq_eq_zero_iff c₁ c₂ f₁ f₂).mp hd
  · rintro ⟨f₁, f₂, hf₁, hf₂, hcrit, hd⟩
    refine ⟨⟨f₁, f₂, hf₁, hf₂, hcrit⟩, fun hinter ↦ hd ?_⟩
    rw [ConfocalPlanarConic.mem_torusIntersections_iff, ← hf₁, ← hf₂,
      ConfocalPlanarConic.torusPos_coe, ConfocalPlanarConic.torusPos_coe] at hinter
    exact (distSq_eq_zero_iff c₁ c₂ f₁ f₂).mpr hinter

/-- Simultaneous in-plane rotation preserves `planarNonInterCriticalSet`. -/
theorem planarNonInterCriticalSet_rotate (c₁ c₂ : ConfocalPlanarConic) (θ : ℝ) :
    planarNonInterCriticalSet (planarRotate c₁ θ) (planarRotate c₂ θ) =
      planarNonInterCriticalSet c₁ c₂ := by
  ext p
  simp_rw [mem_planarNonInterCriticalSet_iff, isCriticalPoint_rotate_iff, distSq_rotate]

/-- Univariate polynomial of degree at most `10` obtained from `(1 + t²)⁵ planarFinEq c₁ c₂ f₁`
under `cos f₁ = (1 - t²) / (1 + t²)`, `sin f₁ = 2 t / (1 + t²)`. -/
def planarWeierstrassPoly (c₁ c₂ : ConfocalPlanarConic) : ℝ[X] :=
  let w : ℝ[X] := 1 + X ^ 2; let u : ℝ[X] := 1 - X ^ 2; let v : ℝ[X] := 2 * X
  let pA : ℝ[X] := C (Real.sin c₂.argPeri) * u - C (Real.cos c₂.argPeri) * v +
    C (c₁.e * Real.sin c₂.argPeri) * w
  let pB : ℝ[X] := C (Real.cos c₂.argPeri) * u + C (Real.sin c₂.argPeri) * v +
    C (c₁.e * Real.cos c₂.argPeri) * w
  let pN : ℝ[X] := C (1 + c₁.e ^ 2) * w + C (2 * c₁.e) * u
  let pM1 : ℝ[X] := C (c₁.param * c₁.e * c₂.e) * v
  let pD : ℝ[X] :=
    C (c₁.param * c₁.e) * v * w + C (c₂.param * c₂.e) * (w + C c₁.e * u) * pA
  pN * pD ^ 2 - C (2 * c₂.e) * pA ^ 2 * pD * pM1 + w * pM1 ^ 2 * (C (c₂.e ^ 2) * pA ^ 2 - pB ^ 2)

theorem planarWeierstrassPoly_def (c₁ c₂ : ConfocalPlanarConic) :
    planarWeierstrassPoly c₁ c₂ =
      let w : ℝ[X] := 1 + X ^ 2; let u : ℝ[X] := 1 - X ^ 2; let v : ℝ[X] := 2 * X
      let pA : ℝ[X] := C (Real.sin c₂.argPeri) * u - C (Real.cos c₂.argPeri) * v +
        C (c₁.e * Real.sin c₂.argPeri) * w
      let pB : ℝ[X] := C (Real.cos c₂.argPeri) * u + C (Real.sin c₂.argPeri) * v +
        C (c₁.e * Real.cos c₂.argPeri) * w
      let pN : ℝ[X] := C (1 + c₁.e ^ 2) * w + C (2 * c₁.e) * u
      let pM1 : ℝ[X] := C (c₁.param * c₁.e * c₂.e) * v
      let pD : ℝ[X] :=
        C (c₁.param * c₁.e) * v * w + C (c₂.param * c₂.e) * (w + C c₁.e * u) * pA
      pN * pD ^ 2 - C (2 * c₂.e) * pA ^ 2 * pD * pM1 +
        w * pM1 ^ 2 * (C (c₂.e ^ 2) * pA ^ 2 - pB ^ 2) := by rfl

private def wPolyA (c₁ c₂ : ConfocalPlanarConic) : ℝ[X] :=
  C (Real.sin c₂.argPeri) * (1 - X ^ 2) - C (Real.cos c₂.argPeri) * (2 * X) +
    C (c₁.e * Real.sin c₂.argPeri) * (1 + X ^ 2)

private def wPolyB (c₁ c₂ : ConfocalPlanarConic) : ℝ[X] :=
  C (Real.cos c₂.argPeri) * (1 - X ^ 2) + C (Real.sin c₂.argPeri) * (2 * X) +
    C (c₁.e * Real.cos c₂.argPeri) * (1 + X ^ 2)

private def wPolyM (c₁ c₂ : ConfocalPlanarConic) : ℝ[X] :=
  C (c₁.param * c₁.e * c₂.e) * (2 * X) * (1 + X ^ 2)

private def wPolyD (c₁ c₂ : ConfocalPlanarConic) : ℝ[X] :=
  C (c₁.param * c₁.e) * (2 * X) * (1 + X ^ 2) +
    C (c₂.param * c₂.e) * ((1 + X ^ 2) + C c₁.e * (1 - X ^ 2)) * wPolyA c₁ c₂

private lemma deg_add {p q : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n := (natDegree_add_le p q).trans (max_le hp hq)

private lemma deg_sub {p q : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n := (natDegree_sub_le p q).trans (max_le hp hq)

private lemma deg_C_mul {p : ℝ[X]} {n : ℕ} (r : ℝ) (hp : p.natDegree ≤ n) :
    (C r * p).natDegree ≤ n := (natDegree_C_mul_le r p).trans hp

private lemma deg_mul {p q : ℝ[X]} {a b : ℕ} (n : ℕ) (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) (h : a + b ≤ n) : (p * q).natDegree ≤ n :=
  natDegree_mul_le.trans ((Nat.add_le_add hp hq).trans h)

private lemma deg_sq {p : ℝ[X]} {a : ℕ} (n : ℕ) (hp : p.natDegree ≤ a) (h : 2 * a ≤ n) :
    (p ^ 2).natDegree ≤ n := natDegree_pow_le.trans ((Nat.mul_le_mul_left 2 hp).trans h)

/-- The univariate polynomial `planarWeierstrassPoly c₁ c₂` has degree at most `10`. -/
theorem planarWeierstrassPoly_natDegree_le_ten (c₁ c₂ : ConfocalPlanarConic) :
    (planarWeierstrassPoly c₁ c₂).natDegree ≤ 10 := by
  rw [planarWeierstrassPoly_def]; dsimp only
  have hw : ((1 : ℝ[X]) + X ^ 2).natDegree ≤ 2 := deg_add (by simp) (by simp)
  have hu : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 := deg_sub (by simp) (by simp)
  have hv : ((2 : ℝ[X]) * X).natDegree ≤ 1 :=
    deg_mul 1 (a := 0) (b := 1) (by simp) (by simp) le_rfl
  have hpA := deg_add (deg_sub (deg_C_mul (Real.sin c₂.argPeri) hu)
      (deg_C_mul (Real.cos c₂.argPeri) (hv.trans (by omega))))
    (deg_C_mul (c₁.e * Real.sin c₂.argPeri) hw)
  have hpB := deg_add (deg_add (deg_C_mul (Real.cos c₂.argPeri) hu)
      (deg_C_mul (Real.sin c₂.argPeri) (hv.trans (by omega))))
    (deg_C_mul (c₁.e * Real.cos c₂.argPeri) hw)
  have hpN := deg_add (deg_C_mul (1 + c₁.e ^ 2) hw) (deg_C_mul (2 * c₁.e) hu)
  have hpM1 := deg_C_mul (c₁.param * c₁.e * c₂.e) hv
  have hpD := deg_add (deg_mul 4 (deg_C_mul (c₁.param * c₁.e) hv) hw (by omega))
    (deg_mul 4 (deg_C_mul (c₂.param * c₂.e) (deg_add hw (deg_C_mul c₁.e hu))) hpA (by omega))
  exact deg_add
    (deg_sub (deg_mul 10 hpN (deg_sq 8 hpD (by omega)) (by omega))
      (deg_mul 10 (deg_mul 8 (deg_C_mul (2 * c₂.e) (deg_sq 4 hpA (by omega))) hpD (by omega))
        hpM1 (by omega)))
    (deg_mul 10 (deg_mul 4 hw (deg_sq 2 hpM1 (by omega)) (by omega))
      (deg_sub (deg_C_mul (c₂.e ^ 2) (deg_sq 4 hpA (by omega))) (deg_sq 4 hpB (by omega)))
      (by omega))

private lemma eval_wPoly_helpers (c₁ c₂ : ConfocalPlanarConic) (f₁ t : ℝ)
    (hcos : Real.cos f₁ = (1 - t ^ 2) / (1 + t ^ 2))
    (hsin : Real.sin f₁ = 2 * t / (1 + t ^ 2)) :
    (wPolyA c₁ c₂).eval t = (1 + t ^ 2) * planarAlpha c₁ c₂ f₁ ∧
      (wPolyB c₁ c₂).eval t = (1 + t ^ 2) * planarBeta c₁ c₂ f₁ ∧
      (wPolyM c₁ c₂).eval t = (1 + t ^ 2) ^ 2 * planarMu c₁ c₂ f₁ ∧
      (wPolyD c₁ c₂).eval t = (1 + t ^ 2) ^ 2 * planarDelta c₁ c₂ f₁ := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [wPolyA]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    rw [planarAlpha_def, Real.sin_sub, hcos, hsin]; field_simp [ht]
  · dsimp only [wPolyB]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    rw [planarBeta_def, Real.cos_sub, hcos, hsin]; field_simp [ht]
  · dsimp only [wPolyM]
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    rw [planarMu_def, hsin]; field_simp [ht]
  · dsimp only [wPolyD, wPolyA]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    rw [planarDelta_def, hcos, hsin]; field_simp [ht]

/-- Rational Weierstrass clearing identity: whenever `cos f₁ = (1 - t²) / (1 + t²)` and
`sin f₁ = 2 t / (1 + t²)`, evaluating `planarWeierstrassPoly c₁ c₂` at `t` equals
`(1 + t²)⁵ planarFinEq c₁ c₂ f₁`. -/
theorem eval_planarWeierstrassPoly (c₁ c₂ : ConfocalPlanarConic) (f₁ t : ℝ)
    (hcos : Real.cos f₁ = (1 - t ^ 2) / (1 + t ^ 2))
    (hsin : Real.sin f₁ = 2 * t / (1 + t ^ 2)) :
    (planarWeierstrassPoly c₁ c₂).eval t = (1 + t ^ 2) ^ 5 * planarFinEq c₁ c₂ f₁ := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  rcases eval_wPoly_helpers c₁ c₂ f₁ t hcos hsin with ⟨hA, hB, -, hD⟩
  have hN : (1 + c₁.e ^ 2) * (1 + t ^ 2) + 2 * c₁.e * (1 - t ^ 2) =
      (1 + t ^ 2) * (planarAlpha c₁ c₂ f₁ ^ 2 + planarBeta c₁ c₂ f₁ ^ 2) := by
    rw [planarAlpha_sq_add_planarBeta_sq, hcos]; field_simp [ht]
  have hM1 : c₁.param * c₁.e * c₂.e * (2 * t) = (1 + t ^ 2) * planarMu c₁ c₂ f₁ := by
    rw [planarMu_def, hsin]; field_simp [ht]
  have hPeval : (planarWeierstrassPoly c₁ c₂).eval t =
      ((1 + c₁.e ^ 2) * (1 + t ^ 2) + 2 * c₁.e * (1 - t ^ 2)) * (wPolyD c₁ c₂).eval t ^ 2 -
        2 * c₂.e * (wPolyA c₁ c₂).eval t ^ 2 * (wPolyD c₁ c₂).eval t *
          (c₁.param * c₁.e * c₂.e * (2 * t)) +
        (1 + t ^ 2) * (c₁.param * c₁.e * c₂.e * (2 * t)) ^ 2 *
          (c₂.e ^ 2 * (wPolyA c₁ c₂).eval t ^ 2 - (wPolyB c₁ c₂).eval t ^ 2) := by
    rw [planarWeierstrassPoly_def]; dsimp only [wPolyD, wPolyA, wPolyB]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
  rw [hPeval, hN, hA, hB, hM1, hD, planarFinEq_def]; ring

/-- For elliptic coplanar conics with `0 < c₂.e` and `sin c₂.argPeri ≠ 0`,
`planarWeierstrassPoly c₁ c₂` is nonzero because its value at `t = 0` (`f₁ = 0`) is positive. -/
theorem planarWeierstrassPoly_ne_zero {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic) (he₂ : 0 < c₂.e)
    (hsinω : Real.sin c₂.argPeri ≠ 0) :
    planarWeierstrassPoly c₁ c₂ ≠ 0 := by
  intro h0
  have hev := eval_planarWeierstrassPoly c₁ c₂ 0 0 (by simp) (by simp)
  rw [h0, eval_zero] at hev
  have hf0 : planarFinEq c₁ c₂ 0 =
      (1 + c₁.e) ^ 6 * c₂.param ^ 2 * c₂.e ^ 2 * Real.sin c₂.argPeri ^ 2 := by
    have hnorm := planarAlpha_sq_add_planarBeta_sq c₁ c₂ 0
    rw [Real.cos_zero, mul_one] at hnorm
    rw [planarFinEq_def, hnorm, planarMu_def, planarDelta_def, Real.sin_zero, Real.cos_zero]; ring
  rw [hf0] at hev
  have he1 : 0 < 1 + c₁.e := by linarith [isElliptic_e_nonneg hc₁]
  have hp2 : 0 < c₂.param := hc₂.isNondegenerate.param_pos
  have hsq : 0 < Real.sin c₂.argPeri ^ 2 := sq_pos_of_ne_zero hsinω
  have hpos : 0 < (1 + (0 : ℝ) ^ 2) ^ 5 *
      ((1 + c₁.e) ^ 6 * c₂.param ^ 2 * c₂.e ^ 2 * Real.sin c₂.argPeri ^ 2) := by positivity
  linarith

private def circleCos (u : AddCircle (2 * Real.pi)) : ℝ := (AddCircle.toCircle u : ℂ).re
private def circleSin (u : AddCircle (2 * Real.pi)) : ℝ := (AddCircle.toCircle u : ℂ).im

private lemma circleCos_coe (f : ℝ) : circleCos (f : AddCircle (2 * Real.pi)) = Real.cos f := by
  rw [circleCos, AddCircle.re_toCircle_coe, div_self Real.two_pi_pos.ne', one_mul]

private lemma circleSin_coe (f : ℝ) : circleSin (f : AddCircle (2 * Real.pi)) = Real.sin f := by
  rw [circleSin, AddCircle.im_toCircle_coe, div_self Real.two_pi_pos.ne', one_mul]

private lemma addCircle_coe_eq_of_cos_sin_eq {a b : ℝ}
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) := by
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  ext : 1; apply Complex.ext
  · simp only [AddCircle.re_toCircle_coe, div_self Real.two_pi_pos.ne', one_mul, hc]
  · simp only [AddCircle.im_toCircle_coe, div_self Real.two_pi_pos.ne', one_mul, hs]

private def angleOfCosSin (x y : ℝ) : AddCircle (2 * Real.pi) :=
  if 0 ≤ y then ((Real.arccos x : ℝ) : AddCircle (2 * Real.pi))
  else ((-Real.arccos x : ℝ) : AddCircle (2 * Real.pi))

private lemma angleOfCosSin_cos_sin (f : ℝ) :
    angleOfCosSin (Real.cos f) (Real.sin f) = (f : AddCircle (2 * Real.pi)) := by
  dsimp only [angleOfCosSin]
  have hcos := Real.cos_arccos (Real.neg_one_le_cos f) (Real.cos_le_one f)
  have hsin_abs : Real.sin (Real.arccos (Real.cos f)) = |Real.sin f| := by
    rw [Real.sin_arccos]
    have hsq : 1 - Real.cos f ^ 2 = Real.sin f ^ 2 := by
      linear_combination -(Real.cos_sq_add_sin_sq f)
    rw [hsq, Real.sqrt_sq_eq_abs]
  split_ifs with hy
  · exact addCircle_coe_eq_of_cos_sin_eq hcos (hsin_abs.trans (abs_of_nonneg hy))
  · push Not at hy
    refine addCircle_coe_eq_of_cos_sin_eq (by rw [Real.cos_neg, hcos]) ?_
    rw [Real.sin_neg, hsin_abs, abs_of_neg hy, neg_neg]

private lemma sin_eq_sqrt_or_neg_sqrt {f x : ℝ} (hc : Real.cos f = x) :
    Real.sin f = Real.sqrt (1 - x ^ 2) ∨ Real.sin f = -Real.sqrt (1 - x ^ 2) := by
  have hnn : 0 ≤ 1 - x ^ 2 := by
    rw [← hc]; linarith [sq_nonneg (Real.sin f), Real.cos_sq_add_sin_sq f]
  have hsq : Real.sin f ^ 2 = Real.sqrt (1 - x ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hnn, ← hc]; linear_combination Real.cos_sq_add_sin_sq f
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma cos_eq_one_or_neg_one {f : ℝ} (hs : Real.sin f = 0) :
    Real.cos f = 1 ∨ Real.cos f = -1 := by
  have hcs := Real.cos_sq_add_sin_sq f; rw [hs] at hcs
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : Real.cos f ^ 2 = 1 ^ 2)

private lemma card_pair_le_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)

private lemma weierstrass_cos_sin {f : ℝ} (hc1 : 1 + Real.cos f ≠ 0) :
    let t := Real.sin f / (1 + Real.cos f)
    Real.cos f = (1 - t ^ 2) / (1 + t ^ 2) ∧ Real.sin f = 2 * t / (1 + t ^ 2) := by
  intro t
  have ht_den : 1 + t ^ 2 ≠ 0 := by positivity
  have hts : t * (1 + Real.cos f) = Real.sin f := div_mul_cancel₀ _ hc1
  have ht2 : t ^ 2 * (1 + Real.cos f) ^ 2 = 1 - Real.cos f ^ 2 := by
    rw [← mul_pow, hts]; linear_combination Real.cos_sq_add_sin_sq f
  refine ⟨(eq_div_iff ht_den).mpr ?_, (eq_div_iff ht_den).mpr ?_⟩
  · exact mul_right_cancel₀ (pow_ne_zero 2 hc1) (by linear_combination (Real.cos f + 1) * ht2)
  · exact mul_right_cancel₀ (pow_ne_zero 2 hc1)
      (by linear_combination Real.sin f * ht2 - 2 * (1 + Real.cos f) * hts)

private lemma dvd_sq_planarWeierstrassPoly_of_degenerate (c₁ c₂ : ConfocalPlanarConic) (t : ℝ)
    (hB : (wPolyB c₁ c₂).eval t = 0)
    (hD : (wPolyD c₁ c₂ - C c₂.e * wPolyM c₁ c₂).eval t = 0) :
    (X - C t) ^ 2 ∣ planarWeierstrassPoly c₁ c₂ := by
  set w : ℝ[X] := 1 + X ^ 2
  have hmul : w * planarWeierstrassPoly c₁ c₂ =
      wPolyA c₁ c₂ ^ 2 * (wPolyD c₁ c₂ - C c₂.e * wPolyM c₁ c₂) ^ 2 +
        wPolyB c₁ c₂ ^ 2 * (wPolyD c₁ c₂ ^ 2 - wPolyM c₁ c₂ ^ 2) := by
    rw [planarWeierstrassPoly_def]; dsimp only [wPolyA, wPolyB, wPolyM, wPolyD, w]
    have hcs : C (Real.sin c₂.argPeri) ^ 2 + C (Real.cos c₂.argPeri) ^ 2 = (1 : ℝ[X]) := by
      rw [← map_pow, ← map_pow, ← map_add, Real.sin_sq_add_cos_sq, map_one]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
    set pD : ℝ[X] := C c₁.param * C c₁.e * (2 * X) * (1 + X ^ 2) +
      C c₂.param * C c₂.e * ((1 + X ^ 2) + C c₁.e * (1 - X ^ 2)) *
        (C (Real.sin c₂.argPeri) * (1 - X ^ 2) - C (Real.cos c₂.argPeri) * (2 * X) +
          C c₁.e * C (Real.sin c₂.argPeri) * (1 + X ^ 2))
    linear_combination -pD ^ 2 * ((1 - X ^ 2) ^ 2 + (2 * X) ^ 2 + C c₁.e ^ 2 * (1 + X ^ 2) ^ 2 +
      2 * C c₁.e * (1 - X ^ 2) * (1 + X ^ 2)) * hcs
  have hdvdMul : (X - C t) ^ 2 ∣ w * planarWeierstrassPoly c₁ c₂ := by
    rw [hmul]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hD) 2) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hB) 2) _)
  have hcop : IsCoprime (X - C t) w := by
    have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    refine ⟨-C (1 + t ^ 2)⁻¹ * (X + C t), C (1 + t ^ 2)⁻¹, ?_⟩
    dsimp only [w]
    have hmul' :
        (-C (1 + t ^ 2)⁻¹ * (X + C t)) * (X - C t) + C (1 + t ^ 2)⁻¹ * (1 + X ^ 2) =
          C ((1 + t ^ 2)⁻¹ * (1 + t ^ 2)) := by
      simp only [map_mul, map_add, map_one, map_pow]
      ring
    rw [hmul', inv_mul_cancel₀ ht, map_one]
  exact hcop.pow_left.dvd_of_dvd_mul_left hdvdMul

private lemma nonCoaxial_nonInter_bound {c₁ c₂ : ConfocalPlanarConic}
    (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    (he₁ : 0 < c₁.e) (he₂ : 0 < c₂.e) (hsinω : Real.sin c₂.argPeri ≠ 0) :
    (planarNonInterCriticalSet c₁ c₂).Finite ∧
      (planarNonInterCriticalSet c₁ c₂).ncard ≤ 10 := by
  classical
  set P := planarWeierstrassPoly c₁ c₂
  have hP : P ≠ 0 := planarWeierstrassPoly_ne_zero hc₁ hc₂ he₂ hsinω
  let fiber : ℝ → Finset (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := fun t ↦
    let x₁ := (1 - t ^ 2) / (1 + t ^ 2)
    let y₁ := 2 * t / (1 + t ^ 2)
    let u₁ := angleOfCosSin x₁ y₁
    if (wPolyB c₁ c₂).eval t = 0 ∧ (wPolyD c₁ c₂ - C c₂.e * wPolyM c₁ c₂).eval t = 0 then
      {(u₁, angleOfCosSin (-c₂.e) (Real.sqrt (1 - c₂.e ^ 2))),
       (u₁, angleOfCosSin (-c₂.e) (-Real.sqrt (1 - c₂.e ^ 2)))}
    else
      let αt := (wPolyA c₁ c₂).eval t / (1 + t ^ 2)
      let βt := (wPolyB c₁ c₂).eval t / (1 + t ^ 2)
      let μt := c₁.param * c₁.e * c₂.e * y₁
      let δt := (wPolyD c₁ c₂).eval t / (1 + t ^ 2) ^ 2
      let x₂ := -δt / μt
      {(u₁, angleOfCosSin x₂ (-αt * (x₂ + c₂.e) / βt))}
  let S := P.roots.toFinset.biUnion fiber
  have hsub : planarNonInterCriticalSet c₁ c₂ ⊆ (S : Set _) := by
    intro p hp
    rw [mem_planarNonInterCriticalSet_iff] at hp
    rcases hp with ⟨f₁, f₂, hu₁, hu₂, hcrit, hd⟩
    have hden₁ := (isElliptic_rad_pos hc₁ f₁).ne'; have hden₂ := (isElliptic_rad_pos hc₂ f₂).ne'
    rcases (planarEqT1T2Par_and_eqR21Ort_iff_planell hden₁ hden₂).mp
      ((isCriticalPoint_iff_eqT1T2Par_and_eqR21Ort hω₁ hc₁ hc₂ hd).mp hcrit) with ⟨hp2, hp1⟩
    have hfin := planarFinEq_eq_zero_of_planell3_and_planell1
      (planarEqPlanell3_eq_zero_of_planarEqPlanell2 hp2) hp1
    have hsin₁ : Real.sin f₁ ≠ 0 := fun hs0 ↦ by
      have hδ0 : planarDelta c₁ c₂ f₁ = 0 := by
        rw [planarEqPlanell1_def, planarMu_def, hs0, mul_zero, zero_mul, zero_add] at hp1
        exact hp1
      rw [planarDelta_def, hs0] at hδ0
      have hcf_sq : Real.cos f₁ ^ 2 = 1 := by
        linear_combination Real.cos_sq_add_sin_sq f₁ - Real.sin f₁ * hs0
      have hcf_ne : Real.cos f₁ + c₁.e ≠ 0 := fun hce ↦ by
        nlinarith [hcf_sq, isElliptic_e_nonneg hc₁, isElliptic_e_lt_one hc₁]
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hc₂.isNondegenerate.param_pos.ne' he₂.ne') hden₁) hcf_ne) hsinω)
          (by linear_combination hδ0)
    have hc1_pos : 1 + Real.cos f₁ ≠ 0 := fun hc0 ↦ hsin₁ <| sq_eq_zero_iff.mp <| by
      linear_combination Real.cos_sq_add_sin_sq f₁ - (Real.cos f₁ - 1) * hc0
    set t := Real.sin f₁ / (1 + Real.cos f₁)
    have ht_den : 1 + t ^ 2 ≠ 0 := by positivity
    rcases weierstrass_cos_sin hc1_pos with ⟨hcos_t, hsin_t⟩
    rcases eval_wPoly_helpers c₁ c₂ f₁ t hcos_t hsin_t with ⟨hpA_ev, hpB_ev, hpM_ev, hpD_ev⟩
    have ht_root : t ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def,
        eval_planarWeierstrassPoly c₁ c₂ f₁ t hcos_t hsin_t, hfin, mul_zero]
    rw [Finset.mem_coe, Finset.mem_biUnion]; refine ⟨t, ht_root, ?_⟩
    have hu1_eq : p.1 = angleOfCosSin ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) := by
      rw [← hcos_t, ← hsin_t, angleOfCosSin_cos_sin, hu₁]
    have hdeg_of_β0 : planarBeta c₁ c₂ f₁ = 0 → Real.cos f₂ = -c₂.e ∧
        ((wPolyB c₁ c₂).eval t = 0 ∧ (wPolyD c₁ c₂ - C c₂.e * wPolyM c₁ c₂).eval t = 0) := by
      intro hβ0
      have hα_ne : planarAlpha c₁ c₂ f₁ ≠ 0 := fun hα0 ↦ by
        have hpos := planarAlpha_sq_add_planarBeta_sq_pos c₂
          (isElliptic_e_nonneg hc₁) (isElliptic_e_lt_one hc₁) f₁
        rw [hα0, hβ0] at hpos; norm_num at hpos
      have hp2' := hp2; rw [planarEqPlanell2_def, hβ0, zero_mul, add_zero] at hp2'
      have hfac : planarAlpha c₁ c₂ f₁ * (Real.cos f₂ + c₂.e) = 0 := by linear_combination hp2'
      have hcf2 : Real.cos f₂ = -c₂.e := by
        linarith [(mul_eq_zero.mp hfac).resolve_left hα_ne]
      have hp1' := hp1; rw [planarEqPlanell1_def, hcf2] at hp1'
      refine ⟨hcf2, by rw [hpB_ev, hβ0, mul_zero], ?_⟩
      rw [eval_sub, eval_mul, eval_C, hpD_ev, hpM_ev]
      linear_combination (1 + t ^ 2) ^ 2 * hp1'
    dsimp only [fiber]; split_ifs with hdeg
    · have hcf2 :=
        (hdeg_of_β0 ((mul_eq_zero.mp (hpB_ev.symm.trans hdeg.1)).resolve_left ht_den)).1
      have hp_eta : p = (p.1, p.2) := Prod.mk.eta.symm
      rw [hp_eta, ← hu₂, ← angleOfCosSin_cos_sin f₂, hcf2, hu1_eq]
      rcases sin_eq_sqrt_or_neg_sqrt hcf2 with hs | hs <;> simp [hs]
    · have hβ_ne : planarBeta c₁ c₂ f₁ ≠ 0 := fun hβ0 ↦ hdeg (hdeg_of_β0 hβ0).2
      have hμ_ne : planarMu c₁ c₂ f₁ ≠ 0 := by
        rw [planarMu_def]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁.isNondegenerate.param_pos.ne' he₁.ne')
          he₂.ne') hsin₁
      have hα_eq : (wPolyA c₁ c₂).eval t / (1 + t ^ 2) = planarAlpha c₁ c₂ f₁ := by
        rw [hpA_ev, mul_div_cancel_left₀ _ ht_den]
      have hβ_eq : (wPolyB c₁ c₂).eval t / (1 + t ^ 2) = planarBeta c₁ c₂ f₁ := by
        rw [hpB_ev, mul_div_cancel_left₀ _ ht_den]
      have hδ_eq : (wPolyD c₁ c₂).eval t / (1 + t ^ 2) ^ 2 = planarDelta c₁ c₂ f₁ := by
        rw [hpD_ev, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht_den)]
      have hμ_eq : c₁.param * c₁.e * c₂.e * (2 * t / (1 + t ^ 2)) = planarMu c₁ c₂ f₁ := by
        rw [← hsin_t, planarMu_def]
      have hcf2 : Real.cos f₂ = -planarDelta c₁ c₂ f₁ / planarMu c₁ c₂ f₁ := by
        rw [planarEqPlanell1_def] at hp1; field_simp [hμ_ne]; linarith
      have hsf2 : Real.sin f₂ =
          -planarAlpha c₁ c₂ f₁ * (Real.cos f₂ + c₂.e) / planarBeta c₁ c₂ f₁ := by
        rw [planarEqPlanell2_def] at hp2; field_simp [hβ_ne]; linarith
      simp only [Finset.mem_singleton, hα_eq, hβ_eq, hδ_eq, hμ_eq, ← hcf2, ← hsf2,
        angleOfCosSin_cos_sin, hu₂, ← hu1_eq, Prod.mk.eta]
  have hcard : S.card ≤ 10 := by
    calc
      S.card ≤ ∑ t ∈ P.roots.toFinset, (fiber t).card := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ P.roots.toFinset, P.rootMultiplicity t := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Multiset.mem_toFinset, mem_roots hP] at ht
        dsimp only [fiber]; split_ifs with hdeg
        · exact (card_pair_le_two _ _).trans ((le_rootMultiplicity_iff hP).mpr
            (dvd_sq_planarWeierstrassPoly_of_degenerate c₁ c₂ t hdeg.1 hdeg.2))
        · have hmult := (rootMultiplicity_pos hP).mpr ht; simp; omega
      _ ≤ P.natDegree := Polynomial.sum_rootMultiplicity_le_natDegree P _
      _ ≤ 10 := planarWeierstrassPoly_natDegree_le_ten c₁ c₂
  exact ⟨S.finite_toSet.subset hsub,
    (Set.ncard_le_ncard hsub S.finite_toSet).trans ((Set.ncard_coe_finset S).trans_le hcard)⟩

private lemma coaxial_nonInter_bound {c₁ c₂ : ConfocalPlanarConic}
    (hω₁ : c₁.argPeri = 0) (hc₁ : c₁.IsElliptic) (hc₂ : c₂.IsElliptic)
    (he₁ : 0 < c₁.e) (he₂ : 0 < c₂.e)
    (hne : c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec)
    (hsinω : Real.sin c₂.argPeri = 0) :
    (planarNonInterCriticalSet c₁ c₂).Finite ∧
      (planarNonInterCriticalSet c₁ c₂).ncard ≤ 10 := by
  classical
  set s := Real.cos c₂.argPeri
  have hs_sq : s ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq c₂.argPeri; rw [hsinω] at hcs; dsimp only [s]; linarith
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs_sq, one_pow])
  set μ₀ := c₁.param * c₁.e * c₂.e
  have hμ₀_pos : 0 < μ₀ := mul_pos (mul_pos hc₁.isNondegenerate.param_pos he₁) he₂
  set pδ₀ : ℝ[X] := C (c₁.param * c₁.e) - C (s * c₂.param * c₂.e) * (1 + C c₁.e * X)
  set P_coax : ℝ[X] := (C (1 + c₁.e ^ 2) + C (2 * c₁.e) * X) * pδ₀ ^ 2 -
    C (2 * c₂.e * μ₀) * (1 - X ^ 2) * pδ₀ +
    C (μ₀ ^ 2) * (C (c₂.e ^ 2) * (1 - X ^ 2) - (X + C c₁.e) ^ 2)
  have hP_sum : P_coax =
      (1 - X ^ 2) * (pδ₀ - C (c₂.e * μ₀)) ^ 2 + (X + C c₁.e) ^ 2 * (pδ₀ ^ 2 - C (μ₀ ^ 2)) := by
    dsimp only [P_coax]; simp only [map_add, map_mul, map_pow, map_one, map_ofNat]; ring
  have hP_deg : P_coax.natDegree ≤ 3 := by
    have hpδ₀ : pδ₀.natDegree ≤ 1 := deg_sub ((natDegree_C _).trans_le (Nat.zero_le 1))
      (deg_C_mul (s * c₂.param * c₂.e) (deg_add (by simp) (deg_C_mul c₁.e (by simp))))
    have hu : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 := deg_sub (by simp) (by simp)
    exact deg_add
      (deg_sub
        (deg_mul 3 (deg_add ((natDegree_C _).trans_le (Nat.zero_le 1))
          (deg_C_mul (2 * c₁.e) (by simp))) (deg_sq 2 hpδ₀ (by omega)) (by omega))
        (deg_mul 3 (deg_C_mul (2 * c₂.e * μ₀) hu) hpδ₀ (by omega)))
      (deg_C_mul (μ₀ ^ 2) (deg_sub (deg_C_mul (c₂.e ^ 2) (hu.trans (by omega)))
        (deg_sq 3 (deg_add (by simp) ((natDegree_C _).trans_le (Nat.zero_le 1))) (by omega))))
  have hP_ne : P_coax ≠ 0 := by
    by_cases hrel : c₁.e * c₂.param - s * c₂.e * c₁.param ≠ 0
    · intro h0
      have hd3 : P_coax.eval 2 - 3 * P_coax.eval 1 + 3 * P_coax.eval 0 - P_coax.eval (-1) =
          12 * c₁.e ^ 2 * c₂.e ^ 2 * c₂.param * (c₁.e * c₂.param - s * c₂.e * c₁.param) := by
        dsimp only [P_coax, pδ₀, μ₀]
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        linear_combination 12 * c₁.e ^ 3 * c₂.e ^ 2 * c₂.param ^ 2 * hs_sq
      rw [h0] at hd3; simp only [eval_zero, mul_zero, sub_zero, add_zero] at hd3
      have hfac : 12 * c₁.e ^ 2 * c₂.e ^ 2 * c₂.param ≠ 0 := by
        have hp2 := hc₂.isNondegenerate.param_pos; positivity
      exact hrel ((mul_eq_zero.mp hd3.symm).resolve_left hfac)
    · push Not at hrel
      have hs1 : s = 1 := hs_cases.resolve_right fun hsm1 ↦ by
        rw [hsm1] at hrel
        nlinarith [hc₁.isNondegenerate.param_pos, hc₂.isNondegenerate.param_pos]
      have he_ne : c₁.e ≠ c₂.e := fun he_eq ↦ by
        rcases hne with hp_ne | hv_ne
        · apply hp_ne; rw [hs1, he_eq, one_mul] at hrel; nlinarith
        · apply hv_ne; ext i; fin_cases i
          · simp [hω₁, hs1, s, he_eq]
          · simp [hω₁, hsinω]
      intro h0
      have hev : P_coax.eval (-c₁.e) = 0 := by rw [h0, eval_zero]
      rw [hP_sum] at hev
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
        neg_add_cancel, zero_pow two_ne_zero, zero_mul, add_zero] at hev
      have hd_ev : pδ₀.eval (-c₁.e) = c₁.param * c₁.e - s * c₂.param * c₂.e * (1 - c₁.e ^ 2) := by
        dsimp only [pδ₀]; simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one]; ring
      rw [hd_ev] at hev
      have hdiff_ne : c₁.param * c₁.e - s * c₂.param * c₂.e * (1 - c₁.e ^ 2) - c₂.e * μ₀ ≠ 0 := by
        intro hdz
        have hmul_e : c₁.param * (c₁.e ^ 2 - c₂.e ^ 2) = 0 := by
          dsimp only [μ₀] at hdz; rw [hs1, one_mul] at hrel hdz
          linear_combination c₁.e * hdz + c₂.e * (1 - c₁.e ^ 2) * hrel
        have hsq_eq : c₁.e ^ 2 = c₂.e ^ 2 := by
          linarith [(mul_eq_zero.mp hmul_e).resolve_left hc₁.isNondegenerate.param_pos.ne']
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq).elim he_ne fun hneg ↦ by linarith
      have h1_e : 0 < 1 - (-c₁.e) ^ 2 := by
        nlinarith [isElliptic_e_nonneg hc₁, isElliptic_e_lt_one hc₁]
      linarith [mul_pos h1_e (sq_pos_of_ne_zero hdiff_ne)]
  let ax1 : Finset (AddCircle (2 * Real.pi)) := {angleOfCosSin 1 0, angleOfCosSin (-1) 0}
  let axialSet : Finset (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := ax1 ×ˢ ax1
  let coaxFiber : ℝ → Finset (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := fun x ↦
    let y₁ := Real.sqrt (1 - x ^ 2)
    let u₁p := angleOfCosSin x y₁; let u₁m := angleOfCosSin x (-y₁)
    if x = -c₁.e ∧ (pδ₀ - C (c₂.e * μ₀)).eval x = 0 then
      let y₂ := Real.sqrt (1 - c₂.e ^ 2)
      ({u₁p, u₁m} : Finset _) ×ˢ
        ({angleOfCosSin (-c₂.e) y₂, angleOfCosSin (-c₂.e) (-y₂)} : Finset _)
    else
      let x₂ := -pδ₀.eval x / μ₀; let y₂ := y₁ * (x₂ + c₂.e) / (x + c₁.e)
      {(u₁p, angleOfCosSin x₂ y₂), (u₁m, angleOfCosSin x₂ (-y₂))}
  let S := axialSet ∪ P_coax.roots.toFinset.biUnion coaxFiber
  have hsub : planarNonInterCriticalSet c₁ c₂ ⊆ (S : Set _) := by
    intro p hp
    rw [mem_planarNonInterCriticalSet_iff] at hp
    rcases hp with ⟨f₁, f₂, hu₁, hu₂, hcrit, hd⟩
    rcases (planarEqT1T2Par_and_eqR21Ort_iff_planell (isElliptic_rad_pos hc₁ f₁).ne'
      (isElliptic_rad_pos hc₂ f₂).ne').mp
      ((isCriticalPoint_iff_eqT1T2Par_and_eqR21Ort hω₁ hc₁ hc₂ hd).mp hcrit) with ⟨hp2, hp1⟩
    have hα_coax : planarAlpha c₁ c₂ f₁ = -s * Real.sin f₁ := by
      rw [planarAlpha_def, Real.sin_sub, hsinω]; dsimp only [s]; ring
    have hβ_coax : planarBeta c₁ c₂ f₁ = s * (Real.cos f₁ + c₁.e) := by
      rw [planarBeta_def, Real.cos_sub, hsinω]; dsimp only [s]; ring
    have hδ_coax : planarDelta c₁ c₂ f₁ = Real.sin f₁ * pδ₀.eval (Real.cos f₁) := by
      rw [planarDelta_def, hsinω]; dsimp only [pδ₀, s]
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one]; ring
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hsin₁ : Real.sin f₁ = 0
    · left
      have hcf₁ := cos_eq_one_or_neg_one hsin₁
      have hcs₁ := Real.cos_sq_add_sin_sq f₁; rw [hsin₁] at hcs₁
      have hβ_ne : planarBeta c₁ c₂ f₁ ≠ 0 := fun hz ↦ by
        rw [hβ_coax] at hz
        rcases mul_eq_zero.mp hz with hs0 | hce0
        · nlinarith [hs_sq]
        · nlinarith [isElliptic_e_nonneg hc₁, isElliptic_e_lt_one hc₁]
      have hβs : planarBeta c₁ c₂ f₁ * Real.sin f₂ = 0 := by
        rw [planarEqPlanell2_def, hα_coax, hsin₁] at hp2; linarith
      have hsin₂ : Real.sin f₂ = 0 := (mul_eq_zero.mp hβs).resolve_left hβ_ne
      rw [Finset.mem_product]; refine ⟨?_, ?_⟩
      · rw [← hu₁, ← angleOfCosSin_cos_sin f₁, hsin₁]
        rcases hcf₁ with hc | hc <;> simp [ax1, hc]
      · rw [← hu₂, ← angleOfCosSin_cos_sin f₂, hsin₂]
        rcases cos_eq_one_or_neg_one hsin₂ with hc | hc <;> simp [ax1, hc]
    · right
      have hfin := planarFinEq_eq_zero_of_planell3_and_planell1
        (planarEqPlanell3_eq_zero_of_planarEqPlanell2 hp2) hp1
      set x := Real.cos f₁
      have hP_ev : planarFinEq c₁ c₂ f₁ = Real.sin f₁ ^ 2 * P_coax.eval x := by
        rw [planarFinEq_eq_sum_form, hP_sum, hα_coax, hβ_coax, hδ_coax, planarMu_def]
        dsimp only [μ₀, x]
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        have hsin_sq : 1 - Real.cos f₁ ^ 2 = Real.sin f₁ ^ 2 := by
          linear_combination -(Real.cos_sq_add_sin_sq f₁)
        have hs1 : (-s * Real.sin f₁) ^ 2 = Real.sin f₁ ^ 2 := by
          linear_combination Real.sin f₁ ^ 2 * hs_sq
        have hs2 : (s * (Real.cos f₁ + c₁.e)) ^ 2 = (Real.cos f₁ + c₁.e) ^ 2 := by
          linear_combination (Real.cos f₁ + c₁.e) ^ 2 * hs_sq
        rw [hs1, hs2, hsin_sq]; ring
      have hx_root : x ∈ P_coax.roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
        rw [hP_ev] at hfin; exact (mul_eq_zero.mp hfin).resolve_left (pow_ne_zero 2 hsin₁)
      rw [Finset.mem_biUnion]; refine ⟨x, hx_root, ?_⟩
      have hsin₁_abs := sin_eq_sqrt_or_neg_sqrt (rfl : Real.cos f₁ = x)
      have hcf₂ : Real.cos f₂ = -pδ₀.eval x / μ₀ := by
        have hp1' := hp1; rw [planarEqPlanell1_def, planarMu_def, hδ_coax] at hp1'
        have hfac : Real.sin f₁ * (μ₀ * Real.cos f₂ + pδ₀.eval x) = 0 := by
          dsimp only [μ₀]; linear_combination hp1'
        have hlin := (mul_eq_zero.mp hfac).resolve_left hsin₁
        field_simp [hμ₀_pos.ne']; linarith
      have hp2_red : (x + c₁.e) * Real.sin f₂ = Real.sin f₁ * (Real.cos f₂ + c₂.e) := by
        have hp2' := hp2; rw [planarEqPlanell2_def, hα_coax, hβ_coax] at hp2'
        linear_combination s * hp2' -
          ((Real.cos f₁ + c₁.e) * Real.sin f₂ - Real.sin f₁ * (Real.cos f₂ + c₂.e)) * hs_sq
      dsimp only [coaxFiber]; split_ifs with hdeg
      · have hd0 : pδ₀.eval x = c₂.e * μ₀ := by
          have h0 := hdeg.2; simp only [eval_sub, eval_C] at h0; linarith
        have hcf₂_e : Real.cos f₂ = -c₂.e := by rw [hcf₂, hd0]; field_simp [hμ₀_pos.ne']
        rw [Finset.mem_product]; refine ⟨?_, ?_⟩
        · rw [← hu₁, ← angleOfCosSin_cos_sin f₁]
          rcases hsin₁_abs with hs | hs <;> simp [x, hs]
        · rw [← hu₂, ← angleOfCosSin_cos_sin f₂, hcf₂_e]
          rcases sin_eq_sqrt_or_neg_sqrt hcf₂_e with hs | hs <;> simp [hs]
      · have hxe_ne : x + c₁.e ≠ 0 := fun hxe0 ↦ hdeg <| by
          rw [hxe0, zero_mul] at hp2_red
          have hcf2_e : Real.cos f₂ = -c₂.e := by
            linarith [(mul_eq_zero.mp hp2_red.symm).resolve_left hsin₁]
          refine ⟨by linarith, ?_⟩
          simp only [eval_sub, eval_C]
          rw [hcf2_e] at hcf₂; field_simp [hμ₀_pos.ne'] at hcf₂; linarith
        have hsf₂ : Real.sin f₂ = Real.sin f₁ * (Real.cos f₂ + c₂.e) / (x + c₁.e) := by
          field_simp [hxe_ne]; linarith
        have hp_eta : p = (p.1, p.2) := Prod.mk.eta.symm
        rw [hp_eta, ← hu₁, ← hu₂, ← angleOfCosSin_cos_sin f₁, ← angleOfCosSin_cos_sin f₂]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hsin₁_abs with hs | hs
        · left; rw [hs, hsf₂, hs, hcf₂]
        · right
          have hy2_neg : -Real.sqrt (1 - x ^ 2) * (-pδ₀.eval x / μ₀ + c₂.e) / (x + c₁.e) =
              -(Real.sqrt (1 - x ^ 2) * (-pδ₀.eval x / μ₀ + c₂.e) / (x + c₁.e)) := by ring
          rw [hs, hsf₂, hs, hcf₂, hy2_neg]
  have hax_card : axialSet.card ≤ 4 := by
    rw [Finset.card_product]; exact Nat.mul_le_mul (card_pair_le_two _ _) (card_pair_le_two _ _)
  have hoff_card : (P_coax.roots.toFinset.biUnion coaxFiber).card ≤ 6 := by
    calc
      (P_coax.roots.toFinset.biUnion coaxFiber).card ≤
          ∑ x ∈ P_coax.roots.toFinset, (coaxFiber x).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ P_coax.roots.toFinset, 2 * P_coax.rootMultiplicity x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [Multiset.mem_toFinset, mem_roots hP_ne] at hx
        dsimp only [coaxFiber]; split_ifs with hdeg
        · have hdvd : (X - C x) ^ 2 ∣ P_coax := by
            rw [hP_sum]
            have hd1 := pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hdeg.2) 2
            have hd2 : X - C x = X + C c₁.e := by rw [hdeg.1, map_neg, sub_neg_eq_add]
            exact dvd_add (dvd_mul_of_dvd_right hd1 _) (hd2 ▸ dvd_mul_of_dvd_left (dvd_refl _) _)
          have hmult : 2 ≤ P_coax.rootMultiplicity x := (le_rootMultiplicity_iff hP_ne).mpr hdvd
          rw [Finset.card_product]
          exact (Nat.mul_le_mul (card_pair_le_two _ _) (card_pair_le_two _ _)).trans (by omega)
        · have hmult : 0 < P_coax.rootMultiplicity x := (rootMultiplicity_pos hP_ne).mpr hx
          exact (card_pair_le_two _ _).trans (by omega)
      _ = 2 * ∑ x ∈ P_coax.roots.toFinset, P_coax.rootMultiplicity x := by rw [Finset.mul_sum]
      _ ≤ 2 * P_coax.natDegree :=
        Nat.mul_le_mul_left 2 (Polynomial.sum_rootMultiplicity_le_natDegree P_coax _)
      _ ≤ 6 := by omega
  have hcard : S.card ≤ 10 := (Finset.card_union_le _ _).trans (by omega)
  exact ⟨S.finite_toSet.subset hsub,
    (Set.ncard_le_ncard hsub S.finite_toSet).trans ((Set.ncard_coe_finset S).trans_le hcard)⟩

/-- For any two geometrically distinct non-circular coplanar ellipses `c₁, c₂`, the set of
non-intersection critical points `planarNonInterCriticalSet c₁ c₂` on
`AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)` is finite and has cardinality at most `10`. -/
theorem finite_and_ncard_planarNonInterCriticalSet_le_ten {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsNonCircularElliptic) (hc₂ : c₂.IsNonCircularElliptic)
    (hne : c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) :
    (planarNonInterCriticalSet c₁ c₂).Finite ∧
      (planarNonInterCriticalSet c₁ c₂).ncard ≤ 10 := by
  set c₁' := planarRotate c₁ (-c₁.argPeri); set c₂' := planarRotate c₂ (-c₁.argPeri)
  have hω₁' : c₁'.argPeri = 0 := by simp [c₁']
  have hc₁' : c₁'.IsNonCircularElliptic :=
    (planarRotate_isNonCircularElliptic_iff c₁ _).mpr hc₁
  have hc₂' : c₂'.IsNonCircularElliptic :=
    (planarRotate_isNonCircularElliptic_iff c₂ _).mpr hc₂
  have he₁' : 0 < c₁'.e := ((ConfocalPlanarConic.isNonCircularElliptic_iff c₁').mp hc₁').2.1
  have he₂' : 0 < c₂'.e := ((ConfocalPlanarConic.isNonCircularElliptic_iff c₂').mp hc₂').2.1
  have hne' : c₁'.param ≠ c₂'.param ∨ c₁'.eccVec ≠ c₂'.eccVec := by
    simpa [c₁', c₂', planarRotate_eccVec_eq_iff] using hne
  rw [← planarNonInterCriticalSet_rotate c₁ c₂ (-c₁.argPeri)]
  by_cases hsinω : Real.sin c₂'.argPeri = 0
  · exact coaxial_nonInter_bound hω₁' hc₁'.isElliptic hc₂'.isElliptic he₁' he₂' hne' hsinω
  · exact nonCoaxial_nonInter_bound hω₁' hc₁'.isElliptic hc₂'.isElliptic he₁' he₂' hsinω

/-- Section 7 (`kepdist_new.tex:1836-1841`): for any two geometrically distinct non-circular
coplanar ellipses `c₁, c₂`, the squared Euclidean distance has finitely many critical points on
`(ℝ / 2πℤ)²` and at most `12` (`≤ 10` non-intersection critical points plus `≤ 2` trajectory
intersections). -/
theorem card_planar_two_ellipses_criticalPoints_le_twelve {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsNonCircularElliptic) (hc₂ : c₂.IsNonCircularElliptic)
    (hne : c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) :
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 12 := by
  obtain ⟨hfin_int, hcard_int⟩ :=
    ConfocalPlanarConic.finite_and_ncard_torusIntersections_le_two
      hc₁.isElliptic hc₂.isElliptic hne
  obtain ⟨hfin_non, hcard_non⟩ :=
    finite_and_ncard_planarNonInterCriticalSet_le_ten hc₁ hc₂ hne
  have hsub :
      ConfocalPlanarConic.torusCriticalPoints c₁ c₂ ⊆
        planarNonInterCriticalSet c₁ c₂ ∪ ConfocalPlanarConic.torusIntersections c₁ c₂ := by
    rw [planarNonInterCriticalSet_def]
    exact Set.subset_sdiff_union _ _
  refine ⟨(hfin_non.union hfin_int).subset hsub, ?_⟩
  calc
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard
        ≤ (planarNonInterCriticalSet c₁ c₂ ∪
            ConfocalPlanarConic.torusIntersections c₁ c₂).ncard :=
          Set.ncard_le_ncard hsub (hfin_non.union hfin_int)
    _ ≤ (planarNonInterCriticalSet c₁ c₂).ncard +
          (ConfocalPlanarConic.torusIntersections c₁ c₂).ncard := Set.ncard_union_le _ _
    _ ≤ 12 := by omega

/-- Conditional sharp Section 7 bound (`kepdist_new.tex:1838-1841`): assuming
`ConfocalEllipsesTenCriticalPointsConjecture`, any two geometrically distinct non-circular
coplanar ellipses have at most `10` squared-distance critical points on `(ℝ / 2πℤ)²`. -/
theorem card_planar_two_ellipses_criticalPoints_le_ten_of_conjecture
    (hconj : ConfocalEllipsesTenCriticalPointsConjecture)
    {c₁ c₂ : ConfocalPlanarConic}
    (hc₁ : c₁.IsNonCircularElliptic) (hc₂ : c₂.IsNonCircularElliptic)
    (hne : c₁.param ≠ c₂.param ∨ c₁.eccVec ≠ c₂.eccVec) :
    (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).Finite ∧
      (ConfocalPlanarConic.torusCriticalPoints c₁ c₂).ncard ≤ 10 :=
  hconj.ncard_le_ten hc₁ hc₂ hne

/-! ### Ten-Critical-Point Coplanar Orbital Configurations -/

/-- First coplanar elliptic orbit `(q, e, ω) = (0.16582, 0.84577, 9.09466°)` in radians from the
reported ten-critical-point numerical example. -/
def table2PlanarOrbit1 : ConfocalPlanarConic := ⟨0.16582, 0.84577, 9.09466 * Real.pi / 180⟩

theorem table2PlanarOrbit1_def :
    table2PlanarOrbit1 = ⟨0.16582, 0.84577, 9.09466 * Real.pi / 180⟩ := by rfl

/-- Second coplanar elliptic orbit `(q, e, ω) = (1, 0.2, 10°)` in radians from the reported
ten-critical-point numerical example. -/
def table2PlanarOrbit2 : ConfocalPlanarConic := ⟨1, 0.2, 10 * Real.pi / 180⟩

theorem table2PlanarOrbit2_def :
    table2PlanarOrbit2 = ⟨1, 0.2, 10 * Real.pi / 180⟩ := by rfl

/-- Both `table2PlanarOrbit1` and `table2PlanarOrbit2` are non-circular elliptic conics with
distinct semi-latus recta. -/
theorem table2PlanarOrbits_isElliptic_and_distinct :
    table2PlanarOrbit1.IsElliptic ∧ 0 < table2PlanarOrbit1.e ∧
      table2PlanarOrbit2.IsElliptic ∧ 0 < table2PlanarOrbit2.e ∧
      (table2PlanarOrbit1.param ≠ table2PlanarOrbit2.param ∨
        table2PlanarOrbit1.eccVec ≠ table2PlanarOrbit2.eccVec) := by
  simp only [ConfocalPlanarConic.isElliptic_iff, ConfocalPlanarConic.param_def,
    table2PlanarOrbit1_def, table2PlanarOrbit2_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩

/-- First exact rational coaxial ellipse `(q, e, ω) = (1 / 6, 5 / 6, 0)` in the certified
ten-critical-point witness. -/
def tenCritOrbit1 : ConfocalPlanarConic := ⟨1 / 6, 5 / 6, 0⟩

theorem tenCritOrbit1_def : tenCritOrbit1 = ⟨1 / 6, 5 / 6, 0⟩ := by rfl

/-- Second exact rational coaxial ellipse `(q, e, ω) = (1, 1 / 5, 0)` in the certified
ten-critical-point witness. -/
def tenCritOrbit2 : ConfocalPlanarConic := ⟨1, 1 / 5, 0⟩

theorem tenCritOrbit2_def : tenCritOrbit2 = ⟨1, 1 / 5, 0⟩ := by rfl

/-- Both `tenCritOrbit1` and `tenCritOrbit2` are non-circular elliptic conics with distinct
semi-latus recta. -/
theorem tenCritOrbits_isElliptic_and_distinct :
    tenCritOrbit1.IsElliptic ∧ 0 < tenCritOrbit1.e ∧
      tenCritOrbit2.IsElliptic ∧ 0 < tenCritOrbit2.e ∧
      (tenCritOrbit1.param ≠ tenCritOrbit2.param ∨
        tenCritOrbit1.eccVec ≠ tenCritOrbit2.eccVec) := by
  simp only [ConfocalPlanarConic.isElliptic_iff, ConfocalPlanarConic.param_def,
    tenCritOrbit1_def, tenCritOrbit2_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩

private def tenCritCoaxFunc (x : ℝ) : ℝ :=
  (1 - x ^ 2) * (1 / 225 - x / 5) ^ 2 +
    (x + 5 / 6) ^ 2 * ((79 / 5400 - x / 5) ^ 2 - (11 / 216) ^ 2)

private lemma exists_offAxis_roots_tenCrit :
    ∃ x₁ x₂ : ℝ, (-1 / 2 < x₁ ∧ x₁ < 0 ∧ tenCritCoaxFunc x₁ = 0) ∧
      (0 < x₂ ∧ x₂ < 1 / 2 ∧ tenCritCoaxFunc x₂ = 0) := by
  have hcont : Continuous tenCritCoaxFunc := by unfold tenCritCoaxFunc; continuity
  have hneg : 0 < tenCritCoaxFunc (-1 / 2) := by unfold tenCritCoaxFunc; norm_num
  have hzero : tenCritCoaxFunc 0 < 0 := by unfold tenCritCoaxFunc; norm_num
  have hpos : 0 < tenCritCoaxFunc (1 / 2) := by unfold tenCritCoaxFunc; norm_num
  rcases intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨hzero.le, hneg.le⟩ with
    ⟨x₁, hx₁, hfx₁⟩
  rcases intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨hzero.le, hpos.le⟩ with
    ⟨x₂, hx₂, hfx₂⟩
  exact ⟨x₁, x₂,
    ⟨lt_of_le_of_ne hx₁.1 fun h ↦ by subst h; linarith,
     lt_of_le_of_ne hx₁.2 fun h ↦ by subst h; linarith, hfx₁⟩,
    ⟨lt_of_le_of_ne hx₂.1 fun h ↦ by subst h; linarith,
     lt_of_le_of_ne hx₂.2 fun h ↦ by subst h; linarith, hfx₂⟩⟩

private lemma lift_offAxis_root_tenCrit {x : ℝ} (hx_gt : -1 / 2 < x) (hx_lt : x < 1 / 2)
    (hfx : tenCritCoaxFunc x = 0) :
    ∃ f₁ f₂ : ℝ, Real.cos f₁ = x ∧ 0 < Real.sin f₁ ∧
      ConfocalPlanarConic.IsCriticalPoint tenCritOrbit1 tenCritOrbit2 f₁ f₂ ∧
      ConfocalPlanarConic.IsCriticalPoint tenCritOrbit1 tenCritOrbit2 (-f₁) (-f₂) := by
  have hc₁ := tenCritOrbits_isElliptic_and_distinct.1
  have hc₂ := tenCritOrbits_isElliptic_and_distinct.2.2.1
  have h1_x : 0 < 1 - x ^ 2 := by nlinarith
  have hxe : 0 < x + 5 / 6 := by linarith
  set f₁ := Real.arccos x
  have hcf₁ : Real.cos f₁ = x := Real.cos_arccos (by linarith) (by linarith)
  have hsf₁ : Real.sin f₁ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hsf₁_pos : 0 < Real.sin f₁ := by rw [hsf₁]; exact Real.sqrt_pos.mpr h1_x
  unfold tenCritCoaxFunc at hfx
  set δx := 79 / 5400 - x / 5; set μ₀ : ℝ := 11 / 216
  have hδ_le : δx ^ 2 ≤ μ₀ ^ 2 := by
    have hnonneg : 0 ≤ (1 - x ^ 2) * (1 / 225 - x / 5) ^ 2 := by positivity
    have hle : (x + 5 / 6) ^ 2 * (δx ^ 2 - μ₀ ^ 2) ≤ 0 := by linarith
    by_contra! h; linarith [mul_pos (sq_pos_of_pos hxe) (sub_pos.mpr h)]
  set x₂ := -δx / μ₀
  have hx₂_sq : x₂ ^ 2 ≤ 1 := by
    dsimp only [x₂, μ₀]; rw [div_pow, neg_sq, div_le_one (by norm_num)]; exact hδ_le
  set y₂ := Real.sin f₁ * (x₂ + 1 / 5) / (x + 5 / 6)
  have hy₂_sq : y₂ ^ 2 = 1 - x₂ ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hxe.ne')
    dsimp only [y₂, x₂, δx, μ₀]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hxe.ne'), mul_pow, hsf₁, Real.sq_sqrt h1_x.le]
    linear_combination (216 / 11 : ℝ) ^ 2 * hfx
  set f₂ := if 0 ≤ y₂ then Real.arccos x₂ else -Real.arccos x₂
  have hcf₂ : Real.cos f₂ = x₂ := by
    dsimp only [f₂]
    split_ifs <;> simp [Real.cos_arccos (by nlinarith : -1 ≤ x₂) (by nlinarith : x₂ ≤ 1)]
  have hsf₂ : Real.sin f₂ = y₂ := by
    have hsin_arc : Real.sin (Real.arccos x₂) = |y₂| := by
      rw [Real.sin_arccos, ← hy₂_sq, Real.sqrt_sq_eq_abs]
    dsimp only [f₂]; split_ifs with hy
    · rw [hsin_arc, abs_of_nonneg hy]
    · push Not at hy; rw [Real.sin_neg, hsin_arc, abs_of_neg hy, neg_neg]
  have hcrit_sign : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ConfocalPlanarConic.IsCriticalPoint tenCritOrbit1 tenCritOrbit2 (sgn * f₁) (sgn * f₂) := by
    intro sgn hsgn
    have hcs1 : Real.cos (sgn * f₁) = x := by rcases hsgn with rfl | rfl <;> simp [hcf₁]
    have hss1 : Real.sin (sgn * f₁) = sgn * Real.sin f₁ := by
      rcases hsgn with rfl | rfl <;> simp
    have hcs2 : Real.cos (sgn * f₂) = x₂ := by rcases hsgn with rfl | rfl <;> simp [hcf₂]
    have hss2 : Real.sin (sgn * f₂) = sgn * y₂ := by rcases hsgn with rfl | rfl <;> simp [hsf₂]
    have hp2 : planarEqPlanell2 tenCritOrbit1 tenCritOrbit2 (sgn * f₁) (sgn * f₂) = 0 := by
      rw [planarEqPlanell2_def, planarAlpha_def, planarBeta_def, tenCritOrbit1_def,
        tenCritOrbit2_def, zero_sub, Real.sin_neg, Real.cos_neg, Real.sin_zero, Real.cos_zero,
        hcs1, hss1, hcs2, hss2]
      have hy_cancel : (x + 5 / 6) * (sgn * y₂) = sgn * Real.sin f₁ * (x₂ + 1 / 5) := by
        dsimp only [y₂]
        calc (x + 5 / 6) * (sgn * (Real.sin f₁ * (x₂ + 1 / 5) / (x + 5 / 6)))
            = sgn * (Real.sin f₁ * (x₂ + 1 / 5) / (x + 5 / 6) * (x + 5 / 6)) := by ring
          _ = sgn * Real.sin f₁ * (x₂ + 1 / 5) := by rw [div_mul_cancel₀ _ hxe.ne']; ring
      simp only [mul_zero, add_zero, mul_one]; rw [hy_cancel]; ring
    have hp1 : planarEqPlanell1 tenCritOrbit1 tenCritOrbit2 (sgn * f₁) (sgn * f₂) = 0 := by
      rw [planarEqPlanell1_def, planarMu_def, planarDelta_def, ConfocalPlanarConic.param_def,
        ConfocalPlanarConic.param_def, tenCritOrbit1_def, tenCritOrbit2_def, Real.sin_zero,
        Real.cos_zero, hcs1, hss1, hcs2]
      dsimp only [x₂, δx, μ₀]; ring
    rcases (planarEqT1T2Par_and_eqR21Ort_iff_planell (isElliptic_rad_pos hc₁ _).ne'
      (isElliptic_rad_pos hc₂ _).ne').mpr ⟨hp2, hp1⟩ with ⟨hpar, hort⟩
    exact isCriticalPoint_of_eqT1T2Par_and_eqR21Ort rfl hc₁ hc₂ hpar hort
  exact ⟨f₁, f₂, hcf₁, hsf₁_pos,
    by simpa using hcrit_sign 1 (Or.inl rfl), by simpa using hcrit_sign (-1) (Or.inr rfl)⟩

/-- Existence of `10` distinct critical points on `(ℝ / 2πℤ)²` for the coplanar elliptic
witness `(tenCritOrbit1, tenCritOrbit2)`: two trajectory intersections at `cos f = -161 / 169`,
four axial critical points in `{0, π} × {0, π}`, and four off-axis critical points coming from
the two roots of the coaxial cubic in `(-1 / 2, 0)` and `(0, 1 / 2)`. -/
theorem exists_ten_planarCriticalPoints :
    ∃ S : Finset (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)),
      S.card = 10 ∧
        ∀ p ∈ S, ∃ f₁ f₂ : ℝ,
          (f₁ : AddCircle (2 * Real.pi)) = p.1 ∧
            (f₂ : AddCircle (2 * Real.pi)) = p.2 ∧
            ConfocalPlanarConic.IsCriticalPoint tenCritOrbit1 tenCritOrbit2 f₁ f₂ := by
  classical
  have hc₁ := tenCritOrbits_isElliptic_and_distinct.1
  have hc₂ := tenCritOrbits_isElliptic_and_distinct.2.2.1
  rcases exists_offAxis_roots_tenCrit with
    ⟨x₁, x₂, ⟨hx₁_gt, hx₁_lt, hfx₁⟩, ⟨hx₂_gt, hx₂_lt, hfx₂⟩⟩
  rcases lift_offAxis_root_tenCrit hx₁_gt (by linarith) hfx₁ with
    ⟨f₁a, f₂a, hcf₁a, hsf₁a_pos, hcrit_a_pos, hcrit_a_neg⟩
  rcases lift_offAxis_root_tenCrit (by linarith) hx₂_lt hfx₂ with
    ⟨f₁b, f₂b, hcf₁b, hsf₁b_pos, hcrit_b_pos, hcrit_b_neg⟩
  set f_int := Real.arccos (-161 / 169)
  have hcf_int : Real.cos f_int = -161 / 169 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsf_int_pos : 0 < Real.sin f_int := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by norm_num)
  have hcrit_int : ∀ f : ℝ, Real.cos f = -161 / 169 →
      ConfocalPlanarConic.IsCriticalPoint tenCritOrbit1 tenCritOrbit2 f f := fun f hcf ↦ by
    rw [isCriticalPoint_iff_inter_or_parallel_orthog_of_isElliptic hc₁ hc₂]
    refine Or.inl ((distSq_eq_zero_iff _ _ _ _).mpr ?_)
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, ConfocalPlanarConic.pos_zero,
          ConfocalPlanarConic.pos_one, ConfocalPlanarConic.param_def, tenCritOrbit1_def,
          tenCritOrbit2_def, add_zero, hcf]; norm_num
  have hcrit_axial : ∀ f₁ f₂ : ℝ, Real.sin f₁ = 0 → Real.sin f₂ = 0 →
      ConfocalPlanarConic.IsCriticalPoint tenCritOrbit1 tenCritOrbit2 f₁ f₂ :=
    fun f₁ f₂ hs1 hs2 ↦ by
      refine isCriticalPoint_of_eqT1T2Par_and_eqR21Ort rfl hc₁ hc₂ ?_ ?_
      · rw [planarEqT1T2Par_def, tenCritOrbit1_def, tenCritOrbit2_def, add_zero, Real.sin_zero,
          Real.cos_zero, hs1, hs2]; ring
      · rw [planarEqR21Ort_def, tenCritOrbit1_def, tenCritOrbit2_def, add_zero, hs1, hs2]; ring
  let liftPt (i : Fin 5) (b : Bool) : ℝ × ℝ :=
    i.1.casesOn (cond b (Real.pi, 0) (Real.pi, Real.pi)) fun k ↦
      k.casesOn (cond b (f_int, f_int) (-f_int, -f_int)) fun k ↦
        k.casesOn (cond b (f₁a, f₂a) (-f₁a, -f₂a)) fun k ↦
          k.casesOn (cond b (f₁b, f₂b) (-f₁b, -f₂b)) fun _ ↦
            cond b (0, 0) (0, Real.pi)
  let torusPt : Fin 5 × Bool → AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
    fun q ↦ (((liftPt q.1 q.2).1 : AddCircle (2 * Real.pi)),
             ((liftPt q.1 q.2).2 : AddCircle (2 * Real.pi)))
  let cVal (i : Fin 5) : ℝ :=
    i.1.casesOn (-1) fun k ↦ k.casesOn (-161 / 169) fun k ↦
      k.casesOn x₁ fun k ↦ k.casesOn x₂ fun _ ↦ 1
  have hcos_fst : ∀ i : Fin 5, ∀ b : Bool, circleCos (torusPt (i, b)).1 = cVal i := by
    intro i b; fin_cases i <;> cases b <;>
      · dsimp only [torusPt, liftPt, cVal]
        rw [circleCos_coe]
        first
        | exact Real.cos_pi
        | exact Real.cos_zero
        | exact hcf_int
        | exact hcf₁a
        | exact hcf₁b
        | exact (by rw [Real.cos_neg]; exact hcf_int : Real.cos (-f_int) = -161 / 169)
        | exact (by rw [Real.cos_neg]; exact hcf₁a : Real.cos (-f₁a) = x₁)
        | exact (by rw [Real.cos_neg]; exact hcf₁b : Real.cos (-f₁b) = x₂)
  have hcVal_inj : Function.Injective cVal := StrictMono.injective fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd hij (by decide)
      | exact (by norm_num : (-1 : ℝ) < -161 / 169)
      | exact (by linarith : (-1 : ℝ) < x₁)
      | exact (by linarith : (-1 : ℝ) < x₂)
      | exact (by norm_num : (-1 : ℝ) < 1)
      | exact (by linarith : (-161 / 169 : ℝ) < x₁)
      | exact (by linarith : (-161 / 169 : ℝ) < x₂)
      | exact (by norm_num : (-161 / 169 : ℝ) < 1)
      | exact (by linarith : x₁ < x₂)
      | exact (by linarith : x₁ < 1)
      | exact (by linarith : x₂ < 1)
  have htorus_inj : Function.Injective torusPt := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
    have hij : i = j := hcVal_inj ((hcos_fst i b₁).symm.trans
      ((congr_arg (circleCos ∘ Prod.fst) heq).trans (hcos_fst j b₂)))
    subst hij; suffices hb : b₁ = b₂ by rw [hb]
    by_contra hne
    have htf : torusPt (i, true) = torusPt (i, false) := by
      cases b₁ <;> cases b₂ <;> first | exact False.elim (hne rfl) | exact heq.symm | exact heq
    fin_cases i
    · have h2 : circleCos ((0 : ℝ) : AddCircle (2 * Real.pi)) =
          circleCos (Real.pi : AddCircle (2 * Real.pi)) :=
        congr_arg (circleCos ∘ Prod.snd) htf
      rw [circleCos_coe, circleCos_coe, Real.cos_zero, Real.cos_pi] at h2; norm_num at h2
    · have h1 : circleSin (f_int : AddCircle (2 * Real.pi)) =
          circleSin ((-f_int : ℝ) : AddCircle (2 * Real.pi)) :=
        congr_arg (circleSin ∘ Prod.fst) htf
      rw [circleSin_coe, circleSin_coe, Real.sin_neg] at h1; linarith
    · have h1 : circleSin (f₁a : AddCircle (2 * Real.pi)) =
          circleSin ((-f₁a : ℝ) : AddCircle (2 * Real.pi)) :=
        congr_arg (circleSin ∘ Prod.fst) htf
      rw [circleSin_coe, circleSin_coe, Real.sin_neg] at h1; linarith
    · have h1 : circleSin (f₁b : AddCircle (2 * Real.pi)) =
          circleSin ((-f₁b : ℝ) : AddCircle (2 * Real.pi)) :=
        congr_arg (circleSin ∘ Prod.fst) htf
      rw [circleSin_coe, circleSin_coe, Real.sin_neg] at h1; linarith
    · have h2 : circleCos ((0 : ℝ) : AddCircle (2 * Real.pi)) =
          circleCos (Real.pi : AddCircle (2 * Real.pi)) :=
        congr_arg (circleCos ∘ Prod.snd) htf
      rw [circleCos_coe, circleCos_coe, Real.cos_zero, Real.cos_pi] at h2; norm_num at h2
  refine ⟨(Finset.univ : Finset (Fin 5 × Bool)).image torusPt, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ htorus_inj]; simp
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨i, b⟩, -, rfl⟩
    refine ⟨(liftPt i b).1, (liftPt i b).2, rfl, rfl, ?_⟩
    fin_cases i <;> cases b
    · exact hcrit_axial Real.pi Real.pi Real.sin_pi Real.sin_pi
    · exact hcrit_axial Real.pi 0 Real.sin_pi Real.sin_zero
    · exact hcrit_int (-f_int) (by rw [Real.cos_neg, hcf_int])
    · exact hcrit_int f_int hcf_int
    · exact hcrit_a_neg
    · exact hcrit_a_pos
    · exact hcrit_b_neg
    · exact hcrit_b_pos
    · exact hcrit_axial 0 Real.pi Real.sin_zero Real.sin_pi
    · exact hcrit_axial 0 0 Real.sin_zero Real.sin_zero

/-- Lower bound witnessing that `10` critical points are attained on `(ℝ / 2πℤ)²` by the
exact rational coaxial pair `(tenCritOrbit1, tenCritOrbit2)`. -/
theorem ten_le_ncard_torusCriticalPoints_tenCritOrbits :
    10 ≤ (ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2).ncard := by
  obtain ⟨S, hcard, hmem⟩ := exists_ten_planarCriticalPoints
  have hc₁ : tenCritOrbit1.IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff, tenCritOrbit1_def]; norm_num
  have hc₂ : tenCritOrbit2.IsNonCircularElliptic := by
    rw [ConfocalPlanarConic.isNonCircularElliptic_iff, tenCritOrbit2_def]; norm_num
  have hne : tenCritOrbit1.param ≠ tenCritOrbit2.param ∨
      tenCritOrbit1.eccVec ≠ tenCritOrbit2.eccVec :=
    Or.inl (by
      simp [ConfocalPlanarConic.param_def, tenCritOrbit1_def, tenCritOrbit2_def]; norm_num)
  obtain ⟨hfin, -⟩ := card_planar_two_ellipses_criticalPoints_le_twelve hc₁ hc₂ hne
  have hsub :
      (S : Set _) ⊆ ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2 := by
    intro p hp
    rw [ConfocalPlanarConic.torusCriticalPoints_def, Set.mem_ofPred_eq]
    exact hmem p hp
  calc
    10 = S.card := hcard.symm
    _ = (S : Set _).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ (ConfocalPlanarConic.torusCriticalPoints tenCritOrbit1 tenCritOrbit2).ncard :=
      Set.ncard_le_ncard hsub hfin

end Papers.arxiv_2305_13900
