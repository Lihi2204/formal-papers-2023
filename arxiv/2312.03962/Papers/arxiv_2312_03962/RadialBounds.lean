module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Radial Stationary Measure and Polar Stretching Bounds for the Stochastic Hopf Bifurcation

This module develops the projective-polar stretching integrand, the autonomous radial stationary
probability measure, its fractional power-moment integrability (`γ > -2`), the exact second radial
moment formula, and the two-dimensional Cartesian stationary normalization identity for the
stochastic Hopf bifurcation normal form studied by Baxendale (`arXiv:2312.03962`).

## Main declarations

* `Papers.«arxiv-2312.03962».hopfQ` , `Papers.«arxiv-2312.03962».hopfQz` ,
  `Papers.«arxiv-2312.03962».hopfPsiMax` , `Papers.«arxiv-2312.03962».hopfPsiMin` :
  projective-polar and Riccati-coordinate stretching integrands on `(0, ∞) × AddCircle π`, sharp
  angular extremizers, strict open-set slack for `(a, b) ≠ (0, 0)`, and pointwise / essential
  boundedness characterizations (`|b| ≤ √3 a`, least upper bound `μ`).
* `Papers.«arxiv-2312.03962».radialUnnorm` , `Papers.«arxiv-2312.03962».radialNormConst` ,
  `Papers.«arxiv-2312.03962».radialDensity` ,
  `Papers.«arxiv-2312.03962».radialMeasure` : unnormalized and normalized radial stationary
  densities and probability
  measure on `(0, ∞)`, exact integrability characterization `0 < a ∨ a = 0 ∧ μ < 0`, exact
  power-moment integrability characterization `-2 < γ`, strict positivity of power moments, and
  closed-form second radial moment `Papers.«arxiv-2312.03962».integral_sq_radialMeasure`.
* `Papers.«arxiv-2312.03962».cartesianUnnorm`, `Papers.«arxiv-2312.03962».cartesianNormFactor`,
  `Papers.«arxiv-2312.03962».delrIncorrectNormFactor` : two-dimensional Cartesian stationary
  normalization via polar
  coordinates and exact `2π exp(α² / (2 a σ²))` ratio with the `[DNR, DELR]` prefactor.

## Source correspondence

* Equations `\eqref{Q}`, `\eqref{b}`, and Section 5.1 `Q(r, z)` ↔ `Papers.«arxiv-2312.03962».hopfQ`,
  `Papers.«arxiv-2312.03962».hopfQ_mk_eq_two_mul_sq` ,
  `Papers.«arxiv-2312.03962».hopfQ_mk_eq_cos_mul` ,
  `Papers.«arxiv-2312.03962».hopfQ_neg_b_neg_psi` , `Papers.«arxiv-2312.03962».hopfQz` ,
  `Papers.«arxiv-2312.03962».hopfQ_eq_hopfQz_tan` .
* Equation `\eqref{Qbound}` ↔ `Papers.«arxiv-2312.03962».hopfQ_le` ,
  `Papers.«arxiv-2312.03962».hopfQ_ge` ,
  `Papers.«arxiv-2312.03962».integral_hopfQ_lt_of_isOpenPosMeasure`,
  `Papers.«arxiv-2312.03962».integrable_hopfQ_of_map_fst_eq_radialMeasure`.
* Remark `\ref{rem norm}` ↔
  `Papers.«arxiv-2312.03962».cartesianNormFactor_mul_integral_cartesianUnnorm` ,
  `Papers.«arxiv-2312.03962».delrIncorrectNormFactor_div_cartesianNormFactor`,
  `Papers.«arxiv-2312.03962».tendsto_delrRatio_nhds_zero` ,
  `Papers.«arxiv-2312.03962».tendsto_delrRatio_sigma_atTop` .
* Remark `\ref{rem unif}` ↔ `Papers.«arxiv-2312.03962».exists_hopfQ_eq_max_and_min`,
  `Papers.«arxiv-2312.03962».not_bddBelow_range_hopfQ` ,
  `Papers.«arxiv-2312.03962».not_isBoundedUnder_ge_ae_hopfQ` ,
  `Papers.«arxiv-2312.03962».bddAbove_range_hopfQ_iff` ,
  `Papers.«arxiv-2312.03962».isBoundedUnder_le_ae_hopfQ_iff` ,
  `Papers.«arxiv-2312.03962».isLUB_range_hopfQ`, `Papers.«arxiv-2312.03962».iSup_hopfQ`.
* Appendix A (`\label{sec nu}`), equations `\eqref{rho}`, `\eqref{int r2}`, and `γ > -2` moment
  convergence ↔ `Papers.«arxiv-2312.03962».radialDensity_eq_of_pos_a` ,
  `Papers.«arxiv-2312.03962».radialDensity_eq_of_pos_a'` ,
  `Papers.«arxiv-2312.03962».integrable_rpow_radialMeasure_of_nonneg_a` ,
  `Papers.«arxiv-2312.03962».integrable_rpow_radialMeasure` ,
  `Papers.«arxiv-2312.03962».integrable_rpow_radialMeasure_iff` ,
  `Papers.«arxiv-2312.03962».integral_sq_radialMeasure` .

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Polar stretching integrand `hopfQ` and sharp algebraic bounds -/

private lemma hopfAngularRaw_wellDefined (a b : ℝ) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      b * Real.sin (2 * θ₁) - a * (1 + Real.cos (2 * θ₁)) =
        b * Real.sin (2 * θ₂) - a * (1 + Real.cos (2 * θ₂)) := by
  intro θ₁ θ₂ hrel
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hrel)
  have hθ₂ : 2 * θ₂ = 2 * θ₁ + k * (2 * Real.pi) := by
    linarith [show (k : ℝ) * Real.pi = -θ₁ + θ₂ by simpa [zsmul_eq_mul] using hk]
  rw [hθ₂, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private def hopfAngular (a b : ℝ) (ψ : AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' ψ (fun θ ↦ b * Real.sin (2 * θ) - a * (1 + Real.cos (2 * θ)))
    (hopfAngularRaw_wellDefined a b)

private lemma continuous_hopfAngular (a b : ℝ) : Continuous (hopfAngular a b) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples Real.pi)).continuous_iff]
  exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul (continuous_const.add
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))

/-- Projective-polar Furstenberg–Khasminskii stretching integrand
`Q(r, ψ) = μ - a r² + r² (b sin(2ψ) - a(1 + cos(2ψ)))` on `(0, ∞) × AddCircle π`. -/
def hopfQ (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' p.2
    (fun θ ↦ μ - a * p.1.1 ^ 2 + p.1.1 ^ 2 * (b * Real.sin (2 * θ) - a * (1 + Real.cos (2 * θ))))
    (fun θ₁ θ₂ hrel ↦ by rw [hopfAngularRaw_wellDefined a b θ₁ θ₂ hrel])

/-- Definitional expansion of `hopfQ`. -/
theorem hopfQ_def (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfQ μ a b p =
      Quotient.liftOn' p.2
        (fun θ ↦
          μ - a * p.1.1 ^ 2 + p.1.1 ^ 2 * (b * Real.sin (2 * θ) - a * (1 + Real.cos (2 * θ))))
        (fun θ₁ θ₂ hrel ↦ by rw [hopfAngularRaw_wellDefined a b θ₁ θ₂ hrel]) := rfl

private lemma hopfQ_eq_angular (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfQ μ a b p = μ - a * p.1.1 ^ 2 + p.1.1 ^ 2 * hopfAngular a b p.2 := by
  obtain ⟨r, ψ⟩ := p; induction ψ using Quotient.inductionOn'; rfl

/-- Evaluation of `hopfQ` at an angle representative `θ : ℝ` in `AddCircle π`. -/
@[simp, grind =]
theorem hopfQ_mk (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfQ μ a b (r, (θ : AddCircle Real.pi)) =
      μ - a * r.1 ^ 2 + r.1 ^ 2 * (b * Real.sin (2 * θ) - a * (1 + Real.cos (2 * θ))) := rfl

/-- Double-angle expansion `Q(r, ψ) = μ - 2 a r² + r² (b sin(2ψ) - a cos(2ψ))`. -/
theorem hopfQ_mk_eq_two_mul_sq (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfQ μ a b (r, (θ : AddCircle Real.pi)) =
      μ - 2 * a * r.1 ^ 2 + r.1 ^ 2 * (b * Real.sin (2 * θ) - a * Real.cos (2 * θ)) := by
  rw [hopfQ_mk]; ring

/-- Factored single-angle form `Q(r, ψ) = μ - a r² + 2 r² cos ψ (b sin ψ - a cos ψ)`. -/
theorem hopfQ_mk_eq_cos_mul (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfQ μ a b (r, (θ : AddCircle Real.pi)) =
      μ - a * r.1 ^ 2 + 2 * r.1 ^ 2 * Real.cos θ * (b * Real.sin θ - a * Real.cos θ) := by
  rw [hopfQ_mk, Real.sin_two_mul, Real.cos_two_mul]; ring

/-- Reflection equivariance `Q(μ, a, -b)(r, -ψ) = Q(μ, a, b)(r, ψ)`. -/
@[simp, grind =]
theorem hopfQ_neg_b_neg_psi (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) (ψ : AddCircle Real.pi) :
    hopfQ μ a (-b) (r, -ψ) = hopfQ μ a b (r, ψ) := by
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    change hopfQ μ a (-b) (r, ((-θ : ℝ) : AddCircle Real.pi)) =
      hopfQ μ a b (r, (θ : AddCircle Real.pi))
    rw [hopfQ_mk, hopfQ_mk, mul_neg, Real.sin_neg, Real.cos_neg]; ring

/-- Continuity of `hopfQ` on `(0, ∞) × AddCircle π`. -/
@[continuity, fun_prop]
theorem continuous_hopfQ (μ a b : ℝ) : Continuous (hopfQ μ a b) := by
  rw [funext (hopfQ_eq_angular μ a b)]
  have hr : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2) :=
    (continuous_subtype_val.comp continuous_fst).pow 2
  exact (continuous_const.sub (continuous_const.mul hr)).add
    (hr.mul ((continuous_hopfAngular a b).comp continuous_snd))

/-- Riccati-coordinate stretching integrand
`Q(r, z) = μ - a r² + 2 r² (b z / (1 + z²) - a / (1 + z²))` corresponding to `z = tan ψ`. -/
def hopfQz (μ a b r z : ℝ) : ℝ :=
  μ - a * r ^ 2 + 2 * r ^ 2 * (b * z / (1 + z ^ 2) - a / (1 + z ^ 2))

/-- Definitional expansion of `hopfQz`. -/
theorem hopfQz_def (μ a b r z : ℝ) :
    hopfQz μ a b r z = μ - a * r ^ 2 + 2 * r ^ 2 * (b * z / (1 + z ^ 2) - a / (1 + z ^ 2)) := rfl

/-- Reflection equivariance `hopfQz μ a (-b) r (-z) = hopfQz μ a b r z`. -/
@[simp, grind =]
theorem hopfQz_neg_b_neg_z (μ a b r z : ℝ) : hopfQz μ a (-b) r (-z) = hopfQz μ a b r z := by
  simp only [hopfQz_def, neg_sq]; ring

/-- Agreement of polar and Riccati stretching integrands under `z = tan θ` (`0 < r`). -/
theorem hopfQ_eq_hopfQz_tan (μ a b : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : Real.cos θ ≠ 0) :
    hopfQ μ a b (⟨r, hr⟩, (θ : AddCircle Real.pi)) = hopfQz μ a b r (Real.tan θ) := by
  rw [hopfQ_mk_eq_cos_mul, hopfQz_def, Real.tan_eq_sin_div_cos]
  have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = 1 / Real.cos θ ^ 2 := by
    field_simp [hθ]; linarith [Real.sin_sq_add_cos_sq θ]
  rw [h1]; field_simp [hθ]

private lemma abs_sin_sub_cos_le_sqrt (a b φ : ℝ) :
    |b * Real.sin φ - a * Real.cos φ| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hid : (b * Real.sin φ - a * Real.cos φ) ^ 2 + (a * Real.sin φ + b * Real.cos φ) ^ 2 =
      (a ^ 2 + b ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hid
  nlinarith [sq_nonneg (a * Real.sin φ + b * Real.cos φ)]

/-- Pointwise angular upper bound `Q(r, ψ) ≤ μ + (√(a² + b²) - 2a) r²`. -/
theorem hopfQ_le (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfQ μ a b p ≤ μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * p.1.1 ^ 2 := by
  obtain ⟨r, ψ⟩ := p
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    change hopfQ μ a b (r, (θ : AddCircle Real.pi)) ≤ _
    rw [hopfQ_mk_eq_two_mul_sq]
    nlinarith [(le_abs_self _).trans (abs_sin_sub_cos_le_sqrt a b (2 * θ)), sq_nonneg r.1]

/-- Pointwise angular lower bound `μ - (√(a² + b²) + 2a) r² ≤ Q(r, ψ)`. -/
theorem hopfQ_ge (μ a b : ℝ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    μ - (Real.sqrt (a ^ 2 + b ^ 2) + 2 * a) * p.1.1 ^ 2 ≤ hopfQ μ a b p := by
  obtain ⟨r, ψ⟩ := p
  induction ψ using Quotient.inductionOn' with
  | h θ =>
    change _ ≤ hopfQ μ a b (r, (θ : AddCircle Real.pi))
    rw [hopfQ_mk_eq_two_mul_sq]
    nlinarith [neg_le_of_abs_le (abs_sin_sub_cos_le_sqrt a b (2 * θ)), sq_nonneg r.1]

/-- Angular maximizer `ψ_max ∈ AddCircle π` attaining `max_ψ Q(r, ψ) = μ + (√(a² + b²) - 2a) r²`. -/
def hopfPsiMax (a b : ℝ) : AddCircle Real.pi := ((Complex.arg ⟨-a, b⟩ / 2 : ℝ) : AddCircle Real.pi)

/-- Definitional expansion of `hopfPsiMax`. -/
theorem hopfPsiMax_def (a b : ℝ) :
    hopfPsiMax a b = ((Complex.arg ⟨-a, b⟩ / 2 : ℝ) : AddCircle Real.pi) := rfl

/-- Angular minimizer `ψ_min ∈ AddCircle π` attaining `min_ψ Q(r, ψ) = μ - (√(a² + b²) + 2a) r²`. -/
def hopfPsiMin (a b : ℝ) : AddCircle Real.pi :=
  ((Complex.arg ⟨-a, b⟩ / 2 + Real.pi / 2 : ℝ) : AddCircle Real.pi)

/-- Definitional expansion of `hopfPsiMin`. -/
theorem hopfPsiMin_def (a b : ℝ) :
    hopfPsiMin a b = ((Complex.arg ⟨-a, b⟩ / 2 + Real.pi / 2 : ℝ) : AddCircle Real.pi) := rfl

private lemma sin_sub_cos_arg (a b : ℝ) :
    b * Real.sin (Complex.arg ⟨-a, b⟩) - a * Real.cos (Complex.arg ⟨-a, b⟩) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  have hnorm : ‖(⟨-a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  by_cases hz : (⟨-a, b⟩ : ℂ) = 0
  · have ha : a = 0 := neg_eq_zero.mp (congr_arg Complex.re hz)
    have hb : b = 0 := congr_arg Complex.im hz
    subst ha hb; simp
  · rw [Complex.sin_arg, Complex.cos_arg hz, hnorm]
    have hR : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := hnorm ▸ norm_ne_zero_iff.mpr hz
    change b * (b / Real.sqrt (a ^ 2 + b ^ 2)) - a * (-a / Real.sqrt (a ^ 2 + b ^ 2)) =
      Real.sqrt (a ^ 2 + b ^ 2)
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hR]; linarith

/-- `hopfPsiMax a b` attains the exact angular upper bound of `hopfQ` at every radius `r > 0`. -/
@[simp, grind =]
theorem hopfQ_hopfPsiMax (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) :
    hopfQ μ a b (r, hopfPsiMax a b) = μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * r.1 ^ 2 := by
  rw [hopfPsiMax_def, hopfQ_mk_eq_two_mul_sq,
    show 2 * (Complex.arg ⟨-a, b⟩ / 2) = Complex.arg ⟨-a, b⟩ by ring, sin_sub_cos_arg]; ring

/-- `hopfPsiMin a b` attains the exact angular lower bound of `hopfQ` at every radius `r > 0`. -/
@[simp, grind =]
theorem hopfQ_hopfPsiMin (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) :
    hopfQ μ a b (r, hopfPsiMin a b) = μ - (Real.sqrt (a ^ 2 + b ^ 2) + 2 * a) * r.1 ^ 2 := by
  rw [hopfPsiMin_def, hopfQ_mk_eq_two_mul_sq,
    show 2 * (Complex.arg ⟨-a, b⟩ / 2 + Real.pi / 2) = Complex.arg ⟨-a, b⟩ + Real.pi by ring,
    Real.sin_add_pi, Real.cos_add_pi]
  linear_combination -r.1 ^ 2 * sin_sub_cos_arg a b

/-- Sharpness of both angular bounds on `hopfQ` at every radius `r ∈ (0, ∞)`. -/
theorem exists_hopfQ_eq_max_and_min (μ a b : ℝ) (r : Set.Ioi (0 : ℝ)) :
    (∃ ψ_max : AddCircle Real.pi,
      hopfQ μ a b (r, ψ_max) = μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * r.1 ^ 2) ∧
    (∃ ψ_min : AddCircle Real.pi,
      hopfQ μ a b (r, ψ_min) = μ - (Real.sqrt (a ^ 2 + b ^ 2) + 2 * a) * r.1 ^ 2) :=
  ⟨⟨hopfPsiMax a b, hopfQ_hopfPsiMax μ a b r⟩, ⟨hopfPsiMin a b, hopfQ_hopfPsiMin μ a b r⟩⟩

/-- Whenever `(a, b) ≠ (0, 0)`, there exists a nonempty open subset `U ⊆ AddCircle π` on which
`hopfQ μ a b (r, ψ)` lies strictly below its angular maximum for every `r ∈ (0, ∞)`. -/
theorem exists_isOpen_nonempty_hopfQ_lt_max (μ : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ U : Set (AddCircle Real.pi), IsOpen U ∧ U.Nonempty ∧
      ∀ r : Set.Ioi (0 : ℝ), ∀ ψ ∈ U,
        hopfQ μ a b (r, ψ) < μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * r.1 ^ 2 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have hsqrt : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hpos
  let r₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let U : Set (AddCircle Real.pi) :=
    {ψ | hopfQ μ a b (r₁, ψ) < μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * r₁.1 ^ 2}
  refine ⟨U, isOpen_lt ((continuous_hopfQ μ a b).comp (continuous_const.prodMk continuous_id))
    continuous_const, ⟨hopfPsiMin a b, ?_⟩, fun r ψ hψ ↦ ?_⟩
  · change hopfQ μ a b (r₁, hopfPsiMin a b) < _
    rw [hopfQ_hopfPsiMin]; have hr1 : r₁.1 ^ 2 = 1 := by simp [r₁]
    linarith
  · change hopfQ μ a b (r₁, ψ) < _ at hψ
    rw [hopfQ_eq_angular] at hψ ⊢
    have hr1 : r₁.1 ^ 2 = 1 := by simp [r₁]
    nlinarith [sq_pos_of_pos r.2]

/-- Under any open-positive probability measure `ν` on `(0, ∞) × AddCircle π`, `∫ hopfQ μ a b dν`
is strictly below the radial upper bound whenever `(a, b) ≠ (0, 0)`. -/
theorem integral_hopfQ_lt_of_isOpenPosMeasure (μ : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) [IsProbabilityMeasure ν]
    [ν.IsOpenPosMeasure] (hQ_int : Integrable (hopfQ μ a b) ν)
    (hr_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2) ν) :
    ∫ p, hopfQ μ a b p ∂ν <
      μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * ∫ p, p.1.1 ^ 2 ∂ν := by
  let g : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ :=
    fun p ↦ μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * p.1.1 ^ 2
  have hg_int : Integrable g ν := (integrable_const μ).add (hr_int.const_mul _)
  have hg_eq : ∫ p, g p ∂ν = μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * ∫ p, p.1.1 ^ 2 ∂ν := by
    rw [integral_add (integrable_const μ) (hr_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  rw [← hg_eq]
  suffices hpos : 0 < ∫ p, (g p - hopfQ μ a b p) ∂ν by
    rw [integral_sub hg_int hQ_int] at hpos; linarith
  rw [integral_pos_iff_support_of_nonneg (fun p ↦ sub_nonneg.mpr (hopfQ_le μ a b p))
    (hg_int.sub hQ_int)]
  obtain ⟨U, _, ⟨ψ₀, hψ₀⟩, hU_lt⟩ := exists_isOpen_nonempty_hopfQ_lt_max μ hab
  have hr_cont : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2) :=
    (continuous_subtype_val.comp continuous_fst).pow 2
  have hopen_supp : IsOpen (Function.support fun p ↦ g p - hopfQ μ a b p) :=
    ((continuous_const.add (continuous_const.mul hr_cont)).sub
      (continuous_hopfQ μ a b)).isOpen_support
  exact pos_iff_ne_zero.mpr (hopen_supp.measure_ne_zero ν
    ⟨(⟨1, zero_lt_one⟩, ψ₀), Function.mem_support.mpr (sub_ne_zero.mpr
      (hU_lt ⟨1, zero_lt_one⟩ ψ₀ hψ₀).ne')⟩)

private lemma isBoundedUnder_le_ae_iff_bddAbove_range {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (ν : Measure X) [ν.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f) :
    Filter.IsBoundedUnder (· ≤ ·) (ae ν) f ↔ BddAbove (Set.range f) := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, ?_⟩, fun ⟨B, hB⟩ ↦ ⟨B, ae_of_all ν fun x ↦ hB ⟨x, rfl⟩⟩⟩
  rintro _ ⟨x, rfl⟩; by_contra hlt; push Not at hlt
  have hB' : ∀ᵐ y ∂ν, f y ≤ B := hB
  have hnull : ν {y : X | B < f y} = 0 := by simpa only [not_le] using ae_iff.mp hB'
  exact Set.notMem_empty x (((isOpen_lt continuous_const hf).measure_eq_zero_iff ν).mp hnull ▸ hlt)

private lemma isBoundedUnder_ge_ae_iff_bddBelow_range {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (ν : Measure X) [ν.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f) :
    Filter.IsBoundedUnder (· ≥ ·) (ae ν) f ↔ BddBelow (Set.range f) := by
  have hiff := isBoundedUnder_le_ae_iff_bddAbove_range ν hf.neg
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ⟨B, ae_of_all ν fun x ↦ hB ⟨x, rfl⟩⟩⟩
  obtain ⟨M, hM⟩ := hiff.mp ⟨-B, hB.mono fun _ hx ↦ neg_le_neg hx⟩
  exact ⟨-M, fun _ ⟨x, hx⟩ ↦ hx ▸ neg_le.mp (hM ⟨x, rfl⟩)⟩

/-- For `a > 0`, `hopfQ μ a b` is unbounded below on `(0, ∞) × AddCircle π`. -/
theorem not_bddBelow_range_hopfQ (μ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ¬ BddBelow (Set.range (hopfQ μ a b)) := by
  rintro ⟨B, hB⟩
  let c : ℝ := Real.sqrt (a ^ 2 + b ^ 2) + 2 * a
  have hc : 0 < c := by linarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
  let R : ℝ := max 1 ((|μ - B| + 1) / c)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_sq : R ≤ R ^ 2 := by nlinarith [le_max_left 1 ((|μ - B| + 1) / c)]
  have hval := hB ⟨(⟨R, hR_pos⟩, hopfPsiMin a b), rfl⟩
  rw [hopfQ_hopfPsiMin] at hval
  change B ≤ μ - c * R ^ 2 at hval
  have hR_ge : (|μ - B| + 1) / c ≤ R := le_max_right _ _
  nlinarith [(div_le_iff₀ hc).mp hR_ge, le_abs_self (μ - B)]

/-- For `a > 0` and any open-positive measure `ν`, `hopfQ μ a b` is never `ν`-a.e. bounded below. -/
theorem not_isBoundedUnder_ge_ae_hopfQ (μ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) [ν.IsOpenPosMeasure] :
    ¬ Filter.IsBoundedUnder (· ≥ ·) (ae ν) (hopfQ μ a b) := by
  rw [isBoundedUnder_ge_ae_iff_bddBelow_range ν (continuous_hopfQ μ a b)]
  exact not_bddBelow_range_hopfQ μ ha b

private lemma sqrt_sq_add_sq_le_two_mul_iff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ 2 * a ↔ |b| ≤ Real.sqrt 3 * a := by
  rw [Real.sqrt_le_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hle ↦ ⟨by positivity, ?_⟩⟩
  · exact (abs_le_of_sq_le_sq' (by rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; linarith)
      (by positivity)).2
  · have hb2 := pow_le_pow_left₀ (abs_nonneg b) hle 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hb2; linarith

/-- For `a > 0`, `hopfQ μ a b` is bounded above iff `|b| ≤ √3 a`. -/
theorem bddAbove_range_hopfQ_iff (μ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    BddAbove (Set.range (hopfQ μ a b)) ↔ |b| ≤ Real.sqrt 3 * a := by
  rw [← sqrt_sq_add_sq_le_two_mul_iff ha b]
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hle ↦ ⟨μ, fun _ ⟨p, hp⟩ ↦ ?_⟩⟩
  · by_contra hgt; push Not at hgt
    let δ : ℝ := Real.sqrt (a ^ 2 + b ^ 2) - 2 * a
    have hδ : 0 < δ := sub_pos.mpr hgt
    let R : ℝ := max 1 ((|B - μ| + 1) / δ)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_sq : R ≤ R ^ 2 := by nlinarith [le_max_left 1 ((|B - μ| + 1) / δ)]
    have hval := hB ⟨(⟨R, hR_pos⟩, hopfPsiMax a b), rfl⟩
    rw [hopfQ_hopfPsiMax] at hval; change μ + δ * R ^ 2 ≤ B at hval
    have hR_ge : (|B - μ| + 1) / δ ≤ R := le_max_right _ _
    nlinarith [(div_le_iff₀ hδ).mp hR_ge, le_abs_self (B - μ)]
  · subst hp; nlinarith [hopfQ_le μ a b p, sq_nonneg p.1.1]

/-- Nonnegative-shear specialization (`0 ≤ b`) of `bddAbove_range_hopfQ_iff`. -/
theorem bddAbove_range_hopfQ_iff_of_nonneg (μ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    BddAbove (Set.range (hopfQ μ a b)) ↔ b ≤ Real.sqrt 3 * a := by
  rw [bddAbove_range_hopfQ_iff μ ha b, abs_of_nonneg hb]

/-- For `a > 0` and any open-positive measure `ν`, `hopfQ μ a b` is `ν`-a.e. bounded above iff
`|b| ≤ √3 a`. -/
theorem isBoundedUnder_le_ae_hopfQ_iff (μ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) [ν.IsOpenPosMeasure] :
    Filter.IsBoundedUnder (· ≤ ·) (ae ν) (hopfQ μ a b) ↔ |b| ≤ Real.sqrt 3 * a := by
  rw [isBoundedUnder_le_ae_iff_bddAbove_range ν (continuous_hopfQ μ a b),
    bddAbove_range_hopfQ_iff μ ha b]

/-- Whenever `0 < a` and `|b| ≤ √3 a`, `μ` is the exact least upper bound of `hopfQ μ a b`. -/
theorem isLUB_range_hopfQ (μ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ Real.sqrt 3 * a) :
    IsLUB (Set.range (hopfQ μ a b)) μ := by
  have hle := (sqrt_sq_add_sq_le_two_mul_iff ha b).mpr hb
  refine ⟨fun _ ⟨p, hp⟩ ↦ ?_, fun M hM ↦ ?_⟩
  · subst hp; nlinarith [hopfQ_le μ a b p, sq_nonneg p.1.1]
  · by_contra hlt; push Not at hlt
    let r₀ : ℝ := Real.sqrt ((μ - M) / (2 * a))
    have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hlt) (by positivity))
    have hval := hM ⟨(⟨r₀, hr₀⟩, ((Real.pi / 2 : ℝ) : AddCircle Real.pi)), rfl⟩
    rw [hopfQ_mk, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi] at hval
    have hr₀_sq : r₀ ^ 2 = (μ - M) / (2 * a) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hlt.le) (by positivity))
    change μ - a * r₀ ^ 2 + r₀ ^ 2 * (b * 0 - a * (1 + -1)) ≤ M at hval
    rw [hr₀_sq] at hval
    linarith [show a * ((μ - M) / (2 * a)) = (μ - M) / 2 by field_simp [ha.ne']]

/-- Whenever `0 < a` and `|b| ≤ √3 a`, the supremum `⨆ p, hopfQ μ a b p` equals `μ`. -/
theorem iSup_hopfQ (μ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ Real.sqrt 3 * a) :
    (⨆ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, hopfQ μ a b p) = μ :=
  (isLUB_range_hopfQ μ ha hb).ciSup_eq

/-- Concrete sub-threshold witness `(μ, a, b) = (0, 1, 1)` where `hopfQ` is bounded above. -/
theorem bddAbove_range_hopfQ_zero_one_one : BddAbove (Set.range (hopfQ 0 1 1)) := by
  rw [bddAbove_range_hopfQ_iff 0 zero_lt_one 1, abs_of_pos zero_lt_one, mul_one]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- Concrete super-threshold witness `(μ, a, b) = (0, 1, 2)` where `hopfQ` is unbounded above. -/
theorem not_bddAbove_range_hopfQ_zero_one_two : ¬ BddAbove (Set.range (hopfQ 0 1 2)) := by
  rw [bddAbove_range_hopfQ_iff 0 zero_lt_one 2, abs_of_pos zero_lt_two, mul_one]
  exact not_le.mpr (Real.sqrt_lt' zero_lt_two |>.mpr (by norm_num))

/-! ### Part 2: Radial stationary density `radialDensity` and measure `radialMeasure` -/

/-- Unnormalized radial stationary density `2 r exp((μ / σ²) r² - (a / (2 σ²)) r⁴)` on `(0, ∞)`,
extended by `0` for `r ≤ 0`. -/
def radialUnnorm (μ a σ r : ℝ) : ℝ :=
  if 0 < r then 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) else 0

/-- Definitional expansion of `radialUnnorm`. -/
theorem radialUnnorm_def (μ a σ r : ℝ) :
    radialUnnorm μ a σ r =
      if 0 < r then 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)
      else 0 := rfl

/-- Evaluation of `radialUnnorm` on `(0, ∞)`. -/
theorem radialUnnorm_of_pos (μ a σ : ℝ) {r : ℝ} (hr : 0 < r) :
    radialUnnorm μ a σ r =
      2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) := by
  simp only [radialUnnorm_def, hr, ↓reduceIte]

/-- `radialUnnorm` vanishes for `r ≤ 0`. -/
@[simp, grind =]
theorem radialUnnorm_of_nonpos (μ a σ : ℝ) {r : ℝ} (hr : r ≤ 0) : radialUnnorm μ a σ r = 0 := by
  simp only [radialUnnorm_def, not_lt_of_ge hr, ↓reduceIte]

/-- `radialUnnorm` is everywhere nonnegative. -/
theorem radialUnnorm_nonneg (μ a σ r : ℝ) : 0 ≤ radialUnnorm μ a σ r := by
  rw [radialUnnorm_def]; split_ifs with hr; exacts [by positivity, le_rfl]

/-- `radialUnnorm` is strictly positive on `(0, ∞)`. -/
theorem radialUnnorm_pos (μ a σ : ℝ) {r : ℝ} (hr : 0 < r) : 0 < radialUnnorm μ a σ r := by
  rw [radialUnnorm_of_pos μ a σ hr]; positivity

/-- Measurability of `radialUnnorm`. -/
@[fun_prop]
theorem measurable_radialUnnorm (μ a σ : ℝ) : Measurable (radialUnnorm μ a σ) := by
  have heq : radialUnnorm μ a σ = Set.indicator (Set.Ioi 0)
      (fun r ↦ 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)) := by
    ext r; by_cases hr : 0 < r
    · rw [radialUnnorm_of_pos μ a σ hr, Set.indicator_of_mem hr]
    · rw [radialUnnorm_of_nonpos μ a σ (not_lt.mp hr), Set.indicator_of_notMem hr]
  rw [heq]; exact Measurable.indicator (by fun_prop) measurableSet_Ioi

/-- Radial normalizing constant `∫_{r > 0} radialUnnorm μ a σ r dr`. -/
def radialNormConst (μ a σ : ℝ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), radialUnnorm μ a σ r

/-- Definitional expansion of `radialNormConst`. -/
theorem radialNormConst_def (μ a σ : ℝ) :
    radialNormConst μ a σ = ∫ r in Set.Ioi (0 : ℝ), radialUnnorm μ a σ r := rfl

/-- Normalized radial stationary probability density `ρ_{(μ, a, σ)}(r)`. -/
def radialDensity (μ a σ r : ℝ) : ℝ := radialUnnorm μ a σ r / radialNormConst μ a σ

/-- Definitional expansion of `radialDensity`. -/
theorem radialDensity_def (μ a σ r : ℝ) :
    radialDensity μ a σ r = radialUnnorm μ a σ r / radialNormConst μ a σ := rfl

/-- `radialDensity` vanishes for `r ≤ 0`. -/
@[simp, grind =]
theorem radialDensity_of_nonpos (μ a σ : ℝ) {r : ℝ} (hr : r ≤ 0) : radialDensity μ a σ r = 0 := by
  rw [radialDensity_def, radialUnnorm_of_nonpos μ a σ hr, zero_div]

/-- Measurability of `radialDensity`. -/
@[fun_prop]
theorem measurable_radialDensity (μ a σ : ℝ) : Measurable (radialDensity μ a σ) :=
  (measurable_radialUnnorm μ a σ).div_const _

/-- Stationary radial measure `ν_{(μ, a, σ)}` on `Set.Ioi (0 : ℝ)` with Lebesgue density
`radialDensity μ a σ`. -/
def radialMeasure (μ a σ : ℝ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
    (fun r ↦ ENNReal.ofReal (radialDensity μ a σ r.1))

/-- Definitional expansion of `radialMeasure`. -/
theorem radialMeasure_def (μ a σ : ℝ) :
    radialMeasure μ a σ =
      (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
        (fun r ↦ ENNReal.ofReal (radialDensity μ a σ r.1)) := rfl

private lemma hasDerivAt_neg_sqrt_pi_erfc_quad {k : ℝ} (hk : 0 < k) (m r : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ -(Real.sqrt Real.pi / (2 * k)) * TauCeti.Real.erfc (k * (x ^ 2 - m)))
      (2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - m) ^ 2)) r := by
  have hquad : HasDerivAt (fun x : ℝ ↦ k * (x ^ 2 - m)) (k * (2 * r)) r := by
    simpa using ((hasDerivAt_pow 2 r).sub_const m).const_mul k
  refine (((TauCeti.Real.hasDerivAt_erfc (k * (r ^ 2 - m))).comp r hquad).const_mul
    (-(Real.sqrt Real.pi / (2 * k)))).congr_deriv ?_
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show -(k * (r ^ 2 - m)) ^ 2 = -(k ^ 2) * (r ^ 2 - m) ^ 2 by ring]
  field_simp [hk.ne', hpi_ne]

/-- Exact Gaussian-quadratic improper integral on `(c, ∞)` (`c ≥ 0`, `k > 0`) in terms of `erfc`. -/
theorem integrableOn_and_integral_Ioi_two_mul_exp_sub_sq {k c : ℝ} (hk : 0 < k)
    (hc : 0 ≤ c) (m : ℝ) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - m) ^ 2)) (Set.Ioi c) ∧
      (∫ r in Set.Ioi c, 2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - m) ^ 2)) =
        (Real.sqrt Real.pi / (2 * k)) * TauCeti.Real.erfc (k * (c ^ 2 - m)) := by
  let G : ℝ → ℝ :=
    fun x ↦ -(Real.sqrt Real.pi / (2 * k)) * TauCeti.Real.erfc (k * (x ^ 2 - m))
  let g' : ℝ → ℝ := fun r ↦ 2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - m) ^ 2)
  have hderiv : ∀ x ∈ Set.Ici c, HasDerivAt G (g' x) x :=
    fun x _ ↦ hasDerivAt_neg_sqrt_pi_erfc_quad hk m x
  have hnonneg : ∀ x ∈ Set.Ioi c, 0 ≤ g' x := fun x hx ↦
    mul_nonneg (by linarith [lt_of_le_of_lt hc hx]) (Real.exp_nonneg _)
  have htend : Tendsto G atTop (𝓝 0) := by
    have herfc0 : Tendsto (fun x : ℝ ↦ TauCeti.Real.erfc (k * (x ^ 2 - m))) atTop (𝓝 0) :=
      TauCeti.Real.tendsto_erfc_atTop.comp <| Tendsto.const_mul_atTop hk <|
        tendsto_atTop_add_const_right atTop (-m) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [G, mul_zero] using herfc0.const_mul (-(Real.sqrt Real.pi / (2 * k)))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; simp [G]

private lemma integrableOn_and_integral_Ioi_two_mul_exp_neg_sq {μ σ : ℝ} (hμ : μ < 0)
    (hσ : 0 < σ) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2)) (Set.Ioi (0 : ℝ)) ∧
      (∫ r in Set.Ioi (0 : ℝ), 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2)) = -σ ^ 2 / μ := by
  let G₀ : ℝ → ℝ := fun r ↦ -((-σ ^ 2 / μ) * Real.exp ((μ / σ ^ 2) * r ^ 2))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt G₀ (2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2)) r := fun r _ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ (μ / σ ^ 2) * x ^ 2) ((μ / σ ^ 2) * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (μ / σ ^ 2)
    refine (((Real.hasDerivAt_exp _).comp r hexp).const_mul (-σ ^ 2 / μ)).neg.congr_deriv ?_
    field_simp [hμ.ne, hσ.ne']
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2) :=
    fun r (hr : 0 < r) ↦ by positivity
  have htend : Tendsto G₀ atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ ↦ (μ / σ ^ 2) * r ^ 2) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (div_neg_of_neg_of_pos hμ (by positivity))).mpr
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [G₀, mul_zero] using ((Real.tendsto_exp_atBot.comp hlin).const_mul (-σ ^ 2 / μ)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; simp [G₀]

/-- Integrability of `radialUnnorm μ a σ` on `(0, ∞)` when `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integrableOn_radialUnnorm_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    IntegrableOn (radialUnnorm μ a σ) (Set.Ioi (0 : ℝ)) := by
  rcases ha with ha | ⟨rfl, hμ⟩
  · let k : ℝ := Real.sqrt (a / (2 * σ ^ 2))
    have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
    have hk_sq : k ^ 2 = a / (2 * σ ^ 2) := Real.sq_sqrt (by positivity)
    have hmul : IntegrableOn
        (fun r : ℝ ↦ Real.exp (μ ^ 2 / (2 * a * σ ^ 2)) *
          (2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - μ / a) ^ 2))) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_and_integral_Ioi_two_mul_exp_sub_sq hk le_rfl (μ / a)).1.const_mul
        (Real.exp (μ ^ 2 / (2 * a * σ ^ 2)))
    refine hmul.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    rw [radialUnnorm_of_pos μ a σ hr]; dsimp only
    rw [hk_sq, mul_left_comm, ← Real.exp_add]; congr 2; field_simp [ha.ne', hσ.ne']; ring
  · refine (integrableOn_and_integral_Ioi_two_mul_exp_neg_sq hμ hσ).1.congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioi
    rw [radialUnnorm_of_pos μ 0 σ hr]; simp

/-- Integrability of `radialUnnorm μ a σ` on `(0, ∞)` for `0 < a` and `0 < σ`. -/
theorem integrableOn_radialUnnorm (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    IntegrableOn (radialUnnorm μ a σ) (Set.Ioi (0 : ℝ)) :=
  integrableOn_radialUnnorm_of_nonneg_a hσ (Or.inl ha)

/-- For `0 < σ`, `radialUnnorm μ a σ` is integrable on `(0, ∞)` iff `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integrableOn_radialUnnorm_iff {μ a σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (radialUnnorm μ a σ) (Set.Ioi (0 : ℝ)) ↔ 0 < a ∨ a = 0 ∧ μ < 0 := by
  refine ⟨fun hint ↦ ?_, integrableOn_radialUnnorm_of_nonneg_a hσ⟩
  by_contra hnot
  have hcases : a < 0 ∨ a = 0 ∧ 0 ≤ μ := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact Or.inl ha
    · exact Or.inr ⟨rfl, not_lt.mp fun hμ ↦ hnot (Or.inr ⟨rfl, hμ⟩)⟩
    · exact absurd (Or.inl ha) hnot
  obtain ⟨R, hR_pos, hge⟩ : ∃ R : ℝ, 0 < R ∧ ∀ r > R, 2 ≤ radialUnnorm μ a σ r := by
    rcases hcases with ha_neg | ⟨rfl, hμ⟩
    · let R : ℝ := max 1 (Real.sqrt (2 * |μ| / (-a)))
      refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_⟩
      have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
      have hr_pos : 0 < r := lt_trans zero_lt_one hr1
      have hsq_ge : 2 * |μ| / (-a) < r ^ 2 := by
        calc 2 * |μ| / (-a) = (Real.sqrt (2 * |μ| / (-a))) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (by positivity) (neg_pos.mpr ha_neg).le)).symm
          _ < r ^ 2 := pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hr)
              (Real.sqrt_nonneg _) (by norm_num)
      have hquad : 0 ≤ (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 := by
        have h1 : 2 * |μ| < r ^ 2 * (-a) := (div_lt_iff₀ (neg_pos.mpr ha_neg)).mp hsq_ge
        have h3 : (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 =
            (r ^ 2 / σ ^ 2) * (μ + (-a / 2) * r ^ 2) := by field_simp [hσ.ne']; ring
        rw [h3]; exact mul_nonneg (by positivity) (by linarith [neg_le_abs μ])
      rw [radialUnnorm_of_pos μ a σ hr_pos]; nlinarith [Real.one_le_exp hquad]
    · refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
      rw [radialUnnorm_of_pos μ 0 σ (lt_trans zero_lt_one hr)]
      have hquad : 0 ≤ (μ / σ ^ 2) * r ^ 2 - (0 / (2 * σ ^ 2)) * r ^ 4 := by
        simp only [zero_div, zero_mul, sub_zero]; positivity
      nlinarith [Real.one_le_exp hquad]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioi R) := by
    refine (hint.mono_set (Set.Ioi_subset_Ioi hR_pos.le)).mono' aestronglyMeasurable_const ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : R < r)
    rw [Real.norm_of_nonneg zero_le_two]; exact hge r hr
  have hfin : volume (Set.Ioi R) < ∞ :=
    ((integrableOn_const_iff (C := (2 : ℝ))).mp hconst_int).resolve_left (by simp)
  simp [Real.volume_Ioi] at hfin

/-- Closed-form normalizing constant `radialNormConst μ a σ` for `0 < a, 0 < σ`. -/
theorem radialNormConst_eq_of_pos_a (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    radialNormConst μ a σ =
      Real.exp (μ ^ 2 / (2 * a * σ ^ 2)) * Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
        TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) := by
  let k : ℝ := Real.sqrt (a / (2 * σ ^ 2))
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hk_sq : k ^ 2 = a / (2 * σ ^ 2) := Real.sq_sqrt (by positivity)
  have hcongr : radialNormConst μ a σ = Real.exp (μ ^ 2 / (2 * a * σ ^ 2)) *
      ∫ r in Set.Ioi (0 : ℝ), 2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - μ / a) ^ 2) := by
    rw [radialNormConst_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [radialUnnorm_of_pos μ a σ hr, hk_sq, mul_left_comm, ← Real.exp_add]
    congr 2; field_simp [ha.ne', hσ.ne']; ring
  rw [hcongr, (integrableOn_and_integral_Ioi_two_mul_exp_sub_sq hk le_rfl (μ / a)).2]
  have hpi_factor : Real.sqrt Real.pi / (2 * k) = Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) := by
    have h2k : 2 * k = Real.sqrt (2 * a / σ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hσ.ne']
    rw [h2k, ← Real.sqrt_div Real.pi_pos.le]; congr 1; field_simp [ha.ne', hσ.ne']
  have harg : k * ((0 : ℝ) ^ 2 - μ / a) = -μ / Real.sqrt (2 * a * σ ^ 2) := by
    have hk_eq : k = Real.sqrt a / Real.sqrt (2 * σ ^ 2) := Real.sqrt_div ha.le (2 * σ ^ 2)
    have h2aσ : Real.sqrt (2 * a * σ ^ 2) = Real.sqrt a * Real.sqrt (2 * σ ^ 2) := by
      rw [← Real.sqrt_mul ha.le]; congr 1; ring
    rw [hk_eq, h2aσ]
    have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hσ_ne : Real.sqrt (2 * σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [ha.ne', ha_ne, hσ_ne]; rw [Real.sq_sqrt ha.le]; ring
  rw [hpi_factor, harg]; ring

/-- Closed-form normalizing constant `radialNormConst μ 0 σ = -σ² / μ` for `a = 0, μ < 0, σ > 0`. -/
theorem radialNormConst_eq_of_zero_a {μ σ : ℝ} (hμ : μ < 0) (hσ : 0 < σ) :
    radialNormConst μ 0 σ = -σ ^ 2 / μ := by
  rw [radialNormConst_def]
  have hcongr : (∫ r in Set.Ioi (0 : ℝ), radialUnnorm μ 0 σ r) =
      ∫ r in Set.Ioi (0 : ℝ), 2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [radialUnnorm_of_pos μ 0 σ hr]; simp
  rw [hcongr, (integrableOn_and_integral_Ioi_two_mul_exp_neg_sq hμ hσ).2]

/-- Strict positivity of `radialNormConst μ a σ` whenever `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem radialNormConst_pos_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    0 < radialNormConst μ a σ := by
  rcases ha with ha | ⟨rfl, hμ⟩
  · rw [radialNormConst_eq_of_pos_a μ ha hσ]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))
      (TauCeti.Real.erfc_pos _)
  · rw [radialNormConst_eq_of_zero_a hμ hσ]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hσ)) hμ

/-- Strict positivity of `radialNormConst μ a σ` for `0 < a` and `0 < σ`. -/
theorem radialNormConst_pos (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    0 < radialNormConst μ a σ :=
  radialNormConst_pos_of_nonneg_a hσ (Or.inl ha)

/-- Closed-form stationary radial probability density on `(0, ∞)` for `0 < a` and `0 < σ`. -/
theorem radialDensity_eq_of_pos_a (μ : ℝ) {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    radialDensity μ a σ r =
      (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
        (Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
          TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2))) := by
  rw [radialDensity_def, radialUnnorm_of_pos μ a σ hr, radialNormConst_eq_of_pos_a μ ha hσ]
  have hexp_split : (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 =
      μ ^ 2 / (2 * a * σ ^ 2) + (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2) := by
    field_simp [ha.ne', hσ.ne']; ring
  rw [hexp_split, Real.exp_add]
  have hexp_ne : Real.exp (μ ^ 2 / (2 * a * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  rw [show 2 * r * (Real.exp (μ ^ 2 / (2 * a * σ ^ 2)) *
        Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) =
      Real.exp (μ ^ 2 / (2 * a * σ ^ 2)) *
        (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) by ring,
    mul_assoc (Real.exp _), mul_div_mul_left _ _ hexp_ne]

/-- Equivalent form of `radialDensity_eq_of_pos_a` writing `-μ / (σ √(2 a))` inside `erfc`. -/
theorem radialDensity_eq_of_pos_a' (μ : ℝ) {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    radialDensity μ a σ r =
      (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
        (Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
          TauCeti.Real.erfc (-μ / (σ * Real.sqrt (2 * a)))) := by
  rw [radialDensity_eq_of_pos_a μ ha hσ hr,
    show Real.sqrt (2 * a * σ ^ 2) = σ * Real.sqrt (2 * a) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]]

/-- `radialDensity` is everywhere nonnegative. -/
theorem radialDensity_nonneg (μ a σ r : ℝ) : 0 ≤ radialDensity μ a σ r :=
  div_nonneg (radialUnnorm_nonneg μ a σ r)
    (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ radialUnnorm_nonneg μ a σ x)

/-- Strict positivity of `radialDensity μ a σ r` on `(0, ∞)` when `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem radialDensity_pos_of_nonneg_a {μ a σ r : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) (hr : 0 < r) :
    0 < radialDensity μ a σ r :=
  div_pos (radialUnnorm_pos μ a σ hr) (radialNormConst_pos_of_nonneg_a hσ ha)

/-- Strict positivity of `radialDensity μ a σ r` on `(0, ∞)` for `0 < a` and `0 < σ`. -/
theorem radialDensity_pos (μ : ℝ) {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    0 < radialDensity μ a σ r :=
  radialDensity_pos_of_nonneg_a hσ (Or.inl ha) hr

/-- Integrability of `radialDensity μ a σ` on `(0, ∞)` when `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integrableOn_radialDensity_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    IntegrableOn (radialDensity μ a σ) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_radialUnnorm_of_nonneg_a hσ ha).div_const _

/-- Unit total mass `∫_{r > 0} radialDensity μ a σ r dr = 1` when `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integral_radialDensity_eq_one_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    (∫ r in Set.Ioi (0 : ℝ), radialDensity μ a σ r) = 1 := by
  simp only [radialDensity_def, div_eq_mul_inv]
  rw [integral_mul_const, ← radialNormConst_def,
    mul_inv_cancel₀ (radialNormConst_pos_of_nonneg_a hσ ha).ne']

/-- Unit total mass `∫_{r > 0} radialDensity μ a σ r dr = 1` for `0 < a` and `0 < σ`. -/
theorem integral_radialDensity_eq_one (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (∫ r in Set.Ioi (0 : ℝ), radialDensity μ a σ r) = 1 :=
  integral_radialDensity_eq_one_of_nonneg_a hσ (Or.inl ha)

/-- `radialMeasure μ a σ` is a probability measure on `(0, ∞)` when `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem isProbabilityMeasure_radialMeasure_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    IsProbabilityMeasure (radialMeasure μ a σ) := by
  constructor
  rw [radialMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_Ioi (fun r ↦ ENNReal.ofReal (radialDensity μ a σ r)),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_radialDensity_of_nonneg_a hσ ha)
      (ae_of_all _ (radialDensity_nonneg μ a σ)),
    integral_radialDensity_eq_one_of_nonneg_a hσ ha, ENNReal.ofReal_one]

/-- `radialMeasure μ a σ` is a probability measure on `(0, ∞)` for `0 < a` and `0 < σ`. -/
theorem isProbabilityMeasure_radialMeasure (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    IsProbabilityMeasure (radialMeasure μ a σ) :=
  isProbabilityMeasure_radialMeasure_of_nonneg_a hσ (Or.inl ha)

/-- `radialMeasure μ a σ` assigns positive measure to nonempty open subsets of `(0, ∞)` when
`0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem isOpenPosMeasure_radialMeasure_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    (radialMeasure μ a σ).IsOpenPosMeasure := by
  let base : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have _ : base.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℝ) isOpen_Ioi.isOpenEmbedding_subtypeVal
  have hac : base ≪ radialMeasure μ a σ := by
    rw [radialMeasure_def]
    have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ radialDensity μ a σ r.1) :=
      (measurable_radialDensity μ a σ).comp measurable_subtype_coe
    exact withDensity_absolutelyContinuous' hmeas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun r ↦ (ENNReal.ofReal_pos.mpr (radialDensity_pos_of_nonneg_a hσ ha r.2)).ne')
  exact hac.isOpenPosMeasure

/-- `radialMeasure μ a σ` is open-positive for `0 < a` and `0 < σ`. -/
theorem isOpenPosMeasure_radialMeasure (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (radialMeasure μ a σ).IsOpenPosMeasure :=
  isOpenPosMeasure_radialMeasure_of_nonneg_a hσ (Or.inl ha)

/-- Integrability criterion with respect to `radialMeasure μ a σ` via Lebesgue integration on
`(0, ∞)`. -/
theorem integrable_radialMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ a σ : ℝ} {f : ℝ → E} :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f r.1) (radialMeasure μ a σ) ↔
      IntegrableOn (fun r : ℝ ↦ radialDensity μ a σ r • f r) (Set.Ioi (0 : ℝ)) := by
  let base : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (radialDensity μ a σ r.1)) :=
    ((measurable_radialDensity μ a σ).comp measurable_subtype_coe).ennreal_ofReal
  rw [radialMeasure_def, integrable_withDensity_iff_integrable_smul' hmeas
    (ae_of_all base fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : (fun r : Set.Ioi (0 : ℝ) ↦
        (ENNReal.ofReal (radialDensity μ a σ r.1)).toReal • f r.1) =
      (fun r : Set.Ioi (0 : ℝ) ↦ radialDensity μ a σ r.1 • f r.1) := by
    ext r; rw [ENNReal.toReal_ofReal (radialDensity_nonneg μ a σ r.1)]
  rw [htoReal]
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  change Integrable ((fun r ↦ radialDensity μ a σ r • f r) ∘ Subtype.val) base ↔ _
  rw [← hemb.integrable_map_iff, map_comap_subtype_coe measurableSet_Ioi]; rfl

/-- Lower Lebesgue integral against `radialMeasure μ a σ` expressed as a set integral over
`(0, ∞)`. -/
theorem lintegral_radialMeasure_eq (μ a σ : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r : Set.Ioi (0 : ℝ), f r.1 ∂(radialMeasure μ a σ)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (radialDensity μ a σ r) * f r := by
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (radialDensity μ a σ r.1)) :=
    ((measurable_radialDensity μ a σ).comp measurable_subtype_coe).ennreal_ofReal
  have hfg : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ f r.1) := hf.comp measurable_subtype_coe
  rw [radialMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hmeas hfg]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r ↦ ENNReal.ofReal (radialDensity μ a σ r) * f r)

/-- Bochner integral against `radialMeasure μ a σ` expressed as a set integral over `(0, ∞)`. -/
theorem integral_radialMeasure_eq (μ a σ : ℝ) (f : ℝ → ℝ) :
    (∫ r : Set.Ioi (0 : ℝ), f r.1 ∂(radialMeasure μ a σ)) =
      ∫ r in Set.Ioi (0 : ℝ), f r * radialDensity μ a σ r := by
  let base : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (radialDensity μ a σ r.1)) :=
    ((measurable_radialDensity μ a σ).comp measurable_subtype_coe).ennreal_ofReal
  rw [radialMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all base fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun r : Set.Ioi (0 : ℝ) ↦
        (ENNReal.ofReal (radialDensity μ a σ r.1)).toReal • f r.1) =
      (fun r : Set.Ioi (0 : ℝ) ↦ f r.1 * radialDensity μ a σ r.1) := by
    ext r; rw [ENNReal.toReal_ofReal (radialDensity_nonneg μ a σ r.1), smul_eq_mul, mul_comm]
  rw [hcongr]
  exact integral_subtype_comap measurableSet_Ioi (fun r ↦ f r * radialDensity μ a σ r)

/-- Integrability of `r ↦ r^γ` for every `γ > -2` under `radialMeasure μ a σ` when
`0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integrable_rpow_radialMeasure_of_nonneg_a {μ a σ γ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) (hγ : -2 < γ) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ γ) (radialMeasure μ a σ) := by
  rw [integrable_radialMeasure_iff (f := fun r : ℝ ↦ r ^ γ)]
  suffices hint : IntegrableOn
      (fun r : ℝ ↦ 2 * r ^ (γ + 1) * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4))
      (Set.Ioi (0 : ℝ)) by
    have hdiv : IntegrableOn
        (fun r : ℝ ↦ 2 * r ^ (γ + 1) * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) /
          radialNormConst μ a σ) (Set.Ioi (0 : ℝ)) := hint.div_const (radialNormConst μ a σ)
    refine hdiv.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp only [smul_eq_mul]
    rw [radialDensity_def, radialUnnorm_of_pos μ a σ hr, Real.rpow_add hr, Real.rpow_one]; ring
  have ha_nn : 0 ≤ a := by rcases ha with h | ⟨rfl, _⟩; exacts [h.le, le_rfl]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (γ + 1)) (Set.Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine (hrpow.const_mul (2 * Real.exp (|μ| / σ ^ 2))).mono' ?_ ?_
    · exact (ContinuousOn.mul (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun r (hr : r ∈ Set.Ioc 0 1) ↦ Or.inl hr.1.ne'))
          (by fun_prop)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r ⟨hr0, hr1⟩
      have hexp_le : (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 ≤ |μ| / σ ^ 2 := by
        have h1 : (μ / σ ^ 2) * r ^ 2 ≤ (|μ| / σ ^ 2) * r ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self μ) (sq_nonneg σ))
            (sq_nonneg r)
        have h2 : r ^ 2 ≤ 1 := by nlinarith
        nlinarith [show 0 ≤ |μ| / σ ^ 2 by positivity,
          show 0 ≤ (a / (2 * σ ^ 2)) * r ^ 4 by positivity]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hr0.le _))
        (Real.exp_nonneg _))]
      nlinarith [Real.exp_le_exp.mpr hexp_le, Real.rpow_nonneg hr0.le (γ + 1)]
  · obtain ⟨C, c, hc_pos, hbound⟩ : ∃ C c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 < r →
        (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 ≤ C - c * r := by
      rcases ha with ha | ⟨rfl, hμ⟩
      · refine ⟨μ ^ 2 / (a * σ ^ 2), a / (4 * σ ^ 2), by positivity, fun r hr ↦ ?_⟩
        have hr4 : r ≤ r ^ 4 := by nlinarith [show r ≤ r ^ 2 by nlinarith]
        have hid : (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 =
            μ ^ 2 / (a * σ ^ 2) - (a / (4 * σ ^ 2)) * (r ^ 2 - 2 * μ / a) ^ 2 -
              (a / (4 * σ ^ 2)) * r ^ 4 := by field_simp [ha.ne', hσ.ne']; ring
        rw [hid]; linarith [show 0 ≤ (a / (4 * σ ^ 2)) * (r ^ 2 - 2 * μ / a) ^ 2 by positivity,
          mul_le_mul_of_nonneg_left hr4 (show 0 ≤ a / (4 * σ ^ 2) by positivity)]
      · refine ⟨0, -μ / σ ^ 2, div_pos (neg_pos.mpr hμ) (sq_pos_of_pos hσ), fun r hr ↦ ?_⟩
        have hr2 : r ≤ r ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hr2 (div_pos (neg_pos.mpr hμ) (sq_pos_of_pos hσ)).le
        have hid : (μ / σ ^ 2) * r ^ 2 - (0 / (2 * σ ^ 2)) * r ^ 4 =
            -((-μ / σ ^ 2) * r ^ 2) := by ring
        rw [hid]; linarith
    let p : ℝ := max 1 (γ + 2)
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hgamma_int : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-(c * r))) (Set.Ioi 1) := by
      have hGamma' : IntegrableOn (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-u)) (Set.Ioi (c * 0)) := by
        simpa only [mul_zero, mul_comm] using Real.GammaIntegral_convergent hp_pos
      have hComp : IntegrableOn
          (fun r : ℝ ↦ c ^ (1 - p) * ((c * r) ^ (p - 1) * Real.exp (-(c * r)))) (Set.Ioi 0) :=
        ((integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-u)) 0 hc_pos).mpr hGamma').const_mul (c ^ (1 - p))
      refine (hComp.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)
      rw [Real.mul_rpow hc_pos.le hr.le,
        show c ^ (1 - p) * (c ^ (p - 1) * r ^ (p - 1) * Real.exp (-(c * r))) =
          (c ^ (1 - p) * c ^ (p - 1)) * r ^ (p - 1) * Real.exp (-(c * r)) by ring,
        ← Real.rpow_add hc_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero, one_mul]
    refine (hgamma_int.const_mul (2 * Real.exp C)).mono' ?_ ?_
    · exact (ContinuousOn.mul (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun r (hr : 1 < r) ↦ Or.inl (lt_trans zero_lt_one hr).ne'))
          (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      have hr_pow_le : r ^ (γ + 1) ≤ r ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_le hr.le (by linarith [le_max_right 1 (γ + 2)])
      have hexp_le : Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) ≤
          Real.exp C * Real.exp (-(c * r)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hbound r hr])
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hr0.le _))
        (Real.exp_nonneg _))]
      calc 2 * r ^ (γ + 1) * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)
        _ ≤ 2 * r ^ (p - 1) * (Real.exp C * Real.exp (-(c * r))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_pow_le zero_le_two) hexp_le
            (Real.exp_nonneg _) (mul_nonneg zero_le_two (Real.rpow_nonneg hr0.le _))
        _ = 2 * Real.exp C * (r ^ (p - 1) * Real.exp (-(c * r))) := by ring

/-- Integrability of `r ↦ r^γ` (`γ > -2`) under `radialMeasure μ a σ` for `0 < a, 0 < σ`. -/
theorem integrable_rpow_radialMeasure (μ : ℝ) {a σ γ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hγ : -2 < γ) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ γ) (radialMeasure μ a σ) :=
  integrable_rpow_radialMeasure_of_nonneg_a hσ (Or.inl ha) hγ

/-- Exact power-moment integrability characterization: when `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`,
`r ↦ r.1 ^ γ` is integrable under `radialMeasure μ a σ` if and only if `-2 < γ`. -/
theorem integrable_rpow_radialMeasure_iff_of_nonneg_a {μ a σ γ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ γ) (radialMeasure μ a σ) ↔ -2 < γ := by
  refine ⟨fun hint ↦ ?_, integrable_rpow_radialMeasure_of_nonneg_a hσ ha⟩
  by_contra hle
  push Not at hle
  rw [integrable_radialMeasure_iff (f := fun r : ℝ ↦ r ^ γ)] at hint
  have hint_Ioo : IntegrableOn (fun r : ℝ ↦ radialDensity μ a σ r * r ^ γ) (Set.Ioo 0 1) :=
    hint.mono_set Set.Ioo_subset_Ioi_self
  have hZ := radialNormConst_pos_of_nonneg_a hσ ha
  set c := 2 * Real.exp (-(|μ| / σ ^ 2 + |a| / (2 * σ ^ 2))) / radialNormConst μ a σ
  have hc_pos : 0 < c := div_pos (by positivity) hZ
  have hlow : IntegrableOn (fun r : ℝ ↦ c * r ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine hint_Ioo.mono'
      ((measurable_id.pow_const (-1 : ℝ)).const_mul c).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r ⟨hr0, hr1⟩
    rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hr0.le _)),
      radialDensity_def, radialUnnorm_of_pos μ a σ hr0]
    have hexp_ge : Real.exp (-(|μ| / σ ^ 2 + |a| / (2 * σ ^ 2))) ≤
        Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) := by
      apply Real.exp_le_exp.mpr
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hr4 : r ^ 4 ≤ 1 := by nlinarith
      have hμ_ge : -(|μ| / σ ^ 2) ≤ (μ / σ ^ 2) * r ^ 2 := by
        calc -(|μ| / σ ^ 2) = (-|μ| / σ ^ 2) * 1 := by ring
          _ ≤ (-|μ| / σ ^ 2) * r ^ 2 :=
              mul_le_mul_of_nonpos_left hr2
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg μ)) (sq_nonneg σ))
          _ ≤ (μ / σ ^ 2) * r ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (neg_abs_le μ) (sq_nonneg σ)) (sq_nonneg r)
      have ha_le : (a / (2 * σ ^ 2)) * r ^ 4 ≤ |a| / (2 * σ ^ 2) := by
        calc (a / (2 * σ ^ 2)) * r ^ 4
          _ ≤ (|a| / (2 * σ ^ 2)) * r ^ 4 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (le_abs_self a) (by positivity)) (by positivity)
          _ ≤ (|a| / (2 * σ ^ 2)) * 1 := mul_le_mul_of_nonneg_left hr4 (by positivity)
          _ = |a| / (2 * σ ^ 2) := mul_one _
      linarith
    have hrpow_ge : r ^ (-1 : ℝ) ≤ r * r ^ γ := by
      have hm : r * r ^ γ = r ^ (γ + 1) := by rw [add_comm, Real.rpow_add hr0, Real.rpow_one]
      rw [hm]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
    calc c * r ^ (-1 : ℝ) ≤ c * (r * r ^ γ) := mul_le_mul_of_nonneg_left hrpow_ge hc_pos.le
      _ = (2 * r * Real.exp (-(|μ| / σ ^ 2 + |a| / (2 * σ ^ 2))) / radialNormConst μ a σ) *
            r ^ γ := by dsimp only [c]; ring
      _ ≤ (2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) /
            radialNormConst μ a σ) * r ^ γ := by gcongr
  have hinv_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    have h1 : IntegrableOn (fun r : ℝ ↦ c⁻¹ * (c * r ^ (-1 : ℝ))) (Set.Ioo 0 1) :=
      hlow.const_mul c⁻¹
    refine h1.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hinv_Ioo
  linarith

/-- Exact power-moment integrability characterization for `0 < a, 0 < σ`: `r ↦ r.1 ^ γ` is
integrable under `radialMeasure μ a σ` if and only if `-2 < γ`. -/
theorem integrable_rpow_radialMeasure_iff (μ : ℝ) {a σ γ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ γ) (radialMeasure μ a σ) ↔ -2 < γ :=
  integrable_rpow_radialMeasure_iff_of_nonneg_a hσ (Or.inl ha)

/-- Strict positivity of every `r^γ` moment (`γ > -2`) under `radialMeasure μ a σ` when
`0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integral_rpow_radialMeasure_pos_of_nonneg_a {μ a σ γ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) (hγ : -2 < γ) :
    0 < ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a σ) := by
  let _ := isOpenPosMeasure_radialMeasure_of_nonneg_a hσ ha
  rw [integral_pos_iff_support_of_nonneg (fun r ↦ Real.rpow_nonneg r.2.le γ)
    (integrable_rpow_radialMeasure_of_nonneg_a hσ ha hγ)]
  have hsupp : (Function.support fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ γ) = Set.univ :=
    Set.eq_univ_of_forall fun r ↦ (Real.rpow_pos_of_pos r.2 γ).ne'
  rw [hsupp]
  exact pos_iff_ne_zero.mpr (isOpen_univ.measure_ne_zero (radialMeasure μ a σ) Set.univ_nonempty)

/-- Strict positivity of `r^γ` moments (`γ > -2`) under `radialMeasure μ a σ` (`0 < a, 0 < σ`). -/
theorem integral_rpow_radialMeasure_pos (μ : ℝ) {a σ γ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hγ : -2 < γ) :
    0 < ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a σ) :=
  integral_rpow_radialMeasure_pos_of_nonneg_a hσ (Or.inl ha) hγ

/-- Integrability of `r ↦ r²` under `radialMeasure μ a σ` when `0 < a ∨ a = 0 ∧ μ < 0`. -/
theorem integrable_sq_radialMeasure_of_nonneg_a {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2) (radialMeasure μ a σ) :=
  (integrable_rpow_radialMeasure_of_nonneg_a (γ := 2) hσ ha (by norm_num)).congr
    (ae_of_all _ fun r ↦ Real.rpow_two r.1)

/-- Integrability of `r ↦ r²` under `radialMeasure μ a σ` for `0 < a` and `0 < σ`. -/
theorem integrable_sq_radialMeasure (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2) (radialMeasure μ a σ) :=
  integrable_sq_radialMeasure_of_nonneg_a hσ (Or.inl ha)

/-- Integrability of `hopfQ μ a b` against any probability measure `μtilde` on
`(0, ∞) × AddCircle π` whose radial marginal is `radialMeasure μ a σ`. -/
theorem integrable_hopfQ_of_map_fst_eq_radialMeasure (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    {μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} [IsProbabilityMeasure μtilde]
    (hfst : Measure.map Prod.fst μtilde = radialMeasure μ a σ) :
    Integrable (hopfQ μ a b) μtilde := by
  have hsq_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ 2) (Measure.map Prod.fst μtilde) := by
    rw [hfst]; exact integrable_sq_radialMeasure_of_nonneg_a hσ ha
  have hsq : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1 ^ 2) μtilde :=
    (integrable_map_measure hsq_rad.aestronglyMeasurable measurable_fst.aemeasurable).mp hsq_rad
  let c : ℝ := 2 * |a| + Real.sqrt (a ^ 2 + b ^ 2)
  refine ((integrable_const |μ|).add (hsq.const_mul c)).mono'
    (continuous_hopfQ μ a b).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [c, Pi.add_apply]; rw [abs_le]
  have hlo := hopfQ_ge μ a b p
  have hhi := hopfQ_le μ a b p
  constructor <;>
    nlinarith [le_abs_self μ, neg_abs_le μ, le_abs_self a, neg_abs_le a, sq_nonneg p.1.1]

/-- Exact second radial moment formula for `0 < a` and `0 < σ`:
`∫ r² dν_{(μ, a, σ)}(r) = μ / a + √(2 σ² / (π a)) exp(-μ² / (2 a σ²)) / erfc(-μ / √(2 a σ²))`. -/
theorem integral_sq_radialMeasure (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) =
      μ / a + Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) *
        Real.exp (-μ ^ 2 / (2 * a * σ ^ 2)) /
          TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) := by
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have hsq_int := integrable_sq_radialMeasure μ ha hσ
  have hsub_int := hsq_int.sub (integrable_const (μ / a))
  have hsplit : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) =
      μ / a + ∫ r : Set.Ioi (0 : ℝ), (r.1 ^ 2 - μ / a) ∂(radialMeasure μ a σ) := by
    have hdiff := integral_sub hsq_int (integrable_const (μ / a))
    rw [integral_const, probReal_univ, one_smul] at hdiff; linarith
  rw [hsplit]; congr 1
  rw [integral_radialMeasure_eq μ a σ (fun r ↦ r ^ 2 - μ / a)]
  let Z : ℝ := Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
    TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2))
  let g' : ℝ → ℝ :=
    fun r ↦ 2 * r * (r ^ 2 - μ / a) * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)
  have hZ_pos : 0 < Z := mul_pos (Real.sqrt_pos.mpr (by positivity)) (TauCeti.Real.erfc_pos _)
  have hcongr : (∫ r in Set.Ioi (0 : ℝ), (r ^ 2 - μ / a) * radialDensity μ a σ r) =
      (∫ r in Set.Ioi (0 : ℝ), g' r) / Z := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [radialDensity_eq_of_pos_a μ ha hσ hr]; dsimp only [g', Z]; ring
  have hg'_int : IntegrableOn g' (Set.Ioi (0 : ℝ)) := by
    have hsub_on : IntegrableOn (fun r : ℝ ↦ radialDensity μ a σ r * (r ^ 2 - μ / a))
        (Set.Ioi (0 : ℝ)) :=
      (integrable_radialMeasure_iff (f := fun r : ℝ ↦ r ^ 2 - μ / a)).mp hsub_int
    have hsub_mul : IntegrableOn (fun r : ℝ ↦ Z * (radialDensity μ a σ r * (r ^ 2 - μ / a)))
        (Set.Ioi (0 : ℝ)) := hsub_on.const_mul Z
    refine hsub_mul.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hdens : radialDensity μ a σ r =
        (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) / Z :=
      radialDensity_eq_of_pos_a μ ha hσ hr
    dsimp only [g']; rw [hdens]; field_simp [hZ_pos.ne']
  let H : ℝ → ℝ := fun r ↦ -((σ ^ 2 / a) * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt H (g' r) r := fun r _ ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2 - μ / a) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).sub_const (μ / a)
    refine (((Real.hasDerivAt_exp _).comp r ((hq.pow 2).const_mul
      (-(a / (2 * σ ^ 2))))).const_mul (σ ^ 2 / a)).neg.congr_deriv ?_
    simp only [g', Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ha.ne', hσ.ne']
  have htend : Tendsto H atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ (r ^ 2 - μ / a) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop (-(μ / a)) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have hlin : Tendsto (fun r : ℝ ↦ -(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (by positivity))).mpr hsq
    simpa [H, mul_zero] using ((Real.tendsto_exp_atBot.comp hlin).const_mul (σ ^ 2 / a)).neg
  rw [hcongr, integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend]
  have hH0 : H 0 = -((σ ^ 2 / a) * Real.exp (-μ ^ 2 / (2 * a * σ ^ 2))) := by
    dsimp only [H]; congr 3; field_simp [ha.ne', hσ.ne']; ring
  rw [hH0, zero_sub, neg_neg]
  have hratio : (σ ^ 2 / a) / Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) =
      Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) := by
    rw [← Real.sqrt_sq (show 0 ≤ σ ^ 2 / a by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp [ha.ne', hσ.ne', Real.pi_pos.ne']
  dsimp only [Z]; rw [← hratio]; ring

/-! ### Part 3: Two-dimensional Cartesian stationary normalization -/

/-- Unnormalized two-dimensional Cartesian stationary density
`exp(-(a / (2 σ²)) ((x² + y²)² - (2 α / a)(x² + y²)))` on `ℝ × ℝ`. -/
def cartesianUnnorm (a α σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(a / (2 * σ ^ 2)) * ((p.1 ^ 2 + p.2 ^ 2) ^ 2 - (2 * α / a) * (p.1 ^ 2 + p.2 ^ 2)))

/-- Definitional expansion of `cartesianUnnorm`. -/
theorem cartesianUnnorm_def (a α σ : ℝ) (p : ℝ × ℝ) :
    cartesianUnnorm a α σ p =
      Real.exp
        (-(a / (2 * σ ^ 2)) * ((p.1 ^ 2 + p.2 ^ 2) ^ 2 - (2 * α / a) * (p.1 ^ 2 + p.2 ^ 2))) := rfl

/-- Evaluation of `cartesianUnnorm`. -/
@[simp, grind =]
theorem cartesianUnnorm_apply (a α σ x y : ℝ) :
    cartesianUnnorm a α σ (x, y) =
      Real.exp (-(a / (2 * σ ^ 2)) * ((x ^ 2 + y ^ 2) ^ 2 - (2 * α / a) * (x ^ 2 + y ^ 2))) := rfl

/-- True Cartesian normalizing constant
`√(2a) / (σ π^{3/2} exp(α² / (2 a σ²)) erfc(-α / √(2 a σ²)))` for `cartesianUnnorm`. -/
def cartesianNormFactor (a α σ : ℝ) : ℝ :=
  Real.sqrt (2 * a) /
    (σ * Real.pi ^ ((3 : ℝ) / 2) * Real.exp (α ^ 2 / (2 * a * σ ^ 2)) *
      TauCeti.Real.erfc (-α / Real.sqrt (2 * a * σ ^ 2)))

/-- Definitional expansion of `cartesianNormFactor`. -/
theorem cartesianNormFactor_def (a α σ : ℝ) :
    cartesianNormFactor a α σ =
      Real.sqrt (2 * a) /
        (σ * Real.pi ^ ((3 : ℝ) / 2) * Real.exp (α ^ 2 / (2 * a * σ ^ 2)) *
          TauCeti.Real.erfc (-α / Real.sqrt (2 * a * σ ^ 2))) := rfl

/-- Uncorrected Cartesian prefactor `2 √(2a) / (σ √π erfc(-α / √(2 a σ²)))` omitting the
`2π exp(α² / (2 a σ²))` factor. -/
def delrIncorrectNormFactor (a α σ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * a) /
    (σ * Real.sqrt Real.pi * TauCeti.Real.erfc (-α / Real.sqrt (2 * a * σ ^ 2)))

/-- Definitional expansion of `delrIncorrectNormFactor`. -/
theorem delrIncorrectNormFactor_def (a α σ : ℝ) :
    delrIncorrectNormFactor a α σ =
      2 * Real.sqrt (2 * a) /
        (σ * Real.sqrt Real.pi * TauCeti.Real.erfc (-α / Real.sqrt (2 * a * σ ^ 2))) := rfl

/-- Strict positivity of `cartesianNormFactor a α σ` for `0 < a` and `0 < σ`. -/
theorem cartesianNormFactor_pos {a : ℝ} (α : ℝ) {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    0 < cartesianNormFactor a α σ := by
  rw [cartesianNormFactor_def]
  have hpi : 0 < Real.pi ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have herfc := TauCeti.Real.erfc_pos (-α / Real.sqrt (2 * a * σ ^ 2))
  positivity

/-- Polar-coordinate identity `∫_{ℝ²} cartesianUnnorm a α σ = π * radialNormConst` (`a, σ > 0`). -/
theorem integral_cartesianUnnorm_eq_pi_mul_radialNormConst {a : ℝ} (α : ℝ) {σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) :
    (∫ p : ℝ × ℝ, cartesianUnnorm a α σ p) = Real.pi * radialNormConst α a σ := by
  rw [← integral_comp_polarCoord_symm (cartesianUnnorm a α σ), polarCoord_target]
  have hcongr : (∫ q : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        q.1 • cartesianUnnorm a α σ (polarCoord.symm q)) =
      ∫ q : ℝ × ℝ, ((1 / 2 : ℝ) * radialUnnorm α a σ q.1) * (1 : ℝ)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ hq ↦ ?_
    simp only [polarCoord_symm_apply, cartesianUnnorm_apply, smul_eq_mul, mul_one]
    rw [radialUnnorm_of_pos α a σ hq.1,
      show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ,
      show -(a / (2 * σ ^ 2)) * ((r ^ 2) ^ 2 - 2 * α / a * r ^ 2) =
        α / σ ^ 2 * r ^ 2 - a / (2 * σ ^ 2) * r ^ 4 by field_simp [ha.ne', hσ.ne']; ring]
    ring
  rw [hcongr, integral_prod_mul (f := fun r ↦ (1 / 2 : ℝ) * radialUnnorm α a σ r)
    (g := fun _ ↦ (1 : ℝ)), integral_const_mul, ← radialNormConst_def]
  have hθ_int : (∫ _ : ℝ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]; ring
  rw [hθ_int]; ring

private lemma pi_rpow_three_halves : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Exact 2D Cartesian normalization `cartesianNormFactor a α σ * ∫ cartesianUnnorm a α σ = 1`. -/
theorem cartesianNormFactor_mul_integral_cartesianUnnorm {a : ℝ} (α : ℝ) {σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) :
    cartesianNormFactor a α σ * (∫ p : ℝ × ℝ, cartesianUnnorm a α σ p) = 1 := by
  rw [integral_cartesianUnnorm_eq_pi_mul_radialNormConst α ha hσ,
    radialNormConst_eq_of_pos_a α ha hσ, cartesianNormFactor_def, pi_rpow_three_halves,
    show Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) = Real.sqrt Real.pi * σ / Real.sqrt (2 * a) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le],
    neg_div]
  have h2a_ne : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_ne : TauCeti.Real.erfc (-(α / Real.sqrt (2 * a * σ ^ 2))) ≠ 0 :=
    (TauCeti.Real.erfc_pos _).ne'
  have hexp_ne : Real.exp (α ^ 2 / (2 * a * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [h2a_ne, hσ.ne', Real.pi_pos.ne', hspi_ne, herfc_ne, hexp_ne]

/-- Exact ratio `delrIncorrectNormFactor a α σ / cartesianNormFactor a α σ =
2π exp(α² / (2 a σ²))`. -/
theorem delrIncorrectNormFactor_div_cartesianNormFactor {a : ℝ} (α : ℝ) {σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) :
    delrIncorrectNormFactor a α σ / cartesianNormFactor a α σ =
      2 * Real.pi * Real.exp (α ^ 2 / (2 * a * σ ^ 2)) := by
  rw [delrIncorrectNormFactor_def, cartesianNormFactor_def, pi_rpow_three_halves, neg_div]
  have h2a_ne : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_ne : TauCeti.Real.erfc (-(α / Real.sqrt (2 * a * σ ^ 2))) ≠ 0 :=
    (TauCeti.Real.erfc_pos _).ne'
  have hexp_ne : Real.exp (α ^ 2 / (2 * a * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [h2a_ne, hσ.ne', Real.pi_pos.ne', hspi_ne, herfc_ne, hexp_ne]

/-- As `α → 0` for fixed `0 < a, 0 < σ`, the normalization ratio converges to `2π`. -/
theorem tendsto_delrRatio_nhds_zero {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (fun α : ℝ ↦ delrIncorrectNormFactor a α σ / cartesianNormFactor a α σ)
      (𝓝 0) (𝓝 (2 * Real.pi)) := by
  rw [funext fun α ↦ delrIncorrectNormFactor_div_cartesianNormFactor α ha hσ]
  have hcont : Continuous (fun α : ℝ ↦ 2 * Real.pi * Real.exp (α ^ 2 / (2 * a * σ ^ 2))) := by
    fun_prop
  simpa using hcont.tendsto 0

/-- As `σ → +∞` for fixed `0 < a` and `α : ℝ`, the normalization ratio converges to `2π`. -/
theorem tendsto_delrRatio_sigma_atTop {a : ℝ} (α : ℝ) (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ delrIncorrectNormFactor a α σ / cartesianNormFactor a α σ)
      atTop (𝓝 (2 * Real.pi)) := by
  have hev : (fun σ : ℝ ↦ delrIncorrectNormFactor a α σ / cartesianNormFactor a α σ) =ᶠ[atTop]
      fun σ : ℝ ↦ 2 * Real.pi * Real.exp (α ^ 2 / (2 * a * σ ^ 2)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with σ hσ
    exact delrIncorrectNormFactor_div_cartesianNormFactor α ha hσ
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun σ : ℝ ↦ (2 * a * σ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hdiv : Tendsto (fun σ : ℝ ↦ α ^ 2 / (2 * a * σ ^ 2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (α ^ 2)
  simpa using (Real.continuous_exp.tendsto 0).comp hdiv |>.const_mul (2 * Real.pi)

end Papers.arxiv_2312_03962
