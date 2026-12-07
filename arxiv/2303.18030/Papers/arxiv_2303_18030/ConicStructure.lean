module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Keeler, Darren Crowdy, "Exact
   solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a
   linear shear current", arXiv:2303.18030 (v1), https://arxiv.org/abs/2303.18030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Filter
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2303_18030.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Conic Structure, Asymptotic Limits, and Free-Surface Geometry

Formalization of the algebraic structure of the bivariate conic equilibrium system `(31)`–`(35)`,
free-surface parameterization, cusp criteria, and exact closed-form symmetric staggered branch.

## Main declarations

- `Papers.arxiv_2303_18030.isAdmissibleParams_ne`: nonvanishing of leading conic coefficients
  `λ₂, λ₃, μ₁, μ₃` and denominators `(a - b)(a b - 1)` for admissible parameters.
- `Papers.arxiv_2303_18030.conicPoly1_discriminant_pos`, `conicPoly2_discriminant_pos`:
  strictly positive conic discriminants showing both curves are hyperbolae.
- `Papers.arxiv_2303_18030.resultant_quartic_coeff_eq_zero`, `reducedCubicB`,
  `reducedCubicB_eq_cubic`, `conicSystem_iff_reducedCubicB`: quartic-to-cubic resultant
  degeneracy `(32)` and explicit cubic reduction in `B`.
- `Papers.arxiv_2303_18030.oblique_asymptote_ratio_eq`, `oblique_asymptote_slope_eq`,
  `conic_asymptotes_geometry`: perpendicular and parallel asymptote geometry `(33)`.
- `Papers.arxiv_2303_18030.hatLambda2`..`hatMu4`, `coalescence_limit_solutions_iff`:
  coalescence limit `a - b → 0` (, `(34)`).
- `Papers.arxiv_2303_18030.tendsto_A_nhdsWithin_neg_one`,
  `tendsto_B_nhdsWithin_neg_one`: near-wall limit `a, b → -1` (, `(35)`).
- `Papers.arxiv_2303_18030.vortexConformalMap_unitCircle_eq`,
  `vortexConformalMapDeriv_one_eq_zero_iff`, `vortexConformalMapDeriv_neg_one_eq_zero_iff`:
  unit-circle free-surface profile and boundary cusp criteria (Sections 6.1–6.2).
- `Papers.arxiv_2303_18030.symmetricStaggeredA`,
  `symmetricStaggered_solves_conicSystem`, `staggered_nonvacuity_witness`,
  `inline_nonvacuity_witness`: closed-form symmetric staggered branch `b = -a` and existence of
  real equilibria in both staggered and inline regimes.

## Source correspondence

- `multiple_vortices_submitted.tex` (`arXiv:2303.18030v1`),
  Section 5 and Sections 6.1–6.2.
-/

public section

namespace Papers.arxiv_2303_18030

open Filter Topology

section Section5Algebra

private lemma sq_sub_one_pos_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : 0 < x ^ 2 - 1 := by
  have h1 : 1 < x ^ 2 := by
    have : 1 ^ 2 < |x| ^ 2 := sq_lt_sq.mpr (by simpa using hx)
    simpa [sq_abs] using this
  linarith

private lemma ne_zero_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : x ≠ 0 := by
  intro h0
  rw [h0, abs_zero] at hx
  linarith

private lemma mul_sub_one_ne_zero_of_one_lt_abs {a b : ℝ} (ha : 1 < |a|) (hb : 1 < |b|) :
    a * b - 1 ≠ 0 := by
  have hab : 1 < |a * b| := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  intro h0
  have : a * b = 1 := sub_eq_zero.mp h0
  rw [this, abs_one] at hab
  linarith

/-- Nonvanishing of `(a - b) * (a * b - 1)` and leading conic coefficients `λ₂, λ₃, μ₁, μ₃`
for admissible parameters `|a| > 1`, `|b| > 1`, `a ≠ b` (Section 5, ). -/
theorem isAdmissibleParams_ne {a b : ℝ} (h : IsAdmissibleParams a b) :
    (a - b) * (a * b - 1) ≠ 0 ∧
      lambda2 a b ≠ 0 ∧ lambda3 a b ≠ 0 ∧ mu1 a b ≠ 0 ∧ mu3 a b ≠ 0 := by
  rcases (isAdmissibleParams_iff a b).mp h with ⟨ha, hb, hab⟩
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have hb0 : b ≠ 0 := ne_zero_of_one_lt_abs hb
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have hb2 : b ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs hb)
  have hab_sub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_sub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_mul : a * b - 1 ≠ 0 := mul_sub_one_ne_zero_of_one_lt_abs ha hb
  refine ⟨mul_ne_zero hab_sub hab_mul, ?_, ?_, ?_, ?_⟩
  · rw [lambda2_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 ha0)) ha2)
      (mul_ne_zero hab_sub (pow_ne_zero 3 hab_mul))
  · rw [lambda3_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 ha0)) hb2)
      (mul_ne_zero hab_sub (pow_ne_zero 3 hab_mul))
  · rw [mu1_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 hb0)) hb2)
      (mul_ne_zero hba_sub (pow_ne_zero 3 hab_mul))
  · rw [mu3_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 hb0)) ha2)
      (mul_ne_zero hba_sub (pow_ne_zero 3 hab_mul))

/-- The first conic equation in `(31)` has strictly positive discriminant `λ₃² - 4 λ₁ λ₂ > 0`,
so it defines a hyperbola in the `(A, B)` plane (Section 5). -/
theorem conicPoly1_discriminant_pos {a b : ℝ} (h : IsAdmissibleParams a b) :
    0 < lambda3 a b ^ 2 - 4 * lambda1 a b * lambda2 a b := by
  have hl3 : lambda3 a b ≠ 0 := (isAdmissibleParams_ne h).2.2.1
  rw [lambda1_apply]
  have hsq : 0 < lambda3 a b ^ 2 := sq_pos_of_ne_zero hl3
  linarith

/-- The second conic equation in `(31)` has strictly positive discriminant `μ₃² - 4 μ₁ μ₂ > 0`,
so it also defines a hyperbola in the `(A, B)` plane (Section 5). -/
theorem conicPoly2_discriminant_pos {a b : ℝ} (h : IsAdmissibleParams a b) :
    0 < mu3 a b ^ 2 - 4 * mu1 a b * mu2 a b := by
  have hm3 : mu3 a b ≠ 0 := (isAdmissibleParams_ne h).2.2.2.2
  rw [mu2_apply]
  have hsq : 0 < mu3 a b ^ 2 := sq_pos_of_ne_zero hm3
  linarith

/-- Quartic-to-cubic resultant degeneracy `μ₁ λ₂² - μ₃ λ₂ λ₃ = 0` (, Eq. (32)),
causing the `B⁴` coefficient to vanish identically upon eliminating `A`. -/
theorem resultant_quartic_coeff_eq_zero (a b : ℝ) :
    mu1 a b * lambda2 a b ^ 2 - mu3 a b * lambda2 a b * lambda3 a b = 0 := by
  simp only [mu1_apply, mu3_apply, lambda2_apply, lambda3_apply]
  ring

/-- Cleared polynomial in `B` obtained by eliminating `A` from `conicPoly1 = 0` and substituting
into `conicPoly2` (Section 5). -/
noncomputable def reducedCubicB (a b B : ℝ) : ℝ :=
  mu1 a b * (lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) ^ 2 -
    (mu3 a b * B + mu4 a b) * (lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) *
      (lambda3 a b * B + lambda4 a b) +
    (mu5 a b * B + mu6 a b) * (lambda3 a b * B + lambda4 a b) ^ 2

@[simp]
theorem reducedCubicB_apply (a b B : ℝ) :
    reducedCubicB a b B =
      mu1 a b * (lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) ^ 2 -
        (mu3 a b * B + mu4 a b) * (lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) *
          (lambda3 a b * B + lambda4 a b) +
        (mu5 a b * B + mu6 a b) * (lambda3 a b * B + lambda4 a b) ^ 2 := by rfl

/-- Explicit cubic expansion of `reducedCubicB a b B` showing its `B⁴` term vanishes identically
by Eq. (32), so `reducedCubicB` is a polynomial of degree at most `3` in `B`. -/
theorem reducedCubicB_eq_cubic (a b B : ℝ) :
    reducedCubicB a b B =
      (2 * mu1 a b * lambda2 a b * lambda5 a b -
          mu3 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) -
          mu4 a b * lambda2 a b * lambda3 a b + mu5 a b * lambda3 a b ^ 2) * B ^ 3 +
        (mu1 a b * (lambda5 a b ^ 2 + 2 * lambda2 a b * lambda6 a b) -
          mu3 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) -
          mu4 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) +
          2 * mu5 a b * lambda3 a b * lambda4 a b + mu6 a b * lambda3 a b ^ 2) * B ^ 2 +
        (2 * mu1 a b * lambda5 a b * lambda6 a b - mu3 a b * lambda4 a b * lambda6 a b -
          mu4 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) +
          mu5 a b * lambda4 a b ^ 2 + 2 * mu6 a b * lambda3 a b * lambda4 a b) * B +
        (mu1 a b * lambda6 a b ^ 2 - mu4 a b * lambda4 a b * lambda6 a b +
          mu6 a b * lambda4 a b ^ 2) := by
  have hdeg :
      reducedCubicB a b B =
        (mu1 a b * lambda2 a b ^ 2 - mu3 a b * lambda2 a b * lambda3 a b) * B ^ 4 +
          (2 * mu1 a b * lambda2 a b * lambda5 a b -
              mu3 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) -
              mu4 a b * lambda2 a b * lambda3 a b + mu5 a b * lambda3 a b ^ 2) * B ^ 3 +
            (mu1 a b * (lambda5 a b ^ 2 + 2 * lambda2 a b * lambda6 a b) -
              mu3 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) -
              mu4 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) +
              2 * mu5 a b * lambda3 a b * lambda4 a b + mu6 a b * lambda3 a b ^ 2) * B ^ 2 +
            (2 * mu1 a b * lambda5 a b * lambda6 a b - mu3 a b * lambda4 a b * lambda6 a b -
              mu4 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) +
              mu5 a b * lambda4 a b ^ 2 + 2 * mu6 a b * lambda3 a b * lambda4 a b) * B +
            (mu1 a b * lambda6 a b ^ 2 - mu4 a b * lambda4 a b * lambda6 a b +
              mu6 a b * lambda4 a b ^ 2) := by
    simp only [reducedCubicB_apply]
    ring
  rw [hdeg, resultant_quartic_coeff_eq_zero, zero_mul, zero_add]

/-- Equivalence between the coupled conic system `(31)` and the reduced cubic equation in `B`
whenever `λ₃ B + λ₄ ≠ 0` (Section 5). -/
theorem conicSystem_iff_reducedCubicB {a b A B : ℝ}
    (hq : lambda3 a b * B + lambda4 a b ≠ 0) :
    (conicPoly1 a b A B = 0 ∧ conicPoly2 a b A B = 0) ↔
      (A = -(lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) /
          (lambda3 a b * B + lambda4 a b) ∧
        reducedCubicB a b B = 0) := by
  have h1 :
      conicPoly1 a b A B = 0 ↔
        A = -(lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) /
          (lambda3 a b * B + lambda4 a b) := by
    simp only [conicPoly1_apply, lambda1_apply, zero_mul, zero_add]
    constructor
    · intro heq
      rw [eq_div_iff hq]
      linarith
    · intro hA
      rw [hA]
      have hq' : B * lambda3 a b + lambda4 a b ≠ 0 := by
        simpa [mul_comm] using hq
      field_simp [hq']
      ring
  constructor
  · rintro ⟨hc1, hc2⟩
    have hA := h1.mp hc1
    refine ⟨hA, ?_⟩
    have hmul : (lambda3 a b * B + lambda4 a b) ^ 2 * conicPoly2 a b A B = 0 := by
      rw [hc2, mul_zero]
    rw [hA] at hmul
    have hrel :
        (lambda3 a b * B + lambda4 a b) ^ 2 *
          conicPoly2 a b
            (-(lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b) /
              (lambda3 a b * B + lambda4 a b)) B = reducedCubicB a b B := by
      simp only [conicPoly2_apply, mu2_apply, reducedCubicB_apply]
      field_simp [hq]
      ring
    rwa [hrel] at hmul
  · rintro ⟨hA, hred⟩
    refine ⟨h1.mpr hA, ?_⟩
    have hrel :
        (lambda3 a b * B + lambda4 a b) ^ 2 * conicPoly2 a b A B = reducedCubicB a b B := by
      rw [hA]
      simp only [conicPoly2_apply, mu2_apply, reducedCubicB_apply]
      field_simp [hq]
      ring
    rw [hred] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 2 hq)

/-- Equality of oblique asymptote ratios `-λ₂ / λ₃ = -μ₃ / μ₁ = (1 - a²) / (b² - 1)`
(, Eq. (33)). -/
theorem oblique_asymptote_ratio_eq {a b : ℝ} (h : IsAdmissibleParams a b) :
    -lambda2 a b / lambda3 a b = -mu3 a b / mu1 a b ∧
      -lambda2 a b / lambda3 a b = (1 - a ^ 2) / (b ^ 2 - 1) := by
  rcases (isAdmissibleParams_iff a b).mp h with ⟨ha, hb, hab⟩
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have hb0 : b ≠ 0 := ne_zero_of_one_lt_abs hb
  have hb2 : b ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs hb)
  have hab_sub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_sub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_mul : a * b - 1 ≠ 0 := mul_sub_one_ne_zero_of_one_lt_abs ha hb
  refine ⟨?_, ?_⟩
  · simp only [lambda2_apply, lambda3_apply, mu1_apply, mu3_apply]
    field_simp [ha0, hb0, hb2, hab_sub, hba_sub, hab_mul]
  · simp only [lambda2_apply, lambda3_apply]
    field_simp [ha0, hb2, hab_sub, hab_mul]
    ring

/-- Equality of oblique asymptote slopes `-λ₃ / λ₂ = -μ₁ / μ₃ = (1 - b²) / (a² - 1)` in the
`(A, B)` plane (, Eq. (33)). -/
theorem oblique_asymptote_slope_eq {a b : ℝ} (h : IsAdmissibleParams a b) :
    -lambda3 a b / lambda2 a b = -mu1 a b / mu3 a b ∧
      -lambda3 a b / lambda2 a b = (1 - b ^ 2) / (a ^ 2 - 1) := by
  rcases (isAdmissibleParams_iff a b).mp h with ⟨ha, hb, hab⟩
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have hb0 : b ≠ 0 := ne_zero_of_one_lt_abs hb
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have hab_sub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_sub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_mul : a * b - 1 ≠ 0 := mul_sub_one_ne_zero_of_one_lt_abs ha hb
  refine ⟨?_, ?_⟩
  · simp only [lambda2_apply, lambda3_apply, mu1_apply, mu3_apply]
    field_simp [ha0, hb0, ha2, hab_sub, hba_sub, hab_mul]
  · simp only [lambda2_apply, lambda3_apply]
    field_simp [ha0, ha2, hab_sub, hab_mul]
    ring

/-- Principal quadratic factorizations of `conicPoly1` and `conicPoly2` exhibiting one pair of
orthogonal asymptotes (`B = 0` horizontal and `A = 0` vertical) and one pair of parallel oblique
asymptotes (, Eq. (33)). -/
theorem conic_asymptotes_geometry {a b A B : ℝ} (h : IsAdmissibleParams a b) :
    (lambda1 a b * A ^ 2 + lambda2 a b * B ^ 2 + lambda3 a b * A * B =
        B * (lambda2 a b * B + lambda3 a b * A)) ∧
      (mu1 a b * A ^ 2 + mu2 a b * B ^ 2 + mu3 a b * A * B =
        A * (mu1 a b * A + mu3 a b * B)) ∧
      ((1 : ℝ) * 0 + 0 * 1 = 0) ∧
      (lambda2 a b * (-mu1 a b) - (-lambda3 a b) * mu3 a b = 0) ∧
      (-lambda3 a b / lambda2 a b = (1 - b ^ 2) / (a ^ 2 - 1)) ∧
      (-mu1 a b / mu3 a b = (1 - b ^ 2) / (a ^ 2 - 1)) := by
  have hslopes := oblique_asymptote_slope_eq h
  refine ⟨?_, ?_, by norm_num, ?_, hslopes.2, hslopes.1.symm.trans hslopes.2⟩
  · simp only [lambda1_apply]
    ring
  · simp only [mu2_apply]
    ring
  · have hdeg := resultant_quartic_coeff_eq_zero a b
    have hl2 : lambda2 a b ≠ 0 := (isAdmissibleParams_ne h).2.1
    have hlin : lambda2 a b * (mu1 a b * lambda2 a b - mu3 a b * lambda3 a b) = 0 := by
      linarith
    have hzero : mu1 a b * lambda2 a b - mu3 a b * lambda3 a b = 0 :=
      (mul_eq_zero.mp hlin).resolve_left hl2
    linarith

end Section5Algebra

section Section5Limits

/-- Rescaled coalescence limit coefficient `\hat{\lambda}_2 = \lim_{b \to a} (a - b) \lambda_2`
(, Eq. (34)). -/
noncomputable def hatLambda2 (a : ℝ) : ℝ :=
  2 * a ^ 4 / (a ^ 2 - 1) ^ 2

@[simp]
theorem hatLambda2_apply (a : ℝ) : hatLambda2 a = 2 * a ^ 4 / (a ^ 2 - 1) ^ 2 := by rfl

/-- Rescaled coalescence limit coefficient `\hat{\lambda}_3 = \lim_{b \to a} (a - b) \lambda_3`
(, Eq. (34)). -/
noncomputable def hatLambda3 (a : ℝ) : ℝ :=
  2 * a ^ 4 / (a ^ 2 - 1) ^ 2

@[simp]
theorem hatLambda3_apply (a : ℝ) : hatLambda3 a = 2 * a ^ 4 / (a ^ 2 - 1) ^ 2 := by rfl

/-- Rescaled coalescence limit coefficient `\hat{\lambda}_5 = \lim_{b \to a} (a - b) \lambda_5`
(, Eq. (34)). -/
noncomputable def hatLambda5 (a : ℝ) : ℝ :=
  -2 * a ^ 3

@[simp]
theorem hatLambda5_apply (a : ℝ) : hatLambda5 a = -2 * a ^ 3 := by rfl

/-- Rescaled coalescence limit coefficient `\hat{\mu}_1 = \lim_{b \to a} (a - b) \mu_1`
(, Eq. (34)). -/
noncomputable def hatMu1 (a : ℝ) : ℝ :=
  -2 * a ^ 4 / (a ^ 2 - 1) ^ 2

@[simp]
theorem hatMu1_apply (a : ℝ) : hatMu1 a = -2 * a ^ 4 / (a ^ 2 - 1) ^ 2 := by rfl

/-- Rescaled coalescence limit coefficient `\hat{\mu}_3 = \lim_{b \to a} (a - b) \mu_3`
(, Eq. (34)). -/
noncomputable def hatMu3 (a : ℝ) : ℝ :=
  -2 * a ^ 4 / (a ^ 2 - 1) ^ 2

@[simp]
theorem hatMu3_apply (a : ℝ) : hatMu3 a = -2 * a ^ 4 / (a ^ 2 - 1) ^ 2 := by rfl

/-- Rescaled coalescence limit coefficient `\hat{\mu}_4 = \lim_{b \to a} (a - b) \mu_4`
(, Eq. (34)). -/
noncomputable def hatMu4 (a : ℝ) : ℝ :=
  2 * a ^ 3

@[simp]
theorem hatMu4_apply (a : ℝ) : hatMu4 a = 2 * a ^ 3 := by rfl

/-- Coalescence limits of `(a - b) * lambda_i a b` as `b → a` (, Eq. (34)). -/
theorem tendsto_sub_mul_lambdas {a : ℝ} (ha : 1 < |a|) :
    Tendsto (fun b ↦ (a - b) * lambda2 a b) (𝓝[≠] a) (𝓝 (hatLambda2 a)) ∧
      Tendsto (fun b ↦ (a - b) * lambda3 a b) (𝓝[≠] a) (𝓝 (hatLambda3 a)) ∧
      Tendsto (fun b ↦ (a - b) * lambda4 a b) (𝓝[≠] a) (𝓝 0) ∧
      Tendsto (fun b ↦ (a - b) * lambda5 a b) (𝓝[≠] a) (𝓝 (hatLambda5 a)) ∧
      Tendsto (fun b ↦ (a - b) * lambda6 a b) (𝓝[≠] a) (𝓝 0) := by
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have hd : a * a - 1 ≠ 0 := by simpa [sq] using ha2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq :
        (fun b ↦ (a - b) * lambda2 a b) =ᶠ[𝓝[≠] a]
          fun b ↦ 2 * a ^ 4 * (a ^ 2 - 1) / (a * b - 1) ^ 3 := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hba : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      simp only [lambda2_apply]
      field_simp [hba]
    refine Tendsto.congr' heq.symm ?_
    have hlim :
        Tendsto (fun b ↦ 2 * a ^ 4 * (a ^ 2 - 1) / (a * b - 1) ^ 3) (𝓝[≠] a)
          (𝓝 (2 * a ^ 4 * (a ^ 2 - 1) / (a * a - 1) ^ 3)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      fun_prop (disch := exact pow_ne_zero 3 hd)
    convert hlim using 2
    simp only [hatLambda2_apply]
    field_simp [ha2]
  · have heq :
        (fun b ↦ (a - b) * lambda3 a b) =ᶠ[𝓝[≠] a]
          fun b ↦ 2 * a ^ 4 * (b ^ 2 - 1) / (a * b - 1) ^ 3 := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hba : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      simp only [lambda3_apply]
      field_simp [hba]
    refine Tendsto.congr' heq.symm ?_
    have hlim :
        Tendsto (fun b ↦ 2 * a ^ 4 * (b ^ 2 - 1) / (a * b - 1) ^ 3) (𝓝[≠] a)
          (𝓝 (2 * a ^ 4 * (a ^ 2 - 1) / (a * a - 1) ^ 3)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      fun_prop (disch := exact pow_ne_zero 3 hd)
    convert hlim using 2
    simp only [hatLambda3_apply]
    field_simp [ha2]
  · have hlim :
        Tendsto (fun b ↦ (a - b) * lambda4 a b) (𝓝[≠] a)
          (𝓝 ((a - a) * lambda4 a a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      simp only [lambda4_apply]
      fun_prop
    simpa using hlim
  · have heq :
        (fun b ↦ (a - b) * lambda5 a b) =ᶠ[𝓝[≠] a]
          fun b ↦
            2 * a ^ 3 *
              (a * b + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * b + a ^ 2 -
                a * b * Real.log (a ^ 2) - 1) / (a * b - 1) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hba : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      simp only [lambda5_apply]
      field_simp [hba]
    refine Tendsto.congr' heq.symm ?_
    have hlim :
        Tendsto
          (fun b ↦
            2 * a ^ 3 *
              (a * b + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * b + a ^ 2 -
                a * b * Real.log (a ^ 2) - 1) / (a * b - 1) ^ 2)
          (𝓝[≠] a)
          (𝓝 (2 * a ^ 3 *
            (a * a + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * a + a ^ 2 -
              a * a * Real.log (a ^ 2) - 1) / (a * a - 1) ^ 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      fun_prop (disch := exact pow_ne_zero 2 hd)
    convert hlim using 2
    simp only [hatLambda5_apply]
    field_simp [ha2]
    ring
  · have hlim :
        Tendsto (fun b ↦ (a - b) * lambda6 a b) (𝓝[≠] a)
          (𝓝 ((a - a) * lambda6 a a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      simp only [lambda6_apply]
      fun_prop
    simpa using hlim

/-- Coalescence limits of `(a - b) * mu_i a b` as `b → a` (, Eq. (34)). -/
theorem tendsto_sub_mul_mus {a : ℝ} (ha : 1 < |a|) :
    Tendsto (fun b ↦ (a - b) * mu1 a b) (𝓝[≠] a) (𝓝 (hatMu1 a)) ∧
      Tendsto (fun b ↦ (a - b) * mu3 a b) (𝓝[≠] a) (𝓝 (hatMu3 a)) ∧
      Tendsto (fun b ↦ (a - b) * mu4 a b) (𝓝[≠] a) (𝓝 (hatMu4 a)) ∧
      Tendsto (fun b ↦ (a - b) * mu5 a b) (𝓝[≠] a) (𝓝 0) ∧
      Tendsto (fun b ↦ (a - b) * mu6 a b) (𝓝[≠] a) (𝓝 0) := by
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have hd : a * a - 1 ≠ 0 := by simpa [sq] using ha2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq :
        (fun b ↦ (a - b) * mu1 a b) =ᶠ[𝓝[≠] a]
          fun b ↦ -2 * b ^ 4 * (b ^ 2 - 1) / (a * b - 1) ^ 3 := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hb
      simp only [mu1_apply]
      field_simp [hba]
      ring
    refine Tendsto.congr' heq.symm ?_
    have hlim :
        Tendsto (fun b ↦ -2 * b ^ 4 * (b ^ 2 - 1) / (a * b - 1) ^ 3) (𝓝[≠] a)
          (𝓝 (-2 * a ^ 4 * (a ^ 2 - 1) / (a * a - 1) ^ 3)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      fun_prop (disch := exact pow_ne_zero 3 hd)
    convert hlim using 2
    simp only [hatMu1_apply]
    field_simp [ha2]
  · have heq :
        (fun b ↦ (a - b) * mu3 a b) =ᶠ[𝓝[≠] a]
          fun b ↦ -2 * b ^ 4 * (a ^ 2 - 1) / (a * b - 1) ^ 3 := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hb
      simp only [mu3_apply]
      field_simp [hba]
      ring
    refine Tendsto.congr' heq.symm ?_
    have hlim :
        Tendsto (fun b ↦ -2 * b ^ 4 * (a ^ 2 - 1) / (a * b - 1) ^ 3) (𝓝[≠] a)
          (𝓝 (-2 * a ^ 4 * (a ^ 2 - 1) / (a * a - 1) ^ 3)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      fun_prop (disch := exact pow_ne_zero 3 hd)
    convert hlim using 2
    simp only [hatMu3_apply]
    field_simp [ha2]
  · have heq :
        (fun b ↦ (a - b) * mu4 a b) =ᶠ[𝓝[≠] a]
          fun b ↦
            -2 * b ^ 3 *
              (a * b + b ^ 2 * Real.log (b ^ 2) - b ^ 3 * a + b ^ 2 -
                a * b * Real.log (b ^ 2) - 1) / (a * b - 1) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hb
      simp only [mu4_apply]
      field_simp [hba]
      ring
    refine Tendsto.congr' heq.symm ?_
    have hlim :
        Tendsto
          (fun b ↦
            -2 * b ^ 3 *
              (a * b + b ^ 2 * Real.log (b ^ 2) - b ^ 3 * a + b ^ 2 -
                a * b * Real.log (b ^ 2) - 1) / (a * b - 1) ^ 2)
          (𝓝[≠] a)
          (𝓝 (-2 * a ^ 3 *
            (a * a + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * a + a ^ 2 -
              a * a * Real.log (a ^ 2) - 1) / (a * a - 1) ^ 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      have hlog : ContinuousAt (fun b : ℝ ↦ Real.log (b ^ 2)) a :=
        (continuous_pow 2).continuousAt.log (pow_ne_zero 2 ha0)
      fun_prop (disch := first | exact hlog | exact pow_ne_zero 2 hd | exact ha0)
    convert hlim using 2
    simp only [hatMu4_apply]
    field_simp [ha2]
    ring
  · have hlim :
        Tendsto (fun b ↦ (a - b) * mu5 a b) (𝓝[≠] a)
          (𝓝 ((a - a) * mu5 a a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      simp only [mu5_apply]
      have hlog : ContinuousAt (fun b : ℝ ↦ Real.log (b ^ 2)) a :=
        (continuous_pow 2).continuousAt.log (pow_ne_zero 2 ha0)
      fun_prop (disch := first | exact hlog | exact pow_ne_zero 2 ha2 | exact ha0)
    simpa using hlim
  · have hlim :
        Tendsto (fun b ↦ (a - b) * mu6 a b) (𝓝[≠] a)
          (𝓝 ((a - a) * mu6 a a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      simp only [mu6_apply]
      have hlog : ContinuousAt (fun b : ℝ ↦ Real.log (b ^ 2)) a :=
        (continuous_pow 2).continuousAt.log (pow_ne_zero 2 ha0)
      fun_prop (disch := first | exact hlog | exact ha0)
    simpa using hlim

/-- Determinant degeneracy `\hat{\lambda}_2 \hat{\mu}_3 - \hat{\lambda}_3 \hat{\mu}_1 = 0` in
the coalescence limit `a - b → 0` (, Eq. (34)). -/
theorem hat_determinant_eq_zero (a : ℝ) :
    hatLambda2 a * hatMu3 a - hatLambda3 a * hatMu1 a = 0 := by
  simp only [hatLambda2_apply, hatLambda3_apply, hatMu1_apply, hatMu3_apply]
  ring

/-- Complete characterization of real solutions `(A, B)` to the leading-order coalescence system
`(34)`: `(A, B) = (0, 0)` is the trivial solution, and any nontrivial branch satisfies the
degenerate coincident line `a (A + B) = (a² - 1)²`. -/
theorem coalescence_limit_solutions_iff {a A B : ℝ} (ha : 1 < |a|) :
    (hatLambda2 a * B ^ 2 + hatLambda3 a * A * B + hatLambda5 a * B = 0 ∧
        hatMu1 a * A ^ 2 + hatMu3 a * A * B + hatMu4 a * A = 0) ↔
      ((A = 0 ∧ B = 0) ∨ a * (A + B) = (a ^ 2 - 1) ^ 2) := by
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have hfac1 :
      hatLambda2 a * B ^ 2 + hatLambda3 a * A * B + hatLambda5 a * B =
        2 * a ^ 3 * B * (a * (A + B) - (a ^ 2 - 1) ^ 2) / (a ^ 2 - 1) ^ 2 := by
    simp only [hatLambda2_apply, hatLambda3_apply, hatLambda5_apply]
    field_simp [ha2]
    ring
  have hfac2 :
      hatMu1 a * A ^ 2 + hatMu3 a * A * B + hatMu4 a * A =
        -(2 * a ^ 3 * A * (a * (A + B) - (a ^ 2 - 1) ^ 2) / (a ^ 2 - 1) ^ 2) := by
    simp only [hatMu1_apply, hatMu3_apply, hatMu4_apply]
    field_simp [ha2]
    ring
  rw [hfac1, hfac2]
  have hd : (a ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 ha2
  have h2a : (2 : ℝ) * a ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 ha0)
  constructor
  · rintro ⟨heq1, heq2⟩
    have h1 : B = 0 ∨ a * (A + B) - (a ^ 2 - 1) ^ 2 = 0 := by
      have hm : 2 * a ^ 3 * B * (a * (A + B) - (a ^ 2 - 1) ^ 2) = 0 :=
        (div_eq_zero_iff.mp heq1).resolve_right hd
      rcases mul_eq_zero.mp hm with hB | hline
      · exact Or.inl ((mul_eq_zero.mp hB).resolve_left h2a)
      · exact Or.inr hline
    have h2 : A = 0 ∨ a * (A + B) - (a ^ 2 - 1) ^ 2 = 0 := by
      have hm : 2 * a ^ 3 * A * (a * (A + B) - (a ^ 2 - 1) ^ 2) = 0 :=
        (div_eq_zero_iff.mp (neg_eq_zero.mp heq2)).resolve_right hd
      rcases mul_eq_zero.mp hm with hA | hline
      · exact Or.inl ((mul_eq_zero.mp hA).resolve_left h2a)
      · exact Or.inr hline
    rcases h1 with hB | hline
    · rcases h2 with hA | hline
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr (sub_eq_zero.mp hline)
    · exact Or.inr (sub_eq_zero.mp hline)
  · rintro (⟨rfl, rfl⟩ | hline)
    · simp
    · have hsub : a * (A + B) - (a ^ 2 - 1) ^ 2 = 0 := sub_eq_zero.mpr hline
      simp [hsub]

/-- On any balanced branch `A + B = 0`, `(A, B) = (0, 0)` is the unique real solution of the
coalescence system `(34)`. -/
theorem coalescence_limit_unique_balanced {a A B : ℝ} (ha : 1 < |a|) (hbal : A + B = 0)
    (hsol :
      hatLambda2 a * B ^ 2 + hatLambda3 a * A * B + hatLambda5 a * B = 0 ∧
        hatMu1 a * A ^ 2 + hatMu3 a * A * B + hatMu4 a * A = 0) :
    A = 0 ∧ B = 0 := by
  rcases (coalescence_limit_solutions_iff ha).mp hsol with h0 | hline
  · exact h0
  · exfalso
    rw [hbal, mul_zero] at hline
    exact pow_ne_zero 2 (ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)) hline.symm

/-- Vanishing of the `(1 - a²)²`-rescaled first conic coefficients as `a → -1`
(, Eq. (35)). -/
theorem tendsto_rescaled_lambdas_neg_one {b : ℝ} (_hb : 1 < |b|) (hb_ne : b ≠ -1) :
    Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda2 a b) (𝓝 (-1)) (𝓝 0) ∧
      Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda3 a b) (𝓝 (-1)) (𝓝 0) ∧
      Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda4 a b) (𝓝 (-1)) (𝓝 0) ∧
      Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda5 a b) (𝓝 (-1)) (𝓝 0) ∧
      Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda6 a b) (𝓝 (-1)) (𝓝 0) := by
  have hd1 : (-1 : ℝ) - b ≠ 0 := by intro h0; apply hb_ne; linarith
  have hd2 : (-1 : ℝ) * b - 1 ≠ 0 := by intro h0; apply hb_ne; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlim :
        Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda2 a b) (𝓝 (-1))
          (𝓝 ((1 - (-1 : ℝ) ^ 2) ^ 2 * lambda2 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda2_apply]
      fun_prop (disch := exact mul_ne_zero hd1 (pow_ne_zero 3 hd2))
    simpa using hlim
  · have hlim :
        Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda3 a b) (𝓝 (-1))
          (𝓝 ((1 - (-1 : ℝ) ^ 2) ^ 2 * lambda3 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda3_apply]
      fun_prop (disch := exact mul_ne_zero hd1 (pow_ne_zero 3 hd2))
    simpa using hlim
  · have heq :
        (fun a ↦ (1 - a ^ 2) ^ 2 * lambda4 a b) =
          fun a ↦ a ^ 2 * (2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1) := by
      ext a
      by_cases ha1 : a ^ 2 - 1 = 0
      · have ha_sq : a ^ 2 = 1 := sub_eq_zero.mp ha1
        have ha4 : a ^ 4 = 1 := by linear_combination (a ^ 2 + 1) * ha_sq
        simp [lambda4_apply, ha_sq, ha4]
      · simp only [lambda4_apply]
        have hsq : (1 - a ^ 2) ^ 2 = (a ^ 2 - 1) ^ 2 := by ring
        rw [hsq]
        field_simp [ha1]
    rw [heq]
    have hlim :
        Tendsto (fun a ↦ a ^ 2 * (2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1)) (𝓝 (-1))
          (𝓝 ((-1 : ℝ) ^ 2 *
            (2 * (-1 : ℝ) ^ 2 * Real.log ((-1 : ℝ) ^ 2) - (-1 : ℝ) ^ 4 + 1))) := by
      refine ContinuousAt.tendsto ?_
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := exact hlog)
    convert hlim using 2
    norm_num
  · have hlim :
        Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda5 a b) (𝓝 (-1))
          (𝓝 ((1 - (-1 : ℝ) ^ 2) ^ 2 * lambda5 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda5_apply]
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact mul_ne_zero hd1 (pow_ne_zero 2 hd2) |
        exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    simpa using hlim
  · have hlim :
        Tendsto (fun a ↦ (1 - a ^ 2) ^ 2 * lambda6 a b) (𝓝 (-1))
          (𝓝 ((1 - (-1 : ℝ) ^ 2) ^ 2 * lambda6 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda6_apply]
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    simpa using hlim

private lemma log_cube_bound {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 3 / 2) :
    |2 * x * Real.log x - x ^ 2 + 1| ≤ 4 * |x - 1| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ 2 * t * Real.log t - t ^ 2 + 1
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.log t + 2 - 2 * t
  have hg'_bound : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ‖g' t‖ ≤ 4 * |t - 1| ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog_hi : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    have hlog_lo : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht0
    have h1 : g' t ≤ 0 := by dsimp only [g']; linarith
    have h2 : -4 * |t - 1| ^ 2 ≤ g' t := by
      rw [sq_abs, ← mul_le_mul_iff_right₀ ht0]
      have hmul : (2 * (1 - t⁻¹) + 2 - 2 * t) * t = -2 * (t - 1) ^ 2 := by
        field_simp [ne_of_gt ht0]
        ring
      have hlo : (2 * (1 - t⁻¹) + 2 - 2 * t) * t ≤ g' t * t := by
        gcongr
        dsimp only [g']
        linarith
      nlinarith [ht.1, sq_nonneg (t - 1)]
    rw [Real.norm_eq_abs, abs_of_nonpos h1]
    linarith
  have hderiv : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s * Real.log s) (2 * Real.log t + 2 * t * t⁻¹) t := by
      convert h1.mul h2 using 1
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert (h3.sub h4).add_const 1 using 1
    dsimp only [g']
    field_simp [ht0]
  have hsub : Set.uIcc (1 : ℝ) x ⊆ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨ht1, htx⟩ | ⟨htx, ht1⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hmv : ‖g x - g 1‖ ≤ (4 * |x - 1| ^ 2) * ‖x - 1‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Set.uIcc (1 : ℝ) x)
      (fun t ht ↦ (hderiv t (hsub ht)).hasDerivWithinAt) ?_
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    intro t ht
    have hseg : |t - 1| ≤ |x - 1| := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨ht1, htx⟩ | ⟨htx, ht1⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg (sub_nonneg.mpr (by linarith))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr ht1), abs_of_nonpos (sub_nonpos.mpr (by linarith))]
        linarith
    calc ‖g' t‖ ≤ 4 * |t - 1| ^ 2 := hg'_bound t (hsub ht)
      _ ≤ 4 * |x - 1| ^ 2 := by gcongr
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc |g x| ≤ 4 * |x - 1| ^ 2 * |x - 1| := hmv
    _ = 4 * |x - 1| ^ 3 := by ring

/-- Vanishing of `lambda4 a b` as `a → -1`. -/
theorem tendsto_lambda4_nhdsWithin_neg_one (b : ℝ) :
    Tendsto (fun a ↦ lambda4 a b) (𝓝[≠] (-1)) (𝓝 0) := by
  have hev : ∀ᶠ a in 𝓝[≠] (-1), |lambda4 a b| ≤ 4 * a ^ 2 * |a ^ 2 - 1| := by
    have hnhds : Set.Ioo (-6 / 5 : ℝ) (-4 / 5) ∈ 𝓝 (-1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with a ha hane
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hane
    have hna_lo : 4 / 5 < -a := by linarith [ha.2]
    have hna_hi : -a < 6 / 5 := by linarith [ha.1]
    have ha_sq_lo : 1 / 2 ≤ a ^ 2 := by nlinarith [show a ^ 2 = (-a) ^ 2 by ring]
    have ha_sq_hi : a ^ 2 ≤ 3 / 2 := by nlinarith [show a ^ 2 = (-a) ^ 2 by ring]
    have ha2_ne : a ^ 2 - 1 ≠ 0 := by
      intro h0
      have : a = 1 ∨ a = -1 := sq_eq_one_iff.mp (sub_eq_zero.mp h0)
      rcases this with rfl | rfl
      · linarith [ha.2]
      · exact hane rfl
    have hbound : |2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1| ≤ 4 * |a ^ 2 - 1| ^ 3 := by
      have hb := log_cube_bound ha_sq_lo ha_sq_hi
      have hrew : 2 * a ^ 2 * Real.log (a ^ 2) - (a ^ 2) ^ 2 + 1 =
          2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1 := by ring
      rwa [hrew] at hb
    simp only [lambda4_apply, abs_div, abs_mul, abs_pow, sq_abs]
    rw [div_le_iff₀ (sq_pos_of_ne_zero ha2_ne)]
    calc a ^ 2 * |2 * a ^ 2 * Real.log (a ^ 2) - a ^ 4 + 1|
        ≤ a ^ 2 * (4 * |a ^ 2 - 1| ^ 3) := by gcongr
      _ = 4 * a ^ 2 * |a ^ 2 - 1| * (a ^ 2 - 1) ^ 2 := by
          rw [← sq_abs (a ^ 2 - 1)]
          ring
  have hzero : Tendsto (fun a : ℝ ↦ 4 * a ^ 2 * |a ^ 2 - 1|) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim :
        Tendsto (fun a : ℝ ↦ 4 * a ^ 2 * |a ^ 2 - 1|) (𝓝 (-1))
          (𝓝 (4 * (-1 : ℝ) ^ 2 * |(-1 : ℝ) ^ 2 - 1|)) := by
      refine ContinuousAt.tendsto ?_
      fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hlim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hzero)

/-- Near-wall collapse `A(a) → 0` as `a → -1` along any branch of `conicPoly1 a b (A a) (B a) = 0`
for which `B(a)` stays bounded and bounded away from zero (, Eq. (35)). -/
theorem tendsto_A_nhdsWithin_neg_one {b : ℝ} {A_fn B_fn : ℝ → ℝ}
    (hb : 1 < |b|) (hb_ne : b ≠ -1)
    (heq : ∀ᶠ a in 𝓝[≠] (-1), conicPoly1 a b (A_fn a) (B_fn a) = 0)
    (hbnd : ∃ M : ℝ, ∀ᶠ a in 𝓝[≠] (-1), |B_fn a| ≤ M)
    (hnz : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in 𝓝[≠] (-1), δ ≤ |B_fn a|) :
    Tendsto A_fn (𝓝[≠] (-1)) (𝓝 0) := by
  rcases hbnd with ⟨M, hM⟩
  rcases hnz with ⟨δ, hδ, hδB⟩
  have hb2 : b ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs hb)
  have hd1 : (-1 : ℝ) - b ≠ 0 := by intro h0; apply hb_ne; linarith
  have hd2 : (-1 : ℝ) * b - 1 ≠ 0 := by intro h0; apply hb_ne; linarith
  have hl3_ne : lambda3 (-1) b ≠ 0 := by
    rw [lambda3_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num)) hb2)
      (mul_ne_zero hd1 (pow_ne_zero 3 hd2))
  have hl2_lim : Tendsto (fun a ↦ lambda2 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ lambda2 a b) (𝓝 (-1)) (𝓝 (lambda2 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda2_apply]
      fun_prop (disch := exact mul_ne_zero hd1 (pow_ne_zero 3 hd2))
    simpa [lambda2_apply] using tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hl3_lim : Tendsto (fun a ↦ lambda3 a b) (𝓝[≠] (-1)) (𝓝 (lambda3 (-1) b)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    simp only [lambda3_apply]
    fun_prop (disch := first | exact mul_ne_zero hd1 (pow_ne_zero 3 hd2) |
      exact pow_ne_zero 4 (by norm_num) | exact by norm_num)
  have hl4_lim : Tendsto (fun a ↦ lambda4 a b) (𝓝[≠] (-1)) (𝓝 0) :=
    tendsto_lambda4_nhdsWithin_neg_one b
  have hl5_lim : Tendsto (fun a ↦ lambda5 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ lambda5 a b) (𝓝 (-1)) (𝓝 (lambda5 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda5_apply]
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact mul_ne_zero hd1 (pow_ne_zero 2 hd2) |
        exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    have hval : lambda5 (-1) b = 0 := by rw [lambda5_apply]; norm_num
    rw [hval] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hl6_lim : Tendsto (fun a ↦ lambda6 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ lambda6 a b) (𝓝 (-1)) (𝓝 (lambda6 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda6_apply]
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    have hval : lambda6 (-1) b = 0 := by rw [lambda6_apply]; norm_num
    rw [hval] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hl3_abs_pos : 0 < |lambda3 (-1) b| := abs_pos.mpr hl3_ne
  let c₀ : ℝ := |lambda3 (-1) b| * δ / 4
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hden : ∀ᶠ a in 𝓝[≠] (-1), c₀ ≤ |lambda3 a b * B_fn a + lambda4 a b| := by
    have h3 : ∀ᶠ a in 𝓝[≠] (-1), |lambda3 (-1) b| / 2 ≤ |lambda3 a b| := by
      have hlt : |lambda3 (-1) b| / 2 < ‖lambda3 (-1) b‖ := by
        rw [Real.norm_eq_abs]
        linarith
      simpa only [Real.norm_eq_abs] using (hl3_lim.norm).eventually (le_mem_nhds hlt)
    have h4 : ∀ᶠ a in 𝓝[≠] (-1), |lambda4 a b| ≤ c₀ := by
      have hlt : ‖(0 : ℝ)‖ < c₀ := by simpa using hc₀
      simpa only [Real.norm_eq_abs] using (hl4_lim.norm).eventually (ge_mem_nhds hlt)
    filter_upwards [h3, h4, hδB] with a ha3 ha4 haB
    have hprod : 2 * c₀ ≤ |lambda3 a b * B_fn a| := by
      rw [abs_mul]
      calc 2 * c₀ = (|lambda3 (-1) b| / 2) * δ := by dsimp only [c₀]; ring
        _ ≤ |lambda3 a b| * |B_fn a| := mul_le_mul ha3 haB (le_of_lt hδ) (by positivity)
    have htri : |lambda3 a b * B_fn a| - |lambda4 a b| ≤ |lambda3 a b * B_fn a + lambda4 a b| := by
      have h := abs_sub_abs_le_abs_sub (lambda3 a b * B_fn a) (-lambda4 a b)
      simpa only [abs_neg, sub_neg_eq_add] using h
    linarith
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hnum_lim :
      Tendsto (fun a ↦ (|lambda2 a b| * M' ^ 2 + |lambda5 a b| * M' + |lambda6 a b|) / c₀)
        (𝓝[≠] (-1)) (𝓝 0) := by
    have h0 :
        Tendsto (fun a ↦ (‖lambda2 a b‖ * M' ^ 2 + ‖lambda5 a b‖ * M' + ‖lambda6 a b‖) / c₀)
          (𝓝[≠] (-1)) (𝓝 ((‖(0 : ℝ)‖ * M' ^ 2 + ‖(0 : ℝ)‖ * M' + ‖(0 : ℝ)‖) / c₀)) :=
      (((hl2_lim.norm.mul_const _).add (hl5_lim.norm.mul_const _)).add hl6_lim.norm).div_const _
    simpa only [Real.norm_eq_abs, norm_zero, zero_mul, zero_add, zero_div] using h0
  have hevA :
      ∀ᶠ a in 𝓝[≠] (-1),
        |A_fn a| ≤ (|lambda2 a b| * M' ^ 2 + |lambda5 a b| * M' + |lambda6 a b|) / c₀ := by
    filter_upwards [heq, hM, hden] with a hconic hBa hdena
    have hBa' : |B_fn a| ≤ M' := hBa.trans (le_max_left M 1)
    have hlin : (lambda3 a b * B_fn a + lambda4 a b) * A_fn a =
        -(lambda2 a b * B_fn a ^ 2 + lambda5 a b * B_fn a + lambda6 a b) := by
      simp only [conicPoly1_apply, lambda1_apply, zero_mul, zero_add] at hconic
      linarith
    have htri1 := abs_add_le (lambda2 a b * B_fn a ^ 2 + lambda5 a b * B_fn a) (lambda6 a b)
    have htri2 := abs_add_le (lambda2 a b * B_fn a ^ 2) (lambda5 a b * B_fn a)
    have hmul_abs :
        c₀ * |A_fn a| ≤ |lambda2 a b| * M' ^ 2 + |lambda5 a b| * M' + |lambda6 a b| := by
      calc c₀ * |A_fn a| ≤ |lambda3 a b * B_fn a + lambda4 a b| * |A_fn a| :=
            mul_le_mul_of_nonneg_right hdena (abs_nonneg _)
        _ = |(lambda3 a b * B_fn a + lambda4 a b) * A_fn a| := (abs_mul _ _).symm
        _ = |lambda2 a b * B_fn a ^ 2 + lambda5 a b * B_fn a + lambda6 a b| := by
            rw [hlin, abs_neg]
        _ ≤ |lambda2 a b * B_fn a ^ 2| + |lambda5 a b * B_fn a| + |lambda6 a b| := by linarith
        _ ≤ |lambda2 a b| * M' ^ 2 + |lambda5 a b| * M' + |lambda6 a b| := by
            rw [abs_mul, abs_mul, abs_pow]
            gcongr
    exact (le_div_iff₀' hc₀).mpr hmul_abs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hevA hnum_lim)

private lemma tendsto_mu5_nhdsWithin_neg_one (a : ℝ) :
    Tendsto (fun b ↦ mu5 a b) (𝓝[≠] (-1)) (𝓝 0) := by
  have heq : (fun b ↦ mu5 a b) = (fun b ↦ lambda4 b a) := by
    ext b
    simp [mu5_apply, lambda4_apply]
  rw [heq]
  exact tendsto_lambda4_nhdsWithin_neg_one a

/-- Symmetric near-wall collapse `B(b) → 0` as `b → -1` along any branch of
`conicPoly2 a b (A b) (B b) = 0` for which `A(b)` stays bounded and bounded away from zero
(, Eq. (35)). -/
theorem tendsto_B_nhdsWithin_neg_one {a : ℝ} {A_fn B_fn : ℝ → ℝ}
    (ha : 1 < |a|) (ha_ne : a ≠ -1)
    (heq : ∀ᶠ b in 𝓝[≠] (-1), conicPoly2 a b (A_fn b) (B_fn b) = 0)
    (hbnd : ∃ M : ℝ, ∀ᶠ b in 𝓝[≠] (-1), |A_fn b| ≤ M)
    (hnz : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝[≠] (-1), δ ≤ |A_fn b|) :
    Tendsto B_fn (𝓝[≠] (-1)) (𝓝 0) := by
  rcases hbnd with ⟨M, hM⟩
  rcases hnz with ⟨δ, hδ, hδA⟩
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have hd1 : (-1 : ℝ) - a ≠ 0 := by intro h0; apply ha_ne; linarith
  have hd2 : a * (-1 : ℝ) - 1 ≠ 0 := by intro h0; apply ha_ne; linarith
  have hm3_ne : mu3 a (-1) ≠ 0 := by
    rw [mu3_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num)) ha2)
      (mul_ne_zero hd1 (pow_ne_zero 3 hd2))
  have hm1_lim : Tendsto (fun b ↦ mu1 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun b ↦ mu1 a b) (𝓝 (-1)) (𝓝 (mu1 a (-1))) := by
      refine ContinuousAt.tendsto ?_
      simp only [mu1_apply]
      fun_prop (disch := exact mul_ne_zero hd1 (pow_ne_zero 3 hd2))
    simpa [mu1_apply] using tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hm3_lim : Tendsto (fun b ↦ mu3 a b) (𝓝[≠] (-1)) (𝓝 (mu3 a (-1))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    simp only [mu3_apply]
    fun_prop (disch := first | exact mul_ne_zero hd1 (pow_ne_zero 3 hd2) |
      exact pow_ne_zero 4 (by norm_num) | exact by norm_num)
  have hm5_lim : Tendsto (fun b ↦ mu5 a b) (𝓝[≠] (-1)) (𝓝 0) :=
    tendsto_mu5_nhdsWithin_neg_one a
  have hm4_lim : Tendsto (fun b ↦ mu4 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun b ↦ mu4 a b) (𝓝 (-1)) (𝓝 (mu4 a (-1))) := by
      refine ContinuousAt.tendsto ?_
      simp only [mu4_apply]
      have hlog : ContinuousAt (fun b : ℝ ↦ Real.log (b ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact mul_ne_zero hd1 (pow_ne_zero 2 hd2) |
        exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    have hval : mu4 a (-1) = 0 := by rw [mu4_apply]; norm_num
    rw [hval] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hm6_lim : Tendsto (fun b ↦ mu6 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun b ↦ mu6 a b) (𝓝 (-1)) (𝓝 (mu6 a (-1))) := by
      refine ContinuousAt.tendsto ?_
      simp only [mu6_apply]
      have hlog : ContinuousAt (fun b : ℝ ↦ Real.log (b ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    have hval : mu6 a (-1) = 0 := by rw [mu6_apply]; norm_num
    rw [hval] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hm3_abs_pos : 0 < |mu3 a (-1)| := abs_pos.mpr hm3_ne
  let c₀ : ℝ := |mu3 a (-1)| * δ / 4
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hden : ∀ᶠ b in 𝓝[≠] (-1), c₀ ≤ |mu3 a b * A_fn b + mu5 a b| := by
    have h3 : ∀ᶠ b in 𝓝[≠] (-1), |mu3 a (-1)| / 2 ≤ |mu3 a b| := by
      have hlt : |mu3 a (-1)| / 2 < ‖mu3 a (-1)‖ := by
        rw [Real.norm_eq_abs]
        linarith
      simpa only [Real.norm_eq_abs] using (hm3_lim.norm).eventually (le_mem_nhds hlt)
    have h5 : ∀ᶠ b in 𝓝[≠] (-1), |mu5 a b| ≤ c₀ := by
      have hlt : ‖(0 : ℝ)‖ < c₀ := by simpa using hc₀
      simpa only [Real.norm_eq_abs] using (hm5_lim.norm).eventually (ge_mem_nhds hlt)
    filter_upwards [h3, h5, hδA] with b hb3 hb5 hbA
    have hprod : 2 * c₀ ≤ |mu3 a b * A_fn b| := by
      rw [abs_mul]
      calc 2 * c₀ = (|mu3 a (-1)| / 2) * δ := by dsimp only [c₀]; ring
        _ ≤ |mu3 a b| * |A_fn b| := mul_le_mul hb3 hbA (le_of_lt hδ) (by positivity)
    have htri : |mu3 a b * A_fn b| - |mu5 a b| ≤ |mu3 a b * A_fn b + mu5 a b| := by
      have h := abs_sub_abs_le_abs_sub (mu3 a b * A_fn b) (-mu5 a b)
      simpa only [abs_neg, sub_neg_eq_add] using h
    linarith
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hnum_lim :
      Tendsto (fun b ↦ (|mu1 a b| * M' ^ 2 + |mu4 a b| * M' + |mu6 a b|) / c₀)
        (𝓝[≠] (-1)) (𝓝 0) := by
    have h0 :
        Tendsto (fun b ↦ (‖mu1 a b‖ * M' ^ 2 + ‖mu4 a b‖ * M' + ‖mu6 a b‖) / c₀)
          (𝓝[≠] (-1)) (𝓝 ((‖(0 : ℝ)‖ * M' ^ 2 + ‖(0 : ℝ)‖ * M' + ‖(0 : ℝ)‖) / c₀)) :=
      (((hm1_lim.norm.mul_const _).add (hm4_lim.norm.mul_const _)).add hm6_lim.norm).div_const _
    simpa only [Real.norm_eq_abs, norm_zero, zero_mul, zero_add, zero_div] using h0
  have hevB :
      ∀ᶠ b in 𝓝[≠] (-1),
        |B_fn b| ≤ (|mu1 a b| * M' ^ 2 + |mu4 a b| * M' + |mu6 a b|) / c₀ := by
    filter_upwards [heq, hM, hden] with b hconic hAb hdenb
    have hAb' : |A_fn b| ≤ M' := hAb.trans (le_max_left M 1)
    have hlin : (mu3 a b * A_fn b + mu5 a b) * B_fn b =
        -(mu1 a b * A_fn b ^ 2 + mu4 a b * A_fn b + mu6 a b) := by
      simp only [conicPoly2_apply, mu2_apply, zero_mul, add_zero] at hconic
      linarith
    have htri1 := abs_add_le (mu1 a b * A_fn b ^ 2 + mu4 a b * A_fn b) (mu6 a b)
    have htri2 := abs_add_le (mu1 a b * A_fn b ^ 2) (mu4 a b * A_fn b)
    have hmul_abs :
        c₀ * |B_fn b| ≤ |mu1 a b| * M' ^ 2 + |mu4 a b| * M' + |mu6 a b| := by
      calc c₀ * |B_fn b| ≤ |mu3 a b * A_fn b + mu5 a b| * |B_fn b| :=
            mul_le_mul_of_nonneg_right hdenb (abs_nonneg _)
        _ = |(mu3 a b * A_fn b + mu5 a b) * B_fn b| := (abs_mul _ _).symm
        _ = |mu1 a b * A_fn b ^ 2 + mu4 a b * A_fn b + mu6 a b| := by
            rw [hlin, abs_neg]
        _ ≤ |mu1 a b * A_fn b ^ 2| + |mu4 a b * A_fn b| + |mu6 a b| := by linarith
        _ ≤ |mu1 a b| * M' ^ 2 + |mu4 a b| * M' + |mu6 a b| := by
            rw [abs_mul, abs_mul, abs_pow]
            gcongr
    exact (le_div_iff₀' hc₀).mpr hmul_abs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hevB hnum_lim)

end Section5Limits

section Section6FreeSurfaceAndStaggered

private lemma complex_I_mul_div_exp_sub_ofReal {c A θ : ℝ} (_hc : 1 < |c|) :
    Complex.I * ((A : ℂ) / (Complex.exp (Complex.I * (θ : ℂ)) - (c : ℂ))) =
      ((A * Real.sin θ / (1 - 2 * c * Real.cos θ + c ^ 2) : ℝ) : ℂ) +
        Complex.I * ((A * (Real.cos θ - c) / (1 - 2 * c * Real.cos θ + c ^ 2) : ℝ) : ℂ) := by
  have hexp :
      Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hexp]
  have hre_sub :
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) - (c : ℂ)).re = Real.cos θ - c := by
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, one_mul, sub_self, add_zero, Complex.ofReal_re]
  have him_sub :
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) - (c : ℂ)).im = Real.sin θ := by
    rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_add, Complex.ofReal_im, sub_zero]
  have hnsq :
      Complex.normSq ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) - (c : ℂ)) =
        1 - 2 * c * Real.cos θ + c ^ 2 := by
    rw [Complex.normSq_apply, hre_sub, him_sub]
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith [show (Real.cos θ - c) * (Real.cos θ - c) + Real.sin θ * Real.sin θ =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * c * Real.cos θ + c ^ 2 by ring]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_re, Complex.div_im, hre_sub, him_sub, hnsq]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_re, Complex.div_im, hre_sub, him_sub, hnsq]
    ring

/-- Decomposition of the unit-circle image `Z(e^{i θ})` into real and imaginary free-surface
profile coordinates `x_f(θ) + i y_f(θ)` for `θ ∈ (-π, π)` (Sections 6.1–6.2). -/
theorem vortexConformalMap_unitCircle_eq {a b A B y₀ θ : ℝ}
    (ha : 1 < |a|) (hb : 1 < |b|) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    vortexConformalMap a b A B (Complex.I * (y₀ : ℂ)) (Complex.exp (Complex.I * (θ : ℂ))) =
      (freeSurfaceX a b A B θ : ℂ) + Complex.I * (freeSurfaceY a b A B y₀ θ : ℂ) := by
  have hlog : Complex.log (Complex.exp (Complex.I * (θ : ℂ))) = Complex.I * (θ : ℂ) := by
    apply Complex.log_exp
    · simp [hθ.1]
    · simp [le_of_lt hθ.2]
  simp only [vortexConformalMap_apply, hlog, mul_add, freeSurfaceX_apply, freeSurfaceY_apply,
    Complex.ofReal_add, Complex.ofReal_neg]
  rw [complex_I_mul_div_exp_sub_ofReal ha, complex_I_mul_div_exp_sub_ofReal hb]
  have hI2 : Complex.I * (Complex.I * (θ : ℂ)) = -(θ : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  rw [hI2]
  ring

/-- `2π`-periodicity shift `x_f(θ + 2π) = x_f(θ) - 2π` of the horizontal free-surface coordinate
(Sections 6.1–6.2). -/
theorem freeSurfaceX_add_two_pi (a b A B θ : ℝ) :
    freeSurfaceX a b A B (θ + 2 * Real.pi) = freeSurfaceX a b A B θ - 2 * Real.pi := by
  simp only [freeSurfaceX_apply, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- `2π`-periodicity `y_f(θ + 2π) = y_f(θ)` of the vertical free-surface coordinate
(Sections 6.1–6.2). -/
theorem freeSurfaceY_add_two_pi (a b A B y₀ θ : ℝ) :
    freeSurfaceY a b A B y₀ (θ + 2 * Real.pi) = freeSurfaceY a b A B y₀ θ := by
  simp only [freeSurfaceY_apply, Real.cos_add_two_pi]

/-- Odd parity `x_f(-θ) = -x_f(θ)` of the horizontal free-surface coordinate (Sections 6.1–6.2). -/
theorem freeSurfaceX_neg (a b A B θ : ℝ) :
    freeSurfaceX a b A B (-θ) = -freeSurfaceX a b A B θ := by
  simp only [freeSurfaceX_apply, Real.sin_neg, Real.cos_neg]
  ring

/-- Even parity `y_f(-θ) = y_f(θ)` of the vertical free-surface coordinate (Sections 6.1–6.2). -/
theorem freeSurfaceY_neg (a b A B y₀ θ : ℝ) :
    freeSurfaceY a b A B y₀ (-θ) = freeSurfaceY a b A B y₀ θ := by
  simp only [freeSurfaceY_apply, Real.cos_neg]

/-- Mid-window boundary cusp criterion `Z'(1) = 0` on `∂D` (Section 6.2, line 971). -/
theorem vortexConformalMapDeriv_one_eq_zero_iff (a b A B : ℝ) :
    vortexConformalMapDeriv a b A B 1 = 0 ↔
      1 - A / (1 - a) ^ 2 - B / (1 - b) ^ 2 = 0 := by
  have hrew :
      vortexConformalMapDeriv a b A B 1 =
        Complex.I * ((1 - A / (1 - a) ^ 2 - B / (1 - b) ^ 2 : ℝ) : ℂ) := by
    simp only [vortexConformalMapDeriv_apply, div_one, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_pow]
  rw [hrew, mul_eq_zero, or_iff_right Complex.I_ne_zero, Complex.ofReal_eq_zero]

/-- Period-edge boundary cusp criterion `Z'(-1) = 0` on `∂D` (Section 6.2, line 988). -/
theorem vortexConformalMapDeriv_neg_one_eq_zero_iff (a b A B : ℝ) :
    vortexConformalMapDeriv a b A B (-1) = 0 ↔
      -1 - A / (1 + a) ^ 2 - B / (1 + b) ^ 2 = 0 := by
  have hrew :
      vortexConformalMapDeriv a b A B (-1) =
        Complex.I * ((-1 - A / (1 + a) ^ 2 - B / (1 + b) ^ 2 : ℝ) : ℂ) := by
    simp only [vortexConformalMapDeriv_apply, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add]
    have ha : (-1 - (a : ℂ)) ^ 2 = (1 + (a : ℂ)) ^ 2 := by ring
    have hb : (-1 - (b : ℂ)) ^ 2 = (1 + (b : ℂ)) ^ 2 := by ring
    have h1 : (1 : ℂ) / -1 = -1 := by norm_num
    rw [ha, hb, h1]
  rw [hrew, mul_eq_zero, or_iff_right Complex.I_ne_zero, Complex.ofReal_eq_zero]

/-- Exact closed-form amplitude `A(a)` along the symmetric staggered branch `b = -a`
(Section 6.2, profile 5). -/
noncomputable def symmetricStaggeredA (a : ℝ) : ℝ :=
  -lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a))

@[simp]
theorem symmetricStaggeredA_apply (a : ℝ) :
    symmetricStaggeredA a = -lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a)) := by rfl

private lemma log_twice_lt_sq_sub_one {s : ℝ} (hs : 1 < s) :
    2 * s * Real.log s < s ^ 2 - 1 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 - 1 - 2 * t * Real.log t
  let g' : ℝ → ℝ := fun t ↦ 2 * (t - 1 - Real.log t)
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) s, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h3 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h4 : HasDerivAt (fun u : ℝ ↦ 2 * u * Real.log u) (2 * Real.log t + 2 * t * t⁻¹) t := by
      convert h2.mul h3 using 1
    convert (h1.sub_const 1).sub h4 using 1
    dsimp only [g']
    field_simp [ht0]
    ring
  have hmono : StrictMonoOn g (Set.Icc (1 : ℝ) s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 s) ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hlt : Real.log t < t - 1 := Real.log_lt_sub_one_of_pos ht0 (ne_of_gt ht.1)
      dsimp only [g']
      linarith
  have hg1 : g 1 = 0 := by simp [g]
  have hgs : g 1 < g s := hmono ⟨le_rfl, le_of_lt hs⟩ ⟨le_of_lt hs, le_rfl⟩ hs
  dsimp only [g] at hgs
  linarith

/-- Nonvanishing of `λ₄(a, -a) - λ₅(a, -a)` for every `|a| > 1` (Section 6.2). -/
theorem lambda4_sub_lambda5_neg_ne_zero {a : ℝ} (ha : 1 < |a|) :
    lambda4 a (-a) - lambda5 a (-a) ≠ 0 := by
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have ha2_pos : 0 < a ^ 2 + 1 := by positivity
  have ha4_gt : 1 < a ^ 4 := by
    have ha2_gt : 1 < a ^ 2 := by
      have : 1 ^ 2 < |a| ^ 2 := sq_lt_sq.mpr (by simpa using ha)
      simpa [sq_abs] using this
    nlinarith
  have hlog : 4 * a ^ 4 * Real.log (a ^ 2) < (a ^ 4 - 1) * (a ^ 4 + 1) := by
    have hlt := log_twice_lt_sq_sub_one ha4_gt
    have hlog_pow : Real.log (a ^ 4) = 2 * Real.log (a ^ 2) := by
      have hrew : a ^ 4 = (a ^ 2) ^ (2 : ℕ) := by ring
      rw [hrew, Real.log_pow]
      norm_num
    rw [hlog_pow] at hlt
    nlinarith
  have hdiff :
      lambda4 a (-a) - lambda5 a (-a) =
        2 * a ^ 2 * (4 * a ^ 4 * Real.log (a ^ 2) - (a ^ 4 - 1) * (a ^ 4 + 1)) /
          ((a ^ 2 - 1) ^ 2 * (a ^ 2 + 1) ^ 2) := by
    simp only [lambda4_apply, lambda5_apply]
    have hden1 : a - -a = 2 * a := by ring
    have hden2 : a * -a - 1 = -(a ^ 2 + 1) := by ring
    rw [hden1, hden2]
    field_simp [ha0, ha2, ne_of_gt ha2_pos]
    ring
  rw [hdiff]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0)) (ne_of_lt (sub_neg.mpr hlog)))
    (mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 (ne_of_gt ha2_pos)))

/-- Simplified algebraic formula for `symmetricStaggeredA a` when `|a| > 1` (Section 6.2). -/
theorem symmetricStaggeredA_eq {a : ℝ} (ha : 1 < |a|) :
    symmetricStaggeredA a =
      a * (a ^ 2 - 1) ^ 2 * (a ^ 2 + 1) ^ 2 * Real.log (a ^ 2) /
        (4 * a ^ 4 * Real.log (a ^ 2) - (a ^ 4 - 1) * (a ^ 4 + 1)) := by
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_one_lt_abs ha)
  have ha2_pos : 0 < a ^ 2 + 1 := by positivity
  have hdiff :
      lambda4 a (-a) - lambda5 a (-a) =
        2 * a ^ 2 * (4 * a ^ 4 * Real.log (a ^ 2) - (a ^ 4 - 1) * (a ^ 4 + 1)) /
          ((a ^ 2 - 1) ^ 2 * (a ^ 2 + 1) ^ 2) := by
    simp only [lambda4_apply, lambda5_apply]
    have hden1 : a - -a = 2 * a := by ring
    have hden2 : a * -a - 1 = -(a ^ 2 + 1) := by ring
    rw [hden1, hden2]
    field_simp [ha0, ha2, ne_of_gt ha2_pos]
    ring
  have hden_ne : 4 * a ^ 4 * Real.log (a ^ 2) - (a ^ 4 - 1) * (a ^ 4 + 1) ≠ 0 := by
    have hne := lambda4_sub_lambda5_neg_ne_zero ha
    rw [hdiff] at hne
    intro h0
    apply hne
    rw [h0, mul_zero, zero_div]
  rw [symmetricStaggeredA_apply, hdiff, lambda6_apply]
  field_simp [ha0, ha2, ne_of_gt ha2_pos, hden_ne]

/-- Nonvanishing of `symmetricStaggeredA a` for every `|a| > 1` (Section 6.2). -/
theorem symmetricStaggeredA_ne_zero {a : ℝ} (ha : 1 < |a|) :
    symmetricStaggeredA a ≠ 0 := by
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have ha2_gt : 1 < a ^ 2 := by
    have : 1 ^ 2 < |a| ^ 2 := sq_lt_sq.mpr (by simpa using ha)
    simpa [sq_abs] using this
  have hlog_pos : 0 < Real.log (a ^ 2) := Real.log_pos ha2_gt
  rw [symmetricStaggeredA_apply]
  refine div_ne_zero ?_ (lambda4_sub_lambda5_neg_ne_zero ha)
  rw [lambda6_apply]
  exact neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 3 ha0))
      (ne_of_gt hlog_pos))

/-- Exact verification that `(A, B) = (symmetricStaggeredA a, -symmetricStaggeredA a)` solves
both conic equilibrium equations `(31)` for every `|a| > 1` on the symmetric staggered branch
`b = -a` (Section 6.2, profile 5). -/
theorem symmetricStaggered_solves_conicSystem {a : ℝ} (ha : 1 < |a|) :
    conicPoly1 a (-a) (symmetricStaggeredA a) (-symmetricStaggeredA a) = 0 ∧
      conicPoly2 a (-a) (symmetricStaggeredA a) (-symmetricStaggeredA a) = 0 := by
  have ha0 : a ≠ 0 := ne_zero_of_one_lt_abs ha
  have ha2_pos : 0 < a ^ 2 + 1 := by positivity
  have hdiff_ne : lambda4 a (-a) - lambda5 a (-a) ≠ 0 := lambda4_sub_lambda5_neg_ne_zero ha
  have hl23 : lambda2 a (-a) = lambda3 a (-a) := by
    simp [lambda2_apply, lambda3_apply]
  have hm13 : mu1 a (-a) = mu3 a (-a) := by
    simp [mu1_apply, mu3_apply]
  have hm4 : mu4 a (-a) = lambda5 a (-a) := by
    simp only [mu4_apply, lambda5_apply]
    have hd1 : -a - a = -(2 * a) := by ring
    have hd2 : a - -a = 2 * a := by ring
    have hd3 : a * -a - 1 = -(a ^ 2 + 1) := by ring
    rw [hd1, hd2, hd3]
    field_simp [ha0, ne_of_gt ha2_pos]
  have hm5 : mu5 a (-a) = lambda4 a (-a) := by
    simp only [mu5_apply, lambda4_apply]
    ring
  have hm6 : mu6 a (-a) = -lambda6 a (-a) := by
    simp only [mu6_apply, lambda6_apply]
    ring
  have hc1 : conicPoly1 a (-a) (symmetricStaggeredA a) (-symmetricStaggeredA a) = 0 := by
    simp only [conicPoly1_apply, lambda1_apply, hl23, symmetricStaggeredA_apply]
    have hlin :
        0 * (-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a))) ^ 2 +
            lambda3 a (-a) * (-(-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a)))) ^ 2 +
            lambda3 a (-a) * (-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a))) *
              (-(-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a)))) +
            lambda4 a (-a) * (-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a))) +
            lambda5 a (-a) * (-(-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a)))) +
            lambda6 a (-a) =
          (lambda4 a (-a) - lambda5 a (-a)) *
              (-lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a))) +
            lambda6 a (-a) := by ring
    rw [hlin, mul_div_cancel₀ _ hdiff_ne]
    ring
  refine ⟨hc1, ?_⟩
  have hc2 :
      conicPoly2 a (-a) (symmetricStaggeredA a) (-symmetricStaggeredA a) =
        -conicPoly1 a (-a) (symmetricStaggeredA a) (-symmetricStaggeredA a) := by
    simp only [conicPoly2_apply, conicPoly1_apply, lambda1_apply, mu2_apply, hl23, hm13,
      hm4, hm5, hm6]
    ring
  rw [hc2, hc1, neg_zero]

/-- Concrete non-vacuity witness in the staggered vortex regime `IsStaggeredParams (-2) 2`. -/
theorem staggered_nonvacuity_witness :
    IsStaggeredParams (-2) 2 ∧
      ∃ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ conicPoly1 (-2) 2 A B = 0 ∧ conicPoly2 (-2) 2 A B = 0 := by
  refine ⟨(isStaggeredParams_iff (-2) 2).mpr ⟨by norm_num, by norm_num⟩,
    symmetricStaggeredA (-2), -symmetricStaggeredA (-2), ?_⟩
  have ha : (1 : ℝ) < |-2| := by norm_num
  have hA := symmetricStaggeredA_ne_zero ha
  have hsol := symmetricStaggered_solves_conicSystem ha
  have h2 : (-(-2 : ℝ)) = 2 := by norm_num
  rw [h2] at hsol
  exact ⟨hA, neg_ne_zero.mpr hA, hsol.1, hsol.2⟩

private lemma log4_and_log9_bounds :
    (1 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 5 / 3 ∧
      (4 / 3 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ 2 * Real.log 4 := by
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hlog4_hi : Real.log 4 ≤ 5 / 3 := by
    have hpow : (4 : ℝ) ^ (3 : ℕ) ≤ Real.exp 5 := by
      have hexp5 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hexp5]
      calc (4 : ℝ) ^ (3 : ℕ) ≤ (8 / 3 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (5 : ℕ) := by gcongr
    have hlog := (Real.log_le_iff_le_exp (by positivity)).mpr hpow
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog4_lo : (1 : ℝ) ≤ Real.log 4 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
    linarith
  have hlog3_lo : (2 / 3 : ℝ) ≤ Real.log 3 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlog3_hi : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  refine ⟨hlog4_lo, hlog4_hi, by linarith, by linarith⟩

/-- Concrete non-vacuity witness in the inline vortex regime `IsInlineParams (-2) (-3)`
(Section 6.1). -/
theorem inline_nonvacuity_witness :
    IsInlineParams (-2) (-3) ∧
      ∃ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ conicPoly1 (-2) (-3) A B = 0 ∧ conicPoly2 (-2) (-3) A B = 0 := by
  refine ⟨(isInlineParams_iff (-2) (-3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨hl4_lo, hl4_hi, hl9_lo, hl9_hi⟩ := log4_and_log9_bounds
  have hl2 : lambda2 (-2) (-3) = 96 / 125 := by rw [lambda2_apply]; norm_num
  have hl3 : lambda3 (-2) (-3) = 256 / 125 := by rw [lambda3_apply]; norm_num
  have hl4 : lambda4 (-2) (-3) = (32 * Real.log 4 - 60) / 9 := by
    rw [lambda4_apply]; norm_num; ring
  have hl5 : lambda5 (-2) (-3) = (240 + 32 * Real.log 4) / 25 := by
    rw [lambda5_apply]; norm_num; ring
  have hl6 : lambda6 (-2) (-3) = 16 * Real.log 4 := by
    rw [lambda6_apply]; norm_num
  have hm1 : mu1 (-2) (-3) = -1296 / 125 := by rw [mu1_apply]; norm_num
  have hm3 : mu3 (-2) (-3) = -486 / 125 := by rw [mu3_apply]; norm_num
  have hm4 : mu4 (-2) (-3) = 54 * (3 * Real.log 9 - 40) / 25 := by
    rw [mu4_apply]; norm_num; ring
  have hm5 : mu5 (-2) (-3) = 9 * (18 * Real.log 9 - 80) / 64 := by
    rw [mu5_apply]; norm_num; ring
  have hm6 : mu6 (-2) (-3) = 54 * Real.log 9 := by
    rw [mu6_apply]; norm_num
  have hB0_neg : reducedCubicB (-2) (-3) 0 < 0 := by
    simp only [reducedCubicB_apply, hl2, hl3, hl4, hl5, hl6, hm1, hm3, hm4, hm5, hm6]
    have h1 : 1 ≤ Real.log 4 ^ 2 := by nlinarith
    have h2 : (32 * Real.log 4 - 60) ^ 2 ≤ 784 := by nlinarith
    have h3 : 40 - 3 * Real.log 9 ≤ 36 := by linarith
    have h4 : 0 ≤ 40 - 3 * Real.log 9 := by linarith
    have h5 : Real.log 9 ≤ 4 := by linarith
    have h6 : 0 ≤ 60 - 32 * Real.log 4 := by linarith
    have h7 : 60 - 32 * Real.log 4 ≤ 28 := by linarith
    have h8 : (40 - 3 * Real.log 9) * (60 - 32 * Real.log 4) * Real.log 4 ≤ 36 * 28 * 2 := by
      nlinarith
    nlinarith
  have hB20_pos : 0 < reducedCubicB (-2) (-3) (-20) := by
    simp only [reducedCubicB_apply, hl2, hl3, hl4, hl5, hl6, hm1, hm3, hm4, hm5, hm6]
    have h1 : (288 - 24 * Real.log 4) ^ 2 ≤ 264 ^ 2 := by nlinarith
    have h2 : (32 * Real.log 4 - 60) ^ 2 ≤ 784 := by nlinarith
    have h3 : 0 ≤ 3 * Real.log 9 - 4 := by linarith
    have h4 : 0 ≤ 18 * Real.log 9 + 600 := by linarith
    nlinarith
  have hcont : Continuous (fun B : ℝ ↦ reducedCubicB (-2) (-3) B) := by
    simp only [reducedCubicB_apply]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (reducedCubicB (-2) (-3) 0) (reducedCubicB (-2) (-3) (-20)) :=
    ⟨le_of_lt hB0_neg, le_of_lt hB20_pos⟩
  obtain ⟨B, hB_mem, hB_root⟩ :=
    intermediate_value_Icc' (a := (-20 : ℝ)) (b := 0) (by norm_num) hcont.continuousOn hmem
  have hq_ne : lambda3 (-2) (-3) * B + lambda4 (-2) (-3) ≠ 0 := by
    rw [hl3, hl4]
    have hB_le : B ≤ 0 := hB_mem.2
    linarith
  let A : ℝ :=
    -(lambda2 (-2) (-3) * B ^ 2 + lambda5 (-2) (-3) * B + lambda6 (-2) (-3)) /
      (lambda3 (-2) (-3) * B + lambda4 (-2) (-3))
  have hsol : conicPoly1 (-2) (-3) A B = 0 ∧ conicPoly2 (-2) (-3) A B = 0 :=
    (conicSystem_iff_reducedCubicB hq_ne).mpr ⟨rfl, hB_root⟩
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0] at hB_root
    linarith
  have hA_ne : A ≠ 0 := by
    intro h0
    have h2 := hsol.2
    rw [h0] at h2
    simp only [conicPoly2_apply, mu1_apply, mu2_apply, mu3_apply, mu4_apply, zero_mul, mul_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at h2
    rw [hm5, hm6] at h2
    have hm5_neg : 9 * (18 * Real.log 9 - 80) / 64 < 0 := by linarith
    have hm6_pos : 0 < 54 * Real.log 9 := by linarith
    have hB_le : B ≤ 0 := hB_mem.2
    nlinarith
  exact ⟨A, B, hA_ne, hB_ne, hsol.1, hsol.2⟩

end Section6FreeSurfaceAndStaggered

end Papers.arxiv_2303_18030
