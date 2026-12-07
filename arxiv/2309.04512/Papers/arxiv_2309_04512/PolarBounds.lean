module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Vannucci, "Elastic bounds for
   anisotropic layers", arXiv:2309.04512 (v2), https://arxiv.org/abs/2309.04512, DOI:
   https://doi.org/10.1098/rspa.2023.0662. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04512.KelvinPolarBasics

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Strain-Energy Positive-Definiteness Bounds

Formalizes Eqs. (12)–(18) of Section 2 of Paolo Vannucci, *Elastic bounds for anisotropic layers*
(`arXiv:2309.04512v2`):

- Polar strain-energy quadratic form `V_ε = (1/2) {ε}ᵀ [C] {ε}` evaluated on polar strain
  parameters `(t, r, φ)`.
- Equivalence between positive definiteness of `polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ` and the
  angle-universal leading principal minor inequalities (Eq. (15)).
- Exact elimination of the angle parameter `φ` to obtain the frame-independent polar bounds
  `T₀ - R₀ > 0` and `T₁(T₀² - R₀²) - 2 R₁²[T₀ - R₀ cos 4(Φ₀ - Φ₁)] > 0` (Eqs. (16) and (18)),
  together with strict positivity `T₀ > 0` and `T₁ > 0`.

## Main declarations

- `polarStrainEnergy`, `polarStrainEnergy_eq_quad`.
- `posDef_polarElasticMatrix_iff_forall_angle`, `polar_forall_angle_iff_bounds`,
  `posDef_polarElasticMatrix_iff`, `polar_isotropy_invariants_pos`.

## Source correspondence

- `article.tex`, Section 2 (Eqs. (12)–(18)).

## Formalization Notes

None in Eqs. (12)–(18).
-/

public section

namespace Papers.arxiv_2309_04512

open Matrix Elasticity

/-! ### Section 2b: Polar Strain Energy and Frame-Independent Polar Bounds -/

section PolarStrainEnergyBounds

/-- Polar strain-energy density `V_ε = (1/2) {ε}ᵀ [C] {ε}` evaluated on polar strain parameters
`(t, r, φ)` (Eq. (12)). -/
noncomputable def polarStrainEnergy (T0 T1 R0 R1 Φ0 Φ1 t r φ : ℝ) : ℝ :=
  4 * T1 * t ^ 2 + 8 * R1 * Real.cos (2 * (Φ1 - φ)) * r * t +
    2 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) * r ^ 2

theorem polarStrainEnergy_def (T0 T1 R0 R1 Φ0 Φ1 t r φ : ℝ) :
    polarStrainEnergy T0 T1 R0 R1 Φ0 Φ1 t r φ =
      4 * T1 * t ^ 2 + 8 * R1 * Real.cos (2 * (Φ1 - φ)) * r * t +
        2 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) * r ^ 2 := by rfl

/-- Exact equality between `(1/2) {ε}ᵀ [C] {ε}` in polar parameters and `polarStrainEnergy`
(Eqs. (12)–(14)). -/
theorem polarStrainEnergy_eq_quad (T0 T1 R0 R1 Φ0 Φ1 t r φ : ℝ) :
    (1 / 2 : ℝ) *
      dotProduct (polarTensorVec t r φ 0)
        (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 0 *ᵥ polarTensorVec t r φ 0) =
      polarStrainEnergy T0 T1 R0 R1 Φ0 Φ1 t r φ := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let a := 4 * (Φ0 - 0)
  let b := 2 * (Φ1 - 0)
  let c := 2 * (φ - 0)
  have hc4 : Real.cos (4 * (Φ0 - φ)) =
      Real.cos a * Real.cos (2 * c) + Real.sin a * Real.sin (2 * c) := by
    have : 4 * (Φ0 - φ) = a - 2 * c := by simp only [a, c]; ring
    rw [this, Real.cos_sub]
  have hc2 : Real.cos (2 * (Φ1 - φ)) =
      Real.cos b * Real.cos c + Real.sin b * Real.sin c := by
    have : 2 * (Φ1 - φ) = b - c := by simp only [b, c]; ring
    rw [this, Real.cos_sub]
  have hc2c : Real.cos (2 * c) = 2 * Real.cos c ^ 2 - 1 := Real.cos_two_mul c
  have hs2c : Real.sin (2 * c) = 2 * Real.sin c * Real.cos c := Real.sin_two_mul c
  have hsc : Real.cos c ^ 2 + Real.sin c ^ 2 = 1 := Real.cos_sq_add_sin_sq c
  simp only [dotProduct, mulVec, Fin.sum_univ_three, polarTensorVec_zero_apply,
    polarTensorVec_one_apply, polarTensorVec_two_apply, polarElasticMatrix_apply_00,
    polarElasticMatrix_apply_01, polarElasticMatrix_apply_02, polarElasticMatrix_apply_10,
    polarElasticMatrix_apply_11, polarElasticMatrix_apply_12, polarElasticMatrix_apply_20,
    polarElasticMatrix_apply_21, polarElasticMatrix_apply_22, polarStrainEnergy_def]
  change (1 / 2 : ℝ) *
      ((t + r * Real.cos c) *
          ((T0 + 2 * T1 + R0 * Real.cos a + 4 * R1 * Real.cos b) * (t + r * Real.cos c) +
            (-T0 + 2 * T1 - R0 * Real.cos a) * (t - r * Real.cos c) +
            Real.sqrt 2 * (R0 * Real.sin a + 2 * R1 * Real.sin b) *
              (Real.sqrt 2 * r * Real.sin c)) +
        (t - r * Real.cos c) *
          ((-T0 + 2 * T1 - R0 * Real.cos a) * (t + r * Real.cos c) +
            (T0 + 2 * T1 + R0 * Real.cos a - 4 * R1 * Real.cos b) * (t - r * Real.cos c) +
            Real.sqrt 2 * (-R0 * Real.sin a + 2 * R1 * Real.sin b) *
              (Real.sqrt 2 * r * Real.sin c)) +
        Real.sqrt 2 * r * Real.sin c *
          (Real.sqrt 2 * (R0 * Real.sin a + 2 * R1 * Real.sin b) * (t + r * Real.cos c) +
            Real.sqrt 2 * (-R0 * Real.sin a + 2 * R1 * Real.sin b) * (t - r * Real.cos c) +
            2 * (T0 - R0 * Real.cos a) * (Real.sqrt 2 * r * Real.sin c))) =
    4 * T1 * t ^ 2 + 8 * R1 * Real.cos (2 * (Φ1 - φ)) * r * t +
      2 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) * r ^ 2
  rw [hc4, hc2, hc2c, hs2c]
  have hpoly :
      (1 / 2 : ℝ) *
        ((t + r * Real.cos c) *
            ((T0 + 2 * T1 + R0 * Real.cos a + 4 * R1 * Real.cos b) * (t + r * Real.cos c) +
              (-T0 + 2 * T1 - R0 * Real.cos a) * (t - r * Real.cos c) +
              (Real.sqrt 2 * Real.sqrt 2) * (R0 * Real.sin a + 2 * R1 * Real.sin b) *
                (r * Real.sin c)) +
          (t - r * Real.cos c) *
            ((-T0 + 2 * T1 - R0 * Real.cos a) * (t + r * Real.cos c) +
              (T0 + 2 * T1 + R0 * Real.cos a - 4 * R1 * Real.cos b) * (t - r * Real.cos c) +
              (Real.sqrt 2 * Real.sqrt 2) * (-R0 * Real.sin a + 2 * R1 * Real.sin b) *
                (r * Real.sin c)) +
          (Real.sqrt 2 * Real.sqrt 2) * r * Real.sin c *
            ((R0 * Real.sin a + 2 * R1 * Real.sin b) * (t + r * Real.cos c) +
              (-R0 * Real.sin a + 2 * R1 * Real.sin b) * (t - r * Real.cos c) +
              2 * (T0 - R0 * Real.cos a) * (r * Real.sin c))) =
      4 * T1 * t ^ 2 + 8 * R1 * (Real.cos b * Real.cos c + Real.sin b * Real.sin c) * r * t +
        2 * (T0 * (Real.cos c ^ 2 + Real.sin c ^ 2) +
          R0 * (Real.cos a * (2 * Real.cos c ^ 2 - (Real.cos c ^ 2 + Real.sin c ^ 2)) +
            Real.sin a * (2 * Real.sin c * Real.cos c))) * r ^ 2 := by
    rw [hsq]; ring
  calc
    _ = (1 / 2 : ℝ) *
          ((t + r * Real.cos c) *
              ((T0 + 2 * T1 + R0 * Real.cos a + 4 * R1 * Real.cos b) * (t + r * Real.cos c) +
                (-T0 + 2 * T1 - R0 * Real.cos a) * (t - r * Real.cos c) +
                (Real.sqrt 2 * Real.sqrt 2) * (R0 * Real.sin a + 2 * R1 * Real.sin b) *
                  (r * Real.sin c)) +
            (t - r * Real.cos c) *
              ((-T0 + 2 * T1 - R0 * Real.cos a) * (t + r * Real.cos c) +
                (T0 + 2 * T1 + R0 * Real.cos a - 4 * R1 * Real.cos b) * (t - r * Real.cos c) +
                (Real.sqrt 2 * Real.sqrt 2) * (-R0 * Real.sin a + 2 * R1 * Real.sin b) *
                  (r * Real.sin c)) +
            (Real.sqrt 2 * Real.sqrt 2) * r * Real.sin c *
              ((R0 * Real.sin a + 2 * R1 * Real.sin b) * (t + r * Real.cos c) +
                (-R0 * Real.sin a + 2 * R1 * Real.sin b) * (t - r * Real.cos c) +
                2 * (T0 - R0 * Real.cos a) * (r * Real.sin c))) := by ring
    _ = _ := by rw [hpoly, hsc]; ring

private theorem posDef_polarElasticMatrix_zero_iff_forall_angle (T0 T1 R0 R1 Φ0 Φ1 : ℝ) :
    (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 0).PosDef ↔
      ∀ φ : ℝ, 0 < T0 + R0 * Real.cos (4 * (Φ0 - φ)) ∧
        0 < T1 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) -
          2 * R1 ^ 2 * Real.cos (2 * (Φ1 - φ)) ^ 2 := by
  constructor
  · intro hC φ
    let a := T0 + R0 * Real.cos (4 * (Φ0 - φ))
    let b := R1 * Real.cos (2 * (Φ1 - φ))
    have hpos_quad : ∀ r t : ℝ, (r ≠ 0 ∨ t ≠ 0) →
        0 < 4 * T1 * t ^ 2 + 8 * b * r * t + 2 * a * r ^ 2 := by
      intro r t hrt
      let v := polarTensorVec t r φ 0
      have hv : v ≠ 0 := by
        intro hv0
        have h0 := congrFun hv0 0
        have h1 := congrFun hv0 1
        have h2 := congrFun hv0 2
        simp only [v, polarTensorVec_zero_apply, polarTensorVec_one_apply,
          polarTensorVec_two_apply, Pi.zero_apply] at h0 h1 h2
        have ht : t = 0 := by linarith
        rcases hrt with hr | ht'
        · have hrc : r * Real.cos (2 * (φ - 0)) = 0 := by linarith
          have hrs : r * Real.sin (2 * (φ - 0)) = 0 := by
            have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
            have : Real.sqrt 2 * (r * Real.sin (2 * (φ - 0))) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hsq2
          have h1' := (mul_eq_zero.mp hrc).resolve_left hr
          have h2' := (mul_eq_zero.mp hrs).resolve_left hr
          have hsc := Real.cos_sq_add_sin_sq (2 * (φ - 0))
          rw [h1', h2'] at hsc; norm_num at hsc
        · exact ht' ht
      have hq := hC.dotProduct_mulVec_pos hv
      have hpe := polarStrainEnergy_eq_quad T0 T1 R0 R1 Φ0 Φ1 t r φ
      simp only [star_trivial] at hq
      simp only [polarStrainEnergy_def] at hpe
      change 0 < 4 * T1 * t ^ 2 + 8 * b * r * t + 2 * a * r ^ 2
      linarith
    have ha : 0 < a := by
      have h1 := hpos_quad 1 0 (Or.inl one_ne_zero)
      linarith
    have hT1 : 0 < T1 := by
      have h1 := hpos_quad 0 1 (Or.inr one_ne_zero)
      linarith
    have hdet : 0 < T1 * a - 2 * b ^ 2 := by
      have h1 := hpos_quad T1 (-b) (Or.inl hT1.ne')
      have hid : 4 * T1 * (-b) ^ 2 + 8 * b * T1 * (-b) + 2 * a * T1 ^ 2 =
          2 * T1 * (T1 * a - 2 * b ^ 2) := by ring
      rw [hid] at h1
      exact (pos_iff_pos_of_mul_pos h1).mp (by positivity)
    exact ⟨ha, by simpa only [a, b, mul_pow, mul_assoc] using hdet⟩
  · intro hforall
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (polarElasticMatrix_isSymm _ _ _ _ _ _ _)) fun v hv ↦ ?_
    rcases exists_polarTensorVec v with ⟨t, r, φ, _, rfl⟩
    have hpe := polarStrainEnergy_eq_quad T0 T1 R0 R1 Φ0 Φ1 t r φ
    rcases hforall φ with ⟨ha, hdet⟩
    set a := T0 + R0 * Real.cos (4 * (Φ0 - φ))
    set b := R1 * Real.cos (2 * (Φ1 - φ))
    have hdet' : 0 < T1 * a - 2 * b ^ 2 := by
      simpa only [a, b, mul_pow, mul_assoc] using hdet
    have hT1 : 0 < T1 := by
      have : 0 ≤ 2 * b ^ 2 := by positivity
      have hT1a : 0 < T1 * a := by linarith
      exact (pos_iff_pos_of_mul_pos hT1a).mpr ha
    have hrt : r ≠ 0 ∨ t ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hv
      ext i; fin_cases i <;> simp [hnot.1, hnot.2]
    have hfac : a * (4 * T1 * t ^ 2 + 8 * b * r * t + 2 * a * r ^ 2) =
        2 * (a * r + 2 * b * t) ^ 2 + 4 * (T1 * a - 2 * b ^ 2) * t ^ 2 := by ring
    have hrhs : 0 < 2 * (a * r + 2 * b * t) ^ 2 + 4 * (T1 * a - 2 * b ^ 2) * t ^ 2 := by
      have h1 : 0 ≤ 2 * (a * r + 2 * b * t) ^ 2 := by positivity
      have h2 : 0 ≤ 4 * (T1 * a - 2 * b ^ 2) * t ^ 2 := by positivity
      rcases hrt with hr | ht
      · by_cases ht0 : t = 0
        · rw [ht0]
          have har : a * r ≠ 0 := mul_ne_zero ha.ne' hr
          have : 0 < 2 * (a * r + 2 * b * 0) ^ 2 := by
            rw [mul_zero, add_zero]; exact mul_pos two_pos (sq_pos_of_ne_zero har)
          linarith
        · have : 0 < 4 * (T1 * a - 2 * b ^ 2) * t ^ 2 :=
            mul_pos (mul_pos (by norm_num) hdet') (sq_pos_of_ne_zero ht0)
          linarith
      · have : 0 < 4 * (T1 * a - 2 * b ^ 2) * t ^ 2 :=
          mul_pos (mul_pos (by norm_num) hdet') (sq_pos_of_ne_zero ht)
        linarith
    have hquad : 0 < 4 * T1 * t ^ 2 + 8 * b * r * t + 2 * a * r ^ 2 :=
      (pos_iff_pos_of_mul_pos (hfac ▸ hrhs)).mp ha
    simp only [star_trivial]
    simp only [polarStrainEnergy_def] at hpe
    have hpe' : (1 / 2 : ℝ) *
        dotProduct (polarTensorVec t r φ 0)
          (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 0 *ᵥ polarTensorVec t r φ 0) =
        4 * T1 * t ^ 2 + 8 * b * r * t + 2 * a * r ^ 2 := by
      simpa only [a, b, mul_assoc] using hpe
    linarith

/-- Positive definiteness of a polar elastic matrix is equivalent to the angle-universal leading
principal minor inequalities of Eq. (15) (`eq:bornes1`). -/
theorem posDef_polarElasticMatrix_iff_forall_angle (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ).PosDef ↔
      ∀ φ : ℝ, 0 < T0 + R0 * Real.cos (4 * (Φ0 - φ)) ∧
        0 < T1 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) -
          2 * R1 ^ 2 * Real.cos (2 * (Φ1 - φ)) ^ 2 := by
  rw [polarElasticMatrix_eq_zero_angle, posDef_polarElasticMatrix_zero_iff_forall_angle]
  constructor
  · intro h φ
    have h' := h (φ - θ)
    have h1 : Φ0 - θ - (φ - θ) = Φ0 - φ := by ring
    have h2 : Φ1 - θ - (φ - θ) = Φ1 - φ := by ring
    rwa [h1, h2] at h'
  · intro h φ
    have h' := h (φ + θ)
    have h1 : Φ0 - (φ + θ) = Φ0 - θ - φ := by ring
    have h2 : Φ1 - (φ + θ) = Φ1 - θ - φ := by ring
    rwa [h1, h2] at h'

/-- Equivalence of the angle-universal polar bounds (`eq:bornes1`) with the frame-independent
polar bounds (`eq:bornes2` / `eq:bornes3`). -/
theorem polar_forall_angle_iff_bounds {T0 T1 R0 R1 Φ0 Φ1 : ℝ} (hR0 : 0 ≤ R0) :
    (∀ φ : ℝ, 0 < T0 + R0 * Real.cos (4 * (Φ0 - φ)) ∧
      0 < T1 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) -
        2 * R1 ^ 2 * Real.cos (2 * (Φ1 - φ)) ^ 2) ↔
    (0 < T0 - R0 ∧
      0 < T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos (4 * (Φ0 - Φ1)))) := by
  let δ := 4 * (Φ0 - Φ1)
  have hcos_sq : ∀ φ : ℝ,
      2 * Real.cos (2 * (Φ1 - φ)) ^ 2 =
        1 + Real.cos δ * Real.cos (4 * (Φ0 - φ)) + Real.sin δ * Real.sin (4 * (Φ0 - φ)) := by
    intro φ
    have h2 : 2 * Real.cos (2 * (Φ1 - φ)) ^ 2 = 1 + Real.cos (2 * (2 * (Φ1 - φ))) := by
      rw [Real.cos_two_mul (2 * (Φ1 - φ))]; ring
    have hang : 2 * (2 * (Φ1 - φ)) = 4 * (Φ0 - φ) - δ := by simp only [δ]; ring
    rw [h2, hang, Real.cos_sub]; ring
  constructor
  · intro hforall
    have h1 : 0 < T0 - R0 := by
      have h := (hforall (Φ0 - Real.pi / 4)).1
      have hang : 4 * (Φ0 - (Φ0 - Real.pi / 4)) = Real.pi := by ring
      rw [hang, Real.cos_pi] at h
      linarith
    have hT0 : 0 < T0 := by linarith
    rcases eq_or_lt_of_le hR0 with rfl | hR0_pos
    · have h := (hforall Φ1).2
      simp only [zero_mul, add_zero, sub_self, mul_zero, Real.cos_zero, one_pow, mul_one] at h
      refine ⟨h1, ?_⟩
      have hfac : T1 * (T0 ^ 2 - 0 ^ 2) - 2 * R1 ^ 2 * (T0 - 0 * Real.cos δ) =
          T0 * (T1 * T0 - 2 * R1 ^ 2) := by ring
      rw [hfac]
      exact mul_pos hT0 h
    · set A := T1 * T0 - R1 ^ 2
      set B := T1 * R0 - R1 ^ 2 * Real.cos δ
      set C := -(R1 ^ 2 * Real.sin δ)
      have hA : 0 < A := by
        have ha := (hforall (Φ0 - Real.pi / 8)).2
        have hb := (hforall (Φ0 - 3 * Real.pi / 8)).2
        have hrew_a :
            2 * R1 ^ 2 * Real.cos (2 * (Φ1 - (Φ0 - Real.pi / 8))) ^ 2 =
              R1 ^ 2 * (2 * Real.cos (2 * (Φ1 - (Φ0 - Real.pi / 8))) ^ 2) := by ring
        have hrew_b :
            2 * R1 ^ 2 * Real.cos (2 * (Φ1 - (Φ0 - 3 * Real.pi / 8))) ^ 2 =
              R1 ^ 2 * (2 * Real.cos (2 * (Φ1 - (Φ0 - 3 * Real.pi / 8))) ^ 2) := by ring
        rw [hrew_a, hcos_sq (Φ0 - Real.pi / 8)] at ha
        rw [hrew_b, hcos_sq (Φ0 - 3 * Real.pi / 8)] at hb
        have hang1 : 4 * (Φ0 - (Φ0 - Real.pi / 8)) = Real.pi / 2 := by ring
        have hang2 : 4 * (Φ0 - (Φ0 - 3 * Real.pi / 8)) = Real.pi / 2 + Real.pi := by ring
        rw [hang1, Real.cos_pi_div_two, Real.sin_pi_div_two] at ha
        rw [hang2, Real.cos_add_pi, Real.cos_pi_div_two, Real.sin_add_pi,
          Real.sin_pi_div_two] at hb
        linarith
      have hT1 : 0 < T1 := by
        have : 0 ≤ R1 ^ 2 := sq_nonneg _
        have hT1T0 : 0 < T1 * T0 := by linarith
        exact (pos_iff_pos_of_mul_pos hT1T0).mpr hT0
      have hnorm_pos : 0 < B ^ 2 + C ^ 2 ∨ (B = 0 ∧ C = 0) := by
        by_cases hBC : B = 0 ∧ C = 0
        · exact Or.inr hBC
        · left
          rw [not_and_or] at hBC
          rcases hBC with hB | hC
          · linarith [sq_pos_of_ne_zero hB, sq_nonneg C]
          · linarith [sq_nonneg B, sq_pos_of_ne_zero hC]
      have hAsq : B ^ 2 + C ^ 2 < A ^ 2 := by
        rcases hnorm_pos with hpos | ⟨hB0, hC0⟩
        · let r := Real.sqrt (B ^ 2 + C ^ 2)
          have hr : 0 < r := Real.sqrt_pos.mpr hpos
          let z : ℂ := ⟨-B, -C⟩
          have hz : ‖z‖ = r := by
            rw [Complex.norm_def, Complex.normSq_apply]
            congr 1; simp only [z]; ring
          let φ := Φ0 - z.arg / 4
          have h := (hforall φ).2
          have hrew_z :
              2 * R1 ^ 2 * Real.cos (2 * (Φ1 - φ)) ^ 2 =
                R1 ^ 2 * (2 * Real.cos (2 * (Φ1 - φ)) ^ 2) := by ring
          rw [hrew_z, hcos_sq φ] at h
          have hang : 4 * (Φ0 - φ) = z.arg := by simp only [φ]; ring
          rw [hang] at h
          have hcos_z : Real.cos z.arg = -B / r := by
            have hzre : r * Real.cos z.arg = -B := by
              rw [← hz]; exact Complex.norm_mul_cos_arg z
            exact eq_div_of_mul_eq hr.ne' (by linarith)
          have hsin_z : Real.sin z.arg = -C / r := by
            have hzim : r * Real.sin z.arg = -C := by
              rw [← hz]; exact Complex.norm_mul_sin_arg z
            exact eq_div_of_mul_eq hr.ne' (by linarith)
          have hrew :
              T1 * (T0 + R0 * Real.cos z.arg) -
                R1 ^ 2 * (1 + Real.cos δ * Real.cos z.arg + Real.sin δ * Real.sin z.arg) =
              A + B * Real.cos z.arg + C * Real.sin z.arg := by
            simp only [A, B, C]; ring
          rw [hrew, hcos_z, hsin_z] at h
          have hmul := mul_pos h hr
          have hnum : (A + B * (-B / r) + C * (-C / r)) * r = A * r - (B ^ 2 + C ^ 2) := by
            field_simp [hr.ne']; ring
          rw [hnum] at hmul
          have hrsq : r ^ 2 = B ^ 2 + C ^ 2 := Real.sq_sqrt hpos.le
          have hlt : r ^ 2 < A * r := by linarith
          have hrlt : r < A := by nlinarith
          nlinarith
        · rw [hB0, hC0]; norm_num; exact sq_pos_of_pos hA
      have hid : A ^ 2 - (B ^ 2 + C ^ 2) =
          T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) := by
        have htrig := Real.cos_sq_add_sin_sq δ
        calc
          A ^ 2 - (B ^ 2 + C ^ 2)
            = T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) +
                R1 ^ 4 * (1 - (Real.cos δ ^ 2 + Real.sin δ ^ 2)) := by
              simp only [A, B, C]; ring
          _ = T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) := by
              rw [htrig]; ring
      refine ⟨h1, ?_⟩
      have hprod : 0 < T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) := by
        linarith
      exact (pos_iff_pos_of_mul_pos hprod).mp hT1
  · rintro ⟨h1, h2⟩
    have hT0 : 0 < T0 := by linarith
    have hT0_sub_R0_sq : 0 < T0 ^ 2 - R0 ^ 2 := by
      have : T0 ^ 2 - R0 ^ 2 = (T0 - R0) * (T0 + R0) := by ring
      rw [this]; exact mul_pos h1 (by linarith)
    have hT0_R0_cos : 0 < T0 - R0 * Real.cos δ := by
      have hle : R0 * Real.cos δ ≤ R0 := mul_le_of_le_one_right hR0 (Real.cos_le_one δ)
      linarith
    have hT1 : 0 < T1 := by
      have : 0 ≤ 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ) := by positivity
      have hprod : 0 < T1 * (T0 ^ 2 - R0 ^ 2) := by linarith
      exact (pos_iff_pos_of_mul_pos hprod).mpr hT0_sub_R0_sq
    set A := T1 * T0 - R1 ^ 2
    set B := T1 * R0 - R1 ^ 2 * Real.cos δ
    set C := -(R1 ^ 2 * Real.sin δ)
    have hid : A ^ 2 - (B ^ 2 + C ^ 2) =
        T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) := by
      have htrig := Real.cos_sq_add_sin_sq δ
      calc
        A ^ 2 - (B ^ 2 + C ^ 2)
          = T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) +
              R1 ^ 4 * (1 - (Real.cos δ ^ 2 + Real.sin δ ^ 2)) := by
            simp only [A, B, C]; ring
        _ = T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) := by
            rw [htrig]; ring
    have hAsq_gt : B ^ 2 + C ^ 2 < A ^ 2 := by
      have : 0 < T1 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) :=
        mul_pos hT1 h2
      linarith
    have hA : 0 < A := by
      by_contra hA_le
      push Not at hA_le
      have hT1T0 : T1 * T0 ≤ R1 ^ 2 := by linarith [show A = T1 * T0 - R1 ^ 2 from rfl]
      have hbound1 : T0 * (T1 * (T0 ^ 2 - R0 ^ 2)) ≤ R1 ^ 2 * (T0 ^ 2 - R0 ^ 2) := by
        have h1' : T0 * (T1 * (T0 ^ 2 - R0 ^ 2)) = (T1 * T0) * (T0 ^ 2 - R0 ^ 2) := by ring
        rw [h1']
        exact mul_le_mul_of_nonneg_right hT1T0 hT0_sub_R0_sq.le
      have hbound2 : 2 * R1 ^ 2 * (T0 - R0) ≤ 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ) := by
        nlinarith [sq_nonneg R1, mul_le_of_le_one_right hR0 (Real.cos_le_one δ)]
      have hbound3 :
          T0 * (2 * R1 ^ 2 * (T0 - R0)) ≤ T0 * (2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) :=
        mul_le_mul_of_nonneg_left hbound2 hT0.le
      have hid_diff : R1 ^ 2 * (T0 ^ 2 - R0 ^ 2) - T0 * (2 * R1 ^ 2 * (T0 - R0)) =
          -(R1 ^ 2 * (T0 - R0) ^ 2) := by ring
      have hnonpos :
          T0 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) ≤ 0 := by
        nlinarith [sq_nonneg (T0 - R0), sq_nonneg R1]
      have hpos_prod :
          0 < T0 * (T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos δ)) :=
        mul_pos hT0 h2
      linarith
    intro φ
    refine ⟨?_, ?_⟩
    · have hge : -R0 ≤ R0 * Real.cos (4 * (Φ0 - φ)) := by
        have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (4 * (Φ0 - φ))) hR0
        linarith
      linarith
    · have hrew_phi :
          2 * R1 ^ 2 * Real.cos (2 * (Φ1 - φ)) ^ 2 =
            R1 ^ 2 * (2 * Real.cos (2 * (Φ1 - φ)) ^ 2) := by ring
      rw [hrew_phi, hcos_sq φ]
      have hrew :
          T1 * (T0 + R0 * Real.cos (4 * (Φ0 - φ))) -
            R1 ^ 2 * (1 + Real.cos δ * Real.cos (4 * (Φ0 - φ)) +
              Real.sin δ * Real.sin (4 * (Φ0 - φ))) =
          A + B * Real.cos (4 * (Φ0 - φ)) + C * Real.sin (4 * (Φ0 - φ)) := by
        simp only [A, B, C]; ring
      rw [hrew]
      have hcs : (B * Real.cos (4 * (Φ0 - φ)) + C * Real.sin (4 * (Φ0 - φ))) ^ 2 ≤
          B ^ 2 + C ^ 2 := by
        have htrig := Real.cos_sq_add_sin_sq (4 * (Φ0 - φ))
        nlinarith [sq_nonneg (B * Real.sin (4 * (Φ0 - φ)) - C * Real.cos (4 * (Φ0 - φ)))]
      nlinarith

/-- Main polar positive-definiteness criterion (Eqs. (16) and (18)): for `R₀ ≥ 0`,
`polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ` is positive definite iff
`T₀ - R₀ > 0` and `T₁(T₀² - R₀²) - 2 R₁²[T₀ - R₀ cos 4(Φ₀ - Φ₁)] > 0`. -/
theorem posDef_polarElasticMatrix_iff {T0 T1 R0 R1 Φ0 Φ1 θ : ℝ} (hR0 : 0 ≤ R0) :
    (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ).PosDef ↔
      0 < T0 - R0 ∧
        0 < T1 * (T0 ^ 2 - R0 ^ 2) - 2 * R1 ^ 2 * (T0 - R0 * Real.cos (4 * (Φ0 - Φ1))) :=
  (posDef_polarElasticMatrix_iff_forall_angle T0 T1 R0 R1 Φ0 Φ1 θ).trans
    (polar_forall_angle_iff_bounds hR0)

/-- Strict positivity of both isotropy invariants `T₀ > 0` and `T₁ > 0` for any positive-definite
polar elastic matrix. -/
theorem polar_isotropy_invariants_pos {T0 T1 R0 R1 Φ0 Φ1 θ : ℝ} (hR0 : 0 ≤ R0)
    (hpos : (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ).PosDef) :
    0 < T0 ∧ 0 < T1 := by
  rcases (posDef_polarElasticMatrix_iff hR0).mp hpos with ⟨h1, h2⟩
  have hT0 : 0 < T0 := by linarith
  have hsq : 0 < T0 ^ 2 - R0 ^ 2 := by
    have : T0 ^ 2 - R0 ^ 2 = (T0 - R0) * (T0 + R0) := by ring
    rw [this]; exact mul_pos h1 (by linarith)
  have hcos : 0 < T0 - R0 * Real.cos (4 * (Φ0 - Φ1)) := by
    have hle := mul_le_of_le_one_right hR0 (Real.cos_le_one (4 * (Φ0 - Φ1)))
    linarith
  have hT1 : 0 < T1 := by
    have : 0 ≤ 2 * R1 ^ 2 * (T0 - R0 * Real.cos (4 * (Φ0 - Φ1))) := by positivity
    have hprod : 0 < T1 * (T0 ^ 2 - R0 ^ 2) := by linarith
    exact (pos_iff_pos_of_mul_pos hprod).mpr hsq
  exact ⟨hT0, hT1⟩

end PolarStrainEnergyBounds

end Papers.arxiv_2309_04512
