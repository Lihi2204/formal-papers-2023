module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2303_04752.Defs

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
import TauCeti.Probability.Moments.Determinacy

/-!
# Moments, Moment Determinacy, and Small-Ball Bounds for Adam and Eve

Analytic distribution tools for the formalization of *Eve, Adam and the Preferential Attachment
Tree* (`arXiv:2303.04752`), proved under standard Lean axioms:

1. **Moments & exponential integrability**: natural power moments of `betaMeasure u v` and
   `ggMeasure u 2`, mixed Beta `(1, 2)` moments, and exponential moment integrability for
   `ggMeasure u 2`, `(betaMeasure α β).prod (ggMeasure u 2)`, and linear combinations of the
   joint Adam–Eve limit law `adamEveLimitMeasure`.
2. **1D and 2D moment determinacy**: uniqueness of finite measures on `ℝ` and `ℝ × ℝ` determined
   by all polynomial moments under exponential integrability.
3. **Joint Adam–Eve limit degree bounds**: exact Beta `(1, 2)` tail formulas, the four bounds of
   Lemma 2.2 (`lem_control_limit_degree_target`), and the dyadic union bound for Adam and Eve not
   eventually entering the `ε`-packet (`target_adam_eve_not_in_limit_packet_le`).

## Main declarations

- `Papers.«arxiv-2303.04752».integral_one_sub_pow_betaMeasure`,
  `Papers.«arxiv-2303.04752».integral_pow_mul_one_sub_pow_betaMeasure_one_two`,
  `Papers.«arxiv-2303.04752».integrable_pow_ggMeasure_two`,
  `Papers.«arxiv-2303.04752».integral_pow_ggMeasure_two`,
  `Papers.«arxiv-2303.04752».exists_pos_integrable_exp_abs_ggMeasure_two`,
  `Papers.«arxiv-2303.04752».exists_pos_integrable_exp_abs_prod_one_sub_mul`,
  `Papers.«arxiv-2303.04752».exists_pos_integrable_exp_abs_adamEve_lincomb`.
- `Papers.«arxiv-2303.04752».measure_eq_of_forall_integral_pow_eq`,
  `Papers.«arxiv-2303.04752».measure_prod_eq_of_forall_integral_pow_eq`.
- `Papers.«arxiv-2303.04752».adamEveLimitMeasure`, `Papers.«arxiv-2303.04752».adamLimitDegreeFun`,
  `Papers.«arxiv-2303.04752».eveLimitDegreeFun`,
  `Papers.«arxiv-2303.04752».integral_betaMeasure_one_beta`,
  `Papers.«arxiv-2303.04752».betaMeasure_one_two_real_Iic`,
  `Papers.«arxiv-2303.04752».betaMeasure_one_two_real_one_sub_le`,
  `Papers.«arxiv-2303.04752».lem_control_limit_degree_target`,
  `Papers.«arxiv-2303.04752».target_adam_eve_not_in_limit_packet_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Moments and exponential integrability of `betaMeasure` and `ggMeasure` -/

/-- Natural power moments of `1 - x` under `betaMeasure u v` for `u > 0` and `v > 0`. -/
theorem integral_one_sub_pow_betaMeasure {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    ∫ x, (1 - x) ^ n ∂betaMeasure u v =
      Real.Gamma (v + n) * Real.Gamma (u + v) / (Real.Gamma v * Real.Gamma (u + v + n)) := by
  have hmap := TauCeti.Probability.betaMeasure_map_one_sub u v
  have hmeas : AEMeasurable (fun x : ℝ ↦ 1 - x) (betaMeasure u v) := by fun_prop
  have hpow : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n) ((betaMeasure u v).map (fun x ↦ 1 - x)) := by
    fun_prop
  calc
    ∫ x, (1 - x) ^ n ∂betaMeasure u v
        = ∫ x, x ^ n ∂((betaMeasure u v).map (fun x ↦ 1 - x)) :=
          (integral_map hmeas hpow).symm
    _ = ∫ x, x ^ n ∂betaMeasure v u := by rw [hmap]
    _ = Real.Gamma (v + n) * Real.Gamma (v + u) / (Real.Gamma v * Real.Gamma (v + u + n)) :=
          TauCeti.Probability.integral_pow_betaMeasure hv hu n
    _ = Real.Gamma (v + n) * Real.Gamma (u + v) / (Real.Gamma v * Real.Gamma (u + v + n)) := by
          ring_nf

/-- Joint natural power moments `∫ x, x ^ r * (1 - x) ^ s ∂betaMeasure 1 2`. -/
theorem integral_pow_mul_one_sub_pow_betaMeasure_one_two (r s : ℕ) :
    ∫ x, x ^ r * (1 - x) ^ s ∂betaMeasure 1 2 =
      (r.factorial : ℝ) * ((s + 1).factorial : ℝ) * 2 / ((r + s + 2).factorial : ℝ) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hq : 0 < (1 : ℝ) + (r : ℝ) := by positivity
  have hs : 0 < (2 : ℝ) + (s : ℝ) := by positivity
  have hbeta := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
    (q := (r : ℝ)) (s := (s : ℝ)) h1 h2 hq hs
  have hcongr : (∫ x, x ^ r * (1 - x) ^ s ∂betaMeasure 1 2) =
      ∫ x, x ^ (r : ℝ) * (1 - x) ^ (s : ℝ) ∂betaMeasure 1 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [Real.rpow_natCast]
  rw [hcongr, hbeta, ProbabilityTheory.beta, ProbabilityTheory.beta]
  have hg1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hg3 : Real.Gamma ((1 : ℝ) + 2) = 2 := by
    rw [show (1 : ℝ) + 2 = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hg2, mul_one]
  have hgr : Real.Gamma ((1 : ℝ) + (r : ℝ)) = (r.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hgs : Real.Gamma ((2 : ℝ) + (s : ℝ)) = ((s + 1).factorial : ℝ) := by
    have hcast : (2 : ℝ) + (s : ℝ) = ((s + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.Gamma_nat_eq_factorial]
  have hgrs : Real.Gamma ((1 : ℝ) + (r : ℝ) + ((2 : ℝ) + (s : ℝ))) =
      ((r + s + 2).factorial : ℝ) := by
    have hcast : (1 : ℝ) + (r : ℝ) + ((2 : ℝ) + (s : ℝ)) = ((r + s + 2 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast, Real.Gamma_nat_eq_factorial]
  rw [hg1, hg2, hg3, hgr, hgs, hgrs]
  have hfac_ne : ((r + s + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]

/-- Natural power moments are integrable under `ggMeasure u 2` for `u > 0`. -/
theorem integrable_pow_ggMeasure_two {u : ℝ} (hu : 0 < u) (p : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ p) (ggMeasure u 2) := by
  rw [ggMeasure_def, TauCeti.Probability.integrable_pow_generalizedGammaMeasure_iff
    (div_pos hu zero_lt_two) zero_lt_one p]
  positivity

/-- Natural power moments of `ggMeasure u 2` for `u > 0`. -/
theorem integral_pow_ggMeasure_two {u : ℝ} (hu : 0 < u) (p : ℕ) :
    ∫ z, z ^ p ∂ggMeasure u 2 = Real.Gamma ((u + p) / 2) / Real.Gamma (u / 2) := by
  rw [ggMeasure_def, TauCeti.Probability.integral_pow_generalizedGammaMeasure
    (div_pos hu zero_lt_two) two_ne_zero zero_lt_one p (by positivity)]
  have heq : u / 2 + (p : ℝ) / 2 = (u + p) / 2 := by ring
  rw [one_pow, one_mul, heq]

/-- Exponential integrability of `ggMeasure u 2` for every `u > 0`. -/
theorem exists_pos_integrable_exp_abs_ggMeasure_two {u : ℝ} (hu : 0 < u) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun z : ℝ ↦ Real.exp (a * |z|)) (ggMeasure u 2) := by
  refine ⟨1, zero_lt_one, ?_⟩
  let s : ℝ := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 zero_lt_two
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have ha : 0 < u / 2 := div_pos hu zero_lt_two
  let _ : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure (u / 2) 2 s) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha two_ne_zero hs
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (TauCeti.Probability.generalizedGammaMeasure (u / 2) 2 s) := integrable_const 1
  rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity] at hint_one
  have hint_pdf : Integrable (TauCeti.Probability.generalizedGammaPDFReal (u / 2) 2 s) volume := by
    have h1 := (integrable_withDensity_iff
      (TauCeti.Probability.measurable_generalizedGammaPDF (u / 2) 2 s)
      (Eventually.of_forall fun x ↦ by
        rw [TauCeti.Probability.generalizedGammaPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top)).1 hint_one
    simpa [TauCeti.Probability.toReal_generalizedGammaPDF] using h1
  let C : ℝ := Real.exp 1 * s ^ u
  have hdom : Integrable (fun z : ℝ ↦ ggPDFReal u 2 z * Real.exp (1 * |z|)) volume := by
    refine (hint_pdf.const_mul C).mono'
      ((measurable_ggPDFReal u 2).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hnonneg : 0 ≤ ggPDFReal u 2 z * Real.exp (1 * |z|) :=
      mul_nonneg (ggPDFReal_nonneg u 2 z) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hnonneg]
    rcases le_or_gt z 0 with hz | hz
    · simp [ggPDFReal_of_nonpos hz,
        TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hz]
    · rw [ggPDFReal_of_pos hu zero_lt_two hz,
        TauCeti.Probability.generalizedGammaPDFReal_of_pos ha two_ne_zero hs hz,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hz, one_mul,
        show u / 2 * 2 - 1 = u - 1 by ring]
      simp only [Real.rpow_two]
      have hz_quad : z ≤ 1 + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
      have hexp_bound : Real.exp (-z ^ 2) * Real.exp z ≤ Real.exp 1 * Real.exp (-(z / s) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hdiv : (z / s) ^ 2 = z ^ 2 / 2 := by rw [div_pow, hs_sq]
        linarith
      have hrpow_eq : (z / s) ^ (u - 1) = z ^ (u - 1) * s ^ (-(u - 1)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hz.le (inv_nonneg.2 hs.le),
          Real.inv_rpow hs.le, Real.rpow_neg hs.le]
      have hs_pow : s ^ u * (s⁻¹ * s ^ (-(u - 1))) = 1 := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs, ← Real.rpow_add hs]
        have hexp0 : u + (-1 + -(u - 1)) = 0 := by ring
        rw [hexp0, Real.rpow_zero]
      calc
        2 / Real.Gamma (u / 2) * z ^ (u - 1) * Real.exp (-z ^ 2) * Real.exp z
            = (2 / Real.Gamma (u / 2) * z ^ (u - 1)) * (Real.exp (-z ^ 2) * Real.exp z) := by ring
        _ ≤ (2 / Real.Gamma (u / 2) * z ^ (u - 1)) * (Real.exp 1 * Real.exp (-(z / s) ^ 2)) := by
              gcongr
        _ = C * (2 / (s * Real.Gamma (u / 2)) * (z / s) ^ (u - 1) * Real.exp (-(z / s) ^ 2)) := by
              rw [hrpow_eq]
              dsimp [C]
              calc
                2 / Real.Gamma (u / 2) * z ^ (u - 1) * (Real.exp 1 * Real.exp (-(z / s) ^ 2))
                    = (Real.exp 1 * (s ^ u * (s⁻¹ * s ^ (-(u - 1))))) *
                        (2 / Real.Gamma (u / 2) * z ^ (u - 1) * Real.exp (-(z / s) ^ 2)) := by
                      rw [hs_pow, mul_one]
                      ring
                _ = Real.exp 1 * s ^ u *
                      (2 / (s * Real.Gamma (u / 2)) * (z ^ (u - 1) * s ^ (-(u - 1))) *
                        Real.exp (-(z / s) ^ 2)) := by
                      have hγ : Real.Gamma (u / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
                      field_simp [hs.ne', hγ]
  rw [ggMeasure_eq_withDensity]
  refine (integrable_withDensity_iff ((measurable_ggPDFReal u 2).ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
  have hrew : (fun z : ℝ ↦ Real.exp (1 * |z|) * (ENNReal.ofReal (ggPDFReal u 2 z)).toReal) =
      fun z : ℝ ↦ ggPDFReal u 2 z * Real.exp (1 * |z|) := by
    ext z
    rw [ENNReal.toReal_ofReal (ggPDFReal_nonneg u 2 z), mul_comm]
  rw [hrew]
  exact hdom

/-- Exponential moment integrability of `(1 - x) * z` under `(betaMeasure α β).prod (ggMeasure u 2)`
for positive shape parameters. -/
theorem exists_pos_integrable_exp_abs_prod_one_sub_mul {α β u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) :
    ∃ a : ℝ, 0 < a ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * |(1 - p.1) * p.2|))
        ((betaMeasure α β).prod (ggMeasure u 2)) := by
  let _ := isProbabilityMeasureBeta hα hβ
  let _ := isProbabilityMeasure_ggMeasure hu zero_lt_two
  obtain ⟨a, ha, hint⟩ := exists_pos_integrable_exp_abs_ggMeasure_two hu
  refine ⟨a, ha, ?_⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * |p.2|))
      ((betaMeasure α β).prod (ggMeasure u 2)) := hint.comp_snd (μ := betaMeasure α β)
  refine hint_prod.mono' (by fun_prop) ?_
  have hae_beta : ∀ᵐ p : ℝ × ℝ ∂((betaMeasure α β).prod (ggMeasure u 2)), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (TauCeti.Probability.ae_mem_Icc_betaMeasure α β)
  filter_upwards [hae_beta] with p hp
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha.le)
  rw [abs_mul]
  have h1 : |1 - p.1| ≤ 1 := abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
  nlinarith [abs_nonneg p.2]

/-- Exponential moment integrability for any linear combination
`t₁ * (x * y * z) + t₂ * ((1 - x) * y * z)` under
`(betaMeasure 1 2).prod ((betaMeasure 3 1).prod (ggMeasure 5 2))`. -/
theorem exists_pos_integrable_exp_abs_adamEve_lincomb (t₁ t₂ : ℝ) :
    ∃ a : ℝ, 0 < a ∧
      Integrable
        (fun p : ℝ × ℝ × ℝ ↦
          Real.exp (a * |t₁ * (p.1 * p.2.1 * p.2.2) + t₂ * ((1 - p.1) * p.2.1 * p.2.2)|))
        ((betaMeasure 1 2).prod ((betaMeasure 3 1).prod (ggMeasure 5 2))) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h5 : (0 : ℝ) < 5 := by norm_num
  let _ := isProbabilityMeasureBeta h1 h2
  let _ := isProbabilityMeasureBeta h3 h1
  let _ := isProbabilityMeasure_ggMeasure h5 h2
  obtain ⟨a₀, ha₀, hint₀⟩ := exists_pos_integrable_exp_abs_ggMeasure_two h5
  let M : ℝ := |t₁| + |t₂| + 1
  have hM : 0 < M := by positivity
  refine ⟨a₀ / M, div_pos ha₀ hM, ?_⟩
  let μAE := (betaMeasure 1 2).prod ((betaMeasure 3 1).prod (ggMeasure 5 2))
  have hint_prod : Integrable (fun p : ℝ × ℝ × ℝ ↦ Real.exp (a₀ * |p.2.2|)) μAE :=
    (hint₀.comp_snd (μ := betaMeasure 3 1)).comp_snd (μ := betaMeasure 1 2)
  refine hint_prod.mono' (by fun_prop) ?_
  have hae1 : ∀ᵐ p : ℝ × ℝ × ℝ ∂μAE, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 2)
  have hae2 : ∀ᵐ p : ℝ × ℝ × ℝ ∂μAE, p.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      (TauCeti.Probability.ae_mem_Icc_betaMeasure 3 1)
  filter_upwards [hae1, hae2] with p hp1 hp2
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.2 ?_
  have hb1 : |p.1| ≤ 1 := abs_le.2 ⟨by linarith [hp1.1], hp1.2⟩
  have hb1' : |1 - p.1| ≤ 1 := abs_le.2 ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
  have hb2 : |p.2.1| ≤ 1 := abs_le.2 ⟨by linarith [hp2.1], hp2.2⟩
  have hterm1 : |p.1 * p.2.1 * p.2.2| ≤ |p.2.2| := by
    rw [abs_mul, abs_mul]
    calc
      |p.1| * |p.2.1| * |p.2.2| ≤ 1 * 1 * |p.2.2| := by gcongr
      _ = |p.2.2| := by ring
  have hterm2 : |(1 - p.1) * p.2.1 * p.2.2| ≤ |p.2.2| := by
    rw [abs_mul, abs_mul]
    calc
      |1 - p.1| * |p.2.1| * |p.2.2| ≤ 1 * 1 * |p.2.2| := by gcongr
      _ = |p.2.2| := by ring
  have hlin : |t₁ * (p.1 * p.2.1 * p.2.2) + t₂ * ((1 - p.1) * p.2.1 * p.2.2)| ≤ M * |p.2.2| := by
    calc
      |t₁ * (p.1 * p.2.1 * p.2.2) + t₂ * ((1 - p.1) * p.2.1 * p.2.2)|
          ≤ |t₁ * (p.1 * p.2.1 * p.2.2)| + |t₂ * ((1 - p.1) * p.2.1 * p.2.2)| := abs_add_le _ _
      _ = |t₁| * |p.1 * p.2.1 * p.2.2| + |t₂| * |(1 - p.1) * p.2.1 * p.2.2| := by
            rw [abs_mul t₁, abs_mul t₂]
      _ ≤ |t₁| * |p.2.2| + |t₂| * |p.2.2| := by gcongr
      _ ≤ M * |p.2.2| := by
            dsimp [M]
            nlinarith [abs_nonneg p.2.2]
  calc
    (a₀ / M) * |t₁ * (p.1 * p.2.1 * p.2.2) + t₂ * ((1 - p.1) * p.2.1 * p.2.2)|
        ≤ (a₀ / M) * (M * |p.2.2|) := by gcongr
    _ = a₀ * |p.2.2| := by field_simp [hM.ne']

/-! ### 2. One-dimensional and two-dimensional moment determinacy -/

/-- One-dimensional moment determinacy under exponential integrability. -/
theorem measure_eq_of_forall_integral_pow_eq {μ ν : Measure ℝ}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ)
    (hν : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) ν)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    μ = ν :=
  TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp hμ hν hmom

private theorem isFiniteMeasure_of_exists_integrable_exp_prod {μ : Measure (ℝ × ℝ)}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * (|p.1| + |p.2|))) μ) :
    IsFiniteMeasure μ := by
  obtain ⟨a, ha, hint⟩ := hμ
  have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) μ :=
    hint.mono' aestronglyMeasurable_const (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg zero_le_one]
      exact Real.one_le_exp (mul_nonneg ha.le (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1

private theorem integrable_pow_prod_of_exists_integrable_exp {μ : Measure (ℝ × ℝ)}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * (|p.1| + |p.2|))) μ)
    (r s : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s) μ := by
  obtain ⟨a, ha, hint⟩ := hμ
  let n := r + s
  let C : ℝ := (n.factorial : ℝ) / a ^ n
  refine (hint.const_mul C).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
  have hu : 0 ≤ |p.1| + |p.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hau : 0 ≤ a * (|p.1| + |p.2|) := mul_nonneg ha.le hu
  have hterm_le : (a * (|p.1| + |p.2|)) ^ n / (n.factorial : ℝ) ≤
      Real.exp (a * (|p.1| + |p.2|)) := by
    have hsingle := Finset.single_le_sum
      (f := fun i : ℕ ↦ (a * (|p.1| + |p.2|)) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self n))
    exact hsingle.trans (Real.sum_le_exp_of_nonneg hau (n + 1))
  have hpow_le : (|p.1| + |p.2|) ^ n ≤ C * Real.exp (a * (|p.1| + |p.2|)) := by
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.2 (Nat.factorial_pos n)
    have ha_pow : 0 < a ^ n := pow_pos ha n
    dsimp [C]
    rw [mul_pow] at hterm_le
    have h1 : a ^ n * (|p.1| + |p.2|) ^ n ≤ Real.exp (a * (|p.1| + |p.2|)) * (n.factorial : ℝ) :=
      (div_le_iff₀ hfac).1 hterm_le
    rw [div_mul_eq_mul_div, le_div_iff₀' ha_pow]
    linarith
  have hprod_le : ‖p.1 ^ r * p.2 ^ s‖ ≤ (|p.1| + |p.2|) ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have h1 : |p.1| ^ r ≤ (|p.1| + |p.2|) ^ r := by gcongr; linarith [abs_nonneg p.2]
    have h2 : |p.2| ^ s ≤ (|p.1| + |p.2|) ^ s := by gcongr; linarith [abs_nonneg p.1]
    calc
      |p.1| ^ r * |p.2| ^ s ≤ (|p.1| + |p.2|) ^ r * (|p.1| + |p.2|) ^ s := by gcongr
      _ = (|p.1| + |p.2|) ^ n := (pow_add _ r s).symm
  exact hprod_le.trans hpow_le

private theorem exists_integrable_exp_map_linear {μ : Measure (ℝ × ℝ)}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * (|p.1| + |p.2|))) μ)
    (t₁ t₂ : ℝ) :
    ∃ a' : ℝ, 0 < a' ∧
      Integrable (fun x : ℝ ↦ Real.exp (a' * |x|))
        (μ.map (fun p : ℝ × ℝ ↦ t₁ * p.1 + t₂ * p.2)) := by
  obtain ⟨a, ha, hint⟩ := hμ
  let M : ℝ := max |t₁| |t₂| + 1
  have hM : 0 < M := by positivity
  refine ⟨a / M, div_pos ha hM, ?_⟩
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_def, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.2 ?_
  have hlin : |t₁ * p.1 + t₂ * p.2| ≤ M * (|p.1| + |p.2|) := by
    calc
      |t₁ * p.1 + t₂ * p.2| ≤ |t₁ * p.1| + |t₂ * p.2| := abs_add_le _ _
      _ = |t₁| * |p.1| + |t₂| * |p.2| := by rw [abs_mul, abs_mul]
      _ ≤ M * |p.1| + M * |p.2| := by
            have ht1 : |t₁| ≤ M := (le_max_left _ _).trans (by linarith)
            have ht2 : |t₂| ≤ M := (le_max_right _ _).trans (by linarith)
            gcongr
      _ = M * (|p.1| + |p.2|) := by ring
  calc
    (a / M) * |t₁ * p.1 + t₂ * p.2| ≤ (a / M) * (M * (|p.1| + |p.2|)) := by gcongr
    _ = a * (|p.1| + |p.2|) := by field_simp [hM.ne']

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Two-dimensional moment determinacy under exponential integrability on both coordinates. -/
theorem measure_prod_eq_of_forall_integral_pow_eq {μ ν : Measure (ℝ × ℝ)}
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * (|p.1| + |p.2|))) μ)
    (hν : ∃ a : ℝ, 0 < a ∧ Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * (|p.1| + |p.2|))) ν)
    (hmom : ∀ r s : ℕ, ∫ p : ℝ × ℝ, p.1 ^ r * p.2 ^ s ∂μ = ∫ p : ℝ × ℝ, p.1 ^ r * p.2 ^ s ∂ν) :
    μ = ν := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_of_exists_integrable_exp_prod hμ
  let _ : IsFiniteMeasure ν := isFiniteMeasure_of_exists_integrable_exp_prod hν
  have hlin_eq : ∀ t₁ t₂ : ℝ,
      μ.map (fun p : ℝ × ℝ ↦ t₁ * p.1 + t₂ * p.2) =
        ν.map (fun p : ℝ × ℝ ↦ t₁ * p.1 + t₂ * p.2) := by
    intro t₁ t₂
    refine measure_eq_of_forall_integral_pow_eq
      (exists_integrable_exp_map_linear hμ t₁ t₂)
      (exists_integrable_exp_map_linear hν t₁ t₂) fun n ↦ ?_
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    have hexp : ∀ p : ℝ × ℝ, (t₁ * p.1 + t₂ * p.2) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * t₁ ^ k * t₂ ^ (n - k)) * (p.1 ^ k * p.2 ^ (n - k)) := by
      intro p
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [hexp]
    rw [integral_finset_sum_real _ fun k _ ↦
        (integrable_pow_prod_of_exists_integrable_exp hμ k (n - k)).const_mul _,
      integral_finset_sum_real _ fun k _ ↦
        (integrable_pow_prod_of_exists_integrable_exp hν k (n - k)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hmom k (n - k)]
  let emb : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have hemb_meas : Measurable emb := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.2 fun i ↦ ?_)
    fin_cases i <;> fun_prop
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    exact Prod.ext h0 h1
  have hemb : MeasurableEmbedding emb := hemb_meas.measurableEmbedding hemb_inj
  have hchar : charFun (μ.map emb) = charFun (ν.map emb) := by
    ext t
    rw [charFun_map_eq_charFun_map_inner_one hemb_meas.aemeasurable t,
      charFun_map_eq_charFun_map_inner_one hemb_meas.aemeasurable t]
    have hinner : (fun p : ℝ × ℝ ↦ ⟪emb p, t⟫) = fun p : ℝ × ℝ ↦ t 0 * p.1 + t 1 * p.2 := by
      ext p
      simp [emb, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [hinner, hlin_eq (t 0) (t 1)]
  exact hemb.map_injective (Measure.ext_of_charFun hchar)

/-! ### 3. Joint Adam–Eve limit degree bounds (Lemma 2.2 and Eq. `(eq:limitfirst)`) -/

/-- Joint limit law of `(B₁, B₂, Z₃)` conditionally on vertex `3` attaching to vertex `2`, where
`B₁ ~ β(1, 2)`, `B₂ ~ β(3, 1)`, and `Z₃ ~ GG(5, 2)` are independent. -/
noncomputable def adamEveLimitMeasure : Measure (ℝ × ℝ × ℝ) :=
  (betaMeasure 1 2).prod ((betaMeasure 3 1).prod (ggMeasure 5 2))

theorem adamEveLimitMeasure_def :
    adamEveLimitMeasure = (betaMeasure 1 2).prod ((betaMeasure 3 1).prod (ggMeasure 5 2)) :=
  rfl

instance instIsProbabilityMeasureAdamEveLimitMeasure :
    IsProbabilityMeasure adamEveLimitMeasure := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h5 : (0 : ℝ) < 5 := by norm_num
  let _ := isProbabilityMeasureBeta h1 h2
  let _ := isProbabilityMeasureBeta h3 h1
  let _ := isProbabilityMeasure_ggMeasure h5 h2
  rw [adamEveLimitMeasure_def]
  infer_instance

/-- Adam's limiting degree `D₁ = B₁ * B₂ * Z₃` as a function on `ℝ × ℝ × ℝ`. -/
def adamLimitDegreeFun (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * p.2.1 * p.2.2

theorem adamLimitDegreeFun_def (p : ℝ × ℝ × ℝ) :
    adamLimitDegreeFun p = p.1 * p.2.1 * p.2.2 :=
  rfl

@[fun_prop]
theorem measurable_adamLimitDegreeFun : Measurable adamLimitDegreeFun := by
  unfold adamLimitDegreeFun
  fun_prop

/-- Eve's limiting degree `D₂ = (1 - B₁) * B₂ * Z₃` as a function on `ℝ × ℝ × ℝ`. -/
def eveLimitDegreeFun (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 - p.1) * p.2.1 * p.2.2

theorem eveLimitDegreeFun_def (p : ℝ × ℝ × ℝ) :
    eveLimitDegreeFun p = (1 - p.1) * p.2.1 * p.2.2 :=
  rfl

@[fun_prop]
theorem measurable_eveLimitDegreeFun : Measurable eveLimitDegreeFun := by
  unfold eveLimitDegreeFun
  fun_prop

/-- Product measure real-value section integral identity. -/
theorem measureReal_prod_eq_integral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real {y | (x, y) ∈ S} ∂μ := by
  rw [measureReal_def, Measure.prod_apply hS]
  have hmeas : Measurable fun x : α ↦ ν (Prod.mk x ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  have hfin : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' S) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ measure_ne_top ν _
  have hsec_eq : (fun x : α ↦ ν.real {y | (x, y) ∈ S}) = fun x : α ↦ ν.real (Prod.mk x ⁻¹' S) := rfl
  rw [hsec_eq, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hmeas.ennreal_toReal.aestronglyMeasurable)]
  congr 1
  refine lintegral_congr_ae (hfin.mono fun x hx ↦ ?_)
  exact (ENNReal.ofReal_toReal hx).symm

/-- Integration formula against `betaMeasure α 1` on `(0, 1]` for `α > 0`. -/
theorem integral_betaMeasure_alpha_one {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ y : ℝ, f y ∂betaMeasure α 1 = ∫ y in Set.Ioc (0 : ℝ) 1, α * y ^ (α - 1) * f y := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  rw [TauCeti.Probability.integral_betaMeasure_eq hα h1, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hy, betaPDFReal_eq_gamma_div hy.1 hy.2, Real.Gamma_one,
      Real.Gamma_add_one hα.ne']
    have hγ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    simp only [sub_self, Real.rpow_zero, mul_one]
    field_simp [hγ]
  · rw [Set.indicator_of_notMem hy]
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
    have hpdf0 : betaPDFReal α 1 y = 0 := by
      rw [betaPDFReal]
      split_ifs with h
      · rcases hy with hy0 | hy1 <;> linarith [h.1, h.2]
      · rfl
    simp [hpdf0]

/-- Integration formula against `betaMeasure 1 β` on `(0, 1]` for `β > 0`. -/
theorem integral_betaMeasure_one_beta {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂betaMeasure 1 β = ∫ x in Set.Ioc (0 : ℝ) 1, β * (1 - x) ^ (β - 1) * f x := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  rw [TauCeti.Probability.integral_betaMeasure_eq h1 hβ, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, betaPDFReal_eq_gamma_div hx.1 hx.2, Real.Gamma_one,
      add_comm 1 β, Real.Gamma_add_one hβ.ne']
    have hγ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    simp only [sub_self, Real.rpow_zero, mul_one, one_mul]
    field_simp [hγ]
  · rw [Set.indicator_of_notMem hx]
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    have hpdf0 : betaPDFReal 1 β x = 0 := by
      rw [betaPDFReal]
      split_ifs with h
      · rcases hx with hx0 | hx1 <;> linarith [h.1, h.2]
      · rfl
    simp [hpdf0]

/-- Exact cumulative distribution function `P(B₁ ≤ x) = 2x - x²` of `betaMeasure 1 2`
on `[0, 1]`. -/
theorem betaMeasure_one_two_real_Iic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (betaMeasure 1 2).real (Set.Iic x) = 2 * x - x ^ 2 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  let _ := isProbabilityMeasureBeta h1 h2
  rw [← integral_indicator_one measurableSet_Iic, integral_betaMeasure_one_beta h2]
  have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) x ∪ Set.Ioc x 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hx0 hx1).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioc x 1) := Set.Ioc_disjoint_Ioc.2 (by simp)
  have hint_on : IntegrableOn
      (fun t : ℝ ↦ 2 * (1 - t) ^ ((2 : ℝ) - 1) * (Set.Iic x).indicator (1 : ℝ → ℝ) t)
      (Set.Ioc (0 : ℝ) 1) := by
    refine Integrable.mono'
      (g := fun t : ℝ ↦ 2 * (1 - t))
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * (1 - t)).integrableOn_Ioc
      ((by fun_prop : Measurable fun t : ℝ ↦ 2 * (1 - t) ^ ((2 : ℝ) - 1)).mul
        (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have hnonneg : 0 ≤ 1 - t := by linarith [ht.2]
    have hpow : 2 * (1 - t) ^ ((2 : ℝ) - 1) = 2 * (1 - t) := by norm_num
    rw [hpow]
    by_cases htx : t ∈ Set.Iic x
    · simp [Set.indicator_of_mem htx, abs_of_nonneg hnonneg]
    · simp [Set.indicator_of_notMem htx, hnonneg]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    (hint_on.mono_set (Set.Ioc_subset_Ioc_right hx1))
    (hint_on.mono_set (Set.Ioc_subset_Ioc_left hx0))]
  have hleft : (∫ t in Set.Ioc (0 : ℝ) x,
      2 * (1 - t) ^ ((2 : ℝ) - 1) * (Set.Iic x).indicator (1 : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..x, 2 * (1 - t) := by
    rw [intervalIntegral.integral_of_le hx0]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_Iic.2 ht.2)]
    norm_num
  have hright : (∫ t in Set.Ioc x 1,
      2 * (1 - t) ^ ((2 : ℝ) - 1) * (Set.Iic x).indicator (1 : ℝ → ℝ) t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [Set.indicator_of_notMem (Set.notMem_Iic.2 ht.1), mul_zero]
  rw [hleft, hright, add_zero]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ 2 * s - s ^ 2) (2 * (1 - t)) t := by
    intro t _
    convert ((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_pow 2 t) using 1
    · ext s; simp
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 x)]
  simp

/-- Upper bound `(betaMeasure 1 2).real (Set.Iic t) ≤ 2 * t` for every `t ≥ 0`. -/
theorem betaMeasure_one_two_real_Iic_le {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure 1 2).real (Set.Iic t) ≤ 2 * t := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  let _ := isProbabilityMeasureBeta h1 h2
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [betaMeasure_one_two_real_Iic ht ht1]
    nlinarith [sq_nonneg t]
  · calc
      (betaMeasure 1 2).real (Set.Iic t) ≤ 1 := measureReal_le_one
      _ ≤ 2 * t := by linarith

/-- Exact tail probability `P(1 - B₁ ≤ x) = x²` of `betaMeasure 1 2` on `[0, 1]`. -/
theorem betaMeasure_one_two_real_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (betaMeasure 1 2).real {b : ℝ | 1 - b ≤ x} = x ^ 2 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  let _ := isProbabilityMeasureBeta h1 h2
  let _ := isProbabilityMeasureBeta h2 h1
  have hmap : ((betaMeasure 1 2).map (fun b : ℝ ↦ 1 - b)).real (Set.Iic x) =
      (betaMeasure 1 2).real {b : ℝ | 1 - b ≤ x} := by
    rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
    rfl
  rw [← hmap, TauCeti.Probability.betaMeasure_map_one_sub 1 2,
    ← integral_indicator_one measurableSet_Iic, integral_betaMeasure_alpha_one h2]
  have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) x ∪ Set.Ioc x 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hx0 hx1).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioc x 1) := Set.Ioc_disjoint_Ioc.2 (by simp)
  have hint_on : IntegrableOn
      (fun t : ℝ ↦ 2 * t ^ ((2 : ℝ) - 1) * (Set.Iic x).indicator (1 : ℝ → ℝ) t)
      (Set.Ioc (0 : ℝ) 1) := by
    refine Integrable.mono'
      (g := fun t : ℝ ↦ 2 * t)
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).integrableOn_Ioc
      ((by fun_prop : Measurable fun t : ℝ ↦ 2 * t ^ ((2 : ℝ) - 1)).mul
        (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have hnonneg : 0 ≤ t := ht.1.le
    have hpow : 2 * t ^ ((2 : ℝ) - 1) = 2 * t := by norm_num
    rw [hpow]
    by_cases htx : t ∈ Set.Iic x
    · simp [Set.indicator_of_mem htx, abs_of_nonneg hnonneg]
    · simp [Set.indicator_of_notMem htx, hnonneg]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    (hint_on.mono_set (Set.Ioc_subset_Ioc_right hx1))
    (hint_on.mono_set (Set.Ioc_subset_Ioc_left hx0))]
  have hleft : (∫ t in Set.Ioc (0 : ℝ) x,
      2 * t ^ ((2 : ℝ) - 1) * (Set.Iic x).indicator (1 : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..x, 2 * t := by
    rw [intervalIntegral.integral_of_le hx0]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_Iic.2 ht.2)]
    norm_num
  have hright : (∫ t in Set.Ioc x 1,
      2 * t ^ ((2 : ℝ) - 1) * (Set.Iic x).indicator (1 : ℝ → ℝ) t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [Set.indicator_of_notMem (Set.notMem_Iic.2 ht.1), mul_zero]
  rw [hleft, hright, add_zero]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    intro t _
    simpa using hasDerivAt_pow 2 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable 0 x)]
  simp

/-- Upper bound `(betaMeasure 1 2).real {b : ℝ | 1 - b ≤ t} ≤ t ^ 2` for every `t ≥ 0`. -/
theorem betaMeasure_one_two_real_one_sub_le_sq {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure 1 2).real {b : ℝ | 1 - b ≤ t} ≤ t ^ 2 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  let _ := isProbabilityMeasureBeta h1 h2
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [betaMeasure_one_two_real_one_sub_le ht ht1]
  · calc
      (betaMeasure 1 2).real {b : ℝ | 1 - b ≤ t} ≤ 1 := measureReal_le_one
      _ ≤ t ^ 2 := by nlinarith

end Papers.arxiv_2303_04752
