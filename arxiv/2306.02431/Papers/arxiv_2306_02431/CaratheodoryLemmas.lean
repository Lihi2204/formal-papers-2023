module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sercan Kazımoğlu, Erhan Deniz, Hari Mohan
   Srivastava, "Sharp coefficients bounds for Starlike functions associated with Gregory
   coefficients", arXiv:2306.02431, https://arxiv.org/abs/2306.02431. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02431/README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Preliminary Carathéodory and Disc-Maximum Lemmas

Formalizes the preliminary lemmas for normalized Carathéodory functions `IsNormalizedCaratheodory`
and quadratic polynomials on the closed unit disc `Metric.closedBall (0 : ℂ) 1` used in the proof of
sharp coefficient bounds for Gregory starlike functions, proven under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02431».libera_zlotkiewicz_repr`: third-order Libera–Złotkiewicz
  parameterization of `taylorCoeffZero p 2` and `taylorCoeffZero p 3` for `p ∈ 𝒫` with
  nonnegative real first coefficient.
- `Papers.«arxiv-2306.02431».caratheodory_coeff_norm_le_two`: Carathéodory coefficient bound
  `‖taylorCoeffZero p n‖ ≤ 2` for `1 ≤ n`.
- `Papers.«arxiv-2306.02431».caratheodory_coeff_add_sub_mul_le`,
  `Papers.«arxiv-2306.02431».caratheodory_coeff_add_sub_mul_real_le`: Pommerenke's generalized
  two-coefficient inequality `‖p_{n+k} - μ p_n p_k‖ ≤ 2 max {1, |2 μ - 1|}` for all
  `IsNormalizedCaratheodory p`.
- `Papers.«arxiv-2306.02431».caratheodory_third_sub_two_mul_add_le_two`: Libera–Złotkiewicz
  third-order inequality `‖p₃ - 2 Q p₁ p₂ + R p₁³‖ ≤ 2` for all `IsNormalizedCaratheodory p`.
- `Papers.«arxiv-2306.02431».ravichandranVermaCond`,
  `Papers.«arxiv-2306.02431».exists_ravichandranVermaCond`,
  `Papers.«arxiv-2306.02431».exists_not_ravichandranVermaCond`,
  `Papers.«arxiv-2306.02431».ravichandran_verma_ineq`: Ravichandran–Verma parameter condition
  (with joint satisfiability and negation witnesses) and the fourth-order Carathéodory inequality
  for all `IsNormalizedCaratheodory p`.
- `Papers.«arxiv-2306.02431».ohno_sugawa_disc_max_le`,
  `Papers.«arxiv-2306.02431».ohno_sugawa_disc_max_isGreatest`: bridges to the Choi–Kim–Sugawa /
  Ohno–Sugawa quadratic disc maximum `Complex.choiKimSugawaY`.
-/

public section

namespace Papers.arxiv_2306_02431

open Complex MeasureTheory Metric Set

section PrivateHelpers

private lemma circle_cont_coe : Continuous fun ζ : Circle ↦ (ζ : ℂ) := continuous_subtype_val

private lemma circle_cont_conj : Continuous fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) :=
  continuous_conj.comp circle_cont_coe

private lemma cont_conj_pow (n : ℕ) : Continuous fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) ^ n :=
  circle_cont_conj.pow n

private lemma cont_coe_pow (n : ℕ) : Continuous fun ζ : Circle ↦ (ζ : ℂ) ^ n :=
  circle_cont_coe.pow n

private lemma cont_const_mul_conj_pow (a : ℂ) (n : ℕ) :
    Continuous fun ζ : Circle ↦ a * starRingEnd ℂ (ζ : ℂ) ^ n :=
  continuous_const.mul (cont_conj_pow n)

private lemma cont_const_mul_coe_pow (a : ℂ) (n : ℕ) :
    Continuous fun ζ : Circle ↦ a * (ζ : ℂ) ^ n :=
  continuous_const.mul (cont_coe_pow n)

private lemma cont_quad_conj (α β γ : ℂ) :
    Continuous fun ζ : Circle ↦
      α + β * starRingEnd ℂ (ζ : ℂ) + γ * starRingEnd ℂ (ζ : ℂ) ^ 2 :=
  (continuous_const.add (continuous_const.mul circle_cont_conj)).add
    (cont_const_mul_conj_pow γ 2)

private lemma circle_integrable {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Circle} [IsProbabilityMeasure μ] {f : Circle → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma circle_coe_mul_conj (ζ : Circle) : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, Circle.norm_coe]; norm_num

private lemma norm_sq_ofReal_eq_conj_mul (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
  rw [conj_mul', ofReal_pow]

private lemma norm_sq_cast_eq_conj_mul (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z := by
  rw [← ofReal_pow, norm_sq_ofReal_eq_conj_mul]

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [mul_re]

private lemma integral_circle_conj_pow (μ : Measure Circle) (n : ℕ) :
    ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ^ n ∂μ = circleMoment μ n := by
  rw [circleMoment_def]

private lemma integral_circle_coe_pow (μ : Measure Circle) (n : ℕ) :
    ∫ ζ : Circle, (ζ : ℂ) ^ n ∂μ = starRingEnd ℂ (circleMoment μ n) := by
  rw [circleMoment_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [map_pow, conj_conj]

private lemma coeff_eq_two_mul_moment {p : ℂ → ℂ} {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero p n = 2 * circleMoment μ n := by
  have hev : p =ᶠ[nhds (0 : ℂ)] μ.herglotzTransform :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hrep
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq n,
    iteratedDeriv_herglotzTransform_zero_div_factorial μ hn]

private lemma integral_add4 (μ : Measure Circle) [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ f₄ : Circle → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) :
    ∫ ζ : Circle, f₁ ζ + f₂ ζ + f₃ ζ + f₄ ζ ∂μ =
      (∫ ζ : Circle, f₁ ζ ∂μ) + (∫ ζ : Circle, f₂ ζ ∂μ) +
        (∫ ζ : Circle, f₃ ζ ∂μ) + (∫ ζ : Circle, f₄ ζ ∂μ) := by
  have hi12 : Integrable (fun ζ ↦ f₁ ζ + f₂ ζ) μ := circle_integrable (h₁.add h₂)
  have hi123 : Integrable (fun ζ ↦ f₁ ζ + f₂ ζ + f₃ ζ) μ :=
    circle_integrable ((h₁.add h₂).add h₃)
  rw [integral_add hi123 (circle_integrable h₄), integral_add hi12 (circle_integrable h₃),
    integral_add (circle_integrable h₁) (circle_integrable h₂)]

private lemma integral_add5 (μ : Measure Circle) [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ f₄ f₅ : Circle → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅) :
    ∫ ζ : Circle, f₁ ζ + f₂ ζ + f₃ ζ + f₄ ζ + f₅ ζ ∂μ =
      (∫ ζ : Circle, f₁ ζ ∂μ) + (∫ ζ : Circle, f₂ ζ ∂μ) + (∫ ζ : Circle, f₃ ζ ∂μ) +
        (∫ ζ : Circle, f₄ ζ ∂μ) + (∫ ζ : Circle, f₅ ζ ∂μ) := by
  have hi : Integrable (fun ζ ↦ f₁ ζ + f₂ ζ + f₃ ζ + f₄ ζ) μ :=
    circle_integrable (((h₁.add h₂).add h₃).add h₄)
  rw [integral_add hi (circle_integrable h₅), integral_add4 μ h₁ h₂ h₃ h₄]

private lemma integral_mul_norm_sq_le (μ : Measure Circle) [IsProbabilityMeasure μ]
    {f g : Circle → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ‖∫ ζ : Circle, f ζ * g ζ ∂μ‖ ^ 2 ≤
      (∫ ζ : Circle, ‖f ζ‖ ^ 2 ∂μ) * (∫ ζ : Circle, ‖g ζ‖ ^ 2 ∂μ) := by
  let F : Circle → ℝ := fun ζ ↦ ‖f ζ‖
  let G : Circle → ℝ := fun ζ ↦ ‖g ζ‖
  have hF : Continuous F := hf.norm
  have hG : Continuous G := hg.norm
  have hFF : Integrable (fun ζ ↦ F ζ ^ 2) μ := circle_integrable (hF.pow 2)
  have hFG : Integrable (fun ζ ↦ F ζ * G ζ) μ := circle_integrable (hF.mul hG)
  have hGG : Integrable (fun ζ ↦ G ζ ^ 2) μ := circle_integrable (hG.pow 2)
  have hnorm_le : ‖∫ ζ : Circle, f ζ * g ζ ∂μ‖ ≤ ∫ ζ : Circle, F ζ * G ζ ∂μ :=
    (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ norm_mul (f ζ) (g ζ)))
  have hsq_le : ‖∫ ζ : Circle, f ζ * g ζ ∂μ‖ ^ 2 ≤ (∫ ζ : Circle, F ζ * G ζ ∂μ) ^ 2 := by
    have h0 : 0 ≤ ‖∫ ζ : Circle, f ζ * g ζ ∂μ‖ := norm_nonneg _
    nlinarith
  refine hsq_le.trans ?_
  set A : ℝ := ∫ ζ : Circle, F ζ ^ 2 ∂μ
  set B : ℝ := ∫ ζ : Circle, F ζ * G ζ ∂μ
  set C : ℝ := ∫ ζ : Circle, G ζ ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have h0 : 0 ≤ ∫ ζ : Circle, (t * F ζ - G ζ) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : ∫ ζ : Circle, (t * F ζ - G ζ) ^ 2 ∂μ =
        ∫ ζ : Circle, (t ^ 2 * F ζ ^ 2 - 2 * t * (F ζ * G ζ) + G ζ ^ 2) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by dsimp only; ring)
    have hFF_t : Integrable (fun ζ ↦ t ^ 2 * F ζ ^ 2) μ :=
      circle_integrable (continuous_const.mul (hF.pow 2))
    have hFG_t : Integrable (fun ζ ↦ 2 * t * (F ζ * G ζ)) μ :=
      circle_integrable (continuous_const.mul (hF.mul hG))
    have hsub : Integrable (fun ζ ↦ t ^ 2 * F ζ ^ 2 - 2 * t * (F ζ * G ζ)) μ :=
      circle_integrable ((continuous_const.mul (hF.pow 2)).sub (continuous_const.mul (hF.mul hG)))
    have h2 : ∫ ζ : Circle, (t ^ 2 * F ζ ^ 2 - 2 * t * (F ζ * G ζ) + G ζ ^ 2) ∂μ =
        t ^ 2 * A - 2 * t * B + C := by
      rw [integral_add hsub hGG, integral_sub hFF_t hFG_t, integral_const_mul, integral_const_mul]
    linarith
  by_cases hA : A = 0
  · have hB : B = 0 := by
      by_contra hB0
      have h := hquad ((C + 1) / (2 * B))
      rw [hA] at h
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    rw [hA, hB]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have h := mul_nonneg hA_pos.le (hquad (B / A))
    have hring : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp; ring
    linarith

private lemma integral_norm_sq_sub_conj_pow (μ : Measure Circle) [IsProbabilityMeasure μ]
    (n : ℕ) :
    ∫ ζ : Circle, ‖starRingEnd ℂ (ζ : ℂ) ^ n - circleMoment μ n‖ ^ 2 ∂μ =
      1 - ‖circleMoment μ n‖ ^ 2 := by
  set c : ℂ := circleMoment μ n
  apply Complex.ofReal_injective
  have hint_real :
      (∫ ζ : Circle, ((‖starRingEnd ℂ (ζ : ℂ) ^ n - c‖ ^ 2 : ℝ) : ℂ) ∂μ) =
        ((∫ ζ : Circle, ‖starRingEnd ℂ (ζ : ℂ) ^ n - c‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hint_real]
  have hpt : ∫ ζ : Circle, ((‖starRingEnd ℂ (ζ : ℂ) ^ n - c‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ∫ ζ : Circle, ((1 : ℂ) + (-c) * (ζ : ℂ) ^ n +
        (-(starRingEnd ℂ c)) * starRingEnd ℂ (ζ : ℂ) ^ n + starRingEnd ℂ c * c) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [norm_sq_ofReal_eq_conj_mul, map_sub, map_pow, conj_conj]
    have hmul : (ζ : ℂ) ^ n * starRingEnd ℂ (ζ : ℂ) ^ n = 1 := by
      rw [← mul_pow, circle_coe_mul_conj, one_pow]
    linear_combination hmul
  rw [hpt, integral_add4 μ continuous_const (cont_const_mul_coe_pow (-c) n)
      (cont_const_mul_conj_pow (-(starRingEnd ℂ c)) n) continuous_const,
    integral_const, integral_const_mul, integral_const_mul, integral_const,
    integral_circle_coe_pow, integral_circle_conj_pow]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, ofReal_sub, ofReal_one]
  rw [norm_sq_ofReal_eq_conj_mul]
  ring

private lemma integral_quad_conj_mul_quad_conj (μ : Measure Circle) [IsProbabilityMeasure μ]
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) :
    ∫ ζ : Circle,
        (α₁ + β₁ * starRingEnd ℂ (ζ : ℂ) + γ₁ * starRingEnd ℂ (ζ : ℂ) ^ 2) *
          (α₂ + β₂ * starRingEnd ℂ (ζ : ℂ) + γ₂ * starRingEnd ℂ (ζ : ℂ) ^ 2) ∂μ =
      α₁ * α₂ + (α₁ * β₂ + β₁ * α₂) * circleMoment μ 1 +
        (α₁ * γ₂ + β₁ * β₂ + γ₁ * α₂) * circleMoment μ 2 +
        (β₁ * γ₂ + γ₁ * β₂) * circleMoment μ 3 + (γ₁ * γ₂) * circleMoment μ 4 := by
  have hpt : ∫ ζ : Circle,
      (α₁ + β₁ * starRingEnd ℂ (ζ : ℂ) + γ₁ * starRingEnd ℂ (ζ : ℂ) ^ 2) *
        (α₂ + β₂ * starRingEnd ℂ (ζ : ℂ) + γ₂ * starRingEnd ℂ (ζ : ℂ) ^ 2) ∂μ =
      ∫ ζ : Circle, (α₁ * α₂ + (α₁ * β₂ + β₁ * α₂) * starRingEnd ℂ (ζ : ℂ) ^ 1 +
        (α₁ * γ₂ + β₁ * β₂ + γ₁ * α₂) * starRingEnd ℂ (ζ : ℂ) ^ 2 +
        (β₁ * γ₂ + γ₁ * β₂) * starRingEnd ℂ (ζ : ℂ) ^ 3 +
        (γ₁ * γ₂) * starRingEnd ℂ (ζ : ℂ) ^ 4) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by dsimp only; ring)
  rw [hpt, integral_add5 μ continuous_const (cont_const_mul_conj_pow _ 1)
      (cont_const_mul_conj_pow _ 2) (cont_const_mul_conj_pow _ 3) (cont_const_mul_conj_pow _ 4),
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_circle_conj_pow, integral_circle_conj_pow,
    integral_circle_conj_pow, integral_circle_conj_pow]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_norm_sq_quad_conj (μ : Measure Circle) [IsProbabilityMeasure μ]
    (α β γ : ℂ) :
    ∫ ζ : Circle,
        ‖α + β * starRingEnd ℂ (ζ : ℂ) + γ * starRingEnd ℂ (ζ : ℂ) ^ 2‖ ^ 2 ∂μ =
      ‖α‖ ^ 2 + ‖β‖ ^ 2 + ‖γ‖ ^ 2 +
        2 * ((starRingEnd ℂ α * β + starRingEnd ℂ β * γ) * circleMoment μ 1).re +
        2 * (starRingEnd ℂ α * γ * circleMoment μ 2).re := by
  apply Complex.ofReal_injective
  have hint_real :
      (∫ ζ : Circle,
        ((‖α + β * starRingEnd ℂ (ζ : ℂ) + γ * starRingEnd ℂ (ζ : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) ∂μ) =
        ((∫ ζ : Circle,
          ‖α + β * starRingEnd ℂ (ζ : ℂ) + γ * starRingEnd ℂ (ζ : ℂ) ^ 2‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hint_real]
  have hpt : ∫ ζ : Circle,
      ((‖α + β * starRingEnd ℂ (ζ : ℂ) + γ * starRingEnd ℂ (ζ : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ∫ ζ : Circle, ((starRingEnd ℂ α * α + starRingEnd ℂ β * β + starRingEnd ℂ γ * γ) +
        (starRingEnd ℂ α * β + starRingEnd ℂ β * γ) * starRingEnd ℂ (ζ : ℂ) ^ 1 +
        (starRingEnd ℂ β * α + starRingEnd ℂ γ * β) * (ζ : ℂ) ^ 1 +
        (starRingEnd ℂ α * γ) * starRingEnd ℂ (ζ : ℂ) ^ 2 +
        (starRingEnd ℂ γ * α) * (ζ : ℂ) ^ 2) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [norm_sq_ofReal_eq_conj_mul, map_add, map_add, map_mul, map_mul, map_pow, conj_conj]
    have hmul : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := circle_coe_mul_conj ζ
    linear_combination
      (starRingEnd ℂ β * β + starRingEnd ℂ γ * γ * (1 + (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) +
        starRingEnd ℂ γ * β * (ζ : ℂ) +
        starRingEnd ℂ β * γ * starRingEnd ℂ (ζ : ℂ)) * hmul
  rw [hpt, integral_add5 μ continuous_const (cont_const_mul_conj_pow _ 1)
      (cont_const_mul_coe_pow _ 1) (cont_const_mul_conj_pow _ 2) (cont_const_mul_coe_pow _ 2),
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_circle_conj_pow, integral_circle_coe_pow,
    integral_circle_conj_pow, integral_circle_coe_pow]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hconj1 : (starRingEnd ℂ α * β + starRingEnd ℂ β * γ) * circleMoment μ 1 +
      (starRingEnd ℂ β * α + starRingEnd ℂ γ * β) * starRingEnd ℂ (circleMoment μ 1) =
      2 * (((starRingEnd ℂ α * β + starRingEnd ℂ β * γ) * circleMoment μ 1).re : ℂ) := by
    have h := Complex.add_conj ((starRingEnd ℂ α * β + starRingEnd ℂ β * γ) * circleMoment μ 1)
    rw [map_mul, map_add, map_mul, map_mul, conj_conj, conj_conj] at h
    push_cast at h
    linear_combination h
  have hconj2 : (starRingEnd ℂ α * γ) * circleMoment μ 2 +
      (starRingEnd ℂ γ * α) * starRingEnd ℂ (circleMoment μ 2) =
      2 * ((starRingEnd ℂ α * γ * circleMoment μ 2).re : ℂ) := by
    have h := Complex.add_conj (starRingEnd ℂ α * γ * circleMoment μ 2)
    rw [map_mul, map_mul, conj_conj] at h
    push_cast at h
    linear_combination h
  push_cast
  rw [norm_sq_cast_eq_conj_mul α, norm_sq_cast_eq_conj_mul β, norm_sq_cast_eq_conj_mul γ]
  linear_combination hconj1 + hconj2

private lemma integral_norm_sq_quad_zero_left (μ : Measure Circle) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ζ : Circle,
        ‖0 + (-2 * (τ : ℂ) * circleMoment μ 1) * starRingEnd ℂ (ζ : ℂ) +
          1 * starRingEnd ℂ (ζ : ℂ) ^ 2‖ ^ 2 ∂μ =
      1 - 4 * τ * (1 - τ) * ‖circleMoment μ 1‖ ^ 2 := by
  set c₁ := circleMoment μ 1
  rw [integral_norm_sq_quad_conj]
  have hnorm : ‖-2 * (τ : ℂ) * c₁‖ = 2 * τ * ‖c₁‖ := by
    rw [norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hτ]
  have hre : (starRingEnd ℂ (-2 * (τ : ℂ) * c₁) * 1 * c₁).re = -2 * τ * ‖c₁‖ ^ 2 := by
    have hmul : starRingEnd ℂ (-2 * (τ : ℂ) * c₁) * 1 * c₁ =
        ((-2 * τ * ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_mul, map_neg, map_ofNat, conj_ofReal, mul_one]
      have hsq : starRingEnd ℂ c₁ * c₁ = ((‖c₁‖ : ℂ) ^ 2) := (norm_sq_cast_eq_conj_mul c₁).symm
      push_cast
      linear_combination -2 * (τ : ℂ) * hsq
    rw [hmul, ofReal_re]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero,
    zero_mul, zero_add, norm_one, one_pow, mul_zero, zero_re, add_zero]
  rw [hre, hnorm]
  ring

end PrivateHelpers

section LiberaZlotkiewicz

/-- Third-order Libera–Złotkiewicz representation for a normalized Carathéodory function `p`
whose first Taylor coefficient at `0` is a nonnegative real number `p₁`. -/
theorem libera_zlotkiewicz_repr {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {p₁ : ℝ}
    (hp₁_nonneg : 0 ≤ p₁) (hp₁ : taylorCoeffZero p 1 = (p₁ : ℂ)) :
    p₁ ≤ 2 ∧
      ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        2 * taylorCoeffZero p 2 = (p₁ : ℂ) ^ 2 + x * ((4 - p₁ ^ 2 : ℝ) : ℂ) ∧
        4 * taylorCoeffZero p 3 =
          (p₁ : ℂ) ^ 3 + 2 * ((4 - p₁ ^ 2 : ℝ) : ℂ) * (p₁ : ℂ) * x -
            (p₁ : ℂ) * ((4 - p₁ ^ 2 : ℝ) : ℂ) * x ^ 2 +
            2 * ((4 - p₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y := by
  obtain ⟨hp₁_le, x, hx, y, hy, hp2, hp3⟩ :=
    hp.exists_liberaZlotkiewicz_of_real_nonneg hp₁_nonneg hp₁
  refine ⟨hp₁_le, x, y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy, ?_, hp3⟩
  rw [hp2]
  ring

end LiberaZlotkiewicz

section CaratheodoryAndPommerenke

/-- Carathéodory's coefficient bound `‖taylorCoeffZero p n‖ ≤ 2` for every normalized
Carathéodory function `p` and every `1 ≤ n`. -/
theorem caratheodory_coeff_norm_le_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {n : ℕ} (hn : 1 ≤ n) : ‖taylorCoeffZero p n‖ ≤ 2 := by
  rw [taylorCoeffZero_def]
  exact hp.norm_iteratedDeriv_zero_div_factorial_le hn

/-- Pommerenke's two-coefficient inequality for arbitrary normalized Carathéodory functions `p`
and complex parameter `μ`. -/
theorem caratheodory_coeff_add_sub_mul_le {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (μ : ℂ) :
    ‖taylorCoeffZero p (n + k) - μ * taylorCoeffZero p n * taylorCoeffZero p k‖ ≤
      2 * max 1 ‖2 * μ - 1‖ := by
  obtain ⟨ν, hν, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hp
  set c := circleMoment ν
  have hpn : taylorCoeffZero p n = 2 * c n := coeff_eq_two_mul_moment hrep hn
  have hpk : taylorCoeffZero p k = 2 * c k := coeff_eq_two_mul_moment hrep hk
  have hpnk : taylorCoeffZero p (n + k) = 2 * c (n + k) :=
    coeff_eq_two_mul_moment hrep (Nat.le_add_right_of_le hn)
  have hrew : taylorCoeffZero p (n + k) - μ * taylorCoeffZero p n * taylorCoeffZero p k =
      2 * ((c (n + k) - c n * c k) - (2 * μ - 1) * (c n * c k)) := by
    rw [hpn, hpk, hpnk]; ring
  let f : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ) ^ n - c n
  let g : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ) ^ k - c k
  have hf_cont : Continuous f := (cont_conj_pow n).sub continuous_const
  have hg_cont : Continuous g := (cont_conj_pow k).sub continuous_const
  have hint_fg : ∫ ζ : Circle, f ζ * g ζ ∂ν = c (n + k) - c n * c k := by
    have hpt : ∫ ζ : Circle, f ζ * g ζ ∂ν = ∫ ζ : Circle,
        (1 * starRingEnd ℂ (ζ : ℂ) ^ (n + k) + (-c n) * starRingEnd ℂ (ζ : ℂ) ^ k +
          (-c k) * starRingEnd ℂ (ζ : ℂ) ^ n + c n * c k) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
        dsimp only [f, g]; rw [pow_add]; ring)
    rw [hpt, integral_add4 ν (cont_const_mul_conj_pow 1 (n + k)) (cont_const_mul_conj_pow (-c n) k)
        (cont_const_mul_conj_pow (-c k) n) continuous_const,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      integral_circle_conj_pow, integral_circle_conj_pow, integral_circle_conj_pow]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change 1 * c (n + k) + -c n * c k + -c k * c n + c n * c k = c (n + k) - c n * c k
    ring
  have hcs := integral_mul_norm_sq_le ν hf_cont hg_cont
  rw [hint_fg, integral_norm_sq_sub_conj_pow ν n, integral_norm_sq_sub_conj_pow ν k] at hcs
  have hcn : ‖c n‖ ≤ 1 := norm_circleMoment_le_one ν n
  have hck : ‖c k‖ ≤ 1 := norm_circleMoment_le_one ν k
  have hprod_le : ‖c n‖ * ‖c k‖ ≤ 1 :=
    (mul_le_mul hcn hck (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsq_bound : (1 - ‖c n‖ ^ 2) * (1 - ‖c k‖ ^ 2) ≤ (1 - ‖c n‖ * ‖c k‖) ^ 2 := by
    nlinarith [sq_nonneg (‖c n‖ - ‖c k‖)]
  have hdiff_le : ‖c (n + k) - c n * c k‖ ≤ 1 - ‖c n‖ * ‖c k‖ :=
    (abs_le_of_sq_le_sq' (hcs.trans hsq_bound) (sub_nonneg.mpr hprod_le)).2
  have hcomb : ‖(c (n + k) - c n * c k) - (2 * μ - 1) * (c n * c k)‖ ≤ max 1 ‖2 * μ - 1‖ := by
    have h1 : 0 ≤ 1 - ‖c n‖ * ‖c k‖ := sub_nonneg.mpr hprod_le
    have h2 : 0 ≤ ‖c n‖ * ‖c k‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖(c (n + k) - c n * c k) - (2 * μ - 1) * (c n * c k)‖
        ≤ ‖c (n + k) - c n * c k‖ + ‖(2 * μ - 1) * (c n * c k)‖ := norm_sub_le _ _
      _ = ‖c (n + k) - c n * c k‖ + ‖2 * μ - 1‖ * (‖c n‖ * ‖c k‖) := by rw [norm_mul, norm_mul]
      _ ≤ (1 - ‖c n‖ * ‖c k‖) * 1 + (‖c n‖ * ‖c k‖) * ‖2 * μ - 1‖ := by linarith
      _ ≤ (1 - ‖c n‖ * ‖c k‖) * max 1 ‖2 * μ - 1‖ +
            (‖c n‖ * ‖c k‖) * max 1 ‖2 * μ - 1‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left 1 _) h1)
            (mul_le_mul_of_nonneg_left (le_max_right 1 _) h2)
      _ = max 1 ‖2 * μ - 1‖ := by ring
  rw [hrew, norm_mul, Complex.norm_ofNat]
  linarith

/-- Piecewise real-parameter form of Pommerenke's two-coefficient inequality for arbitrary
normalized Carathéodory functions `p`. -/
theorem caratheodory_coeff_add_sub_mul_real_le {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (μ : ℝ) :
    ‖taylorCoeffZero p (n + k) - (μ : ℂ) * taylorCoeffZero p n * taylorCoeffZero p k‖ ≤
      2 * if 0 ≤ μ ∧ μ ≤ 1 then 1 else |2 * μ - 1| := by
  have h := caratheodory_coeff_add_sub_mul_le hp hn hk (μ : ℂ)
  have hnorm : ‖2 * (μ : ℂ) - 1‖ = |2 * μ - 1| := by
    have hcast : 2 * (μ : ℂ) - 1 = ((2 * μ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hmax : max 1 |2 * μ - 1| = if 0 ≤ μ ∧ μ ≤ 1 then 1 else |2 * μ - 1| := by
    split_ifs with hμ
    · exact max_eq_left (abs_le.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)
    · rw [not_and_or, not_le, not_le] at hμ
      rcases hμ with hlt | hgt
      · exact max_eq_right (le_trans (by linarith) (neg_le_abs (2 * μ - 1)))
      · exact max_eq_right (le_trans (by linarith) (le_abs_self (2 * μ - 1)))
  rwa [hnorm, hmax] at h

/-- Third-order Libera–Złotkiewicz coefficient inequality for arbitrary normalized Carathéodory
functions `p`. -/
theorem caratheodory_third_sub_two_mul_add_le_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {Q R : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hRQ_lo : Q * (2 * Q - 1) ≤ R) (hRQ_hi : R ≤ Q) :
    ‖taylorCoeffZero p 3 - 2 * (Q : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      (R : ℂ) * taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  obtain ⟨μ, hμ, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hp
  set c₁ := circleMoment μ 1
  set c₂ := circleMoment μ 2
  set c₃ := circleMoment μ 3
  have hp1 : taylorCoeffZero p 1 = 2 * c₁ := coeff_eq_two_mul_moment hrep le_rfl
  have hp2 : taylorCoeffZero p 2 = 2 * c₂ := coeff_eq_two_mul_moment hrep (by decide)
  have hp3 : taylorCoeffZero p 3 = 2 * c₃ := coeff_eq_two_mul_moment hrep (by decide)
  let P : Circle → ℂ := fun ζ ↦
    0 + (-2 * (Q : ℂ) * c₁) * starRingEnd ℂ (ζ : ℂ) + 1 * starRingEnd ℂ (ζ : ℂ) ^ 2
  let S : Circle → ℂ := fun ζ ↦
    (-2 * (Q : ℂ) * c₁) + 1 * starRingEnd ℂ (ζ : ℂ) + 0 * starRingEnd ℂ (ζ : ℂ) ^ 2
  have hP_cont : Continuous P := cont_quad_conj _ _ _
  have hS_cont : Continuous S := cont_quad_conj _ _ _
  have hint_PS : ∫ ζ : Circle, P ζ * S ζ ∂μ =
      c₃ - 4 * (Q : ℂ) * c₁ * c₂ + 4 * (Q : ℂ) ^ 2 * c₁ ^ 3 := by
    rw [integral_quad_conj_mul_quad_conj]; ring
  have hP_sq : ∫ ζ : Circle, ‖P ζ‖ ^ 2 ∂μ = 1 - 4 * Q * (1 - Q) * ‖c₁‖ ^ 2 :=
    integral_norm_sq_quad_zero_left μ hQ0
  have hS_sq : ∫ ζ : Circle, ‖S ζ‖ ^ 2 ∂μ = 1 - 4 * Q * (1 - Q) * ‖c₁‖ ^ 2 := by
    rw [integral_norm_sq_quad_conj]
    have hnorm : ‖-2 * (Q : ℂ) * c₁‖ = 2 * Q * ‖c₁‖ := by
      rw [norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hQ0]
    have hre : (starRingEnd ℂ (-2 * (Q : ℂ) * c₁) * 1 * c₁).re = -2 * Q * ‖c₁‖ ^ 2 := by
      have hmul : starRingEnd ℂ (-2 * (Q : ℂ) * c₁) * 1 * c₁ =
          ((-2 * Q * ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, map_mul, map_neg, map_ofNat, conj_ofReal, mul_one]
        have hsq : starRingEnd ℂ c₁ * c₁ = ((‖c₁‖ : ℂ) ^ 2) := (norm_sq_cast_eq_conj_mul c₁).symm
        push_cast; linear_combination -2 * (Q : ℂ) * hsq
      rw [hmul, ofReal_re]
    simp only [norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_zero, zero_mul, zero_re]
    rw [hre, hnorm]; ring
  have hcs := integral_mul_norm_sq_le μ hP_cont hS_cont
  rw [hint_PS, hP_sq, hS_sq] at hcs
  have hc1 : ‖c₁‖ ≤ 1 := norm_circleMoment_le_one μ 1
  have hc1_sq : ‖c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₁]
  have hk_le : 4 * Q * (1 - Q) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * Q)]
  have h4Q : 0 ≤ 4 * Q * (1 - Q) := by positivity
  have hnonneg : 0 ≤ 1 - 4 * Q * (1 - Q) * ‖c₁‖ ^ 2 := by nlinarith [sq_nonneg ‖c₁‖]
  have hPS_le : ‖∫ ζ : Circle, P ζ * S ζ ∂μ‖ ≤ 1 - 4 * Q * (1 - Q) * ‖c₁‖ ^ 2 := by
    rw [hint_PS]
    exact (abs_le_of_sq_le_sq' (by simpa [sq] using hcs) hnonneg).2
  have hRQ_abs : |R - Q ^ 2| ≤ Q * (1 - Q) := by rw [abs_le]; constructor <;> nlinarith
  have hrem_le : ‖4 * ((R - Q ^ 2 : ℝ) : ℂ) * c₁ ^ 3‖ ≤ 4 * Q * (1 - Q) * ‖c₁‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have h1 : 4 * |R - Q ^ 2| ≤ 4 * Q * (1 - Q) := by linarith
    have h2 : ‖c₁‖ ^ 3 ≤ ‖c₁‖ ^ 2 := by nlinarith [norm_nonneg c₁, sq_nonneg ‖c₁‖]
    calc 4 * |R - Q ^ 2| * ‖c₁‖ ^ 3
        ≤ (4 * Q * (1 - Q)) * ‖c₁‖ ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg c₁) 3)
      _ ≤ (4 * Q * (1 - Q)) * ‖c₁‖ ^ 2 := mul_le_mul_of_nonneg_left h2 h4Q
  have hrew : taylorCoeffZero p 3 - 2 * (Q : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
      (R : ℂ) * taylorCoeffZero p 1 ^ 3 =
      2 * ((∫ ζ : Circle, P ζ * S ζ ∂μ) + 4 * ((R - Q ^ 2 : ℝ) : ℂ) * c₁ ^ 3) := by
    rw [hp1, hp2, hp3, hint_PS]; push_cast; ring
  rw [hrew, norm_mul, Complex.norm_ofNat]
  have htri : ‖(∫ ζ : Circle, P ζ * S ζ ∂μ) + 4 * ((R - Q ^ 2 : ℝ) : ℂ) * c₁ ^ 3‖ ≤ 1 :=
    (norm_add_le _ _).trans (by linarith)
  linarith

end CaratheodoryAndPommerenke

section RavichandranVerma

/-- Parameter admissibility condition for the Ravichandran–Verma fourth-order Carathéodory
inequality. -/
def ravichandranVermaCond (τ ψ ρ ς : ℝ) : Prop :=
  0 < τ ∧ τ < 1 ∧ 0 < ς ∧ ς < 1 ∧
    8 * ς * (1 - ς) * ((τ * ψ - 2 * ρ) ^ 2 + (τ * (ς + τ) - ψ) ^ 2) +
        τ * (1 - τ) * (ψ - 2 * ς * τ) ^ 2 ≤
      4 * ς * τ ^ 2 * (1 - τ) ^ 2 * (1 - ς)

/-- Definitional equality for `ravichandranVermaCond`. -/
theorem ravichandranVermaCond_def (τ ψ ρ ς : ℝ) :
    ravichandranVermaCond τ ψ ρ ς =
      (0 < τ ∧ τ < 1 ∧ 0 < ς ∧ ς < 1 ∧
        8 * ς * (1 - ς) * ((τ * ψ - 2 * ρ) ^ 2 + (τ * (ς + τ) - ψ) ^ 2) +
            τ * (1 - τ) * (ψ - 2 * ς * τ) ^ 2 ≤
          4 * ς * τ ^ 2 * (1 - τ) ^ 2 * (1 - ς)) := by
  rw [ravichandranVermaCond]

/-- Equivalence characterization for `ravichandranVermaCond`. -/
@[simp, grind =]
theorem ravichandranVermaCond_iff (τ ψ ρ ς : ℝ) :
    ravichandranVermaCond τ ψ ρ ς ↔
      0 < τ ∧ τ < 1 ∧ 0 < ς ∧ ς < 1 ∧
        8 * ς * (1 - ς) * ((τ * ψ - 2 * ρ) ^ 2 + (τ * (ς + τ) - ψ) ^ 2) +
            τ * (1 - τ) * (ψ - 2 * ς * τ) ^ 2 ≤
          4 * ς * τ ^ 2 * (1 - τ) ^ 2 * (1 - ς) :=
  Iff.rfl

/-- Non-vacuity witness for `ravichandranVermaCond`. -/
theorem exists_ravichandranVermaCond : ∃ τ ψ ρ ς : ℝ, ravichandranVermaCond τ ψ ρ ς :=
  ⟨1 / 2, 1 / 2, 1 / 8, 1 / 2, by norm_num [ravichandranVermaCond_iff]⟩

/-- Negative witness showing `ravichandranVermaCond` is non-tautological. -/
theorem exists_not_ravichandranVermaCond : ∃ τ ψ ρ ς : ℝ, ¬ ravichandranVermaCond τ ψ ρ ς :=
  ⟨0, 0, 0, 0, by norm_num [ravichandranVermaCond_iff]⟩

/-- Ravichandran–Verma fourth-order coefficient inequality for arbitrary normalized Carathéodory
functions `p`. -/
theorem ravichandran_verma_ineq {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {τ ψ ρ ς : ℝ}
    (hcond : ravichandranVermaCond τ ψ ρ ς) :
    ‖(ρ : ℂ) * taylorCoeffZero p 1 ^ 4 + (ς : ℂ) * taylorCoeffZero p 2 ^ 2 +
      2 * (τ : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
      (3 / 2 : ℂ) * (ψ : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
      taylorCoeffZero p 4‖ ≤ 2 := by
  obtain ⟨hτ0, hτ1, hς0, hς1, hineq⟩ := (ravichandranVermaCond_iff τ ψ ρ ς).mp hcond
  obtain ⟨μ, hμ, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hp
  set c₁ := circleMoment μ 1
  set c₂ := circleMoment μ 2
  set c₃ := circleMoment μ 3
  set c₄ := circleMoment μ 4
  have hp1 : taylorCoeffZero p 1 = 2 * c₁ := coeff_eq_two_mul_moment hrep le_rfl
  have hp2 : taylorCoeffZero p 2 = 2 * c₂ := coeff_eq_two_mul_moment hrep (by decide)
  have hp3 : taylorCoeffZero p 3 = 2 * c₃ := coeff_eq_two_mul_moment hrep (by decide)
  have hp4 : taylorCoeffZero p 4 = 2 * c₄ := coeff_eq_two_mul_moment hrep (by decide)
  set u : ℝ := ψ - 2 * ς * τ
  set v : ℝ := ψ - τ * (ς + τ)
  set w : ℝ := τ * ψ - 2 * ρ
  let α : ℂ := -2 * (ς : ℂ) * c₂ + 2 * (ψ : ℂ) * c₁ ^ 2
  let β : ℂ := -2 * (τ : ℂ) * c₁
  let P : Circle → ℂ := fun ζ ↦ α + β * starRingEnd ℂ (ζ : ℂ) + 1 * starRingEnd ℂ (ζ : ℂ) ^ 2
  let Q : Circle → ℂ := fun ζ ↦ 0 + β * starRingEnd ℂ (ζ : ℂ) + 1 * starRingEnd ℂ (ζ : ℂ) ^ 2
  have hP_cont : Continuous P := cont_quad_conj _ _ _
  have hQ_cont : Continuous Q := cont_quad_conj _ _ _
  have hint_PQ : ∫ ζ : Circle, P ζ * Q ζ ∂μ =
      α * β * c₁ + (α + β ^ 2) * c₂ + 2 * β * c₃ + c₄ := by
    rw [integral_quad_conj_mul_quad_conj]; ring
  have hrew : (ρ : ℂ) * taylorCoeffZero p 1 ^ 4 + (ς : ℂ) * taylorCoeffZero p 2 ^ 2 +
      2 * (τ : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
      (3 / 2 : ℂ) * (ψ : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
      taylorCoeffZero p 4 =
      -2 * ((∫ ζ : Circle, P ζ * Q ζ ∂μ) +
        4 * c₁ ^ 2 * ((v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2)) := by
    rw [hp1, hp2, hp3, hp4, hint_PQ]
    dsimp only [α, β, v, w]; push_cast; ring
  set x : ℝ := ‖c₁‖ ^ 2
  set k : ℝ := 4 * τ * (1 - τ)
  set S : ℝ := ς * (1 - ς)
  set A : ℝ := (1 - 2 * ς) * ψ + 2 * τ * ς
  set a : ℝ := u ^ 2 / S
  have hS_pos : 0 < S := mul_pos hς0 (sub_pos.mpr hς1)
  have hk_pos : 0 < k := by positivity
  have hk_le : k ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * τ)]
  have hc1 : ‖c₁‖ ≤ 1 := norm_circleMoment_le_one μ 1
  have hc2 : ‖c₂‖ ≤ 1 := norm_circleMoment_le_one μ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx1 : x ≤ 1 := by nlinarith [norm_nonneg c₁]
  have hQ_sq : ∫ ζ : Circle, ‖Q ζ‖ ^ 2 ∂μ = 1 - k * x :=
    integral_norm_sq_quad_zero_left μ hτ0.le
  have hP_sq_bound : ∫ ζ : Circle, ‖P ζ‖ ^ 2 ∂μ ≤ 1 - k * x + a * x ^ 2 := by
    rw [integral_norm_sq_quad_conj]
    have hc1_sq : ((‖c₁‖ : ℂ) ^ 2) = starRingEnd ℂ c₁ * c₁ := norm_sq_cast_eq_conj_mul c₁
    have hc2_sq : ((‖c₂‖ : ℂ) ^ 2) = starRingEnd ℂ c₂ * c₂ := norm_sq_cast_eq_conj_mul c₂
    have hα_conj : starRingEnd ℂ α =
        -2 * (ς : ℂ) * starRingEnd ℂ c₂ + 2 * (ψ : ℂ) * starRingEnd ℂ c₁ ^ 2 := by
      simp only [α, map_add, map_mul, map_neg, map_ofNat, map_pow, conj_ofReal]
    have hβ_conj : starRingEnd ℂ β = -2 * (τ : ℂ) * starRingEnd ℂ c₁ := by
      simp only [β, map_mul, map_neg, map_ofNat, conj_ofReal]
    have h2re : 2 * ((c₂ * starRingEnd ℂ c₁ ^ 2).re : ℂ) =
        c₂ * starRingEnd ℂ c₁ ^ 2 + starRingEnd ℂ c₂ * c₁ ^ 2 := by
      have h := Complex.add_conj (c₂ * starRingEnd ℂ c₁ ^ 2)
      rw [map_mul, map_pow, conj_conj] at h
      simpa using h.symm
    have hre_conj : (starRingEnd ℂ c₂ * c₁ ^ 2).re = (c₂ * starRingEnd ℂ c₁ ^ 2).re := by
      rw [← Complex.conj_re (starRingEnd ℂ c₂ * c₁ ^ 2), map_mul, map_pow, conj_conj]
    have hα_norm : ‖α‖ ^ 2 =
        4 * ς ^ 2 * ‖c₂‖ ^ 2 - 8 * ς * ψ * (c₂ * starRingEnd ℂ c₁ ^ 2).re + 4 * ψ ^ 2 * x ^ 2 := by
      apply Complex.ofReal_injective
      rw [norm_sq_ofReal_eq_conj_mul, hα_conj]
      dsimp only [α, x]; push_cast; rw [hc1_sq, hc2_sq]
      linear_combination 4 * (ς : ℂ) * (ψ : ℂ) * h2re
    have hβ_norm : ‖β‖ ^ 2 = 4 * τ ^ 2 * x := by
      dsimp only [β, x]
      rw [norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ0]
      ring
    have hre1 : ((starRingEnd ℂ α * β + starRingEnd ℂ β * 1) * c₁).re =
        4 * τ * ς * (c₂ * starRingEnd ℂ c₁ ^ 2).re - 4 * τ * ψ * x ^ 2 - 2 * τ * x := by
      have hmul : (starRingEnd ℂ α * β + starRingEnd ℂ β * 1) * c₁ =
          ((4 * τ * ς : ℝ) : ℂ) * (starRingEnd ℂ c₂ * c₁ ^ 2) -
            ((4 * τ * ψ * x ^ 2 + 2 * τ * x : ℝ) : ℂ) := by
        rw [hα_conj, hβ_conj]; dsimp only [β, x]; push_cast; rw [hc1_sq]; ring
      rw [hmul, sub_re, re_ofReal_mul, ofReal_re, hre_conj]; ring
    have hre2 : (starRingEnd ℂ α * 1 * c₂).re =
        -2 * ς * ‖c₂‖ ^ 2 + 2 * ψ * (c₂ * starRingEnd ℂ c₁ ^ 2).re := by
      have hmul : starRingEnd ℂ α * 1 * c₂ =
          ((-2 * ς * ‖c₂‖ ^ 2 : ℝ) : ℂ) + ((2 * ψ : ℝ) : ℂ) * (c₂ * starRingEnd ℂ c₁ ^ 2) := by
        rw [hα_conj]; push_cast; rw [hc2_sq]; ring
      rw [hmul, add_re, ofReal_re, re_ofReal_mul]
    have hsq_compl : 0 ≤ ‖2 * (S : ℂ) * c₂ - (A : ℂ) * c₁ ^ 2‖ ^ 2 := sq_nonneg _
    have hsq_exp : ‖2 * (S : ℂ) * c₂ - (A : ℂ) * c₁ ^ 2‖ ^ 2 =
        4 * S ^ 2 * ‖c₂‖ ^ 2 - 4 * S * A * (c₂ * starRingEnd ℂ c₁ ^ 2).re + A ^ 2 * x ^ 2 := by
      apply Complex.ofReal_injective
      rw [norm_sq_ofReal_eq_conj_mul, map_sub, map_mul, map_mul, map_ofNat, conj_ofReal,
        map_mul, conj_ofReal, map_pow]
      dsimp only [x]; push_cast; rw [hc1_sq, hc2_sq]
      linear_combination 2 * (S : ℂ) * (A : ℂ) * h2re
    have hdiv_S : -4 * S * ‖c₂‖ ^ 2 + 4 * A * (c₂ * starRingEnd ℂ c₁ ^ 2).re ≤
        (A ^ 2 / S) * x ^ 2 := by
      have hmul : 0 ≤ 4 * S ^ 2 * ‖c₂‖ ^ 2 - 4 * S * A * (c₂ * starRingEnd ℂ c₁ ^ 2).re +
          A ^ 2 * x ^ 2 := by linarith
      rw [show (A ^ 2 / S) * x ^ 2 = (A ^ 2 * x ^ 2) / S from by ring, le_div_iff₀ hS_pos]
      linarith
    have halg_x : (A ^ 2 / S) * x ^ 2 + 4 * (ψ ^ 2 - 2 * τ * ψ) * x ^ 2 = a * x ^ 2 := by
      have halg : A ^ 2 / S + 4 * (ψ ^ 2 - 2 * τ * ψ) = a := by
        dsimp only [a, u, A, S]; field_simp; ring
      rw [← add_mul, halg]
    rw [hα_norm, hβ_norm, norm_one, one_pow, hre1, hre2]
    have hcollect : 4 * ς ^ 2 * ‖c₂‖ ^ 2 - 8 * ς * ψ * (c₂ * starRingEnd ℂ c₁ ^ 2).re +
        4 * ψ ^ 2 * x ^ 2 + 4 * τ ^ 2 * x + 1 +
        2 * (4 * τ * ς * (c₂ * starRingEnd ℂ c₁ ^ 2).re - 4 * τ * ψ * x ^ 2 - 2 * τ * x) +
        2 * (-2 * ς * ‖c₂‖ ^ 2 + 2 * ψ * (c₂ * starRingEnd ℂ c₁ ^ 2).re) =
        1 - k * x + (-4 * S * ‖c₂‖ ^ 2 + 4 * A * (c₂ * starRingEnd ℂ c₁ ^ 2).re) +
          4 * (ψ ^ 2 - 2 * τ * ψ) * x ^ 2 := by
      dsimp only [k, S, A]; ring
    linarith
  have hcs := integral_mul_norm_sq_le μ hP_cont hQ_cont
  rw [hQ_sq] at hcs
  have hkx_le : k * x ≤ 1 := (mul_le_mul hk_le hx1 hx0 zero_le_one).trans_eq (one_mul 1)
  have hQ_nonneg : 0 ≤ 1 - k * x := sub_nonneg.mpr hkx_le
  have hcs_bound : ‖∫ ζ : Circle, P ζ * Q ζ ∂μ‖ ^ 2 ≤ (1 - k * x + a * x ^ 2) * (1 - k * x) :=
    hcs.trans (mul_le_mul_of_nonneg_right hP_sq_bound hQ_nonneg)
  set r : ℝ := 4 * Real.sqrt (2 * (v ^ 2 + w ^ 2))
  have hr_sq : r ^ 2 = 32 * (v ^ 2 + w ^ 2) := by
    dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hcond_scaled : r ^ 2 + k * a ≤ k ^ 2 := by
    have hv_sq : (τ * (ς + τ) - ψ) ^ 2 = v ^ 2 := by dsimp only [v]; ring
    have hineq' : 8 * S * (w ^ 2 + v ^ 2) + τ * (1 - τ) * u ^ 2 ≤
        4 * S * τ ^ 2 * (1 - τ) ^ 2 := by
      rw [← hv_sq]; dsimp only [S]; linarith [hineq]
    have h4 := mul_le_mul_of_nonneg_left hineq' (by positivity : 0 ≤ 4 / S)
    have hL : (4 / S) * (8 * S * (w ^ 2 + v ^ 2) + τ * (1 - τ) * u ^ 2) = r ^ 2 + k * a := by
      rw [hr_sq]; dsimp only [k, a]; field_simp; ring
    have hR : (4 / S) * (4 * S * τ ^ 2 * (1 - τ) ^ 2) = k ^ 2 := by
      dsimp only [k]; field_simp
    linarith
  have ha0 : 0 ≤ a := div_nonneg (sq_nonneg u) hS_pos.le
  have hr_le_k : r ≤ k := (abs_le_of_sq_le_sq' (by linarith [mul_nonneg hk_pos.le ha0]) hk_pos.le).2
  have hr_x_le : r * x ≤ 1 := by
    calc r * x ≤ k * 1 := mul_le_mul hr_le_k hx1 hx0 hk_pos.le
      _ ≤ 1 := by linarith
  have htail : ‖4 * c₁ ^ 2 * ((v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2)‖ ≤ r * x := by
    have htri : ‖(v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2‖ ≤ |v| + |w| := by
      calc ‖(v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2‖
          ≤ ‖(v : ℂ) * c₂‖ + ‖(w : ℂ) * c₁ ^ 2‖ := norm_add_le _ _
        _ = |v| * ‖c₂‖ + |w| * ‖c₁‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |v| * 1 + |w| * 1 := by gcongr
        _ = |v| + |w| := by ring
    have hvw : 4 * (|v| + |w|) ≤ r := by
      have hsq : (|v| + |w|) ^ 2 ≤ 2 * (v ^ 2 + w ^ 2) := by
        nlinarith [sq_nonneg (|v| - |w|), sq_abs v, sq_abs w]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hsqrt
      dsimp only [r]; linarith
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    change 4 * x * ‖(v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2‖ ≤ r * x
    calc 4 * x * ‖(v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2‖
        ≤ 4 * x * (|v| + |w|) := by gcongr
      _ = x * (4 * (|v| + |w|)) := by ring
      _ ≤ x * r := by gcongr
      _ = r * x := by ring
  have hpoly : (1 - k * x + a * x ^ 2) * (1 - k * x) ≤ (1 - r * x) ^ 2 := by
    have ha_le : a ≤ (k ^ 2 - r ^ 2) / k := (le_div_iff₀ hk_pos).mpr (by linarith)
    have hstep1 : (1 - k * x + a * x ^ 2) * (1 - k * x) ≤
        (1 - k * x + ((k ^ 2 - r ^ 2) / k) * x ^ 2) * (1 - k * x) :=
      mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right ha_le (sq_nonneg x)]) hQ_nonneg
    have hdiff_eq : k * ((1 - r * x) ^ 2 -
          (1 - k * x + ((k ^ 2 - r ^ 2) / k) * x ^ 2) * (1 - k * x)) =
        x * (k - r) * (2 * k * (1 - x) * (1 - k * x) + (k - r) * x * (1 + k - k * x)) := by
      field_simp; ring
    have hdiff_nonneg : 0 ≤ k * ((1 - r * x) ^ 2 -
          (1 - k * x + ((k ^ 2 - r ^ 2) / k) * x ^ 2) * (1 - k * x)) := by
      rw [hdiff_eq]
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hkr : 0 ≤ k - r := sub_nonneg.mpr hr_le_k
      have h1kx : 0 ≤ 1 + k - k * x := by linarith
      exact mul_nonneg (mul_nonneg hx0 hkr)
        (add_nonneg (mul_nonneg (mul_nonneg (by positivity) h1x) hQ_nonneg)
          (mul_nonneg (mul_nonneg hkr hx0) h1kx))
    have h0 := nonneg_of_mul_nonneg_right hdiff_nonneg hk_pos
    linarith
  have hPQ_le : ‖∫ ζ : Circle, P ζ * Q ζ ∂μ‖ ≤ 1 - r * x :=
    (abs_le_of_sq_le_sq' (hcs_bound.trans hpoly) (sub_nonneg.mpr hr_x_le)).2
  rw [hrew, norm_mul, norm_neg, Complex.norm_ofNat]
  have htri_tot :
      ‖(∫ ζ : Circle, P ζ * Q ζ ∂μ) + 4 * c₁ ^ 2 * ((v : ℂ) * c₂ + (w : ℂ) * c₁ ^ 2)‖ ≤ 1 :=
    (norm_add_le _ _).trans (by linarith)
  linarith

end RavichandranVerma

section OhnoSugawa

/-- Upper bound for the Ohno–Sugawa (Choi–Kim–Sugawa) quadratic disc maximum over
`Metric.closedBall (0 : ℂ) 1`. -/
theorem ohno_sugawa_disc_max_le (a b c : ℝ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY a b c :=
  norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY a b c hz

/-- `Complex.choiKimSugawaY a b c` is the maximum (`IsGreatest`) of
`z ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2` over `Metric.closedBall (0 : ℂ) 1`. -/
theorem ohno_sugawa_disc_max_isGreatest (a b c : ℝ) :
    IsGreatest
      ((fun z : ℂ ↦ ‖(a : ℂ) + (b : ℂ) * z + (c : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall (0 : ℂ) 1)
      (choiKimSugawaY a b c) :=
  isGreatest_norm_quad_closedBall a b c

end OhnoSugawa

end Papers.arxiv_2306_02431
