module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.RandomDesignBase

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random-Design PAC-Bayesian Localization (Lemmas 4–5 and Theorem 3)

This module completes the random-design PAC-Bayesian localization proof for
*"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) on top of
`Papers.arxiv_2306_17151.RandomDesignBase` under standard Lean axioms:

1. **Exponential MGF and tail bound for $T_2$ (Lemma 4)**: `randomDesignEnvT2`,
   `measurable_and_bounded_randomDesignEnvT2`, `two_mul_randomDesignSupT2_le_env`,
   `mgf_T2_le_one` ($\beta \le n / (50 b^2)$), and `bounding_T2_prob` via variance-offset
   Rademacher symmetrization.
2. **Bernstein tail for $T_3$ (Lemma 5)**: `bounding_T3_prob` via self-bounding empirical variance
   concentration.
3. **Random-design PAC-Bayesian localization for $Q$-aggregation (Theorem 3)**:
   `excess_risk_le_of_sum_T12_and_T3`, `pac_bayes_q_aggregation_oracle`,
   `pac_bayes_q_aggregation`, and `pac_bayes_q_aggregation_measureReal` at $\beta = n / (576 b^2)$.

## Main declarations

- `Papers.arxiv_2306_17151.randomDesignEnvT2`,
  `Papers.arxiv_2306_17151.measurable_and_bounded_randomDesignEnvT2`,
  `Papers.arxiv_2306_17151.two_mul_randomDesignSupT2_le_env`,
  `Papers.arxiv_2306_17151.mgf_T2_le_one`,
  `Papers.arxiv_2306_17151.bounding_T2_prob`.
- `Papers.arxiv_2306_17151.bounding_T3_prob`,
  `Papers.arxiv_2306_17151.excess_risk_le_of_sum_T12_and_T3`.
- `Papers.arxiv_2306_17151.pac_bayes_q_aggregation_oracle`,
  `Papers.arxiv_2306_17151.pac_bayes_q_aggregation`,
  `Papers.arxiv_2306_17151.pac_bayes_q_aggregation_measureReal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 2.2 (`\label{sec:random-design}`, lines 680–722) — Theorem 3:
  `pac_bayes_q_aggregation_oracle`,
  `pac_bayes_q_aggregation`, `pac_bayes_q_aggregation_measureReal`.
- Appendix A.5 (`\label{sec:proof-random-design-localization}`, lines 2341–2379, 2566–2807) —
  Lemma 4 and Lemma 5:
  `mgf_T2_le_one`, `bounding_T2_prob`, `bounding_T3_prob`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Exponential MGF Bound and High-Probability Tail for $T_2$ (Lemma 4) -/

section Lemma4

private lemma sq_sub_le_four_mul_sq {a c b : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ b) :
    (a - c) ^ 2 ≤ 4 * b ^ 2 := by
  have hd : |a - c| ≤ 2 * b := by
    have := abs_sub_le a 0 c; simp only [sub_zero, zero_sub, abs_neg] at this; linarith
  calc (a - c) ^ 2 = |a - c| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = 4 * b ^ 2 := by ring

/-- Measurable, uniformly bounded log-partition envelope $W_2(s)$ dominating
$2\beta \sup_\rho T_2(\rho)$ everywhere. -/
noncomputable def randomDesignEnvT2 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (f : Θ → 𝒳 → ℝ) (s : Fin n → 𝒳 × ℝ) : ℝ :=
  Real.log (∫ θ,
    Real.exp ((7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) -
      (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1)
        (fun x ↦ f θ x - mixturePredictor f γ x))
    ∂(π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))))

/-- Defining formula for `randomDesignEnvT2`. -/
theorem randomDesignEnvT2_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (f : Θ → 𝒳 → ℝ) (s : Fin n → 𝒳 × ℝ) :
    randomDesignEnvT2 β P π γ f s =
      Real.log (∫ θ,
        Real.exp ((7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) -
          (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1)
            (fun x ↦ f θ x - mixturePredictor f γ x))
        ∂(π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)))) := by rfl

private lemma envT2_kernel_props {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    (n : ℕ) (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P]
    (γ : Measure Θ) [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (Function.uncurry fun (s : Fin n → 𝒳 × ℝ) (θ : Θ) ↦
      (7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) -
        (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1)
          (fun x ↦ f θ x - mixturePredictor f γ x)) ∧
    (∀ (s : Fin n → 𝒳 × ℝ) (θ : Θ),
      |(7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) -
        (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1)
          (fun x ↦ f θ x - mixturePredictor f γ x)| ≤ 4 * β * b ^ 2) := by
  have hg₀_meas := measurable_mixturePredictor_of_bdd (γ := γ) hf_meas hf_bdd
  have hg₀_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ) hb.le hf_bdd
  refine ⟨(((measurable_populationL2Sq_sub P hf_meas hf_bdd hg₀_meas hg₀_bdd).comp
      measurable_snd).const_mul (7 * β / 9)).sub
      ((measurable_uncurry_empiricalNormSq_sub n hf_meas hg₀_meas).const_mul (8 * β / 9)),
    fun s θ ↦ ?_⟩
  have hfθ : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have h1 := populationL2Sq_sub_le_four_mul_sq (P := P) hfθ hg₀_meas (hf_bdd θ) hg₀_bdd
  have h2 := empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (s i).1) (hf_bdd θ) hg₀_bdd
  rw [abs_le]; constructor <;>
    nlinarith [sq_nonneg b, populationL2Sq_nonneg P (fun x ↦ f θ x - mixturePredictor f γ x),
      empiricalNormSq_nonneg (fun i ↦ (s i).1) (fun x ↦ f θ x - mixturePredictor f γ x)]

/-- Measurability and uniform bound $|W_2(s)| \le 4 \beta b^2$ for `randomDesignEnvT2`. -/
theorem measurable_and_bounded_randomDesignEnvT2 {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] (n : ℕ) (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (randomDesignEnvT2 (n := n) β P π γ f) ∧
      ∀ s, |randomDesignEnvT2 (n := n) β P π γ f s| ≤ 4 * β * b ^ 2 := by
  obtain ⟨hν_prob, _, _, _⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  obtain ⟨hψ_meas, hψ_bdd⟩ := envT2_kernel_props n hn hβ hb P γ hf_meas hf_bdd
  exact measurable_and_abs_log_integral_exp
    (μ := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) hψ_meas hψ_bdd

/-- Pointwise domination $2\beta \sup_\rho T_2(\rho) \le W_2(s)$ everywhere. -/
theorem two_mul_randomDesignSupT2_le_env {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (s : Fin n → 𝒳 × ℝ) :
    2 * β * randomDesignSupT2 β P π γ (fun i ↦ (s i).1) f ≤
      randomDesignEnvT2 β P π γ f s := by
  let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
  obtain ⟨hν_prob, _, _, _⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} :=
    ⟨⟨ν, hν_prob, by simp⟩⟩
  let g₀ := mixturePredictor f γ
  have hg₀_meas : Measurable g₀ := measurable_mixturePredictor_of_bdd hf_meas hf_bdd
  have hg₀_bdd : ∀ x, |g₀ x| ≤ b := abs_mixturePredictor_le_of_bdd hb.le hf_bdd
  obtain ⟨hψ_meas, hψ_bdd⟩ := envT2_kernel_props n hn hβ hb P γ hf_meas hf_bdd
  have h_slice_int : Integrable (fun θ ↦ Real.exp
      ((7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - g₀ x) -
        (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x))) ν :=
    integrable_exp_of_abs_le
      (hψ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable (hψ_bdd s)
  rw [← le_div_iff₀' (by positivity), randomDesignSupT2_def]
  refine ciSup_le fun ρ ↦ ?_
  rw [le_div_iff₀' (by positivity)]
  have hρ_prob : IsProbabilityMeasure ρ.1 := ρ.2.1
  have hbv := populationVariance_add_populationL2Sq_of_bounded (P := P) (ρ := ρ.1) (γ := γ)
    hf_meas hf_bdd
  have hV_le :
      populationVariance P f ρ.1 ≤ ∫ θ, populationL2Sq P (fun x ↦ f θ x - g₀ x) ∂ρ.1 := by
    linarith [populationL2Sq_nonneg P (fun x ↦ mixturePredictor f ρ.1 x - g₀ x)]
  have hpop_int :=
    integrable_populationL2Sq_sub_of_bdd P (ρ := ρ.1) hf_meas hf_bdd hg₀_meas hg₀_bdd
  have hemp_int := integrable_empiricalNormSq_sub_of_bdd hn (ρ := ρ.1) (fun i ↦ (s i).1)
    (fun i ↦ hf_meas.comp (measurable_id.prodMk measurable_const)) hf_bdd hg₀_bdd
  have hpop_m : Integrable
      (fun θ ↦ (7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - g₀ x)) ρ.1 :=
    hpop_int.const_mul (7 * β / 9)
  have hemp_m : Integrable
      (fun θ ↦ (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x)) ρ.1 :=
    hemp_int.const_mul (8 * β / 9)
  have hsub_m : Integrable (fun θ ↦ (7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - g₀ x) -
      (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x)) ρ.1 :=
    hpop_m.sub hemp_m
  have h_dv := integral_sub_toReal_klDiv_le_log_integral_exp hsub_m h_slice_int ρ.2.2
  rw [integral_sub hpop_m hemp_m, integral_const_mul, integral_const_mul] at h_dv
  have h_div : (2 * β) * ((1 / (2 * β)) * (klDiv ρ.1 ν).toReal) = (klDiv ρ.1 ν).toReal := by
    field_simp [hβ.ne']
  rw [randomDesignTermT2_def, randomDesignEnvT2_def]
  change (2 * β) * ((1 / 3 : ℝ) * populationVariance P f ρ.1 +
      (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - g₀ x) ∂ρ.1 -
      (4 / 9 : ℝ) *
        ∫ θ, empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1 -
      (1 / (2 * β)) * (klDiv ρ.1 ν).toReal) ≤ _
  nlinarith

private lemma iid_quad_offset_mgf_le_one {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β) (hb : 0 < b)
    (hβ : β ≤ (n : ℝ) / (50 * b ^ 2)) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {q : 𝒳 × ℝ → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ z, 0 ≤ q z)
    (hq_le : ∀ z, q z ≤ 4 * b ^ 2) :
    ∫ s : Fin n → 𝒳 × ℝ, Real.exp ((7 * β / 9) * (∫ z, q z ∂P) -
      (8 * β / 9) * ((∑ i : Fin n, q (s i)) / (n : ℝ)))
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μn := Measure.pi fun _ : Fin n ↦ P
  let h : 𝒳 × ℝ → ℝ := fun z ↦ (5 * β / 6) * q z
  let φ : 𝒳 × ℝ → ℝ := fun z ↦ (β / 18) * q z
  have hh_bdd : ∃ B, ∀ z, |h z| ≤ B := ⟨(5 * β / 6) * (4 * b ^ 2), fun z ↦ by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hq_nn z)]
    exact mul_le_mul_of_nonneg_left (hq_le z) (by positivity)⟩
  have hφ_bdd : ∃ B, ∀ z, |φ z| ≤ B := ⟨(β / 18) * (4 * b ^ 2), fun z ↦ by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hq_nn z)]
    exact mul_le_mul_of_nonneg_left (hq_le z) (by positivity)⟩
  have h_s_meas : Measurable (fun s : Fin n → 𝒳 × ℝ ↦
      Real.exp ((7 * β / 9) * (∫ z, q z ∂P) - (8 * β / 9) * ((∑ i, q (s i)) / (n : ℝ)))) :=
    (measurable_const.sub (((Finset.measurable_sum Finset.univ fun i _ ↦
      hq_meas.comp (measurable_pi_apply i)).div measurable_const).const_mul _)).exp
  rw [← (hZ_indep.hasLaw_pi hZ_law).integral_comp h_s_meas.aestronglyMeasurable]
  dsimp only [Function.comp_apply]
  have h_exp_eq (ω : Ω) :
      (7 * β / 9) * (∫ z, q z ∂P) - (8 * β / 9) * ((∑ i : Fin n, q (Z i ω)) / (n : ℝ)) =
        ((∫ z, h z ∂P) - (∑ i : Fin n, h (Z i ω)) / (n : ℝ)) -
          (∑ i : Fin n, φ (Z i ω)) / (n : ℝ) - (∫ z, φ z ∂P) := by
    dsimp only [h, φ]
    rw [integral_const_mul, integral_const_mul, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [show (fun ω ↦ Real.exp ((7 * β / 9) * (∫ z, q z ∂P) -
      (8 * β / 9) * ((∑ i, q (Z i ω)) / (n : ℝ)))) =
    fun ω ↦ Real.exp (((∫ z, h z ∂P) - (∑ i, h (Z i ω)) / (n : ℝ)) -
      (∑ i, φ (Z i ω)) / (n : ℝ) - (∫ z, φ z ∂P)) from
    funext fun ω ↦ congrArg Real.exp (h_exp_eq ω)]
  refine (iid_symmetrization_mgf hn hZ_indep hZ_law (hq_meas.const_mul _)
    (hq_meas.const_mul _) hh_bdd hφ_bdd).trans ?_
  have h_rad_le (s : Fin n → 𝒳 × ℝ) :
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp ((2 * ∑ i : Fin n, rademacherSign (ε i) * h (s i)) / (n : ℝ) -
          (2 * ∑ i : Fin n, φ (s i)) / (n : ℝ)) ≤ 1 := by
    let c : Fin n → ℝ := fun i ↦ (2 * h (s i)) / (n : ℝ)
    have h_split (ε : Fin n → Bool) :
        Real.exp ((2 * ∑ i : Fin n, rademacherSign (ε i) * h (s i)) / (n : ℝ) -
          (2 * ∑ i : Fin n, φ (s i)) / (n : ℝ)) =
        Real.exp (-((2 * ∑ i : Fin n, φ (s i)) / (n : ℝ))) *
          Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i) := by
      have hc_sum : ∑ i : Fin n, rademacherSign (ε i) * c i =
          (2 * ∑ i : Fin n, rademacherSign (ε i) * h (s i)) / (n : ℝ) := by
        dsimp only [c]
        rw [Finset.sum_congr rfl (fun i _ ↦ (by ring :
          rademacherSign (ε i) * (2 * h (s i) / (n : ℝ)) =
            (2 * (rademacherSign (ε i) * h (s i))) / (n : ℝ))),
          ← Finset.sum_div, ← Finset.mul_sum]
      rw [← Real.exp_add, hc_sum]; congr 1; ring
    simp_rw [h_split, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (1 / 2 ^ n : ℝ), mul_assoc]
    calc Real.exp (-((2 * ∑ i : Fin n, φ (s i)) / (n : ℝ))) *
          ((1 / 2 ^ n : ℝ) *
            ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i))
        ≤ Real.exp (-((2 * ∑ i : Fin n, φ (s i)) / (n : ℝ))) *
            Real.exp ((1 / 2) * ∑ i : Fin n, (c i) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_exp_rademacherSign_le c) (Real.exp_pos _).le
      _ = Real.exp ((1 / 2) * ∑ i : Fin n, (c i) ^ 2 -
            (2 * ∑ i : Fin n, φ (s i)) / (n : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h_βn : β * (50 * b ^ 2) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hβ
          have h_sum_le : ∑ i : Fin n, ((1 / 2) * (c i) ^ 2 - (2 * φ (s i)) / (n : ℝ)) ≤ 0 := by
            refine Finset.sum_nonpos fun i _ ↦ ?_
            have hqi_nn := hq_nn (s i); have hqi_le := hq_le (s i)
            have h_sq_le : (q (s i)) ^ 2 ≤ 4 * b ^ 2 * q (s i) := by nlinarith
            have h_term : (1 / 2) * (c i) ^ 2 - (2 * φ (s i)) / (n : ℝ) =
                ((25 * β ^ 2 / 18) * (q (s i)) ^ 2 - (β * (n : ℝ) / 9) * q (s i)) /
                  (n : ℝ) ^ 2 := by dsimp only [c, h, φ]; field_simp [hn_pos.ne']; ring
            rw [h_term]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
            have h1 : (25 * β ^ 2 / 18) * (q (s i)) ^ 2 ≤
                (25 * β ^ 2 / 18) * (4 * b ^ 2 * q (s i)) :=
              mul_le_mul_of_nonneg_left h_sq_le (by positivity)
            have h2 : (25 * β ^ 2 / 18) * (4 * b ^ 2 * q (s i)) ≤
                (β * (n : ℝ) / 9) * q (s i) := by
              rw [show (25 * β ^ 2 / 18) * (4 * b ^ 2 * q (s i)) =
                  (β * (50 * b ^ 2)) * (β * q (s i) / 9) by ring,
                show (β * (n : ℝ) / 9) * q (s i) = (n : ℝ) * (β * q (s i) / 9) by ring]
              exact mul_le_mul_of_nonneg_right h_βn (by positivity)
            linarith
          have h_alg : (1 / 2) * ∑ i : Fin n, (c i) ^ 2 - (2 * ∑ i : Fin n, φ (s i)) / (n : ℝ) =
              ∑ i : Fin n, ((1 / 2) * (c i) ^ 2 - (2 * φ (s i)) / (n : ℝ)) := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
          rw [h_alg]; exact h_sum_le
  have h_rad_int : Integrable (fun s : Fin n → 𝒳 × ℝ ↦
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp ((2 * ∑ i : Fin n, rademacherSign (ε i) * h (s i)) / (n : ℝ) -
          (2 * ∑ i : Fin n, φ (s i)) / (n : ℝ))) μn := by
    refine (integrable_finsetSum Finset.univ fun ε _ ↦ ?_).const_mul _
    obtain ⟨Bh, hBh⟩ := hh_bdd; obtain ⟨Bφ, hBφ⟩ := hφ_bdd
    refine integrable_exp_of_abs_le
      ((((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((hq_meas.const_mul _).comp (measurable_pi_apply i))).const_mul 2).div
          measurable_const).sub
        (((Finset.measurable_sum Finset.univ fun i _ ↦
          (hq_meas.const_mul _).comp (measurable_pi_apply i)).const_mul 2).div
          measurable_const)).aemeasurable (C := 2 * |Bh| + 2 * |Bφ|) fun s ↦ ?_
    have h_s1 : |(2 * ∑ i : Fin n, rademacherSign (ε i) * h (s i)) / (n : ℝ)| ≤ 2 * |Bh| := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hn_pos,
        div_le_iff₀ hn_pos]
      have hs := abs_sum_fin_le_mul (fun i ↦ rademacherSign (ε i) * h (s i)) fun i ↦ by
        rw [abs_mul, abs_rademacherSign, one_mul]; exact (hBh (s i)).trans (le_abs_self Bh)
      nlinarith
    have h_s2 : |(2 * ∑ i : Fin n, φ (s i)) / (n : ℝ)| ≤ 2 * |Bφ| := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hn_pos,
        div_le_iff₀ hn_pos]
      have hs := abs_sum_fin_le_mul (fun i ↦ φ (s i)) fun i ↦ (hBφ (s i)).trans (le_abs_self Bφ)
      nlinarith
    exact (abs_sub _ _).trans (add_le_add h_s1 h_s2)
  exact (integral_mono h_rad_int (integrable_const 1) h_rad_le).trans_eq (by simp)

/-- **Exponential MGF bound for $T_2$** (Lemma 4): for $\beta \in (0, n / (50 b^2)]$, the
log-partition envelope `randomDesignEnvT2` dominating $2\beta \sup_\rho T_2(\rho)$ satisfies
$\mathbb{E}[\exp(W_2(Z))] \le 1$. -/
theorem mgf_T2_le_one {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (n : ℝ) / (50 * b ^ 2))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    ∫ ω, Real.exp (randomDesignEnvT2 β P π γ f (fun i ↦ Z i ω)) ∂μ ≤ 1 := by
  have hb := pos_of_le_div_mul_sq π P hβ0 hβ hf_bdd
  let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
  obtain ⟨hν_prob, _, _, _⟩ := tilted_popRisk_props hβ0 hP_Y π hf_meas hf_bdd
  let g₀ := mixturePredictor f γ
  have hg₀_meas : Measurable g₀ := measurable_mixturePredictor_of_bdd hf_meas hf_bdd
  have hg₀_bdd : ∀ x, |g₀ x| ≤ b := abs_mixturePredictor_le_of_bdd hb.le hf_bdd
  obtain ⟨hψ_meas, hψ_bdd⟩ := envT2_kernel_props n hn hβ0 hb P γ hf_meas hf_bdd
  let ψ₂ : (Fin n → 𝒳 × ℝ) → Θ → ℝ := fun s θ ↦
    (7 * β / 9) * populationL2Sq P (fun x ↦ f θ x - g₀ x) -
      (8 * β / 9) * empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x)
  set μn := Measure.pi fun _ : Fin n ↦ P
  have h_prod_int : Integrable (fun p : (Fin n → 𝒳 × ℝ) × Θ ↦ Real.exp (ψ₂ p.1 p.2))
      (μn.prod ν) := integrable_exp_of_abs_le hψ_meas.aemeasurable fun p ↦ hψ_bdd p.1 p.2
  have h_env_meas :=
    (measurable_and_bounded_randomDesignEnvT2 n hn hβ0 hb hP_Y π γ hf_meas hf_bdd).1
  change ∫ ω, ((fun s ↦ Real.exp (randomDesignEnvT2 β P π γ f s)) ∘ fun ω i ↦ Z i ω) ω ∂μ ≤ 1
  rw [(hZ_indep.hasLaw_pi hZ_law).integral_comp h_env_meas.exp.aestronglyMeasurable]
  have h_exp_env (s : Fin n → 𝒳 × ℝ) :
      Real.exp (randomDesignEnvT2 β P π γ f s) = ∫ θ, Real.exp (ψ₂ s θ) ∂ν := by
    rw [randomDesignEnvT2_def]
    exact Real.exp_log (integral_exp_pos (integrable_exp_of_abs_le
      (hψ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable (hψ_bdd s)))
  simp_rw [h_exp_env]
  rw [← integral_prod _ h_prod_int, integral_prod_symm _ h_prod_int]
  refine (integral_mono h_prod_int.integral_prod_right (integrable_const 1)
    fun θ ↦ ?_).trans_eq (by simp)
  have hfθ : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
  rw [show (fun s : Fin n → 𝒳 × ℝ ↦ Real.exp (ψ₂ s θ)) = fun s ↦
      Real.exp ((7 * β / 9) * (∫ z, (f θ z.1 - g₀ z.1) ^ 2 ∂P) -
        (8 * β / 9) * ((∑ i, (f θ (s i).1 - g₀ (s i).1) ^ 2) / (n : ℝ))) from
    funext fun s ↦ by dsimp only [ψ₂]; rw [populationL2Sq_def, empiricalNormSq_def]]
  exact iid_quad_offset_mgf_le_one hn hβ0 hb hβ hZ_indep hZ_law
    (((hfθ.comp measurable_fst).sub (hg₀_meas.comp measurable_fst)).pow_const 2)
    (fun _ ↦ sq_nonneg _)
    (fun z ↦ sq_sub_le_four_mul_sq (hf_bdd θ z.1) (hg₀_bdd z.1))

private lemma compl_bounding_T2_le {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (n : ℝ) / (50 * b ^ 2))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | randomDesignSupT2 β P π γ (fun i ↦ (Z i ω).1) f ≤
      Real.log (3 / δ) / (2 * β)}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
  have hb := pos_of_le_div_mul_sq π P hβ0 hβ hf_bdd
  obtain ⟨hW_meas, hW_bdd⟩ :=
    measurable_and_bounded_randomDesignEnvT2 n hn hβ0 hb hP_Y π γ hf_meas hf_bdd
  exact prob_sup_compl_le_of_env_mgf hβ0 hδ0 hZ_indep hZ_law hW_meas hW_bdd
    (mgf_T2_le_one hn hβ0 hβ hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd)
    (.of_forall fun _ ↦ Set.mem_univ _)
    fun s _ ↦ two_mul_randomDesignSupT2_le_env hn hβ0 hb hP_Y π γ hf_meas hf_bdd s

/-- **Lemma 4**: for any $\beta \in (0, n / (50 b^2)]$ and
$\delta \in (0, 1)$, with probability at least $1 - \delta / 3$,
$\sup_{\rho \in \mathcal{P}(\Theta)} T_2(\rho) \le \frac{\log(3 / \delta)}{2\beta}$. -/
theorem bounding_T2_prob {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (n : ℝ) / (50 * b ^ 2))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ / 3) ≤ μ {ω |
      randomDesignSupT2 β P π γ (fun i ↦ (Z i ω).1) f ≤
        Real.log (3 / δ) / (2 * β)} :=
  ofReal_one_sub_le_of_compl_le (by positivity) (by linarith)
    (compl_bounding_T2_le hn hβ0 hβ hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd hδ0)

end Lemma4

/-! ### 2. Bernstein Tail for $T_3$ (Lemma 5) and Random-Design Localization (Theorem 3) -/

section Lemma5AndTheorem3

private lemma compl_bounding_T3_le {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (γ : Measure Θ) [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ {ω | randomDesignTermT3 P γ (fun i ↦ (Z i ω).1) f ≤
      (17 / 6 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
  let g₀ := mixturePredictor f γ
  have hg₀_meas : Measurable g₀ := measurable_mixturePredictor_of_bdd hf_meas hf_bdd
  have hg₀_bdd : ∀ x, |g₀ x| ≤ b := abs_mixturePredictor_le_of_bdd hb.le hf_bdd
  let g : 𝒳 × ℝ → ℝ := fun z ↦ ∫ θ, (f θ z.1 - g₀ z.1) ^ 2 ∂γ
  have hsq_meas : Measurable
      (Function.uncurry fun (z : 𝒳 × ℝ) (θ : Θ) ↦ (f θ z.1 - g₀ z.1) ^ 2) :=
    ((hf_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).sub
      (hg₀_meas.comp (measurable_fst.comp measurable_fst))).pow_const 2
  have hint_slice (x : 𝒳) : Integrable (fun θ ↦ (f θ x - g₀ x) ^ 2) γ :=
    Integrable.of_bound
      (((hf_meas.comp (measurable_id.prodMk measurable_const)).sub
        measurable_const).pow_const 2).aestronglyMeasurable (4 * b ^ 2)
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four_mul_sq (hf_bdd θ x) (hg₀_bdd x))
  have hg_meas : Measurable g :=
    measurable_integral_sq_of_integrable
      ((hf_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).sub
        (hg₀_meas.comp (measurable_fst.comp measurable_fst)))
      fun z ↦ hint_slice z.1
  have h_int_g : ∫ z, g z ∂P = populationVariance P f γ := by
    have hint_prod : Integrable (Function.uncurry fun (z : 𝒳 × ℝ) (θ : Θ) ↦
        (f θ z.1 - g₀ z.1) ^ 2) (P.prod γ) :=
      Integrable.of_bound hsq_meas.aestronglyMeasurable (4 * b ^ 2) (.of_forall fun p ↦ by
        dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four_mul_sq (hf_bdd p.2 p.1.1) (hg₀_bdd p.1.1))
    rw [populationVariance_def]; simp_rw [populationL2Sq_def]
    exact (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  have h_sum_g (ω : Ω) :
      (∑ i : Fin n, g (Z i ω)) / (n : ℝ) = empiricalVariance (fun i ↦ (Z i ω).1) f γ := by
    rw [empiricalVariance_def]; simp_rw [empiricalNormSq_def, integral_div]
    congr 1; exact (integral_finsetSum Finset.univ fun i _ ↦ hint_slice (Z i ω).1).symm
  have hbern := bernstein_nonneg_upper_tail hn hZ_indep hZ_law hg_meas (B := 4 * b ^ 2)
    (by positivity) (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (.of_forall fun z ↦
      (integral_mono (hint_slice z.1) (integrable_const (4 * b ^ 2)) fun θ ↦
        sq_sub_le_four_mul_sq (hf_bdd θ z.1) (hg₀_bdd z.1)).trans_eq (by simp))
    (η := δ / 3) (by positivity) (by linarith)
  rw [h_int_g, show 1 / (δ / 3) = 3 / δ by ring] at hbern; simp_rw [h_sum_g] at hbern
  set V := populationVariance P f γ; set L := Real.log (3 / δ)
  have hV_nn : 0 ≤ V := populationVariance_nonneg P f γ
  have hL_nn : 0 ≤ L := (Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)).le
  let B_set : Set Ω := {ω | Real.sqrt ((2 * (4 * b ^ 2) * V * L) / (n : ℝ)) +
      (2 * (4 * b ^ 2) * L) / (3 * (n : ℝ)) ≤
      empiricalVariance (fun i ↦ (Z i ω).1) f γ - V}
  have hGc_sub : {ω | randomDesignTermT3 P γ (fun i ↦ (Z i ω).1) f ≤
      (17 / 6 : ℝ) * b ^ 2 * L / (n : ℝ)}ᶜ ⊆ B_set := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_le, randomDesignTermT3_def] at hω
    rw [Set.mem_ofPred]; by_contra! hlt
    have hsqrt_eq : Real.sqrt ((2 * (4 * b ^ 2) * V * L) / (n : ℝ)) =
        2 * Real.sqrt V * Real.sqrt (2 * b ^ 2 * L / (n : ℝ)) := by
      rw [show (2 * (4 * b ^ 2) * V * L) / (n : ℝ) =
          4 * (V * (2 * b ^ 2 * L / (n : ℝ))) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul hV_nn,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; ring
    have hsq : 0 ≤ (1 / 3 : ℝ) *
        (Real.sqrt V - (3 / 2) * Real.sqrt (2 * b ^ 2 * L / (n : ℝ))) ^ 2 := by positivity
    have hsq_exp : (1 / 3 : ℝ) *
        (Real.sqrt V - (3 / 2) * Real.sqrt (2 * b ^ 2 * L / (n : ℝ))) ^ 2 =
        (1 / 3 : ℝ) * V - Real.sqrt V * Real.sqrt (2 * b ^ 2 * L / (n : ℝ)) +
          (3 / 2 : ℝ) * b ^ 2 * L / (n : ℝ) := by
      rw [show (Real.sqrt V - (3 / 2) * Real.sqrt (2 * b ^ 2 * L / (n : ℝ))) ^ 2 =
          (Real.sqrt V) ^ 2 - 3 * Real.sqrt V * Real.sqrt (2 * b ^ 2 * L / (n : ℝ)) +
            (9 / 4 : ℝ) * (Real.sqrt (2 * b ^ 2 * L / (n : ℝ))) ^ 2 by ring,
        Real.sq_sqrt hV_nn, Real.sq_sqrt (by positivity)]; ring
    have h_quad : (1 / 2 : ℝ) * Real.sqrt ((2 * (4 * b ^ 2) * V * L) / (n : ℝ)) -
        (1 / 3 : ℝ) * V ≤ (3 / 2 : ℝ) * b ^ 2 * L / (n : ℝ) := by rw [hsqrt_eq]; linarith
    have h_lin : (1 / 2 : ℝ) * ((2 * (4 * b ^ 2) * L) / (3 * (n : ℝ))) =
        (4 / 3 : ℝ) * b ^ 2 * L / (n : ℝ) := by ring
    linarith [show (3 / 2 : ℝ) * b ^ 2 * L / (n : ℝ) + (4 / 3 : ℝ) * b ^ 2 * L / (n : ℝ) =
        (17 / 6 : ℝ) * b ^ 2 * L / (n : ℝ) by ring]
  exact (measure_mono hGc_sub).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ B_set) (by positivity)).mpr hbern)

/-- Deterministic excess-risk upper bound from upper bounds on $\sup T_1 + \sup T_2$ and
$T_3$. -/
theorem excess_risk_le_of_sum_T12_and_T3 {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {n : ℕ} {β b B₁₂ B₃ : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    (hkl : klDiv γ π ≠ ⊤) (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (h12 : randomDesignSupT1 β P π γ X Y f + randomDesignSupT2 β P π γ X f ≤ B₁₂)
    (h3 : randomDesignTermT3 P γ X f ≤ B₃) :
    let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
    populationRisk P (qAggEstimator β π X Y f) ≤
      populationRisk P (mixturePredictor f γ) + (3 / 4 : ℝ) * populationVariance P f γ +
        (3 / (2 * β)) * (klDiv γ ν).toReal + (3 / 2 : ℝ) * (B₁₂ + B₃) := by
  dsimp only
  let ρHat := qAggPosterior β π X Y f
  let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
  have hf_i (i : Fin n) : Measurable (fun θ ↦ f θ (X i)) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hρ_prob : IsProbabilityMeasure ρHat := isProbabilityMeasure_qAggPosterior hβ π Y hf_i
  obtain ⟨_, _, _, hkl_nu_fn⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  have hkl_ρ : klDiv ρHat ν ≠ ⊤ := hkl_nu_fn ρHat (klDiv_qAggPosterior_ne_top hβ π Y hf_i)
  have hT1 := le_ciSup (bddAbove_randomDesignTermT1 hβ hb hP_Y π γ X Y hf_meas hf_bdd)
    ⟨ρHat, hρ_prob, hkl_ρ⟩
  have hT2 := le_ciSup (bddAbove_randomDesignTermT2 hβ hb π γ X hf_meas hf_bdd)
    ⟨ρHat, hρ_prob, hkl_ρ⟩
  have hdecomp := excess_risk_decomposition_random_design hβ hP_Y hkl X Y hf_meas hf_bdd
  dsimp only at hdecomp
  rw [qAggEstimator_def] at hdecomp
  rw [← randomDesignTermT1_def, ← randomDesignTermT2_def, ← randomDesignTermT3_def] at hdecomp
  rw [← qAggEstimator_def] at hdecomp
  rw [randomDesignSupT1_def, randomDesignSupT2_def] at h12
  dsimp only [Subtype.coe_mk] at hT1 hT2
  linarith

/-- **Lemma 5**: for any fixed $\gamma \in \mathcal{P}(\Theta)$ and
$\delta \in (0, 1)$, with probability at least $1 - \delta / 3$,
$\frac{1}{2} V_n(\gamma) - \frac{5}{6} V(\gamma) \le \frac{17 b^2 \log(3 / \delta)}{6 n}$. -/
theorem bounding_T3_prob {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (γ : Measure Θ) [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ / 3) ≤ μ {ω |
      randomDesignTermT3 P γ (fun i ↦ (Z i ω).1) f ≤
        (17 / 6 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} :=
  ofReal_one_sub_le_of_compl_le (by positivity) (by linarith)
    (compl_bounding_T3_le hn hb hZ_indep hZ_law γ hf_meas hf_bdd hδ0 hδ1)

/-- **Theorem 3 (Oracle form)**: for
$\beta = n / (576 b^2)$, any comparison posterior $\gamma$ with
$D_{\mathrm{KL}}(\gamma \Vert \pi) \neq \top$, and any $\delta \in (0, 1)$, with probability at
least $1 - \delta$, $R(\hat{f}_Q) \le R(f_\gamma) + \frac{3}{4}V(\gamma) +
\frac{864 b^2}{n} D_{\mathrm{KL}}(\gamma \Vert \pi_{-n R / (1728 b^2)}) +
\frac{3473 b^2 \log(3 / \delta)}{4 n}$. -/
theorem pac_bayes_q_aggregation_oracle {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    (hkl : klDiv γ π ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      populationRisk P (qAggEstimator ((n : ℝ) / (576 * b ^ 2)) π
          (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) ≤
        populationRisk P (mixturePredictor f γ) +
          (3 / 4 : ℝ) * populationVariance P f γ +
          (864 * b ^ 2 / (n : ℝ)) *
            (klDiv γ (π.tilted (fun θ ↦ -((n : ℝ) / (1728 * b ^ 2)) *
              populationRisk P (f θ)))).toReal +
          (3473 / 4 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ0 : 0 < β := by positivity
  have hβ2 : β ≤ (n : ℝ) / (50 * b ^ 2) :=
    div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith [sq_nonneg b])
  have h_tilt_same : π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)) =
      π.tilted (fun θ ↦ -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ)) :=
    congrArg π.tilted (funext fun θ ↦ by dsimp only [β]; ring)
  let G1 : Set Ω := {ω | randomDesignSupT1 β P π γ (fun i ↦ (Z i ω).1)
    (fun i ↦ (Z i ω).2) f ≤ Real.log (3 / δ) / (2 * β)}
  let G2 : Set Ω := {ω | randomDesignSupT2 β P π γ (fun i ↦ (Z i ω).1) f ≤
    Real.log (3 / δ) / (2 * β)}
  let G3 : Set Ω := {ω | randomDesignTermT3 P γ (fun i ↦ (Z i ω).1) f ≤
    (17 / 6 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}
  let G : Set Ω := {ω |
    populationRisk P (qAggEstimator β π (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) ≤
      populationRisk P (mixturePredictor f γ) + (3 / 4 : ℝ) * populationVariance P f γ +
        (864 * b ^ 2 / (n : ℝ)) *
          (klDiv γ (π.tilted (fun θ ↦ -((n : ℝ) / (1728 * b ^ 2)) *
            populationRisk P (f θ)))).toReal +
        (3473 / 4 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)}
  have hGc_sub : Gᶜ ⊆ G1ᶜ ∪ (G2ᶜ ∪ G3ᶜ) := by
    intro ω hω; rw [Set.mem_compl_iff] at hω; dsimp only [G] at hω
    rw [Set.mem_ofPred, not_le] at hω
    by_cases h1 : ω ∈ G1
    · by_cases h2 : ω ∈ G2
      · by_cases h3 : ω ∈ G3
        · exfalso; dsimp only [G1, G2, G3] at h1 h2 h3; rw [Set.mem_ofPred] at h1 h2 h3
          have hbound := excess_risk_le_of_sum_T12_and_T3 hβ0 hb.le hP_Y hkl
            (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) hf_meas hf_bdd (add_le_add h1 h2) h3
          dsimp only at hbound; rw [h_tilt_same] at hbound
          have h_kl_eq : (3 / (2 * β)) * (klDiv γ (π.tilted (fun θ ↦
              -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ)))).toReal =
              (864 * b ^ 2 / (n : ℝ)) * (klDiv γ (π.tilted (fun θ ↦
                -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ)))).toReal := by
            dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
          have h_rem_eq : (3 / 2 : ℝ) * ((Real.log (3 / δ) / (2 * β) +
              Real.log (3 / δ) / (2 * β)) +
                (17 / 6 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)) =
              (3473 / 4 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ) := by
            dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
          linarith
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  have hGc_le : μ Gᶜ ≤ ENNReal.ofReal δ := by
    calc μ Gᶜ ≤ μ (G1ᶜ ∪ (G2ᶜ ∪ G3ᶜ)) := measure_mono hGc_sub
      _ ≤ μ G1ᶜ + (μ G2ᶜ + μ G3ᶜ) := (measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ENNReal.ofReal (δ / 3) + (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) :=
          add_le_add
            (compl_bounding_T1_le hn hβ0 le_rfl hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd hδ0)
            (add_le_add
              (compl_bounding_T2_le hn hβ0 hβ2 hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd hδ0)
              (compl_bounding_T3_le hn hb hZ_indep hZ_law γ hf_meas hf_bdd hδ0 hδ1))
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ofReal_one_sub_le_of_compl_le hδ0.le hδ1.le hGc_le

/-- **Theorem 3**: for $\beta = n / (576 b^2)$ and any
$\delta \in (0, 1)$, with probability at least $1 - \delta$,
$R(\hat{f}_Q) \le \int_\Theta R(f_\theta)\,d\pi_{-n R / (1728 b^2)}(\theta) +
\frac{3473 b^2 \log(3 / \delta)}{4 n}$. -/
theorem pac_bayes_q_aggregation {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π : Measure Θ) [IsProbabilityMeasure π]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      populationRisk P (qAggEstimator ((n : ℝ) / (576 * b ^ 2)) π
          (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) ≤
        (∫ θ, populationRisk P (f θ) ∂(π.tilted (fun θ ↦
          -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ)))) +
          (3473 / 4 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} := by
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ0 : 0 < β := by positivity
  obtain ⟨hγ_prob, hkl_nu_π, _, _⟩ := tilted_popRisk_props hβ0 hP_Y π hf_meas hf_bdd
  have h_tilt_same : π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)) =
      π.tilted (fun θ ↦ -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ)) :=
    congrArg π.tilted (funext fun θ ↦ by dsimp only [β]; ring)
  set γ := π.tilted (fun θ ↦ -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ))
  have : IsProbabilityMeasure γ := h_tilt_same ▸ hγ_prob
  have horacle := pac_bayes_q_aggregation_oracle hn hb hP_Y hZ_indep hZ_law
    (h_tilt_same ▸ hkl_nu_π) hf_meas hf_bdd hδ0 hδ1
  have hvar := populationVariance_eq_sub_of_bounded (P := P) (ρ := γ) hf_meas hf_bdd hP_Y
  have hV_nn : 0 ≤ populationVariance P f γ := populationVariance_nonneg P f γ
  refine horacle.trans (measure_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred] at hω ⊢
  rw [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hω
  linarith

/-- Real-valued probability (`μ.real`) form of `pac_bayes_q_aggregation`. -/
theorem pac_bayes_q_aggregation_measureReal {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π : Measure Θ) [IsProbabilityMeasure π]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      populationRisk P (qAggEstimator ((n : ℝ) / (576 * b ^ 2)) π
          (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) ≤
        (∫ θ, populationRisk P (f θ) ∂(π.tilted (fun θ ↦
          -((n : ℝ) / (1728 * b ^ 2)) * populationRisk P (f θ)))) +
          (3473 / 4 : ℝ) * b ^ 2 * Real.log (3 / δ) / (n : ℝ)} :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
    (pac_bayes_q_aggregation hn hb hP_Y hZ_indep hZ_law π hf_meas hf_bdd hδ0 hδ1)

end Lemma5AndTheorem3

end Papers.arxiv_2306_17151
