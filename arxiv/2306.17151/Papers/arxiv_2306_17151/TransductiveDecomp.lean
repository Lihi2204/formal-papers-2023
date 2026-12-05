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

public import Papers.arxiv_2306_17151.TransductiveBase

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic Transductive Excess-Risk Decompositions

This module formalizes the deterministic transductive PAC-Bayesian excess-risk decompositions and
Donsker–Varadhan decoupling inequalities for *"Local Risk Bounds for Statistical Aggregation"*
(`arXiv:2306.17151v1`) under standard Lean axioms:

1. `klDiv_transductiveLocalizedPrior_ne_top_iff`: finiteness equivalence between
   $D_{\mathrm{KL}}(\gamma, \nu_p)$ and $D_{\mathrm{KL}}(\gamma, \pi_p)$.
2. `transductive_pointwise_variance_decomp_le`: exact zero-slack variance-form decomposition
   comparing $R'_n(\hat{f}_Q)$ against $R'_n(f_\gamma) + \frac{3}{4} V'_n(\gamma) +
   \frac{3}{2\beta} D_{\mathrm{KL}}(\gamma, \nu_p)$ via `twoSamplePacBayesSup`,
   `transductiveNormSup`, and $\frac{1}{2} V_n(\gamma) - V'_n(\gamma)$.
3. `transductive_variance_decomp_le`, `transductive_variance_dv_excess_risk_le`, and
   `transductive_linear_dv_excess_risk_le`: integrated decomposition over $\gamma$ and simultaneous
   Donsker–Varadhan decoupling yielding bounds valid uniformly for all $\gamma$ with
   $D_{\mathrm{KL}}(\gamma, \nu_p) \neq \top$.

## Main declarations

- `Papers.arxiv_2306_17151.klDiv_transductiveLocalizedPrior_ne_top_iff`,
  `Papers.arxiv_2306_17151.transductive_pointwise_variance_decomp_le`,
  `Papers.arxiv_2306_17151.transductive_variance_decomp_le`,
  `Papers.arxiv_2306_17151.transductive_variance_dv_excess_risk_le`,
  `Papers.arxiv_2306_17151.transductive_linear_dv_excess_risk_le`,
  `Papers.arxiv_2306_17151.abs_transductiveTermA_le`,
  `Papers.arxiv_2306_17151.abs_transductiveTermB_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Appendix A.6 (lines 2808–2872): deterministic transductive localization decompositions
  (`transductive_core_ineq`, `transductive_pointwise_variance_decomp_le`,
  `transductive_variance_decomp_le`).

## Formalization Notes

None for the deterministic decompositions in this module; see
`Papers.arxiv_2306_17151.Transductive` and `Papers.arxiv_2306_17151.TransductiveErrata` for
the swap-invariance and Term 3 remainder discrepancies in Theorem 5 and Appendix A.6.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### Deterministic Transductive Excess-Risk Decompositions -/

section Decompositions

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

private lemma memLp_two_of_bdd {ρ : Measure Θ} [IsFiniteMeasure ρ] {f : Θ → 𝒳 → ℝ} {b : ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) (x : 𝒳) :
    MemLp (fun θ ↦ f θ x) 2 ρ :=
  MemLp.of_bound (hf_meas x).aestronglyMeasurable b
    (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ x)

private lemma integrable_empiricalRisk_of_bdd {n : ℕ} {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ} {b : ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Integrable (fun θ ↦ empiricalRisk X Y (f θ)) ρ :=
  integrable_empiricalRisk_of_memLp_two Y fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X i)

private lemma sq_sub_le_four_sq {b u v : ℝ} (hu : |u| ≤ b) (hv : |v| ≤ b) :
    (u - v) ^ 2 ≤ 4 * b ^ 2 := by
  have hd : |u - v| ≤ 2 * b := by
    have := abs_sub_le u 0 v
    simp only [sub_zero, zero_sub, abs_neg] at this; linarith
  have hsq : |u - v| ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq; linarith

/-- Relative entropy against `transductiveLocalizedPrior` is finite iff relative entropy against
$\pi(p)$ is finite (for bounded predictors $f$). -/
theorem klDiv_transductiveLocalizedPrior_ne_top_iff {n : ℕ} {β b : ℝ} (hβ : 0 ≤ β)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) [IsProbabilityMeasure (π p)]
    {γ : Measure Θ} [IsProbabilityMeasure γ] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    klDiv γ (transductiveLocalizedPrior β π f p) ≠ ⊤ ↔ klDiv γ (π p) ≠ ⊤ := by
  let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
  let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
  let pot : Θ → ℝ := fun θ ↦ (β / 6) * (empiricalRisk X₁ Y₁ (f θ) + empiricalRisk X₂ Y₂ (f θ))
  have hpot_meas : Measurable pot :=
    ((measurable_empiricalRisk Y₁ fun i ↦ hf_meas (X₁ i)).add
      (measurable_empiricalRisk Y₂ fun i ↦ hf_meas (X₂ i))).const_mul (β / 6)
  have hpot_nn : ∀ θ, 0 ≤ pot θ := fun _ ↦
    mul_nonneg (by positivity)
      (add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _))
  have hZ : Integrable (fun θ ↦ Real.exp (-(1 * pot θ))) (π p) := by
    simpa using integrable_exp_neg_mul_of_nonneg (π := π p)
      (by norm_num : (0 : ℝ) ≤ 1) hpot_meas.aemeasurable hpot_nn
  have hpot_γ : Integrable pot γ :=
    ((integrable_empiricalRisk_of_bdd (ρ := γ) X₁ Y₁ hf_meas hf_bdd).add
      (integrable_empiricalRisk_of_bdd (ρ := γ) X₂ Y₂ hf_meas hf_bdd)).const_mul (β / 6)
  have hgibbs : transductiveLocalizedPrior β π f p = gibbsMeasure (π p) 1 pot := by
    rw [transductiveLocalizedPrior_def, gibbsMeasure_def]; congr 1; ext θ
    dsimp only [pot]; ring
  rw [hgibbs]
  exact klDiv_gibbsMeasure_ne_top_iff hZ hpot_γ

private lemma transductive_core_ineq {n : ℕ} {β b : ℝ} (hβ : 0 < β)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) [IsProbabilityMeasure (π p)]
    {γ : Measure Θ} [IsProbabilityMeasure γ] (hkl_γ : klDiv γ (π p) ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    let ρHat := qAggPosterior β (π p) X₁ Y₁ f
    let M₁ := ∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat
    let M₂ := ∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat
    IsProbabilityMeasure ρHat ∧ IsProbabilityMeasure ν ∧ klDiv ρHat ν ≠ ⊤ ∧
      empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
          (empiricalRisk X₂ Y₂ (mixturePredictor f γ) + (3 / 4 : ℝ) * empiricalVariance X₂ f γ +
            (3 / (2 * β)) * (klDiv γ ν).toReal) ≤
        (5 / 4 : ℝ) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
            empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
          (empiricalRisk X₂ Y₂ (mixturePredictor f γ) -
            empiricalRisk X₁ Y₁ (mixturePredictor f γ))) -
          (1 / 2 : ℝ) * M₁ + (1 / 4 : ℝ) * M₂ +
          ((1 / 2 : ℝ) * empiricalVariance X₁ f γ - empiricalVariance X₂ f γ) -
          (3 / (2 * β)) * (klDiv ρHat ν).toReal := by
  dsimp only
  let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
  let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
  let ν := transductiveLocalizedPrior β π f p
  let ρHat := qAggPosterior β (π p) X₁ Y₁ f
  have hρ_prob : IsProbabilityMeasure ρHat :=
    isProbabilityMeasure_qAggPosterior hβ (π p) Y₁ fun i ↦ hf_meas (X₁ i)
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_transductiveLocalizedPrior hβ.le p hf_meas
  have hkl_ρ_π : klDiv ρHat (π p) ≠ ⊤ :=
    klDiv_qAggPosteriorAlpha_ne_top (by norm_num) (by norm_num) hβ (π p) Y₁
      fun i ↦ hf_meas (X₁ i)
  let pot : Θ → ℝ := fun θ ↦ (β / 6) * (empiricalRisk X₁ Y₁ (f θ) + empiricalRisk X₂ Y₂ (f θ))
  have hpot_meas : Measurable pot :=
    ((measurable_empiricalRisk Y₁ fun i ↦ hf_meas (X₁ i)).add
      (measurable_empiricalRisk Y₂ fun i ↦ hf_meas (X₂ i))).const_mul (β / 6)
  have hpot_nn : ∀ θ, 0 ≤ pot θ := fun _ ↦
    mul_nonneg (by positivity)
      (add_nonneg (empiricalRisk_nonneg _ _ _) (empiricalRisk_nonneg _ _ _))
  have hpot_ρ : Integrable pot ρHat :=
    ((integrable_empiricalRisk_of_bdd (ρ := ρHat) X₁ Y₁ hf_meas hf_bdd).add
      (integrable_empiricalRisk_of_bdd (ρ := ρHat) X₂ Y₂ hf_meas hf_bdd)).const_mul (β / 6)
  have hpot_γ : Integrable pot γ :=
    ((integrable_empiricalRisk_of_bdd (ρ := γ) X₁ Y₁ hf_meas hf_bdd).add
      (integrable_empiricalRisk_of_bdd (ρ := γ) X₂ Y₂ hf_meas hf_bdd)).const_mul (β / 6)
  have hν_eq : ν = (π p).tilted (fun θ ↦ -pot θ) := by
    dsimp only [ν]; rw [transductiveLocalizedPrior_def]; congr 1; ext θ; dsimp only [pot]; ring
  have hkl_ρ_ν : klDiv ρHat ν ≠ ⊤ :=
    hν_eq ▸ klDiv_tilted_neg_ne_top_of_nonneg hpot_meas.aemeasurable hpot_nn hpot_ρ hkl_ρ_π
  refine ⟨hρ_prob, hν_prob, hkl_ρ_ν, ?_⟩
  have hkl_loc := toReal_klDiv_tilted_neg_sub_of_nonneg (π := π p) (ρ := ρHat) (γ := γ)
    hpot_meas.aemeasurable hpot_nn hpot_ρ hpot_γ hkl_ρ_π hkl_γ
  rw [← hν_eq] at hkl_loc
  have h_int_pot (σ : Measure Θ) [IsProbabilityMeasure σ] :
      ∫ θ, pot θ ∂σ = (β / 6) * ((∫ θ, empiricalRisk X₁ Y₁ (f θ) ∂σ) +
        (∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂σ)) := by
    dsimp only [pot]
    rw [integral_const_mul,
      integral_add (integrable_empiricalRisk_of_bdd (ρ := σ) X₁ Y₁ hf_meas hf_bdd)
        (integrable_empiricalRisk_of_bdd (ρ := σ) X₂ Y₂ hf_meas hf_bdd)]
  rw [h_int_pot ρHat, h_int_pot γ] at hkl_loc
  have h_qagg := empiricalRisk_qAggPosterior_sub_le hβ (π := π p) (γ := γ) Y₁
    (fun i ↦ hf_meas (X₁ i)) (fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₁ i)) hkl_γ
  have h_var_ρ1 := empiricalVariance_eq_sub X₁ Y₁ f ρHat
    fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₁ i)
  have h_var_ρ2 := empiricalVariance_eq_sub X₂ Y₂ f ρHat
    fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₂ i)
  have h_var_γ1 := empiricalVariance_eq_sub X₁ Y₁ f γ
    fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₁ i)
  have h_var_γ2 := empiricalVariance_eq_sub X₂ Y₂ f γ
    fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₂ i)
  have h_bv1 := empiricalVariance_add_empiricalNormSq_mixturePredictor_eq X₁ f ρHat
    (fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₁ i)) γ
  have h_bv2 := empiricalVariance_add_empiricalNormSq_mixturePredictor_eq X₂ f ρHat
    (fun i ↦ memLp_two_of_bdd hf_meas hf_bdd (X₂ i)) γ
  have hD1_nn : 0 ≤ empiricalNormSq X₁
      (fun x ↦ mixturePredictor f ρHat x - mixturePredictor f γ x) :=
    empiricalNormSq_nonneg _ _
  have hD2_nn : 0 ≤ empiricalNormSq X₂
      (fun x ↦ mixturePredictor f ρHat x - mixturePredictor f γ x) :=
    empiricalNormSq_nonneg _ _
  rw [← qAggEstimator_def] at h_var_ρ1 h_var_ρ2 h_bv1 h_bv2 hD1_nn hD2_nn
  have h_kl_scale : (3 / (2 * β)) * ((klDiv ρHat ν).toReal - (klDiv γ ν).toReal) =
      (3 / (2 * β)) * ((klDiv ρHat (π p)).toReal - (klDiv γ (π p)).toReal) +
        (1 / 4) * (((∫ θ, empiricalRisk X₁ Y₁ (f θ) ∂ρHat) +
            ∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂ρHat) -
          ((∫ θ, empiricalRisk X₁ Y₁ (f θ) ∂γ) + ∫ θ, empiricalRisk X₂ Y₂ (f θ) ∂γ)) := by
    rw [hkl_loc]; field_simp [hβ.ne']; ring
  have h_qagg' : (3 / 2 : ℝ) * (empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f) -
        empiricalRisk X₁ Y₁ (mixturePredictor f γ)) +
      (3 / (2 * β)) * ((klDiv ρHat (π p)).toReal - (klDiv γ (π p)).toReal) ≤
      -(3 / 4 : ℝ) * (∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat) +
        (3 / 4 : ℝ) * empiricalVariance X₁ f γ := by
    have h32 := mul_le_mul_of_nonneg_left h_qagg (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h_eq1 : (3 / 2 : ℝ) * (empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f) -
        empiricalRisk X₁ Y₁ (mixturePredictor f γ) -
        (1 / β) * (klDiv γ (π p)).toReal + (1 / β) * (klDiv ρHat (π p)).toReal) =
        (3 / 2 : ℝ) * (empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f) -
          empiricalRisk X₁ Y₁ (mixturePredictor f γ)) +
        (3 / (2 * β)) * ((klDiv ρHat (π p)).toReal - (klDiv γ (π p)).toReal) := by
      field_simp [hβ.ne']; ring
    linarith
  linarith

/-- **Pointwise variance-form deterministic transductive decomposition** (Appendix A.6):
comparing $R'_n(\hat{f}_Q)$ directly against $R'_n(f_\gamma) + \frac{3}{4}V'_n(\gamma) +
\frac{3}{2\beta} D_{\mathrm{KL}}(\gamma, \nu_p)$ via the PAC-Bayes suprema centered at
$f_\gamma$ plus the Term 3 variance residual $\frac{1}{2} V_n(\gamma) - V'_n(\gamma)$. -/
theorem transductive_pointwise_variance_decomp_le {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 < β)
    (hb : 0 ≤ b) (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) [IsProbabilityMeasure (π p)]
    {γ : Measure Θ} [IsProbabilityMeasure γ] (hkl_γ : klDiv γ (π p) ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    let f_γ := mixturePredictor f γ
    empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
        (empiricalRisk X₂ Y₂ f_γ + (3 / 4 : ℝ) * empiricalVariance X₂ f γ +
          (3 / (2 * β)) * (klDiv γ ν).toReal) ≤
      (3 / (4 * β)) * twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f f_γ p +
        (3 / (4 * β)) * transductiveNormSup β ν f f_γ p +
        ((1 / 2 : ℝ) * empiricalVariance X₁ f γ - empiricalVariance X₂ f γ) := by
  dsimp only
  let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
  let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
  let ν := transductiveLocalizedPrior β π f p
  let ρHat := qAggPosterior β (π p) X₁ Y₁ f
  let f_γ := mixturePredictor f γ
  obtain ⟨hρ_prob, hν_prob, hkl_ρ_ν, hcore⟩ :=
    transductive_core_ineq hβ π p hkl_γ hf_meas hf_bdd
  have hf_γ_bdd : ∀ x, |f_γ x| ≤ b := abs_mixturePredictor_le_of_bdd (ρ := γ) hb hf_bdd
  have hI1 : Integrable (fun θ ↦ empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x)) ρHat :=
    integrable_empiricalNormSq_sub_of_bdd hn X₁ (fun i ↦ hf_meas (X₁ i)) hf_bdd hf_γ_bdd
  have hI2 : Integrable (fun θ ↦ empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x)) ρHat :=
    integrable_empiricalNormSq_sub_of_bdd hn X₂ (fun i ↦ hf_meas (X₂ i)) hf_bdd hf_γ_bdd
  have hA : ((5 / 3 : ℝ) * β) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
        empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
      (empiricalRisk X₂ Y₂ f_γ - empiricalRisk X₁ Y₁ f_γ)) -
      (β / 12 : ℝ) * ((∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat) +
        (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat)) - (klDiv ρHat ν).toReal ≤
      twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f f_γ p := by
    rw [← integral_add hI1 hI2, qAggEstimator_def]
    exact le_twoSamplePacBayesSup (by positivity) (by positivity) hb ν ρHat hkl_ρ_ν hf_bdd p
  have hB : (β / 2 : ℝ) * ((∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat) -
        (∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat)) -
      (β / 12 : ℝ) * ((∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat) +
        (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat)) - (klDiv ρHat ν).toReal ≤
      transductiveNormSup β ν f f_γ p :=
    le_transductiveNormSup hn hβ.le ν ρHat hkl_ρ_ν hf_meas hf_bdd hf_γ_bdd p
  have hA' := mul_le_mul_of_nonneg_left hA (show 0 ≤ (3 / (4 * β)) by positivity)
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (3 / (4 * β)) by positivity)
  have h_idA : (3 / (4 * β)) * (((5 / 3 : ℝ) * β) *
        ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
            empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
          (empiricalRisk X₂ Y₂ f_γ - empiricalRisk X₁ Y₁ f_γ)) -
        (β / 12 : ℝ) * ((∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat) +
          (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat)) - (klDiv ρHat ν).toReal) =
      (5 / 4 : ℝ) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
          empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
        (empiricalRisk X₂ Y₂ f_γ - empiricalRisk X₁ Y₁ f_γ)) -
      (1 / 16 : ℝ) * ((∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat) +
        (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat)) -
      (3 / (4 * β)) * (klDiv ρHat ν).toReal := by
    field_simp [hβ.ne']; ring
  have h_idB : (3 / (4 * β)) * ((β / 2 : ℝ) *
        ((∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat) -
          (∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat)) -
        (β / 12 : ℝ) * ((∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat) +
          (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat)) - (klDiv ρHat ν).toReal) =
      (3 / 8 : ℝ) * ((∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat) -
        (∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat)) -
      (1 / 16 : ℝ) * ((∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f_γ x) ∂ρHat) +
        (∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f_γ x) ∂ρHat)) -
      (3 / (4 * β)) * (klDiv ρHat ν).toReal := by
    field_simp [hβ.ne']; ring
  have hkl_half : (3 / (4 * β)) * (klDiv ρHat ν).toReal + (3 / (4 * β)) * (klDiv ρHat ν).toReal =
      (3 / (2 * β)) * (klDiv ρHat ν).toReal := by
    field_simp [hβ.ne']; ring
  dsimp only [X₁, X₂, Y₁, Y₂, ν, ρHat, f_γ] at *
  linarith

/-- **Integrated variance-form deterministic transductive decomposition** using `transductiveTermA`
and `transductiveTermB` integrated against any comparison posterior $\gamma$. -/
theorem transductive_variance_decomp_le [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {β b : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) [IsProbabilityMeasure (π p)]
    {γ : Measure Θ} [IsProbabilityMeasure γ] (hkl_γ : klDiv γ (π p) ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
        (empiricalRisk X₂ Y₂ (mixturePredictor f γ) + (3 / 4 : ℝ) * empiricalVariance X₂ f γ +
          (3 / (2 * β)) * (klDiv γ ν).toReal) ≤
      (3 / (4 * β)) * (∫ θ', transductiveTermA β ν f p θ' ∂γ) +
        (3 / (4 * β)) * (∫ θ', transductiveTermB β ν f p θ' ∂γ) := by
  dsimp only
  let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
  let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
  let ν := transductiveLocalizedPrior β π f p
  let ρHat := qAggPosterior β (π p) X₁ Y₁ f
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hρ_prob, hν_prob, hkl_ρ_ν, hcore⟩ :=
    transductive_core_ineq hβ π p hkl_γ hf_x hf_bdd
  have hA_int : Integrable (transductiveTermA β ν f p) γ :=
    integrable_transductiveTermA hn hβ.le hb ν γ hf_meas hf_bdd p
  have hB_int : Integrable (transductiveTermB β ν f p) γ :=
    integrable_transductiveTermB hn hβ.le ν γ hf_meas hf_bdd p
  let U₁ (θ' : Θ) : ℝ := ∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - f θ' x) ∂ρHat
  let U₂ (θ' : Θ) : ℝ := ∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - f θ' x) ∂ρHat
  have h_int_U (X : Fin n → 𝒳) :
      ∫ θ', (∫ θ, empiricalNormSq X (fun x ↦ f θ x - f θ' x) ∂ρHat) ∂γ =
        (∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat) +
          empiricalVariance X f γ := by
    have h_inner (θ : Θ) :
        ∫ θ', empiricalNormSq X (fun x ↦ f θ' x - f θ x) ∂γ =
          empiricalVariance X f γ + empiricalNormSq X (fun x ↦ mixturePredictor f γ x - f θ x) :=
      (empiricalVariance_add_empiricalNormSq_eq X f γ
        (fun i ↦ memLp_two_of_bdd hf_x hf_bdd (X i)) (f θ)).symm
    have h_comm (θ θ' : Θ) :
        empiricalNormSq X (fun x ↦ f θ x - f θ' x) =
          empiricalNormSq X (fun x ↦ f θ' x - f θ x) :=
      empiricalNormSq_sub_comm X (f θ) (f θ')
    have h_meas_prod : Measurable (fun q : Θ × Θ ↦
        empiricalNormSq X (fun x ↦ f q.2 x - f q.1 x)) := by
      simp_rw [empiricalNormSq_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (((hf_x (X i)).comp measurable_snd).sub
          ((hf_x (X i)).comp measurable_fst)).pow_const 2).div measurable_const
    have h_int_prod : Integrable (fun q : Θ × Θ ↦
        empiricalNormSq X (fun x ↦ f q.2 x - f q.1 x)) (γ.prod ρHat) :=
      Integrable.of_bound h_meas_prod.aestronglyMeasurable (4 * b ^ 2) (.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (empiricalNormSq_nonneg _ _), empiricalNormSq_def,
          div_le_iff₀ (Nat.cast_pos.mpr hn)]
        calc ∑ i : Fin n, (f q.2 (X i) - f q.1 (X i)) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd q.2 (X i)) (hf_bdd q.1 (X i))
          _ = 4 * b ^ 2 * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have h_fub : ∫ θ', (∫ θ, empiricalNormSq X (fun x ↦ f θ x - f θ' x) ∂ρHat) ∂γ =
        ∫ θ, (∫ θ', empiricalNormSq X (fun x ↦ f θ' x - f θ x) ∂γ) ∂ρHat := by
      rw [← integral_prod _ h_int_prod, integral_prod_symm _ h_int_prod]
      congr 1; ext θ; congr 1; ext θ'; exact h_comm θ θ'
    rw [h_fub]
    simp_rw [h_inner, empiricalNormSq_sub_comm X (mixturePredictor f γ)]
    rw [integral_add (integrable_const _) (integrable_empiricalNormSq_sub_of_bdd hn X
      (fun i ↦ hf_x (X i)) hf_bdd (abs_mixturePredictor_le_of_bdd (ρ := γ) hb hf_bdd))]
    simp [add_comm]
  have hU1_eq := h_int_U X₁
  have hU2_eq := h_int_U X₂
  have h_pt_A (θ' : Θ) :
      ((5 / 3 : ℝ) * β) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
          empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
        (empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ'))) -
        (β / 12 : ℝ) * (U₁ θ' + U₂ θ') - (klDiv ρHat ν).toReal ≤
        transductiveTermA β ν f p θ' := by
    have hadd : ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - f θ' x)) ∂ρHat = U₁ θ' + U₂ θ' :=
      integral_add
        (integrable_empiricalNormSq_sub_of_bdd hn X₁ (fun i ↦ hf_x (X₁ i)) hf_bdd (hf_bdd θ'))
        (integrable_empiricalNormSq_sub_of_bdd hn X₂ (fun i ↦ hf_x (X₂ i)) hf_bdd (hf_bdd θ'))
    rw [transductiveTermA_def, ← hadd, qAggEstimator_def]
    exact le_twoSamplePacBayesSup (by positivity) (by positivity) hb ν ρHat hkl_ρ_ν hf_bdd p
  have h_pt_B (θ' : Θ) :
      (β / 2 : ℝ) * (U₂ θ' - U₁ θ') - (β / 12 : ℝ) * (U₁ θ' + U₂ θ') - (klDiv ρHat ν).toReal ≤
        transductiveTermB β ν f p θ' := by
    rw [transductiveTermB_def]
    exact le_transductiveNormSup hn hβ.le ν ρHat hkl_ρ_ν hf_x hf_bdd (hf_bdd θ') p
  have hU_int (X : Fin n → 𝒳) :
      Integrable (fun θ' ↦ ∫ θ, empiricalNormSq X (fun x ↦ f θ x - f θ' x) ∂ρHat) γ := by
    have h_meas_prod : Measurable (fun q : Θ × Θ ↦
        empiricalNormSq X (fun x ↦ f q.2 x - f q.1 x)) := by
      simp_rw [empiricalNormSq_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (((hf_x (X i)).comp measurable_snd).sub
          ((hf_x (X i)).comp measurable_fst)).pow_const 2).div measurable_const
    have h_int_prod : Integrable (Function.uncurry fun θ' θ ↦
        empiricalNormSq X (fun x ↦ f θ x - f θ' x)) (γ.prod ρHat) :=
      Integrable.of_bound (μ := γ.prod ρHat) h_meas_prod.aestronglyMeasurable
        (4 * b ^ 2) (.of_forall fun q ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (empiricalNormSq_nonneg _ _), empiricalNormSq_def,
            div_le_iff₀ (Nat.cast_pos.mpr hn)]
          calc ∑ i : Fin n, (f q.2 (X i) - f q.1 (X i)) ^ 2 ≤ ∑ _i : Fin n, (4 * b ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_sq (hf_bdd q.2 (X i)) (hf_bdd q.1 (X i))
            _ = 4 * b ^ 2 * (n : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact h_int_prod.integral_prod_left
  have hU1_int : Integrable U₁ γ := hU_int X₁
  have hU2_int : Integrable U₂ γ := hU_int X₂
  have hR1_int : Integrable (fun θ' ↦ empiricalRisk X₁ Y₁ (f θ')) γ :=
    integrable_empiricalRisk_of_bdd X₁ Y₁ hf_x hf_bdd
  have hR2_int : Integrable (fun θ' ↦ empiricalRisk X₂ Y₂ (f θ')) γ :=
    integrable_empiricalRisk_of_bdd X₂ Y₂ hf_x hf_bdd
  have hU_add_int : Integrable (fun θ' ↦ U₁ θ' + U₂ θ') γ := hU1_int.add hU2_int
  have hU_sub_int : Integrable (fun θ' ↦ U₂ θ' - U₁ θ') γ := hU2_int.sub hU1_int
  have hR_sub_int : Integrable (fun θ' ↦
      empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ')) γ :=
    hR2_int.sub hR1_int
  have h_int_A :
      ((5 / 3 : ℝ) * β) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
          empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
        ((∫ θ', empiricalRisk X₂ Y₂ (f θ') ∂γ) - ∫ θ', empiricalRisk X₁ Y₁ (f θ') ∂γ)) -
        (β / 12 : ℝ) * ((∫ θ', U₁ θ' ∂γ) + ∫ θ', U₂ θ' ∂γ) - (klDiv ρHat ν).toReal ≤
        ∫ θ', transductiveTermA β ν f p θ' ∂γ := by
    have h1 : Integrable (fun θ' ↦ ((5 / 3 : ℝ) * β) *
        ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
            empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
          (empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ')))) γ :=
      ((integrable_const _).sub hR_sub_int).const_mul _
    have h2 : Integrable (fun θ' ↦ (β / 12 : ℝ) * (U₁ θ' + U₂ θ')) γ :=
      hU_add_int.const_mul _
    have h12 : Integrable (fun θ' ↦
        ((5 / 3 : ℝ) * β) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
            empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
          (empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ'))) -
          (β / 12 : ℝ) * (U₁ θ' + U₂ θ')) γ :=
      h1.sub h2
    have hL_int : Integrable (fun θ' ↦
        ((5 / 3 : ℝ) * β) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
            empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
          (empiricalRisk X₂ Y₂ (f θ') - empiricalRisk X₁ Y₁ (f θ'))) -
          (β / 12 : ℝ) * (U₁ θ' + U₂ θ') - (klDiv ρHat ν).toReal) γ :=
      h12.sub (integrable_const _)
    refine (integral_mono hL_int hA_int h_pt_A).trans_eq' ?_
    rw [integral_sub h12 (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_sub (integrable_const _) hR_sub_int,
      integral_sub hR2_int hR1_int, integral_add hU1_int hU2_int]
    simp
  have h_int_B :
      (β / 2 : ℝ) * ((∫ θ', U₂ θ' ∂γ) - ∫ θ', U₁ θ' ∂γ) -
        (β / 12 : ℝ) * ((∫ θ', U₁ θ' ∂γ) + ∫ θ', U₂ θ' ∂γ) - (klDiv ρHat ν).toReal ≤
        ∫ θ', transductiveTermB β ν f p θ' ∂γ := by
    have h1 : Integrable (fun θ' ↦ (β / 2 : ℝ) * (U₂ θ' - U₁ θ')) γ := hU_sub_int.const_mul _
    have h2 : Integrable (fun θ' ↦ (β / 12 : ℝ) * (U₁ θ' + U₂ θ')) γ := hU_add_int.const_mul _
    have h12 : Integrable (fun θ' ↦
        (β / 2 : ℝ) * (U₂ θ' - U₁ θ') - (β / 12 : ℝ) * (U₁ θ' + U₂ θ')) γ :=
      h1.sub h2
    have hL_int : Integrable (fun θ' ↦
        (β / 2 : ℝ) * (U₂ θ' - U₁ θ') - (β / 12 : ℝ) * (U₁ θ' + U₂ θ') - (klDiv ρHat ν).toReal) γ :=
      h12.sub (integrable_const _)
    refine (integral_mono hL_int hB_int h_pt_B).trans_eq' ?_
    rw [integral_sub h12 (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_sub hU2_int hU1_int,
      integral_add hU1_int hU2_int]
    simp
  have hA_scaled := mul_le_mul_of_nonneg_left h_int_A (show 0 ≤ (3 / (4 * β)) by positivity)
  have hB_scaled := mul_le_mul_of_nonneg_left h_int_B (show 0 ≤ (3 / (4 * β)) by positivity)
  have h_var_γ1 := empiricalVariance_eq_sub X₁ Y₁ f γ fun i ↦ memLp_two_of_bdd hf_x hf_bdd (X₁ i)
  have h_var_γ2 := empiricalVariance_eq_sub X₂ Y₂ f γ fun i ↦ memLp_two_of_bdd hf_x hf_bdd (X₂ i)
  have hM1_nn : 0 ≤ ∫ θ, empiricalNormSq X₁ (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat :=
    integral_nonneg fun _ ↦ empiricalNormSq_nonneg _ _
  have hM2_nn : 0 ≤ ∫ θ, empiricalNormSq X₂ (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat :=
    integral_nonneg fun _ ↦ empiricalNormSq_nonneg _ _
  have hV_γ1_nn : 0 ≤ empiricalVariance X₁ f γ := empiricalVariance_nonneg _ _ _
  have hV_γ2_nn : 0 ≤ empiricalVariance X₂ f γ := empiricalVariance_nonneg _ _ _
  change (∫ θ', U₁ θ' ∂γ) = _ at hU1_eq
  change (∫ θ', U₂ θ' ∂γ) = _ at hU2_eq
  have hA_simp : (3 / (4 * β)) * (((5 / 3 : ℝ) * β) *
        ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
            empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
          ((∫ θ', empiricalRisk X₂ Y₂ (f θ') ∂γ) - ∫ θ', empiricalRisk X₁ Y₁ (f θ') ∂γ)) -
        (β / 12 : ℝ) * ((∫ θ', U₁ θ' ∂γ) + ∫ θ', U₂ θ' ∂γ) - (klDiv ρHat ν).toReal) =
      (5 / 4 : ℝ) * ((empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) -
          empiricalRisk X₁ Y₁ (qAggEstimator β (π p) X₁ Y₁ f)) -
        ((∫ θ', empiricalRisk X₂ Y₂ (f θ') ∂γ) - ∫ θ', empiricalRisk X₁ Y₁ (f θ') ∂γ)) -
      (1 / 16 : ℝ) * ((∫ θ', U₁ θ' ∂γ) + ∫ θ', U₂ θ' ∂γ) -
      (3 / (4 * β)) * (klDiv ρHat ν).toReal := by
    field_simp [hβ.ne']; ring
  have hB_simp : (3 / (4 * β)) * ((β / 2 : ℝ) * ((∫ θ', U₂ θ' ∂γ) - ∫ θ', U₁ θ' ∂γ) -
        (β / 12 : ℝ) * ((∫ θ', U₁ θ' ∂γ) + ∫ θ', U₂ θ' ∂γ) - (klDiv ρHat ν).toReal) =
      (3 / 8 : ℝ) * ((∫ θ', U₂ θ' ∂γ) - ∫ θ', U₁ θ' ∂γ) -
        (1 / 16 : ℝ) * ((∫ θ', U₁ θ' ∂γ) + ∫ θ', U₂ θ' ∂γ) -
        (3 / (4 * β)) * (klDiv ρHat ν).toReal := by
    field_simp [hβ.ne']; ring
  have hkl_half : (3 / (4 * β)) * (klDiv ρHat ν).toReal + (3 / (4 * β)) * (klDiv ρHat ν).toReal =
      (3 / (2 * β)) * (klDiv ρHat ν).toReal := by
    field_simp [hβ.ne']; ring
  dsimp only [X₁, X₂, Y₁, Y₂, ν, ρHat] at *
  linarith

/-- Uniform envelope for `transductiveTermA` in terms of empirical label moments. -/
theorem abs_transductiveTermA_le {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) :
    |transductiveTermA β ν f p θ'| ≤
      ((5 / 3 : ℝ) * β) * (2 * ((∑ i : Fin n, (b + |(p.1 i).2|) ^ 2) / (n : ℝ)) +
        2 * ((∑ i : Fin n, (b + |(p.2 i).2|) ^ 2) / (n : ℝ))) + (β / 12) * (8 * b ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_le (X : Fin n → 𝒳) (Y : Fin n → ℝ) {g : 𝒳 → ℝ} (hg : ∀ x, |g x| ≤ b) :
      empiricalRisk X Y g ≤ (∑ i : Fin n, (b + |Y i|) ^ 2) / (n : ℝ) := by
    rw [empiricalRisk_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
    have h1 : |g (X i) - Y i| ≤ b + |Y i| := by
      have := abs_sub_le (g (X i)) 0 (Y i)
      simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hg (X i)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hM1 : 0 ≤ (∑ i : Fin n, (b + |(p.1 i).2|) ^ 2) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  have hM2 : 0 ≤ (∑ i : Fin n, (b + |(p.2 i).2|) ^ 2) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  rw [abs_le]; constructor
  · have hle := le_twoSamplePacBayesSup (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
      (by positivity) (by positivity) hb ν ν (by simp) hf_bdd (g₀ := f θ') p
    have hRν1 := hR_le (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
      (abs_mixturePredictor_le_of_bdd (ρ := ν) hb hf_bdd)
    have hRν2 := hR_le (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
      (abs_mixturePredictor_le_of_bdd (ρ := ν) hb hf_bdd)
    have hRθ1 := hR_le (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (hf_bdd θ')
    have hRθ2 := hR_le (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (hf_bdd θ')
    have hV_le : ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x)) ∂ν ≤ 8 * b ^ 2 := by
      refine (integral_mono
        ((integrable_empiricalNormSq_sub_of_bdd hn _ (fun i ↦ hf_meas _) hf_bdd (hf_bdd θ')).add
          (integrable_empiricalNormSq_sub_of_bdd hn _ (fun i ↦ hf_meas _) hf_bdd (hf_bdd θ')))
        (integrable_const (8 * b ^ 2)) fun θ ↦ ?_).trans_eq (by simp)
      simp only [Pi.add_apply]
      linarith [empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.1 i).1) (hf_bdd θ) (hf_bdd θ'),
        empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.2 i).1) (hf_bdd θ) (hf_bdd θ')]
    rw [klDiv_self, ENNReal.toReal_zero, sub_zero] at hle
    rw [transductiveTermA_def]
    nlinarith [empiricalRisk_nonneg (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
        (mixturePredictor f ν),
      empiricalRisk_nonneg (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (f θ')]
  · have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} :=
      ⟨⟨ν, inferInstance, by simp⟩⟩
    rw [transductiveTermA_def, twoSamplePacBayesSup_def]
    refine ciSup_le fun ρ ↦ ?_
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    have hRρ2 := hR_le (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
      (abs_mixturePredictor_le_of_bdd (ρ := ρ.1) hb hf_bdd)
    have hRθ1 := hR_le (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (hf_bdd θ')
    have hV_nn : 0 ≤ (β / 12) * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1)
        (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x)) ∂ρ.1 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦
        add_nonneg (empiricalNormSq_nonneg _ _) (empiricalNormSq_nonneg _ _))
    nlinarith [empiricalRisk_nonneg (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
        (mixturePredictor f ρ.1),
      empiricalRisk_nonneg (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (f θ'),
      ENNReal.toReal_nonneg (a := klDiv ρ.1 ν)]

/-- Uniform envelope $| \mathrm{transductiveTermB}\,\beta\,\nu\,f\,p\,\theta' | \le
\frac{8}{3} \beta b^2$. -/
theorem abs_transductiveTermB_le {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 ≤ β)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (θ' : Θ) :
    |transductiveTermB β ν f p θ'| ≤ (8 / 3 : ℝ) * β * b ^ 2 := by
  rw [transductiveTermB_def,
    transductiveNormSup_eq_log_integral_exp hn ν hf_meas hf_bdd (hf_bdd θ') p]
  let ψ : Θ → ℝ := fun θ ↦
    (β / 2 : ℝ) * (empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x) -
        empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x)) -
      (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x))
  have hψ_meas : Measurable ψ :=
    (((measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) (f θ')).sub
        (measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) (f θ'))).const_mul (β / 2)).sub
      (((measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) (f θ')).add
        (measurable_empiricalNormSq_sub (fun i ↦ hf_meas _) (f θ'))).const_mul (β / 12))
  have hψ_bdd : ∀ θ, |ψ θ| ≤ (8 / 3 : ℝ) * β * b ^ 2 := fun θ ↦ by
    have h1 := empiricalNormSq_nonneg (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - f θ' x)
    have h2 := empiricalNormSq_nonneg (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - f θ' x)
    have hb1 := empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.1 i).1) (hf_bdd θ) (hf_bdd θ')
    have hb2 := empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.2 i).1) (hf_bdd θ) (hf_bdd θ')
    dsimp only [ψ]; rw [abs_le]; constructor <;> nlinarith
  exact abs_log_integral_exp_le (integrable_exp_of_abs_le hψ_meas.aemeasurable hψ_bdd) hψ_bdd

/-- **Simultaneous variance-form deterministic Donsker–Varadhan bound**: decouples $\gamma$ from
`transductiveTermA` and `transductiveTermB` via Donsker–Varadhan, yielding a deterministic bound
holding uniformly for all $\gamma$ with $D_{\mathrm{KL}}(\gamma, \nu_p) \neq \top$. -/
theorem transductive_variance_dv_excess_risk_le [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n)
    {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b)
    (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) [IsProbabilityMeasure (π p)]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {γ : Measure Θ} [IsProbabilityMeasure γ]
    (hkl_γ : klDiv γ (transductiveLocalizedPrior β π f p) ≠ ⊤) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
      empiricalRisk X₂ Y₂ (mixturePredictor f γ) + (3 / 4 : ℝ) * empiricalVariance X₂ f γ +
        (3 / β) * (klDiv γ ν).toReal +
        (3 / (4 * β)) *
          (Real.log (∫ θ', Real.exp (transductiveTermA β ν f p θ') ∂ν) +
            Real.log (∫ θ', Real.exp (transductiveTermB β ν f p θ') ∂ν)) := by
  dsimp only
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hkl_π : klDiv γ (π p) ≠ ⊤ :=
    (klDiv_transductiveLocalizedPrior_ne_top_iff hβ.le π p hf_x hf_bdd).mp hkl_γ
  let ν := transductiveLocalizedPrior β π f p
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_transductiveLocalizedPrior hβ.le p hf_x
  have hA_meas : Measurable (transductiveTermA β ν f p) := by
    have h_eq : transductiveTermA β ν f p =
        fun θ' ↦ twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f (f θ') p :=
      funext (transductiveTermA_def β ν f p)
    rw [h_eq]
    exact measurable_twoSamplePacBayesSup_family hn (by positivity) (by positivity) hb
      (fun _ ↦ hν_prob) (fun G hG ↦ hG.lintegral_prod_right') hf_meas hf_bdd hf_bdd
      measurable_const (fun i ↦ hf_x (p.1 i).1) (fun i ↦ hf_x (p.2 i).1)
  have hB_meas : Measurable (transductiveTermB β ν f p) := by
    have h_eq : transductiveTermB β ν f p = fun θ' ↦ transductiveNormSup β ν f (f θ') p :=
      funext (transductiveTermB_def β ν f p)
    rw [h_eq]
    exact measurable_transductiveNormSup_family hn hβ.le (fun _ ↦ hν_prob)
      (fun G hG ↦ hG.lintegral_prod_right') hf_meas hf_bdd hf_bdd measurable_const
      (fun i ↦ hf_x (p.1 i).1) (fun i ↦ hf_x (p.2 i).1)
  have hA_ν : Integrable (fun θ' ↦ Real.exp (transductiveTermA β ν f p θ')) ν :=
    integrable_exp_of_abs_le hA_meas.aemeasurable
      (abs_transductiveTermA_le hn hβ.le hb ν hf_x hf_bdd p)
  have hB_ν : Integrable (fun θ' ↦ Real.exp (transductiveTermB β ν f p θ')) ν :=
    integrable_exp_of_abs_le hB_meas.aemeasurable
      (abs_transductiveTermB_le hn hβ.le ν hf_x hf_bdd p)
  have hdvA := integral_sub_toReal_klDiv_le_log_integral_exp
    (integrable_transductiveTermA hn hβ.le hb ν γ hf_meas hf_bdd p) hA_ν hkl_γ
  have hdvB := integral_sub_toReal_klDiv_le_log_integral_exp
    (integrable_transductiveTermB hn hβ.le ν γ hf_meas hf_bdd p) hB_ν hkl_γ
  have hdecomp := transductive_variance_decomp_le hn hβ hb π p hkl_π hf_meas hf_bdd
  dsimp only at hdecomp
  have hA' : (3 / (4 * β)) * (∫ θ', transductiveTermA β ν f p θ' ∂γ) ≤
      (3 / (4 * β)) * (Real.log (∫ θ', Real.exp (transductiveTermA β ν f p θ') ∂ν) +
        (klDiv γ ν).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB' : (3 / (4 * β)) * (∫ θ', transductiveTermB β ν f p θ' ∂γ) ≤
      (3 / (4 * β)) * (Real.log (∫ θ', Real.exp (transductiveTermB β ν f p θ') ∂ν) +
        (klDiv γ ν).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hkl_sum : (3 / (2 * β)) * (klDiv γ ν).toReal +
      (3 / (4 * β)) * (klDiv γ ν).toReal + (3 / (4 * β)) * (klDiv γ ν).toReal =
      (3 / β) * (klDiv γ ν).toReal := by
    field_simp [hβ.ne']; ring
  linarith

/-- **Simultaneous linear-in-$\gamma$ deterministic Donsker–Varadhan bound**: immediate consequence
of `transductive_variance_dv_excess_risk_le` via
$R'_n(f_\gamma) + \frac{3}{4}V'_n(\gamma) \le \langle \gamma, R'_n \rangle$. -/
theorem transductive_linear_dv_excess_risk_le [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {β b : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (π : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → Measure Θ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) [IsProbabilityMeasure (π p)]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {γ : Measure Θ} [IsProbabilityMeasure γ]
    (hkl_γ : klDiv γ (transductiveLocalizedPrior β π f p) ≠ ⊤) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let ν := transductiveLocalizedPrior β π f p
    empiricalRisk X₂ Y₂ (qAggEstimator β (π p) X₁ Y₁ f) ≤
      (∫ θ', empiricalRisk X₂ Y₂ (f θ') ∂γ) + (3 / β) * (klDiv γ ν).toReal +
        (3 / (4 * β)) *
          (Real.log (∫ θ', Real.exp (transductiveTermA β ν f p θ') ∂ν) +
            Real.log (∫ θ', Real.exp (transductiveTermB β ν f p θ') ∂ν)) := by
  dsimp only
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hdv := transductive_variance_dv_excess_risk_le hn hβ hb π p hf_meas hf_bdd hkl_γ
  dsimp only at hdv
  have hvar := empiricalVariance_eq_sub (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) f γ
    fun i ↦ memLp_two_of_bdd hf_x hf_bdd (p.2 i).1
  have hV_nn : 0 ≤ empiricalVariance (fun i ↦ (p.2 i).1) f γ :=
    empiricalVariance_nonneg _ _ _
  linarith

end Decompositions

end Papers.arxiv_2306_17151
