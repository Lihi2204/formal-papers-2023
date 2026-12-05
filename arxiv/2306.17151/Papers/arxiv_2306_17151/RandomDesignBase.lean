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

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2306_17151.PacBayesSup

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Random-Design Localization: Measurability, Excess-Risk Decomposition, and Term $T_1$

This module formalizes the random-design measurability/tail helpers, the deterministic three-term
excess-risk decomposition, and the exponential MGF / high-probability tail bound for $T_1$
(Lemma 3) for *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_17151.randomDesignTermT1`,
  `Papers.arxiv_2306_17151.randomDesignTermT2`,
  `Papers.arxiv_2306_17151.randomDesignTermT3`,
  `Papers.arxiv_2306_17151.randomDesignSupT1`,
  `Papers.arxiv_2306_17151.randomDesignSupT2`,
  `Papers.arxiv_2306_17151.excess_risk_decomposition_random_design`.
- `Papers.arxiv_2306_17151.randomDesignEnvT1`,
  `Papers.arxiv_2306_17151.mgf_T1_le_one`,
  `Papers.arxiv_2306_17151.bounding_T1_prob`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Appendix A.5 (`\label{sec:proof-random-design-localization}`, lines 2182–2565) —
  `\label{eq:excess-risk-decomposition}`, and Lemma 3.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Measurability, Boundedness, and Concentration Helpers -/

section Helpers

/-- Difference-of-squares envelope $(a - c)^2 \le 4 b^2$ for $|a|, |c| \le b$. -/
private lemma sq_sub_le_four_mul_sq {a c b : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ b) :
    (a - c) ^ 2 ≤ 4 * b ^ 2 := by
  have hd : |a - c| ≤ 2 * b := by
    have := abs_sub_le a 0 c; simp only [sub_zero, zero_sub, abs_neg] at this; linarith
  calc (a - c) ^ 2 = |a - c| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = 4 * b ^ 2 := by ring

/-- Sum-of-terms envelope $|\sum_{i=1}^n g_i| \le n B$ when $|g_i| \le B$. -/
theorem abs_sum_fin_le_mul {n : ℕ} (g : Fin n → ℝ) {B : ℝ}
    (hg : ∀ i, |g i| ≤ B) : |∑ i : Fin n, g i| ≤ (n : ℝ) * B := by
  calc |∑ i : Fin n, g i| ≤ ∑ i : Fin n, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ hg i
    _ = (n : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform bound $|f_\rho(x)| \le b$ for a probability mixture of predictors bounded by $b$. -/
theorem abs_mixturePredictor_le_of_bdd {Θ 𝒳 : Type*} [MeasurableSpace Θ] {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] {f : Θ → 𝒳 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) (x : 𝒳) : |mixturePredictor f ρ x| ≤ b := by
  rw [mixturePredictor_apply]
  by_cases hint : Integrable (fun θ ↦ f θ x) ρ
  · exact (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun θ ↦ f θ x) :
        |∫ θ, f θ x ∂ρ| ≤ ∫ θ, |f θ x| ∂ρ).trans
      ((integral_mono hint.norm (integrable_const b) fun θ ↦ hf_bdd θ x).trans_eq (by simp))
  · rw [integral_undef hint, abs_zero]; exact hb

/-- Measurability of the probability mixture predictor $f_\gamma$ for jointly measurable,
uniformly bounded $f$. -/
theorem measurable_mixturePredictor_of_bdd {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {γ : Measure Θ} [IsProbabilityMeasure γ] {f : Θ → 𝒳 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) {b : ℝ} (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (mixturePredictor f γ) := by
  have h_eq : mixturePredictor f γ =
      fun x ↦ (∫⁻ θ, ENNReal.ofReal (f θ x + b) ∂γ).toReal - b := by
    ext x
    have hint_f : Integrable (fun θ ↦ f θ x) γ := Integrable.of_bound
      (hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable b
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ x)
    have hint_add : Integrable (fun θ ↦ f θ x + b) γ := hint_f.add (integrable_const b)
    have hnn : ∀ θ, 0 ≤ f θ x + b := fun θ ↦ by linarith [(abs_le.mp (hf_bdd θ x)).1]
    rw [mixturePredictor_apply,
      ← ofReal_integral_eq_lintegral_ofReal hint_add (.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn), integral_add hint_f (integrable_const b)]
    simp
  rw [h_eq]
  exact (ENNReal.measurable_toReal.comp ((ENNReal.measurable_ofReal.comp
    ((hf_meas.comp (measurable_snd.prodMk measurable_fst)).add
      measurable_const)).lintegral_prod_right')).sub measurable_const

/-- Integrability of $(u(X) - Y)^2$ under $P$ when $|u| \le b$ and $|Y| \le b$ a.s. -/
theorem integrable_sq_sub_y_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {b : ℝ}
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {u : 𝒳 → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ x, |u x| ≤ b) : Integrable (fun z : 𝒳 × ℝ ↦ (u z.1 - z.2) ^ 2) P := by
  refine Integrable.of_bound
    (((hu_meas.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable
    (4 * b ^ 2) ?_
  filter_upwards [hP_Y] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four_mul_sq (hu_bdd z.1) hz

/-- Integrability of $(u(X) - g(X))^2$ under $P$ for uniformly bounded measurable $u, g$. -/
theorem integrable_sq_sub_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] {b : ℝ} {u g : 𝒳 → ℝ}
    (hu_meas : Measurable u) (hg_meas : Measurable g)
    (hu_bdd : ∀ x, |u x| ≤ b) (hg_bdd : ∀ x, |g x| ≤ b) :
    Integrable (fun z : 𝒳 × ℝ ↦ (u z.1 - g z.1) ^ 2) P :=
  Integrable.of_bound (((hu_meas.comp measurable_fst).sub (hg_meas.comp measurable_fst)).pow_const
    2).aestronglyMeasurable (4 * b ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four_mul_sq (hu_bdd z.1) (hg_bdd z.1))

/-- Population risk bound $R(u) \le 4 b^2$ when $|u| \le b$ and $|Y| \le b$ a.s. -/
theorem populationRisk_le_four_mul_sq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {b : ℝ}
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {u : 𝒳 → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ x, |u x| ≤ b) : populationRisk P u ≤ 4 * b ^ 2 := by
  rw [populationRisk_def]
  refine (integral_mono_ae (integrable_sq_sub_y_of_bdd hP_Y hu_meas hu_bdd)
    (integrable_const (4 * b ^ 2)) ?_).trans_eq (by simp)
  filter_upwards [hP_Y] with z hz; exact sq_sub_le_four_mul_sq (hu_bdd z.1) hz

/-- Population $L^2(P)$ norm-squared bound $\lVert u - g \rVert_2^2 \le 4 b^2$. -/
theorem populationL2Sq_sub_le_four_mul_sq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {b : ℝ}
    {u g : 𝒳 → ℝ} (hu_meas : Measurable u) (hg_meas : Measurable g)
    (hu_bdd : ∀ x, |u x| ≤ b) (hg_bdd : ∀ x, |g x| ≤ b) :
    populationL2Sq P (fun x ↦ u x - g x) ≤ 4 * b ^ 2 := by
  rw [populationL2Sq_def]
  exact (integral_mono (integrable_sq_sub_of_bdd P hu_meas hg_meas hu_bdd hg_bdd)
    (integrable_const (4 * b ^ 2)) fun z ↦
      sq_sub_le_four_mul_sq (hu_bdd z.1) (hg_bdd z.1)).trans_eq (by simp)

/-- Measurability of $\theta \mapsto \int u(\theta, a)^2\,d\mu(a)$ for an `SFinite` measure $\mu$.
-/
theorem measurable_integral_sq_of_integrable {Θ α : Type*} [MeasurableSpace Θ]
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] {u : Θ → α → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_int : ∀ θ, Integrable (fun a ↦ (u θ a) ^ 2) μ) :
    Measurable (fun θ ↦ ∫ a, (u θ a) ^ 2 ∂μ) := by
  have h_eq : (fun θ ↦ ∫ a, (u θ a) ^ 2 ∂μ) =
      fun θ ↦ (∫⁻ a, ENNReal.ofReal ((u θ a) ^ 2) ∂μ).toReal := by
    ext θ; rw [← ofReal_integral_eq_lintegral_ofReal (hu_int θ) (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h_eq]; exact ENNReal.measurable_toReal.comp
    ((ENNReal.measurable_ofReal.comp (hu_meas.pow_const 2)).lintegral_prod_right')

/-- Measurability of $\theta \mapsto R(f_\theta)$ for bounded jointly measurable $f$. -/
theorem measurable_populationRisk_of_bdd {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {b : ℝ}
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {f : Θ → 𝒳 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (fun θ ↦ populationRisk P (f θ)) :=
  measurable_integral_sq_of_integrable
    ((hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd))
    fun θ ↦ integrable_sq_sub_y_of_bdd hP_Y
      (hf_meas.comp (measurable_const.prodMk measurable_id)) (hf_bdd θ)

/-- Measurability of $\theta \mapsto \lVert f_\theta - g \rVert_2^2$. -/
theorem measurable_populationL2Sq_sub {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] {b : ℝ}
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ b) :
    Measurable (fun θ ↦ populationL2Sq P (fun x ↦ f θ x - g x)) :=
  measurable_integral_sq_of_integrable
    ((hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hg_meas.comp (measurable_fst.comp measurable_snd)))
    fun θ ↦ integrable_sq_sub_of_bdd P
      (hf_meas.comp (measurable_const.prodMk measurable_id)) hg_meas (hf_bdd θ) hg_bdd

private lemma avg_sq_le_four_mul_sq {n : ℕ} (hn : 0 < n) {b : ℝ} (u v : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ b) (hv : ∀ i, |v i| ≤ b) :
    (∑ i : Fin n, (u i - v i) ^ 2) / (n : ℝ) ≤ 4 * b ^ 2 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact (Finset.sum_le_sum fun i _ ↦ sq_sub_le_four_mul_sq (hu i) (hv i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Empirical risk bound $R_n(u) \le 4 b^2$ when $|u| \le b$ and $|Y_i| \le b$. -/
theorem empiricalRisk_le_four_mul_sq_of_bdd {𝒳 : Type*} {n : ℕ} (hn : 0 < n) {b : ℝ}
    (X : Fin n → 𝒳) {Y : Fin n → ℝ} (hY : ∀ i, |Y i| ≤ b) {u : 𝒳 → ℝ} (hu : ∀ x, |u x| ≤ b) :
    empiricalRisk X Y u ≤ 4 * b ^ 2 :=
  avg_sq_le_four_mul_sq hn _ _ (fun i ↦ hu (X i)) hY

/-- Empirical $L^2$ norm-squared bound $\lVert u - g \rVert_n^2 \le 4 b^2$ when $|u|, |g| \le b$. -/
theorem empiricalNormSq_sub_le_four_mul_sq {𝒳 : Type*} {n : ℕ} (hn : 0 < n) {b : ℝ}
    (X : Fin n → 𝒳) {u g : 𝒳 → ℝ} (hu : ∀ x, |u x| ≤ b) (hg : ∀ x, |g x| ≤ b) :
    empiricalNormSq X (fun x ↦ u x - g x) ≤ 4 * b ^ 2 :=
  avg_sq_le_four_mul_sq hn _ _ (fun i ↦ hu (X i)) (fun i ↦ hg (X i))

/-- Joint measurability of $(s, \theta) \mapsto \lVert f_\theta - g \rVert_{X(s)}^2$. -/
theorem measurable_uncurry_empiricalNormSq_sub {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] (n : ℕ) {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) :
    Measurable (Function.uncurry fun (s : Fin n → 𝒳 × ℝ) (θ : Θ) ↦
      empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g x)) := by
  simp_rw [empiricalNormSq_def]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div measurable_const
  have hx : Measurable (fun p : (Fin n → 𝒳 × ℝ) × Θ ↦ (p.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  exact ((hf_meas.comp (measurable_snd.prodMk hx)).sub (hg_meas.comp hx)).pow_const 2

/-- Integrability of $\theta \mapsto \lVert f_\theta - g \rVert_n^2$ under any finite measure. -/
theorem integrable_empiricalNormSq_sub_of_bdd {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {n : ℕ} (hn : 0 < n) {ρ : Measure Θ} [IsFiniteMeasure ρ] {b : ℝ}
    (X : Fin n → 𝒳) {f : Θ → 𝒳 → ℝ} (hf_meas : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) {g : 𝒳 → ℝ} (hg_bdd : ∀ x, |g x| ≤ b) :
    Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - g x)) ρ :=
  Integrable.of_bound (measurable_empiricalNormSq_sub hf_meas g).aestronglyMeasurable
    (4 * b ^ 2) (.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (empiricalNormSq_nonneg _ _)]
      exact empiricalNormSq_sub_le_four_mul_sq hn X (hf_bdd θ) hg_bdd)

/-- Integrability of $\theta \mapsto \lVert f_\theta - g \rVert_2^2$ under any finite measure. -/
theorem integrable_populationL2Sq_sub_of_bdd {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P]
    {ρ : Measure Θ} [IsFiniteMeasure ρ] {b : ℝ} {f : Θ → 𝒳 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ b) :
    Integrable (fun θ ↦ populationL2Sq P (fun x ↦ f θ x - g x)) ρ :=
  Integrable.of_bound
    (measurable_populationL2Sq_sub P hf_meas hf_bdd hg_meas hg_bdd).aestronglyMeasurable
    (4 * b ^ 2) (.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (populationL2Sq_nonneg P _)]
      exact populationL2Sq_sub_le_four_mul_sq
        (hf_meas.comp (measurable_const.prodMk measurable_id)) hg_meas (hf_bdd θ) hg_bdd)

/-- Exponential integrability for a uniformly bounded measurable exponent under a probability
measure. -/
theorem integrable_exp_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh : AEMeasurable h μ) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) : Integrable (fun x ↦ Real.exp (h x)) μ :=
  Integrable.of_bound hh.exp.aestronglyMeasurable (Real.exp C) (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))

/-- Uniform bound $|\log \int e^{h}\,d\mu| \le C$ whenever $|h| \le C$. -/
theorem abs_log_integral_exp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh : Integrable (fun x ↦ Real.exp (h x)) μ)
    {C : ℝ} (hC : ∀ x, |h x| ≤ C) : |Real.log (∫ x, Real.exp (h x) ∂μ)| ≤ C := by
  have hZ_upper : ∫ x, Real.exp (h x) ∂μ ≤ Real.exp C :=
    (integral_mono hh (integrable_const _) fun x ↦
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))).trans_eq (by simp)
  have hZ_lower : Real.exp (-C) ≤ ∫ x, Real.exp (h x) ∂μ :=
    (by simp : Real.exp (-C) = ∫ _ : α, Real.exp (-C) ∂μ).trans_le
      (integral_mono (integrable_const _) hh fun x ↦
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hC x)).1]))
  rw [abs_le]
  exact ⟨by have hl := Real.log_le_log (Real.exp_pos _) hZ_lower; rwa [Real.log_exp] at hl,
    by have hl := Real.log_le_log (integral_exp_pos hh) hZ_upper; rwa [Real.log_exp] at hl⟩

/-- Measurability and uniform bound for parametric log-partition functions $a \mapsto
\log \int \exp(K(a, b))\,d\mu(b)$. -/
theorem measurable_and_abs_log_integral_exp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ]
    {K : α → β → ℝ} (hK_meas : Measurable (Function.uncurry K))
    {C : ℝ} (hK_bdd : ∀ a b, |K a b| ≤ C) :
    Measurable (fun a ↦ Real.log (∫ b, Real.exp (K a b) ∂μ)) ∧
      ∀ a, |Real.log (∫ b, Real.exp (K a b) ∂μ)| ≤ C := by
  have hint (a : α) : Integrable (fun b ↦ Real.exp (K a b)) μ :=
    integrable_exp_of_abs_le
      (hK_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable (hK_bdd a)
  have h_eq : (fun a ↦ Real.log (∫ b, Real.exp (K a b) ∂μ)) =
      fun a ↦ Real.log (∫⁻ b, ENNReal.ofReal (Real.exp (K a b)) ∂μ).toReal := by
    ext a
    rw [← ofReal_integral_eq_lintegral_ofReal (hint a) (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  exact ⟨by rw [h_eq]; exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      ((ENNReal.measurable_ofReal.comp hK_meas.exp).lintegral_prod_right')),
    fun a ↦ abs_log_integral_exp_le (hint a) (hK_bdd a)⟩

/-- Strict positivity $0 < b$ implied by $0 < \beta \le n / (C b^2)$ when probability spaces are
inhabited. -/
theorem pos_of_le_div_mul_sq {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    (π : Measure Θ) [IsProbabilityMeasure π] (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P]
    {n : ℕ} {β b C : ℝ} (hβ0 : 0 < β) (hβ : β ≤ (n : ℝ) / (C * b ^ 2))
    {f : Θ → 𝒳 → ℝ} (hf_bdd : ∀ θ x, |f θ x| ≤ b) : 0 < b := by
  have hΘ : (Set.univ : Set Θ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := measure_univ (μ := π); rw [h, measure_empty] at h1; exact zero_ne_one h1
  have hX : (Set.univ : Set (𝒳 × ℝ)).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := measure_univ (μ := P); rw [h, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨θ₀, -⟩ := hΘ; obtain ⟨z₀, -⟩ := hX
  by_contra! hb0
  have hb_eq : b = 0 := le_antisymm hb0 ((abs_nonneg _).trans (hf_bdd θ₀ z₀.1))
  subst hb_eq; simp at hβ; linarith

/-- Probability, KL-finiteness, and integrability properties of the population-risk localized prior
$\pi_{-(\beta/3) R}$. -/
theorem tilted_popRisk_props {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {β b : ℝ} (hβ : 0 < β) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) (π : Measure Θ) [IsProbabilityMeasure π]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
    IsProbabilityMeasure ν ∧ klDiv ν π ≠ ⊤ ∧
      (∀ (γ : Measure Θ) [IsProbabilityMeasure γ],
        Integrable (fun θ ↦ (β / 3) * populationRisk P (f θ)) γ) ∧
      (∀ (γ : Measure Θ) [IsProbabilityMeasure γ], klDiv γ π ≠ ⊤ → klDiv γ ν ≠ ⊤) := by
  have hR_meas := measurable_populationRisk_of_bdd hP_Y hf_meas hf_bdd
  have hR_nn : ∀ θ, 0 ≤ populationRisk P (f θ) := fun _ ↦ populationRisk_nonneg P _
  have hZ : Integrable (fun θ ↦ Real.exp (-(β / 3) * populationRisk P (f θ))) π :=
    integrable_exp_neg_mul_of_nonneg (by positivity) hR_meas.aemeasurable hR_nn
  have hZ' : Integrable (fun θ ↦ Real.exp (-((β / 3) * populationRisk P (f θ)))) π := by
    simpa [neg_mul] using hZ
  have h_int (γ : Measure Θ) [IsProbabilityMeasure γ] :
      Integrable (fun θ ↦ (β / 3) * populationRisk P (f θ)) γ :=
    Integrable.of_bound (hR_meas.const_mul (β / 3)).aestronglyMeasurable ((β / 3) * (4 * b ^ 2))
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hR_nn θ))]
        exact mul_le_mul_of_nonneg_left (populationRisk_le_four_mul_sq hP_Y
          (hf_meas.comp (measurable_const.prodMk measurable_id)) (hf_bdd θ)) (by positivity))
  have hkl_left : klDiv (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) π ≠ ⊤ := by
    have hR_t := integrable_tilted_neg_mul_of_nonneg (π := π) (β := β / 3) (by positivity)
      hR_meas.aemeasurable hR_nn
    rw [tilted_neg_mul_eq_gibbsMeasure]
    exact MeasureTheory.klDiv_gibbsMeasure_self_ne_top hZ'
      (by rwa [← tilted_neg_mul_eq_gibbsMeasure])
  refine ⟨isProbabilityMeasure_tilted hZ, hkl_left, fun γ _ ↦ h_int γ, fun γ _ hkl ↦ ?_⟩
  rw [congrArg π.tilted (funext fun θ ↦ by ring :
    (fun θ ↦ -(β / 3) * populationRisk P (f θ)) = fun θ ↦ -((β / 3) * populationRisk P (f θ)))]
  exact klDiv_tilted_neg_ne_top_of_nonneg (hR_meas.const_mul (β / 3)).aemeasurable
    (fun θ ↦ mul_nonneg (by positivity) (hR_nn θ)) (h_int γ) hkl

/-- Expectation of an i.i.d. empirical average equals the single-coordinate expectation. -/
theorem integral_pi_avg_eq {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 0 < n)
    {P : Measure α} [IsProbabilityMeasure P] {g : α → ℝ} (hg : Integrable g P) :
    ∫ s : Fin n → α, (∑ i : Fin n, g (s i)) / (n : ℝ) ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫ z, g z ∂P := by
  have hi (i : Fin n) : Integrable (fun s : Fin n → α ↦ g (s i)) (Measure.pi fun _ : Fin n ↦ P) :=
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integrable_comp hg
  have hint_eq (i : Fin n) :
      ∫ s : Fin n → α, g (s i) ∂(Measure.pi fun _ : Fin n ↦ P) = ∫ z, g z ∂P :=
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integral_comp hg.1
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hi i]
  simp_rw [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')

/-- Fubini expectation of posterior-averaged empirical $L^2$ norm-squared. -/
theorem integral_integral_empiricalNormSq_pi_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {b : ℝ} {f : Θ → 𝒳 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ b) :
    ∫ s : Fin n → 𝒳 × ℝ,
      (∫ θ, empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g x) ∂ρ)
      ∂(Measure.pi fun _ : Fin n ↦ P) =
    ∫ θ, populationL2Sq P (fun x ↦ f θ x - g x) ∂ρ := by
  have hint_prod : Integrable (fun p : (Fin n → 𝒳 × ℝ) × Θ ↦
      empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f p.2 x - g x))
      ((Measure.pi fun _ : Fin n ↦ P).prod ρ) :=
    Integrable.of_bound
      (measurable_uncurry_empiricalNormSq_sub n hf_meas hg_meas).aestronglyMeasurable
      (4 * b ^ 2) (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (empiricalNormSq_nonneg _ _)]
        exact empiricalNormSq_sub_le_four_mul_sq hn _ (hf_bdd p.2) hg_bdd)
  rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp_rw [empiricalNormSq_def, populationL2Sq_def]
  exact integral_pi_avg_eq hn (integrable_sq_sub_of_bdd P
    (hf_meas.comp (measurable_const.prodMk measurable_id)) hg_meas (hf_bdd θ) hg_bdd)

/-- Almost-sure samplewise response bound $|Y_i| \le b$ across all $i : \mathrm{Fin}\,n$. -/
theorem ae_forall_abs_snd_le_Z {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n : ℕ} {μ : Measure Ω} {P : Measure (𝒳 × ℝ)} {b : ℝ} (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {Z : Fin n → Ω → 𝒳 × ℝ} (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    ∀ᵐ ω ∂μ, ∀ i : Fin n, |(Z i ω).2| ≤ b := by
  rw [ae_all_iff]; intro i
  have hS : MeasurableSet {z : 𝒳 × ℝ | |z.2| ≤ b} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  rw [ae_iff]; change μ {ω | Z i ω ∉ {z : 𝒳 × ℝ | |z.2| ≤ b}} = 0
  rw [(hZ_law i).measure_eq hS.compl]; exact ae_iff.mp hP_Y

/-- Chernoff tail bound $\mu(\log(1/\eta) < W) \le \eta$ from $\mathbb{E}[e^W] \le 1$. -/
theorem prob_le_of_mgf_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW_meas : AEMeasurable W μ)
    (hW_int : Integrable (fun ω ↦ Real.exp (W ω)) μ)
    (hmgf : ∫ ω, Real.exp (W ω) ∂μ ≤ 1) {η : ℝ} (hη0 : 0 < η) :
    μ {ω | Real.log (1 / η) < W ω} ≤ ENNReal.ofReal η := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (W ω))
  have hF_lint : ∫⁻ ω, F ω ∂μ ≤ 1 := by
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hW_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_one.mpr hmgf
  have hsub : {ω | Real.log (1 / η) < W ω} ⊆ {ω | ENNReal.ofReal η⁻¹ ≤ F ω} := by
    intro ω hω; rw [Set.mem_ofPred] at hω ⊢
    have hexp := Real.exp_lt_exp.mpr hω
    rw [one_div, Real.exp_log (inv_pos.mpr hη0)] at hexp; exact ENNReal.ofReal_le_ofReal hexp.le
  have hm := (mul_le_mul_of_nonneg_left (measure_mono hsub)
    (zero_le (a := ENNReal.ofReal η⁻¹))).trans
    ((mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp_aemeasurable hW_meas.exp)
      (ENNReal.ofReal η⁻¹) (μ := μ)).trans hF_lint)
  have hm2 := mul_le_mul_of_nonneg_left hm (zero_le (a := ENNReal.ofReal η))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hη0.le, mul_inv_cancel₀ hη0.ne', ENNReal.ofReal_one,
    one_mul, mul_one] at hm2

/-- Convert a complement measure bound $\mu(G^c) \le \delta$ into $1 - \delta \le \mu(G)$. -/
theorem ofReal_one_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Set Ω} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hGc : μ Gᶜ ≤ ENNReal.ofReal δ) : ENNReal.ofReal (1 - δ) ≤ μ G := by
  have h_univ : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤ μ G + ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞) = μ (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ G + ENNReal.ofReal δ := (measure_union_le G Gᶜ).trans (add_le_add le_rfl hGc)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_univ

/-- Complement tail bound for a dominated supremum via a bounded measurable envelope with
$\mathbb{E}[e^W] \le 1$. -/
theorem prob_sup_compl_le_of_env_mgf {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n : ℕ} {β C δ : ℝ} (hβ0 : 0 < β) (hδ0 : 0 < δ)
    {P : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {Sup W : (Fin n → 𝒳 × ℝ) → ℝ} (hW_meas : Measurable W) (hW_bdd : ∀ s, |W s| ≤ C)
    (hmgf : ∫ ω, Real.exp (W (fun i ↦ Z i ω)) ∂μ ≤ 1)
    {E : Set (Fin n → 𝒳 × ℝ)} (hE_ae : ∀ᵐ ω ∂μ, (fun i ↦ Z i ω) ∈ E)
    (hdom : ∀ s ∈ E, 2 * β * Sup s ≤ W s) :
    μ {ω | Sup (fun i ↦ Z i ω) ≤ Real.log (3 / δ) / (2 * β)}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
  have hWω_aem : AEMeasurable (fun ω ↦ W (fun i ↦ Z i ω)) μ :=
    hW_meas.comp_aemeasurable (hZ_indep.hasLaw_pi hZ_law).aemeasurable
  have hmarkov : μ {ω | Real.log (3 / δ) < W (fun i ↦ Z i ω)} ≤ ENNReal.ofReal (δ / 3) := by
    have hm := prob_le_of_mgf_le_one hWω_aem (integrable_exp_of_abs_le hWω_aem fun ω ↦ hW_bdd _)
      hmgf (η := δ / 3) (by positivity)
    rwa [show 1 / (δ / 3) = 3 / δ by ring] at hm
  have hsub : {ω | Sup (fun i ↦ Z i ω) ≤ Real.log (3 / δ) / (2 * β)}ᶜ ⊆
      {ω | Real.log (3 / δ) < W (fun i ↦ Z i ω)} ∪ {ω | (fun i ↦ Z i ω) ∉ E} := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω
    by_cases hE : (fun i ↦ Z i ω) ∈ E
    · exact Or.inl (((div_lt_iff₀' (by positivity)).mp hω).trans_le (hdom _ hE))
    · exact Or.inr hE
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (by rw [ae_iff.mp hE_ae, add_zero]; exact hmarkov))

end Helpers

/-! ### 2. Deterministic Excess-Risk Decomposition (Appendix A.5) -/

section ExcessRiskDecomposition

/-- First localized empirical-process term $T_1(\rho)$ in the random-design excess-risk
decomposition (Appendix A.5, eq. (32)). -/
noncomputable def randomDesignTermT1 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ ρ : Measure Θ)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) : ℝ :=
  (populationRisk P (mixturePredictor f ρ) - populationRisk P (mixturePredictor f γ)) -
    (empiricalRisk X Y (mixturePredictor f ρ) - empiricalRisk X Y (mixturePredictor f γ)) -
    (1 / 18 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
    (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
    (1 / (2 * β)) *
      (klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)))).toReal

/-- Defining formula for `randomDesignTermT1`. -/
theorem randomDesignTermT1_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ ρ : Measure Θ)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    randomDesignTermT1 β P π γ ρ X Y f =
      (populationRisk P (mixturePredictor f ρ) - populationRisk P (mixturePredictor f γ)) -
        (empiricalRisk X Y (mixturePredictor f ρ) - empiricalRisk X Y (mixturePredictor f γ)) -
        (1 / 18 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
        (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
        (1 / (2 * β)) *
          (klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)))).toReal := by rfl

/-- Second localized variance-comparison term $T_2(\rho)$ in the random-design excess-risk
decomposition (Appendix A.5, eq. (33)). -/
noncomputable def randomDesignTermT2 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ ρ : Measure Θ)
    (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * populationVariance P f ρ +
    (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
    (4 / 9 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
    (1 / (2 * β)) *
      (klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)))).toReal

/-- Defining formula for `randomDesignTermT2`. -/
theorem randomDesignTermT2_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ ρ : Measure Θ)
    (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) :
    randomDesignTermT2 β P π γ ρ X f =
      (1 / 3 : ℝ) * populationVariance P f ρ +
        (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
        (4 / 9 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ -
        (1 / (2 * β)) *
          (klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ)))).toReal := by rfl

/-- Third localized variance-concentration term $T_3(\gamma)$ in the random-design excess-risk
decomposition (Appendix A.5, eq. (34)). -/
noncomputable def randomDesignTermT3 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (P : Measure (𝒳 × ℝ)) (γ : Measure Θ)
    (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * empiricalVariance X f γ - (5 / 6 : ℝ) * populationVariance P f γ

/-- Defining formula for `randomDesignTermT3`. -/
theorem randomDesignTermT3_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (P : Measure (𝒳 × ℝ)) (γ : Measure Θ) (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) :
    randomDesignTermT3 P γ X f =
      (1 / 2 : ℝ) * empiricalVariance X f γ - (5 / 6 : ℝ) * populationVariance P f γ := by rfl

/-- Supremum over $\rho \in \mathcal{P}(\Theta)$ of the first localized term $T_1(\rho)$
(Lemma 3). -/
noncomputable def randomDesignSupT1 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) : ℝ :=
  ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
    klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) ≠ ⊤},
    randomDesignTermT1 β P π γ ρ.1 X Y f

/-- Defining formula for `randomDesignSupT1`. -/
theorem randomDesignSupT1_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    randomDesignSupT1 β P π γ X Y f =
      ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
        klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) ≠ ⊤},
        randomDesignTermT1 β P π γ ρ.1 X Y f := by rfl

/-- Supremum over $\rho \in \mathcal{P}(\Theta)$ of the second localized term $T_2(\rho)$
(Lemma 4). -/
noncomputable def randomDesignSupT2 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) : ℝ :=
  ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
    klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) ≠ ⊤},
    randomDesignTermT2 β P π γ ρ.1 X f

/-- Defining formula for `randomDesignSupT2`. -/
theorem randomDesignSupT2_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) :
    randomDesignSupT2 β P π γ X f =
      ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
        klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) ≠ ⊤},
        randomDesignTermT2 β P π γ ρ.1 X f := by rfl

/-- Boundedness above of `randomDesignTermT1` over probability posteriors with finite KL. -/
theorem bddAbove_randomDesignTermT1 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) (π γ : Measure Θ) [IsProbabilityMeasure γ]
    (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    BddAbove (Set.range fun ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
      klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) ≠ ⊤} ↦
      randomDesignTermT1 β P π γ ρ.1 X Y f) := by
  refine ⟨4 * b ^ 2 + (∑ i : Fin n, (b + |Y i|) ^ 2) / (n : ℝ), ?_⟩
  rintro _ ⟨ρ, rfl⟩; dsimp only; have := ρ.2.1
  have hR_ρ := populationRisk_le_four_mul_sq hP_Y
    (measurable_mixturePredictor_of_bdd (γ := ρ.1) hf_meas hf_bdd)
    (abs_mixturePredictor_le_of_bdd (ρ := ρ.1) hb hf_bdd)
  have hRn_γ : empiricalRisk X Y (mixturePredictor f γ) ≤
      (∑ i : Fin n, (b + |Y i|) ^ 2) / (n : ℝ) := by
    rw [empiricalRisk_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
    have h1 : |mixturePredictor f γ (X i) - Y i| ≤ b + |Y i| := by
      have := abs_sub_le (mixturePredictor f γ (X i)) 0 (Y i)
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith [abs_mixturePredictor_le_of_bdd (ρ := γ) hb hf_bdd (X i)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [randomDesignTermT1_def]
  linarith [populationRisk_nonneg P (mixturePredictor f γ),
    empiricalRisk_nonneg X Y (mixturePredictor f ρ.1),
    show 0 ≤ (1 / 18 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ.1
      from mul_nonneg (by positivity) (integral_nonneg fun _ ↦ empiricalNormSq_nonneg X _),
    show 0 ≤ (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ.1
      from mul_nonneg (by positivity) (integral_nonneg fun _ ↦ populationL2Sq_nonneg P _),
    show 0 ≤ (1 / (2 * β)) * (klDiv ρ.1 (π.tilted (fun θ ↦ -(β / 3) *
      populationRisk P (f θ)))).toReal from mul_nonneg (by positivity) ENNReal.toReal_nonneg]

/-- Boundedness above of `randomDesignTermT2` over probability posteriors with finite KL. -/
theorem bddAbove_randomDesignTermT2 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (π γ : Measure Θ) [IsProbabilityMeasure γ] (X : Fin n → 𝒳)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    BddAbove (Set.range fun ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧
      klDiv ρ (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) ≠ ⊤} ↦
      randomDesignTermT2 β P π γ ρ.1 X f) := by
  have hg_meas := measurable_mixturePredictor_of_bdd (γ := γ) hf_meas hf_bdd
  have hg_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ) hb hf_bdd
  refine ⟨(7 / 18 : ℝ) * (4 * b ^ 2), ?_⟩
  rintro _ ⟨ρ, rfl⟩; dsimp only; have := ρ.2.1
  have hbv := populationVariance_add_populationL2Sq_of_bounded (P := P) (ρ := ρ.1) (γ := γ)
    hf_meas hf_bdd
  have hL2_le : ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ.1 ≤
      4 * b ^ 2 :=
    (integral_mono
      (integrable_populationL2Sq_sub_of_bdd P (ρ := ρ.1) hf_meas hf_bdd hg_meas hg_bdd)
      (integrable_const (4 * b ^ 2)) fun θ ↦ populationL2Sq_sub_le_four_mul_sq
        (hf_meas.comp (measurable_const.prodMk measurable_id)) hg_meas (hf_bdd θ) hg_bdd).trans_eq
      (by simp)
  rw [randomDesignTermT2_def]
  linarith [populationL2Sq_nonneg P (fun x ↦ mixturePredictor f ρ.1 x - mixturePredictor f γ x),
    show 0 ≤ (4 / 9 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ.1
      from mul_nonneg (by positivity) (integral_nonneg fun _ ↦ empiricalNormSq_nonneg X _),
    show 0 ≤ (1 / (2 * β)) * (klDiv ρ.1 (π.tilted (fun θ ↦ -(β / 3) *
      populationRisk P (f θ)))).toReal from mul_nonneg (by positivity) ENNReal.toReal_nonneg]

/-- **Deterministic random-design excess-risk decomposition** (Appendix A.5, eqs. (31)–(34)):
for any comparison posterior $\gamma$ with $D_{\mathrm{KL}}(\gamma \Vert \pi) \neq \top$,
$\frac{2}{3}\big(R(\hat{f}_Q) - (R(f_\gamma) + \frac{3}{4}V(\gamma) +
\frac{3}{2\beta}D_{\mathrm{KL}}(\gamma \Vert \pi_{-\beta R/3}))\big) \le
T_1(\hat{\rho}_Q) + T_2(\hat{\rho}_Q) + T_3(\gamma)$. -/
theorem excess_risk_decomposition_random_design {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {n : ℕ} {β b : ℝ} (hβ : 0 < β)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    (hkl : klDiv γ π ≠ ⊤) (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    let ρHat := qAggPosterior β π X Y f
    let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
    (2 / 3 : ℝ) * (populationRisk P (qAggEstimator β π X Y f) -
      (populationRisk P (mixturePredictor f γ) + (3 / 4 : ℝ) * populationVariance P f γ +
        (3 / (2 * β)) * (klDiv γ ν).toReal)) ≤
      (populationRisk P (qAggEstimator β π X Y f) - populationRisk P (mixturePredictor f γ) -
        (empiricalRisk X Y (qAggEstimator β π X Y f) -
          empiricalRisk X Y (mixturePredictor f γ)) -
        (1 / 18 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat -
        (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat -
        (1 / (2 * β)) * (klDiv ρHat ν).toReal) +
      ((1 / 3 : ℝ) * populationVariance P f ρHat +
        (1 / 18 : ℝ) * ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat -
        (4 / 9 : ℝ) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat -
        (1 / (2 * β)) * (klDiv ρHat ν).toReal) +
      ((1 / 2 : ℝ) * empiricalVariance X f γ - (5 / 6 : ℝ) * populationVariance P f γ) := by
  dsimp only
  set ρHat := qAggPosterior β π X Y f
  set ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
  have hf_i (i : Fin n) : Measurable (fun θ ↦ f θ (X i)) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ := fun i ↦
    MemLp.of_bound (hf_i i).aestronglyMeasurable b
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ (X i))
  have hρ_prob : IsProbabilityMeasure ρHat := isProbabilityMeasure_qAggPosterior hβ π Y hf_i
  have hkl_ρ : klDiv ρHat π ≠ ⊤ := klDiv_qAggPosterior_ne_top hβ π Y hf_i
  have hR_meas := measurable_populationRisk_of_bdd hP_Y hf_meas hf_bdd
  obtain ⟨_, _, h_int_tilt, _⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  have h_tilt_eq : π.tilted (fun θ ↦ -((β / 3) * populationRisk P (f θ))) = ν :=
    congrArg π.tilted (funext fun θ ↦ by ring)
  have hkl_loc := toReal_klDiv_tilted_neg_sub_of_nonneg (π := π) (ρ := ρHat) (γ := γ)
    (f := fun θ ↦ (β / 3) * populationRisk P (f θ)) (hR_meas.const_mul (β / 3)).aemeasurable
    (fun θ ↦ mul_nonneg (by positivity) (populationRisk_nonneg P (f θ)))
    (h_int_tilt ρHat) (h_int_tilt γ) hkl_ρ hkl
  rw [h_tilt_eq, integral_const_mul, integral_const_mul] at hkl_loc
  have hvar_ρ := populationVariance_eq_sub_of_bounded (P := P) (ρ := ρHat) hf_meas hf_bdd hP_Y
  have hvar_γ := populationVariance_eq_sub_of_bounded (P := P) (ρ := γ) hf_meas hf_bdd hP_Y
  rw [(qAggEstimator_def β π X Y f).symm] at hvar_ρ
  have hcurv := empiricalRisk_qAggPosterior_sub_le hβ Y hf_i hfγ hkl
  change empiricalRisk X Y (qAggEstimator β π X Y f) -
      empiricalRisk X Y (mixturePredictor f γ) -
      (1 / β) * (klDiv γ π).toReal + (1 / β) * (klDiv ρHat π).toReal ≤
    -(1 / 2) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρHat +
      (1 / 2) * empiricalVariance X f γ at hcurv
  have hm := congrArg ((1 / β) * ·) hkl_loc
  have hmul : (1 / β) * ((β / 3) * (∫ θ, populationRisk P (f θ) ∂ρHat) -
      (β / 3) * ∫ θ, populationRisk P (f θ) ∂γ) =
    (1 / 3) * ((∫ θ, populationRisk P (f θ) ∂ρHat) - ∫ θ, populationRisk P (f θ) ∂γ) := by
    field_simp [hβ.ne']
  have h_kl_32 : (3 / (2 * β)) * (klDiv γ ν).toReal =
      (3 / 2) * ((1 / β) * (klDiv γ ν).toReal) := by
    field_simp [hβ.ne']
  have h_kl_12 : (1 / (2 * β)) * (klDiv ρHat ν).toReal =
      (1 / 2) * ((1 / β) * (klDiv ρHat ν).toReal) := by field_simp [hβ.ne']
  linarith

end ExcessRiskDecomposition

/-! ### 3. Exponential MGF Bound and High-Probability Tail for $T_1$ (Lemma 3) -/

section Lemma3

/-- Measurable, uniformly bounded two-sample PAC-Bayesian log-partition envelope $W_1(s)$
dominating $2\beta \sup_\rho T_1(\rho)$ on $\{s \mid \forall i, |(s_i)_2| \le b\}$. -/
noncomputable def randomDesignEnvT1 {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β b : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (f : Θ → 𝒳 → ℝ) (s : Fin n → 𝒳 × ℝ) : ℝ :=
  Real.log (∫ s' : Fin n → 𝒳 × ℝ,
    Real.exp (({q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b} ×ˢ
      {q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b}).indicator
      (twoSamplePacBayesSup (2 * β) (β / 9)
        (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) f (mixturePredictor f γ))
      (s, s')) ∂(Measure.pi fun _ : Fin n ↦ P))

/-- Defining formula for `randomDesignEnvT1`. -/
theorem randomDesignEnvT1_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    {n : ℕ} (β b : ℝ) (P : Measure (𝒳 × ℝ)) (π γ : Measure Θ)
    (f : Θ → 𝒳 → ℝ) (s : Fin n → 𝒳 × ℝ) :
    randomDesignEnvT1 β b P π γ f s =
      Real.log (∫ s' : Fin n → 𝒳 × ℝ,
        Real.exp (({q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b} ×ˢ
          {q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b}).indicator
          (twoSamplePacBayesSup (2 * β) (β / 9)
            (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) f (mixturePredictor f γ))
          (s, s')) ∂(Measure.pi fun _ : Fin n ↦ P)) := by rfl

private lemma measurableSet_boxY {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ) (b : ℝ) :
    MeasurableSet {q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b} := by
  rw [show {q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b} =
    ⋂ i : Fin n, {q : Fin n → 𝒳 × ℝ | |(q i).2| ≤ b} from Set.ofPred_forall _]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp (measurable_snd.comp (measurable_pi_apply i)))
      measurable_const

private lemma abs_indicator_twoSamplePacBayesSup_le {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ} (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    |({q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b} ×ˢ
      {q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b}).indicator
      (twoSamplePacBayesSup (2 * β) (β / 9) ν f g₀) p| ≤ 17 * β * b ^ 2 := by
  let Eb : Set (Fin n → 𝒳 × ℝ) := {q | ∀ i, |(q i).2| ≤ b}
  have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} :=
    ⟨⟨ν, inferInstance, by simp⟩⟩
  by_cases hp : p ∈ Eb ×ˢ Eb
  · rw [Set.indicator_of_mem hp, abs_le]; rcases hp with ⟨hp1, hp2⟩
    have hupper : twoSamplePacBayesSup (2 * β) (β / 9) ν f g₀ p ≤ 16 * β * b ^ 2 := by
      rw [twoSamplePacBayesSup_def]; refine ciSup_le fun ρ ↦ ?_; have := ρ.2.1
      have h1 := empiricalRisk_le_four_mul_sq_of_bdd hn (fun i ↦ (p.2 i).1) hp2
        (abs_mixturePredictor_le_of_bdd (ρ := ρ.1) hb.le hf_bdd)
      have h4 := empiricalRisk_le_four_mul_sq_of_bdd hn (fun i ↦ (p.1 i).1) hp1 hg₀_bdd
      have h5 : 0 ≤ (β / 9) * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ.1 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦
          add_nonneg (empiricalNormSq_nonneg _ _) (empiricalNormSq_nonneg _ _))
      nlinarith [empiricalRisk_nonneg (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
        (mixturePredictor f ρ.1), empiricalRisk_nonneg (fun i ↦ (p.2 i).1)
        (fun i ↦ (p.2 i).2) g₀, ENNReal.toReal_nonneg (a := klDiv ρ.1 ν)]
    have hlower : -(17 * β * b ^ 2) ≤ twoSamplePacBayesSup (2 * β) (β / 9) ν f g₀ p := by
      have hν := le_twoSamplePacBayesSup (κ₁ := 2 * β) (κ₂ := β / 9) (by positivity)
        (by positivity) hb.le ν ν (by simp) hf_bdd (g₀ := g₀) p
      rw [klDiv_self, ENNReal.toReal_zero, sub_zero] at hν
      have h2 := empiricalRisk_le_four_mul_sq_of_bdd hn (fun i ↦ (p.1 i).1) hp1
        (abs_mixturePredictor_le_of_bdd (ρ := ν) hb.le hf_bdd)
      have h3 := empiricalRisk_le_four_mul_sq_of_bdd hn (fun i ↦ (p.2 i).1) hp2 hg₀_bdd
      have h5 : ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ν ≤ 8 * b ^ 2 := by
        have h_pt (θ : Θ) : empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
            empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x) ≤ 8 * b ^ 2 := by
          linarith [empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.1 i).1) (hf_bdd θ) hg₀_bdd,
            empiricalNormSq_sub_le_four_mul_sq hn (fun i ↦ (p.2 i).1) (hf_bdd θ) hg₀_bdd]
        by_cases hint : Integrable (fun θ ↦
            empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
              empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ν
        · exact (integral_mono hint (integrable_const (8 * b ^ 2)) h_pt).trans_eq (by simp)
        · rw [integral_undef hint]; positivity
      nlinarith [empiricalRisk_nonneg (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
        (mixturePredictor f ν), empiricalRisk_nonneg (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Set.indicator_of_notMem hp, abs_zero]; positivity

private lemma envT1_kernel_props {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    (n : ℕ) (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
    let Eb : Set (Fin n → 𝒳 × ℝ) := {q | ∀ i, |(q i).2| ≤ b}
    let G : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) → ℝ :=
      (Eb ×ˢ Eb).indicator (twoSamplePacBayesSup (2 * β) (β / 9) ν f (mixturePredictor f γ))
    Measurable G ∧ (∀ p, |G p| ≤ 17 * β * b ^ 2) := by
  dsimp only
  obtain ⟨hν_prob, _, _, _⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  have hg₀_meas := measurable_mixturePredictor_of_bdd (γ := γ) hf_meas hf_bdd
  have hg₀_bdd := abs_mixturePredictor_le_of_bdd (ρ := γ) hb.le hf_bdd
  have hEb := measurableSet_boxY (𝒳 := 𝒳) n b
  exact ⟨(measurable_twoSamplePacBayesSup_family hn (by positivity) (by positivity) hb.le
    (fun _ ↦ hν_prob) (fun _ hG ↦ hG.lintegral_prod_right') hf_meas hf_bdd (fun _ ↦ hg₀_bdd)
    measurable_id
    (fun i ↦ hg₀_meas.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))
    (fun i ↦ hg₀_meas.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
    ).indicator (hEb.prod hEb), abs_indicator_twoSamplePacBayesSup_le hn hβ hb _ hf_bdd hg₀_bdd⟩

/-- Measurability and uniform bound $|W_1(s)| \le 17 \beta b^2$ for `randomDesignEnvT1`. -/
theorem measurable_and_bounded_randomDesignEnvT1 {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] (n : ℕ) (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    Measurable (randomDesignEnvT1 (n := n) β b P π γ f) ∧
      ∀ s, |randomDesignEnvT1 (n := n) β b P π γ f s| ≤ 17 * β * b ^ 2 := by
  obtain ⟨hG_meas, hG_bdd⟩ := envT1_kernel_props n hn hβ hb hP_Y π γ hf_meas hf_bdd
  exact measurable_and_abs_log_integral_exp
    (K := fun s s' ↦ ({q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b} ×ˢ
      {q : Fin n → 𝒳 × ℝ | ∀ i, |(q i).2| ≤ b}).indicator
      (twoSamplePacBayesSup (2 * β) (β / 9)
        (π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))) f (mixturePredictor f γ)) (s, s'))
    hG_meas (fun s s' ↦ hG_bdd (s, s'))

/-- Pointwise domination $2\beta \sup_\rho T_1(\rho) \le W_1(s)$ on bounded label boxes. -/
theorem two_mul_randomDesignSupT1_le_env {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ : 0 < β) (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {s : Fin n → 𝒳 × ℝ} (hs : ∀ i, |(s i).2| ≤ b) :
    2 * β * randomDesignSupT1 β P π γ (fun i ↦ (s i).1) (fun i ↦ (s i).2) f ≤
      randomDesignEnvT1 β b P π γ f s := by
  let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
  obtain ⟨hν_prob, _, _, _⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} :=
    ⟨⟨ν, hν_prob, by simp⟩⟩
  let g₀ := mixturePredictor f γ
  have hg₀_meas : Measurable g₀ := measurable_mixturePredictor_of_bdd hf_meas hf_bdd
  have hg₀_bdd : ∀ x, |g₀ x| ≤ b := abs_mixturePredictor_le_of_bdd hb.le hf_bdd
  obtain ⟨hG_meas, hG_bdd⟩ := envT1_kernel_props n hn hβ hb hP_Y π γ hf_meas hf_bdd
  set μn := Measure.pi fun _ : Fin n ↦ P
  let Eb : Set (Fin n → 𝒳 × ℝ) := {q | ∀ i, |(q i).2| ≤ b}
  let G : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) → ℝ :=
    (Eb ×ˢ Eb).indicator (twoSamplePacBayesSup (2 * β) (β / 9) ν f g₀)
  have hs'_ae : ∀ᵐ s' ∂μn, ∀ i : Fin n, |(s' i).2| ≤ b :=
    ae_forall_abs_snd_le_Z hP_Y (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw)
  have h_G_int : Integrable (fun s' ↦ G (s, s')) μn :=
    Integrable.of_bound (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (17 * β * b ^ 2) (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact hG_bdd (s, s'))
  have h_expG_int : Integrable (fun s' ↦ Real.exp (G (s, s'))) μn :=
    integrable_exp_of_abs_le
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable fun s' ↦ hG_bdd (s, s')
  rw [← le_div_iff₀' (by positivity), randomDesignSupT1_def]
  refine ciSup_le fun ρ ↦ ?_
  rw [le_div_iff₀' (by positivity)]
  have hρ_prob : IsProbabilityMeasure ρ.1 := ρ.2.1
  have hfρ_meas : Measurable (mixturePredictor f ρ.1) :=
    measurable_mixturePredictor_of_bdd hf_meas hf_bdd
  have hfρ_bdd : ∀ x, |mixturePredictor f ρ.1 x| ≤ b := abs_mixturePredictor_le_of_bdd hb.le hf_bdd
  let c₀ : ℝ := -(2 * β) *
    (empiricalRisk (fun i ↦ (s i).1) (fun i ↦ (s i).2) (mixturePredictor f ρ.1) -
      empiricalRisk (fun i ↦ (s i).1) (fun i ↦ (s i).2) g₀) -
    (β / 9) * (∫ θ, empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) -
    (klDiv ρ.1 ν).toReal
  let inner (s' : Fin n → 𝒳 × ℝ) : ℝ :=
    (2 * β) * (empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) (mixturePredictor f ρ.1) -
      empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) g₀) -
    (β / 9) * (∫ θ, empiricalNormSq (fun i ↦ (s' i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) + c₀
  have h_inner_le_G : ∀ᵐ s' ∂μn, inner s' ≤ G (s, s') := by
    filter_upwards [hs'_ae] with s' hs'
    have hf_s (i : Fin n) : Measurable (fun θ ↦ f θ (s i).1) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    have hf_s' (i : Fin n) : Measurable (fun θ ↦ f θ (s' i).1) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    have hi_s := integrable_empiricalNormSq_sub_of_bdd hn (ρ := ρ.1)
      (fun i ↦ (s i).1) hf_s hf_bdd hg₀_bdd
    have hi_s' := integrable_empiricalNormSq_sub_of_bdd hn (ρ := ρ.1)
      (fun i ↦ (s' i).1) hf_s' hf_bdd hg₀_bdd
    have hp_mem : (s, s') ∈ Eb ×ˢ Eb := ⟨hs, hs'⟩
    dsimp only [G]; rw [Set.indicator_of_mem hp_mem]
    have h_eq : inner s' = (2 * β) *
        ((empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) (mixturePredictor f ρ.1) -
            empiricalRisk (fun i ↦ (s i).1) (fun i ↦ (s i).2) (mixturePredictor f ρ.1)) -
          (empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) g₀ -
            empiricalRisk (fun i ↦ (s i).1) (fun i ↦ (s i).2) g₀)) -
        (β / 9) * ∫ θ, (empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq (fun i ↦ (s' i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
        (klDiv ρ.1 ν).toReal := by dsimp only [inner, c₀]; rw [integral_add hi_s hi_s']; ring
    rw [h_eq]
    exact le_twoSamplePacBayesSup (by positivity) (by positivity) hb.le ν ρ.1 ρ.2.2 hf_bdd
      (g₀ := g₀) (s, s')
  have h_er_int (u : 𝒳 → ℝ) (hu_m : Measurable u) (hu_b : ∀ x, |u x| ≤ b) :
      Integrable (fun s' : Fin n → 𝒳 × ℝ ↦
        empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) u) μn := by
    simp_rw [empiricalRisk_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integrable_comp
        (integrable_sq_sub_y_of_bdd hP_Y hu_m hu_b)).div_const (n : ℝ)
  have h_norm_int : Integrable (fun q : Fin n → 𝒳 × ℝ ↦
      ∫ θ, empiricalNormSq (fun i ↦ (q i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) μn :=
    (Integrable.of_bound
      (measurable_uncurry_empiricalNormSq_sub n hf_meas hg₀_meas).aestronglyMeasurable
      (4 * b ^ 2) (.of_forall fun p ↦ by
        dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (empiricalNormSq_nonneg _ _)]
        exact empiricalNormSq_sub_le_four_mul_sq hn _ (hf_bdd p.2) hg₀_bdd)).integral_prod_left
  have h_erρ := h_er_int _ hfρ_meas hfρ_bdd
  have h_erγ := h_er_int _ hg₀_meas hg₀_bdd
  have h_sub_er : Integrable (fun s' ↦ empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2)
      (mixturePredictor f ρ.1) - empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) g₀) μn :=
    h_erρ.sub h_erγ
  have h_t1 : Integrable (fun s' ↦ (2 * β) * (empiricalRisk (fun i ↦ (s' i).1)
      (fun i ↦ (s' i).2) (mixturePredictor f ρ.1) -
      empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) g₀)) μn :=
    h_sub_er.const_mul (2 * β)
  have h_t2 : Integrable (fun s' ↦ (β / 9) * ∫ θ, empiricalNormSq (fun i ↦ (s' i).1)
      (fun x ↦ f θ x - g₀ x) ∂ρ.1) μn := h_norm_int.const_mul (β / 9)
  have h_t12 : Integrable (fun s' ↦ (2 * β) * (empiricalRisk (fun i ↦ (s' i).1)
      (fun i ↦ (s' i).2) (mixturePredictor f ρ.1) -
      empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) g₀) -
      (β / 9) * ∫ θ, empiricalNormSq (fun i ↦ (s' i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1) μn :=
    h_t1.sub h_t2
  have h_inner_int : Integrable inner μn := h_t12.add (integrable_const c₀)
  have h_int_inner : ∫ s', inner s' ∂μn =
      2 * β * randomDesignTermT1 β P π γ ρ.1 (fun i ↦ (s i).1) (fun i ↦ (s i).2) f := by
    dsimp only [inner]
    rw [integral_add h_t12 (integrable_const c₀), integral_sub h_t1 h_t2,
      integral_const_mul, integral_sub h_erρ h_erγ, integral_const_mul]
    have h_e1 : ∫ s', empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2)
        (mixturePredictor f ρ.1) ∂μn = populationRisk P (mixturePredictor f ρ.1) := by
      simp_rw [empiricalRisk_def, populationRisk_def]
      exact integral_pi_avg_eq hn (integrable_sq_sub_y_of_bdd hP_Y hfρ_meas hfρ_bdd)
    have h_e2 : ∫ s', empiricalRisk (fun i ↦ (s' i).1) (fun i ↦ (s' i).2) g₀ ∂μn =
        populationRisk P g₀ := by
      simp_rw [empiricalRisk_def, populationRisk_def]
      exact integral_pi_avg_eq hn (integrable_sq_sub_y_of_bdd hP_Y hg₀_meas hg₀_bdd)
    rw [h_e1, h_e2, integral_integral_empiricalNormSq_pi_eq hn (P := P) (ρ := ρ.1)
      hf_meas hf_bdd hg₀_meas hg₀_bdd]
    simp only [integral_const, probReal_univ, one_smul, c₀, randomDesignTermT1_def]
    have h_div : (2 * β) * ((1 / (2 * β)) * (klDiv ρ.1 ν).toReal) = (klDiv ρ.1 ν).toReal := by
      field_simp [hβ.ne']
    linarith
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp) h_G_int h_expG_int
  have hexp_le : Real.exp (2 * β * randomDesignTermT1 β P π γ ρ.1
      (fun i ↦ (s i).1) (fun i ↦ (s i).2) f) ≤ ∫ s', Real.exp (G (s, s')) ∂μn := by
    rw [← h_int_inner]
    exact (Real.exp_le_exp.mpr (integral_mono_ae h_inner_int h_G_int h_inner_le_G)).trans hj
  rw [randomDesignEnvT1_def]
  exact (Real.le_log_iff_exp_le (integral_exp_pos h_expG_int)).mpr hexp_le

/-- **Exponential MGF bound for $T_1$** (Lemma 3): for $\beta \in (0, n / (576 b^2)]$, the
log-partition envelope `randomDesignEnvT1` dominating $2\beta \sup_\rho T_1(\rho)$ satisfies
$\mathbb{E}[\exp(W_1(Z))] \le 1$. -/
theorem mgf_T1_le_one {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (n : ℝ) / (576 * b ^ 2))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b) :
    ∫ ω, Real.exp (randomDesignEnvT1 β b P π γ f (fun i ↦ Z i ω)) ∂μ ≤ 1 := by
  have hb := pos_of_le_div_mul_sq π P hβ0 hβ hf_bdd
  let ν := π.tilted (fun θ ↦ -(β / 3) * populationRisk P (f θ))
  obtain ⟨hν_prob, _, _, _⟩ := tilted_popRisk_props hβ0 hP_Y π hf_meas hf_bdd
  let g₀ := mixturePredictor f γ
  have hg₀_bdd : ∀ x, |g₀ x| ≤ b := abs_mixturePredictor_le_of_bdd hb.le hf_bdd
  obtain ⟨hG_meas, hG_bdd⟩ := envT1_kernel_props n hn hβ0 hb hP_Y π γ hf_meas hf_bdd
  set μn := Measure.pi fun _ : Fin n ↦ P
  let Eb : Set (Fin n → 𝒳 × ℝ) := {q | ∀ i, |(q i).2| ≤ b}
  let G : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) → ℝ :=
    (Eb ×ˢ Eb).indicator (twoSamplePacBayesSup (2 * β) (β / 9) ν f g₀)
  have h_prod_int : Integrable (fun p ↦ Real.exp (G p)) (μn.prod μn) :=
    integrable_exp_of_abs_le hG_meas.aemeasurable hG_bdd
  have h_cond : 16 * b ^ 2 * (2 * β) ^ 2 ≤ (n : ℝ) * (β / 9) := by
    have h1 : β * (576 * b ^ 2) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hβ
    nlinarith [sq_nonneg b]
  have h_mem_swap (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      coordSwap ε p ∈ Eb ×ˢ Eb ↔ p ∈ Eb ×ˢ Eb := by
    have h_fwd (q : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (hq : q ∈ Eb ×ˢ Eb) :
        coordSwap ε q ∈ Eb ×ˢ Eb :=
      ⟨fun i ↦ by cases h : ε i <;> simp [h, hq.1 i, hq.2 i],
       fun i ↦ by cases h : ε i <;> simp [h, hq.1 i, hq.2 i]⟩
    exact ⟨fun h ↦ by simpa [coordSwap_involutive] using h_fwd (coordSwap ε p) h, h_fwd p⟩
  have h_avg_le (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, Real.exp (G (coordSwap ε p)) ≤ 1 := by
    by_cases hp : p ∈ Eb ×ˢ Eb
    · have hsum : (∑ ε : Fin n → Bool, Real.exp (G (coordSwap ε p))) =
          ∑ ε : Fin n → Bool,
            Real.exp (twoSamplePacBayesSup (2 * β) (β / 9) ν f g₀ (coordSwap ε p)) :=
        Finset.sum_congr rfl fun ε _ ↦ by
          dsimp only [G]; rw [Set.indicator_of_mem ((h_mem_swap ε p).mpr hp)]
      rw [hsum]
      exact twoSamplePacBayesSup_swap_mgf_le_one hn (by positivity) (by positivity) hb.le
        h_cond ν (f := f) (fun x ↦ hf_meas.comp (measurable_id.prodMk measurable_const)) hf_bdd
        hg₀_bdd p hp.1 hp.2
    · have hsum : (∑ ε : Fin n → Bool, Real.exp (G (coordSwap ε p))) = 2 ^ n := by
        calc ∑ ε : Fin n → Bool, Real.exp (G (coordSwap ε p))
            = ∑ _ε : Fin n → Bool, (1 : ℝ) := Finset.sum_congr rfl fun ε _ ↦ by
                dsimp only [G]
                rw [Set.indicator_of_notMem (fun h ↦ hp ((h_mem_swap ε p).mp h)), Real.exp_zero]
          _ = 2 ^ n := by simp
      rw [hsum]; field_simp; norm_num
  have h_env_meas :=
    (measurable_and_bounded_randomDesignEnvT1 n hn hβ0 hb hP_Y π γ hf_meas hf_bdd).1
  change ∫ ω, ((fun s ↦ Real.exp (randomDesignEnvT1 β b P π γ f s)) ∘ fun ω i ↦ Z i ω) ω ∂μ ≤ 1
  rw [(hZ_indep.hasLaw_pi hZ_law).integral_comp h_env_meas.exp.aestronglyMeasurable]
  have h_exp_env (s : Fin n → 𝒳 × ℝ) :
      Real.exp (randomDesignEnvT1 β b P π γ f s) = ∫ s', Real.exp (G (s, s')) ∂μn := by
    rw [randomDesignEnvT1_def]
    exact Real.exp_log (integral_exp_pos (integrable_exp_of_abs_le
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable fun s' ↦ hG_bdd (s, s')))
  simp_rw [h_exp_env]
  rw [← integral_prod _ h_prod_int, integral_eq_avg_coordSwap P h_prod_int]
  exact (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
      (measurePreserving_coordSwap P ε).hasLaw.integrable_comp h_prod_int).const_mul _)
    (integrable_const 1) h_avg_le).trans_eq (by simp)

/-- Complement tail bound for $\sup_\rho T_1(\rho)$ in `ENNReal`. -/
theorem compl_bounding_T1_le {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (n : ℝ) / (576 * b ^ 2))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | randomDesignSupT1 β P π γ (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f ≤
      Real.log (3 / δ) / (2 * β)}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
  have hb := pos_of_le_div_mul_sq π P hβ0 hβ hf_bdd
  obtain ⟨hW_meas, hW_bdd⟩ :=
    measurable_and_bounded_randomDesignEnvT1 n hn hβ0 hb hP_Y π γ hf_meas hf_bdd
  exact prob_sup_compl_le_of_env_mgf hβ0 hδ0 hZ_indep hZ_law hW_meas hW_bdd
    (mgf_T1_le_one hn hβ0 hβ hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd)
    (E := {s : Fin n → 𝒳 × ℝ | ∀ i, |(s i).2| ≤ b})
    (ae_forall_abs_snd_le_Z hP_Y hZ_law)
    fun _ hs ↦ two_mul_randomDesignSupT1_le_env hn hβ0 hb hP_Y π γ hf_meas hf_bdd hs

/-- **Lemma 3**: for any $\beta \in (0, n / (576 b^2)]$ and
$\delta \in (0, 1)$, with probability at least $1 - \delta / 3$,
$\sup_{\rho \in \mathcal{P}(\Theta)} T_1(\rho) \le \frac{\log(3 / \delta)}{2\beta}$. -/
theorem bounding_T1_prob {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ (n : ℝ) / (576 * b ^ 2))
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ / 3) ≤ μ {ω |
      randomDesignSupT1 β P π γ (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f ≤
        Real.log (3 / δ) / (2 * β)} :=
  ofReal_one_sub_le_of_compl_le (by positivity) (by linarith)
    (compl_bounding_T1_le hn hβ0 hβ hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd hδ0)

end Lemma3

end Papers.arxiv_2306_17151
