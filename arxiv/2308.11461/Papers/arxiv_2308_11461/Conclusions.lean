module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11461.RelativeOptimalityGap

import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Tightness Remarks and Equal-Means Dichotomy (Section 6)

This module formalizes the mathematical tightness remarks in Section 6 (*Conclusions*) of Puck te
Rietmole and Marc Uetz, *Sequencing Stochastic Jobs with a Single Sample* (`arXiv:2308.11461v1`),
inside `namespace Papers.«arxiv-2308.11461»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».continuousWouterInstance`,
  `Papers.«arxiv-2308.11461».hasDensity_continuousWouterInstance`,
  `Papers.«arxiv-2308.11461».rog_continuousWouterInstance_SAM`,
  `Papers.«arxiv-2308.11461».not_algLe_hasDensity_SAM_RND`: continuous uniform-mixture variant of
  Example 2.2 satisfying `HasDensity`, proving $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1/M \to 1$ as
  $M \to \infty$ and $\neg (\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND})$ even restricted to
  continuous-density instances.
* `Papers.«arxiv-2308.11461».cost_eq_optCost_of_const_w_of_const_expectedProcTime`,
  `Papers.«arxiv-2308.11461».optCost_eq_maxCost_of_const_w_of_const_expectedProcTime`: when both job
  weights and expected processing times are constant across jobs, all static policies yield the same
  expected cost ($L_I = H_I = \mathrm{cost}_I(\Pi)$).
* `Papers.«arxiv-2308.11461».equalMeanWouterInstance`,
  `Papers.«arxiv-2308.11461».expectedProcTime_equalMeanWouterInstance`,
  `Papers.«arxiv-2308.11461».rog_equalMeanWouterInstance_SAM`,
  `Papers.«arxiv-2308.11461».not_algLe_equalMean_SAM_RND`: equal-mean arbitrary-weight
  counterexample obtained by exchanging the roles of weights and expected processing times in
  Example 2.2, yielding $\mathbb{E}[P_j] = 1$ for all jobs,
  $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1/M \to 1$, and
  $\neg (\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND})$ over equal-mean instances.

## Source correspondence

* Section 6 (`OneSample.tex`, lines 547–553): continuous variant of Example 2.2 and the dichotomy
  for instances with identical expected processing times (constant cost under unit weights vs.
  Example 2.2 duality under arbitrary weights).
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2308_11461

/-! ### Part 1: Continuous Density Tweak of Example 2.2 (Section 6) -/

/-- Continuous probability density for job `j` in the continuous variant of Example 2.2:
uniform on `(δ, 2δ]` for `j < n - 1`, and a `(1 - 1/M, 1/M)` mixture of uniform densities on
`(0, δ]` and `(M^2, M^2 + δ]` for `j = n - 1`. -/
private noncomputable def continuousWouterDensity (n : ℕ) (M δ : ℝ) (j : Fin n) (x : ℝ) : ℝ :=
  if (j : ℕ) < n - 1 then
    TauCeti.Probability.uniformPDFReal δ (2 * δ) x
  else
    (1 - 1 / M) * TauCeti.Probability.uniformPDFReal 0 δ x +
      (1 / M) * TauCeti.Probability.uniformPDFReal (M ^ 2) (M ^ 2 + δ) x

private theorem continuousWouterDensity_nonneg (n : ℕ) {M δ : ℝ} (hM : 1 < M)
    (hδ : 0 < δ) (j : Fin n) (x : ℝ) : 0 ≤ continuousWouterDensity n M δ j x := by
  have uNonneg : ∀ a b t : ℝ, a < b → 0 ≤ TauCeti.Probability.uniformPDFReal a b t :=
    fun a b t hab ↦ by
      by_cases ht : t ∈ Set.Ioc a b
      · rw [TauCeti.Probability.uniformPDFReal_of_mem ht]
        exact inv_nonneg.mpr (sub_nonneg.mpr hab.le)
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]
  unfold continuousWouterDensity
  split_ifs
  · exact uNonneg δ (2 * δ) x (by linarith)
  · have hM1 : 0 ≤ 1 - 1 / M := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le)
    exact add_nonneg (mul_nonneg hM1 (uNonneg 0 δ x hδ))
      (mul_nonneg (by positivity) (uNonneg (M ^ 2) (M ^ 2 + δ) x (by linarith)))

private theorem continuousWouterDensity_neg (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) (j : Fin n)
    {x : ℝ} (hx : x < 0) : continuousWouterDensity n M δ j x = 0 := by
  have uNeg : ∀ a b : ℝ, 0 ≤ a → TauCeti.Probability.uniformPDFReal a b x = 0 := fun a b ha ↦
    TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦ by linarith [h.1]
  unfold continuousWouterDensity
  split_ifs
  · exact uNeg δ (2 * δ) hδ.le
  · rw [uNeg 0 δ le_rfl, uNeg (M ^ 2) (M ^ 2 + δ) (sq_nonneg M), mul_zero, mul_zero, add_zero]

/-- Continuous uniform-mixture variant `continuousWouterInstance` of Example 2.2: unit weights
$w_j = 1$, $n - 1$ jobs uniformly distributed on $(\delta, 2\delta]$, and job $n - 1$ distributed as
$(1 - 1/M)\,\mathrm{Unif}(0, \delta) + (1/M)\,\mathrm{Unif}(M^2, M^2 + \delta)$. -/
noncomputable def continuousWouterInstance (n : ℕ) (_hn : 2 ≤ n) (M δ : ℝ) (hM : 1 < M)
    (hδ : 0 < δ) : Instance n where
  w _ := 1
  P j :=
    if (j : ℕ) < n - 1 then
      TauCeti.Probability.uniformMeasure δ (2 * δ)
    else
      ENNReal.ofReal (1 - 1 / M) • TauCeti.Probability.uniformMeasure 0 δ +
        ENNReal.ofReal (1 / M) • TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ)
  w_pos _ := zero_lt_one
  isProb j := by
    split_ifs
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith : δ < 2 * δ)
    · have hp1 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hδ
      have hp2 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
        (by linarith : M ^ 2 < M ^ 2 + δ)
      refine ⟨?_⟩
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le))
        (by positivity)]
      simp
  P_nonneg j := by
    have uIio : ∀ a b : ℝ, 0 ≤ a → TauCeti.Probability.uniformMeasure a b (Set.Iio (0 : ℝ)) = 0 :=
      fun a b ha ↦ by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioc a b = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false]; rintro ⟨h1, h2, _⟩; linarith
        rw [hdisj, measure_empty, mul_zero]
    split_ifs
    · exact uIio δ (2 * δ) hδ.le
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        uIio 0 δ le_rfl, uIio (M ^ 2) (M ^ 2 + δ) (sq_nonneg M), mul_zero, add_zero]
  mean_integrable j := by
    split_ifs
    · exact TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
    · exact ((TauCeti.Probability.integrable_uniformMeasure
          continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofReal_lt_top.ne).add_measure
        ((TauCeti.Probability.integrable_uniformMeasure
          continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofReal_lt_top.ne)
  mean_pos j := by
    split_ifs
    · rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith : δ < 2 * δ)]
      linarith
    · have hint1 : Integrable (fun x : ℝ ↦ x)
          (ENNReal.ofReal (1 - 1 / M) • TauCeti.Probability.uniformMeasure 0 δ) :=
        (TauCeti.Probability.integrable_uniformMeasure
          continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofReal_lt_top.ne
      have hint2 : Integrable (fun x : ℝ ↦ x)
          (ENNReal.ofReal (1 / M) • TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ)) :=
        (TauCeti.Probability.integrable_uniformMeasure
          continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofReal_lt_top.ne
      rw [integral_add_measure hint1 hint2,
        integral_smul_measure, integral_smul_measure,
        TauCeti.Probability.integral_id_uniformMeasure hδ,
        TauCeti.Probability.integral_id_uniformMeasure (by linarith : M ^ 2 < M ^ 2 + δ),
        smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le)),
        ENNReal.toReal_ofReal (by positivity)]
      have hval : (1 - 1 / M) * ((0 + δ) / 2) + (1 / M) * ((M ^ 2 + (M ^ 2 + δ)) / 2) =
          M + δ / 2 := by
        have hM0 : M ≠ 0 := by linarith
        field_simp; ring
      rw [hval]
      linarith

@[simp]
theorem continuousWouterInstance_w (n : ℕ) (hn : 2 ≤ n) (M δ : ℝ) (hM : 1 < M) (hδ : 0 < δ)
    (j : Fin n) : (continuousWouterInstance n hn M δ hM hδ).w j = 1 := by
  rfl

/-- `continuousWouterInstance` admits Lebesgue probability densities on $[0, \infty)$. -/
theorem hasDensity_continuousWouterInstance (n : ℕ) (hn : 2 ≤ n) (M δ : ℝ) (hM : 1 < M)
    (hδ : 0 < δ) :
    ∃ f : Fin n → ℝ → ℝ, HasDensity (continuousWouterInstance n hn M δ hM hδ) f := by
  refine ⟨continuousWouterDensity n M δ,
    continuousWouterDensity_nonneg n hM hδ,
    fun j x hx ↦ continuousWouterDensity_neg n hδ M j hx,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · unfold continuousWouterDensity
    split_ifs
    · exact TauCeti.Probability.measurable_uniformPDFReal.aemeasurable
    · exact ((TauCeti.Probability.measurable_uniformPDFReal.const_mul _).add
        (TauCeti.Probability.measurable_uniformPDFReal.const_mul _)).aemeasurable
  · have hM1 : 0 ≤ 1 - 1 / M := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le)
    have hM2 : (0 : ℝ) ≤ 1 / M := by positivity
    have uNonneg : ∀ a b t : ℝ, a < b → 0 ≤ TauCeti.Probability.uniformPDFReal a b t :=
      fun a b t hab ↦ by
        by_cases ht : t ∈ Set.Ioc a b
        · rw [TauCeti.Probability.uniformPDFReal_of_mem ht]
          exact inv_nonneg.mpr (sub_nonneg.mpr hab.le)
        · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]
    change (if (j : ℕ) < n - 1 then TauCeti.Probability.uniformMeasure δ (2 * δ)
      else ENNReal.ofReal (1 - 1 / M) • TauCeti.Probability.uniformMeasure 0 δ +
        ENNReal.ofReal (1 / M) • TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (continuousWouterDensity n M δ j x))
    unfold continuousWouterDensity
    split_ifs
    · rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    · have hdens : (fun x : ℝ ↦ ENNReal.ofReal
          ((1 - 1 / M) * TauCeti.Probability.uniformPDFReal 0 δ x +
            (1 / M) * TauCeti.Probability.uniformPDFReal (M ^ 2) (M ^ 2 + δ) x)) =
          (ENNReal.ofReal (1 - 1 / M) •
            fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 δ x)) +
          (ENNReal.ofReal (1 / M) •
            fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (M ^ 2) (M ^ 2 + δ) x)) := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ENNReal.ofReal_add (mul_nonneg hM1 (uNonneg 0 δ x hδ))
            (mul_nonneg hM2 (uNonneg (M ^ 2) (M ^ 2 + δ) x (by linarith))),
          ENNReal.ofReal_mul hM1, ENNReal.ofReal_mul hM2]
      rw [hdens, withDensity_add_left
          (TauCeti.Probability.measurable_uniformPDFReal.ennreal_ofReal.const_smul _),
        withDensity_smul _ TauCeti.Probability.measurable_uniformPDFReal.ennreal_ofReal,
        withDensity_smul _ TauCeti.Probability.measurable_uniformPDFReal.ennreal_ofReal,
        TauCeti.Probability.uniformMeasure_eq_withDensity,
        TauCeti.Probability.uniformMeasure_eq_withDensity]
      simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]

/-- Expected processing time of each early job $j < n - 1$ in `continuousWouterInstance`. -/
theorem expectedProcTime_continuousWouterInstance_lt {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ} (hM : 1 < M)
    (hδ : 0 < δ) {j : Fin n} (hj : (j : ℕ) < n - 1) :
    (continuousWouterInstance n hn M δ hM hδ).expectedProcTime j = 3 / 2 * δ := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂(if (j : ℕ) < n - 1 then TauCeti.Probability.uniformMeasure δ (2 * δ)
    else _) = _
  rw [ite_eq_left hj, TauCeti.Probability.integral_id_uniformMeasure (by linarith : δ < 2 * δ)]
  ring

/-- Expected processing time of the last job $n - 1$ in `continuousWouterInstance`. -/
theorem expectedProcTime_continuousWouterInstance_last {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ} (hM : 1 < M)
    (hδ : 0 < δ) :
    (continuousWouterInstance n hn M δ hM hδ).expectedProcTime ⟨n - 1, by omega⟩ = M + δ / 2 := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂(if ((⟨n - 1, by omega⟩ : Fin n) : ℕ) < n - 1
    then TauCeti.Probability.uniformMeasure δ (2 * δ)
    else ENNReal.ofReal (1 - 1 / M) • TauCeti.Probability.uniformMeasure 0 δ +
      ENNReal.ofReal (1 / M) • TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ)) = _
  have hint1 : Integrable (fun x : ℝ ↦ x)
      (ENNReal.ofReal (1 - 1 / M) • TauCeti.Probability.uniformMeasure 0 δ) :=
    (TauCeti.Probability.integrable_uniformMeasure
      continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofReal_lt_top.ne
  have hint2 : Integrable (fun x : ℝ ↦ x)
      (ENNReal.ofReal (1 / M) • TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ)) :=
    (TauCeti.Probability.integrable_uniformMeasure
      continuous_id.integrableOn_Ioc).smul_measure ENNReal.ofReal_lt_top.ne
  rw [ite_eq_right (by simp), integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure,
    TauCeti.Probability.integral_id_uniformMeasure hδ,
    TauCeti.Probability.integral_id_uniformMeasure (by linarith : M ^ 2 < M ^ 2 + δ),
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le)),
    ENNReal.toReal_ofReal (by positivity)]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

private theorem antitone_continuousWouterInstance {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ} (hM : 1 < M)
    (hδ : 0 < δ) (hδM : δ < M) :
    Antitone (fun j : Fin n ↦
      (continuousWouterInstance n hn M δ hM hδ).w j /
        (continuousWouterInstance n hn M δ hM hδ).expectedProcTime j) := by
  intro a b hab
  dsimp only
  simp only [Fin.le_def] at hab
  by_cases ha : (a : ℕ) < n - 1 <;> by_cases hb : (b : ℕ) < n - 1
  · rw [continuousWouterInstance_w, continuousWouterInstance_w,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ ha,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hb]
  · have hb_eq : b = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hb_eq, continuousWouterInstance_w, continuousWouterInstance_w,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ ha,
      expectedProcTime_continuousWouterInstance_last hn hM hδ]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · omega
  · have hab_eq : a = b := Fin.ext (by omega)
    rw [hab_eq]

/-- Exact pairwise ordering probability $\mathbb{P}[\mathrm{SAM} : j \to n - 1] = 1/M$ for any
early job $j < n - 1$ against the last job in `continuousWouterInstance` when
$2\delta < M^2$. -/
theorem probOrder_SAM_continuousWouterInstance_lt_last {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ}
    (hM : 1 < M) (hδ : 0 < δ) (hsep : 2 * δ < M ^ 2) {j : Fin n} (hj : (j : ℕ) < n - 1) :
    SAM.probOrder (continuousWouterInstance n hn M δ hM hδ) j ⟨n - 1, by omega⟩ = 1 / M := by
  let I := continuousWouterInstance n hn M δ hM hδ
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hne : j ≠ j₀ := Fin.ne_of_val_ne (by simp [j₀]; omega)
  rcases hasDensity_continuousWouterInstance n hn M δ hM hδ with ⟨f, hf⟩
  have := nullSingletonClass_of_hasDensity hf j
  have hprob0 := I.isProb j
  have hprob1 := I.isProb j₀
  rw [probOrder_SAM_eq_prod_le_real I hne]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w j₀}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.div_const _) (measurable_snd.div_const _)
  have hPj : I.P j = TauCeti.Probability.uniformMeasure δ (2 * δ) := by
    change (if (j : ℕ) < n - 1 then TauCeti.Probability.uniformMeasure δ (2 * δ) else _) = _
    exact ite_eq_left hj
  have hPj₀ : I.P j₀ = ENNReal.ofReal (1 - 1 / M) • TauCeti.Probability.uniformMeasure 0 δ +
      ENNReal.ofReal (1 / M) • TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ) := by
    change (if (j₀ : ℕ) < n - 1 then TauCeti.Probability.uniformMeasure δ (2 * δ) else _) = _
    exact ite_eq_right (by simp [j₀])
  have hp_left := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hδ
  have hp_right := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith : M ^ 2 < M ^ 2 + δ)
  have hp_mid := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith : δ < 2 * δ)
  have hslice_ae : ∀ᵐ x : ℝ ∂(I.P j), I.P j₀ (Prod.mk x ⁻¹' S) = ENNReal.ofReal (1 / M) := by
    rw [hPj]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    have h1 : TauCeti.Probability.uniformMeasure 0 δ (Prod.mk x ⁻¹' S) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_)
        (ae_iff.mp (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := δ)))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, continuousWouterInstance_w, div_one,
        Set.mem_Ioc, not_and] at hy ⊢
      intro _
      linarith [hx.1]
    have h2 : TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ) (Prod.mk x ⁻¹' S) = 1 := by
      have hcompl :
          TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ) ((Prod.mk x ⁻¹' S)ᶜ) = 0 := by
        refine measure_mono_null (fun y hy ↦ ?_)
          (ae_iff.mp
            (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := M ^ 2) (b := M ^ 2 + δ)))
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, S, I,
          continuousWouterInstance_w, div_one, not_le, Set.mem_Ioc, not_and]
          at hy ⊢
        intro hy1
        linarith [hx.2]
      have huniv := measure_compl (s := Prod.mk x ⁻¹' S)
        (hS.preimage (measurable_prodMk_left (x := x)))
        (measure_ne_top (TauCeti.Probability.uniformMeasure (M ^ 2) (M ^ 2 + δ)) _)
      rw [hcompl, measure_univ] at huniv
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp huniv.symm)
    rw [hPj₀]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2,
      mul_zero, mul_one, zero_add]
  rw [measureReal_def, Measure.prod_apply hS, lintegral_congr_ae hslice_ae, lintegral_const,
    measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity)]

private lemma sum_upperTri_last_eq_mul {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → ℝ) (c : ℝ)
    (hlast : ∀ j : Fin n, (j : ℕ) < n - 1 → F j ⟨n - 1, by omega⟩ = c)
    (hzero : ∀ j k : Fin n, j < k → (k : ℕ) < n - 1 → F j k = 0) :
    (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k), F j k) =
      ((n : ℝ) - 1) * c := by
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hrow : ∀ j : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k), F j k) =
        if (j : ℕ) < n - 1 then c else 0 := fun j ↦ by
    by_cases hj : (j : ℕ) < n - 1
    · rw [ite_eq_left hj]
      have hj₀_mem : j₀ ∈ Finset.univ.filter (fun k : Fin n ↦ j < k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀, Fin.lt_def]; exact hj
      rw [← Finset.add_sum_erase _ _ hj₀_mem]
      have hz : ∑ k ∈ (Finset.univ.filter (fun k : Fin n ↦ j < k)).erase j₀, F j k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        have hlt : (k : ℕ) < n - 1 := by
          have : (k : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          omega
        exact hzero j k hjk hlt
      rw [hlast j hj, hz, add_zero]
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hjk : j < k := (Finset.mem_filter.mp hk).2
      simp only [Fin.lt_def] at hjk
      have hk_lt := k.isLt
      omega
  simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1)).card = n - 1 := by
    have hset : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) = Finset.Iio j₀ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, j₀,
        Fin.lt_def]
    rw [hset, Fin.card_Iio]
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]

/-- Exact worst-case swap span $H_I - L_I = (n - 1)(M - \delta)$ in `continuousWouterInstance`
for $0 < \delta < M$. -/
theorem maxCost_sub_optCost_continuousWouterInstance {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ}
    (hM : 1 < M) (hδ : 0 < δ) (hδM : δ < M) :
    maxCost (continuousWouterInstance n hn M δ hM hδ) -
        optCost (continuousWouterInstance n hn M δ hM hδ) =
      ((n : ℝ) - 1) * (M - δ) := by
  let I := continuousWouterInstance n hn M δ hM hδ
  rw [maxCost_sub_optCost_of_antitone_ratio I (antitone_continuousWouterInstance hn hM hδ hδM)]
  refine sum_upperTri_last_eq_mul hn _ (M - δ) (fun j hj ↦ ?_) (fun j k hjk hk ↦ ?_)
  · simp only [I, continuousWouterInstance_w, one_mul,
      expectedProcTime_continuousWouterInstance_last hn hM hδ,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hj]
    ring
  · have hj : (j : ℕ) < n - 1 := Nat.lt_trans hjk hk
    simp only [I, continuousWouterInstance_w, one_mul,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hk,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hj, sub_self]

/-- Exact excess cost $\mathrm{cost}_I(\mathrm{SAM}) - L_I = (n - 1)(1 - 1/M)(M - \delta)$ in
`continuousWouterInstance` for $0 < \delta < M$ and $2\delta < M^2$. -/
theorem cost_SAM_sub_optCost_continuousWouterInstance {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ}
    (hM : 1 < M) (hδ : 0 < δ) (hsep : 2 * δ < M ^ 2) (hδM : δ < M) :
    cost (continuousWouterInstance n hn M δ hM hδ) SAM -
        optCost (continuousWouterInstance n hn M δ hM hδ) =
      ((n : ℝ) - 1) * (1 - 1 / M) * (M - δ) := by
  let I := continuousWouterInstance n hn M δ hM hδ
  rw [cost_sub_optCost_of_antitone_ratio I SAM (antitone_continuousWouterInstance hn hM hδ hδM),
    mul_assoc]
  refine sum_upperTri_last_eq_mul hn _ ((1 - 1 / M) * (M - δ))
    (fun j hj ↦ ?_) (fun j k hjk hk ↦ ?_)
  · have hne : j ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hp := probOrder_SAM_continuousWouterInstance_lt_last hn hM hδ hsep hj
    have hsum := SAM.probOrder_add_probOrder_eq_one I hne
    have hp' : SAM.probOrder I ⟨n - 1, by omega⟩ j = 1 - 1 / M := by linarith
    dsimp only [I] at hp' ⊢
    rw [hp', continuousWouterInstance_w, continuousWouterInstance_w, one_mul, one_mul,
      expectedProcTime_continuousWouterInstance_last hn hM hδ,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hj]
    ring
  · have hj : (j : ℕ) < n - 1 := Nat.lt_trans hjk hk
    simp only [I, continuousWouterInstance_w, one_mul,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hk,
      expectedProcTime_continuousWouterInstance_lt hn hM hδ hj, sub_self, mul_zero]

/-- Exact relative optimality gap $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1/M$ on the continuous
variant `continuousWouterInstance` of Example 2.2 (with `HasDensity`) for $0 < \delta < M$ and
$2\delta < M^2$. -/
theorem rog_continuousWouterInstance_SAM {n : ℕ} (hn : 2 ≤ n) {M δ : ℝ} (hM : 1 < M)
    (hδ : 0 < δ) (hsep : 2 * δ < M ^ 2) (hδM : δ < M) :
    rog (continuousWouterInstance n hn M δ hM hδ) SAM = 1 - 1 / M := by
  let I := continuousWouterInstance n hn M δ hM hδ
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : ((n : ℝ) - 1) * (M - δ) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [rog_def, cost_SAM_sub_optCost_continuousWouterInstance hn hM hδ hsep hδM,
    maxCost_sub_optCost_continuousWouterInstance hn hM hδ hδM]
  have hrew : ((n : ℝ) - 1) * (1 - 1 / M) * (M - δ) =
      (1 - 1 / M) * (((n : ℝ) - 1) * (M - δ)) := by ring
  rw [hrew, mul_div_cancel_right₀ _ hne]

/-- As $M \to \infty$ (with fixed $\delta = 1$), the continuous variant `continuousWouterInstance`
drives $\mathrm{rog}_I(\mathrm{SAM})$ to $1$. -/
theorem tendsto_rog_continuousWouterInstance_SAM_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun M : ℝ ↦
        if h : 1 < M then rog (continuousWouterInstance n hn M 1 h zero_lt_one) SAM else 0)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun M : ℝ ↦ M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun M : ℝ ↦ 1 - M⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with M hM
  have hM1 : 1 < M := by linarith
  have hsep : 2 * (1 : ℝ) < M ^ 2 := by nlinarith
  rw [dite_eq_left hM1, rog_continuousWouterInstance_SAM hn hM1 zero_lt_one hsep hM1, one_div]

/-- Even when restricted to continuous-density instances (`∃ f, HasDensity I f`), algorithm
$\mathrm{SAM}$ does not dominate $\mathrm{RND}$: $\neg (\mathrm{SAM} \le_{\mathcal{I}}
\mathrm{RND})$. -/
theorem not_algLe_hasDensity_SAM_RND {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlgLe {I : Instance n | ∃ f : Fin n → ℝ → ℝ, HasDensity I f} SAM RND := by
  intro hle
  rw [algLe_iff] at hle
  let I := continuousWouterInstance n hn 3 1 (by norm_num) zero_lt_one
  have hrog : rog I SAM = 2 / 3 := by
    rw [rog_continuousWouterInstance_SAM hn (by norm_num) zero_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hlt : optCost I < maxCost I := by
    rw [← sub_pos, maxCost_sub_optCost_continuousWouterInstance hn (by norm_num) zero_lt_one
      (by norm_num)]
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) (by norm_num)
  have hRND := rog_RND I hlt
  have hcost : cost I RND < cost I SAM := by
    have hdiff := sub_pos.mpr hlt
    have hr : rog I RND < rog I SAM := by rw [hrog, hRND]; norm_num
    rw [rog_def, rog_def, div_lt_div_iff_of_pos_right hdiff] at hr
    linarith
  have hmem : I ∈ {J : Instance n | ∃ f : Fin n → ℝ → ℝ, HasDensity J f} :=
    hasDensity_continuousWouterInstance n hn 3 1 (by norm_num) zero_lt_one
  have hle' := hle I hmem
  linarith

/-! ### Part 2: Equal-Means Dichotomy (Section 6) -/

/-- When both job weights $w_j = w_0$ and expected processing times $\mathbb{E}[P_j] = E_0$ are
constant across all jobs, $L_I = H_I$. -/
theorem optCost_eq_maxCost_of_const_w_of_const_expectedProcTime {n : ℕ} (I : Instance n)
    {w₀ E₀ : ℝ} (hw : ∀ j, I.w j = w₀) (hE : ∀ j, I.expectedProcTime j = E₀) :
    optCost I = maxCost I := by
  have hanti : Antitone (fun j ↦ I.w j / I.expectedProcTime j) := fun a b _ ↦ by
    dsimp only
    rw [hw a, hw b, hE a, hE b]
  have hsub : maxCost I - optCost I = 0 := by
    rw [maxCost_sub_optCost_of_antitone_ratio I hanti]
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hw j, hw k, hE j, hE k, sub_self]
  linarith

/-- When both job weights $w_j = w_0$ and expected processing times $\mathbb{E}[P_j] = E_0$ are
constant across all jobs, every static scheduling policy $A$ achieves the exact optimal expected
cost $L_I$. -/
theorem cost_eq_optCost_of_const_w_of_const_expectedProcTime {n : ℕ} (I : Instance n)
    (A : Algorithm n) {w₀ E₀ : ℝ} (hw : ∀ j, I.w j = w₀) (hE : ∀ j, I.expectedProcTime j = E₀) :
    cost I A = optCost I := by
  have h1 := optCost_le_cost I A
  have h2 := cost_le_maxCost I A
  have h3 := optCost_eq_maxCost_of_const_w_of_const_expectedProcTime I hw hE
  linarith

/-- Equal-mean arbitrary-weight dual `equalMeanWouterInstance` of Example 2.2: $n - 1$ jobs have
weight $M > 1$ and deterministic processing time $1$, and job $n - 1$ has weight $1$ and
two-point processing time $0$ (probability $1 - 1/M$) or $M$ (probability $1/M$), so
$\mathbb{E}[P_j] = 1$ for every job $j$. -/
noncomputable def equalMeanWouterInstance (n : ℕ) (_hn : 2 ≤ n) (M : ℝ) (hM : 1 < M) :
    Instance n where
  w j := if (j : ℕ) < n - 1 then M else 1
  P j := if (j : ℕ) < n - 1 then Measure.dirac 1 else twoPointMeasure (1 / M) 0 M
  w_pos j := by
    split_ifs
    · linarith
    · exact zero_lt_one
  isProb j := by
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_twoPointMeasure (by positivity)
        ((div_le_one (by linarith)).mpr hM.le) 0 M
  P_nonneg j := by
    split_ifs
    · have hnot : (1 : ℝ) ∉ Set.Iio (0 : ℝ) := not_lt.mpr zero_le_one
      rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem hnot]
    · have h0 : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := not_lt.mpr le_rfl
      have hM0 : M ∉ Set.Iio (0 : ℝ) := not_lt.mpr (by linarith)
      rw [twoPointMeasure_apply, Measure.dirac_apply' _ measurableSet_Iio,
        Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem h0,
        Set.indicator_of_notMem hM0, mul_zero, mul_zero, add_zero]
  mean_integrable j := by
    split_ifs
    · exact integrable_dirac (by simp)
    · exact integrable_twoPointMeasure (1 / M) 0 M id
  mean_pos j := by
    split_ifs
    · rw [integral_dirac]; exact zero_lt_one
    · rw [integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
      have hM0 : M ≠ 0 := by linarith
      have hval : (1 - 1 / M) * 0 + 1 / M * M = 1 := by field_simp; ring
      rw [hval]
      exact zero_lt_one

/-- Every job in `equalMeanWouterInstance` has expected processing time $\mathbb{E}[P_j] = 1$. -/
theorem expectedProcTime_equalMeanWouterInstance {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M)
    (j : Fin n) : (equalMeanWouterInstance n hn M hM).expectedProcTime j = 1 := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂(if (j : ℕ) < n - 1 then Measure.dirac 1 else twoPointMeasure (1 / M) 0 M) =
    1
  by_cases hj : (j : ℕ) < n - 1
  · rw [ite_eq_left hj, integral_dirac]
  · rw [ite_eq_right hj, integral_twoPointMeasure (by positivity)
      ((div_le_one (by linarith)).mpr hM.le)]
    have hM0 : M ≠ 0 := by linarith
    field_simp; ring

private theorem antitone_equalMeanWouterInstance {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M) :
    Antitone (fun j : Fin n ↦
      (equalMeanWouterInstance n hn M hM).w j /
        (equalMeanWouterInstance n hn M hM).expectedProcTime j) := by
  intro a b hab
  dsimp only
  rw [expectedProcTime_equalMeanWouterInstance hn hM a,
    expectedProcTime_equalMeanWouterInstance hn hM b, div_one, div_one]
  simp only [Fin.le_def] at hab
  change (if (b : ℕ) < n - 1 then M else 1) ≤ (if (a : ℕ) < n - 1 then M else 1)
  by_cases ha : (a : ℕ) < n - 1 <;> by_cases hb : (b : ℕ) < n - 1
  · rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_left ha, ite_eq_right hb]; exact hM.le
  · omega
  · rw [ite_eq_right ha, ite_eq_right hb]

/-- Exact pairwise ordering probability $\mathbb{P}[\mathrm{SAM} : j \to n - 1] = 1/M$ for any
job $j < n - 1$ against job $n - 1$ in `equalMeanWouterInstance`. -/
theorem probOrder_SAM_equalMeanWouterInstance_lt_last {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M)
    {j : Fin n} (hj : (j : ℕ) < n - 1) :
    SAM.probOrder (equalMeanWouterInstance n hn M hM) j ⟨n - 1, by omega⟩ = 1 / M := by
  let I := equalMeanWouterInstance n hn M hM
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hne : j ≠ j₀ := Fin.ne_of_val_ne (by simp [j₀]; omega)
  have hprob_j₀ := I.isProb j₀
  have hPj : I.P j = Measure.dirac 1 := by
    change (if (j : ℕ) < n - 1 then Measure.dirac 1 else twoPointMeasure (1 / M) 0 M) = _
    exact ite_eq_left hj
  have hPj₀ : I.P j₀ = twoPointMeasure (1 / M) 0 M := by
    change (if (j₀ : ℕ) < n - 1 then Measure.dirac 1 else twoPointMeasure (1 / M) 0 M) = _
    exact ite_eq_right (by simp [j₀])
  have hwj : I.w j = M := by
    change (if (j : ℕ) < n - 1 then M else 1) = M
    exact ite_eq_left hj
  have hwj₀ : I.w j₀ = 1 := by
    change (if (j₀ : ℕ) < n - 1 then M else 1) = 1
    exact ite_eq_right (by simp [j₀])
  rw [probOrder_SAM_eq_prod_measure_real I hne, measureReal_def, hPj, Measure.dirac_prod]
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w j₀ ∨ (p.1 / I.w j = p.2 / I.w j₀ ∧ j < j₀)}
  have hS_eq : S = {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w j₀} ∪
      ({p : ℝ × ℝ | p.1 / I.w j = p.2 / I.w j₀} ∩ {p : ℝ × ℝ | j < j₀}) := by
    ext p; simp [S]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact (measurableSet_lt (measurable_fst.div_const _) (measurable_snd.div_const _)).union
      ((measurableSet_eq_fun (measurable_fst.div_const _)
        (measurable_snd.div_const _)).inter (by simp))
  rw [Measure.map_apply (measurable_const.prodMk measurable_id : Measurable (Prod.mk (1 : ℝ))) hS]
  have hpre : Prod.mk (1 : ℝ) ⁻¹' S =ᵐ[I.P j₀] ({M} : Set ℝ) := by
    have hsupp : ∀ᵐ y : ℝ ∂I.P j₀, y = 0 ∨ y = M := by
      rw [ae_iff, hPj₀, twoPointMeasure_apply,
        Measure.dirac_apply' _
          (show MeasurableSet {a : ℝ | ¬(a = 0 ∨ a = M)} from by measurability),
        Measure.dirac_apply' _
          (show MeasurableSet {a : ℝ | ¬(a = 0 ∨ a = M)} from by measurability)]
      have h0 : (0 : ℝ) ∉ {a : ℝ | ¬(a = 0 ∨ a = M)} := by simp
      have hM' : M ∉ {a : ℝ | ¬(a = 0 ∨ a = M)} := by simp
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem hM', mul_zero, mul_zero, add_zero]
    filter_upwards [hsupp] with y hy
    rcases hy with rfl | hyM
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hwj, hwj₀, div_one,
        Set.mem_singleton_iff]
      have hpos : 0 < 1 / M := by positivity
      exact ⟨by rintro (h | ⟨h, _⟩) <;> linarith, fun h ↦ by linarith⟩
    · rw [hyM]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hwj, hwj₀, div_one,
        Set.mem_singleton_iff]
      have hlt : 1 / M < M := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
      exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl hlt⟩
  rw [measure_congr hpre, hPj₀, twoPointMeasure_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h0_not : (0 : ℝ) ∉ ({M} : Set ℝ) := by
    simp only [Set.mem_singleton_iff]; linarith
  have hM_mem : M ∈ ({M} : Set ℝ) := rfl
  rw [Set.indicator_of_notMem h0_not, Set.indicator_of_mem hM_mem, Pi.one_apply, mul_zero,
    mul_one, zero_add, ENNReal.toReal_ofReal (by positivity)]

/-- Exact worst-case swap span $H_I - L_I = (n - 1)(M - 1)$ in `equalMeanWouterInstance`. -/
theorem maxCost_sub_optCost_equalMeanWouterInstance {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M) :
    maxCost (equalMeanWouterInstance n hn M hM) - optCost (equalMeanWouterInstance n hn M hM) =
      ((n : ℝ) - 1) * (M - 1) := by
  let I := equalMeanWouterInstance n hn M hM
  rw [maxCost_sub_optCost_of_antitone_ratio I (antitone_equalMeanWouterInstance hn hM)]
  refine sum_upperTri_last_eq_mul hn _ (M - 1) (fun j hj ↦ ?_) (fun j k hjk hk ↦ ?_)
  · have hwj : I.w j = M := by
      change (if (j : ℕ) < n - 1 then M else 1) = M; exact ite_eq_left hj
    have hwj₀ : I.w ⟨n - 1, by omega⟩ = 1 := by
      change (if ((⟨n - 1, by omega⟩ : Fin n) : ℕ) < n - 1 then M else 1) = 1
      exact ite_eq_right (by simp)
    rw [hwj, hwj₀, expectedProcTime_equalMeanWouterInstance hn hM j,
      expectedProcTime_equalMeanWouterInstance hn hM ⟨n - 1, by omega⟩]
    ring
  · have hj : (j : ℕ) < n - 1 := Nat.lt_trans hjk hk
    have hwj : I.w j = M := by
      change (if (j : ℕ) < n - 1 then M else 1) = M; exact ite_eq_left hj
    have hwk : I.w k = M := by
      change (if (k : ℕ) < n - 1 then M else 1) = M; exact ite_eq_left hk
    rw [hwj, hwk, expectedProcTime_equalMeanWouterInstance hn hM j,
      expectedProcTime_equalMeanWouterInstance hn hM k]
    ring

/-- Exact excess cost $\mathrm{cost}_I(\mathrm{SAM}) - L_I = (n - 1)(1 - 1/M)(M - 1)$ in
`equalMeanWouterInstance`. -/
theorem cost_SAM_sub_optCost_equalMeanWouterInstance {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M) :
    cost (equalMeanWouterInstance n hn M hM) SAM - optCost (equalMeanWouterInstance n hn M hM) =
      ((n : ℝ) - 1) * (1 - 1 / M) * (M - 1) := by
  let I := equalMeanWouterInstance n hn M hM
  rw [cost_sub_optCost_of_antitone_ratio I SAM (antitone_equalMeanWouterInstance hn hM), mul_assoc]
  refine sum_upperTri_last_eq_mul hn _ ((1 - 1 / M) * (M - 1))
    (fun j hj ↦ ?_) (fun j k hjk hk ↦ ?_)
  · have hne : j ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hp := probOrder_SAM_equalMeanWouterInstance_lt_last hn hM hj
    have hsum := SAM.probOrder_add_probOrder_eq_one I hne
    have hp' : SAM.probOrder I ⟨n - 1, by omega⟩ j = 1 - 1 / M := by linarith
    have hwj : I.w j = M := by
      change (if (j : ℕ) < n - 1 then M else 1) = M; exact ite_eq_left hj
    have hwj₀ : I.w ⟨n - 1, by omega⟩ = 1 := by
      change (if ((⟨n - 1, by omega⟩ : Fin n) : ℕ) < n - 1 then M else 1) = 1
      exact ite_eq_right (by simp)
    dsimp only [I] at hp' ⊢
    rw [hp', hwj, hwj₀, expectedProcTime_equalMeanWouterInstance hn hM j,
      expectedProcTime_equalMeanWouterInstance hn hM ⟨n - 1, by omega⟩]
    ring
  · have hj : (j : ℕ) < n - 1 := Nat.lt_trans hjk hk
    have hwj : I.w j = M := by
      change (if (j : ℕ) < n - 1 then M else 1) = M; exact ite_eq_left hj
    have hwk : I.w k = M := by
      change (if (k : ℕ) < n - 1 then M else 1) = M; exact ite_eq_left hk
    rw [hwj, hwk, expectedProcTime_equalMeanWouterInstance hn hM j,
      expectedProcTime_equalMeanWouterInstance hn hM k]
    ring

/-- Exact relative optimality gap $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1/M$ on
`equalMeanWouterInstance`, matching Example 2.2 with $\mathbb{E}[P_j] = 1$ for all $j$. -/
theorem rog_equalMeanWouterInstance_SAM {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 1 < M) :
    rog (equalMeanWouterInstance n hn M hM) SAM = 1 - 1 / M := by
  let I := equalMeanWouterInstance n hn M hM
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : ((n : ℝ) - 1) * (M - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [rog_def, cost_SAM_sub_optCost_equalMeanWouterInstance hn hM,
    maxCost_sub_optCost_equalMeanWouterInstance hn hM]
  have hrew : ((n : ℝ) - 1) * (1 - 1 / M) * (M - 1) =
      (1 - 1 / M) * (((n : ℝ) - 1) * (M - 1)) := by ring
  rw [hrew, mul_div_cancel_right₀ _ hne]

/-- As $M \to \infty$, $\mathrm{rog}_I(\mathrm{SAM}) \to 1$ over equal-mean instances with
arbitrary weights. -/
theorem tendsto_rog_equalMeanWouterInstance_SAM_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun M : ℝ ↦
        if h : 1 < M then rog (equalMeanWouterInstance n hn M h) SAM else 0)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun M : ℝ ↦ M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun M : ℝ ↦ 1 - M⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
  rw [dite_eq_left hM, rog_equalMeanWouterInstance_SAM hn hM, one_div]

/-- Over equal-mean instances ($\mathbb{E}[P_j] = 1$ for all $j$) with arbitrary weights,
algorithm $\mathrm{SAM}$ does not dominate $\mathrm{RND}$:
$\neg (\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND})$. -/
theorem not_algLe_equalMean_SAM_RND {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlgLe {I : Instance n | ∀ j : Fin n, I.expectedProcTime j = 1} SAM RND := by
  intro hle
  rw [algLe_iff] at hle
  let I := equalMeanWouterInstance n hn 3 (by norm_num)
  have hrog : rog I SAM = 2 / 3 := by
    rw [rog_equalMeanWouterInstance_SAM hn (by norm_num)]
    norm_num
  have hlt : optCost I < maxCost I := by
    rw [← sub_pos, maxCost_sub_optCost_equalMeanWouterInstance hn (by norm_num)]
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) (by norm_num)
  have hRND := rog_RND I hlt
  have hcost : cost I RND < cost I SAM := by
    have hdiff := sub_pos.mpr hlt
    have hr : rog I RND < rog I SAM := by rw [hrog, hRND]; norm_num
    rw [rog_def, rog_def, div_lt_div_iff_of_pos_right hdiff] at hr
    linarith
  have hmem : I ∈ {J : Instance n | ∀ j : Fin n, J.expectedProcTime j = 1} :=
    expectedProcTime_equalMeanWouterInstance hn (by norm_num)
  have hle' := hle I hmem
  linarith

end Papers.arxiv_2308_11461
