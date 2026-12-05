module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_01547.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2310_01547.LimitingWidth

/-!
# Second-Order Limiting Widths (arXiv:2310.01547, §6.4 and Appendix G, Part 1)

Formalizes the second-order limiting width framework and the Hoeffding, Bernstein, and
Maurer–Pontil empirical Bernstein (MP-EB) results from Shekhar and Ramdas (2023,
arXiv:2310.01547v1, Section 6.4 and Appendix G) under standard Lean axioms (see
`Papers.arxiv_2310_01547.SecondOrderPrPl` for the PrPl-EB second-order expansion):
- Second-order width statistic `secondOrderStat w γ₁ n ω = n * (w n ω - γ₁ / √n)` matching the
  full-width convention of `Defs.lean` and Appendix G (`newMain.tex:2007, 2025`).
- Deterministic second-order limiting widths for Hoeffding (`0`) and Bernstein (`4 log(2/α) / 3`).
- Central limit theorem for the unbiased sample variance `empVarianceUnbiased` and univariate
  delta method for its square root `√(empVarianceUnbiased)`.
- Repaired second-order expansion for Maurer–Pontil empirical Bernstein (`prop_second_order_mpeb`
  and its exact zero-mean variant `prop_second_order_mpeb_zero_mean`), together with a standard
  Lean-axioms refutation `not_prop_second_order_mpeb_literal` of the missing `1 / σ²` variance
  factor on `Bernoulli(1/4)`.

## Source correspondence

* `def:second-order-limiting-width`: `secondOrderStat`, `secondOrderStat_hoeffdingWidth`,
  `secondOrderWidth_hoeffding`, `secondOrderStat_bernsteinWidth`, `secondOrderWidth_bernstein`.
* `prop:second-order-mpeb` (Part 1, MP-EB): `tendstoInDistribution_empVarianceUnbiased`,
  `tendstoInDistribution_sqrt_empVarianceUnbiased`, `prop_second_order_mpeb`,
  `prop_second_order_mpeb_zero_mean`, `not_prop_second_order_mpeb_literal`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 1. Second-order width statistic and deterministic CIs -/

/-- Second-order limiting width statistic `n * (w_n(ω) - γ₁ / √n)`
(`def:second-order-limiting-width`), using the full-width convention of `Defs.lean` and
Appendix G (`newMain.tex:2007, 2025`). -/
noncomputable def secondOrderStat {Ω : Type*} (w : ℕ → Ω → ℝ) (γ₁ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * (w n ω - γ₁ / Real.sqrt n)

lemma secondOrderStat_def {Ω : Type*} (w : ℕ → Ω → ℝ) (γ₁ : ℝ) (n : ℕ) (ω : Ω) :
    secondOrderStat w γ₁ n ω = (n : ℝ) * (w n ω - γ₁ / Real.sqrt n) := by rfl

/-- Exact second-order statistic of the Hoeffding width vanishes for every `n ≥ 1`. -/
theorem secondOrderStat_hoeffdingWidth {Ω : Type*} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    secondOrderStat (fun k (_ : Ω) ↦ hoeffdingWidth α k) (Real.sqrt (2 * Real.log (2 / α))) n ω =
      0 := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [secondOrderStat_def, hoeffdingWidth_def]
  have heq : 2 * Real.sqrt (Real.log (2 / α) / (2 * n)) =
      Real.sqrt (2 * Real.log (2 / α)) / Real.sqrt n := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.log (2 / α))]
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * Real.sqrt (Real.log (2 / α) / (2 * n))
        = Real.sqrt 4 * Real.sqrt (Real.log (2 / α) / (2 * n)) := by rw [← h4]
      _ = Real.sqrt (4 * (Real.log (2 / α) / (2 * n))) :=
          (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
      _ = Real.sqrt (2 * Real.log (2 / α) / n) := by congr 1; field_simp [hn_pos.ne']; ring
  rw [heq, sub_self, mul_zero]

/-- Deterministic second-order limiting width of the Hoeffding CI equals `0`. -/
theorem secondOrderWidth_hoeffding {Ω : Type*} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ω : Ω) :
    Tendsto (fun n ↦ secondOrderStat (fun k (_ : Ω) ↦ hoeffdingWidth α k)
      (Real.sqrt (2 * Real.log (2 / α))) n ω) atTop (𝓝 0) :=
  tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ (secondOrderStat_hoeffdingWidth hα0 hα1 hn ω).symm⟩)

/-- Exact second-order statistic of the Bernstein width equals `4 log(2/α) / 3` for `n ≥ 1`. -/
theorem secondOrderStat_bernsteinWidth {Ω : Type*} {σ α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    secondOrderStat (fun k (_ : Ω) ↦ bernsteinWidth σ α k)
      (2 * σ * Real.sqrt (2 * Real.log (2 / α))) n ω = 4 * Real.log (2 / α) / 3 := by
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [secondOrderStat_def, bernsteinWidth_def,
    Real.sqrt_div (by positivity : 0 ≤ 2 * Real.log (2 / α))]
  field_simp [hn_pos.ne']
  ring

/-- Deterministic second-order limiting width of the Bernstein CI equals `4 log(2/α) / 3`. -/
theorem secondOrderWidth_bernstein {Ω : Type*} {σ α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ω : Ω) :
    Tendsto (fun n ↦ secondOrderStat (fun k (_ : Ω) ↦ bernsteinWidth σ α k)
      (2 * σ * Real.sqrt (2 * Real.log (2 / α))) n ω) atTop (𝓝 (4 * Real.log (2 / α) / 3)) :=
  tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ (secondOrderStat_bernsteinWidth hα0 hα1 hn ω).symm⟩)

/-! ### 2. Convergence-in-probability and moment helpers -/

private lemma measurable_empVarianceUnbiased {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (empVarianceUnbiased X n) := by
  have heq : empVarianceUnbiased X n =
      unbiasedSampleVariance ∘ (fun ω (i : Fin n) ↦ X i.1 ω) := by
    ext ω; exact empVarianceUnbiased_def X n ω
  exact heq ▸ measurable_unbiasedSampleVariance.comp (Measurable.of_eval fun i ↦ hX i.1)

private lemma tendsto_prob_zero_of_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0) := by
  intro ε hε
  have htm : TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae hf hae
  have h1 := htm (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  refine h2.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Measure.real]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq, sub_zero,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

private lemma tendsto_prob_zero_of_integral_abs_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ |f n ω|) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, |f n ω| ∂P) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0) := by
  intro ε hε
  have hdiv : Tendsto (fun n ↦ (∫ ω, |f n ω| ∂P) / ε) atTop (𝓝 0) := by
    simpa using hlim.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hint] with n hn
  have hmarkov : ε * P.real {ω | ε ≤ |f n ω|} ≤ ∫ ω, |f n ω| ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hn ε
  exact (le_div_iff₀' hε).mpr hmarkov

private lemma tendsto_prob_zero_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0))
    (hg : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |g n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω + g n ω|}) atTop (𝓝 0) := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ |f n ω|} + P.real {ω | ε / 2 ≤ |g n ω|})
      atTop (𝓝 0) := by
    simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  have hsub : {ω | ε ≤ |f n ω + g n ω|} ⊆
      {ω | ε / 2 ≤ |f n ω|} ∪ {ω | ε / 2 ≤ |g n ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have habs : |f n ω + g n ω| ≤ |f n ω| + |g n ω| := abs_add_le _ _
    change ε ≤ |f n ω + g n ω| at hω
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

private lemma tendsto_prob_zero_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |-f n ω|}) atTop (𝓝 0) := by
  intro ε hε
  simpa only [abs_neg] using hf ε hε

private lemma tendsto_prob_zero_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0))
    (hg : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |g n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω - g n ω|}) atTop (𝓝 0) := by
  intro ε hε
  simpa only [sub_eq_add_neg] using tendsto_prob_zero_add hf (tendsto_prob_zero_neg hg) ε hε

private lemma tendsto_prob_zero_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {c : ℝ} {f : ℕ → Ω → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |c * f n ω|}) atTop (𝓝 0) := by
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · have hemp : ∀ n, {ω : Ω | ε ≤ |(0 : ℝ) * f n ω|} = ∅ := fun n ↦ by
      ext ω; simp [not_le.mpr hε]
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hf (ε / |c|) (div_pos hε hc_pos)).congr fun n ↦ ?_
    congr 2; ext ω
    simp only [abs_mul, div_le_iff₀' hc_pos]

private lemma tendsto_prob_zero_of_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {_ω : Ω | ε ≤ |a n|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp ha ε hε)] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  have hemp : {_ω : Ω | ε ≤ |a n|} = ∅ := by ext _; simp [not_le.mpr hn]
  rw [hemp, measureReal_empty]

private lemma integral_sq_sum_centered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hL2 : MemLp (Y 0) 2 P) (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, (Y i ω - ∫ x, Y 0 x ∂P)) ^ 2 ∂P =
      (n : ℝ) * variance (Y 0) P := by
  set μ : ℝ := ∫ x, Y 0 x ∂P
  let Z : ℕ → Ω → ℝ := fun i ω ↦ Y i ω - μ
  have hZ_L2 : ∀ i, MemLp (Z i) 2 P := fun i ↦
    ((hident i).symm.memLp_snd hL2).sub (memLp_const μ)
  have hZ_int : ∀ i, Integrable (Z i) P := fun i ↦ (hZ_L2 i).integrable one_le_two
  have hZ_zero : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
    change ∫ ω, (Y i ω - μ) ∂P = 0
    rw [integral_sub ((hident i).symm.memLp_snd hL2 |>.integrable one_le_two) (integrable_const μ),
      integral_const, probReal_univ, one_smul, (hident i).integral_eq, sub_self]
  have hZ_sq : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = variance (Y 0) P := fun i ↦ by
    have heq : ∫ ω, Z i ω ^ 2 ∂P = ∫ ω, Z 0 ω ^ 2 ∂P :=
      ((hident i).comp (measurable_id.sub_const μ |>.pow_const 2)).integral_eq
    rw [heq, variance_eq_integral (hL2.aestronglyMeasurable.aemeasurable)]
  have hZ_ind : iIndepFun Z P :=
    hindep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hprod : ∀ i j, Integrable (fun ω ↦ Z i ω * Z j ω) P := fun i j ↦
    (hZ_L2 i).integrable_mul (hZ_L2 j)
  have hexp : (fun ω ↦ (∑ i ∈ Finset.range n, Z i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Z i ω * Z j ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod i j]
  calc ∑ i ∈ Finset.range n, ∫ ω, ∑ j ∈ Finset.range n, Z i ω * Z j ω ∂P
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ ω, Z i ω * Z j ω ∂P :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hprod i j
    _ = ∑ i ∈ Finset.range n, ∫ ω, Z i ω ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp_rw [sq]
        · intro j _ hji
          have hind := hZ_ind.indepFun hji.symm
          simpa only [Pi.mul_apply, hZ_zero i, zero_mul] using
            hind.integral_mul_eq_mul_integral (hZ_int i).aestronglyMeasurable
              (hZ_int j).aestronglyMeasurable
        · intro hi'; exact absurd hi hi'
    _ = (n : ℝ) * variance (Y 0) P := by simp [hZ_sq]

private lemma integrable_empVarianceUnbiased {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P) (n : ℕ) :
    Integrable (empVarianceUnbiased X n) P := by
  have hrew : empVarianceUnbiased X n = fun ω ↦
      (∑ i : Fin n, (X i.1 ω - (n : ℝ)⁻¹ * ∑ j : Fin n, X j.1 ω) ^ 2) / ((n : ℝ) - 1) := by
    ext ω
    rw [empVarianceUnbiased_def, unbiasedSampleVariance_def, Fintype.card_fin]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sampleMean_def]; dsimp only; rw [Fintype.card_fin, div_eq_inv_mul]
  rw [hrew]
  have hsum_L2 : MemLp (fun ω ↦ ∑ j : Fin n, X j.1 ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hident j.1).symm.memLp_snd hL2
  have hm_L2 : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, X j.1 ω) 2 P :=
    hsum_L2.const_mul (n : ℝ)⁻¹
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    (((hident i.1).symm.memLp_snd hL2).sub hm_L2).integrable_sq).div_const _

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hnorm : MemLp (fun ω ↦ |f ω|) (ENNReal.ofReal 2) P := by
    simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hf.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (Real.HolderConjugate.two_two)
    (Eventually.of_forall fun ω ↦ abs_nonneg (f ω))
    (Eventually.of_forall fun (_ : Ω) ↦ zero_le_one)
    hnorm (memLp_const 1)
  have h1 : (∫ _ : Ω, (1 : ℝ) ^ 2 ∂P) ^ (1 / 2 : ℝ) = 1 := by
    simp [integral_const, probReal_univ]
  simp only [mul_one, Real.rpow_two, sq_abs] at hcs
  rw [h1, mul_one, ← Real.sqrt_eq_rpow] at hcs
  exact hcs

private lemma memLp_sq_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num))]
    have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹
        = ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ := by ring
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2, one_mul]⟩
  simpa only [← sq] using hf.fun_mul hf

/-! ### 3. CLT for `empVarianceUnbiased` and univariate delta method -/

/-- **CLT for unbiased sample variance** (`newMain.tex:2012`): for i.i.d. `L⁴(P)` random variables
`X` with variance `σ² = variance (X 0) P` and fourth central moment `μ₄`,
`√n (σ̂_n² - σ²) →_d N(0, μ₄ - σ⁴)`. -/
theorem tendstoInDistribution_empVarianceUnbiased {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL4 : MemLp (X 0) 4 P) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ((∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - (variance (X 0) P) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n * (empVarianceUnbiased X n ω - variance (X 0) P))
      atTop Z (fun _ ↦ P) P' := by
  set μ : ℝ := ∫ x, X 0 x ∂P
  set σ2 : ℝ := variance (X 0) P
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - μ) ^ 2
  have hL2 : MemLp (X 0) 2 P := hL4.mono_exponent (by norm_num)
  have hXsub4 : MemLp (fun ω ↦ X 0 ω - μ) 4 P := hL4.sub (memLp_const μ)
  have hY_L2 : MemLp (Y 0) 2 P := memLp_sq_of_memLp_four hXsub4
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ (x - μ) ^ 2) (fun _ ↦ (measurable_id.sub_const μ).pow_const 2)
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦
    (hident k).comp ((measurable_id.sub_const μ).pow_const 2)
  have hY_mean : ∫ ω, Y 0 ω ∂P = σ2 := (variance_eq_integral (hX 0).aemeasurable).symm
  have hY_var : variance (Y 0) P = (∫ ω, (X 0 ω - μ) ^ 4 ∂P) - σ2 ^ 2 := by
    rw [variance_eq_sub hY_L2, hY_mean]
    congr 1; apply integral_congr_ae
    exact Eventually.of_forall fun ω ↦ by simp only [Pi.pow_apply, Y]; ring
  have hZ' : HasLaw Z (gaussianReal 0 (variance (Y 0) P).toNNReal) P' := by
    rwa [hY_var]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ' hY_L2 hY_indep hY_ident
  let U : ℕ → Ω → ℝ := fun n ω ↦ (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * σ2)
  have hclt_U : TendstoInDistribution U atTop Z (fun _ ↦ P) P' := by
    simpa only [U, hY_mean] using hclt
  have hemp_meas : ∀ (n : ℕ),
      AEMeasurable (fun ω ↦ Real.sqrt n * (empVarianceUnbiased X n ω - σ2)) P :=
    fun n ↦ (measurable_const.mul ((measurable_empVarianceUnbiased hX n).sub_const σ2)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_U hemp_meas fun ε hε ↦ ?_
  let D₁ : ℕ → Ω → ℝ := fun n ω ↦ (1 / ((n : ℝ) - 1)) * U n ω
  let D₂ : ℕ → Ω → ℝ := fun n _ ↦ (Real.sqrt n / ((n : ℝ) - 1)) * σ2
  let D₃ : ℕ → Ω → ℝ := fun n ω ↦
    ((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt n * (sampleMeanPrefix X n ω - μ) ^ 2
  have hdiff_eq : ∀ (n : ℕ), 2 ≤ n → ∀ ω,
      Real.sqrt n * (empVarianceUnbiased X n ω - σ2) - U n ω =
        D₁ n ω + D₂ n ω - D₃ n ω := fun n hn ω ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hμn : sampleMean (fun i : Fin n ↦ X i.1 ω) = sampleMeanPrefix X n ω := by
      rw [sampleMean_def]; dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n, Fintype.card_fin, sampleMeanPrefix_apply]
    have hsum_X : ∑ i ∈ Finset.range n, (X i ω - μ) = n * (sampleMeanPrefix X n ω - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sampleMeanPrefix_apply]
      field_simp [hn_pos.ne']
    have hsum_sq : ∑ i : Fin n, (X i.1 ω - sampleMean (fun j : Fin n ↦ X j.1 ω)) ^ 2 =
        (∑ i ∈ Finset.range n, Y i ω) - n * (sampleMeanPrefix X n ω - μ) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range
        (f := fun i ↦ (X i ω - sampleMean (fun j : Fin n ↦ X j.1 ω)) ^ 2), hμn]
      have hpt : ∀ i ∈ Finset.range n, (X i ω - sampleMeanPrefix X n ω) ^ 2 =
          Y i ω - 2 * (sampleMeanPrefix X n ω - μ) * (X i ω - μ) +
            (sampleMeanPrefix X n ω - μ) ^ 2 := fun i _ ↦ by dsimp only [Y]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_X]
      ring
    rw [empVarianceUnbiased_def, unbiasedSampleVariance_def, Fintype.card_fin, hsum_sq]
    dsimp only [U, D₁, D₂, D₃]
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne', hn1, hsqrt_ne]
    rw [hsq]; ring
  have hD₁ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P.real {ω | δ ≤ |D₁ n ω|}) atTop (𝓝 0) := by
    refine tendsto_prob_zero_of_integral_abs_tendsto_zero ?_ ?_
    · refine eventually_atTop.mpr ⟨2, fun n _ ↦ ?_⟩
      have hU_L2 : MemLp (U n) 2 P := by
        have hsum_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range n, (Y k ω - σ2)) 2 P :=
          memLp_finsetSum _ fun k _ ↦ ((hY_ident k).symm.memLp_snd hY_L2).sub (memLp_const σ2)
        have heq : U n = fun ω ↦ (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, (Y k ω - σ2) := by
          ext ω; dsimp only [U]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact heq ▸ hsum_L2.const_mul _
      exact ((hU_L2.const_mul _).integrable one_le_two).abs
    · have hzero : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) - 1)) * Real.sqrt (variance (Y 0) P))
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hinv.mul_const (Real.sqrt (variance (Y 0) P))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      have hU_L2 : MemLp (U n) 2 P := by
        have hsum_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range n, (Y k ω - σ2)) 2 P :=
          memLp_finsetSum _ fun k _ ↦ ((hY_ident k).symm.memLp_snd hY_L2).sub (memLp_const σ2)
        have heq : U n = fun ω ↦ (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, (Y k ω - σ2) := by
          ext ω; dsimp only [U]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact heq ▸ hsum_L2.const_mul _
      have hU_sq : ∫ ω, U n ω ^ 2 ∂P = variance (Y 0) P := by
        have heq : (fun ω ↦ U n ω ^ 2) = fun ω ↦
            (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, (Y k ω - ∫ x, Y 0 x ∂P)) ^ 2 := by
          ext ω; dsimp only [U]
          rw [hY_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        rw [heq, integral_const_mul, integral_sq_sum_centered hY_indep hY_ident hY_L2 n,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hrew : (fun ω ↦ |D₁ n ω|) = fun ω ↦ (1 / ((n : ℝ) - 1)) * |U n ω| := by
        ext ω; dsimp only [D₁]; rw [abs_mul, abs_of_pos (div_pos one_pos hn1_pos)]
      rw [hrew, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        ((integral_abs_le_sqrt_integral_sq hU_L2).trans_eq (by rw [hU_sq]))
        (div_nonneg zero_le_one hn1_pos.le)
  have hsqrt_div : Tendsto (fun n : ℕ ↦ (Real.sqrt n / ((n : ℝ) - 1)) * σ2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hd := (tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero
      rw [div_one] at hd
      refine hd.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      simp only [Pi.div_apply]; field_simp [hn0, hn1]
    have hprod := (h1.mul h2).mul_const σ2
    simp only [zero_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    dsimp only; field_simp [hsqrt_ne, hn1]; rw [Real.sq_sqrt hn_pos.le]
  have hD₂ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P.real {ω | δ ≤ |D₂ n ω|}) atTop (𝓝 0) :=
    tendsto_prob_zero_of_det hsqrt_div
  have hD₃ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P.real {ω | δ ≤ |D₃ n ω|}) atTop (𝓝 0) := by
    refine tendsto_prob_zero_of_integral_abs_tendsto_zero ?_ ?_
    · refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsum_L2 : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, (X i ω - μ)) 2 P :=
        memLp_finsetSum _ fun i _ ↦ ((hident i).symm.memLp_snd hL2).sub (memLp_const μ)
      have hmean_L2 : MemLp (fun ω ↦ sampleMeanPrefix X n ω - μ) 2 P := by
        have heq : (fun ω ↦ sampleMeanPrefix X n ω - μ) =
            fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - μ) := by
          ext ω; rw [sampleMeanPrefix_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
        exact heq ▸ hsum_L2.const_mul _
      exact (hmean_L2.integrable_sq.const_mul _).abs
    · refine hsqrt_div.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      have hrew : (fun ω ↦ |D₃ n ω|) = fun ω ↦
          (((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt n / (n : ℝ) ^ 2) *
            (∑ i ∈ Finset.range n, (X i ω - μ)) ^ 2 := by
        ext ω; dsimp only [D₃]
        rw [abs_of_nonneg (by positivity)]
        have hsm : sampleMeanPrefix X n ω - μ =
            (∑ i ∈ Finset.range n, (X i ω - μ)) / n := by
          rw [sampleMeanPrefix_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
        rw [hsm, div_pow]; ring
      dsimp only
      rw [hrew, integral_const_mul, integral_sq_sum_centered hindep hident hL2 n]
      field_simp [hn_pos.ne', hn1_pos.ne']
      rfl
  have htot := tendsto_prob_zero_sub (tendsto_prob_zero_add hD₁ hD₂) hD₃ ε hε
  refine htot.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  congr 2; ext ω
  simp only [Real.dist_eq, hdiff_eq n hn ω]

/-- **Univariate delta method for `√(empVarianceUnbiased)`** (`newMain.tex:2016`, repaired with
the `1 / (4 σ²)` factor from `(√x)' = 1 / (2 √x)`):
`√n (√(σ̂_n²) - σ) →_d N(0, (μ₄ - σ⁴) / (4 σ²))`. -/
theorem tendstoInDistribution_sqrt_empVarianceUnbiased {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL4 : MemLp (X 0) 4 P) (hvar : 0 < variance (X 0) P) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (((∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - (variance (X 0) P) ^ 2) /
        (4 * variance (X 0) P)).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        (Real.sqrt (empVarianceUnbiased X n ω) - Real.sqrt (variance (X 0) P)))
      atTop Z (fun _ ↦ P) P' := by
  set σ2 : ℝ := variance (X 0) P
  set v₀ : ℝ := (∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - σ2 ^ 2
  have hv₀_nn : 0 ≤ v₀ := by
    have hsq2 : MemLp (fun ω ↦ (X 0 ω - ∫ x, X 0 x ∂P) ^ 2) 2 P :=
      memLp_sq_of_memLp_four (hL4.sub (memLp_const _))
    have hv := variance_nonneg (fun ω ↦ (X 0 ω - ∫ x, X 0 x ∂P) ^ 2) P
    rw [variance_eq_sub hsq2, ← variance_eq_integral (hX 0).aemeasurable] at hv
    have heq : (∫ ω, ((X 0 ω - ∫ x, X 0 x ∂P) ^ 2) ^ 2 ∂P) =
        ∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P := by
      apply integral_congr_ae; exact Eventually.of_forall fun ω ↦ by ring
    simpa only [Pi.pow_apply, heq, v₀, σ2] using hv
  let P₀ : Measure ℝ := gaussianReal 0 v₀.toNNReal
  have : IsProbabilityMeasure P₀ := inferInstance
  have hZ₀ : HasLaw (id : ℝ → ℝ) P₀ P₀ := ⟨aemeasurable_id, by simp [P₀]⟩
  have hclt := tendstoInDistribution_empVarianceUnbiased hX hindep hident hL4 hZ₀
  have hclt_smul : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n) • (empVarianceUnbiased X n ω - σ2))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) P₀ := by
    simpa only [smul_eq_mul] using hclt
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hY : ∀ n, AEMeasurable (empVarianceUnbiased X n) P := fun n ↦
    (measurable_empVarianceUnbiased hX n).aemeasurable
  have hderiv : HasFDerivAt Real.sqrt
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt σ2))) σ2 :=
    (Real.hasDerivAt_sqrt hvar.ne').hasFDerivAt
  have hdelta := hclt_smul.smul_sub_of_measurable_of_hasFDerivAt hr hY
    Real.continuous_sqrt.measurable hderiv
  have hlaw_eq : P₀.map (fun x : ℝ ↦ (1 / (2 * Real.sqrt σ2)) * x) = P'.map Z := by
    rw [hZ.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv₀_nn,
      Real.coe_toNNReal _ (div_nonneg hv₀_nn (by positivity : (0 : ℝ) ≤ 4 * σ2))]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hvar.le]; ring
  refine ⟨hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap_eq : (⟨P₀.map (fun ω' : ℝ ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt σ2))) (id ω')),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ := by
    refine Subtype.ext ?_
    change P₀.map (fun ω' : ℝ ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt σ2))) (id ω')) = P'.map Z
    have hfun : (fun ω' : ℝ ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt σ2))) (id ω')) =
        fun x : ℝ ↦ (1 / (2 * Real.sqrt σ2)) * x := by
      ext x; simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
    rw [hfun, hlaw_eq]
  have ht := hdelta.tendsto
  simp only [smul_eq_mul] at ht
  rwa [hmap_eq] at ht

/-! ### 4. Second-order limiting width of MP-EB (`prop:second-order-mpeb` Part 1) and erratum -/

/-- First-order Gaussian fluctuation term `2 √(2 log(4/α)) √n (√(σ̂_n²) - σ)` in the second-order
expansion of `mpebWidth` (`newMain.tex:2007–2010`). -/
noncomputable def mpebSecondOrderT {Ω : Type*} (X : ℕ → Ω → ℝ) (σ α : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  2 * Real.sqrt (2 * Real.log (4 / α)) * Real.sqrt n *
    (Real.sqrt (empVarianceUnbiased X n ω) - σ)

lemma mpebSecondOrderT_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ α : ℝ) (n : ℕ) (ω : Ω) :
    mpebSecondOrderT X σ α n ω =
      2 * Real.sqrt (2 * Real.log (4 / α)) * Real.sqrt n *
        (Real.sqrt (empVarianceUnbiased X n ω) - σ) := by rfl

/-- Deterministic `O(1/n)` remainder `(14 log(4/α) / 3) / (n - 1)` in the second-order expansion
of `mpebWidth` (`newMain.tex:2007`). -/
noncomputable def mpebSecondOrderRem (α : ℝ) (n : ℕ) : ℝ :=
  (14 * Real.log (4 / α) / 3) / ((n : ℝ) - 1)

lemma mpebSecondOrderRem_def (α : ℝ) (n : ℕ) :
    mpebSecondOrderRem α n = (14 * Real.log (4 / α) / 3) / ((n : ℝ) - 1) := by rfl

/-- Linearized exact zero-mean Gaussian fluctuation term
`2 √(2 log(4/α)) √n (σ̂_n² - σ²) / (2 σ)` for `mpebWidth`. -/
noncomputable def mpebSecondOrderTZeroMean {Ω : Type*} (X : ℕ → Ω → ℝ) (σ α : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  2 * Real.sqrt (2 * Real.log (4 / α)) * Real.sqrt n *
    (empVarianceUnbiased X n ω - σ ^ 2) / (2 * σ)

lemma mpebSecondOrderTZeroMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ α : ℝ) (n : ℕ) (ω : Ω) :
    mpebSecondOrderTZeroMean X σ α n ω =
      2 * Real.sqrt (2 * Real.log (4 / α)) * Real.sqrt n *
        (empVarianceUnbiased X n ω - σ ^ 2) / (2 * σ) := by rfl

/-- **Repaired Proposition `prop:second-order-mpeb` (Part 1, MP-EB)**: for i.i.d. `L⁴(P)`
observations with variance `σ² > 0` and `α ∈ (0, 1]`,
`secondOrderStat (mpebWidth X α) γ₁ n ω = 14 log(4/α) / 3 + T_n ω + R_n`, where `R_n → 0`
deterministically (hence in probability) and `T_n →_d N(0, 2 log(4/α) (μ₄ - σ⁴) / σ²)`. -/
theorem prop_second_order_mpeb {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL4 : MemLp (X 0) 4 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (2 * Real.log (4 / α) *
        ((∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - (variance (X 0) P) ^ 2) /
        variance (X 0) P).toNNReal) P') :
    (∀ n ≥ 2, ∀ ω,
      secondOrderStat (mpebWidth X α)
        (2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (4 / α))) n ω =
        14 * Real.log (4 / α) / 3 +
          mpebSecondOrderT X (Real.sqrt (variance (X 0) P)) α n ω +
          mpebSecondOrderRem α n) ∧
    Tendsto (mpebSecondOrderRem α) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {_ω | ε ≤ |mpebSecondOrderRem α n|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (mpebSecondOrderT X (Real.sqrt (variance (X 0) P)) α)
      atTop Z (fun _ ↦ P) P' := by
  set σ2 : ℝ := variance (X 0) P
  set σ : ℝ := Real.sqrt σ2
  set c₁ : ℝ := 2 * Real.sqrt (2 * Real.log (4 / α))
  set v₀ : ℝ := (∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - σ2 ^ 2
  have hlog_nn : 0 ≤ Real.log (4 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hdecomp : ∀ n ≥ 2, ∀ ω,
      secondOrderStat (mpebWidth X α) (2 * σ * Real.sqrt (2 * Real.log (4 / α))) n ω =
        14 * Real.log (4 / α) / 3 + mpebSecondOrderT X σ α n ω + mpebSecondOrderRem α n := by
    intro n hn ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    rw [secondOrderStat_def, mpebWidth_def, mpebSecondOrderT_def, mpebSecondOrderRem_def,
      Real.sqrt_div (by positivity : 0 ≤ 2 * Real.log (4 / α))]
    field_simp [hn_pos.ne', hn1, hsqrt_ne]
    ring_nf
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have hrem_tend : Tendsto (mpebSecondOrderRem α) atTop (𝓝 0) := by
    have heq : mpebSecondOrderRem α = fun n : ℕ ↦ (14 * Real.log (4 / α) / 3) / ((n : ℝ) - 1) := by
      ext n; exact mpebSecondOrderRem_def α n
    rw [heq]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hv₀_nn : 0 ≤ v₀ := by
    have hsq2 : MemLp (fun ω ↦ (X 0 ω - ∫ x, X 0 x ∂P) ^ 2) 2 P :=
      memLp_sq_of_memLp_four (hL4.sub (memLp_const _))
    have hv := variance_nonneg (fun ω ↦ (X 0 ω - ∫ x, X 0 x ∂P) ^ 2) P
    rw [variance_eq_sub hsq2, ← variance_eq_integral (hX 0).aemeasurable] at hv
    have heq : (∫ ω, ((X 0 ω - ∫ x, X 0 x ∂P) ^ 2) ^ 2 ∂P) =
        ∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P := by
      apply integral_congr_ae; exact Eventually.of_forall fun ω ↦ by ring
    simpa only [Pi.pow_apply, heq, v₀, σ2] using hv
  let P₁ : Measure ℝ := gaussianReal 0 (v₀ / (4 * σ2)).toNNReal
  have : IsProbabilityMeasure P₁ := inferInstance
  have hZ₁ : HasLaw (id : ℝ → ℝ) P₁ P₁ := ⟨aemeasurable_id, by simp [P₁]⟩
  have hsqrt_clt := tendstoInDistribution_sqrt_empVarianceUnbiased hX hindep hident hL4 hvar hZ₁
  have hscale := hsqrt_clt.continuous_comp (g := fun x : ℝ ↦ c₁ * x)
    (continuous_const.mul continuous_id)
  have hlaw_eq : P₁.map (fun x : ℝ ↦ c₁ * x) = P'.map Z := by
    rw [hZ.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    have hnn1 : 0 ≤ v₀ / (4 * σ2) := div_nonneg hv₀_nn (by positivity)
    have hnn2 : 0 ≤ 2 * Real.log (4 / α) * v₀ / σ2 :=
      div_nonneg (mul_nonneg (by positivity) hv₀_nn) hvar.le
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2]
    dsimp only [c₁]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (4 / α))]; ring
  have hT_dist : TendstoInDistribution (mpebSecondOrderT X σ α) atTop Z (fun _ ↦ P) P' := by
    have hfun : (fun (n : ℕ) ↦ (fun x ↦ c₁ * x) ∘ fun ω ↦
        Real.sqrt n * (Real.sqrt (empVarianceUnbiased X n ω) - σ)) =
        mpebSecondOrderT X σ α := by
      ext n ω; dsimp only [Function.comp_def]; rw [mpebSecondOrderT_def]; dsimp only [c₁]; ring
    rw [hfun] at hscale
    refine ⟨hscale.forall_aemeasurable, hZ.aemeasurable, ?_⟩
    have hmap_eq : (⟨P₁.map ((fun x : ℝ ↦ c₁ * x) ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P'.map Z, inferInstance⟩ := by
      refine Subtype.ext ?_
      change P₁.map ((fun x : ℝ ↦ c₁ * x) ∘ id) = P'.map Z
      rw [Function.comp_id, hlaw_eq]
    have ht := hscale.tendsto
    rwa [hmap_eq] at ht
  exact ⟨hdecomp, hrem_tend, tendsto_prob_zero_of_det hrem_tend, hT_dist⟩

/-- Exact zero-mean variant of `prop_second_order_mpeb`: replacing `√(σ̂_n²) - σ` by its
linearization `(σ̂_n² - σ²) / (2 σ)` yields an exact zero-mean statistic `mpebSecondOrderTZeroMean`
(`∫ T_n = 0` for all `n ≥ 2`) with the same repaired Gaussian limit
`N(0, 2 log(4/α) (μ₄ - σ⁴) / σ²)` and an `o_P(1)` remainder. -/
theorem prop_second_order_mpeb_zero_mean {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL4 : MemLp (X 0) 4 P) (hvar : 0 < variance (X 0) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (2 * Real.log (4 / α) *
        ((∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) - (variance (X 0) P) ^ 2) /
        variance (X 0) P).toNNReal) P') :
    let σ : ℝ := Real.sqrt (variance (X 0) P)
    let γ₁ : ℝ := 2 * σ * Real.sqrt (2 * Real.log (4 / α))
    let T : ℕ → Ω → ℝ := mpebSecondOrderTZeroMean X σ α
    let R : ℕ → Ω → ℝ := fun n ω ↦
      secondOrderStat (mpebWidth X α) γ₁ n ω - 14 * Real.log (4 / α) / 3 - T n ω
    (∀ n ω, secondOrderStat (mpebWidth X α) γ₁ n ω = 14 * Real.log (4 / α) / 3 + T n ω + R n ω) ∧
    (∀ n ≥ 2, ∫ ω, T n ω ∂P = 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0)) ∧
    TendstoInDistribution T atTop Z (fun _ ↦ P) P' := by
  set σ2 : ℝ := variance (X 0) P
  set σ : ℝ := Real.sqrt σ2
  set γ₁ : ℝ := 2 * σ * Real.sqrt (2 * Real.log (4 / α))
  set T : ℕ → Ω → ℝ := mpebSecondOrderTZeroMean X σ α
  set R : ℕ → Ω → ℝ := fun n ω ↦
    secondOrderStat (mpebWidth X α) γ₁ n ω - 14 * Real.log (4 / α) / 3 - T n ω
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hL2 : MemLp (X 0) 2 P := hL4.mono_exponent (by norm_num)
  have hmain := prop_second_order_mpeb hX hindep hident hL4 hvar hα0 hα1 hZ
  have hT_zero : ∀ n ≥ 2, ∫ ω, T n ω ∂P = 0 := fun n hn ↦ by
    have heq : T n = fun ω ↦
        (2 * Real.sqrt (2 * Real.log (4 / α)) * Real.sqrt n / (2 * σ)) *
          (empVarianceUnbiased X n ω - σ2) := by
      ext ω
      rw [show T n ω = mpebSecondOrderTZeroMean X σ α n ω from rfl,
        mpebSecondOrderTZeroMean_def, show σ ^ 2 = σ2 from Real.sq_sqrt hvar.le]
      ring
    rw [heq, integral_const_mul,
      integral_sub (integrable_empVarianceUnbiased hident hL2 n) (integrable_const σ2),
      integral_const, probReal_univ, one_smul]
    have hunb : ∫ ω, empVarianceUnbiased X n ω ∂P = σ2 := by
      have hind_fin : iIndepFun (fun i : Fin n ↦ X i.1) P :=
        hindep.precomp Fin.val_injective
      have hident_fin : ∀ i : Fin n, IdentDistrib (X i.1) (X (⟨0, by omega⟩ : Fin n).1) P P :=
        fun i ↦ hident i.1
      simpa only [empVarianceUnbiased_def] using
        integral_unbiasedSampleVariance_eq_variance (by simpa using hn) ⟨0, by omega⟩
          hind_fin hident_fin hL2
    rw [hunb, sub_self, mul_zero]
  have hdiff_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |mpebSecondOrderT X σ α n ω - T n ω|}) atTop (𝓝 0) := by
    have halg : ∀ n ω, mpebSecondOrderT X σ α n ω - T n ω =
        -(1 / (2 * σ)) * mpebSecondOrderT X σ α n ω *
          (Real.sqrt (empVarianceUnbiased X n ω) - σ) := fun n ω ↦ by
      rw [mpebSecondOrderT_def, show T n ω = mpebSecondOrderTZeroMean X σ α n ω from rfl,
        mpebSecondOrderTZeroMean_def]
      field_simp [hσ_pos.ne']
      ring_nf
      rw [Real.sq_sqrt (empVarianceUnbiased_nonneg X n ω)]
    have hae_conv : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ Real.sqrt (empVarianceUnbiased X n ω) - σ) atTop (𝓝 0) := by
      filter_upwards [empVarianceUnbiased_tendsto_variance_ae hindep hident hL2] with ω hω
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto.comp hω).sub_const σ
      rw [show Real.sqrt (variance (X 0) P) - σ = 0 by dsimp only [σ, σ2]; exact sub_self _] at h1
      exact h1
    have hsm_diff : ∀ n, AEStronglyMeasurable
        (fun ω ↦ Real.sqrt (empVarianceUnbiased X n ω) - σ) P := fun n ↦
      ((measurable_empVarianceUnbiased hX n).sqrt.sub_const σ).aestronglyMeasurable
    have hsub_prob := tendsto_prob_zero_of_tendsto_ae hsm_diff hae_conv
    have hprod_dist : TendstoInDistribution
        (fun n ω ↦ mpebSecondOrderT X σ α n ω - T n ω)
        atTop (fun _ : Ω' ↦ (0 : ℝ)) (fun _ ↦ P) P' := by
      have hpair := hmain.2.2.2.prodMk_of_tendsto_measure_dist_ge
        (W := fun n ω ↦ Real.sqrt (empVarianceUnbiased X n ω) - σ) (c := (0 : ℝ))
        (fun n ↦ (hsm_diff n).aemeasurable)
        (fun δ hδ ↦ by simpa only [Real.dist_eq, sub_zero] using hsub_prob δ hδ)
      have hcomp := hpair.continuous_comp (g := fun p : ℝ × ℝ ↦ -(1 / (2 * σ)) * p.1 * p.2)
        (by fun_prop)
      have heq1 : (fun n ↦ (fun p : ℝ × ℝ ↦ -(1 / (2 * σ)) * p.1 * p.2) ∘
          fun ω ↦ (mpebSecondOrderT X σ α n ω, Real.sqrt (empVarianceUnbiased X n ω) - σ)) =
          fun n ω ↦ mpebSecondOrderT X σ α n ω - T n ω := by
        ext n ω; exact (halg n ω).symm
      have heq2 : ((fun p : ℝ × ℝ ↦ -(1 / (2 * σ)) * p.1 * p.2) ∘ fun ω' : Ω' ↦ (Z ω', (0 : ℝ))) =
          fun _ ↦ (0 : ℝ) := by
        ext _; simp
      rwa [heq1, heq2] at hcomp
    intro ε hε
    have hmeas : ∀ n, AEMeasurable (fun ω ↦ mpebSecondOrderT X σ α n ω - T n ω) P :=
      hprod_dist.forall_aemeasurable
    let g : BoundedContinuousFunction ℝ ℝ :=
      ⟨⟨fun x ↦ min 1 (|x| / ε), continuous_const.min (continuous_abs.div_const ε)⟩,
        2, fun x y ↦ by
          have hx : 0 ≤ min 1 (|x| / ε) ∧ min 1 (|x| / ε) ≤ 1 :=
            ⟨le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le), min_le_left _ _⟩
          have hy : 0 ≤ min 1 (|y| / ε) ∧ min 1 (|y| / ε) ≤ 1 :=
            ⟨le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le), min_le_left _ _⟩
          rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
    have hg_tend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hmeas aemeasurable_const).mp hprod_dist g
    have hg_zero : ∫ ω', g 0 ∂P' = 0 := by simp [g]
    rw [hg_zero] at hg_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
      (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    have hg_nn : ∀ ω, 0 ≤ g (mpebSecondOrderT X σ α n ω - T n ω) := fun ω ↦
      le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le)
    have hg_int : Integrable (fun ω ↦ g (mpebSecondOrderT X σ α n ω - T n ω)) P :=
      Integrable.of_bound
        (g.continuous.measurable.comp_aemeasurable (hmeas n)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hg_nn ω)]; exact min_le_left _ _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg_nn) hg_int 1
    rw [one_mul] at hmarkov
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hmarkov
    change (1 : ℝ) ≤ min 1 (|mpebSecondOrderT X σ α n ω - T n ω| / ε)
    exact le_min le_rfl ((one_le_div hε).mpr hω)
  have hR_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0) := by
    intro ε hε
    have hsum := tendsto_prob_zero_add hdiff_prob hmain.2.2.1 ε hε
    refine hsum.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    congr 2; ext ω
    have hR_eq : R n ω = (mpebSecondOrderT X σ α n ω - T n ω) + mpebSecondOrderRem α n := by
      dsimp only [R]; rw [hmain.1 n hn ω]; ring
    simp only [hR_eq]
  have hT_dist : TendstoInDistribution T atTop Z (fun _ ↦ P) P' := by
    have hT_meas : ∀ n, AEMeasurable (T n) P := fun n ↦ by
      have heq : T n = fun ω ↦
          2 * Real.sqrt (2 * Real.log (4 / α)) * Real.sqrt n *
            (empVarianceUnbiased X n ω - σ ^ 2) / (2 * σ) := by
        ext ω; exact mpebSecondOrderTZeroMean_def X σ α n ω
      exact (heq ▸ ((measurable_const.mul
        ((measurable_empVarianceUnbiased hX n).sub_const _)).div_const _)).aemeasurable
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hmain.2.2.2 hT_meas fun ε hε ↦ ?_
    refine (hdiff_prob ε hε).congr fun n ↦ ?_
    congr 2; ext ω
    change ε ≤ |mpebSecondOrderT X σ α n ω - T n ω| ↔
      ε ≤ dist (T n ω) (mpebSecondOrderT X σ α n ω)
    rw [Real.dist_eq, abs_sub_comm]
  exact ⟨fun n ω ↦ by dsimp only [R]; ring, hT_zero, hR_prob, hT_dist⟩

/-! ### 5. Counterexample refuting the literal variance in `prop:second-order-mpeb` -/

private noncomputable abbrev bernoulliQuarterMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 4, by norm_num⟩

private def bernoulliQuarterSeq (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then 1 else 0

private lemma bernoulliQuarter_measurable (k : ℕ) : Measurable (bernoulliQuarterSeq k) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (measurable_pi_apply k)

private lemma bernoulliQuarter_indep : iIndepFun bernoulliQuarterSeq bernoulliQuarterMeasure :=
  iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 4, by norm_num⟩)
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)

private lemma bernoulliQuarter_ident (k : ℕ) :
    IdentDistrib (bernoulliQuarterSeq k) (bernoulliQuarterSeq 0)
      bernoulliQuarterMeasure bernoulliQuarterMeasure := by
  have hmap : ∀ j, bernoulliQuarterMeasure.map (bernoulliQuarterSeq j) =
      (bernoulliMeasure true false ⟨1 / 4, by norm_num⟩).map
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) := fun j ↦ by
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let g : (ℕ → Bool) → Bool := fun ω ↦ ω j
    change bernoulliQuarterMeasure.map (f ∘ g) = _
    rw [← Measure.map_map (measurable_of_countable f) (measurable_pi_apply j),
      Measure.infinitePi_map_eval]
  exact ⟨(bernoulliQuarter_measurable k).aemeasurable, (bernoulliQuarter_measurable 0).aemeasurable,
    (hmap k).trans (hmap 0).symm⟩

private lemma bernoulliQuarter_bdd (k : ℕ) :
    ∀ᵐ ω ∂bernoulliQuarterMeasure, bernoulliQuarterSeq k ω ∈ Set.Icc (0 : ℝ) 1 :=
  Eventually.of_forall fun ω ↦ by simp only [bernoulliQuarterSeq]; cases ω k <;> norm_num

private lemma bernoulliQuarter_memLp4 : MemLp (bernoulliQuarterSeq 0) 4 bernoulliQuarterMeasure :=
  MemLp.of_bound (bernoulliQuarter_measurable 0).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by simp only [bernoulliQuarterSeq]; cases ω 0 <;> norm_num)

private lemma bernoulliQuarter_moments :
    (∫ ω, bernoulliQuarterSeq 0 ω ∂bernoulliQuarterMeasure) = 1 / 4 ∧
    variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure = 3 / 16 ∧
    (∫ ω, (bernoulliQuarterSeq 0 ω - 1 / 4) ^ 4 ∂bernoulliQuarterMeasure) = 21 / 256 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf_meas : Measurable f := measurable_of_countable f
  have hmap : bernoulliQuarterMeasure.map (fun ω : ℕ → Bool ↦ ω 0) =
      bernoulliMeasure true false ⟨1 / 4, by norm_num⟩ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 4, by norm_num⟩) 0
  have h1 : ∫ ω, bernoulliQuarterSeq 0 ω ∂bernoulliQuarterMeasure = 1 / 4 := by
    have h := (integral_map (μ := bernoulliQuarterMeasure) (measurable_pi_apply 0).aemeasurable
      hf_meas.aestronglyMeasurable).symm
    change ∫ ω, f (ω 0) ∂bernoulliQuarterMeasure = 1 / 4
    rw [h, hmap, integral_bernoulliMeasure]; norm_num [f]
  have h2 : ∫ ω, bernoulliQuarterSeq 0 ω ^ 2 ∂bernoulliQuarterMeasure = 1 / 4 := by
    have h := (integral_map (μ := bernoulliQuarterMeasure) (measurable_pi_apply 0).aemeasurable
      (hf_meas.pow_const 2).aestronglyMeasurable).symm
    change ∫ ω, (f (ω 0)) ^ 2 ∂bernoulliQuarterMeasure = 1 / 4
    rw [h, hmap, integral_bernoulliMeasure]; norm_num [f]
  have hvar : variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure = 3 / 16 := by
    have hv := variance_eq_sub (bernoulliQuarter_memLp4.mono_exponent (by norm_num))
    simp only [Pi.pow_apply] at hv; rw [hv, h1, h2]; norm_num
  have h4 : ∫ ω, (bernoulliQuarterSeq 0 ω - 1 / 4) ^ 4 ∂bernoulliQuarterMeasure = 21 / 256 := by
    have h := (integral_map (μ := bernoulliQuarterMeasure) (measurable_pi_apply 0).aemeasurable
      ((hf_meas.sub_const (1 / 4 : ℝ)).pow_const 4).aestronglyMeasurable).symm
    change ∫ ω, (f (ω 0) - 1 / 4) ^ 4 ∂bernoulliQuarterMeasure = 21 / 256
    rw [h, hmap, integral_bernoulliMeasure]; norm_num [f]
  exact ⟨h1, hvar, h4⟩

/-- **Refutation of the literal variance in `prop:second-order-mpeb`** (`newMain.tex:629, 2020`):
under all standing i.i.d. bounded-mean hypotheses (`[0, 1]` observations, `Var(X₀) > 0`,
`α ∈ (0, 1)`), no decomposition `secondOrderStat (mpebWidth X α) γ₁ = 14 log(4/α)/3 + T_n + R_n`
with `R_n → 0` in probability can have `T_n →_d N(0, 2 log(4/α) (μ₄ - σ⁴))` (missing `/ σ²`),
witnessed by i.i.d. `Bernoulli(1/4)` at `α = 1/2`. -/
theorem not_prop_second_order_mpeb_literal :
    ¬ (∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
        (X : ℕ → Ω → ℝ) (α : ℝ) (Z : Ω' → ℝ),
        (∀ k, Measurable (X k)) → iIndepFun X P →
        (∀ k, IdentDistrib (X k) (X 0) P P) →
        (∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) →
        0 < variance (X 0) P → 0 < α → α < 1 →
        HasLaw Z (gaussianReal 0
          (2 * Real.log (4 / α) *
            ((∫ ω, (X 0 ω - ∫ x, X 0 x ∂P) ^ 4 ∂P) -
              (variance (X 0) P) ^ 2)).toNNReal) P' →
        ∃ (T R : ℕ → Ω → ℝ),
          (∀ n, AEMeasurable (T n) P) ∧
          (∀ n ≥ 2, ∀ ω,
            secondOrderStat (mpebWidth X α)
              (2 * Real.sqrt (variance (X 0) P) * Real.sqrt (2 * Real.log (4 / α))) n ω =
              14 * Real.log (4 / α) / 3 + T n ω + R n ω) ∧
          (∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0)) ∧
          TendstoInDistribution T atTop Z (fun _ ↦ P) P') := by
  intro hclaim
  obtain ⟨hμ, hσ2, hμ4⟩ := bernoulliQuarter_moments
  set α : ℝ := 1 / 2
  set v_wrong : ℝ := 2 * Real.log (4 / α) * (21 / 256 - (3 / 16) ^ 2)
  set v_true : ℝ := 2 * Real.log (4 / α) * (21 / 256 - (3 / 16) ^ 2) / (3 / 16)
  have hlog_pos : 0 < Real.log (4 / α) := Real.log_pos (by norm_num [α])
  have hv_wrong_nn : 0 ≤ v_wrong := by
    have : (0 : ℝ) < 21 / 256 - (3 / 16) ^ 2 := by norm_num
    positivity
  have hv_true_nn : 0 ≤ v_true := div_nonneg hv_wrong_nn (by norm_num)
  let Pw : Measure ℝ := gaussianReal 0 v_wrong.toNNReal
  let Pt : Measure ℝ := gaussianReal 0 v_true.toNNReal
  have : IsProbabilityMeasure Pw := inferInstance
  have : IsProbabilityMeasure Pt := inferInstance
  have hZw : HasLaw (id : ℝ → ℝ) (gaussianReal 0
      (2 * Real.log (4 / α) *
        ((∫ ω, (bernoulliQuarterSeq 0 ω -
            ∫ x, bernoulliQuarterSeq 0 x ∂bernoulliQuarterMeasure) ^ 4
          ∂bernoulliQuarterMeasure) -
          (variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure) ^ 2)).toNNReal) Pw := by
    rw [hμ, hσ2, hμ4]; exact ⟨aemeasurable_id, by simp [Pw, v_wrong]⟩
  obtain ⟨T, R, _, hdecomp, hR_prob, hT_dist⟩ :=
    hclaim (ℕ → Bool) ℝ bernoulliQuarterMeasure Pw bernoulliQuarterSeq α id
      bernoulliQuarter_measurable bernoulliQuarter_indep bernoulliQuarter_ident
      bernoulliQuarter_bdd (by rw [hσ2]; norm_num) (by norm_num [α]) (by norm_num [α]) hZw
  have hZt : HasLaw (id : ℝ → ℝ) (gaussianReal 0
      (2 * Real.log (4 / α) *
        ((∫ ω, (bernoulliQuarterSeq 0 ω -
            ∫ x, bernoulliQuarterSeq 0 x ∂bernoulliQuarterMeasure) ^ 4
          ∂bernoulliQuarterMeasure) -
          (variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure) ^ 2) /
        variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure).toNNReal) Pt := by
    rw [hμ, hσ2, hμ4]; exact ⟨aemeasurable_id, by simp [Pt, v_true]⟩
  have hrepaired := prop_second_order_mpeb bernoulliQuarter_measurable
    bernoulliQuarter_indep bernoulliQuarter_ident bernoulliQuarter_memLp4
    (by rw [hσ2]; norm_num) (by norm_num [α]) (by norm_num [α]) hZt
  set γ₁ : ℝ := 2 * Real.sqrt (variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure) *
    Real.sqrt (2 * Real.log (4 / α))
  let S₀ : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦
    secondOrderStat (mpebWidth bernoulliQuarterSeq α) γ₁ n ω - 14 * Real.log (4 / α) / 3
  have hS₀_meas : ∀ n, AEMeasurable (S₀ n) bernoulliQuarterMeasure := fun n ↦ by
    have hm := measurable_empVarianceUnbiased bernoulliQuarter_measurable n
    have heq : S₀ n = fun ω ↦ (n : ℝ) *
        (2 * Real.sqrt (empVarianceUnbiased bernoulliQuarterSeq n ω) *
          Real.sqrt (2 * Real.log (4 / α) / n) +
          14 * Real.log (4 / α) / (3 * ((n : ℝ) - 1)) - γ₁ / Real.sqrt n) -
        14 * Real.log (4 / α) / 3 := by
      ext ω; dsimp only [S₀]; rw [secondOrderStat_def, mpebWidth_def]
    exact (heq ▸ (measurable_const.mul
      ((((measurable_const.mul hm.sqrt).mul_const _).add_const _).sub_const _)).sub_const _
      ).aemeasurable
  have hS₀_w : TendstoInDistribution S₀ atTop (id : ℝ → ℝ)
      (fun _ ↦ bernoulliQuarterMeasure) Pw := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hT_dist hS₀_meas fun ε hε ↦ ?_
    refine (hR_prob ε hε).congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    congr 2; ext ω
    have hsub : S₀ n ω - T n ω = R n ω := by dsimp only [S₀]; linarith [hdecomp n hn ω]
    simp only [Real.dist_eq, hsub]
  have hS₀_t : TendstoInDistribution S₀ atTop (id : ℝ → ℝ)
      (fun _ ↦ bernoulliQuarterMeasure) Pt := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hrepaired.2.2.2 hS₀_meas fun ε hε ↦ ?_
    refine (hrepaired.2.2.1 ε hε).congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    congr 2; ext ω
    have hsub : S₀ n ω - mpebSecondOrderT bernoulliQuarterSeq
        (Real.sqrt (variance (bernoulliQuarterSeq 0) bernoulliQuarterMeasure)) α n ω =
        mpebSecondOrderRem α n := by dsimp only [S₀]; linarith [hrepaired.1 n hn ω]
    simp only [Real.dist_eq, hsub]
  have huniq := tendsto_nhds_unique hS₀_w.tendsto hS₀_t.tendsto
  have hmeas_eq : Pw = Pt := by
    have := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ)) huniq
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using this
  have hv_eq : (v_wrong.toNNReal : ℝ) = (v_true.toNNReal : ℝ) := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := v_wrong.toNNReal)
    have h2 := variance_id_gaussianReal (μ := 0) (v := v_true.toNNReal)
    change variance id Pw = (v_wrong.toNNReal : ℝ) at h1
    change variance id Pt = (v_true.toNNReal : ℝ) at h2
    rw [← h1, hmeas_eq, h2]
  rw [Real.coe_toNNReal _ hv_wrong_nn, Real.coe_toNNReal _ hv_true_nn] at hv_eq
  dsimp only [v_wrong, v_true] at hv_eq
  have : (21 / 256 - (3 / 16) ^ 2 : ℝ) = 3 / 64 := by norm_num
  rw [this] at hv_eq
  linarith

end Papers.arxiv_2310_01547
