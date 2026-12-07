module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.SimplexBasic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Grand Canonical Partition Function, Measures, and Free Energy Laplace Limit

Single-site grand canonical partition function `grandCanonicalZ`, single-site and product Gibbs
measures (`grandCanonicalSingle`, `grandCanonicalFin`, `grandCanonicalInf`), extended-real and
real grand canonical free energy (`grandCanonicalFreeEnergy`, `grandCanonicalFreeEnergyPair`),
and the exact Laplace integral and log-limit of the microcanonical partition function
(`laplaceMicroPartitionFn`, `lintegral_laplaceMicroPartitionFn_of_notMem_domainA`,
`tendsto_log_laplaceMicroPartitionFn`) for `arXiv:2310.02899v2`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `sec:Heuristics` (`main.tex:170-215`): `grandCanonicalZ`, `grandCanonicalSingle`,
  `grandCanonicalFin`, `grandCanonicalInf`, `integral_id_grandCanonicalSingle`,
  `integral_abs_grandCanonicalSingle`.
- `sec:Main results` (`main.tex:345-367`): `grandCanonicalFreeEnergy`,
  `laplaceMicroPartitionFn`, `lintegral_laplaceMicroPartitionFn_of_notMem_domainA`,
  `tendsto_log_laplaceMicroPartitionFn`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Grand Canonical Partition Function and Measures -/

section GrandCanonicalMeasure

private lemma add_pos_of_mem_domainA {β μ : ℝ} (h : (β, μ) ∈ domainA) : 0 < μ + β := by
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2
  linarith

private lemma sub_pos_of_mem_domainA {β μ : ℝ} (h : (β, μ) ∈ domainA) : 0 < μ - β := by
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2
  linarith

private lemma sq_sub_sq_pos_of_mem_domainA {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    0 < μ ^ 2 - β ^ 2 := by
  rw [show μ ^ 2 - β ^ 2 = (μ + β) * (μ - β) by ring]
  exact mul_pos (add_pos_of_mem_domainA h) (sub_pos_of_mem_domainA h)

private lemma mem_domainA_iff_add_sub {β μ : ℝ} :
    (β, μ) ∈ domainA ↔ 0 < μ + β ∧ 0 < μ - β := by
  rw [mem_domainA_iff, abs_lt]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- Single-site grand canonical partition function `q(β, μ) = (μ + β)⁻¹ + (μ - β)⁻¹`. -/
noncomputable def grandCanonicalZ (β μ : ℝ) : ℝ :=
  1 / (μ + β) + 1 / (μ - β)

theorem grandCanonicalZ_def :
    grandCanonicalZ = fun β μ ↦ 1 / (μ + β) + 1 / (μ - β) := by rfl

@[simp]
theorem grandCanonicalZ_apply (β μ : ℝ) :
    grandCanonicalZ β μ = (μ + β)⁻¹ + (μ - β)⁻¹ := by
  rw [grandCanonicalZ_def]
  dsimp only
  rw [one_div, one_div]

/-- Strict positivity of `grandCanonicalZ β μ` on `domainA`. -/
theorem grandCanonicalZ_pos {β μ : ℝ} (h : (β, μ) ∈ domainA) : 0 < grandCanonicalZ β μ := by
  rw [grandCanonicalZ_apply]
  exact add_pos (inv_pos.mpr (add_pos_of_mem_domainA h))
    (inv_pos.mpr (sub_pos_of_mem_domainA h))

/-- Simplified rational form `q(β, μ) = 2 * μ / (μ ^ 2 - β ^ 2)` on `domainA`. -/
theorem grandCanonicalZ_eq_two_mul_div {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    grandCanonicalZ β μ = 2 * μ / (μ ^ 2 - β ^ 2) := by
  have h1 := add_pos_of_mem_domainA h
  have h2 := sub_pos_of_mem_domainA h
  rw [grandCanonicalZ_apply, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ h1.ne' h2.ne']
  rw [show (μ + β) * (μ - β) = μ ^ 2 - β ^ 2 by ring,
    show 1 * (μ - β) + (μ + β) * 1 = 2 * μ by ring]

/-- Single-site grand canonical Lebesgue density on `ℝ`. -/
noncomputable def grandCanonicalDensity (β μ : ℝ) (φ : ℝ) : ℝ≥0∞ := by
  classical
  exact if (β, μ) ∈ domainA then ENNReal.ofReal (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ)
  else 0

theorem grandCanonicalDensity_def :
    grandCanonicalDensity = fun β μ φ ↦ by
      classical
      exact if (β, μ) ∈ domainA then
        ENNReal.ofReal (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ)
      else 0 := by rfl

theorem grandCanonicalDensity_apply (β μ φ : ℝ) :
    grandCanonicalDensity β μ φ = by
      classical
      exact if (β, μ) ∈ domainA then
        ENNReal.ofReal (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ)
      else 0 := by rfl

@[simp]
theorem grandCanonicalDensity_of_mem {β μ : ℝ} (h : (β, μ) ∈ domainA) (φ : ℝ) :
    grandCanonicalDensity β μ φ =
      ENNReal.ofReal (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) := by
  classical
  rw [grandCanonicalDensity_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

@[simp]
theorem grandCanonicalDensity_of_notMem {β μ : ℝ} (h : (β, μ) ∉ domainA) (φ : ℝ) :
    grandCanonicalDensity β μ φ = 0 := by
  classical
  rw [grandCanonicalDensity_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

theorem measurable_grandCanonicalDensity (β μ : ℝ) : Measurable (grandCanonicalDensity β μ) := by
  classical
  by_cases h : (β, μ) ∈ domainA
  · have heq : grandCanonicalDensity β μ =
        fun φ ↦ ENNReal.ofReal (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) :=
      funext (grandCanonicalDensity_of_mem h)
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.mul measurable_id).sub (measurable_const.mul continuous_abs.measurable)
        ).exp).div_const _)
  · have heq : grandCanonicalDensity β μ = fun _ ↦ 0 :=
      funext (grandCanonicalDensity_of_notMem h)
    rw [heq]; exact measurable_const

/-- Single-site grand canonical measure on `ℝ`. -/
noncomputable def grandCanonicalSingle (β μ : ℝ) : Measure ℝ :=
  volume.withDensity (grandCanonicalDensity β μ)

theorem grandCanonicalSingle_def :
    grandCanonicalSingle = fun β μ ↦ volume.withDensity (grandCanonicalDensity β μ) := by rfl

@[simp]
theorem grandCanonicalSingle_apply (β μ : ℝ) :
    grandCanonicalSingle β μ = volume.withDensity (grandCanonicalDensity β μ) := by rfl

private lemma integrableOn_pow_exp_neg_abs_Ioi (k : ℕ) {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    IntegrableOn (fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|)) (Ioi 0) := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k (add_pos_of_mem_domainA h)).congr_fun
    (fun φ hφ ↦ ?_) measurableSet_Ioi
  rw [abs_of_pos (mem_Ioi.mp hφ), show -β * φ - μ * φ = -((μ + β) * φ) by ring]

private lemma integrableOn_pow_exp_neg_abs_Iic (k : ℕ) {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    IntegrableOn (fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|)) (Iic 0) := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (fun φ : ℝ ↦ -φ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext φ; simp
  have hint0 := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k (sub_pos_of_mem_domainA h)
  have hint_ici : IntegrableOn (fun φ : ℝ ↦ (-1 : ℝ) ^ k * (φ ^ k * Real.exp (-((μ - β) * φ))))
      (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint0.const_mul _
  have hcongr : IntegrableOn
      ((fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|)) ∘ fun φ : ℝ ↦ -φ) (Ici 0) := by
    refine hint_ici.congr_fun (fun φ hφ ↦ ?_) measurableSet_Ici
    simp only [Function.comp_apply, abs_neg, abs_of_nonneg (mem_Ici.mp hφ), neg_pow φ k]
    have hexp : -β * (-φ) - μ * φ = -((μ - β) * φ) := by ring
    rw [hexp, mul_assoc]
  rw [← hpre] at hcongr
  exact (hmp.integrableOn_comp_preimage measurableEmbedding_neg).mp hcongr

private lemma integral_pow_exp_neg_abs (k : ℕ) {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    (Integrable (fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|))) ∧
      (∫ φ : ℝ, φ ^ k * Real.exp (-β * φ - μ * |φ|) =
        (k.factorial : ℝ) / (μ + β) ^ (k + 1) +
          (-1 : ℝ) ^ k * (k.factorial : ℝ) / (μ - β) ^ (k + 1)) := by
  have hIoi := integrableOn_pow_exp_neg_abs_Ioi k h
  have hIic := integrableOn_pow_exp_neg_abs_Iic k h
  have hint : Integrable (fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|)) := by
    simpa only [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))] using hIic.union hIoi
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic hIoi]
  have hright : ∫ φ in Ioi (0 : ℝ), φ ^ k * Real.exp (-β * φ - μ * |φ|) =
      (k.factorial : ℝ) / (μ + β) ^ (k + 1) := by
    have heq : EqOn (fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|))
        (fun φ : ℝ ↦ φ ^ k * Real.exp (-((μ + β) * φ))) (Ioi 0) := fun φ hφ ↦ by
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hφ), show -β * φ - μ * φ = -((μ + β) * φ) by ring]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact TauCeti.integral_pow_mul_exp_neg_mul_Ioi k (add_pos_of_mem_domainA h)
  have hleft : ∫ φ in Iic (0 : ℝ), φ ^ k * Real.exp (-β * φ - μ * |φ|) =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) / (μ - β) ^ (k + 1) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun φ : ℝ ↦ -φ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext φ; simp
    have heq : EqOn (fun φ : ℝ ↦ (-φ) ^ k * Real.exp (-β * (-φ) - μ * |-φ|))
        (fun φ : ℝ ↦ (-1 : ℝ) ^ k * (φ ^ k * Real.exp (-((μ - β) * φ)))) (Ioi 0) := fun φ hφ ↦ by
      dsimp only
      rw [abs_neg, abs_of_pos (mem_Ioi.mp hφ), neg_pow φ k]
      have hexp : -β * (-φ) - μ * φ = -((μ - β) * φ) := by ring
      rw [hexp, mul_assoc]
    rw [← hmp.setIntegral_preimage_emb measurableEmbedding_neg
        (fun φ : ℝ ↦ φ ^ k * Real.exp (-β * φ - μ * |φ|)) (Iic 0),
      hpre, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi heq,
      integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi k (sub_pos_of_mem_domainA h),
      mul_div_assoc']
  rw [hleft, hright, add_comm]

/-- Normalization integral `∫ φ, exp (-β * φ - μ * |φ|) = grandCanonicalZ β μ` on `domainA`. -/
theorem integral_exp_neg_abs {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    ∫ φ : ℝ, Real.exp (-β * φ - μ * |φ|) = grandCanonicalZ β μ := by
  have h0 := (integral_pow_exp_neg_abs 0 h).2
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    one_div] at h0
  rw [grandCanonicalZ_apply, h0]

theorem integrable_exp_neg_abs {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    Integrable (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|)) := by
  simpa using (integral_pow_exp_neg_abs 0 h).1

/-- `grandCanonicalSingle β μ` is a probability measure whenever `(β, μ) ∈ domainA`. -/
theorem isProbabilityMeasure_grandCanonicalSingle {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    IsProbabilityMeasure (grandCanonicalSingle β μ) := by
  refine ⟨?_⟩
  rw [grandCanonicalSingle_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcongr : grandCanonicalDensity β μ =
      fun φ ↦ ENNReal.ofReal (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) :=
    funext (grandCanonicalDensity_of_mem h)
  rw [hcongr]
  have hZpos := grandCanonicalZ_pos h
  have hint : Integrable (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) :=
    (integrable_exp_neg_abs h).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun φ ↦
      div_nonneg (Real.exp_pos _).le hZpos.le),
    integral_div, integral_exp_neg_abs h, div_self hZpos.ne', ENNReal.ofReal_one]

private lemma integral_grandCanonicalSingle_eq {β μ : ℝ} (h : (β, μ) ∈ domainA)
    (g : ℝ → ℝ) :
    ∫ φ : ℝ, g φ ∂(grandCanonicalSingle β μ) =
      (grandCanonicalZ β μ)⁻¹ * ∫ φ : ℝ, Real.exp (-β * φ - μ * |φ|) * g φ := by
  rw [grandCanonicalSingle_apply,
    integral_withDensity_eq_integral_toReal_smul (measurable_grandCanonicalDensity β μ)
      (ae_of_all _ fun φ ↦ by
        rw [grandCanonicalDensity_of_mem h]; exact ENNReal.ofReal_lt_top)]
  have hZpos := grandCanonicalZ_pos h
  have hcongr : ∀ φ : ℝ, (grandCanonicalDensity β μ φ).toReal • g φ =
      (grandCanonicalZ β μ)⁻¹ * (Real.exp (-β * φ - μ * |φ|) * g φ) := fun φ ↦ by
    rw [grandCanonicalDensity_of_mem h, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le)]
    ring
  simp_rw [hcongr, integral_const_mul]

/-- First moment under `grandCanonicalSingle β μ`: `∫ φ, φ = -(2 * β) / (μ ^ 2 - β ^ 2)`. -/
theorem integral_id_grandCanonicalSingle {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    ∫ φ : ℝ, φ ∂(grandCanonicalSingle β μ) = -(2 * β) / (μ ^ 2 - β ^ 2) := by
  rw [integral_grandCanonicalSingle_eq h]
  have h1 := (integral_pow_exp_neg_abs 1 h).2
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  rw [show (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|) * φ) =
      fun φ ↦ φ * Real.exp (-β * φ - μ * |φ|) by funext φ; ring,
    h1, grandCanonicalZ_eq_two_mul_div h]
  have hadd := add_pos_of_mem_domainA h
  have hsub := sub_pos_of_mem_domainA h
  have hμ := pos_snd_of_mem_domainA h
  have hsq := sq_sub_sq_pos_of_mem_domainA h
  have hdiv : 1 / (μ + β) ^ 2 + (-1 : ℝ) * 1 / (μ - β) ^ 2 =
      -(4 * μ * β) / (μ ^ 2 - β ^ 2) ^ 2 := by
    rw [div_add_div _ _ (pow_ne_zero 2 hadd.ne') (pow_ne_zero 2 hsub.ne')]
    rw [show (μ + β) ^ 2 * (μ - β) ^ 2 = (μ ^ 2 - β ^ 2) ^ 2 by ring,
      show 1 * (μ - β) ^ 2 + (μ + β) ^ 2 * (-1 * 1) = -(4 * μ * β) by ring]
  rw [hdiv, inv_div]
  field_simp [hμ.ne', hsq.ne']
  ring

/-- Absolute first moment under `grandCanonicalSingle β μ`:
`∫ φ, |φ| = (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))`. -/
theorem integral_abs_grandCanonicalSingle {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    ∫ φ : ℝ, |φ| ∂(grandCanonicalSingle β μ) = (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)) := by
  rw [integral_grandCanonicalSingle_eq h]
  have hIoi := integrableOn_pow_exp_neg_abs_Ioi 1 h
  have hIic := integrableOn_pow_exp_neg_abs_Iic 1 h
  have hIoi_abs : IntegrableOn (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|) * |φ|) (Ioi 0) :=
    hIoi.congr_fun (fun φ hφ ↦ by simp [abs_of_pos (mem_Ioi.mp hφ), mul_comm]) measurableSet_Ioi
  have hIic_abs : IntegrableOn (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|) * |φ|) (Iic 0) :=
    (hIic.neg).congr_fun (fun φ hφ ↦ by
      simp [abs_of_nonpos (mem_Iic.mp hφ), mul_comm]) measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic_abs hIoi_abs]
  have hright : ∫ φ in Ioi (0 : ℝ), Real.exp (-β * φ - μ * |φ|) * |φ| = 1 / (μ + β) ^ 2 := by
    have heq : EqOn (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|) * |φ|)
        (fun φ : ℝ ↦ φ ^ 1 * Real.exp (-((μ + β) * φ))) (Ioi 0) := fun φ hφ ↦ by
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hφ), pow_one, mul_comm,
        show -β * φ - μ * φ = -((μ + β) * φ) by ring]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have ht := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (add_pos_of_mem_domainA h)
    simpa only [Nat.factorial_one, Nat.cast_one] using ht
  have hleft : ∫ φ in Iic (0 : ℝ), Real.exp (-β * φ - μ * |φ|) * |φ| = 1 / (μ - β) ^ 2 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun φ : ℝ ↦ -φ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext φ; simp
    have heq : EqOn (fun φ : ℝ ↦ Real.exp (-β * (-φ) - μ * |-φ|) * |-φ|)
        (fun φ : ℝ ↦ φ ^ 1 * Real.exp (-((μ - β) * φ))) (Ioi 0) := fun φ hφ ↦ by
      dsimp only
      rw [abs_neg, abs_of_pos (mem_Ioi.mp hφ), pow_one, mul_comm,
        show -β * (-φ) - μ * φ = -((μ - β) * φ) by ring]
    rw [← hmp.setIntegral_preimage_emb measurableEmbedding_neg
        (fun φ : ℝ ↦ Real.exp (-β * φ - μ * |φ|) * |φ|) (Iic 0),
      hpre, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi heq]
    have ht := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (sub_pos_of_mem_domainA h)
    simpa only [Nat.factorial_one, Nat.cast_one] using ht
  rw [hleft, hright, grandCanonicalZ_eq_two_mul_div h]
  have hadd := add_pos_of_mem_domainA h
  have hsub := sub_pos_of_mem_domainA h
  have hμ := pos_snd_of_mem_domainA h
  have hsq := sq_sub_sq_pos_of_mem_domainA h
  have hdiv : 1 / (μ - β) ^ 2 + 1 / (μ + β) ^ 2 =
      2 * (μ ^ 2 + β ^ 2) / (μ ^ 2 - β ^ 2) ^ 2 := by
    rw [div_add_div _ _ (pow_ne_zero 2 hsub.ne') (pow_ne_zero 2 hadd.ne')]
    rw [show (μ - β) ^ 2 * (μ + β) ^ 2 = (μ ^ 2 - β ^ 2) ^ 2 by ring,
      show 1 * (μ + β) ^ 2 + (μ - β) ^ 2 * 1 = 2 * (μ ^ 2 + β ^ 2) by ring]
  rw [hdiv, inv_div]
  field_simp [hμ.ne', hsq.ne']

theorem integrable_id_grandCanonicalSingle {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    Integrable (fun φ : ℝ ↦ φ) (grandCanonicalSingle β μ) := by
  have hint := (integral_pow_exp_neg_abs 1 h).1.div_const (grandCanonicalZ β μ)
  have hZpos := grandCanonicalZ_pos h
  let g : ℝ → ℝ≥0 := fun φ ↦ ⟨Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ,
    div_nonneg (Real.exp_pos _).le hZpos.le⟩
  have hdens : grandCanonicalDensity β μ = fun φ ↦ (g φ : ℝ≥0∞) := funext fun φ ↦ by
    rw [grandCanonicalDensity_of_mem h,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg (Real.exp_pos _).le hZpos.le)]
    rfl
  have hg_meas : Measurable g :=
    ((((measurable_const.mul measurable_id).sub (measurable_const.mul continuous_abs.measurable)
      ).exp).div_const _).subtype_mk
  rw [grandCanonicalSingle_apply, hdens,
    integrable_withDensity_iff_integrable_smul₀ hg_meas.aemeasurable]
  refine hint.congr (ae_of_all _ fun φ ↦ ?_)
  change φ ^ 1 * Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ =
    (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) * φ
  ring

theorem integrable_abs_grandCanonicalSingle {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    Integrable (fun φ : ℝ ↦ |φ|) (grandCanonicalSingle β μ) :=
  (integrable_id_grandCanonicalSingle h).abs

/-- Finite-volume grand canonical product measure on `Fin n → ℝ`. -/
noncomputable def grandCanonicalFin (n : ℕ) (β μ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ grandCanonicalSingle β μ

theorem grandCanonicalFin_def :
    grandCanonicalFin = fun n β μ ↦ Measure.pi fun _ : Fin n ↦ grandCanonicalSingle β μ := by
  rfl

@[simp]
theorem grandCanonicalFin_apply (n : ℕ) (β μ : ℝ) :
    grandCanonicalFin n β μ = Measure.pi fun _ : Fin n ↦ grandCanonicalSingle β μ := by rfl

theorem isProbabilityMeasure_grandCanonicalFin (n : ℕ) {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    IsProbabilityMeasure (grandCanonicalFin n β μ) := by
  have _ : IsProbabilityMeasure (grandCanonicalSingle β μ) :=
    isProbabilityMeasure_grandCanonicalSingle h
  rw [grandCanonicalFin_apply]
  infer_instance

/-- Infinite-volume grand canonical product measure `η(β, μ)` on `ℕ → ℝ`. -/
noncomputable def grandCanonicalInf (β μ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ grandCanonicalSingle β μ

theorem grandCanonicalInf_def :
    grandCanonicalInf = fun β μ ↦ Measure.infinitePi fun _ : ℕ ↦ grandCanonicalSingle β μ := by
  rfl

@[simp]
theorem grandCanonicalInf_apply (β μ : ℝ) :
    grandCanonicalInf β μ = Measure.infinitePi fun _ : ℕ ↦ grandCanonicalSingle β μ := by rfl

theorem isProbabilityMeasure_grandCanonicalInf {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    IsProbabilityMeasure (grandCanonicalInf β μ) := by
  have _ : IsProbabilityMeasure (grandCanonicalSingle β μ) :=
    isProbabilityMeasure_grandCanonicalSingle h
  rw [grandCanonicalInf_apply]
  infer_instance

/-- Marginal of `grandCanonicalInf β μ` along `projNat I` is the `I`-product of
`grandCanonicalSingle β μ`. -/
theorem map_projNat_grandCanonicalInf {β μ : ℝ} (h : (β, μ) ∈ domainA) (I : Finset ℕ) :
    (grandCanonicalInf β μ).map (projNat I) = Measure.pi fun _ : I ↦ grandCanonicalSingle β μ := by
  have _ : IsProbabilityMeasure (grandCanonicalSingle β μ) :=
    isProbabilityMeasure_grandCanonicalSingle h
  have hproj : projNat I = I.restrict := funext fun x ↦ funext fun i ↦ projNat_apply I x i
  rw [grandCanonicalInf_apply, hproj, Measure.infinitePi_map_restrict]

/-- Marginal of `grandCanonicalFin n β μ` along `projFin n I hI` matches the `I`-product
marginal of `grandCanonicalInf β μ`. -/
theorem map_projFin_grandCanonicalFin {n : ℕ} {β μ : ℝ} (h : (β, μ) ∈ domainA) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n) :
    (grandCanonicalFin n β μ).map (projFin n I hI) =
      Measure.pi fun _ : I ↦ grandCanonicalSingle β μ := by
  classical
  have _ : IsProbabilityMeasure (grandCanonicalSingle β μ) :=
    isProbabilityMeasure_grandCanonicalSingle h
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [grandCanonicalFin_apply,
    Measure.map_apply (continuous_projFin hI).measurable (MeasurableSet.univ_pi hs)]
  let ι : I ↪ Fin n := ⟨fun i ↦ ⟨i.1, hI i.1 i.2⟩, fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)⟩
  let t : Fin n → Set ℝ := fun j ↦ if hmem : ∃ i : I, ι i = j then s hmem.choose else Set.univ
  have hpre : projFin n I hI ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [mem_preimage, mem_univ_pi, projFin_apply, t]
    constructor
    · intro hx j
      split_ifs with hmem
      · have hspec := hmem.choose_spec
        have ⟨i, hi⟩ := hmem
        have heqi : hmem.choose = i := ι.injective (hspec.trans hi.symm)
        rw [heqi, ← hi]
        exact hx i
      · exact mem_univ _
    · intro hx i
      have hmem : ∃ i' : I, ι i' = ι i := ⟨i, rfl⟩
      have hx' := hx (ι i)
      rw [dite_eq_left hmem, ι.injective hmem.choose_spec] at hx'
      exact hx'
  rw [hpre, Measure.pi_pi]
  have hsplit : ∏ j : Fin n, grandCanonicalSingle β μ (t j) =
      ∏ j ∈ Finset.univ.map ι, grandCanonicalSingle β μ (t j) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ι))]
    intro j _ hj
    have hnot : ¬ ∃ i : I, ι i = j :=
      fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    dsimp only [t]
    rw [dite_eq_right hnot, measure_univ]
  rw [hsplit, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmem : ∃ i' : I, ι i' = ι i := ⟨i, rfl⟩
  dsimp only [t]
  rw [dite_eq_left hmem, ι.injective hmem.choose_spec]

end GrandCanonicalMeasure

/-! ### Grand Canonical Free Energy and Laplace Integral of `Z_n` -/

section FreeEnergyAndLaplace

/-- Extended-real grand canonical free energy `f : EuclideanSpace ℝ (Fin 2) → EReal`. -/
noncomputable def grandCanonicalFreeEnergy (v : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if (v 0, v 1) ∈ domainA then (Real.log (grandCanonicalZ (v 0) (v 1)) : EReal) else ⊤

theorem grandCanonicalFreeEnergy_def :
    grandCanonicalFreeEnergy = fun v : EuclideanSpace ℝ (Fin 2) ↦ by
      classical
      exact if (v 0, v 1) ∈ domainA then (Real.log (grandCanonicalZ (v 0) (v 1)) : EReal) else ⊤ :=
  by rfl

theorem grandCanonicalFreeEnergy_apply (v : EuclideanSpace ℝ (Fin 2)) :
    grandCanonicalFreeEnergy v = by
      classical
      exact if (v 0, v 1) ∈ domainA then (Real.log (grandCanonicalZ (v 0) (v 1)) : EReal) else ⊤ :=
  by rfl

@[simp]
theorem grandCanonicalFreeEnergy_of_mem {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ domainAE2) :
    grandCanonicalFreeEnergy v = (Real.log (grandCanonicalZ (v 0) (v 1)) : EReal) := by
  classical
  rw [grandCanonicalFreeEnergy_apply,
    ite_eq_left_iff.mpr (fun h' ↦ absurd (mem_domainAE2_iff.mp hv) h')]

@[simp]
theorem grandCanonicalFreeEnergy_of_notMem {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∉ domainAE2) :
    grandCanonicalFreeEnergy v = ⊤ := by
  classical
  rw [grandCanonicalFreeEnergy_apply,
    ite_eq_right_iff.mpr (fun h' ↦ absurd (mem_domainAE2_iff.mpr h') hv)]

theorem grandCanonicalFreeEnergy_prodToE2 {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    grandCanonicalFreeEnergy (prodToE2 (β, μ)) = (Real.log (grandCanonicalZ β μ) : EReal) := by
  have hv : prodToE2 (β, μ) ∈ domainAE2 := mem_domainAE2_iff.mpr (by simpa using h)
  rw [grandCanonicalFreeEnergy_of_mem hv, prodToE2_apply_zero, prodToE2_apply_one]

/-- Real-valued grand canonical free energy `f(β, μ) = log q(β, μ)` on pairs. -/
noncomputable def grandCanonicalFreeEnergyPair (β μ : ℝ) : ℝ :=
  Real.log (grandCanonicalZ β μ)

theorem grandCanonicalFreeEnergyPair_def :
    grandCanonicalFreeEnergyPair = fun β μ ↦ Real.log (grandCanonicalZ β μ) := by rfl

@[simp]
theorem grandCanonicalFreeEnergyPair_apply (β μ : ℝ) :
    grandCanonicalFreeEnergyPair β μ = Real.log (grandCanonicalZ β μ) := by rfl

private noncomputable def laplaceConeEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1 - q.2, q.1 + q.2)
  invFun p := ((p.2 + p.1) / 2, (p.2 - p.1) / 2)
  left_inv q := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

private lemma preimage_laplaceConeEquiv_domainA :
    ⇑laplaceConeEquiv ⁻¹' domainA = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext q
  simp only [mem_preimage, mem_prod, mem_Ioi]
  rw [show laplaceConeEquiv q = (q.1 - q.2, q.1 + q.2) from rfl, mem_domainA_iff_add_sub]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

private lemma measurePreserving_laplaceConeEquiv :
    MeasurePreserving (⇑laplaceConeEquiv) ((2 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)))
      (volume : Measure (ℝ × ℝ)) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin (Pi.basisFun ℝ (Fin 2))
    (Pi.basisFun ℝ (Fin 2)) !![1, -1; 1, 1]
  have hdetL : LinearMap.det L = 2 := by
    rw [LinearMap.det_toLin (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
    norm_num
  have hmpL := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := L) (by rw [hdetL]; norm_num)
  rw [hdetL] at hmpL
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hme := volume_preserving_finTwoArrow ℝ
  have hcomp : (⇑laplaceConeEquiv ∘ ⇑e) = ⇑e ∘ ⇑L := by
    funext x
    apply Prod.ext
    · change x 0 - x 1 = L x 0
      simp [L, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · change x 0 + x 1 = L x 1
      simp [L, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcont : Continuous (⇑laplaceConeEquiv) :=
    (continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)
  refine ⟨hcont.measurable, ?_⟩
  rw [Measure.map_smul, ← hme.map_eq, Measure.map_map hcont.measurable e.measurable, hcomp,
    ← Measure.map_map e.measurable (L.continuous_of_finiteDimensional.measurable), hmpL,
    Measure.map_smul, hme.map_eq, smul_smul,
    show (2 : ℝ≥0∞) * ENNReal.ofReal |(2 : ℝ)⁻¹| = 1 by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num,
    one_smul]
  · exact e.measurable.aemeasurable
  · exact hcont.measurable.aemeasurable

private lemma setLIntegral_laplaceConeEquiv (F : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in domainA, F p = 2 * ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F (laplaceConeEquiv q) := by
  let T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { laplaceConeEquiv with
      continuous_toFun := (continuous_fst.sub continuous_snd).prodMk
        (continuous_fst.add continuous_snd)
      continuous_invFun := ((continuous_snd.add continuous_fst).div_const 2).prodMk
        ((continuous_snd.sub continuous_fst).div_const 2) }
  have hmp := measurePreserving_laplaceConeEquiv
  rw [← hmp.setLIntegral_comp_preimage_emb T.toHomeomorph.measurableEmbedding F domainA,
    preimage_laplaceConeEquiv_domainA, Measure.restrict_smul, lintegral_smul_measure]
  rfl

private lemma setIntegral_laplaceConeEquiv (F : ℝ × ℝ → ℝ) :
    ∫ p in domainA, F p = 2 * ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F (laplaceConeEquiv q) := by
  let T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { laplaceConeEquiv with
      continuous_toFun := (continuous_fst.sub continuous_snd).prodMk
        (continuous_fst.add continuous_snd)
      continuous_invFun := ((continuous_snd.add continuous_fst).div_const 2).prodMk
        ((continuous_snd.sub continuous_fst).div_const 2) }
  have hmp := measurePreserving_laplaceConeEquiv
  rw [← hmp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding F domainA,
    preimage_laplaceConeEquiv_domainA, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofNat]
  rfl

/-- Exact Laplace integral of `Z_n(M, N)` over `domainA` (`main.tex:356-363`). -/
theorem laplaceMicroPartitionFn {n : ℕ} (hn : 2 ≤ n) {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    ∫ p in domainA, Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2 =
      grandCanonicalZ β μ ^ n - (μ + β)⁻¹ ^ n - (μ - β)⁻¹ ^ n := by
  rw [setIntegral_laplaceConeEquiv]
  have hcongr : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      Real.exp (-β * (laplaceConeEquiv q).1 - μ * (laplaceConeEquiv q).2) *
          microPartitionFn n (laplaceConeEquiv q).1 (laplaceConeEquiv q).2 =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n k : ℝ) *
            ((q.1 ^ (k - 1) * Real.exp (-((μ + β) * q.1))) / ((k - 1).factorial : ℝ)) *
            ((q.2 ^ (n - k - 1) * Real.exp (-((μ - β) * q.2))) /
              ((n - k - 1).factorial : ℝ)) := by
    intro q hq
    have hq_mem : (q.1 - q.2, q.1 + q.2) ∈ domainA := by
      rw [← preimage_laplaceConeEquiv_domainA] at hq; exact hq
    have hq1_eq : (laplaceConeEquiv q).1 = q.1 - q.2 := rfl
    have hq2_eq : (laplaceConeEquiv q).2 = q.1 + q.2 := rfl
    rw [hq1_eq, hq2_eq, microPartitionFn_eq_sum_of_mem_domainA_raw hn hq_mem]
    have hq1 : ((q.1 + q.2) + (q.1 - q.2)) / 2 = q.1 := by ring
    have hq2 : ((q.1 + q.2) - (q.1 - q.2)) / 2 = q.2 := by ring
    rw [hq1, hq2, mul_left_comm _ (1 / 2 : ℝ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : -β * (q.1 - q.2) - μ * (q.1 + q.2) =
        -((μ + β) * q.1) + -((μ - β) * q.2) := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hcongr,
    integral_const_mul, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  let term : ℕ → ℝ × ℝ → ℝ := fun k q ↦
    (Nat.choose n k : ℝ) *
      ((q.1 ^ (k - 1) * Real.exp (-((μ + β) * q.1))) / ((k - 1).factorial : ℝ)) *
      ((q.2 ^ (n - k - 1) * Real.exp (-((μ - β) * q.2))) / ((n - k - 1).factorial : ℝ))
  have hint_term : ∀ k ∈ Finset.Icc 1 (n - 1),
      IntegrableOn (term k) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := fun k _ ↦ by
    have h1 := ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k - 1)
      (add_pos_of_mem_domainA h)).div_const ((k - 1).factorial : ℝ)).const_mul
      (Nat.choose n k : ℝ)
    have h2 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n - k - 1)
      (sub_pos_of_mem_domainA h)).div_const ((n - k - 1).factorial : ℝ)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (h1.mul_prod h2).congr (ae_of_all _ fun q ↦ ?_)
    dsimp [term]
  have hsum_int := integral_finsetSum (Finset.Icc 1 (n - 1)) hint_term
  change ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∑ k ∈ Finset.Icc 1 (n - 1), term k q = _
  rw [hsum_int]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (n - 1), ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), term k q =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (Nat.choose n k : ℝ) * (μ + β)⁻¹ ^ k * (μ - β)⁻¹ ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    let f1 : ℝ → ℝ := fun x ↦ x ^ (k - 1) * Real.exp (-((μ + β) * x)) / ((k - 1).factorial : ℝ)
    let f2 : ℝ → ℝ := fun y ↦
      y ^ (n - k - 1) * Real.exp (-((μ - β) * y)) / ((n - k - 1).factorial : ℝ)
    have hcongr_k : ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), term k q =
        (Nat.choose n k : ℝ) *
          ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f1 q.1 * f2 q.2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun q _ ↦ ?_
      dsimp [term, f1, f2]; ring
    rw [hcongr_k, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul f1 f2]
    dsimp only [f1, f2]
    rw [integral_div, integral_div,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi (k - 1) (add_pos_of_mem_domainA h),
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - k - 1) (sub_pos_of_mem_domainA h)]
    have hk1 : (k - 1) + 1 = k := by omega
    have hk2 : (n - k - 1) + 1 = n - k := by omega
    rw [hk1, hk2]
    have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((n - k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcancel1 : ((k - 1).factorial : ℝ) / (μ + β) ^ k / ((k - 1).factorial : ℝ) =
        (μ + β)⁻¹ ^ k := by
      rw [div_div, mul_comm ((μ + β) ^ k), ← div_div, div_self hfac1, one_div, inv_pow]
    have hcancel2 : ((n - k - 1).factorial : ℝ) / (μ - β) ^ (n - k) /
        ((n - k - 1).factorial : ℝ) = (μ - β)⁻¹ ^ (n - k) := by
      rw [div_div, mul_comm ((μ - β) ^ (n - k)), ← div_div, div_self hfac2, one_div, inv_pow]
    rw [hcancel1, hcancel2, mul_assoc]
  rw [hsum_eq, grandCanonicalZ_apply, add_pow]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
        (μ + β)⁻¹ ^ k * (μ - β)⁻¹ ^ (n - k) * (Nat.choose n k : ℝ) =
      (μ - β)⁻¹ ^ n + (μ + β)⁻¹ ^ n +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n k : ℝ) * (μ + β)⁻¹ ^ k * (μ - β)⁻¹ ^ (n - k) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      mul_one]
    have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    conv_lhs =>
      arg 1
      rw [hrange, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_one]
    have hIcc : ∑ k ∈ Finset.range (n - 1),
        (μ + β)⁻¹ ^ (k + 1) * (μ - β)⁻¹ ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n k : ℝ) * (μ + β)⁻¹ ^ k * (μ - β)⁻¹ ^ (n - k) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, by
          have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ Nat.succ_inj.mp h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hk; omega), by
          have := Finset.mem_Icc.mp hk; omega⟩)
        (fun k _ ↦ by ring)
    rw [hIcc]
    ring
  linarith

/-- Divergence of the Laplace integral outside `domainA` (`main.tex:354`). -/
theorem lintegral_laplaceMicroPartitionFn_of_notMem_domainA {n : ℕ} (hn : 2 ≤ n) {β μ : ℝ}
    (h : (β, μ) ∉ domainA) :
    ∫⁻ p in domainA,
        ENNReal.ofReal (Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2) = ⊤ := by
  rw [setLIntegral_laplaceConeEquiv]
  have hsub : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal ((n / (2 * ((n - 2).factorial : ℝ))) *
          ((q.2 ^ (n - 2)) * Real.exp (-((μ + β) * q.1) - (μ - β) * q.2))) ≤
        ENNReal.ofReal (Real.exp (-β * (laplaceConeEquiv q).1 - μ * (laplaceConeEquiv q).2) *
          microPartitionFn n (laplaceConeEquiv q).1 (laplaceConeEquiv q).2) := by
    intro q hq
    refine ENNReal.ofReal_le_ofReal ?_
    have hq_mem : (q.1 - q.2, q.1 + q.2) ∈ domainA := by
      rw [← preimage_laplaceConeEquiv_domainA] at hq; exact hq
    have hq1 : 0 < q.1 := (mem_prod.mp hq).1
    have hq2 : 0 < q.2 := (mem_prod.mp hq).2
    have hq1_eq : (laplaceConeEquiv q).1 = q.1 - q.2 := rfl
    have hq2_eq : (laplaceConeEquiv q).2 = q.1 + q.2 := rfl
    rw [hq1_eq, hq2_eq, microPartitionFn_eq_sum_of_mem_domainA_raw hn hq_mem]
    have hx1 : ((q.1 + q.2) + (q.1 - q.2)) / 2 = q.1 := by ring
    have hx2 : ((q.1 + q.2) - (q.1 - q.2)) / 2 = q.2 := by ring
    rw [hx1, hx2]
    have hexp : -β * (q.1 - q.2) - μ * (q.1 + q.2) =
        -((μ + β) * q.1) - (μ - β) * q.2 := by ring
    rw [hexp]
    have hterm1 : (n / (2 * ((n - 2).factorial : ℝ))) * (q.2 ^ (n - 2)) ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n k : ℝ) * (q.1 ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (q.2 ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)) := by
      have h1mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsingle := Finset.single_le_sum (f := fun k ↦
          (Nat.choose n k : ℝ) * (q.1 ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (q.2 ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)))
          (fun k _ ↦ by positivity) h1mem
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        Nat.choose_one_right, show n - 1 - 1 = n - 2 by omega] at hsingle
      have hlhs : (n / (2 * ((n - 2).factorial : ℝ))) * (q.2 ^ (n - 2)) =
          (1 / 2 : ℝ) * ((n : ℝ) * (q.2 ^ (n - 2) / ((n - 2).factorial : ℝ))) := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left hsingle (by norm_num)
    calc (n / (2 * ((n - 2).factorial : ℝ))) *
            (q.2 ^ (n - 2) * Real.exp (-((μ + β) * q.1) - (μ - β) * q.2))
        = Real.exp (-((μ + β) * q.1) - (μ - β) * q.2) *
            ((n / (2 * ((n - 2).factorial : ℝ))) * (q.2 ^ (n - 2))) := by ring
      _ ≤ Real.exp (-((μ + β) * q.1) - (μ - β) * q.2) * _ :=
            mul_le_mul_of_nonneg_left hterm1 (Real.exp_pos _).le
  have htop_inner :
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-β * (laplaceConeEquiv q).1 - μ * (laplaceConeEquiv q).2) *
          microPartitionFn n (laplaceConeEquiv q).1 (laplaceConeEquiv q).2) = ⊤ := by
    rw [mem_domainA_iff_add_sub, not_and_or, not_lt, not_lt] at h
    rcases h with hle | hle
    · let c : ℝ := (n / (2 * ((n - 2).factorial : ℝ))) * Real.exp (-(max (μ - β) 0 * 2))
      have hc : 0 < c := by positivity
      have hbox : (Ioi (0 : ℝ) ×ˢ Ioo (1 : ℝ) 2) ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        Set.prod_mono_right fun y hy ↦ lt_trans zero_lt_one hy.1
      have hge : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (1 : ℝ) 2,
          ENNReal.ofReal c ≤
            ENNReal.ofReal (Real.exp (-β * (laplaceConeEquiv q).1 - μ * (laplaceConeEquiv q).2) *
              microPartitionFn n (laplaceConeEquiv q).1 (laplaceConeEquiv q).2) := fun q hq ↦ by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hsub q (hbox hq))
        have hq1 : 0 < q.1 := (mem_prod.mp hq).1
        have hq2 : q.2 ∈ Ioo (1 : ℝ) 2 := (mem_prod.mp hq).2
        have hexp1 : 1 ≤ Real.exp (-((μ + β) * q.1)) :=
          Real.one_le_exp (by nlinarith)
        have hpow2 : 1 ≤ q.2 ^ (n - 2) := one_le_pow₀ hq2.1.le
        have hexp2 : Real.exp (-(max (μ - β) 0 * 2)) ≤ Real.exp (-((μ - β) * q.2)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [le_max_left (μ - β) 0, le_max_right (μ - β) 0, hq2.1, hq2.2]
        have hsplit_exp : Real.exp (-((μ + β) * q.1) - (μ - β) * q.2) =
            Real.exp (-((μ + β) * q.1)) * Real.exp (-((μ - β) * q.2)) := by
          rw [sub_eq_add_neg, Real.exp_add]
        rw [hsplit_exp]
        dsimp [c]
        have hcoef : 0 ≤ (n / (2 * ((n - 2).factorial : ℝ))) := by positivity
        have hmul1 : 1 * Real.exp (-(max (μ - β) 0 * 2)) ≤
            Real.exp (-((μ + β) * q.1)) * Real.exp (-((μ - β) * q.2)) :=
          mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (by positivity)
        have hmul2 : 1 * (1 * Real.exp (-(max (μ - β) 0 * 2))) ≤
            q.2 ^ (n - 2) * (Real.exp (-((μ + β) * q.1)) * Real.exp (-((μ - β) * q.2))) :=
          mul_le_mul hpow2 hmul1 (by positivity) (by positivity)
        nlinarith [hmul2]
      have hvol : ∫⁻ _ in Ioi (0 : ℝ) ×ˢ Ioo (1 : ℝ) 2, ENNReal.ofReal c = ⊤ := by
        rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi,
          Real.volume_Ioo, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      refine eq_top_iff.mpr ?_
      rw [← hvol]
      exact (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hge).trans
        (lintegral_mono_set hbox)
    · let c : ℝ := (n / (2 * ((n - 2).factorial : ℝ))) * Real.exp (-(max (μ + β) 0 * 2))
      have hc : 0 < c := by positivity
      have hbox : (Ioo (1 : ℝ) 2 ×ˢ Ici (1 : ℝ)) ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        Set.prod_mono (fun x hx ↦ lt_trans zero_lt_one hx.1)
          (fun y hy ↦ lt_of_lt_of_le zero_lt_one hy)
      have hge : ∀ q ∈ Ioo (1 : ℝ) 2 ×ˢ Ici (1 : ℝ),
          ENNReal.ofReal c ≤
            ENNReal.ofReal (Real.exp (-β * (laplaceConeEquiv q).1 - μ * (laplaceConeEquiv q).2) *
              microPartitionFn n (laplaceConeEquiv q).1 (laplaceConeEquiv q).2) := fun q hq ↦ by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hsub q (hbox hq))
        have hq1 : q.1 ∈ Ioo (1 : ℝ) 2 := (mem_prod.mp hq).1
        have hq2 : 1 ≤ q.2 := (mem_prod.mp hq).2
        have hexp2 : 1 ≤ Real.exp (-((μ - β) * q.2)) :=
          Real.one_le_exp (by nlinarith)
        have hpow2 : 1 ≤ q.2 ^ (n - 2) := one_le_pow₀ hq2
        have hexp1 : Real.exp (-(max (μ + β) 0 * 2)) ≤ Real.exp (-((μ + β) * q.1)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [le_max_left (μ + β) 0, le_max_right (μ + β) 0, hq1.1, hq1.2]
        have hsplit_exp : Real.exp (-((μ + β) * q.1) - (μ - β) * q.2) =
            Real.exp (-((μ + β) * q.1)) * Real.exp (-((μ - β) * q.2)) := by
          rw [sub_eq_add_neg, Real.exp_add]
        rw [hsplit_exp]
        dsimp [c]
        have hcoef : 0 ≤ (n / (2 * ((n - 2).factorial : ℝ))) := by positivity
        have hmul1 : Real.exp (-(max (μ + β) 0 * 2)) * 1 ≤
            Real.exp (-((μ + β) * q.1)) * Real.exp (-((μ - β) * q.2)) :=
          mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
        have hmul2 : 1 * (Real.exp (-(max (μ + β) 0 * 2)) * 1) ≤
            q.2 ^ (n - 2) * (Real.exp (-((μ + β) * q.1)) * Real.exp (-((μ - β) * q.2))) :=
          mul_le_mul hpow2 hmul1 (by positivity) (by positivity)
        nlinarith [hmul2]
      have hvol : ∫⁻ _ in Ioo (1 : ℝ) 2 ×ˢ Ici (1 : ℝ), ENNReal.ofReal c = ⊤ := by
        rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
          Real.volume_Ici, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, one_mul,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      refine eq_top_iff.mpr ?_
      rw [← hvol]
      exact (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ici) hge).trans
        (lintegral_mono_set hbox)
  rw [htop_inner, ENNReal.mul_top (by norm_num)]

/-- Normalized log-Laplace limit `(1/n) log ∫_𝒜 exp(-βM - μN) Z_n(M,N) dMdN → log q(β, μ)`
(`main.tex:360-363`). -/
theorem tendsto_log_laplaceMicroPartitionFn {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ p in domainA,
        Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2))
      atTop (𝓝 (Real.log (grandCanonicalZ β μ))) := by
  have ha : 0 < (μ + β)⁻¹ := inv_pos.mpr (add_pos_of_mem_domainA h)
  have hb : 0 < (μ - β)⁻¹ := inv_pos.mpr (sub_pos_of_mem_domainA h)
  have hq : 0 < grandCanonicalZ β μ := grandCanonicalZ_pos h
  have hqa : (μ + β)⁻¹ / grandCanonicalZ β μ < 1 :=
    (div_lt_one hq).mpr (by rw [grandCanonicalZ_apply]; linarith)
  have hqb : (μ - β)⁻¹ / grandCanonicalZ β μ < 1 :=
    (div_lt_one hq).mpr (by rw [grandCanonicalZ_apply]; linarith)
  have hqa_nn : 0 ≤ (μ + β)⁻¹ / grandCanonicalZ β μ := div_nonneg ha.le hq.le
  have hqb_nn : 0 ≤ (μ - β)⁻¹ / grandCanonicalZ β μ := div_nonneg hb.le hq.le
  have hpow_a : Tendsto (fun n : ℕ ↦ ((μ + β)⁻¹ / grandCanonicalZ β μ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hqa_nn hqa
  have hpow_b : Tendsto (fun n : ℕ ↦ ((μ - β)⁻¹ / grandCanonicalZ β μ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hqb_nn hqb
  have h1 : Tendsto (fun n : ℕ ↦
      1 - ((μ + β)⁻¹ / grandCanonicalZ β μ) ^ n -
        ((μ - β)⁻¹ / grandCanonicalZ β μ) ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hpow_a).sub hpow_b
  have hcorr : Tendsto (fun n : ℕ ↦
      Real.log (1 - ((μ + β)⁻¹ / grandCanonicalZ β μ) ^ n -
        ((μ - β)⁻¹ / grandCanonicalZ β μ) ^ n)) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa only [Function.comp_def, Real.log_one] using hc
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun n : ℕ ↦ Real.log (grandCanonicalZ β μ) + (n : ℝ)⁻¹ *
      Real.log (1 - ((μ + β)⁻¹ / grandCanonicalZ β μ) ^ n -
        ((μ - β)⁻¹ / grandCanonicalZ β μ) ^ n))
      atTop (𝓝 (Real.log (grandCanonicalZ β μ))) := by
    simpa using tendsto_const_nhds.add (hinv_nat.mul hcorr)
  refine hterm.congr' ?_
  filter_upwards [eventually_ge_atTop 2, h1.eventually (Ioi_mem_nhds zero_lt_one)] with
    n hn hpos
  rw [laplaceMicroPartitionFn hn h]
  have hfac : grandCanonicalZ β μ ^ n - (μ + β)⁻¹ ^ n - (μ - β)⁻¹ ^ n =
      grandCanonicalZ β μ ^ n * (1 - ((μ + β)⁻¹ / grandCanonicalZ β μ) ^ n -
        ((μ - β)⁻¹ / grandCanonicalZ β μ) ^ n) := by
    rw [div_pow, div_pow]
    field_simp [(pow_ne_zero n hq.ne')]
  rw [hfac, Real.log_mul (pow_ne_zero n hq.ne') hpos.ne', Real.log_pow, mul_add]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

end FreeEnergyAndLaplace

end Papers.arxiv_2310_02899
