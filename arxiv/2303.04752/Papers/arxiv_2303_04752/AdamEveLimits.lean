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

public import Papers.arxiv_2303_04752.Distributions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Joint Adam–Eve Limit Degree Bounds (Lemma 2.2 and Dyadic Union Bound)

Analytic small-ball estimates for the joint limiting degree distribution `(D₁, D₂)` of Adam and
Eve conditionally on vertex `3` attaching to vertex `2`, from Section 2 of *Eve, Adam and the
Preferential Attachment Tree* (`arXiv:2303.04752`), proved under standard Lean axioms:

1. **Lemma 2.2 (`\label{lem:control_of_the_limit_degree}`)**: `lem_control_limit_degree_target`,
   establishing the four small-ball bounds for `(D₁, D₂)` under `adamEveLimitMeasure`.
2. **Dyadic union bound (`\label{eq:limitfirst}`)**: `target_adam_eve_not_in_limit_packet_le`,
   showing `P(D₁ D₂² ≤ ε and D₂ D₁² ≤ ε | 3 ~ 2) ≤ ε ^ (1 - η)` for every fixed `η ∈ (0, 1)` and
   all sufficiently small `ε > 0`.

## Main declarations

- `Papers.«arxiv-2303.04752».lem_control_limit_degree_target`,
  `Papers.«arxiv-2303.04752».target_adam_eve_not_in_limit_packet_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal NNReal

private theorem integrable_rpow_betaMeasure_three_one {q : ℝ} (hq : -3 < q) :
    Integrable (fun y : ℝ ↦ y ^ q) (betaMeasure 3 1) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  rw [TauCeti.Probability.integrable_betaMeasure_iff h3 h1]
  have hcongr : (fun y : ℝ ↦ betaPDFReal 3 1 y • y ^ q) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) 1).indicator fun y : ℝ ↦ 3 * y ^ (q + 2) := by
    have hne1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := ae_iff.2 (by simp)
    filter_upwards [hne1] with y hy1
    simp only [smul_eq_mul]
    by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have hy_lt1 : y < 1 := lt_of_le_of_ne hy.2 hy1
      rw [betaPDFReal_eq_gamma_div hy.1 hy_lt1, Real.Gamma_one, Real.Gamma_add_one (by norm_num)]
      have hγ : Real.Gamma (3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos h3).ne'
      have hy_pow : y ^ ((3 : ℝ) - 1) * y ^ q = y ^ (q + 2) := by
        rw [← Real.rpow_add hy.1]
        ring_nf
      simp only [sub_self, Real.rpow_zero, mul_one]
      calc
        (3 * Real.Gamma 3 / Real.Gamma 3 * y ^ ((3 : ℝ) - 1)) * y ^ q
            = 3 * (y ^ ((3 : ℝ) - 1) * y ^ q) := by field_simp [hγ]
        _ = 3 * y ^ (q + 2) := by rw [hy_pow]
    · rw [Set.indicator_of_notMem hy]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      have hpdf0 : betaPDFReal 3 1 y = 0 := by
        rw [betaPDFReal]
        split_ifs with h
        · rcases hy with hy0 | hy1' <;> linarith [h.1, h.2]
        · rfl
      simp [hpdf0]
  rw [integrable_congr hcongr, integrable_indicator_iff measurableSet_Ioc]
  exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q + 2)).1).const_mul 3

private theorem integrable_rpow_ggMeasure_five_two {q : ℝ} (hq : -5 < q) :
    Integrable (fun z : ℝ ↦ z ^ q) (ggMeasure 5 2) := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  rw [ggMeasure_def, TauCeti.Probability.integrable_rpow_generalizedGammaMeasure_iff
    (div_pos h5 zero_lt_two) zero_lt_one q]
  linarith

private theorem integral_betaMeasure_three_one_trunc_inv {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, (if y ≤ c then y ^ (-1 : ℝ) else 0) ∂betaMeasure 3 1 ≤ (3 / 2) * c ^ 2 := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [integral_betaMeasure_alpha_one h3]
  have hcongr : (∫ y in Set.Ioc (0 : ℝ) 1,
      3 * y ^ ((3 : ℝ) - 1) * (if y ≤ c then y ^ (-1 : ℝ) else 0)) =
      ∫ y in Set.Ioc (0 : ℝ) 1, (if y ≤ c then 3 * y else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    split_ifs with hyc
    · have hyp : y ^ ((3 : ℝ) - 1) * y ^ (-1 : ℝ) = y := by
        rw [← Real.rpow_add hy.1]
        norm_num
      calc
        3 * y ^ ((3 : ℝ) - 1) * y ^ (-1 : ℝ) = 3 * (y ^ ((3 : ℝ) - 1) * y ^ (-1 : ℝ)) := by ring
        _ = 3 * y := by rw [hyp]
    · simp
  rw [hcongr]
  rcases le_or_gt 1 c with hc1 | hc1
  · have h1 : (∫ y in Set.Ioc (0 : ℝ) 1, (if y ≤ c then 3 * y else 0)) =
        ∫ y in (0 : ℝ)..1, 3 * y := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ite_eq_left (hy.2.trans hc1)
    rw [h1]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (3 / 2) * s ^ 2) (3 * y) y := by
      intro y _
      convert ((hasDerivAt_pow 2 y).const_mul (3 / 2 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    have hcsq : 1 ≤ c ^ 2 := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ c * c := by gcongr
        _ = c ^ 2 := by ring
    simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, mul_zero,
      sub_zero]
    linarith
  · have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) c ∪ Set.Ioc c 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hc.le hc1.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioc c 1) := Set.Ioc_disjoint_Ioc.2 (by simp)
    have hint_on : IntegrableOn (fun y : ℝ ↦ if y ≤ c then 3 * y else 0) (Set.Ioc (0 : ℝ) 1) := by
      have h : IntegrableOn ((Set.Iic c).indicator fun y : ℝ ↦ 3 * y) (Set.Ioc (0 : ℝ) 1) :=
        ((by fun_prop : Continuous fun y : ℝ ↦ 3 * y).integrableOn_Ioc).indicator measurableSet_Iic
      refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioc
      simp [Set.indicator_apply]
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hint_on.mono_set (Set.Ioc_subset_Ioc_right hc1.le))
      (hint_on.mono_set (Set.Ioc_subset_Ioc_left hc.le))]
    have hleft : (∫ y in Set.Ioc (0 : ℝ) c, (if y ≤ c then 3 * y else 0)) =
        ∫ y in (0 : ℝ)..c, 3 * y := by
      rw [intervalIntegral.integral_of_le hc.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ite_eq_left hy.2
    have hright : (∫ y in Set.Ioc c 1, (if y ≤ c then 3 * y else 0)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ite_eq_right (not_le.2 hy.1)
    rw [hleft, hright, add_zero]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) c, HasDerivAt (fun s : ℝ ↦ (3 / 2) * s ^ 2) (3 * y) y := by
      intro y _
      convert ((hasDerivAt_pow 2 y).const_mul (3 / 2 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 c)]
    simp

private theorem integral_betaMeasure_three_one_trunc_rpow_neg_two {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, (if y ≤ c then y ^ (-2 : ℝ) else 0) ∂betaMeasure 3 1 ≤ 3 * c := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [integral_betaMeasure_alpha_one h3]
  have hcongr : (∫ y in Set.Ioc (0 : ℝ) 1,
      3 * y ^ ((3 : ℝ) - 1) * (if y ≤ c then y ^ (-2 : ℝ) else 0)) =
      ∫ y in Set.Ioc (0 : ℝ) 1, (if y ≤ c then (3 : ℝ) else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    split_ifs with hyc
    · have hyp : y ^ ((3 : ℝ) - 1) * y ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_add hy.1]
        norm_num
      calc
        3 * y ^ ((3 : ℝ) - 1) * y ^ (-2 : ℝ) = 3 * (y ^ ((3 : ℝ) - 1) * y ^ (-2 : ℝ)) := by ring
        _ = 3 := by rw [hyp, mul_one]
    · simp
  rw [hcongr]
  rcases le_or_gt 1 c with hc1 | hc1
  · have h1 : (∫ y in Set.Ioc (0 : ℝ) 1, (if y ≤ c then (3 : ℝ) else 0)) =
        ∫ _ in Set.Ioc (0 : ℝ) 1, (3 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ite_eq_left (hy.2.trans hc1)
    rw [h1, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, smul_eq_mul]
    linarith
  · have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) c ∪ Set.Ioc c 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc hc.le hc1.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioc c 1) := Set.Ioc_disjoint_Ioc.2 (by simp)
    have hint_on : IntegrableOn (fun y : ℝ ↦ if y ≤ c then (3 : ℝ) else 0) (Set.Ioc (0 : ℝ) 1) := by
      refine Integrable.mono'
        (integrableOn_const (C := (3 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_)
      split_ifs <;> norm_num
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hint_on.mono_set (Set.Ioc_subset_Ioc_right hc1.le))
      (hint_on.mono_set (Set.Ioc_subset_Ioc_left hc.le))]
    have hleft : (∫ y in Set.Ioc (0 : ℝ) c, (if y ≤ c then (3 : ℝ) else 0)) =
        ∫ _ in Set.Ioc (0 : ℝ) c, (3 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ite_eq_left hy.2
    have hright : (∫ y in Set.Ioc c 1, (if y ≤ c then (3 : ℝ) else 0)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ite_eq_right (not_le.2 hy.1)
    rw [hleft, hright, add_zero, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul, mul_comm]

private theorem measureReal_prod_eq_integral_swap {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real {x | (x, y) ∈ S} ∂ν := by
  rw [measureReal_def, Measure.prod_apply_symm hS]
  have hmeas : Measurable fun y : β ↦ μ ((Prod.mk · y) ⁻¹' S) :=
    measurable_measure_prodMk_right hS
  have hfin : ∀ᵐ y ∂ν, μ ((Prod.mk · y) ⁻¹' S) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ measure_ne_top μ _
  have hsec_eq : (fun y : β ↦ μ.real {x | (x, y) ∈ S}) =
      fun y : β ↦ μ.real ((Prod.mk · y) ⁻¹' S) := rfl
  rw [hsec_eq, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hmeas.ennreal_toReal.aestronglyMeasurable)]
  congr 1
  refine lintegral_congr_ae (hfin.mono fun y hy ↦ ?_)
  exact (ENNReal.ofReal_toReal hy).symm

private instance instIsProbabilityMeasureBetaOneTwo : IsProbabilityMeasure (betaMeasure 1 2) :=
  isProbabilityMeasureBeta zero_lt_one zero_lt_two

private instance instIsProbabilityMeasureBetaThreeOne : IsProbabilityMeasure (betaMeasure 3 1) :=
  isProbabilityMeasureBeta (by norm_num) zero_lt_one

private instance instIsProbabilityMeasureGGFiveTwo : IsProbabilityMeasure (ggMeasure 5 2) :=
  isProbabilityMeasure_ggMeasure (by norm_num) zero_lt_two

private lemma ae_mem_Ioo_and_pos_beta_gg :
    ∀ᵐ q : ℝ × ℝ ∂((betaMeasure 3 1).prod (ggMeasure 5 2)),
      q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < q.2 := by
  have hae_y : ∀ᵐ q : ℝ × ℝ ∂((betaMeasure 3 1).prod (ggMeasure 5 2)),
      q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure 3 1)
  have hae_z : ∀ᵐ q : ℝ × ℝ ∂((betaMeasure 3 1).prod (ggMeasure 5 2)), 0 < q.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_pos_ggMeasure 5 2)
  exact hae_y.and hae_z

private theorem control_bound_one (a b ε : ℝ) (hab : b < a)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    adamEveLimitMeasure.real
      {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε ^ a ∧ eveLimitDegreeFun p ≤ ε ^ b} ≤
      (12 * ∫ z : ℝ, z ^ (-3 : ℝ) ∂ggMeasure 5 2) * ε ^ (a + 2 * b) := by
  let μYZ := (betaMeasure 3 1).prod (ggMeasure 5 2)
  let S : Set (ℝ × ℝ × ℝ) :=
    {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε ^ a ∧ eveLimitDegreeFun p ≤ ε ^ b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le (by fun_prop : Measurable adamLimitDegreeFun) measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable eveLimitDegreeFun) measurable_const)
  rw [adamEveLimitMeasure_def, measureReal_prod_eq_integral_swap _ _ hS_meas]
  let g : ℝ × ℝ → ℝ := fun q ↦
    (2 * ε ^ a * |q.2| ^ (-1 : ℝ)) * (if q.1 ≤ 2 * ε ^ b / |q.2| then |q.1| ^ (-1 : ℝ) else 0)
  have hint_y1 : Integrable (fun y : ℝ ↦ |y| ^ (-1 : ℝ)) (betaMeasure 3 1) := by
    refine (integrable_rpow_betaMeasure_three_one (by norm_num : (-3 : ℝ) < -1)).congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 3 1] with y hy
    rw [abs_of_pos hy.1]
  have hint_z1 : Integrable (fun z : ℝ ↦ |z| ^ (-1 : ℝ)) (ggMeasure 5 2) := by
    refine (integrable_rpow_ggMeasure_five_two (by norm_num : (-5 : ℝ) < -1)).congr ?_
    filter_upwards [ae_pos_ggMeasure 5 2] with z hz
    rw [abs_of_pos hz]
  have hg_meas : Measurable g := by
    have habs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
    refine (measurable_const.mul ((habs.comp measurable_snd).pow_const (-1 : ℝ))).mul ?_
    exact Measurable.ite
      (measurableSet_le measurable_fst (measurable_const.div (habs.comp measurable_snd)))
      ((habs.comp measurable_fst).pow_const (-1 : ℝ)) measurable_const
  have hg_int : Integrable g μYZ := by
    refine ((hint_y1.mul_prod hint_z1).const_mul (2 * ε ^ a)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    have hy_nn : 0 ≤ |q.1| ^ (-1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hz_nn : 0 ≤ |q.2| ^ (-1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hg_nn : 0 ≤ g q := by dsimp [g]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg hg_nn]
    dsimp [g]
    split_ifs
    · have heq : (2 * ε ^ a * |q.2| ^ (-1 : ℝ)) * |q.1| ^ (-1 : ℝ) =
          (2 * ε ^ a) * (|q.1| ^ (-1 : ℝ) * |q.2| ^ (-1 : ℝ)) := by ring
      rw [heq]
    · simp only [mul_zero]
      positivity
  have h_ae_yz : ∀ᵐ q : ℝ × ℝ ∂μYZ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ≤ g q := by
    filter_upwards [ae_mem_Ioo_and_pos_beta_gg] with q ⟨hy, hz⟩
    have hy0 : 0 < q.1 := hy.1
    have hyz : 0 < q.1 * q.2 := mul_pos hy0 hz
    by_cases hsum : q.1 * q.2 ≤ 2 * ε ^ b
    · have hsub : {x : ℝ | (x, q) ∈ S} ⊆ Set.Iic (ε ^ a / (q.1 * q.2)) := by
        intro x hx
        have hx1 : x * (q.1 * q.2) ≤ ε ^ a := by
          have hraw := hx.1
          simp only [adamLimitDegreeFun_def] at hraw
          linarith [show x * q.1 * q.2 = x * (q.1 * q.2) by ring]
        exact (le_div_iff₀ hyz).2 hx1
      have hsec : (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ≤ 2 * (ε ^ a / (q.1 * q.2)) :=
        (measureReal_mono hsub).trans (betaMeasure_one_two_real_Iic_le (by positivity))
      have hy_le : q.1 ≤ 2 * ε ^ b / |q.2| := by
        rw [abs_of_pos hz, le_div_iff₀ hz]
        exact hsum
      have hy_inv : |q.1| ^ (-1 : ℝ) = q.1⁻¹ := by rw [abs_of_pos hy0, Real.rpow_neg_one]
      have hz_inv : |q.2| ^ (-1 : ℝ) = q.2⁻¹ := by rw [abs_of_pos hz, Real.rpow_neg_one]
      refine hsec.trans_eq ?_
      dsimp [g]
      rw [ite_eq_left hy_le, hy_inv, hz_inv, div_eq_mul_inv, mul_inv]
      ring
    · push Not at hsum
      have hemp : {x : ℝ | (x, q) ∈ S} = ∅ := by
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le,
          adamLimitDegreeFun_def, eveLimitDegreeFun_def]
        intro hx1
        by_contra hle2
        push Not at hle2
        have hx1' : x * (q.1 * q.2) ≤ ε ^ a := by
          linarith [show x * q.1 * q.2 = x * (q.1 * q.2) by ring]
        have hx2' : (1 - x) * (q.1 * q.2) ≤ ε ^ b := by
          linarith [show (1 - x) * q.1 * q.2 = (1 - x) * (q.1 * q.2) by ring]
        have heps_le : ε ^ a ≤ ε ^ b := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hab.le
        have hadd : q.1 * q.2 ≤ ε ^ a + ε ^ b := by linarith
        linarith
      rw [hemp, measureReal_empty]
      have hy_nn : 0 ≤ |q.1| ^ (-1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have hz_nn : 0 ≤ |q.2| ^ (-1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      dsimp [g]
      split_ifs <;> positivity
  have hint_le : (∫ q : ℝ × ℝ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ∂μYZ) ≤
      ∫ q : ℝ × ℝ, g q ∂μYZ := by
    refine integral_mono_ae ?_ hg_int h_ae_yz
    have hsec_meas :=
      ((measurable_measure_prodMk_right (μ := betaMeasure 1 2) hS_meas).ennreal_toReal)
    exact hg_int.mono' hsec_meas.aestronglyMeasurable
      (h_ae_yz.mono fun q hq ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hq)
  rw [MeasureTheory.integral_prod_symm g hg_int] at hint_le
  have hint_z3 : Integrable (fun z : ℝ ↦ z ^ (-3 : ℝ)) (ggMeasure 5 2) :=
    integrable_rpow_ggMeasure_five_two (by norm_num)
  have houter : (∫ z : ℝ, (∫ y : ℝ, g (y, z) ∂betaMeasure 3 1) ∂ggMeasure 5 2) ≤
      ∫ z : ℝ, (12 * ε ^ (a + 2 * b)) * z ^ (-3 : ℝ) ∂ggMeasure 5 2 := by
    refine integral_mono_ae ?_ (hint_z3.const_mul _) ?_
    · exact hg_int.integral_prod_right
    · filter_upwards [ae_pos_ggMeasure 5 2] with z hz
      have hcongr_y : (∫ y : ℝ, g (y, z) ∂betaMeasure 3 1) =
          (2 * ε ^ a * z ^ (-1 : ℝ)) *
            ∫ y : ℝ, (if y ≤ 2 * ε ^ b / z then y ^ (-1 : ℝ) else 0) ∂betaMeasure 3 1 := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 3 1] with y hy
        dsimp [g]
        rw [abs_of_pos hz, abs_of_pos hy.1]
      rw [hcongr_y]
      have htrunc := integral_betaMeasure_three_one_trunc_inv (c := 2 * ε ^ b / z) (by positivity)
      calc
        (2 * ε ^ a * z ^ (-1 : ℝ)) *
            ∫ y : ℝ, (if y ≤ 2 * ε ^ b / z then y ^ (-1 : ℝ) else 0) ∂betaMeasure 3 1
            ≤ (2 * ε ^ a * z ^ (-1 : ℝ)) * ((3 / 2) * (2 * ε ^ b / z) ^ 2) := by gcongr
        _ = (12 * ε ^ (a + 2 * b)) * z ^ (-3 : ℝ) := by
              rw [Real.rpow_add hε0, mul_comm (2 : ℝ) b, Real.rpow_mul hε0.le]
              have hz1 : z ^ (-1 : ℝ) = z⁻¹ := Real.rpow_neg_one z
              have hz3 : z ^ (-3 : ℝ) = (z⁻¹) ^ 3 := by
                rw [Real.rpow_neg hz.le, Real.rpow_ofNat, inv_pow]
              rw [hz1, hz3, Real.rpow_two, div_pow]
              ring
  refine hint_le.trans (houter.trans_eq ?_)
  rw [integral_const_mul]
  ring

private theorem control_bound_two (ε : ℝ) (hε0 : 0 < ε) :
    adamEveLimitMeasure.real {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε} ≤
      (2 * (∫ y : ℝ, y ^ (-1 : ℝ) ∂betaMeasure 3 1) *
        (∫ z : ℝ, z ^ (-1 : ℝ) ∂ggMeasure 5 2)) * ε := by
  let μYZ := (betaMeasure 3 1).prod (ggMeasure 5 2)
  let S : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (by fun_prop : Measurable adamLimitDegreeFun) measurable_const
  rw [adamEveLimitMeasure_def, measureReal_prod_eq_integral_swap _ _ hS_meas]
  have hint_y1 : Integrable (fun y : ℝ ↦ y ^ (-1 : ℝ)) (betaMeasure 3 1) :=
    integrable_rpow_betaMeasure_three_one (by norm_num)
  have hint_z1 : Integrable (fun z : ℝ ↦ z ^ (-1 : ℝ)) (ggMeasure 5 2) :=
    integrable_rpow_ggMeasure_five_two (by norm_num)
  let g : ℝ × ℝ → ℝ := fun q ↦ (2 * ε) * (q.1 ^ (-1 : ℝ) * q.2 ^ (-1 : ℝ))
  have hg_int : Integrable g μYZ := (hint_y1.mul_prod hint_z1).const_mul (2 * ε)
  have h_ae : ∀ᵐ q : ℝ × ℝ ∂μYZ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ≤ g q := by
    filter_upwards [ae_mem_Ioo_and_pos_beta_gg] with q ⟨hy, hz⟩
    have hyz : 0 < q.1 * q.2 := mul_pos hy.1 hz
    have hsub : {x : ℝ | (x, q) ∈ S} ⊆ Set.Iic (ε / (q.1 * q.2)) := by
      intro x hx
      have hx' : x * (q.1 * q.2) ≤ ε := by
        have hraw : x * q.1 * q.2 ≤ ε := hx
        linarith [show x * q.1 * q.2 = x * (q.1 * q.2) by ring]
      exact (le_div_iff₀ hyz).2 hx'
    refine ((measureReal_mono hsub).trans
      (betaMeasure_one_two_real_Iic_le (by positivity))).trans_eq ?_
    dsimp [g]
    rw [Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv, mul_inv]
    ring
  have hint_le : (∫ q : ℝ × ℝ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ∂μYZ) ≤
      ∫ q : ℝ × ℝ, g q ∂μYZ := by
    refine integral_mono_ae ?_ hg_int h_ae
    have hsec_meas :=
      ((measurable_measure_prodMk_right (μ := betaMeasure 1 2) hS_meas).ennreal_toReal)
    exact hg_int.mono' hsec_meas.aestronglyMeasurable
      (h_ae.mono fun q hq ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hq)
  refine hint_le.trans_eq ?_
  dsimp [g]
  rw [integral_const_mul,
    integral_prod_mul (f := fun y : ℝ ↦ y ^ (-1 : ℝ)) (g := fun z : ℝ ↦ z ^ (-1 : ℝ))]
  ring

private theorem control_bound_three (a b ε : ℝ) (hab : b < a)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    adamEveLimitMeasure.real
      {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ ε ^ a ∧ adamLimitDegreeFun p ≤ ε ^ b} ≤
      (6 * ∫ z : ℝ, z ^ (-3 : ℝ) ∂ggMeasure 5 2) * ε ^ (2 * a + b) := by
  let μYZ := (betaMeasure 3 1).prod (ggMeasure 5 2)
  let S : Set (ℝ × ℝ × ℝ) :=
    {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ ε ^ a ∧ adamLimitDegreeFun p ≤ ε ^ b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le (by fun_prop : Measurable eveLimitDegreeFun) measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable adamLimitDegreeFun) measurable_const)
  rw [adamEveLimitMeasure_def, measureReal_prod_eq_integral_swap _ _ hS_meas]
  let g : ℝ × ℝ → ℝ := fun q ↦
    (ε ^ (2 * a) * |q.2| ^ (-2 : ℝ)) * (if q.1 ≤ 2 * ε ^ b / |q.2| then |q.1| ^ (-2 : ℝ) else 0)
  have hint_y2 : Integrable (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) (betaMeasure 3 1) := by
    refine (integrable_rpow_betaMeasure_three_one (by norm_num : (-3 : ℝ) < -2)).congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 3 1] with y hy
    rw [abs_of_pos hy.1]
  have hint_z2 : Integrable (fun z : ℝ ↦ |z| ^ (-2 : ℝ)) (ggMeasure 5 2) := by
    refine (integrable_rpow_ggMeasure_five_two (by norm_num : (-5 : ℝ) < -2)).congr ?_
    filter_upwards [ae_pos_ggMeasure 5 2] with z hz
    rw [abs_of_pos hz]
  have hg_meas : Measurable g := by
    have habs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
    refine (measurable_const.mul ((habs.comp measurable_snd).pow_const (-2 : ℝ))).mul ?_
    exact Measurable.ite
      (measurableSet_le measurable_fst (measurable_const.div (habs.comp measurable_snd)))
      ((habs.comp measurable_fst).pow_const (-2 : ℝ)) measurable_const
  have hg_int : Integrable g μYZ := by
    refine ((hint_y2.mul_prod hint_z2).const_mul (ε ^ (2 * a))).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    have hy_nn : 0 ≤ |q.1| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hz_nn : 0 ≤ |q.2| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hg_nn : 0 ≤ g q := by dsimp [g]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg hg_nn]
    dsimp [g]
    split_ifs
    · have heq : (ε ^ (2 * a) * |q.2| ^ (-2 : ℝ)) * |q.1| ^ (-2 : ℝ) =
          ε ^ (2 * a) * (|q.1| ^ (-2 : ℝ) * |q.2| ^ (-2 : ℝ)) := by ring
      rw [heq]
    · simp only [mul_zero]
      positivity
  have h_ae_yz : ∀ᵐ q : ℝ × ℝ ∂μYZ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ≤ g q := by
    filter_upwards [ae_mem_Ioo_and_pos_beta_gg] with q ⟨hy, hz⟩
    have hy0 : 0 < q.1 := hy.1
    have hyz : 0 < q.1 * q.2 := mul_pos hy0 hz
    by_cases hsum : q.1 * q.2 ≤ 2 * ε ^ b
    · have hsub : {x : ℝ | (x, q) ∈ S} ⊆ {x : ℝ | 1 - x ≤ ε ^ a / (q.1 * q.2)} := by
        intro x hx
        have hx1 : (1 - x) * (q.1 * q.2) ≤ ε ^ a := by
          have hraw := hx.1
          simp only [eveLimitDegreeFun_def] at hraw
          linarith [show (1 - x) * q.1 * q.2 = (1 - x) * (q.1 * q.2) by ring]
        exact (le_div_iff₀ hyz).2 hx1
      have hsec : (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ≤ (ε ^ a / (q.1 * q.2)) ^ 2 :=
        (measureReal_mono hsub).trans (betaMeasure_one_two_real_one_sub_le_sq (by positivity))
      have hy_le : q.1 ≤ 2 * ε ^ b / |q.2| := by
        rw [abs_of_pos hz, le_div_iff₀ hz]
        exact hsum
      have hy_inv : |q.1| ^ (-2 : ℝ) = (q.1⁻¹) ^ 2 := by
        rw [abs_of_pos hy0, Real.rpow_neg hy0.le, Real.rpow_two, inv_pow]
      have hz_inv : |q.2| ^ (-2 : ℝ) = (q.2⁻¹) ^ 2 := by
        rw [abs_of_pos hz, Real.rpow_neg hz.le, Real.rpow_two, inv_pow]
      refine hsec.trans_eq ?_
      dsimp [g]
      rw [ite_eq_left hy_le, hy_inv, hz_inv, mul_comm (2 : ℝ) a, Real.rpow_mul hε0.le,
        Real.rpow_two, div_eq_mul_inv, mul_inv, mul_pow, mul_pow]
      ring
    · push Not at hsum
      have hemp : {x : ℝ | (x, q) ∈ S} = ∅ := by
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le,
          adamLimitDegreeFun_def, eveLimitDegreeFun_def]
        intro hx1
        by_contra hle2
        push Not at hle2
        have hx1' : (1 - x) * (q.1 * q.2) ≤ ε ^ a := by
          linarith [show (1 - x) * q.1 * q.2 = (1 - x) * (q.1 * q.2) by ring]
        have hx2' : x * (q.1 * q.2) ≤ ε ^ b := by
          linarith [show x * q.1 * q.2 = x * (q.1 * q.2) by ring]
        have heps_le : ε ^ a ≤ ε ^ b := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hab.le
        have hadd : q.1 * q.2 ≤ ε ^ a + ε ^ b := by linarith
        linarith
      rw [hemp, measureReal_empty]
      have hy_nn : 0 ≤ |q.1| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have hz_nn : 0 ≤ |q.2| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      dsimp [g]
      split_ifs <;> positivity
  have hint_le : (∫ q : ℝ × ℝ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ∂μYZ) ≤
      ∫ q : ℝ × ℝ, g q ∂μYZ := by
    refine integral_mono_ae ?_ hg_int h_ae_yz
    have hsec_meas :=
      ((measurable_measure_prodMk_right (μ := betaMeasure 1 2) hS_meas).ennreal_toReal)
    exact hg_int.mono' hsec_meas.aestronglyMeasurable
      (h_ae_yz.mono fun q hq ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hq)
  rw [MeasureTheory.integral_prod_symm g hg_int] at hint_le
  have hint_z3 : Integrable (fun z : ℝ ↦ z ^ (-3 : ℝ)) (ggMeasure 5 2) :=
    integrable_rpow_ggMeasure_five_two (by norm_num)
  have houter : (∫ z : ℝ, (∫ y : ℝ, g (y, z) ∂betaMeasure 3 1) ∂ggMeasure 5 2) ≤
      ∫ z : ℝ, (6 * ε ^ (2 * a + b)) * z ^ (-3 : ℝ) ∂ggMeasure 5 2 := by
    refine integral_mono_ae ?_ (hint_z3.const_mul _) ?_
    · exact hg_int.integral_prod_right
    · filter_upwards [ae_pos_ggMeasure 5 2] with z hz
      have hcongr_y : (∫ y : ℝ, g (y, z) ∂betaMeasure 3 1) =
          (ε ^ (2 * a) * z ^ (-2 : ℝ)) *
            ∫ y : ℝ, (if y ≤ 2 * ε ^ b / z then y ^ (-2 : ℝ) else 0) ∂betaMeasure 3 1 := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 3 1] with y hy
        dsimp [g]
        rw [abs_of_pos hz, abs_of_pos hy.1]
      rw [hcongr_y]
      have htrunc := integral_betaMeasure_three_one_trunc_rpow_neg_two
        (c := 2 * ε ^ b / z) (by positivity)
      calc
        (ε ^ (2 * a) * z ^ (-2 : ℝ)) *
            ∫ y : ℝ, (if y ≤ 2 * ε ^ b / z then y ^ (-2 : ℝ) else 0) ∂betaMeasure 3 1
            ≤ (ε ^ (2 * a) * z ^ (-2 : ℝ)) * (3 * (2 * ε ^ b / z)) := by gcongr
        _ = (6 * ε ^ (2 * a + b)) * z ^ (-3 : ℝ) := by
              rw [Real.rpow_add hε0]
              have hz2 : z ^ (-2 : ℝ) = (z⁻¹) ^ 2 := by
                rw [Real.rpow_neg hz.le, Real.rpow_two, inv_pow]
              have hz3 : z ^ (-3 : ℝ) = (z⁻¹) ^ 3 := by
                rw [Real.rpow_neg hz.le, Real.rpow_ofNat, inv_pow]
              rw [hz2, hz3, div_eq_mul_inv]
              ring
  refine hint_le.trans (houter.trans_eq ?_)
  rw [integral_const_mul]
  ring

private theorem control_bound_four (ε : ℝ) (hε0 : 0 < ε) :
    adamEveLimitMeasure.real {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ Real.sqrt ε} ≤
      ((∫ y : ℝ, y ^ (-2 : ℝ) ∂betaMeasure 3 1) *
        (∫ z : ℝ, z ^ (-2 : ℝ) ∂ggMeasure 5 2)) * ε := by
  let μYZ := (betaMeasure 3 1).prod (ggMeasure 5 2)
  let S : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ Real.sqrt ε}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (by fun_prop : Measurable eveLimitDegreeFun) measurable_const
  rw [adamEveLimitMeasure_def, measureReal_prod_eq_integral_swap _ _ hS_meas]
  have hint_y2 : Integrable (fun y : ℝ ↦ y ^ (-2 : ℝ)) (betaMeasure 3 1) :=
    integrable_rpow_betaMeasure_three_one (by norm_num)
  have hint_z2 : Integrable (fun z : ℝ ↦ z ^ (-2 : ℝ)) (ggMeasure 5 2) :=
    integrable_rpow_ggMeasure_five_two (by norm_num)
  let g : ℝ × ℝ → ℝ := fun q ↦ ε * (q.1 ^ (-2 : ℝ) * q.2 ^ (-2 : ℝ))
  have hg_int : Integrable g μYZ := (hint_y2.mul_prod hint_z2).const_mul ε
  have h_ae : ∀ᵐ q : ℝ × ℝ ∂μYZ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ≤ g q := by
    filter_upwards [ae_mem_Ioo_and_pos_beta_gg] with q ⟨hy, hz⟩
    have hy0 : 0 < q.1 := hy.1
    have hyz : 0 < q.1 * q.2 := mul_pos hy0 hz
    have hsub : {x : ℝ | (x, q) ∈ S} ⊆ {x : ℝ | 1 - x ≤ Real.sqrt ε / (q.1 * q.2)} := by
      intro x hx
      have hx' : (1 - x) * (q.1 * q.2) ≤ Real.sqrt ε := by
        have hraw : (1 - x) * q.1 * q.2 ≤ Real.sqrt ε := hx
        linarith [show (1 - x) * q.1 * q.2 = (1 - x) * (q.1 * q.2) by ring]
      exact (le_div_iff₀ hyz).2 hx'
    refine ((measureReal_mono hsub).trans
      (betaMeasure_one_two_real_one_sub_le_sq (by positivity))).trans_eq ?_
    dsimp [g]
    have hy2 : q.1 ^ (-2 : ℝ) = (q.1⁻¹) ^ 2 := by
      rw [Real.rpow_neg hy0.le, Real.rpow_two, inv_pow]
    have hz2 : q.2 ^ (-2 : ℝ) = (q.2⁻¹) ^ 2 := by
      rw [Real.rpow_neg hz.le, Real.rpow_two, inv_pow]
    rw [hy2, hz2, div_pow, Real.sq_sqrt hε0.le, mul_pow]
    ring
  have hint_le : (∫ q : ℝ × ℝ, (betaMeasure 1 2).real {x : ℝ | (x, q) ∈ S} ∂μYZ) ≤
      ∫ q : ℝ × ℝ, g q ∂μYZ := by
    refine integral_mono_ae ?_ hg_int h_ae
    have hsec_meas :=
      ((measurable_measure_prodMk_right (μ := betaMeasure 1 2) hS_meas).ennreal_toReal)
    exact hg_int.mono' hsec_meas.aestronglyMeasurable
      (h_ae.mono fun q hq ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hq)
  refine hint_le.trans_eq ?_
  dsimp [g]
  rw [integral_const_mul,
    integral_prod_mul (f := fun y : ℝ ↦ y ^ (-2 : ℝ)) (g := fun z : ℝ ↦ z ^ (-2 : ℝ))]
  ring

/-- Lemma 2.2 (`\label{lem:control_of_the_limit_degree}`): small-ball probability bounds for the
joint limiting degrees `(D₁, D₂)` conditionally on vertex `3` attaching to vertex `2`. -/
theorem lem_control_limit_degree_target :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (a b ε : ℝ), b < a → 0 ≤ b → 0 < ε → ε < 1 →
      adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε ^ a ∧ eveLimitDegreeFun p ≤ ε ^ b} ≤
        Cst * ε ^ (a + 2 * b) ∧
      adamEveLimitMeasure.real {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε} ≤ Cst * ε ∧
      adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ ε ^ a ∧ adamLimitDegreeFun p ≤ ε ^ b} ≤
        Cst * ε ^ (2 * a + b) ∧
      adamEveLimitMeasure.real {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ Real.sqrt ε} ≤ Cst * ε := by
  let c₁ : ℝ := 12 * ∫ z : ℝ, z ^ (-3 : ℝ) ∂ggMeasure 5 2
  let c₂ : ℝ := 2 * (∫ y : ℝ, y ^ (-1 : ℝ) ∂betaMeasure 3 1) *
    (∫ z : ℝ, z ^ (-1 : ℝ) ∂ggMeasure 5 2)
  let c₃ : ℝ := 6 * ∫ z : ℝ, z ^ (-3 : ℝ) ∂ggMeasure 5 2
  let c₄ : ℝ := (∫ y : ℝ, y ^ (-2 : ℝ) ∂betaMeasure 3 1) *
    (∫ z : ℝ, z ^ (-2 : ℝ) ∂ggMeasure 5 2)
  let Cst : ℝ := max 1 (max (max c₁ c₂) (max c₃ c₄))
  refine ⟨Cst, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a b ε hab _ hε0 hε1
  have hc1_le : c₁ ≤ Cst :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hc2_le : c₂ ≤ Cst :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hc3_le : c₃ ≤ Cst :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc4_le : c₄ ≤ Cst :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (control_bound_one a b ε hab hε0 hε1).trans
      (mul_le_mul_of_nonneg_right hc1_le (Real.rpow_nonneg hε0.le _))
  · exact (control_bound_two ε hε0).trans
      (mul_le_mul_of_nonneg_right hc2_le hε0.le)
  · exact (control_bound_three a b ε hab hε0 hε1).trans
      (mul_le_mul_of_nonneg_right hc3_le (Real.rpow_nonneg hε0.le _))
  · exact (control_bound_four ε hε0).trans
      (mul_le_mul_of_nonneg_right hc4_le hε0.le)

private def dyadicSlice (ε : ℝ) (k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  let L := Real.log (1 / ε)
  let δ := Real.log 2 / L
  let a := (k : ℝ) * Real.log 2 / L
  {p : ℝ × ℝ × ℝ |
    adamLimitDegreeFun p ≤ ε ^ a ∧
    eveLimitDegreeFun p ≤ ε ^ ((1 - a) / 2 - δ) ∧
    eveLimitDegreeFun p ≤ ε ^ (1 - 2 * a - 2 * δ)}

private theorem dyadicSlice_cover {ε : ℝ} (hε0 : 0 < ε) (hε_lt1 : ε < Real.exp (-12 * Real.log 2)) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure,
      (adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
       eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε) →
      p ∈ {p | adamLimitDegreeFun p ≤ ε} ∪ {p | eveLimitDegreeFun p ≤ Real.sqrt ε} ∪
        ⋃ k ∈ Finset.range (Nat.floor (Real.log (1 / ε) / Real.log 2) + 1), dyadicSlice ε k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L := Real.log (1 / ε)
  have hL_gt : 12 * Real.log 2 < L := by
    have h1 : Real.log ε < -12 * Real.log 2 := (Real.log_lt_iff_lt_exp hε0).2 hε_lt1
    dsimp [L]
    rw [one_div, Real.log_inv]
    linarith
  have hL_pos : 0 < L := by linarith
  let δ := Real.log 2 / L
  have hlogε : Real.log ε = -L := by
    dsimp [L]
    rw [one_div, Real.log_inv, neg_neg]
  have heps_a : ∀ k : ℕ, ε ^ ((k : ℝ) * Real.log 2 / L) = Real.exp (-((k : ℝ) * Real.log 2)) := by
    intro k
    rw [Real.rpow_def_of_pos hε0, hlogε]
    congr 1
    field_simp [hL_pos.ne']
  have heps_δ2 : ε ^ (-2 * δ) = 4 := by
    rw [Real.rpow_def_of_pos hε0, hlogε]
    dsimp [δ]
    have harg : -L * (-2 * (Real.log 2 / L)) = ((2 : ℕ) : ℝ) * Real.log 2 := by
      field_simp [hL_pos.ne']
      norm_num
    rw [harg, Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  have hae1 : ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 2)
  have hae2 : ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure, p.2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure 3 1)
  have hae3 : ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure, 0 < p.2.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      (ae_pos_ggMeasure 5 2)
  filter_upwards [hae1, hae2, hae3] with p hp1 hp2 hp3 hpE
  have hd1 : 0 < adamLimitDegreeFun p := mul_pos (mul_pos hp1.1 hp2.1) hp3
  have hd2 : 0 < eveLimitDegreeFun p := mul_pos (mul_pos (sub_pos.2 hp1.2) hp2.1) hp3
  rcases le_or_gt (adamLimitDegreeFun p) ε with hd1_le | hd1_gt
  · exact Or.inl (Or.inl hd1_le)
  · rcases le_or_gt 1 (adamLimitDegreeFun p) with hd1_ge1 | hd1_lt1
    · refine Or.inl (Or.inr ?_)
      have hsq : (eveLimitDegreeFun p) ^ 2 ≤ ε := by
        nlinarith [hpE.1, sq_nonneg (eveLimitDegreeFun p)]
      exact (Real.le_sqrt hd2.le hε0.le).2 hsq
    · refine Or.inr ?_
      let k : ℕ := Nat.floor (Real.log (1 / adamLimitDegreeFun p) / Real.log 2)
      have hlog_d1_pos : 0 < Real.log (1 / adamLimitDegreeFun p) :=
        Real.log_pos (one_lt_one_div hd1 hd1_lt1)
      have hlog_d1_lt : Real.log (1 / adamLimitDegreeFun p) < L :=
        Real.log_lt_log (one_div_pos.2 hd1) (one_div_lt_one_div_of_lt hε0 hd1_gt)
      have hk_le : (k : ℝ) ≤ Real.log (1 / adamLimitDegreeFun p) / Real.log 2 :=
        Nat.floor_le (div_nonneg hlog_d1_pos.le hlog2.le)
      have hk_lt : Real.log (1 / adamLimitDegreeFun p) / Real.log 2 < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk_mem : k ∈ Finset.range (Nat.floor (L / Real.log 2) + 1) := by
        rw [Finset.mem_range]
        have hfl : k ≤ Nat.floor (L / Real.log 2) :=
          Nat.floor_mono (div_le_div_of_nonneg_right hlog_d1_lt.le hlog2.le)
        omega
      refine Set.mem_iUnion₂.2 ⟨k, hk_mem, ?_⟩
      dsimp [dyadicSlice]
      set a := (k : ℝ) * Real.log 2 / L
      have hd1_upper : adamLimitDegreeFun p ≤ ε ^ a := by
        rw [show a = (k : ℝ) * Real.log 2 / L from rfl, heps_a k, ← Real.log_le_iff_le_exp hd1]
        have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (1 / adamLimitDegreeFun p) :=
          (le_div_iff₀ hlog2).1 hk_le
        rw [one_div, Real.log_inv] at h1
        linarith
      have hd1_lower : ε ^ a < 2 * adamLimitDegreeFun p := by
        have h1 : Real.log (1 / adamLimitDegreeFun p) < ((k : ℝ) + 1) * Real.log 2 :=
          (div_lt_iff₀ hlog2).1 hk_lt
        rw [one_div, Real.log_inv] at h1
        have hexp_lt : Real.exp (-(((k : ℝ) + 1) * Real.log 2)) < adamLimitDegreeFun p := by
          calc
            Real.exp (-(((k : ℝ) + 1) * Real.log 2)) < Real.exp (Real.log (adamLimitDegreeFun p)) :=
              Real.exp_lt_exp.2 (by linarith)
            _ = adamLimitDegreeFun p := Real.exp_log hd1
        rw [show a = (k : ℝ) * Real.log 2 / L from rfl, heps_a k]
        have h2eq : Real.exp (-((k : ℝ) * Real.log 2)) =
            2 * Real.exp (-(((k : ℝ) + 1) * Real.log 2)) := by
          have harg : -((k : ℝ) * Real.log 2) =
              Real.log 2 + -(((k : ℝ) + 1) * Real.log 2) := by ring
          rw [harg, Real.exp_add, Real.exp_log two_pos]
        linarith
      have hd2_b1 : eveLimitDegreeFun p ≤ ε ^ ((1 - a) / 2 - δ) := by
        have hmul : ε ^ a * (eveLimitDegreeFun p) ^ 2 ≤ 2 * ε := by
          have hstep : ε ^ a * (eveLimitDegreeFun p) ^ 2 ≤
              2 * (adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2) := by
            nlinarith [sq_nonneg (eveLimitDegreeFun p)]
          linarith [hpE.1]
        have hpow_eq : ε ^ a * (ε ^ ((1 - a) / 2 - δ)) ^ 2 = 4 * ε := by
          rw [← Real.rpow_two, ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0]
          have hexp_id : a + ((1 - a) / 2 - δ) * 2 = 1 + (-2 * δ) := by ring
          rw [hexp_id, Real.rpow_add hε0, Real.rpow_one, heps_δ2]
          ring
        have hsq_le : (eveLimitDegreeFun p) ^ 2 ≤ (ε ^ ((1 - a) / 2 - δ)) ^ 2 := by
          have hpos_a : 0 < ε ^ a := Real.rpow_pos_of_pos hε0 _
          nlinarith
        nlinarith [Real.rpow_pos_of_pos hε0 ((1 - a) / 2 - δ)]
      have hd2_b2 : eveLimitDegreeFun p ≤ ε ^ (1 - 2 * a - 2 * δ) := by
        have hmul : eveLimitDegreeFun p * (ε ^ a) ^ 2 ≤ 4 * ε := by
          have hpos_a : 0 ≤ ε ^ a := Real.rpow_nonneg hε0.le _
          have hsq : (ε ^ a) ^ 2 ≤ 4 * (adamLimitDegreeFun p) ^ 2 := by nlinarith
          have hstep : eveLimitDegreeFun p * (ε ^ a) ^ 2 ≤
              4 * (eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2) := by nlinarith
          linarith [hpE.2]
        have hpow_eq : ε ^ (1 - 2 * a - 2 * δ) * (ε ^ a) ^ 2 = 4 * ε := by
          rw [← Real.rpow_two, ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0]
          have hexp_id : 1 - 2 * a - 2 * δ + a * 2 = 1 + (-2 * δ) := by ring
          rw [hexp_id, Real.rpow_add hε0, Real.rpow_one, heps_δ2]
          ring
        have hpos_sq : 0 < (ε ^ a) ^ 2 := sq_pos_of_pos (Real.rpow_pos_of_pos hε0 _)
        nlinarith
      exact ⟨hd1_upper, hd2_b1, hd2_b2⟩

private theorem dyadicSlice_measure_le {Cst ε : ℝ} (hCst : 0 < Cst)
    (hlem : ∀ (a b ε : ℝ), b < a → 0 ≤ b → 0 < ε → ε < 1 →
      adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε ^ a ∧ eveLimitDegreeFun p ≤ ε ^ b} ≤
        Cst * ε ^ (a + 2 * b) ∧
      adamEveLimitMeasure.real {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε} ≤ Cst * ε ∧
      adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ ε ^ a ∧ adamLimitDegreeFun p ≤ ε ^ b} ≤
        Cst * ε ^ (2 * a + b) ∧
      adamEveLimitMeasure.real {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ Real.sqrt ε} ≤ Cst * ε)
    (hε0 : 0 < ε) (hε_lt1 : ε < Real.exp (-12 * Real.log 2))
    {k : ℕ} (hk : k ∈ Finset.range (Nat.floor (Real.log (1 / ε) / Real.log 2) + 1)) :
    adamEveLimitMeasure.real (dyadicSlice ε k) ≤ 16 * Cst * ε := by
  rw [Finset.mem_range] at hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L := Real.log (1 / ε)
  have hL_gt : 12 * Real.log 2 < L := by
    have h1 : Real.log ε < -12 * Real.log 2 := (Real.log_lt_iff_lt_exp hε0).2 hε_lt1
    dsimp [L]
    rw [one_div, Real.log_inv]
    linarith
  have hL_pos : 0 < L := by linarith
  have hε1 : ε < 1 := by
    have hlog_neg : Real.log ε < 0 := by
      dsimp [L] at hL_gt
      rw [one_div, Real.log_inv] at hL_gt
      linarith
    exact (Real.log_lt_log_iff hε0 zero_lt_one).1 (by rw [Real.log_one]; exact hlog_neg)
  set δ := Real.log 2 / L
  have hδ_pos : 0 < δ := div_pos hlog2 hL_pos
  have hδ_lt : δ < 1 / 12 := by
    rw [div_lt_div_iff₀ hL_pos (by norm_num)]
    linarith
  have hlogε : Real.log ε = -L := by
    dsimp [L]
    rw [one_div, Real.log_inv, neg_neg]
  have heps_pow_δ : ∀ m : ℕ, ε ^ (-(m : ℝ) * δ) = (2 : ℝ) ^ m := by
    intro m
    rw [Real.rpow_def_of_pos hε0, hlogε]
    dsimp [δ]
    have harg : -L * (-(m : ℝ) * (Real.log 2 / L)) = (m : ℝ) * Real.log 2 := by
      field_simp [hL_pos.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log two_pos]
  set a := (k : ℝ) * Real.log 2 / L
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have ha_le1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one hL_pos]
    have hk_fl : (k : ℝ) ≤ L / Real.log 2 :=
      (Nat.cast_le.2 (by omega : k ≤ Nat.floor (L / Real.log 2))).trans
        (Nat.floor_le (div_nonneg hL_pos.le hlog2.le))
    exact (le_div_iff₀ hlog2).1 hk_fl
  by_cases ha_large : 1 - 2 * δ ≤ a
  · have hsub : dyadicSlice ε k ⊆ {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ 4 * ε} := by
      intro p hp
      have hp1 : adamLimitDegreeFun p ≤ ε ^ a := hp.1
      have h1 : ε ^ a ≤ ε ^ (1 - 2 * δ) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le ha_large
      have h2 : ε ^ (1 - 2 * δ) = 4 * ε := by
        rw [show (1 : ℝ) - 2 * δ = 1 + -((2 : ℕ) : ℝ) * δ by norm_num; ring,
          Real.rpow_add hε0, Real.rpow_one, heps_pow_δ 2]
        norm_num
        ring
      exact hp1.trans (h1.trans_eq h2)
    have h4ε1 : 4 * ε < 1 := by
      have h4 : (4 : ℝ) ≤ Real.exp (12 * Real.log 2) := by
        have hlog_ge : ((2 : ℕ) : ℝ) * Real.log 2 ≤ 12 * Real.log 2 := by norm_num; linarith
        have hexp2 : Real.exp (((2 : ℕ) : ℝ) * Real.log 2) = 4 := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]
          norm_num
        linarith [Real.exp_le_exp.2 hlog_ge]
      have hε_quarter : ε < 1 / 4 := by
        calc
          ε < Real.exp (-12 * Real.log 2) := hε_lt1
          _ = (Real.exp (12 * Real.log 2))⁻¹ := by
                rw [show -12 * Real.log 2 = -(12 * Real.log 2) by ring, Real.exp_neg]
          _ ≤ 1 / 4 := (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by norm_num; exact h4)
      linarith
    have h2 := (hlem 1 0 (4 * ε) zero_lt_one le_rfl (by positivity) h4ε1).2.1
    exact ((measureReal_mono hsub).trans h2).trans (by nlinarith)
  · rw [not_le] at ha_large
    have hb_pos : 0 < (1 - a) / 2 - δ := by linarith
    by_cases ha_small : a < 2 * δ
    · have ha' : a < (1 - a) / 2 - δ := by linarith
      have hsub : dyadicSlice ε k ⊆
          {p : ℝ × ℝ × ℝ |
            eveLimitDegreeFun p ≤ ε ^ ((1 - a) / 2 - δ) ∧ adamLimitDegreeFun p ≤ ε ^ a} :=
        fun p hp ↦ ⟨hp.2.1, hp.1⟩
      have h3 := (hlem ((1 - a) / 2 - δ) a ε ha' ha_nn hε0 hε1).2.2.1
      have hexp1 : 2 * ((1 - a) / 2 - δ) + a = 1 + -((2 : ℕ) : ℝ) * δ := by norm_num; ring
      rw [hexp1, Real.rpow_add hε0, Real.rpow_one, heps_pow_δ 2] at h3
      norm_num at h3
      exact ((measureReal_mono hsub).trans h3).trans (by nlinarith)
    · rw [not_lt] at ha_small
      by_cases hmid : (1 - a) / 2 < a
      · have hsub : dyadicSlice ε k ⊆
            {p : ℝ × ℝ × ℝ |
              adamLimitDegreeFun p ≤ ε ^ (a - δ) ∧
              eveLimitDegreeFun p ≤ ε ^ ((1 - a) / 2 - δ)} :=
          fun p hp ↦
            ⟨hp.1.trans (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)), hp.2.1⟩
        have h1 := (hlem (a - δ) ((1 - a) / 2 - δ) ε (by linarith) hb_pos.le hε0 hε1).1
        have hexp_d : (a - δ) + 2 * ((1 - a) / 2 - δ) = 1 + -((3 : ℕ) : ℝ) * δ := by
          norm_num; ring
        rw [hexp_d, Real.rpow_add hε0, Real.rpow_one, heps_pow_δ 3] at h1
        norm_num at h1
        exact ((measureReal_mono hsub).trans h1).trans (by nlinarith)
      · rw [not_lt] at hmid
        have hsub : dyadicSlice ε k ⊆
            {p : ℝ × ℝ × ℝ |
              eveLimitDegreeFun p ≤ ε ^ ((1 - a) / 2 - δ) ∧
              adamLimitDegreeFun p ≤ ε ^ (a - 2 * δ)} :=
          fun p hp ↦
            ⟨hp.2.1, hp.1.trans (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith))⟩
        have h3 := (hlem ((1 - a) / 2 - δ) (a - 2 * δ) ε
          (by linarith) (by linarith) hε0 hε1).2.2.1
        have hexp_2d : 2 * ((1 - a) / 2 - δ) + (a - 2 * δ) = 1 + -((4 : ℕ) : ℝ) * δ := by
          norm_num; ring
        rw [hexp_2d, Real.rpow_add hε0, Real.rpow_one, heps_pow_δ 4] at h3
        norm_num at h3
        exact ((measureReal_mono hsub).trans h3).trans (by nlinarith)

/-- Dyadic union bound (`\label{eq:limitfirst}`): for every `η ∈ (0, 1)` and all `ε > 0` small
enough, the probability under `adamEveLimitMeasure` that `D₁ * D₂² ≤ ε` and `D₂ * D₁² ≤ ε` is at
most `ε ^ (1 - η)`. -/
theorem target_adam_eve_not_in_limit_packet_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ |
          adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
          eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε} ≤
        ε ^ (1 - η) := by
  obtain ⟨Cst, hCst, hlem⟩ := lem_control_limit_degree_target
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := 2 * Cst + 16 * Cst * ((2 / η) / Real.log 2 + 2)
  have hB : 0 < B := by positivity
  set ε₁ : ℝ := Real.exp (-12 * Real.log 2)
  set ε₂ : ℝ := (1 / (B + 1)) ^ (2 / η)
  refine ⟨min ε₁ ε₂, lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro ε hε0 hε_lt
  have hε_lt1 : ε < ε₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt2 : ε < ε₂ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  set L : ℝ := Real.log (1 / ε)
  have hL_gt : 12 * Real.log 2 < L := by
    have h1 : Real.log ε < -12 * Real.log 2 := (Real.log_lt_iff_lt_exp hε0).2 hε_lt1
    dsimp [L]
    rw [one_div, Real.log_inv]
    linarith
  have hL_pos : 0 < L := by linarith
  have hε1 : ε < 1 := by
    have hlog_neg : Real.log ε < 0 := by
      dsimp [L] at hL_gt
      rw [one_div, Real.log_inv] at hL_gt
      linarith
    exact (Real.log_lt_log_iff hε0 zero_lt_one).1 (by rw [Real.log_one]; exact hlog_neg)
  set N : ℕ := Nat.floor (L / Real.log 2) + 1
  set E₁ : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p ≤ ε}
  set E₂ : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | eveLimitDegreeFun p ≤ Real.sqrt ε}
  set U : Set (ℝ × ℝ × ℝ) := E₁ ∪ E₂ ∪ ⋃ k ∈ Finset.range N, dyadicSlice ε k
  have hE_le : adamEveLimitMeasure.real
      {p : ℝ × ℝ × ℝ |
        adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
        eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε} ≤ adamEveLimitMeasure.real U :=
    ENNReal.toReal_mono (measure_ne_top adamEveLimitMeasure U)
      (measure_mono_ae (dyadicSlice_cover hε0 hε_lt1))
  have hu1 : adamEveLimitMeasure.real U ≤
      adamEveLimitMeasure.real E₁ + adamEveLimitMeasure.real E₂ +
        adamEveLimitMeasure.real (⋃ k ∈ Finset.range N, dyadicSlice ε k) := by
    have hstep1 := measureReal_union_le (μ := adamEveLimitMeasure)
      (E₁ ∪ E₂) (⋃ k ∈ Finset.range N, dyadicSlice ε k)
    have hstep2 := measureReal_union_le (μ := adamEveLimitMeasure) E₁ E₂
    linarith
  have hsum_le : adamEveLimitMeasure.real (⋃ k ∈ Finset.range N, dyadicSlice ε k) ≤
      (N : ℝ) * (16 * Cst * ε) := by
    calc
      adamEveLimitMeasure.real (⋃ k ∈ Finset.range N, dyadicSlice ε k)
          ≤ ∑ k ∈ Finset.range N, adamEveLimitMeasure.real (dyadicSlice ε k) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range N, (16 * Cst * ε) :=
            Finset.sum_le_sum fun k hk ↦ dyadicSlice_measure_le hCst hlem hε0 hε_lt1 hk
      _ = (N : ℝ) * (16 * Cst * ε) := by simp
  have hE1 : adamEveLimitMeasure.real E₁ ≤ Cst * ε :=
    (hlem 1 0 ε zero_lt_one le_rfl hε0 hε1).2.1
  have hE2 : adamEveLimitMeasure.real E₂ ≤ Cst * ε :=
    (hlem 1 0 ε zero_lt_one le_rfl hε0 hε1).2.2.2
  have hN_le : (N : ℝ) ≤ L / Real.log 2 + 2 := by
    dsimp [N]
    push_cast
    have hfl : (Nat.floor (L / Real.log 2) : ℝ) ≤ L / Real.log 2 :=
      Nat.floor_le (div_nonneg hL_pos.le hlog2.le)
    linarith
  have hlog_rpow : L * ε ^ η ≤ (2 / η) * ε ^ (η / 2) := by
    have hy : 0 < (1 / ε) ^ (η / 2) := Real.rpow_pos_of_pos (one_div_pos.2 hε0) _
    have hlog_y : Real.log ((1 / ε) ^ (η / 2)) ≤ (1 / ε) ^ (η / 2) :=
      (Real.log_le_sub_one_of_pos hy).trans (by linarith)
    rw [Real.log_rpow (one_div_pos.2 hε0)] at hlog_y
    have hL_bound : L ≤ (2 / η) * (1 / ε) ^ (η / 2) := by
      dsimp [L]
      have hdiv : Real.log (1 / ε) ≤ (1 / ε) ^ (η / 2) / (η / 2) :=
        (le_div_iff₀' (by positivity)).2 hlog_y
      linarith [show (1 / ε) ^ (η / 2) / (η / 2) = (2 / η) * (1 / ε) ^ (η / 2) by ring]
    have hmul_pow : (1 / ε) ^ (η / 2) * ε ^ η = ε ^ (η / 2) := by
      rw [one_div, Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le, ← Real.rpow_add hε0]
      congr 1
      ring
    calc
      L * ε ^ η ≤ ((2 / η) * (1 / ε) ^ (η / 2)) * ε ^ η := by gcongr
      _ = (2 / η) * ((1 / ε) ^ (η / 2) * ε ^ η) := by ring
      _ = (2 / η) * ε ^ (η / 2) := by rw [hmul_pow]
  have heps_eta_le : ε ^ η ≤ ε ^ (η / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)
  have hpref_le : (2 * Cst + 16 * Cst * (L / Real.log 2 + 2)) * ε ^ η ≤ B * ε ^ (η / 2) := by
    have h1 : (2 * Cst + 16 * Cst * (L / Real.log 2 + 2)) * ε ^ η =
        (2 * Cst + 32 * Cst) * ε ^ η + (16 * Cst / Real.log 2) * (L * ε ^ η) := by ring
    have h2 : B * ε ^ (η / 2) =
        (2 * Cst + 32 * Cst) * ε ^ (η / 2) + (16 * Cst / Real.log 2) * ((2 / η) * ε ^ (η / 2)) := by
      dsimp [B]
      ring
    rw [h1, h2]
    gcongr
  have hB_le_one : B * ε ^ (η / 2) ≤ 1 := by
    have heps_pow : ε ^ (η / 2) ≤ ε₂ ^ (η / 2) :=
      Real.rpow_le_rpow hε0.le hε_lt2.le (by positivity)
    have he2_val : ε₂ ^ (η / 2) = 1 / (B + 1) := by
      dsimp [ε₂]
      rw [← Real.rpow_mul (by positivity)]
      have hmul1 : (2 / η) * (η / 2) = 1 := by field_simp [hη0.ne']
      rw [hmul1, Real.rpow_one]
    rw [he2_val] at heps_pow
    have hB1 : B * (1 / (B + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left heps_pow hB.le).trans hB1
  have heps_split : ε = ε ^ η * ε ^ (1 - η) := by
    rw [← Real.rpow_add hε0, add_sub_cancel, Real.rpow_one]
  have hlin_comb : adamEveLimitMeasure.real U ≤
      (2 * Cst + 16 * Cst * (L / Real.log 2 + 2)) * ε := by
    calc
      adamEveLimitMeasure.real U
          ≤ adamEveLimitMeasure.real E₁ + adamEveLimitMeasure.real E₂ +
              adamEveLimitMeasure.real (⋃ k ∈ Finset.range N, dyadicSlice ε k) := hu1
      _ ≤ Cst * ε + Cst * ε + (N : ℝ) * (16 * Cst * ε) := by gcongr
      _ ≤ Cst * ε + Cst * ε + (L / Real.log 2 + 2) * (16 * Cst * ε) := by gcongr
      _ = (2 * Cst + 16 * Cst * (L / Real.log 2 + 2)) * ε := by ring
  calc
    adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ |
          adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
          eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε}
        ≤ adamEveLimitMeasure.real U := hE_le
    _ ≤ (2 * Cst + 16 * Cst * (L / Real.log 2 + 2)) * ε := hlin_comb
    _ = ((2 * Cst + 16 * Cst * (L / Real.log 2 + 2)) * ε ^ η) * ε ^ (1 - η) := by
          conv_lhs => rw [heps_split]
          ring
    _ ≤ (B * ε ^ (η / 2)) * ε ^ (1 - η) := by gcongr
    _ ≤ 1 * ε ^ (1 - η) := by gcongr
    _ = ε ^ (1 - η) := one_mul _

end Papers.arxiv_2303_04752

end
