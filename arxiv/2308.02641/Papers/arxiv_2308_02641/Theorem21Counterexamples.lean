module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2308_02641.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Kernel.Composition.CompMap
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Unbounded and Bounded Minimaxity Counterexamples for Theorem 2.1(b)

This module formalizes the minimaxity counterexamples refuting the global and bounded-domain
minimaxity assertions of Theorem 2.1(b) (`main.tex:101, 164`) in S. B. Kologrivova and
E. A. Pchelintsev, *Improved parameter estimation for a family of exponential distributions*
(`arXiv:2308.02641`, `v1`).

## Main declarations

- **Minimaxity counterexamples (`Papers.arxiv_2308_02641`)**:
  `theorem_2_1_unbounded_minimax_counterexample`, `integral_fin2_inv_norm_gaussianZero`,
  `theorem_2_1_bounded_minimax_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 101, 164):
  - Global domain failure (`ℝ^d`): `theorem_2_1_unbounded_minimax_counterexample`.
  - Bounded domain failure (`{θ : Fin 2 → ℝ | ∑ i, θ i ^ 2 ≤ (1/3)^2}`):
    `theorem_2_1_bounded_minimax_counterexample` (using `integral_fin2_inv_norm_gaussianZero`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_02641

private lemma integrable_sub_sq_gaussianReal_one (m : ℝ) :
    Integrable (fun u : ℝ ↦ (u - m) ^ 2) (gaussianReal m 1) := by
  by_contra hnot
  have h0 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m 1 1
  rw [integral_undef hnot] at h0; norm_num at h0

private lemma integrable_abs_rpow_neg_half_gaussianReal_one (m : ℝ) :
    Integrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (gaussianReal m 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ gaussianPDFReal m 1 u * |u| ^ (-(1 / 2 : ℝ))) volume :=
    ((measurable_gaussianPDFReal m 1).mul (by fun_prop)).aestronglyMeasurable
  have hint_in : IntegrableOn
      (fun u : ℝ ↦ gaussianPDFReal m 1 u * |u| ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) 1) := by
    have hcomp : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℝ) 1) := by
      simpa [Real.norm_eq_abs] using
        TauCeti.integrableOn_norm_rpow_ball (s := -(1 / 2 : ℝ)) (E := ℝ) (mu := volume)
          (by norm_num) (R := 1)
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ Metric.ball (0 : ℝ) 1 := fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨hu.1, hu.2⟩
    have hbd : ∀ u : ℝ, gaussianPDFReal m 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun u ↦ by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one]
      have hneg : -(u - m) ^ 2 / 2 ≤ 0 := by
        rw [neg_div, neg_nonpos]
        exact div_nonneg (sq_nonneg _) (by norm_num)
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hneg)
    refine ((hcomp.mono_set hsub).const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (hbd u) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_out : IntegrableOn
      (fun u : ℝ ↦ gaussianPDFReal m 1 u * |u| ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) 1)ᶜ := by
    have hpdf_int : Integrable (gaussianPDFReal m 1) volume :=
      integrable_gaussianPDFReal m 1
    refine hpdf_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with u hu
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hu
    have hu1 : (1 : ℝ) ≤ |u| := by
      rcases hu with hlo | hhi
      · exact (le_abs_self (-u)).trans' (by linarith) |>.trans_eq (abs_neg u)
      · exact hhi.trans (le_abs_self u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
      (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num))
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioo (-1 : ℝ) 1), integrableOn_union]
  exact ⟨hint_in, hint_out⟩

private lemma quadRisk_gaussianReal_mle {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    quadRisk (Measure.pi fun i ↦ gaussianReal (θ i) 1) θ mleEstimator =
      (Fintype.card ι : ℝ) := by
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal (θ i) 1
  have : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  have hint_i (i : ι) : Integrable (fun x : ι → ℝ ↦ (x i - θ i) ^ 2) (Measure.pi ν) :=
    (measurePreserving_eval ν i).integrable_comp_of_integrable
      (integrable_sub_sq_gaussianReal_one (θ i))
  rw [quadRisk_def]
  simp only [mleEstimator_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hcoord (i : ι) : ∫ x : ι → ℝ, (x i - θ i) ^ 2 ∂(Measure.pi ν) = 1 := by
    have hmap : Measure.map (fun f : ι → ℝ ↦ f i) (Measure.pi ν) = gaussianReal (θ i) 1 :=
      (measurePreserving_eval ν i).map_eq
    rw [← (by simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (θ i) 1 1 :
          ∫ u : ℝ, (u - θ i) ^ 2 ∂(gaussianReal (θ i) 1) = 1), ← hmap,
      integral_map (measurable_pi_apply i).aemeasurable
        (hmap ▸ (integrable_sub_sq_gaussianReal_one (θ i)).aestronglyMeasurable)]
  simp [hcoord]

/-- **Erratum counterexample for global minimaxity in Theorem 2.1(b) (`main.tex:164`)**:
for any `ι` with `2 ≤ Fintype.card ι` and any constant `c > 0`, taking the unit-variance Gaussian
product family on all of `ι → ℝ` yields a mean vector `θ` where
`mleEstimator` has constant risk `|ι|` whereas `shrinkageEstimator id c` has strictly larger risk
`> |ι|`, disproving global Condition `C` and global dominance/minimaxity over `ι → ℝ`. -/
theorem theorem_2_1_unbounded_minimax_counterexample {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {c : ℝ} (hc_pos : 0 < c) :
    ∃ θ : ι → ℝ,
      quadRisk (Measure.pi fun i ↦ gaussianReal (θ i) 1) θ mleEstimator <
        quadRisk (Measure.pi fun i ↦ gaussianReal (θ i) 1) θ (shrinkageEstimator id c) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hcard; linarith
  have hd1_nonneg : 0 ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hcard; linarith
  let T : ℝ := max (8 * (d - 1) / c + 4) (4 + 60 * (d - 1) / c)
  have hT_ge4 : 4 ≤ T := le_trans (le_add_of_nonneg_left (by positivity)) (le_max_left _ _)
  have hT_pos : 0 < T := by linarith
  let θ : ι → ℝ := fun _ ↦ T
  let P : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal (θ i) 1
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hrisk : quadRisk P θ (shrinkageEstimator id c) =
      d + c ^ 2 - 2 * c * (d - 1) *
        ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P := by
    have heq : P = Measure.pi fun i ↦ gaussianHudsonFamily.measure (θ i) :=
      congrArg Measure.pi (funext fun i ↦ (gaussianHudsonFamily_measure (θ i)).symm)
    have hq := theorem_2_1_risk_eq gaussianHudsonFamily hcard θ
      (fun i ↦ by rw [gaussianHudsonFamily_paramSet]; trivial)
      (fun i ↦ by
        rw [gaussianHudsonFamily_measure (θ i)]
        exact integrable_sub_sq_gaussianReal_one (θ i))
      hne
      (by
        rw [gaussianHudsonFamily_measure (θ i₀), gaussianHudsonFamily_canonStat]
        exact integrable_abs_rpow_neg_half_gaussianReal_one (θ i₀))
      (by
        rw [gaussianHudsonFamily_measure (θ i₁), gaussianHudsonFamily_canonStat]
        exact integrable_abs_rpow_neg_half_gaussianReal_one (θ i₁))
      (fun i ↦ (tendsto_weight_mul_density_gaussianHudsonFamily (θ i)).1)
      (fun i ↦ (tendsto_weight_mul_density_gaussianHudsonFamily (θ i)).2) c
    have hmle1 :
        quadRisk (Measure.pi fun i ↦ gaussianHudsonFamily.measure (θ i)) θ mleEstimator = d := by
      rw [← heq]
      simpa [d] using quadRisk_gaussianReal_mle θ
    rw [hmle1, ← heq] at hq
    simpa only [P, d, gaussianHudsonFamily_canonStat] using hq
  have hint_inv : Integrable (fun x : ι → ℝ ↦ (canonNormSq id x) ^ (-(1 / 2 : ℝ))) P :=
    integrable_rpow_neg_half_canonNormSq_pi_gaussianReal hcard θ
  have hinv_nn : ∀ x : ι → ℝ, 0 ≤ (canonNormSq id x) ^ (-(1 / 2 : ℝ)) := fun x ↦
    Real.rpow_nonneg (canonNormSq_nonneg id x) _
  let E_tail : Set (ι → ℝ) := {x : ι → ℝ | x i₀ ≤ T / 2}
  have hE_meas : MeasurableSet E_tail := measurableSet_le (measurable_pi_apply i₀) measurable_const
  have hae_pos : ∀ᵐ x ∂P, 0 < canonNormSq id x :=
    ae_canonNormSq_pos_pi hcard (fun i ↦ gaussianReal (θ i) 1) id fun i ↦ by
      rw [ae_iff, show {t : ℝ | ¬id t ≠ 0} = {0} by ext t; simp]
      let _ : NullSingletonClass (gaussianReal (θ i) 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
  have hinv_le :
      ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≤
        2 / T + ∫ x in E_tail, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P := by
    have hsplit : (∫ x in E_tail, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P) +
        (∫ x in E_tailᶜ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P) =
        ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P :=
      integral_add_compl hE_meas hint_inv
    have hcompl : ∫ x in E_tailᶜ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≤ 2 / T := by
      have hbd : ∫ x in E_tailᶜ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≤
          ∫ _ in E_tailᶜ, (2 / T : ℝ) ∂P := by
        refine setIntegral_mono_on hint_inv.integrableOn integrableOn_const hE_meas.compl ?_
        intro x hx
        have hxgt : T / 2 < x i₀ := not_le.mp hx
        have hS : (T / 2) ^ 2 ≤ canonNormSq id x := by
          have h1 : x i₀ ^ 2 ≤ ∑ j : ι, x j ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀)
          have h2 : (T / 2) ^ 2 ≤ x i₀ ^ 2 := by nlinarith
          exact h2.trans h1
        rw [Real.rpow_neg (canonNormSq_nonneg id x), ← Real.sqrt_eq_rpow]
        have hsqrt : T / 2 ≤ Real.sqrt (canonNormSq id x) := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ T / 2)]
          exact Real.sqrt_le_sqrt hS
        exact (inv_anti₀ (by linarith) hsqrt).trans_eq (by ring)
      have hm_le : P.real E_tailᶜ ≤ 1 := by
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (Set.subset_univ E_tailᶜ) : P E_tailᶜ ≤ P Set.univ).trans_eq
            measure_univ)).trans_eq (by simp)
      rw [setIntegral_const, smul_eq_mul] at hbd
      exact hbd.trans (mul_le_of_le_one_left (by positivity) hm_le)
    linarith
  have hhint_0 : Integrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (gaussianReal T 1) :=
    integrable_abs_rpow_neg_half_gaussianReal_one T
  have hIoo_4 : ∫ u : ℝ in Ioo (-1) 1, |u| ^ (-(1 / 2 : ℝ)) = 4 := by
    have h01 : ∫ u : ℝ in Ioo (0 : ℝ) 1, |u| ^ (-(1 / 2 : ℝ)) = 2 := by
      have hi : ∫ u : ℝ in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) = 2 := by
        rw [integral_rpow (Or.inl (by norm_num))]
        norm_num
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hi
      refine (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_).trans hi
      rw [abs_of_pos hu.1]
    have hm10 : ∫ u : ℝ in Ioo (-1 : ℝ) 0, |u| ^ (-(1 / 2 : ℝ)) = 2 := by
      have hsymm : (∫ u : ℝ, (Ioo (0 : ℝ) 1).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) (-u)) =
          ∫ u : ℝ, (Ioo (0 : ℝ) 1).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) u :=
        integral_neg_eq_self _ volume
      have hset : (fun u : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) (-u)) =
          (Ioo (-1 : ℝ) 0).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) := by
        ext u
        by_cases hu : u ∈ Ioo (-1 : ℝ) 0
        · have hu' : -u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu', abs_neg]
        · have hu' : -u ∉ Ioo (0 : ℝ) 1 := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
      rw [hset, integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Ioo] at hsymm
      linarith
    have hint_all : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Ioo (-1) 1) := by
      have hball : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℝ) 1) := by
        simpa [Real.norm_eq_abs] using
          TauCeti.integrableOn_norm_rpow_ball (s := -(1 / 2 : ℝ)) (E := ℝ) (mu := volume)
            (by norm_num) (R := 1)
      exact hball.mono_set fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨hu.1, hu.2⟩
    have hIoo_split : Ioo (-1 : ℝ) 1 = (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) ∪ {0} := by
      ext u; simp only [mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy u 0 with h | rfl | h
        · exact Or.inl (Or.inl ⟨h1, h⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨h, h2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl) <;> constructor <;> linarith
    have hint1 : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Ioo (-1 : ℝ) 0) :=
      hint_all.mono_set fun _ h ↦ ⟨h.1, h.2.trans zero_lt_one⟩
    have hint2 : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) :=
      hint_all.mono_set fun _ h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩
    have hdisj12 : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hdisj0 : Disjoint (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) ({0} : Set ℝ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [mem_singleton_iff] at h2; subst h2
        rcases h1 with h | h <;> linarith [h.1, h.2]
    have hsing_int : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) ({0} : Set ℝ) :=
      hint_all.mono_set fun _ h ↦ by
        simp only [mem_singleton_iff] at h; subst h; exact ⟨by norm_num, by norm_num⟩
    have hunion := setIntegral_union hdisj0 (measurableSet_singleton (0 : ℝ))
      (hint1.union hint2) hsing_int
    rw [← hIoo_split] at hunion
    have hunion12 := setIntegral_union hdisj12 measurableSet_Ioo hint1 hint2
    have hsing : ∫ u in ({0} : Set ℝ), |u| ^ (-(1 / 2 : ℝ)) = 0 := by simp
    linarith
  have hIoo_le (A : ℝ) (hA : ∀ u ∈ Ioo (-1 : ℝ) 1, gaussianPDFReal T 1 u ≤ A) :
      ∫ u in Ioo (-1 : ℝ) 1, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤ 4 * A := by
    have hprob1 : IsProbabilityMeasure (gaussianReal T 1) := inferInstance
    rw [gaussianReal_of_var_ne_zero T one_ne_zero,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF T 1)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ)))
        measurableSet_Ioo]
    have hpt : ∀ u ∈ Ioo (-1 : ℝ) 1,
        (gaussianPDF T 1 u).toReal • |u| ^ (-(1 / 2 : ℝ)) ≤ A * |u| ^ (-(1 / 2 : ℝ)) := by
      intro u hu
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hA u hu) (Real.rpow_nonneg (abs_nonneg _) _)
    have hint_l : IntegrableOn (fun u : ℝ ↦ (gaussianPDF T 1 u).toReal • |u| ^ (-(1 / 2 : ℝ)))
        (Ioo (-1 : ℝ) 1) := by
      have h1 : Integrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ)))
          ((gaussianReal T 1).restrict (Ioo (-1 : ℝ) 1)) := hhint_0.integrableOn
      rw [gaussianReal_of_var_ne_zero T one_ne_zero,
        MeasureTheory.restrict_withDensity measurableSet_Ioo,
        integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF T 1)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      exact h1
    have hint_r : IntegrableOn (fun u : ℝ ↦ A * |u| ^ (-(1 / 2 : ℝ))) (Ioo (-1 : ℝ) 1) := by
      have hball : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℝ) 1) := by
        simpa [Real.norm_eq_abs] using
          TauCeti.integrableOn_norm_rpow_ball (s := -(1 / 2 : ℝ)) (E := ℝ) (mu := volume)
            (by norm_num) (R := 1)
      have hsub : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Ioo (-1 : ℝ) 1) :=
        hball.mono_set fun u hu ↦ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨hu.1, hu.2⟩
      exact hsub.const_mul A
    calc ∫ u in Ioo (-1 : ℝ) 1, (gaussianPDF T 1 u).toReal • |u| ^ (-(1 / 2 : ℝ))
        ≤ ∫ u in Ioo (-1 : ℝ) 1, A * |u| ^ (-(1 / 2 : ℝ)) :=
          setIntegral_mono_on hint_l hint_r measurableSet_Ioo hpt
      _ = A * ∫ u in Ioo (-1 : ℝ) 1, |u| ^ (-(1 / 2 : ℝ)) := integral_const_mul _ _
      _ = 4 * A := by rw [hIoo_4]; ring
  have hfull3 : ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤ 3 := by
    have hprob1 : IsProbabilityMeasure (gaussianReal T 1) := inferInstance
    have hsplit : (∫ u in Ioo (-1 : ℝ) 1, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1)) +
        (∫ u in (Ioo (-1 : ℝ) 1)ᶜ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1)) =
        ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) :=
      integral_add_compl measurableSet_Ioo hhint_0
    have hsqrt2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
    have hin : ∫ u in Ioo (-1 : ℝ) 1, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤ 2 := by
      refine (hIoo_le (1 / 2) fun u _ ↦ ?_).trans (by norm_num)
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u - T) ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (u - T)]))
              (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt2pi
    have hout : ∫ u in (Ioo (-1 : ℝ) 1)ᶜ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤ 1 := by
      have hm : ∫ u in (Ioo (-1 : ℝ) 1)ᶜ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤
          ∫ _ in (Ioo (-1 : ℝ) 1)ᶜ, (1 : ℝ) ∂(gaussianReal T 1) :=
        setIntegral_mono_on hhint_0.integrableOn integrableOn_const
        (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1)).compl (fun u hu ↦ by
          simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hu
          have hu1 : (1 : ℝ) ≤ |u| := by
            rcases hu with hlo | hhi
            · exact (le_abs_self (-u)).trans' (by linarith) |>.trans_eq (abs_neg u)
            · exact hhi.trans (le_abs_self u)
          exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num))
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hm
      exact hm.trans
        ((ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (by simp))
    linarith
  have htail1 : ∫ u in Iic (T / 2), |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤ 20 / T ^ 2 := by
    have hprob1 : IsProbabilityMeasure (gaussianReal T 1) := inferInstance
    have hIic_sub : Iic (T / 2) = (Iic (T / 2) ∩ Ioo (-1) 1) ∪ (Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ) := by
      ext u; simp
    have hdisj : Disjoint (Iic (T / 2) ∩ Ioo (-1) 1) (Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hsplit : ∫ u in Iic (T / 2), |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) =
        (∫ u in Iic (T / 2) ∩ Ioo (-1) 1, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1)) +
        (∫ u in Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1)) := by
      rw [← setIntegral_union hdisj (measurableSet_Iic.inter measurableSet_Ioo.compl)
        hhint_0.integrableOn hhint_0.integrableOn, ← hIic_sub]
    have hin_bound :
        ∫ u in Iic (T / 2) ∩ Ioo (-1) 1, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤
          16 / T ^ 2 := by
      have hmono := setIntegral_mono_set hhint_0.integrableOn
        (ae_of_all _ fun u ↦ Real.rpow_nonneg (abs_nonneg u) _)
        (Eventually.of_forall fun _ (h : _ ∈ Iic (T / 2) ∩ Ioo (-1) 1) ↦ h.2)
      refine hmono.trans ((hIoo_le (4 / T ^ 2) fun u hu ↦ ?_).trans (by ring_nf; rfl))
      have hu1 : u < 1 := hu.2
      have hdist : T / 2 ≤ -(u - T) := by linarith
      have hsq : T ^ 2 / 4 ≤ (u - T) ^ 2 := by nlinarith
      have hexp : Real.exp (-(u - T) ^ 2 / 2) ≤ (T ^ 2 / 8)⁻¹ := by
        have h1 : Real.exp (-(u - T) ^ 2 / 2) = (Real.exp ((u - T) ^ 2 / 2))⁻¹ := by
          rw [show -(u - T) ^ 2 / 2 = -((u - T) ^ 2 / 2) by ring, Real.exp_neg]
        have h2 : (u - T) ^ 2 / 2 ≤ Real.exp ((u - T) ^ 2 / 2) := by
          linarith [Real.add_one_le_exp ((u - T) ^ 2 / 2)]
        have h3 : T ^ 2 / 8 ≤ (u - T) ^ 2 / 2 := by linarith
        rw [h1]
        exact inv_anti₀ (by positivity) (h3.trans h2)
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
      have hsqrt2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
        Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u - T) ^ 2 / 2)
          ≤ (1 / 2) * (T ^ 2 / 8)⁻¹ :=
            mul_le_mul (by rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt2pi) hexp
              (Real.exp_pos _).le (by norm_num)
        _ = 4 / T ^ 2 := by field_simp [hT_pos.ne']; norm_num
    have hout_bound :
        ∫ u in Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤
          4 / T ^ 2 := by
      have hm_le : ∫ u in Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) ≤
          ∫ _ in Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ, (1 : ℝ) ∂(gaussianReal T 1) := by
        refine setIntegral_mono_on hhint_0.integrableOn integrableOn_const
          (measurableSet_Iic.inter measurableSet_Ioo.compl) fun u hu ↦ ?_
        simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hu
        have hu1 : (1 : ℝ) ≤ |u| := by
          rcases hu.2 with hlo | hhi
          · exact (le_abs_self (-u)).trans' (by linarith) |>.trans_eq (abs_neg u)
          · exact hhi.trans (le_abs_self u)
        exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hm_le
      have hcheb : (gaussianReal T 1 (Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ)).toReal ≤ 4 / T ^ 2 := by
        have hsub : Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ ⊆ {u : ℝ | (T ^ 2 / 4) ≤ (u - T) ^ 2} := by
          intro u hu
          have hu_le : u ≤ T / 2 := hu.1
          change T ^ 2 / 4 ≤ (u - T) ^ 2
          nlinarith
        have hvar : ∫ u : ℝ, (u - T) ^ 2 ∂(gaussianReal T 1) = 1 := by
          simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal T 1 1
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u ↦ sq_nonneg (u - T))
          (integrable_sub_sq_gaussianReal_one T) (T ^ 2 / 4)
        rw [Measure.real_def, hvar] at hmarkov
        have hm1 : (gaussianReal T 1 (Iic (T / 2) ∩ (Ioo (-1) 1)ᶜ)).toReal ≤
            (gaussianReal T 1 {u : ℝ | T ^ 2 / 4 ≤ (u - T) ^ 2}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        have hm2 : (gaussianReal T 1 {u : ℝ | T ^ 2 / 4 ≤ (u - T) ^ 2}).toReal ≤ 4 / T ^ 2 := by
          rw [le_div_iff₀ (pow_pos hT_pos 2)]
          linarith
        exact hm1.trans hm2
      exact hm_le.trans hcheb
    rw [hsplit]
    have h20 : (16 / T ^ 2 : ℝ) + 4 / T ^ 2 = 20 / T ^ 2 := by ring
    linarith
  have htail_le :
      ∫ x in E_tail, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≤
        1 / Real.sqrt 2 * (20 / T ^ 2) * 3 := by
    let g : ι → ℝ → ℝ := fun i u ↦
      if i = i₀ then |u| ^ (-(1 / 2 : ℝ)) else if i = i₁ then |u| ^ (-(1 / 2 : ℝ)) else 1
    have hg_int (i : ι) : Integrable (g i) (gaussianReal (θ i) 1) := by
      dsimp only [g]
      split_ifs
      · exact integrable_abs_rpow_neg_half_gaussianReal_one (θ i)
      · exact integrable_abs_rpow_neg_half_gaussianReal_one (θ i)
      · exact integrable_const 1
    have hint_prod :
        Integrable (fun x : ι → ℝ ↦ 1 / Real.sqrt 2 * (|x i₀| ^ (-(1 / 2 : ℝ)) *
          |x i₁| ^ (-(1 / 2 : ℝ)))) P := by
      have hp := Integrable.fintype_prod (μ := fun i : ι ↦ gaussianReal (θ i) 1) hg_int
      refine (hp.const_mul (1 / Real.sqrt 2)).congr (ae_of_all _ fun x ↦ ?_)
      have hfin : ∏ i : ι, g i (x i) = |x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (x i)) (Finset.mem_univ i₀)]
        have hi₀ : g i₀ (x i₀) = |x i₀| ^ (-(1 / 2 : ℝ)) := by simp [g]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ g i (x i)) hi₁_mem]
        have hi₁ : g i₁ (x i₁) = |x i₁| ^ (-(1 / 2 : ℝ)) := by simp [g, hne.symm]
        have hrest : ∀ i ∈ (Finset.univ.erase i₀).erase i₁, g i (x i) = 1 := fun i hi ↦ by
          have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [g, h1, h2]
        rw [Finset.prod_eq_one hrest, mul_one, hi₀, hi₁]
      change 1 / Real.sqrt 2 * ∏ i : ι, g i (x i) = _
      rw [hfin]
    have hae0 : ∀ᵐ x : ι → ℝ ∂P, x i₀ ≠ 0 := by
      have hsing : ∀ᵐ t ∂(gaussianReal (θ i₀) 1), t ≠ 0 := by
        rw [ae_iff, show {t : ℝ | ¬t ≠ 0} = {0} by ext t; simp]
        let _ : NullSingletonClass (gaussianReal (θ i₀) 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        exact measure_singleton 0
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun i : ι ↦ gaussianReal (θ i) 1) (i := i₀)).eventually hsing
    have hae1 : ∀ᵐ x : ι → ℝ ∂P, x i₁ ≠ 0 := by
      have hsing : ∀ᵐ t ∂(gaussianReal (θ i₁) 1), t ≠ 0 := by
        rw [ae_iff, show {t : ℝ | ¬t ≠ 0} = {0} by ext t; simp]
        let _ : NullSingletonClass (gaussianReal (θ i₁) 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        exact measure_singleton 0
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun i : ι ↦ gaussianReal (θ i) 1) (i := i₁)).eventually hsing
    have hpt : ∀ᵐ x : ι → ℝ ∂P, x ∈ E_tail →
        (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ≤
          1 / Real.sqrt 2 * (|x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [hae0, hae1] with x hx0 hx1 _
      have ha0 : 0 < |x i₀| := abs_pos.mpr hx0
      have ha1 : 0 < |x i₁| := abs_pos.mpr hx1
      have hge : |x i₀| ^ 2 + |x i₁| ^ 2 ≤ canonNormSq id x := by
        rw [sq_abs, sq_abs]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i₀, i₁} : Finset ι))
          fun j _ _ ↦ sq_nonneg (x j)
        rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton] at hle
        exact hle
      have hS_le : (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ≤
          (|x i₀| ^ 2 + |x i₁| ^ 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      have ham : 2 * (|x i₀| * |x i₁|) ≤ |x i₀| ^ 2 + |x i₁| ^ 2 := by
        nlinarith [sq_nonneg (|x i₀| - |x i₁|)]
      have h2_le : (|x i₀| ^ 2 + |x i₁| ^ 2) ^ (-(1 / 2 : ℝ)) ≤
          (2 * (|x i₀| * |x i₁|)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ham (by norm_num)
      have hrew : (2 * (|x i₀| * |x i₁|)) ^ (-(1 / 2 : ℝ)) =
          1 / Real.sqrt 2 * (|x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ))) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow ha0.le ha1.le,
          Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← one_div]
      exact hS_le.trans (h2_le.trans_eq hrew)
    have hmono1 : ∫ x in E_tail, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≤
        ∫ x in E_tail, 1 / Real.sqrt 2 * (|x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ))) ∂P :=
      setIntegral_mono_ae_restrict hint_inv.integrableOn hint_prod.integrableOn
        ((ae_restrict_iff' hE_meas).mpr hpt)
    let f_ind : ι → ℝ → ℝ := fun i u ↦
      if i = i₀ then (Iic (T / 2)).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) u
      else if i = i₁ then |u| ^ (-(1 / 2 : ℝ)) else 1
    have hind_eq :
        ∫ x in E_tail, 1 / Real.sqrt 2 * (|x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ))) ∂P =
          1 / Real.sqrt 2 * ∏ i : ι, ∫ u : ℝ, f_ind i u ∂(gaussianReal (θ i) 1) := by
      have hsc : (fun x : ι → ℝ ↦
            E_tail.indicator (fun x ↦ 1 / Real.sqrt 2 *
              (|x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ)))) x) =
          fun x ↦ 1 / Real.sqrt 2 * E_tail.indicator
            (fun x ↦ |x i₀| ^ (-(1 / 2 : ℝ)) * |x i₁| ^ (-(1 / 2 : ℝ))) x := by
        ext x; by_cases hx : x ∈ E_tail <;> simp [hx]
      rw [← integral_indicator hE_meas, hsc, integral_const_mul,
        ← integral_fintype_prod_eq_prod f_ind (μ := fun i : ι ↦ gaussianReal (θ i) 1)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hfin : ∏ i : ι, f_ind i (x i) =
          (Iic (T / 2)).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) (x i₀) *
            |x i₁| ^ (-(1 / 2 : ℝ)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f_ind i (x i)) (Finset.mem_univ i₀)]
        have hi₀ :
            f_ind i₀ (x i₀) =
              (Iic (T / 2)).indicator (fun t ↦ |t| ^ (-(1 / 2 : ℝ))) (x i₀) := by
          simp [f_ind]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ f_ind i (x i)) hi₁_mem]
        have hi₁ : f_ind i₁ (x i₁) = |x i₁| ^ (-(1 / 2 : ℝ)) := by simp [f_ind, hne.symm]
        have hrest : ∀ i ∈ (Finset.univ.erase i₀).erase i₁, f_ind i (x i) = 1 := fun i hi ↦ by
          have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [f_ind, h1, h2]
        rw [Finset.prod_eq_one hrest, mul_one, hi₀, hi₁]
      dsimp only
      rw [hfin]
      by_cases hx : x ∈ E_tail
      · have hx' : x i₀ ∈ Iic (T / 2) := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · have hx' : x i₀ ∉ Iic (T / 2) := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', zero_mul]
    have hprod_eval :
        (∏ i : ι, ∫ u : ℝ, f_ind i u ∂(gaussianReal (θ i) 1)) =
          (∫ u in Iic (T / 2), |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1)) *
            (∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ∫ u : ℝ, f_ind i u ∂(gaussianReal (θ i) 1)) (Finset.mem_univ i₀)]
      have hi₀ : (∫ u : ℝ, f_ind i₀ u ∂(gaussianReal (θ i₀) 1)) =
          ∫ u in Iic (T / 2), |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) := by
        simp only [f_ind, ↓reduceIte, θ]
        exact integral_indicator measurableSet_Iic
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun i ↦ ∫ u : ℝ, f_ind i u ∂(gaussianReal (θ i) 1)) hi₁_mem]
      have hi₁ : (∫ u : ℝ, f_ind i₁ u ∂(gaussianReal (θ i₁) 1)) =
          ∫ u : ℝ, |u| ^ (-(1 / 2 : ℝ)) ∂(gaussianReal T 1) := by
        simp [f_ind, hne.symm, θ]
      have hrest : ∀ i ∈ (Finset.univ.erase i₀).erase i₁,
          (∫ u : ℝ, f_ind i u ∂(gaussianReal (θ i) 1)) = 1 := fun i hi ↦ by
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have h2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [f_ind, h1, h2]
      rw [Finset.prod_eq_one hrest, mul_one, hi₀, hi₁]
    have hprod_le :
        1 / Real.sqrt 2 * ∏ i : ι, ∫ u : ℝ, f_ind i u ∂(gaussianReal (θ i) 1) ≤
          1 / Real.sqrt 2 * (20 / T ^ 2) * 3 := by
      rw [hprod_eval, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul htail1 hfull3 (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) (by positivity)) (by positivity)
    exact hmono1.trans (hind_eq.le.trans hprod_le)
  have h16 : 1 / Real.sqrt 2 * (20 / T ^ 2) * 3 ≤ 60 / T ^ 2 := by
    have hr2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hinv_le : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hr2_gt1.le
    calc 1 / Real.sqrt 2 * (20 / T ^ 2) * 3
        ≤ 1 * (20 / T ^ 2) * 3 := by gcongr
      _ = 60 / T ^ 2 := by ring
  have hT_bd1 : 2 * c * (d - 1) * (2 / T) ≤ c ^ 2 / 2 := by
    have h8 : 8 * (d - 1) / c < T := by
      have : 8 * (d - 1) / c + 4 ≤ T := le_max_left _ _
      linarith
    have hc_mul : 8 * (d - 1) < T * c := (div_lt_iff₀ hc_pos).mp h8
    have : 4 * c * (d - 1) ≤ c ^ 2 / 2 * T := by nlinarith
    rw [show 2 * c * (d - 1) * (2 / T) = (4 * c * (d - 1)) / T by ring, div_le_iff₀ hT_pos]
    exact this
  have hT_bd2 : 2 * c * (d - 1) * (60 / T ^ 2) < c ^ 2 / 2 := by
    have hT_60 : 60 * (d - 1) / c < T := by
      have : 4 + 60 * (d - 1) / c ≤ T := le_max_right _ _
      linarith
    have h60 : 60 * (d - 1) < T * c := (div_lt_iff₀ hc_pos).mp hT_60
    have hsq : 60 / T ^ 2 ≤ 15 / T := by
      rw [div_le_div_iff₀ (pow_pos hT_pos 2) hT_pos]; nlinarith
    have hc1 : 2 * c * (d - 1) * (60 / T ^ 2) ≤ 2 * c * (d - 1) * (15 / T) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hdiv : 2 * c * (d - 1) * (15 / T) = (30 * c * (d - 1)) / T := by ring
    have h30 : 30 * c * (d - 1) < c ^ 2 / 2 * T := by nlinarith
    have hdiv2 : (30 * c * (d - 1)) / T < c ^ 2 / 2 := (div_lt_iff₀ hT_pos).mpr h30
    linarith
  have hcross_lt : 2 * c * (d - 1) *
      ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P < c ^ 2 := by
    have hsum_inv : ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≤ 2 / T + 60 / T ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_inv (by positivity : 0 ≤ 2 * c * (d - 1))
    linarith
  refine ⟨θ, ?_⟩
  rw [quadRisk_gaussianReal_mle θ, hrisk]
  change d < d + c ^ 2 - 2 * c * (d - 1) *
    ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P
  linarith

/-- Exact bivariate standard normal inverse norm expectation:
`E[(X₀² + X₁²)⁻¹/²] = √(π / 2)` for `(X₀, X₁) ~ N(0, 1) × N(0, 1)`. -/
theorem integral_fin2_inv_norm_gaussianZero :
    ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      Real.sqrt (Real.pi / 2) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hint_c : ∫ z : ℂ, ‖z‖ ^ (-1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) =
      Real.pi * Real.sqrt 2 * Real.sqrt Real.pi := by
    have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (-1 : ℝ))
      (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hrpow : (1 / 2 : ℝ) ^ (-(-1 + 2 : ℝ) / 2) = Real.sqrt 2 := by
      rw [show (-(-1 + 2 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, one_div,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num), inv_inv,
        Real.sqrt_eq_rpow, ← one_div]
    have hg : Real.Gamma ((-1 + 2) / 2 : ℝ) = Real.sqrt Real.pi := by
      rw [show (-1 + 2 : ℝ) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    rw [hg, hrpow] at h
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hpi_vol : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) =
      (volume : Measure (Fin 2 → ℝ)) :=
    MeasureTheory.volume_pi
  have hpi_meas : P =
      volume.withDensity (fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, gaussianPDF 0 1 (x i)) := by
    have h1 : P = Measure.pi fun _ : Fin 2 ↦ volume.withDensity (gaussianPDF 0 1) := by
      simp [P, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rw [h1, @_root_.TauCeti.pi_withDensity _ _ _ _ _ inferInstance _
      (fun _ ↦ measurable_gaussianPDF 0 1)
      (fun _ ↦ SigmaFinite.withDensity_of_ne_top' (fun _ ↦ gaussianPDF_lt_top.ne)), hpi_vol]
  have hint_pi : ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P =
      ∫ x : Fin 2 → ℝ, (2 * Real.pi)⁻¹ *
        ((canonNormSq id x) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * canonNormSq id x)) := by
    have hae_fin : ∀ᵐ x : Fin 2 → ℝ ∂volume,
        (∏ i : Fin 2, gaussianPDF 0 1 (x i)) < ∞ :=
      ae_of_all _ fun x ↦ ENNReal.prod_lt_top (fun _ _ ↦ gaussianPDF_lt_top)
    rw [hpi_meas]
    have hwd := integral_withDensity_eq_integral_toReal_smul
        (Finset.univ.measurable_prod fun i _ ↦
          (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i))
        hae_fin (fun x : Fin 2 → ℝ ↦ (canonNormSq id x) ^ (-(1 / 2 : ℝ)))
    dsimp only [Function.comp_apply] at hwd
    rw [hwd]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (∏ i : Fin 2, gaussianPDF 0 1 (x i)).toReal •
        (canonNormSq id x) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi)⁻¹ *
        ((canonNormSq id x) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * canonNormSq id x))
    rw [ENNReal.toReal_prod, Fin.prod_univ_two, smul_eq_mul, gaussianPDF_def]; dsimp only
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hnorm : canonNormSq id x = x 0 ^ 2 + x 1 ^ 2 := by
      simp [canonNormSq_apply, Fin.sum_univ_two]
    have hinv2 : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : Real.exp (-(x 0 ^ 2 / 2)) * Real.exp (-(x 1 ^ 2 / 2)) =
        Real.exp (-(1 / 2 : ℝ) * canonNormSq id x) := by
      rw [← Real.exp_add, hnorm]; congr 1; ring
    calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0 ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 1 ^ 2 / 2)))) *
          (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            ((canonNormSq id x) ^ (-(1 / 2 : ℝ)) *
              (Real.exp (-(x 0 ^ 2 / 2)) * Real.exp (-(x 1 ^ 2 / 2)))) := by ring
      _ = (2 * Real.pi)⁻¹ *
            ((canonNormSq id x) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * canonNormSq id x)) := by
          rw [hinv2, hexp]
  have hint_equiv :
      ∫ x : Fin 2 → ℝ,
          (canonNormSq id x) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * canonNormSq id x) =
        ∫ z : ℂ, ‖z‖ ^ (-1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    rw [← Complex.volume_preserving_equiv_pi.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hz : canonNormSq id (Complex.measurableEquivPi z) = ‖z‖ ^ 2 := by
      simp only [canonNormSq_apply, id_eq, Fin.sum_univ_two, Complex.measurableEquivPi_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    dsimp only [Function.comp_apply]
    rw [hz, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_natCast]
  rw [hint_pi, integral_const_mul, hint_equiv, hint_c]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_div : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le 2
  rw [hsqrt_div]
  field_simp [hpi_ne, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [hr2_sq]

/-- **Erratum counterexample for bounded minimaxity in Theorem 2.1(b) (`main.tex:101, 164`)**:
on `Θ = {θ : Fin 2 → ℝ | ∑ i, θ i ^ 2 ≤ (1 / 3) ^ 2}`, constant `0` achieves worst-case
quadratic risk `≤ 1 / 9`, so `minimaxRisk ≤ ENNReal.ofReal (1 / 9)`, whereas at `θ = 0 ∈ Θ` both
`mleEstimator` (risk `2`) and `shrinkageEstimator id c` (risk `> 1 / 9` for every `c : ℝ`) violate
`IsMinimaxEstimator`. -/
theorem theorem_2_1_bounded_minimax_counterexample :
    let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∑ i : Fin 2, θ i ^ 2 ≤ (1 / 3 : ℝ) ^ 2}
    let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ gaussianReal (θ i) 1
    let ℓ : Θ → (Fin 2 → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
    let PK : Kernel Θ (Fin 2 → ℝ) :=
      Kernel.comap
        (Kernel.map
          { toFun := fun θ ↦ multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
            measurable' :=
              (measurable_multivariateGaussian.comp
                ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.prodMk measurable_const)) }
          WithLp.ofLp)
        Subtype.val measurable_subtype_coe
    (∀ θ ∈ Θ, quadRisk (P θ) θ (fun _ ↦ 0) ≤ 1 / 9) ∧
    (quadRisk (P 0) 0 mleEstimator = 2) ∧
    (∀ c : ℝ, 1 / 9 < quadRisk (P 0) 0 (shrinkageEstimator id c)) ∧
    minimaxRisk ℓ PK ≤ ENNReal.ofReal (1 / 9) ∧
    (∀ h : Measurable (mleEstimator : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic mleEstimator h)) ∧
    (∀ c : ℝ, ∀ h : Measurable (shrinkageEstimator (ι := Fin 2) id c),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic (shrinkageEstimator id c) h)) := by
  dsimp only
  let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∑ i : Fin 2, θ i ^ 2 ≤ (1 / 3 : ℝ) ^ 2}
  let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ gaussianReal (θ i) 1
  let ℓ : Θ → (Fin 2 → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
  let PK_raw : Kernel (Fin 2 → ℝ) (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun θ ↦ multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      measurable' :=
        (measurable_multivariateGaussian.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.prodMk measurable_const)) }
  let PK_base : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) := Kernel.map PK_raw WithLp.ofLp
  let PK : Kernel Θ (Fin 2 → ℝ) := Kernel.comap PK_base Subtype.val measurable_subtype_coe
  have hPK_eq (θ : Θ) : PK θ = P θ.1 := by
    have hmap := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (WithLp.toLp 2 θ.1)
    have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    have h1 : PK θ = (multivariateGaussian (WithLp.toLp 2 θ.1) (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        WithLp.ofLp := by
      rw [Kernel.comap_apply, Kernel.map_apply _ hmeas_of]
      rfl
    rw [h1, hmap, Measure.map_map hmeas_of
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable]
    have hid : ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ∘
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))) = id := by
      ext x i; rfl
    rw [hid, Measure.map_id]
  have hPK_markov : IsMarkovKernel PK := by
    refine ⟨fun θ ↦ ?_⟩
    rw [hPK_eq θ]
    have : IsProbabilityMeasure (Measure.pi fun i ↦ gaussianReal (θ.1 i) 1) := inferInstance
    exact this
  have hzero_risk (θ : Fin 2 → ℝ) (hθ : θ ∈ Θ) : quadRisk (P θ) θ (fun _ ↦ 0) ≤ 1 / 9 := by
    have : ∀ i : Fin 2, IsProbabilityMeasure (gaussianReal (θ i) 1) := fun _ ↦ inferInstance
    rw [quadRisk_def]
    simp only [Pi.zero_apply, zero_sub, even_two, Even.neg_pow, integral_const,
      probReal_univ, one_smul]
    exact le_trans hθ (by norm_num)
  have hmle_risk : quadRisk (P 0) 0 mleEstimator = 2 := by
    simpa [P] using quadRisk_gaussianReal_mle (0 : Fin 2 → ℝ)
  have hshr_risk (c : ℝ) : 1 / 9 < quadRisk (P 0) 0 (shrinkageEstimator id c) := by
    have heq : P 0 = Measure.pi fun i : Fin 2 ↦ gaussianHudsonFamily.measure ((0 : Fin 2 → ℝ) i) :=
      congrArg Measure.pi (funext fun i ↦ (gaussianHudsonFamily_measure 0).symm)
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have hq := theorem_2_1_risk_eq gaussianHudsonFamily
      (by simp : 2 ≤ Fintype.card (Fin 2)) (0 : Fin 2 → ℝ)
      (fun i ↦ by rw [gaussianHudsonFamily_paramSet]; trivial)
      (fun i ↦ by
        change Integrable (fun u : ℝ ↦ (u - (0 : Fin 2 → ℝ) i) ^ 2)
          (gaussianHudsonFamily.measure 0)
        rw [gaussianHudsonFamily_measure 0]
        exact integrable_sub_sq_gaussianReal_one 0)
      h01
      (by
        change Integrable (fun u : ℝ ↦ |gaussianHudsonFamily.canonStat u| ^ (-(1 / 2 : ℝ)))
          (gaussianHudsonFamily.measure 0)
        rw [gaussianHudsonFamily_measure 0, gaussianHudsonFamily_canonStat]
        exact integrable_abs_rpow_neg_half_gaussianReal_one 0)
      (by
        change Integrable (fun u : ℝ ↦ |gaussianHudsonFamily.canonStat u| ^ (-(1 / 2 : ℝ)))
          (gaussianHudsonFamily.measure 0)
        rw [gaussianHudsonFamily_measure 0, gaussianHudsonFamily_canonStat]
        exact integrable_abs_rpow_neg_half_gaussianReal_one 0)
      (fun i ↦ (tendsto_weight_mul_density_gaussianHudsonFamily 0).1)
      (fun i ↦ (tendsto_weight_mul_density_gaussianHudsonFamily 0).2) c
    have hmle0 :
        quadRisk (Measure.pi fun i : Fin 2 ↦ gaussianHudsonFamily.measure ((0 : Fin 2 → ℝ) i))
          (0 : Fin 2 → ℝ) mleEstimator = 2 := by
      rw [← heq]; exact hmle_risk
    rw [hmle0, ← heq] at hq
    simp only [gaussianHudsonFamily_canonStat] at hq
    have hP0 : P 0 = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by simp [P]
    rw [hq, hP0, integral_fin2_inv_norm_gaussianZero]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hpi_lt : Real.pi < (32 / 10 : ℝ) := Real.pi_lt_d2.trans (by norm_num)
    have hcomp : 2 + c ^ 2 - 2 * c * 1 * Real.sqrt (Real.pi / 2) =
        (c - Real.sqrt (Real.pi / 2)) ^ 2 + (2 - Real.pi / 2) := by
      have hsq : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 :=
        Real.sq_sqrt (by positivity [Real.pi_pos])
      linarith [show (c - Real.sqrt (Real.pi / 2)) ^ 2 =
        c ^ 2 - 2 * c * Real.sqrt (Real.pi / 2) + Real.sqrt (Real.pi / 2) ^ 2 by ring]
    nlinarith [sq_nonneg (c - Real.sqrt (Real.pi / 2)), hpi_lt]
  have hest_le (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (hf : Measurable f) (θ : Θ) :
      ENNReal.ofReal (quadRisk (P θ.1) θ.1 f) ≤
        estimatorRisk ℓ PK (Kernel.deterministic f hf) θ := by
    rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hf, hPK_eq θ]
    have hmeas_y : Measurable (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, (y i - θ.1 i) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).sub measurable_const).pow_const 2
    change ENNReal.ofReal (∫ x : Fin 2 → ℝ, ∑ i : Fin 2, (f x i - θ.1 i) ^ 2 ∂P θ.1) ≤
      ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2) ∂((P θ.1).map f)
    rw [lintegral_map hmeas_y.ennreal_ofReal hf]
    exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
  have hest_zero (θ : Θ) :
      estimatorRisk ℓ PK (Kernel.deterministic (fun _ ↦ 0) measurable_const) θ ≤
        ENNReal.ofReal (1 / 9) := by
    rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ measurable_const,
      hPK_eq θ]
    have hmeas_y : Measurable (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, (y i - θ.1 i) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).sub measurable_const).pow_const 2
    change ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
        ∂((P θ.1).map (fun _ ↦ (0 : Fin 2 → ℝ))) ≤
      ENNReal.ofReal (1 / 9)
    rw [lintegral_map hmeas_y.ennreal_ofReal measurable_const]
    have hconst :
        (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (∑ i : Fin 2, ((0 : Fin 2 → ℝ) i - θ.1 i) ^ 2)) =
          fun _ ↦ ENNReal.ofReal (∑ i : Fin 2, θ.1 i ^ 2) := by
      ext x; simp
    have : IsProbabilityMeasure (P θ.1) := by
      change IsProbabilityMeasure (Measure.pi fun i ↦ gaussianReal (θ.1 i) 1); infer_instance
    rw [hconst, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_trans θ.2 (by norm_num))
  have hmin_le : minimaxRisk ℓ PK ≤ ENNReal.ofReal (1 / 9) :=
    (minimaxRisk_le_iSup_estimatorRisk ℓ PK
      (Kernel.deterministic (fun _ ↦ 0) measurable_const)).trans (iSup_le fun θ ↦ hest_zero θ)
  let θ0 : Θ := ⟨0, by simp [Θ]⟩
  have hmle_not : ∀ h : Measurable (mleEstimator : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic mleEstimator h) := by
    intro h hm
    have hsup := hm.iSup_estimatorRisk_eq
    have hle1 : ENNReal.ofReal 2 ≤ minimaxRisk ℓ PK := by
      have h1 : ENNReal.ofReal (quadRisk (P 0) 0 mleEstimator) ≤
          estimatorRisk ℓ PK (Kernel.deterministic mleEstimator h) θ0 := hest_le mleEstimator h θ0
      rw [hmle_risk] at h1
      exact h1.trans
        ((le_iSup (estimatorRisk ℓ PK (Kernel.deterministic mleEstimator h)) θ0).trans_eq hsup)
    have hlt : ENNReal.ofReal (1 / 9 : ℝ) < ENNReal.ofReal 2 :=
      ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact not_lt_of_ge (hle1.trans hmin_le) hlt
  have hshr_not : ∀ c : ℝ, ∀ h : Measurable (shrinkageEstimator (ι := Fin 2) id c),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic (shrinkageEstimator id c) h) := by
    intro c h hm
    have hsup := hm.iSup_estimatorRisk_eq
    have h1 : ENNReal.ofReal (quadRisk (P 0) 0 (shrinkageEstimator id c)) ≤
        estimatorRisk ℓ PK (Kernel.deterministic (shrinkageEstimator id c) h) θ0 :=
      hest_le (shrinkageEstimator id c) h θ0
    have hlt : ENNReal.ofReal (1 / 9 : ℝ) <
        ENNReal.ofReal (quadRisk (P 0) 0 (shrinkageEstimator id c)) :=
      ENNReal.ofReal_lt_ofReal_iff (by linarith [hshr_risk c]) |>.mpr (hshr_risk c)
    have hle1 : ENNReal.ofReal (quadRisk (P 0) 0 (shrinkageEstimator id c)) ≤ minimaxRisk ℓ PK :=
      h1.trans ((le_iSup
        (estimatorRisk ℓ PK (Kernel.deterministic (shrinkageEstimator id c) h)) θ0).trans_eq hsup)
    exact not_lt_of_ge (hle1.trans hmin_le) (hlt.trans_le' le_rfl)
  exact ⟨hzero_risk, hmle_risk, hshr_risk, hmin_le, hmle_not, hshr_not⟩

end Papers.arxiv_2308_02641
