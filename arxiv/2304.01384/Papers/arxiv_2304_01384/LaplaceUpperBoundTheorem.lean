module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.LaplaceUpperBound
public import Papers.arxiv_2304_01384.LevelSetCompactness
public import PaperLib.Probability.LargeDeviations.LaplacePrinciple

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Proof of the Laplace Upper Bound (Theorem 4.1)

This module formalizes Section 4.2 (`main.tex`, lines 995–1088)
and Theorem 4.1 (`\label{thm:laplaceupperbound1}`, lines 650–656) of Amarjit Budhiraja, Adam
Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting
Markov chains* (`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- Pointwise disintegration and admissibility consequences of Lemma 4.4 (`\label{lemchar}`,
  equations `\eqref{eq:851}`, `\eqref{eq:etastartoetastarcheck}`, `\eqref{eq:615}`,
  `\eqref{eq:920}`, lines 1025–1085):
  `marginal3Prob_tupleBeta_eq_expNegProb`,
  `hasZeroOffSupportIntegral_disintegrateDiscountedControl_of_weakLimit`,
  `hasBalancedMarginalsAE_disintegrateDiscountedControl_of_weakLimit`,
  `ae_disintegrateLambda_eq_fstProb_disintegrateDiscountedControl`,
  `solvesRateControl_disintegrateDiscountedControl_of_weakLimit`,
  `isAdmissibleRateControl_disintegrateDiscountedControl_of_weakLimit`,
  `tupleTheta_eq_discountedRefProb_of_weakLimit`,
  `simcRate_tupleL_zero_le_klDiv_tupleBeta_tupleTheta`.
- Theorem 4.1 (`\label{thm:laplaceupperbound1}`, lines 650–656 and 998–1087):
  `hasLaplaceUpperBound_simc`, `hasLaplaceUpperBound_simc_add_one`,
  `laplaceUpperBound_simc_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Pointwise Disintegration and Rate-Function Lower Bound on Weak Limits -/

section WeakLimitDisintegration

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

private theorem measurable_exp_neg_ofReal :
    Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable

private theorem toReal_setLIntegral_Iic_nnrealLebesgue {f : ℝ≥0 → ℝ} (hf : Measurable f)
    (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1) (t : ℝ≥0) :
    (∫⁻ s in Iic t, ENNReal.ofReal (f s) ∂nnrealLebesgue).toReal =
      ∫ s in Icc (0 : ℝ) t, f (Real.toNNReal s) := by
  rw [← lintegral_indicator measurableSet_Iic, lintegral_nnrealLebesgue]
  have hcongr : EqOn (fun s : ℝ ↦ (Iic t).indicator (fun r ↦ ENNReal.ofReal (f r))
      (Real.toNNReal s))
      ((Icc (0 : ℝ) t).indicator (fun s ↦ ENNReal.ofReal (f (Real.toNNReal s))))
      (Ici (0 : ℝ)) := fun s hs ↦ by
    have hmem : Real.toNNReal s ∈ Iic t ↔ s ∈ Icc (0 : ℝ) t :=
      ⟨fun h ↦ ⟨hs, Real.toNNReal_le_iff_le_coe.mp h⟩,
        fun h ↦ Real.toNNReal_le_iff_le_coe.mpr h.2⟩
    by_cases hst : s ∈ Icc (0 : ℝ) t <;>
      simp [indicator, hst, hmem.mpr, mt hmem.mp]
  rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset Icc_subset_Ici_self]
  have hint : IntegrableOn (fun s : ℝ ↦ f (Real.toNNReal s)) (Icc (0 : ℝ) t) :=
    ⟨(hf.comp continuous_real_toNNReal.measurable).aestronglyMeasurable,
      HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top <|
        Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ hf0 _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hf0 _)]

omit [Fintype S] in
private theorem integrableOn_exp_neg_mul_probMass_Icc [Finite S]
    {η : ℝ → ProbabilityMeasure (S × S)} (hη : IsMeasurableRateControl η) (p : S × S) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probMass (η s) p) (Icc (0 : ℝ) t) := by
  cases nonempty_fintype S
  refine (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono'
    ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (hη.aestronglyMeasurable_on ((measurable_iff_forall_probMass.mp measurable_id) p)
        Icc_subset_Ici_self measurableSet_Icc)) (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
    abs_of_nonneg (probMass_nonneg (η s) p)]
  exact mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one (η s) p)

/-- Shared uniqueness lemma for bounded $[0, 1]$-valued densities weighted by $e^{-s}$ on all
initial intervals $[0, t]$. -/
private theorem ae_eq_of_forall_integral_Icc_exp_neg_eq {f₁ f₂ : ℝ → ℝ}
    (hf₁m : Measurable (fun s : ℝ≥0 ↦ f₁ s)) (hf₂m : Measurable (fun s : ℝ≥0 ↦ f₂ s))
    (hf₁b : ∀ s : ℝ≥0, 0 ≤ f₁ s ∧ f₁ s ≤ 1) (hf₂b : ∀ s : ℝ≥0, 0 ≤ f₂ s ∧ f₂ s ≤ 1)
    (heq : ∀ t : ℝ≥0, (∫ s in Icc (0 : ℝ) t, Real.exp (-s) * f₁ s) =
      ∫ s in Icc (0 : ℝ) t, Real.exp (-s) * f₂ s) :
    ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), f₁ s = f₂ s := by
  let μ₀ : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  let F : (ℝ → ℝ) → ℝ → ℝ≥0∞ := fun g s ↦ ENNReal.ofReal (Real.exp (-s) * g (Real.toNNReal s))
  have hFm : ∀ g, Measurable (fun s : ℝ≥0 ↦ g s) → Measurable (F g) := fun _ hgm ↦
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.mul
      (hgm.comp continuous_real_toNNReal.measurable))
  have hfin₁ : IsFiniteMeasure ((μ₀.withDensity (F f₁)).map Real.toNNReal) := ⟨by
    rw [Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (setLIntegral_mono measurable_exp_neg_ofReal fun s _ ↦ ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (Real.exp_pos (-s)).le (hf₁b _).2)).trans_lt ?_
    rw [lintegral_exp_neg_Ici]; exact ENNReal.one_lt_top⟩
  have hcalc : ∀ g, Measurable (fun s : ℝ≥0 ↦ g s) → (∀ s : ℝ≥0, 0 ≤ g s ∧ g s ≤ 1) →
      ∀ t : ℝ≥0, ((μ₀.withDensity (F g)).map Real.toNNReal) (Iic t) =
        ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, Real.exp (-s) * g s) := fun g hgm hgb t ↦ by
    rw [Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Iic,
      withDensity_apply _ (continuous_real_toNNReal.measurable measurableSet_Iic),
      Measure.restrict_restrict (continuous_real_toNNReal.measurable measurableSet_Iic)]
    have hset : Real.toNNReal ⁻¹' Iic t ∩ Ici (0 : ℝ) = Icc (0 : ℝ) t := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Real.toNNReal_le_iff_le_coe.mp h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Real.toNNReal_le_iff_le_coe.mpr h2, h1⟩⟩
    rw [hset]
    have hint_g : IntegrableOn (fun s ↦ Real.exp (-s) * g s) (Icc (0 : ℝ) t) := by
      refine ⟨((Real.continuous_exp.comp continuous_neg).measurable.mul
        (hgm.comp continuous_real_toNNReal.measurable)).aestronglyMeasurable.congr ?_,
        HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        change Real.exp (-s) * g (Real.toNNReal s : ℝ) = _; rw [Real.coe_toNNReal s hs.1]
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hgb_s := hgb (Real.toNNReal s); rw [Real.coe_toNNReal s hs.1] at hgb_s
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)), abs_of_nonneg hgb_s.1]
        exact (mul_le_of_le_one_right (Real.exp_pos (-s)).le hgb_s.2).trans
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
    have hnn : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), 0 ≤ Real.exp (-s) * g s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hgb_s := hgb (Real.toNNReal s); rw [Real.coe_toNNReal s hs.1] at hgb_s
      exact mul_nonneg (Real.exp_pos (-s)).le hgb_s.1
    have hlcongr : EqOn (F g) (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s) * g s))
        (Icc (0 : ℝ) t) := fun s hs ↦ by dsimp only [F]; rw [Real.coe_toNNReal s hs.1]
    rw [setLIntegral_congr_fun measurableSet_Icc hlcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_g hnn]
  have hwd_eq : (μ₀.withDensity (F f₁)).map Real.toNNReal =
      (μ₀.withDensity (F f₂)).map Real.toNNReal :=
    Measure.ext_of_Iic _ _ fun t ↦ by rw [hcalc f₁ hf₁m hf₁b t, hcalc f₂ hf₂m hf₂b t, heq t]
  have hwd_real : μ₀.withDensity (F f₁) = μ₀.withDensity (F f₂) := Measure.ext fun B hB ↦ by
    have hpull : ∀ H : ℝ → ℝ≥0∞, μ₀.withDensity H B =
        ((μ₀.withDensity H).map Real.toNNReal) (((↑) : ℝ≥0 → ℝ) ⁻¹' B) := fun H ↦ by
      have hmB := continuous_real_toNNReal.measurable (NNReal.continuous_coe.measurable hB)
      rw [Measure.map_apply continuous_real_toNNReal.measurable
        (NNReal.continuous_coe.measurable hB), withDensity_apply _ hB, withDensity_apply _ hmB,
        Measure.restrict_restrict hB, Measure.restrict_restrict hmB]
      congr 2; ext s; simp only [mem_inter_iff, mem_preimage, mem_Ici]
      exact ⟨fun ⟨hsB, hs0⟩ ↦ ⟨by rwa [Real.coe_toNNReal s hs0], hs0⟩,
        fun ⟨hsB, hs0⟩ ↦ ⟨by rwa [Real.coe_toNNReal s hs0] at hsB, hs0⟩⟩
    rw [hpull (F f₁), hpull (F f₂), hwd_eq]
  have hae_F := (withDensity_eq_iff_of_sigmaFinite (hFm f₁ hf₁m).aemeasurable
    (hFm f₂ hf₂m).aemeasurable).mp hwd_real
  filter_upwards [hae_F, ae_restrict_mem measurableSet_Ici] with s hs hs0
  have hreal := congrArg ENNReal.toReal hs
  dsimp only [F] at hreal
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos (-s)).le (hf₁b _).1),
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos (-s)).le (hf₂b _).1),
    Real.coe_toNNReal s hs0] at hreal
  exact mul_left_cancel₀ (Real.exp_pos (-s)).ne' hreal

/-- From Lemma 4.4 `(c)`–`(d)`, the third marginal $\beta^*_{(3)}$ of any weak
limit point equals the unit-rate exponential law $e^{-s}\,ds$. -/
theorem marginal3Prob_tupleBeta_eq_expNegProb {G : ProbabilityMeasure S → Matrix S S ℝ}
    {A : Matrix S S ℝ} {x₀ : S} {z : ControlledTupleSpace S}
    (hz : WeakLimitCharacterization G A x₀ z) :
    marginal3Prob (tupleBeta z) = expNegProb := by
  apply ProbabilityMeasure.toMeasure_injective
  have hmarg : (marginal3Prob (tupleBeta z) : Measure ℝ≥0) =
      (tupleGamma z : Measure (S × ℝ≥0)).map Prod.snd := by
    rw [← congrArg ProbabilityMeasure.toMeasure hz.marginals_eq.1]
    have hm13 : Measurable (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    change (((tupleBeta z : Measure (S × S × ℝ≥0)).map Prod.snd).map Prod.snd) =
      ((tupleBeta z : Measure (S × S × ℝ≥0)).map
        (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2))).map Prod.snd
    rw [Measure.map_map measurable_snd measurable_snd, Measure.map_map measurable_snd hm13]; rfl
  rw [hmarg]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply measurable_snd hB,
    show (Prod.snd ⁻¹' B : Set (S × ℝ≥0)) = ⋃ x ∈ (Finset.univ : Finset S), ({x} : Set S) ×ˢ B by
      ext ⟨x, s⟩; simp,
    measure_biUnion_finset
      (fun x _ y _ hxy ↦ disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.1.symm ▸ h2.1))
      (fun x _ ↦ (measurableSet_singleton x).prod hB)]
  have hmeas_x : ∀ x : S, Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal
      (Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)) := fun x ↦
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.mul
        ((measurable_iff_forall_probMass.mp
          (measurable_disintegrateLambda x₀ (tupleLambda z))) x))
  calc ∑ x : S, (tupleGamma z : Measure (S × ℝ≥0)) ({x} ×ˢ B)
      = ∑ x : S, ∫⁻ s in B, ENNReal.ofReal
          (Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
          ∂nnrealLebesgue := Finset.sum_congr rfl fun x _ ↦ hz.gamma_eq x hB
    _ = ∫⁻ s in B, ∑ x : S, ENNReal.ofReal
          (Real.exp (-(s : ℝ)) * probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
          ∂nnrealLebesgue := (lintegral_finsetSum _ fun x _ ↦ hmeas_x x).symm
    _ = ∫⁻ s in B, ENNReal.ofReal (Real.exp (-(s : ℝ))) ∂nnrealLebesgue :=
        setLIntegral_congr_fun hB fun s _ ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
            mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ _),
            ← Finset.mul_sum, sum_probMass, mul_one]
    _ = (expNegProb : Measure ℝ≥0) B := by
        rw [← lintegral_indicator hB, lintegral_nnrealLebesgue]
        change _ = (((volume.restrict (Ici (0 : ℝ))).withDensity
          (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)))).map Real.toNNReal) B
        rw [Measure.map_apply continuous_real_toNNReal.measurable hB,
          withDensity_apply _ (continuous_real_toNNReal.measurable hB),
          ← lintegral_indicator (continuous_real_toNNReal.measurable hB)]
        refine setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
        by_cases hmem : Real.toNNReal s ∈ B <;>
          simp [indicator, hmem, Real.coe_toNNReal s hs]

private theorem integral_Icc_exp_neg_fstProb_disintegrate
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z)
    (x : S) (t : ℝ≥0) :
    (∫ s in Icc (0 : ℝ) t,
      Real.exp (-s) * probMass (fstProb (disintegrateDiscountedControl (tupleBeta z) s)) x) =
      (tupleGamma z : Measure (S × ℝ≥0)).real ({x} ×ˢ Iic t) := by
  let η := disintegrateDiscountedControl (tupleBeta z)
  have hη := isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)
  have hrec := discountedControlProb_disintegrateDiscountedControl
    (marginal3Prob_tupleBeta_eq_expNegProb hz)
  rw [show (fun s : ℝ ↦ Real.exp (-s) * probMass (fstProb (η s)) x) =
        fun s ↦ ∑ y : S, Real.exp (-s) * probMass (η s) (x, y) from
      funext fun s ↦ by rw [probMass_fstProb, Finset.mul_sum],
    integral_finsetSum _ fun y _ ↦ integrableOn_exp_neg_mul_probMass_Icc hη (x, y) t,
    Finset.sum_congr rfl fun y _ ↦ by
      rw [← measureReal_Iic_discountedControlProb η hη x y t, hrec],
    ← hz.marginals_eq.1]
  have hm13 : Measurable (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  change _ = ((tupleBeta z : Measure (S × S × ℝ≥0)).map
    (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2))).real ({x} ×ˢ Iic t)
  rw [map_measureReal_apply hm13 ((measurableSet_singleton x).prod measurableSet_Iic),
    show (fun q : S × S × ℝ≥0 ↦ (q.1, q.2.2)) ⁻¹' ({x} ×ˢ Iic t) =
      ⋃ y ∈ (Finset.univ : Finset S), ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Iic t) by
        ext ⟨a, b, s⟩; simp,
    measureReal_biUnion_finset
      (fun y₁ _ y₂ _ hy ↦ disjoint_left.mpr fun _ h1 h2 ↦ hy (h1.2.1.symm ▸ h2.2.1))
      (fun y _ ↦
        (measurableSet_singleton x).prod ((measurableSet_singleton y).prod measurableSet_Iic))]

private theorem integral_Icc_exp_neg_sndProb_disintegrate
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z)
    (x : S) (t : ℝ≥0) :
    (∫ s in Icc (0 : ℝ) t,
      Real.exp (-s) * probMass (sndProb (disintegrateDiscountedControl (tupleBeta z) s)) x) =
      (tupleGamma z : Measure (S × ℝ≥0)).real ({x} ×ˢ Iic t) := by
  let η := disintegrateDiscountedControl (tupleBeta z)
  have hη := isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)
  have hrec := discountedControlProb_disintegrateDiscountedControl
    (marginal3Prob_tupleBeta_eq_expNegProb hz)
  rw [show (fun s : ℝ ↦ Real.exp (-s) * probMass (sndProb (η s)) x) =
        fun s ↦ ∑ y : S, Real.exp (-s) * probMass (η s) (y, x) from
      funext fun s ↦ by rw [probMass_sndProb, Finset.mul_sum],
    integral_finsetSum _ fun y _ ↦ integrableOn_exp_neg_mul_probMass_Icc hη (y, x) t,
    Finset.sum_congr rfl fun y _ ↦ by
      rw [← measureReal_Iic_discountedControlProb η hη y x t, hrec],
    ← hz.marginals_eq.2.1]
  change _ = ((tupleBeta z : Measure (S × S × ℝ≥0)).map Prod.snd).real ({x} ×ˢ Iic t)
  rw [map_measureReal_apply measurable_snd ((measurableSet_singleton x).prod measurableSet_Iic),
    show Prod.snd ⁻¹' ({x} ×ˢ Iic t) =
      ⋃ y ∈ (Finset.univ : Finset S), ({y} : Set S) ×ˢ (({x} : Set S) ×ˢ Iic t) by
        ext ⟨a, b, s⟩; simp,
    measureReal_biUnion_finset
      (fun y₁ _ y₂ _ hy ↦ disjoint_left.mpr fun _ h1 h2 ↦ hy (h1.1.symm ▸ h2.1))
      (fun y _ ↦
        (measurableSet_singleton y).prod ((measurableSet_singleton x).prod measurableSet_Iic))]

/-- Property `(P1)`: the disintegrated control $\eta^*$ of $\beta^*$ has zero integral on $[0, t]$
for every $(x, y) \notin A_+$. -/
theorem hasZeroOffSupportIntegral_disintegrateDiscountedControl_of_weakLimit
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z) :
    HasZeroOffSupportIntegral A (disintegrateDiscountedControl (tupleBeta z)) := by
  intro p hp t ht
  let t' : ℝ≥0 := ⟨t, ht⟩
  let η := disintegrateDiscountedControl (tupleBeta z)
  have hη := isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)
  have hzero_exp : ∫ s in Icc (0 : ℝ) t, Real.exp (-s) * probMass (η s) p = 0 := by
    have h1 := measureReal_Iic_discountedControlProb η hη p.1 p.2 t'
    rw [discountedControlProb_disintegrateDiscountedControl
      (marginal3Prob_tupleBeta_eq_expNegProb hz)] at h1
    change ∫ s in Icc (0 : ℝ) t', Real.exp (-s) * probMass (η s) (p.1, p.2) = 0
    rw [← h1, Measure.real, hz.beta_off_posSupport p hp measurableSet_Iic, ENNReal.toReal_zero]
  have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) t, probMass (η s) p :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ probMass_nonneg _ _
  have hle : Real.exp (-t) * (∫ s in Icc (0 : ℝ) t, probMass (η s) p) ≤ 0 := by
    rw [← integral_const_mul]
    exact (setIntegral_mono_on ((hη.integrableOn_probMass_Icc p ht).const_mul _)
      (integrableOn_exp_neg_mul_probMass_Icc hη p t') measurableSet_Icc fun s hs ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs.2))
          (probMass_nonneg _ _)).trans_eq hzero_exp
  nlinarith [Real.exp_pos (-t)]

/-- Property `(P2)`: the disintegrated control $\eta^*$ of $\beta^*$ has balanced marginals
$\eta^*_{(1)}(s) = \eta^*_{(2)}(s)$ for Lebesgue-a.e. $s \ge 0$. -/
theorem hasBalancedMarginalsAE_disintegrateDiscountedControl_of_weakLimit
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z) :
    HasBalancedMarginalsAE (disintegrateDiscountedControl (tupleBeta z)) := by
  let η := disintegrateDiscountedControl (tupleBeta z)
  have hη := isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)
  have hcoord : ∀ x : S, ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))),
      probMass (fstProb (η s)) x = probMass (sndProb (η s)) x := fun x ↦
    ae_eq_of_forall_integral_Icc_exp_neg_eq
      (((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp hη)
      (((measurable_iff_forall_probMass.mp measurable_sndProb) x).comp hη)
      (fun _ ↦ ⟨probMass_nonneg _ _, probMass_le_one _ _⟩)
      (fun _ ↦ ⟨probMass_nonneg _ _, probMass_le_one _ _⟩) fun t ↦
      (integral_Icc_exp_neg_fstProb_disintegrate hz x t).trans
        (integral_Icc_exp_neg_sndProb_disintegrate hz x t).symm
  exact (eventually_all.mpr hcoord).mono fun _ hs ↦ ext_probMass hs

/-- Identification of the disintegrated kernel $\check\Lambda^*(\cdot \mid s)$ with the first
marginal $\eta^*_{(1)}(s)$ for Lebesgue-a.e. $s \ge 0$. -/
theorem ae_disintegrateLambda_eq_fstProb_disintegrateDiscountedControl
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z) :
    ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))),
      disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s) =
        fstProb (disintegrateDiscountedControl (tupleBeta z) s) := by
  let η := disintegrateDiscountedControl (tupleBeta z)
  have hη := isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)
  have hcoord : ∀ x : S, ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))),
      probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x =
        probMass (fstProb (η s)) x := fun x ↦ by
    refine ae_eq_of_forall_integral_Icc_exp_neg_eq
      (by simpa [Real.toNNReal_coe] using
        (measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z))) x)
      (((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp hη)
      (fun _ ↦ ⟨probMass_nonneg _ _, probMass_le_one _ _⟩)
      (fun _ ↦ ⟨probMass_nonneg _ _, probMass_le_one _ _⟩) fun t ↦ ?_
    have hlin := toReal_setLIntegral_Iic_nnrealLebesgue
      (f := fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) *
        probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
      ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.mul
        ((measurable_iff_forall_probMass.mp
          (measurable_disintegrateLambda x₀ (tupleLambda z))) x))
      (fun s ↦ mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ _))
      (fun s ↦ (mul_le_of_le_one_right (Real.exp_pos _).le (probMass_le_one _ _)).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2))) t
    rw [integral_Icc_exp_neg_fstProb_disintegrate hz x t, Measure.real,
      hz.gamma_eq x measurableSet_Iic, hlin]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [Real.coe_toNNReal s hs.1]
  exact (eventually_all.mpr hcoord).mono fun _ hs ↦ ext_probMass hs

/-- Property `(P3)`: $\check{\mathbf{L}}^*$ solves `SolvesRateControl` driven by $\eta^*$. -/
theorem solvesRateControl_disintegrateDiscountedControl_of_weakLimit
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z) :
    SolvesRateControl (tupleL z 0) (disintegrateDiscountedControl (tupleBeta z)) (tupleL z) := by
  intro t x; rw [hz.evol_L t x, integral_congr_ae (by
    filter_upwards [ae_mono (Measure.restrict_mono Icc_subset_Ici_self (le_refl volume))
      (ae_disintegrateLambda_eq_fstProb_disintegrateDiscountedControl hz)] with s hs
    exact congrArg (fun m ↦ probMass m x) hs)]

/-- Admissibility $\eta^* \in \mathcal{U}(\check{\mathbf{L}}^*(0))$ for the disintegrated control
of any weak limit point satisfying `WeakLimitCharacterization G A x₀ z`. -/
theorem isAdmissibleRateControl_disintegrateDiscountedControl_of_weakLimit
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z) :
    IsAdmissibleRateControl A (tupleL z 0) (disintegrateDiscountedControl (tupleBeta z)) :=
  ⟨isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z),
    hasZeroOffSupportIntegral_disintegrateDiscountedControl_of_weakLimit hz,
    hasBalancedMarginalsAE_disintegrateDiscountedControl_of_weakLimit hz,
    tupleL z, tupleT z,
    solvesRateControl_disintegrateDiscountedControl_of_weakLimit hz,
    hz.traj_T.2.2, hz.traj_T.1, hz.traj_T.2.1⟩

/-- Identification `\eqref{eq:615}` of $\theta^*$ with `discountedRefProb` along $(\eta^*,
\check{\mathbf{L}}^*)$. -/
theorem tupleTheta_eq_discountedRefProb_of_weakLimit {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (hLip : IsKernelLipschitz G) {A : Matrix S S ℝ} {x₀ : S}
    {z : ControlledTupleSpace S} [Nonempty S] (hz : WeakLimitCharacterization G A x₀ z) :
    tupleTheta z = discountedRefProb G hG hLip (disintegrateDiscountedControl (tupleBeta z))
      (isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)) (tupleL z) := by
  obtain ⟨L_G, hLG⟩ := hLip
  refine ext_probabilityMeasure_triple_Iic fun x y t ↦ ?_
  have hlin := toReal_setLIntegral_Iic_nnrealLebesgue
    (f := fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) *
      probMass (disintegrateLambda x₀ (tupleLambda z) s) x * G (tupleL z s) x y)
    (((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.mul
      ((measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z)))
        x)).mul (((hLG.continuous_apply x y).comp (tupleL z).continuous).measurable))
    (fun s ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ _)) ((hG _).1 x y))
    (fun s ↦ (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ _))
      ((Finset.single_le_sum (fun w _ ↦ (hG _).1 x w) (Finset.mem_univ y)).trans_eq
        ((hG _).2 x))).trans
      ((mul_le_of_le_one_right (Real.exp_pos _).le (probMass_le_one _ _)).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2)))) t
  rw [measureReal_Iic_discountedRefProb G hG ⟨L_G, hLG⟩ _ _ (tupleL z) x y t, Measure.real,
    hz.theta_eq x y measurableSet_Iic, hlin]
  have hae := ae_mono (Measure.restrict_mono (s := Icc (0 : ℝ) (t : ℝ))
    Icc_subset_Ici_self (le_refl volume))
    (ae_disintegrateLambda_eq_fstProb_disintegrateDiscountedControl hz)
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
  rw [Real.coe_toNNReal s hsI.1, hs, mul_assoc]

/-- Pointwise rate-function lower bound $I(\check{\mathbf{L}}^*(0)) \le R(\beta^* \| \theta^*)$
on any point satisfying `WeakLimitCharacterization G A x₀ z`. -/
theorem simcRate_tupleL_zero_le_klDiv_tupleBeta_tupleTheta
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {A : Matrix S S ℝ} {x₀ : S} {z : ControlledTupleSpace S}
    (hz : WeakLimitCharacterization G A x₀ z) :
    simcRate G hG A (tupleL z 0) ≤
      klDiv (tupleBeta z : Measure (S × S × ℝ≥0)) (tupleTheta z : Measure (S × S × ℝ≥0)) := by
  have : Nonempty S := ⟨x₀⟩
  let η := disintegrateDiscountedControl (tupleBeta z)
  have hη := isMeasurableRateControl_disintegrateDiscountedControl (tupleBeta z)
  calc simcRate G hG A (tupleL z 0)
      ≤ rateControlCost G hG η (tupleL z) :=
        iInf₂_le_of_le η
          (isAdmissibleRateControl_disintegrateDiscountedControl_of_weakLimit hz)
          (iInf₂_le_of_le (tupleL z)
            (solvesRateControl_disintegrateDiscountedControl_of_weakLimit hz) le_rfl)
    _ = klDiv (discountedControlProb η hη : Measure (S × S × ℝ≥0))
          (discountedRefProb G hG hLip η hη (tupleL z) : Measure (S × S × ℝ≥0)) :=
        (klDiv_discountedControlProb_discountedRefProb G hG hLip η hη (tupleL z)).symm
    _ = klDiv (tupleBeta z : Measure (S × S × ℝ≥0)) (tupleTheta z : Measure (S × S × ℝ≥0)) := by
        rw [discountedControlProb_disintegrateDiscountedControl
            (marginal3Prob_tupleBeta_eq_expNegProb hz),
          ← tupleTheta_eq_discountedRefProb_of_weakLimit hG hLip hz]

end WeakLimitDisintegration

/-! ### 2. Proof of Theorem 4.1 -/

section LaplaceUpperBoundMain

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

private theorem integrable_and_bounds_exp_neg_mul {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X →ᵇ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ Real.exp (-c * F x)) ν ∧
      Real.exp (-c * ‖F‖) ≤ (∫ x, Real.exp (-c * F x) ∂ν) ∧
      (∫ x, Real.exp (-c * F x) ∂ν) ≤ Real.exp (c * ‖F‖) := by
  have hFb : ∀ x, |F x| ≤ ‖F‖ := fun x ↦ by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm x
  have hint : Integrable (fun x ↦ Real.exp (-c * F x)) ν :=
    (integrable_const (Real.exp (c * ‖F‖))).mono'
      (Real.continuous_exp.measurable.comp
        (F.continuous.measurable.const_mul (-c))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
        nlinarith [(abs_le.mp (hFb x)).1])
  exact ⟨hint,
    by simpa [integral_const] using integral_mono (integrable_const _) hint fun x ↦
      Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hFb x)).2]),
    by simpa [integral_const] using integral_mono hint (integrable_const _) fun x ↦
      Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hFb x)).1])⟩

private theorem scaledNegLogLaplace_mem_Icc_norm {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ε : ℝ≥0} (hε : 0 < ε) (μ : Measure X)
    [IsProbabilityMeasure μ] (F : X →ᵇ ℝ) :
    ((-‖F‖ : ℝ) : EReal) ≤ scaledNegLogLaplace ε μ F ∧
      scaledNegLogLaplace ε μ F ≤ ((‖F‖ : ℝ) : EReal) := by
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hFb : ∀ x, |F x| ≤ ‖F‖ := fun x ↦ by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm x
  rw [scaledNegLogLaplace_eq_coe_neg_mul_log_integral hε μ F.continuous.measurable.aemeasurable
    hFb, show (fun x ↦ Real.exp (-F x / (ε : ℝ))) = fun x ↦ Real.exp (-(ε : ℝ)⁻¹ * F x) from
      funext fun x ↦ by ring_nf]
  obtain ⟨_, hlow, hup⟩ := integrable_and_bounds_exp_neg_mul μ F (inv_nonneg.mpr hε_pos.le)
  have hlog_low : -(ε : ℝ)⁻¹ * ‖F‖ ≤ Real.log (∫ x, Real.exp (-(ε : ℝ)⁻¹ * F x) ∂μ) := by
    rw [← Real.log_exp (-(ε : ℝ)⁻¹ * ‖F‖)]; exact Real.log_le_log (Real.exp_pos _) hlow
  have hlog_up : Real.log (∫ x, Real.exp (-(ε : ℝ)⁻¹ * F x) ∂μ) ≤ (ε : ℝ)⁻¹ * ‖F‖ := by
    rw [← Real.log_exp ((ε : ℝ)⁻¹ * ‖F‖)]
    exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hup
  constructor <;> rw [EReal.coe_le_coe_iff]
  · have hm := mul_le_mul_of_nonneg_left hlog_up hε_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at hm; linarith
  · have hm := mul_le_mul_of_nonneg_left hlog_low hε_pos.le
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at hm; linarith

private theorem coe_toReal_liminf_eq {a : ℕ → EReal} {C : ℝ}
    (ha : ∀ n ≥ 1, ((-C : ℝ) : EReal) ≤ a n ∧ a n ≤ ((C : ℝ) : EReal)) :
    ((liminf a atTop).toReal : EReal) = liminf a atTop := by
  have hlow : ((-C : ℝ) : EReal) ≤ liminf a atTop :=
    le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨1, fun n hn ↦ (ha n hn).1⟩)
  have hup : liminf a atTop ≤ ((C : ℝ) : EReal) :=
    liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      let ⟨N, hN⟩ := eventually_atTop.mp hb
      (hN (max N 1) (le_max_left _ _)).trans (ha _ (le_max_right _ _)).2
  exact EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hup (EReal.coe_lt_top C)))
    (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (-C)) hlow))

private theorem exists_strictMono_le_liminf_add_inv {a : ℕ → EReal} {C : ℝ}
    (ha : ∀ n ≥ 1, ((-C : ℝ) : EReal) ≤ a n ∧ a n ≤ ((C : ℝ) : EReal)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 1 ≤ n k) ∧
      ∀ k, a (n k) ≤ (((liminf a atTop).toReal + ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
  have hfreq : ∀ (k N : ℕ), ∃ m ≥ N,
      a m < ((((liminf a atTop).toReal + ((k : ℝ) + 1)⁻¹ : ℝ) : EReal)) := fun k N ↦
    (frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) <|
      lt_of_eq_of_lt (coe_toReal_liminf_eq ha).symm
        (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (by positivity))))) N
  let seq : ℕ → ℕ := Nat.rec (hfreq 0 1).choose fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose
  have hseq_prop : ∀ k, (1 ≤ seq k) ∧
      a (seq k) < ((((liminf a atTop).toReal + ((k : ℝ) + 1)⁻¹ : ℝ) : EReal)) := fun k ↦ by
    induction k with
    | zero => exact (hfreq 0 1).choose_spec
    | succ k ih =>
      have hsp := (hfreq (k + 1) (seq k + 1)).choose_spec
      exact ⟨by change 1 ≤ (hfreq (k + 1) (seq k + 1)).choose; omega,
        by simpa [seq, Nat.cast_add, Nat.cast_one] using hsp.2⟩
  exact ⟨seq, strictMono_nat_of_lt_succ fun k ↦ by
      have hsp := (hfreq (k + 1) (seq k + 1)).choose_spec.1
      change seq k < (hfreq (k + 1) (seq k + 1)).choose; omega,
    fun k ↦ (hseq_prop k).1, fun k ↦ (hseq_prop k).2.le⟩

/-- **Theorem 4.1 (`\label{thm:laplaceupperbound1}`, Laplace upper bound at speed $n^{-1}$)**:
under Assumption 2.1 (`IsKernelLipschitz G`) and any compatible adjacency $A \in \mathcal{A}$
(`IsCompatibleAdjacency G A`), the empirical measures $L^{n+1}$ of a self-interacting Markov chain
satisfy the Laplace upper bound with rate function `simcRate G hG A`. -/
theorem hasLaplaceUpperBound_simc {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A)
    {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) :
    HasLaplaceUpperBound atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hG A) := by
  rw [hasLaplaceUpperBound_def]; intro F
  obtain ⟨L_G, hLG⟩ := hLip
  let μ : ℕ → Measure (ProbabilityMeasure S) :=
    fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalMeasure n fun i _ ↦ hX.measurable_step i).aemeasurable).mpr
      inferInstance
  let a : ℕ → EReal := fun n ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹) (μ n) F
  let L : EReal := liminf a atTop
  have ha_bnd : ∀ n ≥ 1, ((-‖F‖ : ℝ) : EReal) ≤ a n ∧ a n ≤ ((‖F‖ : ℝ) : EReal) := fun n hn ↦ by
    have : IsProbabilityMeasure (μ n) := hμ_prob n
    exact scaledNegLogLaplace_mem_Icc_norm (inv_pos.mpr (Nat.cast_pos.mpr hn)) (μ n) F
  have hL_eq : (L.toReal : EReal) = L := coe_toReal_liminf_eq ha_bnd
  obtain ⟨n, hn_mono, hn_ge1, ha_le⟩ := exists_strictMono_le_liminf_add_inv ha_bnd
  let π : ∀ k, FeedbackPolicy S (n k) := fun k ↦ optimalFeedbackPolicy G hG (n k) F
  let P' : ℕ → Measure (ℕ → S) := fun k ↦ feedbackCanonicalLaw G hG x₀ (π k)
  have : ∀ k, IsProbabilityMeasure (P' k) :=
    fun k ↦ instIsProbabilityMeasureFeedbackCanonicalLaw G hG x₀ (π k)
  let Xbar : ℕ → ℕ → (ℕ → S) → S := fun _ j ω ↦ ω j
  let mubar : ℕ → ℕ → (ℕ → S) → ProbabilityMeasure S := fun k ↦ feedbackControlSeq G hG x₀ (π k)
  have hchain : ∀ k, IsAdaptedControlledChain x₀ (P' k) (Xbar k) (mubar k) :=
    fun k ↦ isAdaptedControlledChain_feedbackCanonicalLaw G hG x₀ (π k)
  have hX' : ∀ k j, Measurable (Xbar k j) := fun k j ↦ (hchain k).measurable_step j
  have hmu' : ∀ k j, Measurable (mubar k j) := fun k j ↦ (hchain k).measurable_mubar j
  have hadm : ∀ k, IsSupportAdmissibleControl A (P' k) (Xbar k) (mubar k) (n k) := fun k ↦
    isSupportAdmissibleControl_feedbackCanonicalLaw G hG x₀
      (isSupportFeedbackPolicy_optimalFeedbackPolicy hG hA (n k) F)
  let Q : ℕ → ProbabilityMeasure (ControlledTupleSpace S) :=
    fun k ↦ controlledTupleLaw G hG (P' k) (hX' k) (hmu' k) (hn_ge1 k)
  let μQ : ℕ → Measure (ControlledTupleSpace S) := fun k ↦ (Q k : Measure _)
  let K : ControlledTupleSpace S → ℝ≥0∞ :=
    fun z ↦ klDiv (tupleBeta z : Measure (S × S × ℝ≥0)) (tupleTheta z : Measure (S × S × ℝ≥0))
  have hK_lsc : LowerSemicontinuous K := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
    (continuous_tupleBeta.prodMk continuous_tupleTheta)
  have hK_meas : Measurable K := hK_lsc.measurable
  let gF : ControlledTupleSpace S →ᵇ ℝ := F.compContinuous
    ⟨fun z ↦ tupleL z 0, (continuous_eval_const (0 : ℝ≥0)).comp continuous_tupleL⟩
  have ha_eq : ∀ k, a (n k) =
      ((∫ z, gF z ∂μQ k : ℝ) : EReal) + ((∫⁻ z, K z ∂μQ k : ℝ≥0∞) : EReal) := fun k ↦ by
    have hopt := (scaledNegLogLaplace_eq_of_optimalFeedbackPolicy hG hX (hn_ge1 k)
      F.continuous.measurable).2
    have hF_int : (∫ z, gF z ∂μQ k) = ∫ ω, F (empiricalMeasure ω (n k)) ∂(P' k) := by
      change ∫ z, gF z ∂((P' k).map (controlledTuple G hG (Xbar k) (mubar k) (hn_ge1 k))) = _
      rw [integral_map (measurable_controlledTuple G hG (hX' k) (hmu' k) (hn_ge1 k)).aemeasurable
        gF.continuous.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        change F (controlledRevL (Xbar k) (n k) ω 0) = F (empiricalMeasure ω (n k))
        rw [controlledRevL_zero])
    have hK_int : (∫⁻ z, K z ∂μQ k) = ENNReal.ofReal ((n k : ℝ)⁻¹) *
        ∫⁻ ω, ∑ j ∈ Finset.range (n k), klDiv (mubar k (j + 1) ω : Measure S)
          (kernelRowProb (G (empiricalMeasure ω j)) (hG _) (ω j) : Measure S) ∂(P' k) := by
      change ∫⁻ z, K z ∂((P' k).map (controlledTuple G hG (Xbar k) (mubar k) (hn_ge1 k))) = _
      rw [lintegral_map hK_meas (measurable_controlledTuple G hG (hX' k) (hmu' k) (hn_ge1 k))]
      simp_rw [show ∀ ω, K (controlledTuple G hG (Xbar k) (mubar k) (hn_ge1 k) ω) =
          ENNReal.ofReal ((n k : ℝ)⁻¹) * ∑ j ∈ Finset.range (n k),
            klDiv (mubar k (j + 1) ω : Measure S)
              (kernelRowProb (G (empiricalMeasure ω j)) (hG _) (ω j) : Measure S) from
        fun ω ↦ klDiv_controlledBeta_controlledTheta G hG (Xbar k) (mubar k) (hn_ge1 k) ω]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change scaledNegLogLaplace ((n k : ℝ≥0)⁻¹) (μ (n k)) F = _
    rw [hopt, hF_int, hK_int, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
      max_eq_left (inv_nonneg.mpr (Nat.cast_nonneg _))]
  obtain ⟨Qstar, ρ, hρ_mono, hQ_tend⟩ :=
    exists_subseq_tendsto_controlledTupleLaw G hG P' hX' hmu' hn_ge1
  let μstar : Measure (ControlledTupleSpace S) := (Qstar : Measure _)
  have hae_wl : ∀ᵐ z ∂μstar, WeakLimitCharacterization G A x₀ z :=
    ae_weakLimitCharacterization (fun j ↦ P' (ρ j)) (fun j ↦ hX' (ρ j)) (fun j ↦ hmu' (ρ j))
      G hG hLG A x₀ (fun j ↦ hchain (ρ j)) (fun j ↦ hn_ge1 (ρ j))
      (hn_mono.tendsto_atTop.comp hρ_mono.tendsto_atTop) (fun j ↦ hadm (ρ j)) hQ_tend
  have hF_tend : Tendsto (fun j ↦ ∫ z, gF z ∂μQ (ρ j)) atTop (𝓝 (∫ z, gF z ∂μstar)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ_tend) gF
  let cF : ℝ := ∫ z, gF z ∂μstar
  have hK_liminf : (∫⁻ z, K z ∂μstar) ≤ liminf (fun j ↦ ∫⁻ z, K z ∂μQ (ρ j)) atTop := by
    let : PseudoMetricSpace (ControlledTupleSpace S) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ControlledTupleSpace S)
    exact TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hK_lsc hQ_tend
  have hsub_le : ∀ j, ((∫ z, gF z ∂μQ (ρ j) : ℝ) : EReal) + ((∫⁻ z, K z ∂μQ (ρ j) : ℝ≥0∞) : EReal)
      ≤ ((L.toReal + ((j : ℝ) + 1)⁻¹ : ℝ) : EReal) := fun j ↦ by
    rw [← ha_eq (ρ j)]
    refine (ha_le (ρ j)).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hρj : (j : ℝ) ≤ (ρ j : ℝ) := Nat.cast_le.mpr (hρ_mono.id_le j)
    have hinv : ((ρ j : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    linarith
  have hcF_le_j : ∀ j, (∫ z, gF z ∂μQ (ρ j)) ≤ L.toReal + ((j : ℝ) + 1)⁻¹ := fun j ↦
    EReal.coe_le_coe_iff.mp <| (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
      (hsub_le j)
  have hinv_tend : Tendsto (fun j : ℕ ↦ L.toReal + ((j : ℝ) + 1)⁻¹) atTop (𝓝 L.toReal) := by
    simpa [add_zero] using (tendsto_const_nhds (x := L.toReal)).add (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hcF_le_L : cF ≤ L.toReal := le_of_tendsto_of_tendsto hF_tend hinv_tend
    (Eventually.of_forall hcF_le_j)
  have hK_le_j : ∀ j, (∫⁻ z, K z ∂μQ (ρ j)) ≤
      ENNReal.ofReal (L.toReal + ((j : ℝ) + 1)⁻¹ - ∫ z, gF z ∂μQ (ρ j)) := fun j ↦ by
    have h1 := hsub_le j
    set u := ∫⁻ z, K z ∂μQ (ρ j)
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
      max_eq_left (sub_nonneg.mpr (hcF_le_j j))]
    by_cases hu : u = ∞
    · rw [hu, EReal.coe_ennreal_top, EReal.coe_add_top] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
    · rw [← EReal.coe_ennreal_toReal hu, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_ennreal_toReal hu, EReal.coe_le_coe_iff]; linarith
  have hK_star_le : (∫⁻ z, K z ∂μstar) ≤ ENNReal.ofReal (L.toReal - cF) := by
    have hlim_rhs : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (L.toReal + ((j : ℝ) + 1)⁻¹ -
        ∫ z, gF z ∂μQ (ρ j))) atTop (𝓝 (ENNReal.ofReal (L.toReal - cF))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hinv_tend.sub hF_tend)
    exact hK_liminf.trans ((liminf_le_liminf (Eventually.of_forall hK_le_j)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hlim_rhs.liminf_eq)
  have hK_star_lt_top : (∫⁻ z, K z ∂μstar) < ∞ := lt_of_le_of_lt hK_star_le ENNReal.ofReal_lt_top
  have hae_K_fin : ∀ᵐ z ∂μstar, K z ≠ ∞ :=
    (ae_lt_top hK_meas hK_star_lt_top.ne).mono fun _ h ↦ h.ne
  let d : EReal := laplaceDual (simcRate G hG A) F
  have hd_le_pt : ∀ z : ControlledTupleSpace S,
      d ≤ (gF z : EReal) + (simcRate G hG A (tupleL z 0) : EReal) := fun z ↦ by
    rw [show d = sInf (Set.range fun m : ProbabilityMeasure S ↦
      (F m : EReal) + (simcRate G hG A m : EReal)) from laplaceDual_eq_sInf_range _ _]
    exact sInf_le ⟨tupleL z 0, rfl⟩
  by_cases hd_bot : d = ⊥
  · change d ≤ L; rw [hd_bot]; exact bot_le
  have hd_ne_top : d ≠ ⊤ := by
    obtain ⟨z₀, hz₀_wl, hz₀_fin⟩ := (hae_wl.and hae_K_fin).exists
    have hrate_ne_top : simcRate G hG A (tupleL z₀ 0) ≠ ∞ := ne_of_lt (lt_of_le_of_lt
      (simcRate_tupleL_zero_le_klDiv_tupleBeta_tupleTheta hG ⟨L_G, hLG⟩ hz₀_wl)
      (lt_top_iff_ne_top.mpr hz₀_fin))
    exact (lt_of_le_of_lt (hd_le_pt z₀) (by
      rw [← EReal.coe_ennreal_toReal hrate_ne_top, ← EReal.coe_add]; exact EReal.coe_lt_top _)).ne
  have hd_eq : (d.toReal : EReal) = d := EReal.coe_toReal hd_ne_top hd_bot
  have hae_real : ∀ᵐ z ∂μstar, d.toReal ≤ gF z + (K z).toReal := by
    filter_upwards [hae_wl, hae_K_fin] with z hz_wl hz_fin
    have h1 : (d.toReal : EReal) ≤ (gF z : EReal) + (K z : EReal) := hd_eq.le.trans <|
      (hd_le_pt z).trans <| add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (simcRate_tupleL_zero_le_klDiv_tupleBeta_tupleTheta hG ⟨L_G, hLG⟩ hz_wl)) _
    rwa [← EReal.coe_ennreal_toReal hz_fin, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  have hint_gF : Integrable gF μstar := gF.integrable μstar
  have hint_K : Integrable (fun z ↦ (K z).toReal) μstar :=
    integrable_toReal_of_lintegral_ne_top hK_meas.aemeasurable hK_star_lt_top.ne
  have hint_le : d.toReal ≤ ∫ z, (gF z + (K z).toReal) ∂μstar := by
    simpa [integral_const] using integral_mono_ae (integrable_const d.toReal) (hint_gF.add hint_K)
      hae_real
  rw [integral_add hint_gF hint_K] at hint_le
  have hK_int_le : (∫ z, (K z).toReal ∂μstar) ≤ L.toReal - cF := by
    rw [integral_toReal hK_meas.aemeasurable (hae_K_fin.mono fun _ h ↦ lt_top_iff_ne_top.mpr h)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_star_le).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr hcF_le_L))
  change d ≤ L; rw [← hd_eq, ← hL_eq, EReal.coe_le_coe_iff]; linarith

/-- Uniform $(n+1)^{-1}$ speed-shift lower bound on `scaledNegLogLaplace` for bounded continuous
functions $F$ and probability measures $\nu$. -/
private theorem scaledNegLogLaplace_inv_le_add_one_inv_add {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X →ᵇ ℝ) {n : ℕ} (hn : 1 ≤ n) :
    scaledNegLogLaplace ((n : ℝ≥0)⁻¹) ν F ≤
      scaledNegLogLaplace (((n + 1 : ℝ≥0))⁻¹) ν F +
        ((2 * ‖F‖ / ((n : ℝ) + 1) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hε₁ : (0 : ℝ≥0) < (n : ℝ≥0)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hε₂ : (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ := inv_pos.mpr (by positivity)
  have hFm : AEMeasurable F ν := F.continuous.measurable.aemeasurable
  have hFb : ∀ x, |F x| ≤ ‖F‖ := fun x ↦ by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm x
  have hbnd := (scaledNegLogLaplace_mem_Icc_norm hε₁ ν F).2
  rw [scaledNegLogLaplace_eq_coe_neg_mul_log_integral hε₁ ν hFm hFb] at hbnd ⊢
  rw [scaledNegLogLaplace_eq_coe_neg_mul_log_integral hε₂ ν hFm hFb,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [EReal.coe_le_coe_iff] at hbnd
  simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    div_inv_eq_mul, neg_mul] at hbnd ⊢
  simp_rw [mul_comm (F _), ← neg_mul] at hbnd ⊢
  obtain ⟨hint₁, hlow₁, _⟩ := integrable_and_bounds_exp_neg_mul ν F hn_pos.le
  obtain ⟨hint₂, hlow₂, _⟩ := integrable_and_bounds_exp_neg_mul ν F hn1_pos.le
  set I1 := ∫ x, Real.exp (-(n : ℝ) * F x) ∂ν
  set I2 := ∫ x, Real.exp (-((n : ℝ) + 1) * F x) ∂ν
  have hcmp : I2 ≤ Real.exp ‖F‖ * I1 := by
    rw [← integral_const_mul]
    exact integral_mono hint₂ (hint₁.const_mul _) fun x ↦ by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [(abs_le.mp (hFb x)).1]
  have hlog : Real.log I2 ≤ ‖F‖ + Real.log I1 :=
    (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow₂) hcmp).trans_eq <| by
      rw [Real.log_mul (Real.exp_pos _).ne' (lt_of_lt_of_le (Real.exp_pos _) hlow₁).ne',
        Real.log_exp]
  set a_r := -((n : ℝ)⁻¹ * Real.log I1)
  have hmul : -(((n : ℝ) + 1)⁻¹ * (‖F‖ + Real.log I1)) ≤ -(((n : ℝ) + 1)⁻¹ * Real.log I2) := by
    have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn1_pos.le); linarith
  rw [show -(((n : ℝ) + 1)⁻¹ * (‖F‖ + Real.log I1)) = a_r - (‖F‖ + a_r) / ((n : ℝ) + 1) by
    dsimp only [a_r]; field_simp [hn_pos.ne', hn1_pos.ne']; ring] at hmul
  have hstep : (‖F‖ + a_r) / ((n : ℝ) + 1) ≤ 2 * ‖F‖ / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) hn1_pos.le
  linarith

/-- **Theorem 4.1 (`\label{thm:laplaceupperbound1}`, speed $(n + 1)^{-1}$)**: equivalent
speed-shifted Laplace upper bound for the empirical measures $L^{n+1}$. -/
theorem hasLaplaceUpperBound_simc_add_one {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A)
    {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) :
    HasLaplaceUpperBound atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hG A) := by
  rw [hasLaplaceUpperBound_def]; intro F
  refine ((hasLaplaceUpperBound_def _ _ _ _).mp
    (hasLaplaceUpperBound_simc hG hLip hA hX) F).trans ?_
  let μ : ℕ → Measure (ProbabilityMeasure S) :=
    fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalMeasure n fun i _ ↦ hX.measurable_step i).aemeasurable).mpr
      inferInstance
  let u : ℕ → EReal := fun n ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹) (μ n) F
  let v : ℕ → EReal := fun n ↦ scaledNegLogLaplace (((n + 1 : ℝ≥0))⁻¹) (μ n) F
  let Lu : EReal := liminf u atTop; let Lv : EReal := liminf v atTop
  have hLu_eq : (Lu.toReal : EReal) = Lu := coe_toReal_liminf_eq (C := ‖F‖) fun n hn ↦ by
    have : IsProbabilityMeasure (μ n) := hμ_prob n
    exact scaledNegLogLaplace_mem_Icc_norm (inv_pos.mpr (Nat.cast_pos.mpr hn)) (μ n) F
  have hLv_eq : (Lv.toReal : EReal) = Lv := coe_toReal_liminf_eq (C := ‖F‖) fun n _ ↦ by
    have : IsProbabilityMeasure (μ n) := hμ_prob n
    exact scaledNegLogLaplace_mem_Icc_norm (inv_pos.mpr (by positivity)) (μ n) F
  by_contra! hlt; change Lv < Lu at hlt
  have hlt_real : Lv.toReal < Lu.toReal := by
    rwa [← hLv_eq, ← hLu_eq, EReal.coe_lt_coe_iff] at hlt
  let ε : ℝ := (Lu.toReal - Lv.toReal) / 3
  have hev_u : ∀ᶠ n in atTop, (((Lu.toReal - ε : ℝ) : EReal)) < u n :=
    eventually_lt_of_lt_liminf <| lt_of_lt_of_eq
      (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith)) hLu_eq
  have hfr_v : ∃ᶠ n in atTop, v n < (((Lv.toReal + ε : ℝ) : EReal)) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) <| lt_of_eq_of_lt hLv_eq.symm
      (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith))
  have hδ_tend : Tendsto (fun n : ℕ ↦ 2 * ‖F‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := 2 * ‖F‖)).mul
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  obtain ⟨n, ⟨hn1, hu_gt, hδ_lt⟩, hv_lt⟩ := (((eventually_ge_atTop 1).and
    (hev_u.and ((tendsto_order.mp hδ_tend).2 ε (by dsimp only [ε]; linarith)))).and_frequently
      hfr_v).exists
  have : IsProbabilityMeasure (μ n) := hμ_prob n
  have hbad : (((Lu.toReal - ε : ℝ) : EReal)) < (((Lv.toReal + ε + ε : ℝ) : EReal)) :=
    hu_gt.trans_le <| (scaledNegLogLaplace_inv_le_add_one_inv_add (μ n) F hn1).trans <|
      (add_le_add hv_lt.le (EReal.coe_le_coe_iff.mpr hδ_lt.le)).trans_eq (EReal.coe_add _ _).symm
  rw [EReal.coe_lt_coe_iff] at hbad; dsimp only [ε] at hbad; linarith

/-- **Theorem 4.1**: direct pointwise statement for a fixed
bounded continuous function $F \in C_b(\mathcal{P}(S))$,
$$\inf_{m \in \mathcal{P}(S)} [F(m) + I(m)] \le
  \liminf_{n \to \infty} \left(-n^{-1} \log \mathbb{E}\left[e^{-n F(L^{n+1})}\right]\right).$$ -/
theorem laplaceUpperBound_simc_apply {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A)
    {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) (F : ProbabilityMeasure S →ᵇ ℝ) :
    (⨅ m : ProbabilityMeasure S, (F m : EReal) + (simcRate G hG A m : EReal)) ≤
      liminf (fun n : ℕ ↦ scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
        (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F) atTop := by
  have h := (hasLaplaceUpperBound_def _ _ _ _).mp (hasLaplaceUpperBound_simc hG hLip hA hX) F
  rwa [laplaceDual_eq_sInf_range] at h

end LaplaceUpperBoundMain

end Papers.arxiv_2304_01384
